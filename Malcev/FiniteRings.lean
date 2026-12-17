module
public import Malcev.SliceRules
public import Malcev.Generators
public import Mathlib.Algebra.CharP.Subring

/-!
# Restriction to finitely generated subrings

Keep two ordinary symbols. In the second ring also allow the tagged
linear forms. Slicing a product of such generators removes initial
factors and changes at most the first remaining factor.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev.Words

open Token Poly

def symbols (t : Bool) : Set Token :=
  {x | x = free 0 ∨ x = free 1 ∨ (t = true ∧ ∃ s i v, x = vec s i v)}

theorem symbols_finite (t : Bool) : (symbols t).Finite := by
  let f (p : Bool × Tag × V) := vec p.1 p.2.1 p.2.2
  apply (((Set.finite_range f).insert (free 1)).insert (free 0)).subset
  rintro _ (rfl|rfl|⟨_,s,i,v,rfl⟩)
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr ⟨(s,i,v),rfl⟩)

def forms (t : Bool) : Set (Poly t) :=
  {p | ∀ a : Word, p.cf a ≠ 0 → ∃ x ∈ symbols t, a = [x]}

theorem forms_finite (t : Bool) : (forms t).Finite := by
  have := (symbols_finite t).to_subtype
  let read (p : forms t) (x : symbols t) := p.val.cf [x.val]
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective read
  intro p q h
  apply Subtype.ext
  apply Poly.ext
  intro a
  by_cases hp : p.val.cf a ≠ 0
  · obtain ⟨x,hx,rfl⟩ := p.property a hp
    exact congrFun h ⟨x,hx⟩
  by_cases hq : q.val.cf a ≠ 0
  · obtain ⟨x,hx,rfl⟩ := q.property a hq
    exact congrFun h ⟨x,hx⟩
  exact (not_ne_iff.mp hp).trans (not_ne_iff.mp hq).symm

def base (t : Bool) := Subring.closure (forms t)

abbrev Model (t : Bool) := ↥(base t)

variable {t : Bool} {p q : Poly t} {P : V →+ V}

theorem linear_form (h : p ∈ forms t) : p.Linear := by
  intro a ha
  obtain ⟨_,_,rfl⟩ := h a ha
  rfl

theorem form_slice (h : p ∈ forms t) (main : Bool) (fit : Fits t [] P) :
    p.slice main fit ∈ forms t := by
  intro a ha
  have l := (p.slice main fit).valid _ ha
  rw [slice_cf _ _ fit l] at ha
  rcases p.sample_support [] P main ha with e|⟨j,u,b,rfl,e⟩
  · exact h a e
  obtain ⟨x,hx,eq⟩ := h _ e
  obtain ⟨rfl,rfl⟩ := List.cons.inj eq
  rcases hx with h'|h'|⟨on,_⟩
  · contradiction
  · contradiction
  exact ⟨W j u,.inr (.inr ⟨on,false,j,u,rfl⟩),rfl⟩

theorem linear_stable (h : p ∈ forms t) (hq : q ∈ base t) (sq : Stable (base t) q) :
    Stable (base t) (p*q) := by
  intro d P main fit
  have lin := linear_form h
  cases d with
  | nil =>
    rw [lin.empty_slice_mul]
    exact (base t).mul_mem (Subring.subset_closure (form_slice h main fit)) hq
  | cons x d =>
    rcases bit (p.cf [x]) with e|e
    · have eq : (p*q).slice main fit = 0 := by
        apply ext_legal
        intro w l
        rw [lin.slice_mul q main fit l,e,zero_mul,zero_cf]
      rw [eq]
      exact (base t).zero_mem
    · have eq : (p*q).slice main fit = q.slice main fit.tail := by
        apply ext_legal
        intro w l
        rw [lin.slice_mul q main fit l,e,one_mul]
      rw [eq]
      exact sq main fit.tail

theorem stable_mul (h : p ∈ base t) :
    ∀ q ∈ base t, Stable (base t) q → Stable (base t) (p*q) := by
  induction h using Subring.closure_induction with
  | mem _ hp => exact fun _ => linear_stable hp
  | zero =>
    intro _ _ _ d P main fit
    rw [zero_mul,slice_zero]
    exact (base t).zero_mem
  | one => intro q _ hq; rwa [one_mul]
  | add x y _ _ ix iy =>
    intro q hq sq d P main fit
    rw [add_mul,slice_add]
    exact (base t).add_mem (ix q hq sq main fit) (iy q hq sq main fit)
  | neg x _ ix => rwa [CharTwo.neg_eq]
  | mul x y _ hy ix iy =>
    intro q hq sq
    rw [mul_assoc]
    exact ix _ ((base t).mul_mem hy hq) (iy _ hq sq)

theorem stable (p : Poly t) (h : p ∈ base t) : Stable (base t) p := by
  have one : Stable (base t) 1 := by
    intro d P main fit
    rcases slice_one main fit with e|e
    · rw [e]; exact (base t).zero_mem
    · rw [e]; exact (base t).one_mem
  have e : Stable (base t) (p*1) := stable_mul h 1 (base t).one_mem one
  rwa [mul_one] at e

instance : Slide (Model t) := slide_subring stable

theorem finitely_generated (t : Bool) :
    ∃ s : Set (Model t), s.Finite ∧ Subring.closure s = ⊤ := by
  let s := (base t).subtype ⁻¹' forms t
  refine ⟨s,(forms_finite t).preimage (base t).subtype_injective.injOn,top_unique ?_⟩
  rintro ⟨p,hp⟩ htop
  clear htop
  induction hp using Subring.closure_induction with
  | mem _ h => exact Subring.subset_closure h
  | zero => exact (Subring.closure s).zero_mem
  | one => exact (Subring.closure s).one_mem
  | add _ _ _ _ hx hy => exact (Subring.closure s).add_mem hx hy
  | neg _ _ hx => exact (Subring.closure s).neg_mem hx
  | mul _ _ _ _ hx hy => exact (Subring.closure s).mul_mem hx hy

end Malcev.Words
