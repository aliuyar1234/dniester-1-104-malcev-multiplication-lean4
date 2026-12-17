module
public import Malcev.Sampler

/-!
# Comparing two distinct cuts

Use a leading word of the shorter left factor. If its last symbol
obstructs substitution into the longer factor, two adjusted samples
recover the missing slice by linearity on the right.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev.Words.Poly

open Token
variable {t : Bool} {p a b q : Poly t} {m k n : ℕ} {u v w : Word}

def Across (p a b q : Poly t) (m k n : ℕ) : Prop :=
  ∀ u v w : Word, u.length = m → v.length = k → w.length = n →
    Legal t ((u++v)++w) → p.cf (u++v)*a.cf w = b.cf u*q.cf (v++w)

theorem Across.eval (h : Across p a b q m k n) (hu : b.cf u = 1)
    (eu : u.length = m) (ev : v.length = k) (ew : w.length = n)
    (lv : Legal t (u++v)) (lw : Legal t (v++w)) (hn : k ≠ 0) :
    q.cf (v++w) = p.cf (u++v)*a.cf w := by
  have ne : v ≠ [] := fun e => hn (ev.symm.trans (by rw [e]; rfl))
  have e := h u v w eu ev ew (legal_chain lv lw ne)
  rw [hu, one_mul] at e
  exact e.symm

def SliceFor (z a q : Poly t) (k n : ℕ) : Prop :=
  ∀ v w : Word, v.length = k → w.length = n → Legal t (v++w) →
    q.cf (v++w) = z.cf v * a.cf w

/-- To restrict the division algorithm to a subring it suffices to
control the slices of the longer left factor. -/
def Stable (B : Subring (Poly t)) (p : Poly t) : Prop :=
  ∀ {d : Word} {P : V →+ V} (main : Bool) (fit : Fits t d P), p.slice main fit ∈ B

variable {B : Subring (Poly t)}

theorem plain_slice (st : Stable B p) (h : Across p a b q m k n)
    (hp : p.Bounded (m+k))
    (hu : b.cf u = 1) (eu : u.length = m) (hn : k ≠ 0)
    (pass : ∀ d, Legal t d → Legal t (u++d)) :
    ∃ z ∈ B, Bounded z k ∧ SliceFor z a q k n := by
  have lu := b.valid u (by rw [hu]; exact one_ne_zero)
  have fit : Fits t u (AddMonoidHom.id V) := ⟨lu, fun _ _ => pass _ (.singleton _)⟩
  refine ⟨p.slice true fit, st true fit, p.slice_bound true fit (by rwa [eu]), ?_⟩
  intro v w ev ew l
  rw [slice_cf _ _ fit l.left_of_append, h.eval hu eu ev ew (pass _ l.left_of_append) l hn]
  rcases v with _|⟨(r|⟨(_|_),j,y⟩),d⟩ <;> rfl

theorem pair_slice (st : Stable B p) (h : Across p a b q m k n)
    (hp : p.Bounded (m+k))
    {d : Word} {i : Tag} {x y : V} {P Q : V →+ V}
    (hx : b.cf (d ++ [U i x]) = 1) (hy : b.cf (d ++ [U i y]) = 1)
    (fx : Fits t (d ++ [U i x]) P) (fy : Fits t (d ++ [U i y]) Q)
    (e : ∀ z, P z + Q z = z) (ed : d.length + 1 = m) (hn : k ≠ 0) :
    ∃ z ∈ B, Bounded z k ∧ SliceFor z a q k n := by
  have ex : (d ++ [U i x]).length = m := by simpa using ed
  have ey : (d ++ [U i y]).length = m := by simpa using ed
  refine ⟨p.slice true fx + p.slice false fy, B.add_mem (st true fx) (st false fy),
    (p.slice_bound true fx (by rwa [ex])).add (p.slice_bound false fy (by rwa [ey])), ?_⟩
  intro v w ev ew l
  rw [add_cf, slice_cf _ _ fx l.left_of_append, slice_cf _ _ fy l.left_of_append]
  cases v with
  | nil => exact (hn ev.symm).elim
  | cons r v =>
    by_cases hw : ∃ j z, r = W j z
    · obtain ⟨j,z,rfl⟩ := hw
      have lv : Legal t v := l.left_of_append.tail
      have lvw : Legal t (v++w) := l.tail
      have f := h.eval hx ex (show (W j (P z) :: v).length = k from ev) ew
        (fx.start lv j z) (start_W lvw j (P z)) hn
      have g := h.eval hy ey (show (W j (Q z) :: v).length = k from ev) ew
        (fy.start lv j z) (start_W lvw j (Q z)) hn
      rw [sample_W_eq,sample_W_eq, add_mul, ← f, ← g]
      have lin := q.sample_W lvw j (P z) (Q z)
      simpa only [e, List.cons_append] using lin
    · push Not at hw
      rw [sample_other _ _ _ _ _ hw, sample_other _ _ _ _ _ hw]
      simp only [ite_true, Bool.false_eq_true, ite_false, add_zero]
      exact h.eval hx ex ev ew (not_W fx.1 l.left_of_append hw) l hn

theorem shift_cut (st : Stable B p) (h : Across p a b q m k n)
    (hp : p.Bounded (m+k))
    (hu : b.cf u = 1) (eu : u.length = m) (hn : k ≠ 0) :
    ∃ z ∈ B, Bounded z k ∧ SliceFor z a q k n := by
  by_cases pass : ∀ d, Legal t d → Legal t (u++d)
  · exact plain_slice st h hp hu eu hn pass
  push Not at pass
  obtain ⟨s,ls,hs⟩ := pass
  have lu := b.valid u (by rw [hu]; exact one_ne_zero)
  obtain ⟨d,_,i,_,v,_,rfl,_⟩ := boundary lu ls hs
  have ld := lu.left_of_append
  obtain ⟨x,y,P,Q,hx,hy,px,py,e⟩ := interpolate (b.sample_U ld i) (v := v) hu
  have fx : Fits t (d ++ [U i x]) P :=
    ⟨end_U ld i x,fun j w => bridge ld List.IsChain.nil (px w)⟩
  have fy : Fits t (d ++ [U i y]) Q :=
    ⟨end_U ld i y,fun j w => bridge ld List.IsChain.nil (py w)⟩
  exact pair_slice st h hp hx hy fx fy e (by simpa using eu) hn

end Malcev.Words.Poly
