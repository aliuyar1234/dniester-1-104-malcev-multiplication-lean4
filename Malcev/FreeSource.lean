module
public import Malcev.FinitePair
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.FreeAlgebra

/-! # Identifying the positive ring with the free algebra on two generators -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev.Words.Model

open Token Poly Finsupp
open scoped Classical

abbrev Free := FreeAlgebra F Bool
abbrev var := FreeAlgebra.ι F (X := Bool)

local instance : Algebra F (Model false) := ZMod.algebra _ 2

def forward : Free →+* Model false := (FreeAlgebra.lift F (gen false)).toRingHom

theorem forward_var (i : Bool) : forward (var i) = gen false i :=
  FreeAlgebra.lift_ι_apply (gen false) i

def read : Token → Free
  | .free 0 => var false
  | .free _ => var true
  | .vec _ _ _ => 0

def word (w : Word) := (w.map read).prod

def interpretation (w : Word) : F →+ Free where
  toFun x := algebraMap F Free x * word w
  map_zero' := by rw [map_zero,zero_mul]
  map_add' x y := by rw [map_add,add_mul]

def decode : Raw →+ Free := liftAddHom interpretation

theorem decode_word (w : Word) : decode (single w 1) = word w := by
  rw [decode,liftAddHom_apply_single]
  change algebraMap F Free 1 * word w = _
  rw [map_one,one_mul]

def back : Model false →+* Free :=
  (Raw.hom decode (decode_word [])
    (fun u v => by rw [decode_word,decode_word,decode_word]; simp [word])).comp (base false).subtype

theorem raw_letter (n : ℕ) : Raw.raw (letter false n) = single [free n] 1 := by
  ext w
  change (letter false n).cf w = _
  by_cases h : w = [free n]
  · rw [h,single_eq_same,letter_cf,ite_eq_left rfl]
  rw [single_eq_of_ne h]
  exact by_contra fun e => h (letter_ne e)

theorem back_gen (i : Bool) : back (gen false i) = var i := by
  change decode (Raw.raw (letter false i.toNat)) = _
  rw [raw_letter,decode_word]
  cases i <;> simp [word,read]

theorem retract (a : Free) : back (forward a) = a := by
  induction a using FreeAlgebra.induction F Bool with
  | grade0 r => rcases bit r with rfl|rfl <;> simp
  | grade1 i => exact (congrArg back (forward_var i)).trans (back_gen i)
  | mul a b ha hb => rw [map_mul,map_mul,ha,hb]
  | add a b ha hb => rw [map_add,map_add,ha,hb]

def piece (i : Bool) (x : F) : Free := if x = 0 then 0 else var i

theorem piece_cf (i : Bool) (x : F) (w : Word) :
    (forward (piece i x)).val.cf w = if w = [free i.toNat] then x else 0 := by
  rcases bit x with rfl|rfl
  · simp [piece]
  rw [piece,ite_eq_right one_ne_zero,forward_var]
  change (letter false i.toNat).cf w = _
  by_cases e : w = [free i.toNat]
  · rw [e,letter_cf,ite_eq_left rfl,ite_eq_left rfl]
  rw [ite_eq_right e]
  exact by_contra fun h => e (letter_ne h)

theorem lift_form {p : Poly false} (h : p ∈ forms false) :
    ∃ a, (forward a).val = p := by
  refine ⟨piece false (p.cf [free 0]) + piece true (p.cf [free 1]), ?_⟩
  rw [map_add,Subring.coe_add]
  apply Poly.ext
  intro w
  rw [add_cf,piece_cf,piece_cf]
  by_cases x : w = [free 0]
  · simp [x]
  by_cases y : w = [free 1]
  · simp [y]
  have e : p.cf w = 0 := by
    by_contra hw
    obtain ⟨r,hr,rfl⟩ := h w hw
    rcases hr with rfl|rfl|⟨e,_⟩
    · exact x rfl
    · exact y rfl
    · contradiction
  simp [x,y,e]

theorem onto : Function.Surjective forward := by
  rintro ⟨p,hp⟩
  suffices ∃ a, (forward a).val = p by
    obtain ⟨a,e⟩ := this
    exact ⟨a,Subtype.ext e⟩
  induction hp using Subring.closure_induction with
  | mem _ h => exact lift_form h
  | zero => exact ⟨0,by rw [map_zero]; rfl⟩
  | one => exact ⟨1,by rw [map_one]; rfl⟩
  | add _ _ _ _ h k =>
    obtain ⟨x,rfl⟩ := h
    obtain ⟨y,rfl⟩ := k
    exact ⟨x+y,by rw [map_add]; rfl⟩
  | neg _ _ h =>
    obtain ⟨x,rfl⟩ := h
    exact ⟨-x,by rw [map_neg]; rfl⟩
  | mul _ _ _ _ h k =>
    obtain ⟨x,rfl⟩ := h
    obtain ⟨y,rfl⟩ := k
    exact ⟨x*y,by rw [map_mul]; rfl⟩

def freeEquiv : Free ≃+* Model false :=
  RingEquiv.ofBijective forward ⟨Function.LeftInverse.injective retract,onto⟩

theorem free_var (i : Bool) : freeEquiv (var i) = gen false i := forward_var i

end Malcev.Words.Model
