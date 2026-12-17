module
public import Malcev.Algebra

/-!
# The two uses of the three-dimensional pairing

Two scalar observations have a common nonzero kernel vector. This both
extends equalities from the orthogonality locus and gives a pair of
linear interpolation maps for unequal cuts.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev.Words

def AdditiveOn (a : V → F) : Prop := ∀ x y, a (x+y) = a x + a y

variable {a b c d : V → F}

theorem kernel (ha : AdditiveOn a) (hc : AdditiveOn c) :
    ∃ m z : V, a m = 0 ∧ c m = 0 ∧ m ⬝ᵥ z = 1 := by
  let f (v : V) := (a v, c v)
  have h : ¬ Function.Injective f := by
    intro hf
    have le := Fintype.card_le_of_injective f hf
    simp [V,F,Fintype.card_prod,ZMod.card] at le
  unfold Function.Injective at h
  push Not at h
  obtain ⟨x,y,eq,ne⟩ := h
  obtain ⟨e,g⟩ : a x = a y ∧ c x = c y := Prod.ext_iff.mp eq
  have nz : x+y ≠ 0 := fun hn => ne (funext fun i => CharTwo.add_eq_zero.mp (congrFun hn i))
  have : ∃ i, (x+y) i ≠ 0 := by
    by_contra! he
    exact nz (funext he)
  obtain ⟨i,hi⟩ := this
  exact ⟨x+y,Pi.single i 1,by rw [ha,e,CharTwo.add_self_eq_zero],
    by rw [hc,g,CharTwo.add_self_eq_zero], by rw [dotProduct_single_one, bit_one hi]⟩

/-- A tensor of rank at most two vanishing on all orthogonal pairs vanishes everywhere. -/
theorem extend_orthogonal (ha : AdditiveOn a) (hb : AdditiveOn b) (hc : AdditiveOn c)
    (hd : AdditiveOn d) (h : ∀ v w : V, v ⬝ᵥ w = 0 → a v * b w = c v * d w) (v w : V) :
    a v * b w = c v * d w := by
  obtain ⟨m,z,am,cm,mz⟩ := kernel ha hc
  have good (u : V) (hmu : m ⬝ᵥ u = 1) : a v * b u = c v * d u := by
    rcases bit (v ⬝ᵥ u) with e|e
    · exact h v u e
    have hh := h (v+m) u (by rw [add_dotProduct,e,hmu,CharTwo.add_self_eq_zero])
    simpa only [ha v m, hc v m, am, cm, add_zero] using hh
  rcases bit (m ⬝ᵥ w) with e|e
  · have hh := good (w+z) (by rw [dotProduct_add,e,mz,zero_add])
    rw [hb,hd,mul_add,mul_add,good z mz] at hh
    exact add_right_cancel hh
  · exact good w e

theorem two_samples (ha : AdditiveOn a) {v : V} (hv : a v = 1) :
    ∃ x y z : V, a x = 1 ∧ a y = 1 ∧ x ⬝ᵥ z = 1 ∧ y ⬝ᵥ z = 0 := by
  obtain ⟨m,z,am,_,mz⟩ := kernel ha ha
  have am' : a (v+m) = 1 := by rw [ha,am,add_zero,hv]
  rcases bit (v ⬝ᵥ z) with e|e
  · exact ⟨v+m,v,z,am',hv,by rw [add_dotProduct,e,mz,zero_add],e⟩
  · exact ⟨v,v+m,z,hv,am',e,by rw [add_dotProduct,e,mz,CharTwo.add_self_eq_zero]⟩

theorem interpolate (ha : AdditiveOn a) {v : V} (hv : a v = 1) :
    ∃ (x y : V) (f g : V →+ V), a x = 1 ∧ a y = 1 ∧
      (∀ w, x ⬝ᵥ f w = 0) ∧ (∀ w, y ⬝ᵥ g w = 0) ∧ ∀ w, f w + g w = w := by
  obtain ⟨x,y,z,hx,hy,xz,yz⟩ := two_samples ha hv
  let g : V →+ V := {
    toFun w := (x ⬝ᵥ w) • z
    map_zero' := by simp
    map_add' := by intro u w; rw [dotProduct_add,add_smul] }
  let f := AddMonoidHom.id V + g
  refine ⟨x,y,f,g,hx,hy,?_,?_,?_⟩
  · intro w
    change x ⬝ᵥ (w + (x ⬝ᵥ w) • z) = 0
    rw [dotProduct_add]
    rcases bit (x ⬝ᵥ w) with e|e <;> simp [e,xz,CharTwo.add_self_eq_zero]
  · intro w
    change y ⬝ᵥ (x ⬝ᵥ w) • z = 0
    rcases bit (x ⬝ᵥ w) with e|e <;> simp [e,yz]
  · intro w
    exact funext fun i => CharTwo.add_cancel_right (w i) (g w i)

end Malcev.Words
