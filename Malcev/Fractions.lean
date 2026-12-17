module
public import Malcev.SkewDegree
public import Mathlib.RingTheory.OreLocalization.OreSet
public import Mathlib.RingTheory.OreLocalization.Ring

/-! # A left division algorithm gives a division ring of fractions -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev.Skew

open SkewPolynomial OreLocalization
open scoped nonZeroDivisors

variable {K : Type} [Field K] [MulSemiringAction (Multiplicative ℕ) K]

def Common (f g : SkewPolynomial K) : Prop :=
  ∃ a b : SkewPolynomial K, a ≠ 0 ∧ b ≠ 0 ∧ a*f = b*g

theorem Common.symm {f g : SkewPolynomial K} (h : Common f g) : Common g f := by
  obtain ⟨a,b,ha,hb,e⟩ := h
  exact ⟨b,a,hb,ha,e.symm⟩

theorem sorted {n : ℕ} (ih : ∀ f g : SkewPolynomial K,
    size f + size g < n → f ≠ 0 → g ≠ 0 → Common f g)
    {f g : SkewPolynomial K} (hn : size f + size g = n) (hf : f ≠ 0) (hg : g ≠ 0)
    (hle : size g ≤ size f) : Common f g := by
  have : NoZeroDivisors (SkewPolynomial K) := domain
  obtain ⟨i,ef,hi⟩ := highest hf
  obtain ⟨j,eg,hj⟩ := highest hg
  obtain ⟨q,hq⟩ := reduce ef eg hi hj (by omega)
  by_cases h : f-q*g = 0
  · have e := sub_eq_zero.mp h
    refine ⟨1,q,one_ne_zero,?_,by rwa [one_mul]⟩
    exact fun hq' => hf (by rw [e,hq',zero_mul])
  obtain ⟨a,b,ha,_,e⟩ := ih (f-q*g) g (by omega) h hg
  have eq : a*f = (b+a*q)*g := by
    rw [mul_sub] at e
    rw [add_mul,mul_assoc,← e,sub_add_cancel]
  exact ⟨a,b+a*q,ha,fun h' => mul_ne_zero ha hf (by rw [eq,h',zero_mul]),eq⟩

theorem common (f g : SkewPolynomial K) (hf : f ≠ 0) (hg : g ≠ 0) : Common f g := by
  generalize he : size f + size g = n
  induction n using Nat.strong_induction_on generalizing f g with
  | ind n ih =>
    have rec' (x y : SkewPolynomial K) (lt : size x + size y < n) (hx : x ≠ 0)
        (hy : y ≠ 0) : Common x y := ih _ lt x y hx hy rfl
    rcases le_total (size g) (size f) with le|le
    · exact sorted rec' he hf hg le
    · exact (sorted rec' (by rw [add_comm,he]) hg hf le).symm

theorem ore : Nonempty (OreSet (nonZeroDivisors (SkewPolynomial K))) := by
  have : NoZeroDivisors (SkewPolynomial K) := domain
  apply nonempty_oreSet_iff_of_noZeroDivisors.mpr
  intro f g
  by_cases hf : f = 0
  · exact ⟨0,1,by rw [hf,mul_zero,zero_mul]⟩
  obtain ⟨a,b,ha,_,e⟩ := common f g hf (mem_nonZeroDivisors_iff_ne_zero.mp g.property)
  exact ⟨b,⟨a,mem_nonZeroDivisors_iff_ne_zero.mpr ha⟩,e⟩

theorem embed (K : Type) [Field K] [MulSemiringAction (Multiplicative ℕ) K] :
    ∃ (D : Type) (_ : DivisionRing D) (f : SkewPolynomial K →+* D), Function.Injective f := by
  have : NoZeroDivisors (SkewPolynomial K) := domain
  obtain ⟨o⟩ := ore (K := K)
  exact ⟨OreLocalization (nonZeroDivisors (SkewPolynomial K)) (SkewPolynomial K),
    inferInstance, numeratorRingHom, numeratorHom_inj (fun _ h => h.1)⟩

end Malcev.Skew
