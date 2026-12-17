module
public import Mathlib.Algebra.SkewPolynomial.Basic
public import Mathlib.Algebra.Field.Basic

/-!
# Degree in a one-sided skew polynomial ring

Injectivity of the coefficient endomorphism will be enough. In
particular the argument applies to a nonperfect field with Frobenius.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev.Skew

open SkewPolynomial
variable {K : Type} [Field K] {f g : SkewPolynomial K} {m n i : ℕ}

def size (f : SkewPolynomial K) : ℕ := f.support.sup (· + 1)

theorem index_lt (h : i ∈ f.support) : i < size f :=
  Finset.le_sup (f := fun j => j+1) h

theorem highest (h : f ≠ 0) : ∃ m, size f = m+1 ∧ m ∈ f.support := by
  have ne : f.support.Nonempty := Finset.ne_empty_iff_nonempty.mp (by simpa using h)
  obtain ⟨m,hm,e⟩ := Finset.exists_mem_eq_sup f.support ne (· + 1)
  exact ⟨m,e,hm⟩

def coefficient (n : ℕ) : SkewPolynomial K →+ K where
  toFun f := f.coeff n
  map_zero' := rfl
  map_add' f g := coeff_add f g n

variable [MulSemiringAction (Multiplicative ℕ) K]

theorem formula (f g : SkewPolynomial K) (n : ℕ) :
    (f*g).coeff n = ∑ i ∈ f.support, ∑ j ∈ g.support,
      if n = i+j then f.coeff i * φ^[i] (g.coeff j) else 0 := by
  rw [SkewPolynomial.mul_def]
  change coefficient n _ = _
  simp only [sum_def, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact coeff_monomial

theorem vanishing (hf : size f = m+1) (hg : size g = n+1) (hi : m+n < i) :
    (f*g).coeff i = 0 := by
  rw [formula]
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro b hb
  have := index_lt ha
  have := index_lt hb
  exact ite_eq_right (by omega)

theorem leading (hf : size f = m+1) (hg : size g = n+1)
    (hm : m ∈ f.support) (hn : n ∈ g.support) :
    (f*g).coeff (m+n) = f.coeff m * φ^[m] (g.coeff n) := by
  rw [formula, Finset.sum_eq_single_of_mem m hm]
  · rw [Finset.sum_eq_single_of_mem n hn]
    · exact ite_eq_left rfl
    · intro j _ hj
      exact ite_eq_right (by omega)
  · intro i hi ne
    apply Finset.sum_eq_zero
    intro j hj
    have := index_lt hi
    have := index_lt hj
    exact ite_eq_right (by omega)

theorem iter_ne {x : K} (h : x ≠ 0) (n : ℕ) : φ^[n] x ≠ 0 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro e
    have eq := map_mul (φ : K →+* K) (φ^[n] x) (φ^[n] x)⁻¹
    rw [mul_inv_cancel₀ ih, map_one, e, zero_mul] at eq
    exact one_ne_zero eq

theorem domain : NoZeroDivisors (SkewPolynomial K) where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro f g e
    by_contra! h
    obtain ⟨m,hf,hm⟩ := highest h.1
    obtain ⟨n,hg,hn⟩ := highest h.2
    have eq := leading hf hg hm hn
    rw [e, coeff_zero] at eq
    exact mul_ne_zero (mem_support_iff.mp hm) (iter_ne (mem_support_iff.mp hn) m) eq.symm

theorem reduce (hf : size f = m+1) (hg : size g = n+1)
    (hm : m ∈ f.support) (hn : n ∈ g.support) (le : n ≤ m) :
    ∃ q : SkewPolynomial K, size (f-q*g) < size f := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le le
  let c := f.coeff (n+j) / φ^[j] (g.coeff n)
  have hne := iter_ne (mem_support_iff.mp hn) j
  have hc : c ≠ 0 := div_ne_zero (mem_support_iff.mp hm) hne
  let q := monomial j c
  have hj : j ∈ q.support := by simp [q,hc]
  have hq : size q = j+1 := by simp [q,size,hc]
  have eq : (q*g).coeff (n+j) = f.coeff (n+j) := by
    rw [add_comm n j, leading hq hg hj hn, add_comm j n]
    simp only [q,coeff_monomial,ite_true,c,div_mul_cancel₀ _ hne]
  refine ⟨q,?_⟩
  rw [hf]
  apply Nat.lt_succ_of_le
  apply Finset.sup_le
  intro i hi
  have h := mem_support_iff.mp hi
  rw [coeff_sub] at h
  by_contra! hgt
  by_cases e : i = n+j
  · rw [e,eq,sub_self] at h
    exact h rfl
  have fz : f.coeff i = 0 := by
    by_contra nz
    have := index_lt (mem_support_iff.mpr nz)
    omega
  rw [fz, vanishing hq hg (by omega : j+n < i), sub_self] at h
  exact h rfl

end Malcev.Skew
