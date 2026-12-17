module
public import Malcev.FiniteRings
public import Malcev.TopSplit

/-! # Two repeated symbols witness rank two at every strict cut -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev.Words

open Token Poly
open scoped Classical

variable {t : Bool} {a : Word} {i k : ℕ}

def run (i k : ℕ) : Word := List.replicate k (free i)

@[simp] theorem length_run (i k : ℕ) : (run i k).length = k := List.length_replicate

theorem run_add (i m n : ℕ) : run i (m+n) = run i m ++ run i n :=
  List.replicate_add _ _ _

theorem letter_ne (h : (letter t i).cf a ≠ 0) : a = [free i] := by
  obtain ⟨x,rfl,_⟩ := degreeOne_ne h
  have e : x = free i := by simpa [letter_cf] using h
  rw [e]

theorem power_ne (h : (letter t i ^ k).cf a ≠ 0) : a = run i k := by
  induction k generalizing a with
  | zero => rw [pow_zero] at h; exact unit_ne h
  | succ k ih =>
    rw [pow_succ'] at h
    obtain ⟨x,y,rfl,hx,hy⟩ := Poly.split h
    rw [letter_ne hx, ih hy, run, run, List.replicate_succ]
    rfl

theorem power_height (t : Bool) (i k : ℕ) : ht (letter t i ^ k) = k+1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have e := letter_height t i
    have := ht_mul_eq (show 0 < ht (letter t i ^ k) by omega) (show 0 < ht (letter t i) by omega)
    omega

theorem power_cf (t : Bool) (i k : ℕ) (a : Word) :
    (letter t i ^ k).cf a = if a = run i k then 1 else 0 := by
  by_cases h : a = run i k
  · rw [h,ite_eq_left rfl]
    obtain ⟨w,hw,_⟩ := top (f := letter t i ^ k) (nz_of_ht (by rw [power_height]; omega))
    rw [← power_ne hw]
    exact bit_one hw
  · rw [ite_eq_right h]
    exact by_contra fun e => h (power_ne e)

theorem legal_run (t : Bool) (i k : ℕ) : Legal t (run i k) :=
  (letter t i ^ k).valid _ (by rw [power_cf, ite_eq_left rfl]; exact one_ne_zero)

theorem runs_legal (t : Bool) (i j m n : ℕ) : Legal t (run i m ++ run j n) := by
  by_contra h
  obtain ⟨d,_,l,_,v,_,e,_⟩ := boundary (legal_run t i m) (legal_run t j n) h
  have g : U l v ∈ run i m := by rw [e]; simp
  simp [run, U] at g

def doubleRun (t : Bool) (k : ℕ) := letter t 0 ^ k + letter t 1 ^ k

theorem runs_left (t : Bool) (hk : 0 < k) : (doubleRun t k).cf (run 0 k) = 1 := by
  simp [doubleRun, power_cf, run, List.replicate_inj, hk.ne']

theorem runs_right (t : Bool) (hk : 0 < k) : (doubleRun t k).cf (run 1 k) = 1 := by
  simp [doubleRun, power_cf, run, List.replicate_inj, hk.ne']

theorem mixed (t : Bool) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (doubleRun t (m+n)).cf (run 0 m ++ run 1 n) = 0 := by
  have x : free 0 ∈ run 0 m ++ run 1 n :=
    List.mem_append_left _ (List.mem_replicate.mpr ⟨hm.ne',rfl⟩)
  have y : free 1 ∈ run 0 m ++ run 1 n :=
    List.mem_append_right _ (List.mem_replicate.mpr ⟨hn.ne',rfl⟩)
  have e₀ : run 0 m ++ run 1 n ≠ run 0 (m+n) := by
    intro e
    rw [e] at y
    simp [run] at y
  have e₁ : run 0 m ++ run 1 n ≠ run 1 (m+n) := by
    intro e
    rw [e] at x
    simp [run] at x
  rw [doubleRun,add_cf,power_cf,power_cf,ite_eq_right e₀, ite_eq_right e₁,zero_add]

theorem double_height (t : Bool) (hk : 0 < k) : ht (doubleRun t k) = k+1 := by
  apply Nat.le_antisymm
  · exact ht_add (power_height _ _ _).le (power_height _ _ _).le
  · have := mass_of (show (doubleRun t k).cf (run 0 k) ≠ 0 by rw [runs_left t hk]; exact one_ne_zero)
    rwa [length_run] at this

end Malcev.Words
