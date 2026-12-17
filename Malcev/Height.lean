module
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.Abel

/-!
# The two-term condition

Height zero is reserved for zero. The height of a nonzero polynomial is
one more than its degree. This convention also handles empty sums.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev

section Scalars

variable {R : Type} [Ring R]

def Scalar (r : R) : Prop := r = 0 ∨ r = 1

@[simp] theorem scalar_zero : Scalar (0 : R) := .inl rfl
@[simp] theorem scalar_one : Scalar (1 : R) := .inr rfl

theorem Scalar.mul {x y : R} (a : Scalar x) (b : Scalar y) : Scalar (x*y) := by
  rcases a with rfl | rfl <;> simp [b]

variable [CharP R 2]

theorem Scalar.add {x y : R} (a : Scalar x) (b : Scalar y) : Scalar (x+y) := by
  rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> simp [CharTwo.add_self_eq_zero]

theorem scalar_sum {ι : Type} {f : ι → R} {s : Finset ι}
    (hf : ∀ i ∈ s, Scalar (f i)) : Scalar (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih (fun i hi => hf i (by simp [hi])))

theorem cross {a b c d : R} (h : a + b = c + d) : a + c = b + d := by
  rw [CharTwo.add_eq_iff_eq_add.mp h]
  rw [add_right_comm, add_assoc c, add_comm d c, ← add_assoc c, CharTwo.add_self_eq_zero,
    zero_add, add_comm]

end Scalars

/-- The filtration, including multiplicativity of the leading degree. -/
class Scale (R : Type) [Ring R] where
  ht : R → ℕ
  zero : ht 0 = 0
  one : ht 1 = 1
  pos : ∀ {x}, x ≠ 0 → 0 < ht x
  small : ∀ {x}, ht x ≤ 1 → Scalar x
  plus : ∀ x y, ht (x+y) ≤ max (ht x) (ht y)
  times : ∀ {x y}, x ≠ 0 → y ≠ 0 → ht (x*y) + 1 = ht x + ht y

export Scale (ht)

/-- If two products cancel at the top, slide a common leading factor
across their two cuts. -/
class Slide (R : Type) [Ring R] [Scale R] : Prop where
  step : ∀ {p a b q : R}, b ≠ 0 → ht b ≤ ht p →
    ht (p*a + b*q) < ht (p*a) →
    ∃ z, ht (p + b*z) < ht p ∧ ht (q + z*a) < ht q

variable {R : Type} [Ring R] [Scale R]
variable {x y z : R} {m n : ℕ}

@[simp] theorem ht_zero : ht (0 : R) = 0 := Scale.zero
@[simp] theorem ht_one : ht (1 : R) = 1 := Scale.one

@[simp] theorem ht_eq_zero : ht x = 0 ↔ x = 0 :=
  ⟨fun h => by by_contra hx; exact (Scale.pos hx).ne' h, fun h => h ▸ ht_zero⟩

theorem nz_of_ht (h : 0 < ht x) : x ≠ 0 := fun h' => h.ne' (ht_eq_zero.mpr h')

theorem Scalar.le (hx : Scalar x) : ht x ≤ 1 := by
  rcases hx with rfl | rfl <;> simp

theorem scalar_iff : Scalar x ↔ ht x ≤ 1 := ⟨Scalar.le, Scale.small⟩

theorem ht_add (hx : ht x ≤ n) (hy : ht y ≤ n) : ht (x+y) ≤ n :=
  (Scale.plus x y).trans (max_le hx hy)

theorem ht_add_lt (hx : ht x < n) (hy : ht y < n) : ht (x+y) < n :=
  lt_of_le_of_lt (Scale.plus x y) (max_lt hx hy)

theorem ht_mul (x y : R) : ht (x*y) ≤ ht x + ht y - 1 := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  have := Scale.times hx hy
  omega

theorem ht_mul_of_le (hx : ht x ≤ m) (hy : ht y ≤ n) : ht (x*y) ≤ m+n-1 :=
  (ht_mul x y).trans (by omega)

theorem ht_mul_eq (hx : 0 < ht x) (hy : 0 < ht y) :
    ht (x*y) + 1 = ht x + ht y := Scale.times (nz_of_ht hx) (nz_of_ht hy)

theorem ht_mul_pos (hx : 0 < ht x) (hy : 0 < ht y) : 0 < ht (x*y) := by
  have := ht_mul_eq hx hy
  omega

theorem ht_sum {ι : Type} {s : Finset ι} {f : ι → R}
    (hf : ∀ i ∈ s, ht (f i) ≤ n) : ht (∑ i ∈ s, f i) ≤ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ht_add (hf a (by simp)) (ih (fun i hi => hf i (by simp [hi])))

theorem ht_sum_lt {ι : Type} {s : Finset ι} {f : ι → R} (hn : 0 < n)
    (hf : ∀ i ∈ s, ht (f i) < n) : ht (∑ i ∈ s, f i) < n := by
  have : ht (∑ i ∈ s, f i) ≤ n-1 := ht_sum fun i hi => Nat.le_sub_one_of_lt (hf i hi)
  omega

variable [CharP R 2]

theorem ht_drop (h : ht (x+y) < ht x) : ht y = ht x := by
  have hy := Scale.plus x (x+y)
  have hx := Scale.plus (x+y) y
  rw [CharTwo.add_cancel_left] at hy
  rw [CharTwo.add_cancel_right] at hx
  omega

theorem ht_of_drop (h : ht (x+y) < n) (hx : n ≤ ht x) : ht y = ht x :=
  ht_drop (h.trans_le hx)

theorem ht_rev (h : ht (x+y) ≤ n) (hx : ht x ≤ n) : ht y ≤ n := by
  simpa only [CharTwo.add_cancel_left] using ht_add hx h

theorem ht_rev_lt (h : ht (x+y) < n) (hx : ht x < n) : ht y < n := by
  simpa only [CharTwo.add_cancel_left] using ht_add_lt hx h

theorem ht_add_of_lt (h : ht y < ht x) : ht (x+y) = ht x := by
  have h' : ht (x+(x+y)) < ht x := by rwa [CharTwo.add_cancel_left]
  exact ht_drop h'

theorem ht_add_of_gt (h : ht x < ht y) : ht (x+y) = ht y := by
  rw [add_comm]
  exact ht_add_of_lt h

omit [CharP R 2]

theorem ht_one_eq (h : ht x = 1) : x = 1 := by
  exact (Scale.small h.le).resolve_left (nz_of_ht (by omega))

theorem ht_left {a b : R} (ha : 0 < ht a) (h : ht (a*b) < ht a) : b = 0 := by
  by_contra hb
  have hb' := Scale.pos hb
  have := ht_mul_eq ha hb'
  omega

theorem ht_right {a b : R} (hb : 0 < ht b) (h : ht (a*b) < ht b) : a = 0 := by
  by_contra ha
  have ha' := Scale.pos ha
  have := ht_mul_eq ha' hb
  omega

end Malcev
