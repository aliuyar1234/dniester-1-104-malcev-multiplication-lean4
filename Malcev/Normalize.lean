module
public import Malcev.Rigidity

/-! # Normalizing a comparison by a polynomial matrix -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev
open Matrix

structure Frame (R I : Type) [Ring R] [Scale R] where
  x : I → R
  u : Matrix I I R
  fixed : Constant u
  letters : ∀ i, Letter (x i)

variable {R I J K : Type} [Ring R] [Scale R]

theorem mul_height [Fintype J] {C : Matrix I J R} {A : Matrix J K R}
    (h : Constant C) (i : I) (k : K) {n : ℕ} (ha : ∀ j, ht (A j k) ≤ n) :
    ht ((C*A) i k) ≤ n := by
  rw [Matrix.mul_apply]
  apply ht_sum
  intro j _
  exact (ht_mul_of_le (h i j).le (ha j)).trans (by omega)

theorem height_mul [Fintype J] {A : Matrix I J R} {C : Matrix J K R}
    (h : Constant C) (i : I) (k : K) {n : ℕ} (ha : ∀ j, ht (A i j) ≤ n) :
    ht ((A*C) i k) ≤ n := by
  rw [Matrix.mul_apply]
  apply ht_sum
  intro j _
  exact (ht_mul_of_le (ha j) (h j k).le).trans (by omega)

namespace Frame

def full [DecidableEq I] (X : Frame R I) := diagonal X.x + X.u

theorem high (X : Frame R I) (i : I) : 1 < ht (X.x i) := (X.letters i).1

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X : Frame R I} {Y : Frame R J} {A B : Matrix I J R}

def Bounded (X : Frame R I) (Y : Frame R J) (A B : Matrix I J R) (n : ℕ) : Prop :=
  ∀ i j, ht (A i j) < ht (Y.x j) + n ∧ ht (B i j) < ht (X.x i) + n

variable [CharP R 2]

theorem bound_cell {n : ℕ} (h : X.full * A + B * Y.full = 0) (g : X.Bounded Y A B (n+1))
    (i : I) (j : J) :
    ht (X.x i * A i j + B i j * Y.x j) ≤ max (ht (X.x i)) (ht (Y.x j)) + n := by
  have e := congrFun (congrFun h i) j
  rw [full, full, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, Matrix.add_apply,
    Matrix.add_apply, diagonal_mul, mul_diagonal, add_add_add_comm, Matrix.zero_apply,
    CharTwo.add_eq_zero] at e
  rw [e]
  exact ht_add (mul_height X.fixed i j (fun k => by have := (g k j).1; omega))
    (height_mul Y.fixed i j (fun k => by have := (g i k).2; omega))

variable [Slide R]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem one_cell {x y a b : R} {n : ℕ} (hx : 1 < ht x) (hy : 1 < ht y)
    (ha : ht a ≤ ht y+n) (hb : ht b ≤ ht x+n)
    (h : ht (x*a+b*y) ≤ max (ht x) (ht y) + n) :
    ∃ z, ht z ≤ n+1 ∧ ht (a+z*y) < ht y+n ∧ ht (b+x*z) < ht x+n := by
  by_cases e : ht a < ht y+n ∧ ht b < ht x+n
  · exact ⟨0, by simp, by simpa using e.1, by simpa using e.2⟩
  have hn : Near (x*a) (b*y) := by
    by_cases k : ht a < ht y+n
    · apply Near.symm
      rw [Near, add_comm]
      have := ht_mul_eq (show 0 < ht b by omega) (Nat.zero_lt_of_lt hy)
      omega
    have := ht_mul_eq (Nat.zero_lt_of_lt hx) (show 0 < ht a by omega)
    unfold Near
    omega
  have he := (ht_tie hn).1
  obtain ⟨z, h₁, h₂⟩ := hn.symm.split (show ht x ≤ ht b by omega)
  have hz := ht_mul_eq (Nat.zero_lt_of_lt hx) (ht_prod_inputs h₁.symm.pos).2
  have eq := h₁.eq
  exact ⟨z, by omega, lt_of_lt_of_le h₂ ha, lt_of_lt_of_le h₁ hb⟩

theorem improve {n : ℕ} (h : X.full*A+B*Y.full = 0) (g : X.Bounded Y A B (n+1)) :
    ∃ C : Matrix I J R, X.Bounded Y (A+C*Y.full) (B+X.full*C) n := by
  have cells (i : I) (j : J) :=
    one_cell (a := A i j) (b := B i j) (n := n) (X.high i) (Y.high j)
      (by have := (g i j).1; omega) (by have := (g i j).2; omega) (bound_cell h g i j)
  choose z hz ha hb using cells
  let C := Matrix.of z
  refine ⟨C, fun i j => ?_⟩
  rw [full, full, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, Matrix.add_apply,
    Matrix.add_apply, Matrix.add_apply, diagonal_mul, mul_diagonal, ← add_assoc, ← add_assoc]
  constructor
  · exact ht_add_lt (ha i j) ((height_mul Y.fixed i j (n := n+1) (hz i)).trans_lt
      (by have := Y.high j; omega))
  · exact ht_add_lt (hb i j) ((mul_height X.fixed i j (n := n+1) (fun k => hz k j)).trans_lt
      (by have := X.high i; omega))

omit [Slide R] in
theorem adjust (h : X.full*A+B*Y.full = 0) (C : Matrix I J R) :
    X.full*(A+C*Y.full)+(B+X.full*C)*Y.full = 0 := by
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_add_add_comm, h, mat_double, add_zero]

theorem normalize_aux (h : X.full*A+B*Y.full = 0) {n : ℕ} (g : X.Bounded Y A B n) :
    ∃ C : Matrix I J R, X.Bounded Y (A+C*Y.full) (B+X.full*C) 0 := by
  induction n generalizing A B with
  | zero => exact ⟨0, by simpa using g⟩
  | succ n ih =>
    obtain ⟨C, e⟩ := improve h g
    obtain ⟨D, f⟩ := ih (adjust h C) e
    exact ⟨C+D, by rw [Matrix.add_mul, Matrix.mul_add, ← add_assoc, ← add_assoc]; exact f⟩

theorem normalize (h : X.full*A+B*Y.full = 0) :
    ∃ C : Matrix I J R, X.Bounded Y (A+C*Y.full) (B+X.full*C) 0 := by
  let f := fun ij : I × J => ht (A ij.1 ij.2) + ht (B ij.1 ij.2)
  apply normalize_aux h (n := Finset.univ.sup f + 1)
  intro i j
  have g : f (i,j) ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ (i,j))
  change ht (A i j) + ht (B i j) ≤ _ at g
  constructor <;> omega

end Frame
end Malcev
