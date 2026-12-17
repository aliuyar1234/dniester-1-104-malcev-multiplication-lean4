module
public import Malcev.Normalize
public import Mathlib.Algebra.CharP.Basic

/-! # Keeping the boundary conditions while normalizing -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev.Frame

open Matrix MulOpposite

variable {R I J K L : Type} [Ring R] [Scale R] [CharP R 2]
  [Fintype I] [DecidableEq I] {X : Frame R I}

theorem row_zero {P : Matrix K I R} (h : ∀ k i, ht ((P*X.full) k i) < ht (X.x i)) :
    P = 0 := by
  ext k i
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun t => ht (P k t))
    ⟨i, Finset.mem_univ i⟩
  by_contra hn
  have hp := Scale.pos (show P k i ≠ 0 from hn)
  have hb := hp.trans_le (hj i (Finset.mem_univ i))
  have hx := X.high j
  have hm := ht_mul_eq hb (Nat.zero_lt_of_lt hx)
  have hu := height_mul X.fixed k j (fun t => hj t (Finset.mem_univ t))
  have e := h k j
  rw [full, Matrix.mul_add, Matrix.add_apply, mul_diagonal, ht_add_of_lt (by omega)] at e
  omega

theorem col_zero {P : Matrix I K R} (h : ∀ i k, ht ((X.full*P) i k) < ht (X.x i)) :
    P = 0 := by
  ext i k
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun t => ht (P t k))
    ⟨i, Finset.mem_univ i⟩
  by_contra hn
  have hp := Scale.pos (show P i k ≠ 0 from hn)
  have hb := hp.trans_le (hj i (Finset.mem_univ i))
  have hx := X.high j
  have hm := ht_mul_eq (Nat.zero_lt_of_lt hx) hb
  have hu := mul_height X.fixed j k (fun t => hj t (Finset.mem_univ t))
  have e := h j k
  rw [full, Matrix.add_mul, Matrix.add_apply, diagonal_mul, ht_add_of_lt (by omega)] at e
  omega

variable [Fintype J] [DecidableEq J] {Y : Frame R J} {A B : Matrix I J R}

omit [DecidableEq I] in
theorem fix_left {P : Matrix K I R} {T : Matrix K J R} {C : Matrix I J R}
    (hp : Constant P) (ht' : Constant T) (e : P*A = T)
    (g : ∀ i j, ht ((A+C*Y.full) i j) < ht (Y.x j)) :
    P*(A+C*Y.full) = T := by
  have hz : P*C = 0 := by
    apply Y.row_zero
    intro k j
    have h := mul_height hp k j (A := A+C*Y.full) (n := ht (Y.x j)-1)
      (fun i => Nat.le_sub_one_of_lt (g i j))
    rw [Matrix.mul_add, e, ← Matrix.mul_assoc, Matrix.add_apply] at h
    have := Y.high j
    exact ht_rev_lt (by omega : ht (T k j + ((P*C)*Y.full) k j) < ht (Y.x j))
      ((ht' k j).le.trans_lt (Y.high j))
  rw [Matrix.mul_add, e, ← Matrix.mul_assoc, hz, Matrix.zero_mul, add_zero]

omit [DecidableEq J] in
theorem fix_right {Q : Matrix J L R} {T : Matrix I L R} {C : Matrix I J R}
    (hq : Constant Q) (ht' : Constant T) (e : B*Q = T)
    (g : ∀ i j, ht ((B+X.full*C) i j) < ht (X.x i)) :
    (B+X.full*C)*Q = T := by
  have hz : C*Q = 0 := by
    apply X.col_zero
    intro i k
    have h := height_mul hq i k (A := B+X.full*C) (n := ht (X.x i)-1)
      (fun j => Nat.le_sub_one_of_lt (g i j))
    rw [Matrix.add_mul, e, Matrix.mul_assoc, Matrix.add_apply] at h
    have := X.high i
    exact ht_rev_lt (by omega : ht (T i k + (X.full*(C*Q)) i k) < ht (X.x i))
      ((ht' i k).le.trans_lt (X.high i))
  rw [Matrix.add_mul, e, Matrix.mul_assoc, hz, Matrix.mul_zero, add_zero]

variable [Slide R]

theorem rigid (h : X.full * A + B * Y.full = 0) (g : X.Bounded Y A B 0) :
    Constant A ∧ Constant B := by
  let m := Mirror.opposite R
  let F : Side R I J :=
    ⟨X.x, X.u, B, X.high, fun i j => (g i j).2, fun i k => .sc (X.fixed i k)⟩
  let G : Side Rᵐᵒᵖ J I :=
    ⟨fun j => op (Y.x j), m.symm.turn Y.u, m.symm.turn A, Y.high,
      fun j i => (g i j).1, fun j k => .sc (m.symm.constant Y.fixed j k)⟩
  have hg : m.turn G.full = Y.full := by
    change m.turn (diagonal (fun j => op (Y.x j)) + m.symm.turn Y.u) = _
    rw [Mirror.turn_add, Mirror.turn_turn, Mirror.turn_diag]
    rfl
  have link : Link m F G := by
    unfold Link
    rw [hg, show G.b = m.symm.turn A from rfl, Mirror.turn_turn]
    change Constant (X.full * A + B * Y.full)
    rw [h]
    exact fun _ _ => scalar_zero
  obtain ⟨b, a⟩ := link.rigid (fun i => (X.letters i).2.1) (fun j => (Y.letters j).2.2)
  have := m.constant a
  rw [show G.b = m.symm.turn A from rfl, Mirror.turn_turn] at this
  exact ⟨this, b⟩

theorem compare {P : Matrix K I R} {Q : Matrix J L R} {T : Matrix K J R} {U : Matrix I L R}
    (hp : Constant P) (hq : Constant Q) (ht' : Constant T) (hu : Constant U)
    (h : X.full*A+B*Y.full = 0) (e : P*A = T) (f : B*Q = U) :
    ∃ A' B' : Matrix I J R, Constant A' ∧ Constant B' ∧
      X.full*A'+B'*Y.full = 0 ∧ P*A' = T ∧ B'*Q = U := by
  obtain ⟨C, g⟩ := normalize h
  have h' := adjust h C
  obtain ⟨a,b⟩ := rigid h' g
  exact ⟨_, _, a, b, h', fix_left hp ht' e (fun i j => (g i j).1),
    fix_right hq hu f (fun i j => (g i j).2)⟩

end Malcev.Frame
