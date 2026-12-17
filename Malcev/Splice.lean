module
public import Malcev.Realization

/-! # Splicing two realizations with an arbitrary binary rectangle -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev.Circuit

open Matrix
variable {T I J : Type} [Ring T] [CharP T 2] {A : T → Prop} {r s : T}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (B : Circuit A r I) (F : Circuit A s J) {C : Matrix I J T}

def connect (h : Constant C) : Board A (I ⊕ J) where
  x := Sum.elim B.x F.x
  allowed := by rintro (i|j); exact B.allowed i; exact F.allowed j
  W := fromBlocks B.W C (F.u*B.v) F.W
  fixed := B.fixed.blocks h (F.inBit.mul B.outBit) F.fixed
  u := fromRows B.u 0
  inBit := B.inBit.rows .zero
  v := fromCols 0 F.v
  outBit := Constant.zero.cols F.outBit

theorem connect_X (h : Constant C) :
    (B.connect F h).X = fromBlocks B.X C (F.u * B.v) F.X := by
  change diagonal (Sum.elim B.x F.x) + fromBlocks B.W C (F.u*B.v) F.W = _
  rw [← fromBlocks_diagonal, fromBlocks_add, zero_add, zero_add]
  rfl

variable (C)

def rightRow := box r * F.P + B.P * C * F.D
def leftCol := B.Q * box s + B.D * C * F.Q
def bridge := B.Q * F.P + B.D * C * F.D
def val := r*s + entry (B.P*C*F.Q)

omit [CharP T 2] in
theorem box_val : box (B.val F C) = box r * box s + B.P*C*F.Q := by
  rw [val, box_add, box_mul, box_entry]

omit [CharP T 2] in
theorem row_u : B.rightRow F C * F.u = box r := by
  rw [rightRow, Matrix.add_mul, Matrix.mul_assoc, F.pu, Matrix.mul_one, Matrix.mul_assoc,
    F.du, Matrix.mul_zero, add_zero]

omit [CharP T 2] in
theorem v_col : B.v * B.leftCol F C = box s := by
  rw [leftCol, Matrix.mul_add, ← Matrix.mul_assoc, B.vq, Matrix.one_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, B.vd, Matrix.zero_mul, Matrix.zero_mul, add_zero]

omit [CharP T 2] in
theorem bridge_u : B.bridge F C * F.u = B.Q := by
  rw [bridge, Matrix.add_mul, Matrix.mul_assoc, F.pu, Matrix.mul_one, Matrix.mul_assoc,
    F.du, Matrix.mul_zero, add_zero]

omit [CharP T 2] in
theorem v_bridge : B.v * B.bridge F C = F.P := by
  rw [bridge, Matrix.mul_add, ← Matrix.mul_assoc, B.vq, Matrix.one_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, B.vd, Matrix.zero_mul, Matrix.zero_mul, add_zero]

theorem row_x : B.P*C + B.rightRow F C*F.X = box (B.val F C) * F.v := by
  rw [rightRow, Matrix.add_mul, Matrix.mul_assoc, F.px, Matrix.mul_assoc (B.P*C),
    F.dx, Matrix.mul_add, Matrix.mul_one, add_left_comm, mat_cancel, box_val, Matrix.add_mul,
    Matrix.mul_assoc, Matrix.mul_assoc (B.P*C)]
  simp only [Matrix.mul_assoc]

theorem x_col : B.X*B.leftCol F C + C*F.Q = B.u * box (B.val F C) := by
  rw [leftCol, Matrix.mul_add, ← Matrix.mul_assoc, B.xq, ← Matrix.mul_assoc B.X,
    ← Matrix.mul_assoc B.X, B.xd, Matrix.add_mul, Matrix.one_mul, Matrix.add_mul,
    add_comm (C*F.Q), add_assoc, mat_cancel', box_val, Matrix.mul_add]
  simp only [Matrix.mul_assoc]

theorem x_bridge : B.X * B.bridge F C + C*F.D = B.u * B.rightRow F C := by
  rw [bridge, Matrix.mul_add, ← Matrix.mul_assoc, B.xq, ← Matrix.mul_assoc B.X,
    ← Matrix.mul_assoc B.X, B.xd, Matrix.add_mul, Matrix.one_mul, Matrix.add_mul,
    add_comm (C*F.D), add_assoc, mat_cancel', rightRow, Matrix.mul_add]
  simp only [Matrix.mul_assoc]

theorem bridge_x : B.D*C + B.bridge F C * F.X = B.leftCol F C * F.v := by
  rw [bridge, Matrix.add_mul, Matrix.mul_assoc, F.px, Matrix.mul_assoc (B.D*C), F.dx,
    Matrix.mul_add, Matrix.mul_one, add_left_comm, mat_cancel, leftCol, Matrix.add_mul]
  simp only [Matrix.mul_assoc]

variable {C}

def splice (h : Constant C) : Circuit A (B.val F C) (I ⊕ J) where
  toBoard := B.connect F h
  P := fromCols B.P (B.rightRow F C)
  Q := fromRows (B.leftCol F C) F.Q
  D := fromBlocks B.D (B.bridge F C) 0 F.D
  px := by
    rw [connect_X, fromCols_mul_fromBlocks, ← Matrix.mul_assoc, row_u, B.px,
      mat_double, row_x]
    change _ = _ * fromCols 0 F.v
    rw [mul_fromCols, Matrix.mul_zero]
  pu := by
    change fromCols _ _ * fromRows B.u 0 = _
    rw [fromCols_mul_fromRows, B.pu, Matrix.mul_zero, add_zero]
  xq := by
    rw [connect_X, fromBlocks_mul_fromRows, Matrix.mul_assoc, v_col, F.xq, mat_double,
      x_col]
    change _ = fromRows B.u 0 * _
    rw [fromRows_mul, Matrix.zero_mul]
  vq := by
    change fromCols 0 F.v * fromRows _ _ = _
    rw [fromCols_mul_fromRows, F.vq, Matrix.zero_mul, zero_add]
  xd := by
    rw [connect_X, fromBlocks_multiply]
    change _ = 1 + fromRows B.u 0 * fromCols B.P (B.rightRow F C)
    rw [fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_add, Matrix.mul_zero,
      add_zero, B.xd, x_bridge, Matrix.mul_assoc F.u, B.vd, Matrix.mul_zero,
      Matrix.mul_zero, Matrix.mul_assoc F.u, v_bridge, F.xd, add_comm 1 (F.u*F.P)]
    simp only [Matrix.zero_mul, zero_add, add_zero, mat_cancel]
  dx := by
    rw [connect_X, fromBlocks_multiply]
    change _ = 1 + fromRows (B.leftCol F C) F.Q * fromCols 0 F.v
    rw [fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_add,
      ← Matrix.mul_assoc, bridge_u, B.dx, mat_cancel', bridge_x, ← Matrix.mul_assoc F.D,
      F.du, F.dx]
    simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]
  du := by
    change fromBlocks _ _ _ _ * fromRows B.u 0 = _
    rw [fromBlocks_mul_fromRows, B.du, Matrix.mul_zero, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, add_zero, fromRows_zero]
  vd := by
    change fromCols 0 F.v * fromBlocks _ _ _ _ = _
    rw [fromCols_mul_fromBlocks, F.vd, Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, add_zero, fromCols_zero]

end Malcev.Circuit
