module
public import Malcev.Comparison
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Bordered realizations

The inverse of the bordered matrix is recorded by its four blocks.
Single-entry outer matrices allow all computations to use matrix
multiplication, even over a noncommutative coefficient ring.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev

open Matrix

variable {T I J K L : Type}

def box (r : T) : Matrix Unit Unit T := Matrix.of fun _ _ => r

def entry (r : Matrix Unit Unit T) : T := r () ()

@[simp] theorem entry_box (r : T) : entry (box r) = r := rfl
@[simp] theorem box_entry (r : Matrix Unit Unit T) : box (entry r) = r := by
  ext i j
  rfl

theorem box_injective : Function.Injective (box : T → Matrix Unit Unit T) :=
  Function.LeftInverse.injective entry_box

variable [Ring T]

@[simp] theorem box_zero : box (0 : T) = 0 := rfl
@[simp] theorem box_one : box (1 : T) = 1 := by ext i j; rfl

theorem box_add (r s : T) : box (r+s) = box r + box s := rfl

theorem box_mul (r s : T) : box (r*s) = box r * box s := by
  ext i j
  simp [Matrix.mul_apply, box]

theorem Scalar.boxed {r : T} (h : Scalar r) : Constant (box r) := fun _ _ => h

namespace Constant

theorem zero : Constant (0 : Matrix I J T) := fun _ _ => scalar_zero

theorem one [DecidableEq I] : Constant (1 : Matrix I I T) := by
  intro i j
  rw [Matrix.one_apply]
  split <;> simp

theorem blocks {A : Matrix I J T} {B : Matrix I L T} {C : Matrix K J T} {D : Matrix K L T}
    (ha : Constant A) (hb : Constant B) (hc : Constant C) (hd : Constant D) :
    Constant (fromBlocks A B C D) := by
  rintro (i|k) (j|l)
  · exact ha i j
  · exact hb i l
  · exact hc k j
  · exact hd k l

theorem rows {A : Matrix I K T} {B : Matrix J K T}
    (ha : Constant A) (hb : Constant B) : Constant (fromRows A B) := by
  rintro (i|j) k
  · exact ha i k
  · exact hb j k

theorem cols {A : Matrix K I T} {B : Matrix K J T}
    (ha : Constant A) (hb : Constant B) : Constant (fromCols A B) := by
  rintro k (i|j)
  · exact ha k i
  · exact hb k j

end Constant

/-- Internal labels come from a given alphabet. All wiring is binary. -/
structure Board (A : T → Prop) (I : Type) where
  x : I → T
  allowed : ∀ i, A (x i)
  W : Matrix I I T
  fixed : Constant W
  u : Matrix I Unit T
  inBit : Constant u
  v : Matrix Unit I T
  outBit : Constant v

variable {A : T → Prop} {r s : T}

def Board.X [DecidableEq I] (B : Board A I) : Matrix I I T := diagonal B.x + B.W

/-- A certificate for both inverse equations on the border. -/
structure Circuit (A : T → Prop) (r : T) (I : Type) [Fintype I] [DecidableEq I]
    extends Board A I where
  P : Matrix Unit I T
  Q : Matrix I Unit T
  D : Matrix I I T
  px : P * toBoard.X = box r * v
  pu : P * u = 1
  xq : toBoard.X * Q = u * box r
  vq : v * Q = 1
  xd : toBoard.X * D = 1 + u * P
  dx : D * toBoard.X = 1 + Q * v
  du : D * u = 0
  vd : v * D = 0

def Realized (A : T → Prop) (r : T) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I), Nonempty (Circuit A r I)

variable [CharP T 2]

namespace Circuit

def atom (h : A r) : Circuit A r Unit where
  toBoard := ⟨fun _ => r, fun _ => h, 0, .zero, 1, .one, 1, .one⟩
  P := 1
  Q := 1
  D := 0
  px := by
    change 1 * (diagonal (fun _ : Unit => r) + 0) = box r * 1
    rw [Matrix.one_mul, Matrix.mul_one, add_zero]
    ext i j
    rfl
  pu := Matrix.one_mul _
  xq := by
    change (diagonal (fun _ : Unit => r) + 0) * 1 = 1 * box r
    rw [Matrix.one_mul, Matrix.mul_one, add_zero]
    ext i j
    rfl
  vq := Matrix.one_mul _
  xd := by rw [Matrix.mul_zero]; exact (by rw [Matrix.one_mul, mat_double])
  dx := by rw [Matrix.zero_mul]; exact (by rw [Matrix.mul_one, mat_double])
  du := Matrix.zero_mul _
  vd := Matrix.mul_zero _

variable [Fintype I] [DecidableEq I] (B : Circuit A r I)

omit [CharP T 2] in
include B in
theorem realized : Realized A r := ⟨I, inferInstance, inferInstance, ⟨B⟩⟩

def shift (h : Scalar s) : Circuit A (r+s) I where
  toBoard := { B.toBoard with
    W := B.W + B.u * box s * B.v
    fixed := B.fixed.add ((B.inBit.mul h.boxed).mul B.outBit) }
  P := B.P
  Q := B.Q
  D := B.D
  px := by
    change B.P * (diagonal B.x + (B.W + B.u * box s * B.v)) = _ * B.v
    rw [← add_assoc, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, B.pu,
      Matrix.one_mul, box_add, Matrix.add_mul]
    exact congrArg (· + box s * B.v) B.px
  pu := B.pu
  xq := by
    change (diagonal B.x + (B.W + B.u * box s * B.v)) * B.Q = B.u * _
    rw [← add_assoc, Matrix.add_mul, Matrix.mul_assoc, B.vq, Matrix.mul_one, box_add,
      Matrix.mul_add]
    exact congrArg (· + B.u * box s) B.xq
  vq := B.vq
  xd := by
    change (diagonal B.x + (B.W + B.u * box s * B.v)) * B.D = 1 + B.u * B.P
    rw [← add_assoc, Matrix.add_mul, Matrix.mul_assoc, B.vd, Matrix.mul_zero, add_zero]
    exact B.xd
  dx := by
    change B.D * (diagonal B.x + (B.W + B.u * box s * B.v)) = 1 + B.Q * B.v
    rw [← add_assoc, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      B.du, Matrix.zero_mul, Matrix.zero_mul, add_zero]
    exact B.dx
  du := B.du
  vd := B.vd

end Circuit

end Malcev
