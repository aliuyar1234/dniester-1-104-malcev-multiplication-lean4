module
public import Malcev.Leading
public import Mathlib.Data.Matrix.Block

/-! # Using the same row argument on both sides of a matrix equation -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev

open Matrix MulOpposite

variable {R S : Type} [Ring R] [Ring S] {I J K L : Type}

def Constant (X : Matrix I J R) : Prop := ∀ i j, Scalar (X i j)

theorem Constant.add [CharP R 2] {X Y : Matrix I J R}
    (h : Constant X) (g : Constant Y) : Constant (X+Y) :=
  fun i j => (h i j).add (g i j)

theorem Constant.mul [CharP R 2] [Fintype J] {X : Matrix I J R}
    {Y : Matrix J K R} (h : Constant X) (g : Constant Y) : Constant (X*Y) := by
  intro i k
  rw [Matrix.mul_apply]
  exact scalar_sum fun j _ => (h i j).mul (g j k)

theorem mat_double [CharP R 2] (X : Matrix I J R) : X + X = 0 := by
  ext
  exact CharTwo.add_self_eq_zero _

theorem mat_cancel [CharP R 2] (X Y : Matrix I J R) : X + (X+Y) = Y := by
  rw [← add_assoc, mat_double, zero_add]

theorem mat_cancel' [CharP R 2] (X Y : Matrix I J R) : X + Y + Y = X := by
  rw [add_assoc, mat_double, add_zero]

variable [Scale R] [Scale S]

/-- An additive equivalence which reverses multiplication and preserves height. -/
structure Mirror (R S : Type) [Ring R] [Ring S] [Scale R] [Scale S] where
  f : S ≃+ R
  one : f 1 = 1
  mul : ∀ a b, f (a*b) = f b * f a
  height : ∀ a, ht (f a) = ht a

namespace Mirror

def opposite (R : Type) [Ring R] [Scale R] : Mirror R Rᵐᵒᵖ where
  f := opAddEquiv.symm
  one := rfl
  mul _ _ := rfl
  height _ := rfl

variable (m : Mirror R S)

def symm : Mirror S R where
  f := m.f.symm
  one := m.f.symm_apply_eq.mpr m.one.symm
  mul a b := m.f.injective (by rw [m.f.apply_symm_apply, m.mul,
    m.f.apply_symm_apply, m.f.apply_symm_apply])
  height a := by rw [← m.height, m.f.apply_symm_apply]

@[simp] theorem symm_symm : m.symm.symm = m := rfl
@[simp] theorem apply_back (x : R) : m.f (m.symm.f x) = x := m.f.apply_symm_apply x
@[simp] theorem back_apply (y : S) : m.symm.f (m.f y) = y := m.f.symm_apply_apply y

attribute [simp] one height

theorem scalar {x : S} (h : Scalar x) : Scalar (m.f x) := by
  rcases h with rfl | rfl <;> simp

theorem near {x y : S} (h : Near x y) : Near (m.f x) (m.f y) := by
  rwa [Near, ← map_add, m.height, m.height]

theorem span {x : S} {f : J → S} (h : Span f x) :
    Span (fun j => m.f (f j)) (m.f x) := by
  induction h with
  | sc h => exact .sc (m.scalar h)
  | gen j => exact Span.gen (f := fun j => m.f (f j)) j
  | add _ _ ih ih' => rw [map_add]; exact ih.add ih'

def turn (A : Matrix I J S) : Matrix J I R := Matrix.of fun j i => m.f (A i j)

@[simp] theorem turn_apply (A : Matrix I J S) (j : J) (i : I) :
    m.turn A j i = m.f (A i j) := rfl

@[simp] theorem turn_turn (A : Matrix I J R) : m.turn (m.symm.turn A) = A := by
  ext; simp

@[simp] theorem turn_turn' (A : Matrix I J S) : m.symm.turn (m.turn A) = A := by
  ext; simp

@[simp] theorem turn_add (A B : Matrix I J S) : m.turn (A+B) = m.turn A + m.turn B := by
  ext; simp

@[simp] theorem turn_mul [Fintype J] (A : Matrix I J S) (B : Matrix J K S) :
    m.turn (A*B) = m.turn B * m.turn A := by
  ext; simp [Matrix.mul_apply, m.mul]

@[simp] theorem turn_blocks (A : Matrix I J S) (B : Matrix I K S) (C : Matrix L J S)
    (D : Matrix L K S) :
    m.turn (fromBlocks A B C D) = fromBlocks (m.turn A) (m.turn C) (m.turn B) (m.turn D) := by
  ext i j
  cases i <;> cases j <;> rfl

@[simp] theorem turn_zero : m.turn (0 : Matrix I J S) = 0 := by
  ext; simp

@[simp] theorem turn_one [DecidableEq I] : m.turn (1 : Matrix I I S) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h, eq_comm]

theorem constant {A : Matrix I J S} (h : Constant A) : Constant (m.turn A) :=
  fun i j => m.scalar (h j i)

end Mirror
end Malcev
