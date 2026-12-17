module
public import Malcev.Splice

/-!
# Lifting scalar comparisons through a projection

A single entry sees at most two labels. The only way two labels can
cancel up to a scalar is that they are identical.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev
open Matrix

variable {T R I J : Type} [Ring T] [Ring R] {A : T → Prop} {φ : T →+* R}

theorem Scalar.map (φ : T →+* R) {x : T} (h : Scalar x) : Scalar (φ x) := by
  rcases h with rfl | rfl <;> simp

theorem Scalar.preimage (φ : T →+* R) {x : R} (h : Scalar x) :
    ∃ y, Scalar y ∧ φ y = x := by
  rcases h with rfl | rfl
  · exact ⟨0, scalar_zero, map_zero _⟩
  · exact ⟨1, scalar_one, map_one _⟩

theorem Constant.map (φ : T →+* R) {B : Matrix I J T} (h : Constant B) :
    Constant (B.map φ) := fun i j => (h i j).map φ

theorem Constant.preimage (φ : T →+* R) {B : Matrix I J R} (h : Constant B) :
    ∃ C : Matrix I J T, Constant C ∧ C.map φ = B := by
  choose f hf ef using fun i j => (h i j).preimage φ
  exact ⟨Matrix.of f, hf, Matrix.ext ef⟩

theorem Scalar.reflect [Nontrivial R] (φ : T →+* R) {x y : T}
    (hx : Scalar x) (hy : Scalar y) (h : φ x = φ y) : x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

theorem Constant.reflect [Nontrivial R] (φ : T →+* R) {B C : Matrix I J T}
    (hb : Constant B) (hc : Constant C) (h : B.map φ = C.map φ) : B = C :=
  Matrix.ext fun i j => (hb i j).reflect φ (hc i j) (congrFun (congrFun h i) j)

variable [Scale R]

structure Alphabet (A : T → Prop) (φ : T →+* R) : Prop where
  letters : ∀ {x}, A x → Letter (φ x)
  separate : ∀ {x y}, A x → A y → Scalar (φ x + φ y) → x = y

namespace Alphabet

variable (H : Alphabet A φ)

def frame (B : Board A I) : Frame R I where
  x i := φ (B.x i)
  u := B.W.map φ
  fixed := B.fixed.map φ
  letters i := H.letters (B.allowed i)

theorem frame_full [DecidableEq I] (B : Board A I) :
    (H.frame B).full = B.X.map φ := by
  rw [Board.X, Matrix.map_add _ (map_add φ), Matrix.diagonal_map (map_zero φ)]
  rfl

variable [Nontrivial R] [CharP R 2] [CharP T 2]

include H

omit [CharP R 2] in
theorem lift_cell {x y a b t : T} (hx : A x) (hy : A y)
    (ha : Scalar a) (hb : Scalar b) (ht' : Scalar t) (h : φ (x*a+b*y) = φ t) :
    x*a+b*y = t := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rw [mul_zero, zero_mul, add_zero] at *
    exact scalar_zero.reflect φ ht' h
  · rw [mul_zero, one_mul, zero_add] at *
    exact False.elim ((H.letters hy).1.not_ge ((h.symm ▸ ht'.map φ : Scalar (φ y)).le))
  · rw [mul_one, zero_mul, add_zero] at *
    exact False.elim ((H.letters hx).1.not_ge ((h.symm ▸ ht'.map φ : Scalar (φ x)).le))
  · rw [mul_one, one_mul] at *
    have hs : Scalar (φ x + φ y) := by rw [← map_add, h]; exact ht'.map φ
    rw [H.separate hx hy hs, CharTwo.add_self_eq_zero] at h ⊢
    exact scalar_zero.reflect φ ht' h

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem lift_link (B : Board A I) (F : Board A J) {C D : Matrix I J T}
    (hc : Constant C) (hd : Constant D)
    (h : (H.frame B).full * C.map φ + D.map φ * (H.frame F).full = 0) :
    B.X * C + D * F.X = 0 := by
  rw [frame_full, frame_full, ← Matrix.map_mul, ← Matrix.map_mul,
    ← Matrix.map_add _ (map_add φ)] at h
  ext i j
  have h' := congrFun (congrFun h i) j
  rw [Matrix.map_apply] at h'
  rw [Board.X, Board.X, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, Matrix.add_apply,
    Matrix.add_apply, diagonal_mul, mul_diagonal, add_add_add_comm, Matrix.zero_apply] at h' ⊢
  rw [map_add, CharTwo.add_eq_zero] at h'
  rw [CharTwo.add_eq_zero]
  exact H.lift_cell (B.allowed i) (F.allowed j) (hc i j) (hd i j)
    (((B.fixed.mul hc).add (hd.mul F.fixed)) i j) h'

end Alphabet
end Malcev
