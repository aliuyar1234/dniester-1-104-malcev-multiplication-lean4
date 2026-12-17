module
public import Malcev.Pieces

/-! # A simultaneous elementary expansion of the two matrices -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev

open Matrix
open scoped Classical

section Algebra

variable {R I J M N : Type} [Ring R] [CharP R 2]
  [Fintype I] [Fintype J] [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]

theorem expand_matrices
    (X : Matrix I I R) (Y : Matrix J J R) (A B : Matrix I J R)
    (b : Matrix I M R) (a : Matrix N J R)
    (H : Matrix M I R) (G : Matrix J N R)
    (t : Matrix M J R) (s : Matrix I N R)
    (Z W : Matrix M N R) (link : Z + W = H*s + t*G) :
    fromBlocks X b H 1 * fromBlocks A s (H*A+t*Y+Z*a) W +
      fromBlocks B (B*G+X*s+b*W) t Z * fromBlocks Y G a 1 =
    fromBlocks ((X+b*H)*(A+s*a)+(B+b*t)*(Y+G*a)) 0 0 0 := by
  rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
  congr 1
  · calc
      _ = X*A + b*(H*A) + b*(t*Y) + B*Y + (B*G)*a + (X*s)*a + b*(Z+W)*a := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
        abel
      _ = _ := by
        rw [link]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
        abel
  · rw [Matrix.mul_one]
    calc
      _ = (B*G+X*s+b*W) + (B*G+X*s+b*W) := by abel
      _ = 0 := mat_double _
  · rw [Matrix.one_mul]
    calc
      _ = (H*A+t*Y+Z*a) + (H*A+t*Y+Z*a) := by abel
      _ = 0 := mat_double _
  · rw [Matrix.one_mul, Matrix.mul_one]
    calc
      _ = (Z+W) + (H*s+t*G) := by abel
      _ = 0 := by rw [link, mat_double]

end Algebra

namespace Pivot

variable {R S I J : Type} [Ring R] [Ring S] [Scale R] [Scale S] [CharP R 2] [CharP S 2]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X : Side R I J} {Y : Side S J I} {d : ℕ}
  (p : Pivot X d) (m : Mirror R S) (q : Pivot Y d)

/-- The leading terms on a common cut cancel in this matrix. -/
def overlap : Matrix (X.Sel d) (Y.Sel d) R :=
  p.H * m.turn q.t + p.t * m.turn q.H

/-- The new coefficients on the old rows before the final division. -/
def extra : Matrix I (Y.Sel d) R :=
  p.rest * m.turn q.H + p.base * m.turn q.t

def column (W : Matrix (X.Sel d) (Y.Sel d) R) : Matrix I (Y.Sel d) R :=
  p.extra m q + p.down * W

def coeffs (Z W : Matrix (X.Sel d) (Y.Sel d) R) :
    Matrix (I ⊕ X.Sel d) (J ⊕ Y.Sel d) R :=
  fromBlocks p.rest (p.column m q W) p.t Z

theorem turn_overlap : m.turn (q.overlap m.symm p) = p.overlap m q := by
  simp only [overlap, Mirror.turn_add, Mirror.turn_mul, Mirror.turn_turn, add_comm]

theorem turn_extra : m.turn (q.extra m.symm p) =
    p.H * m.turn q.rest + p.t * m.turn q.base := by
  simp only [extra, Mirror.turn_add, Mirror.turn_mul, Mirror.turn_turn]

omit [Fintype J] [DecidableEq J] in
theorem restore : p.base + p.down * p.H = X.full := mat_cancel' _ _

omit [Fintype J] [DecidableEq J] in
theorem recover : p.rest + p.down * p.t = X.b := mat_cancel' _ _

theorem expand (Z W : Matrix (X.Sel d) (Y.Sel d) R) (e : Z+W = p.overlap m q) :
    p.block * m.turn (q.coeffs m.symm p (m.symm.turn W) (m.symm.turn Z)) +
      p.coeffs m q Z W * m.turn q.block =
    fromBlocks (X.full * m.turn Y.b + X.b * m.turn Y.full) 0 0 0 := by
  simp only [block, coeffs, column, Mirror.turn_blocks, Mirror.turn_add, Mirror.turn_mul,
    Mirror.turn_turn, Mirror.turn_one, turn_extra]
  have ea := congrArg m.turn q.recover
  have ey := congrArg m.turn q.restore
  simp only [Mirror.turn_add, Mirror.turn_mul] at ea ey
  unfold extra
  rw [expand_matrices _ _ _ _ _ _ _ _ _ _ _ _ e, p.restore, p.recover, ea, ey]

theorem linked (a : Link m X Y) (Z W : Matrix (X.Sel d) (Y.Sel d) R)
    (e : Z+W = p.overlap m q) :
    Constant (p.block * m.turn (q.coeffs m.symm p (m.symm.turn W) (m.symm.turn Z)) +
      p.coeffs m q Z W * m.turn q.block) := by
  rw [p.expand m q Z W e]
  rintro (i|i) (j|j)
  · exact a i j
  all_goals exact scalar_zero

end Pivot
end Malcev
