module
public import Malcev.Corners

/-! # A choice compatible with both row systems -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev

open Matrix
open scoped Classical

variable {R S I J : Type} [Ring R] [Ring S] [Scale R] [Scale S] [CharP R 2] [CharP S 2]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X : Side R I J} {Y : Side S J I} {d : ℕ}

structure Match (m : Mirror R S) (p : Pivot X d) (q : Pivot Y d) where
  stage : Stage m X Y d
  z : Matrix (X.Sel d) (Y.Sel d) R
  v : Matrix (Y.Sel d) (X.Sel d) S
  balance : z + m.turn v = p.overlap m q
  zb : ∀ i j, ht (z i j) ≤ d
  vb : ∀ j i, ht (v j i) ≤ d
  left : ∀ (i : X.Sel d) (j : Y.Sel d), ht (p.column m q (m.turn v) i j) < ht (p.b i)
  right : ∀ (j : Y.Sel d) (i : X.Sel d), ht (q.column m.symm p (m.symm.turn z) j i) < ht (q.b j)

namespace Stage

variable {m : Mirror R S} (a : Stage m X Y d)
include a

theorem match_pivots [Slide R] (p : Pivot X d) (q : Pivot Y d) : Nonempty (Match m p q) := by
  choose w hw hb ha using fun i j => p.choose_cell q a i j
  let W := Matrix.of w
  let Z := p.overlap m q + W
  refine ⟨a, Z, m.symm.turn W, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Z
    rw [Mirror.turn_turn, mat_cancel']
  · intro i j
    exact ht_add (a.overlap_bound p q i j) (hw i j)
  · intro j i
    rw [Mirror.turn_apply, m.symm.height]
    exact hw i j
  · intro i j
    rw [Mirror.turn_turn, p.column_at]
    exact hb i j
  · intro j i
    rw [← m.height (q.column _ _ _ _ _), p.turn_column]
    exact ha i j

end Stage

namespace Match

variable {m : Mirror R S} {p : Pivot X d} {q : Pivot Y d}
  (c : Match m p q)

def symm : Match m.symm q p where
  stage := c.stage.symm
  z := c.v
  v := c.z
  balance := by
    have e := congrArg m.symm.turn c.balance
    rw [Mirror.turn_add, Mirror.turn_turn', add_comm] at e
    exact e.trans (q.turn_overlap m.symm p)
  zb := c.vb
  vb := c.zb
  left := c.right
  right := c.left

theorem symm_symm : c.symm.symm = c := rfl

def table : Matrix (I ⊕ X.Sel d) (J ⊕ Y.Sel d) R := p.coeffs m q c.z (m.turn c.v)

theorem linked :
    Constant (p.block * m.turn c.symm.table + c.table * m.turn q.block) := by
  have h := p.linked m q c.stage.link _ _ c.balance
  rw [Mirror.turn_turn'] at h
  exact h

end Match

namespace Pivot

variable (p : Pivot X d)

def label : (I ⊕ X.Sel d) → R
  | .inl i => if hi : X.cut d i then p.b ⟨i,hi⟩ else X.x i
  | .inr i => p.h i

end Pivot

end Malcev
