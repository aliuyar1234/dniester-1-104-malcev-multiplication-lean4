module
public import Malcev.Extras

/-! # Simultaneous division on the common rectangle -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev

open Matrix
open scoped Classical

variable {R S I J : Type} [Ring R] [Ring S] [Scale R] [Scale S] [CharP R 2] [CharP S 2]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {m : Mirror R S} {X : Side R I J} {Y : Side S J I} {d : ℕ}

namespace Pivot

variable (p : Pivot X d) (m : Mirror R S) (q : Pivot Y d)

theorem column_at (W : Matrix (X.Sel d) (Y.Sel d) R) (i : X.Sel d) (j : Y.Sel d) :
    p.column m q W i j = p.extra m q i j + p.b i * W i j := by
  rw [column, Matrix.add_apply, p.down_mul]

theorem turn_column (Z : Matrix (X.Sel d) (Y.Sel d) R) (i : X.Sel d) (j : Y.Sel d) :
    m.f (q.column m.symm p (m.symm.turn Z) j i) =
      m.f (q.extra m.symm p j i) + Z i j * m.f (q.b j) := by
  rw [q.column_at, map_add, m.mul, Mirror.turn_apply, Mirror.apply_back]

theorem corner_eq (a : Link m X Y)
    (Z W : Matrix (X.Sel d) (Y.Sel d) R) (h : Z+W = p.overlap m q)
    (i : X.Sel d) (j : Y.Sel d) :
    Scalar (((p.base * m.turn q.rest) i j + (p.rest * m.turn q.base) i j) +
       (p.column m q W i j * m.f (q.b j) + p.b i * m.f (q.column m.symm p (m.symm.turn Z) j i))) := by
  have h₀ := p.linked m q a Z W h (.inl i) (.inl j)
  have h₁ : (p.column m q W * m.turn q.down) i j =
      p.column m q W i j * m.f (q.b j) := by
    have := congrArg m.f (q.down_mul (m.symm.turn (p.column m q W)) j i.val)
    change m.turn _ i.val j.val = _ at this
    rw [Mirror.turn_mul, Mirror.turn_turn, m.mul, Mirror.turn_apply, Mirror.apply_back] at this
    exact this
  rw [block, block, coeffs, coeffs, Mirror.turn_blocks, Mirror.turn_blocks, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_add, fromBlocks_apply₁₁, Matrix.add_apply,
    Matrix.add_apply, Matrix.add_apply, p.down_mul, Mirror.turn_apply, h₁,
    add_add_add_comm, add_comm (p.b i * _)] at h₀
  exact h₀

theorem corner_low (i : X.Sel d) (j : Y.Sel d) :
    ht ((p.base * m.turn q.rest) i j + (p.rest * m.turn q.base) i j) <
      ht (p.b i) + ht (q.b j) - 1 := by
  have h := p.b_high i
  have g := q.b_high j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply ht_add_lt
  · apply ht_sum_lt (by omega)
    intro k _
    have he := ht_mul (p.base i k) (m.turn q.rest k j)
    rw [Mirror.turn_apply, m.height] at he
    have := p.base_lt i k
    have := q.rest_lt j k
    rw [Mirror.turn_apply]
    omega
  · apply ht_sum_lt (by omega)
    intro k _
    have he := ht_mul (p.rest i k) (m.turn q.base k j)
    rw [Mirror.turn_apply, m.height] at he
    have := p.rest_lt i k
    have := q.base_lt j k
    rw [Mirror.turn_apply]
    omega

variable {m}

theorem choose_cell [Slide R] (a : Stage m X Y d) (i : X.Sel d) (j : Y.Sel d) :
    ∃ z, ht z ≤ d ∧ ht (p.extra m q i j + p.b i * z) < ht (p.b i) ∧
      ht (m.f (q.extra m.symm p j i) + (p.overlap m q i j + z)*m.f (q.b j)) < ht (q.b j) := by
  have hp := p.b_high i
  have hq := q.b_high j
  have h := (p.corner_eq m q a.link (p.overlap m q) 0 (add_zero _) i j).le
  have v := ht_rev_lt (h.trans_lt (by omega : 1 < ht (p.b i)+ht (q.b j)-1)) (p.corner_low m q i j)
  rw [p.column_at, Matrix.zero_apply, mul_zero, add_zero, p.turn_column] at v
  have hq' : 0 < ht (m.f (q.b j)) := by rw [m.height]; omega
  rw [← m.height (q.b j)] at v
  obtain ⟨z, hz, he⟩ := joint_division (Nat.zero_lt_of_lt hp) hq' v
  refine ⟨z, ?_, hz, ?_⟩
  · have ht' := p.extra_lt m q i j
    have g := ht_rev_lt (hz.trans_le (by omega : ht (p.b i) ≤ ht (p.b i)+d)) ht'
    by_cases e : z = 0
    · simp [e]
    have := ht_mul_eq (Nat.zero_lt_of_lt hp) (Scale.pos e)
    omega
  · rw [m.height, add_assoc, ← add_mul] at he
    exact he

end Pivot

end Malcev
