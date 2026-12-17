module
public import Malcev.Alignment

/-! # Height estimates for the extra columns -/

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

theorem rest_error (i : I) (j : Y.Sel d) :
    Span (p.rest i) ((p.rest * m.turn q.H) i j + p.rest i j * m.f (q.h j)) := by
  have e : (p.rest * m.turn q.across) i j = p.rest i j * m.f (q.h j) := by
    have := congrArg m.f (q.across_mul (m.symm.turn p.rest) j i)
    change m.turn _ i j = _ at this
    rw [Mirror.turn_mul, Mirror.turn_turn, m.mul, Mirror.turn_apply, Mirror.apply_back] at this
    exact this
  rw [H, Mirror.turn_add, Matrix.mul_add, Matrix.add_apply, e, add_right_comm,
    CharTwo.add_self_eq_zero, zero_add, Matrix.mul_apply]
  exact Span.sum fun k _ => (Span.gen (f := p.rest i) k).mul_sc (m.constant q.cs k j)

theorem extra_lt (i : X.Sel d) (j : Y.Sel d) :
    ht (p.extra m q i j) < ht (p.b i) + d := by
  rw [extra, Matrix.add_apply]
  have hb := p.b_high i
  have hd := p.pos
  apply ht_add_lt
  · apply ht_rev_lt (x := p.rest i j * m.f (q.h j))
    · rw [add_comm]
      exact (p.span_lt i (p.rest_error m q i j)).trans_le (by omega)
    have h := ht_mul (p.rest i j) (m.f (q.h j))
    rw [m.height, q.hh] at h
    have := p.rest_lt i j
    omega
  rw [Matrix.mul_apply]
  apply ht_sum_lt (by omega)
  intro k _
  have := ht_mul_of_le (p.base_lt i k).le (m.constant q.ts k j).le
  omega

end Pivot

namespace Stage

variable (a : Stage m X Y d)
include a

omit [CharP S 2] in
theorem no_collision (i : I) (j : Y.Sel d) (e : ¬ Y.tight d j i)
    (h : 0 < ht (X.b i j)) : ht (X.b i j)+d < ht (X.x i) := by
  by_contra! ge
  have hy := j.property.size
  have hg := j.property.high
  have hp := a.pos
  have cap : X.cap d i ≤ ht (X.b i j) := by unfold Side.cap; omega
  have mul := ht_mul_eq h (show 0 < ht (m.f (Y.x j)) by rw [m.height]; omega)
  rw [m.height] at mul
  have small := a.drop i j
  rw [add_comm] at small
  have hl : ht (X.b i j * m.f (Y.x j) + X.x i * m.f (Y.b j i)) <
      ht (X.b i j * m.f (Y.x j)) := by omega
  have eq := (ht_tie hl).1
  rw [m.height, m.height] at eq
  exact e (a.right.at_top j.property (by omega))

variable (p : Pivot X d) (q : Pivot Y d)

theorem lone_terms {i : I} (hi : ¬ X.cut d i) (j : Y.Sel d) :
    ht (X.b i j * m.f (q.h j) + X.x i * m.f (q.t j i)) < ht (X.x i) := by
  by_cases e : Y.tight d j i
  · have h := a.symm.meet_single q j i e hi
    have h' := (m.near h).symm
    rw [Mirror.apply_back] at h'
    rw [(a.symm.single e hi).1, one_mul, q.t_on _ _ e, m.one, mul_one, add_comm]
    exact h'
  rw [q.t_off _ _ e, map_zero, mul_zero, add_zero]
  by_cases h : X.b i j = 0
  · rw [h, zero_mul, ht_zero]
    exact Nat.zero_lt_of_lt (X.high i)
  have := a.no_collision i j e (Scale.pos h)
  have u := ht_mul (X.b i j) (m.f (q.h j))
  rw [m.height, q.hh] at u
  omega

theorem extra_out {i : I} (hi : ¬ X.cut d i) (j : Y.Sel d) :
    ht (p.extra m q i j) < ht (X.x i) := by
  have hh := X.high i
  have hb : ht ((p.rest * m.turn q.H) i j + X.b i j * m.f (q.h j)) < ht (X.x i) := by
    have hr := p.rest_error m q i j
    rw [p.rest_out hi] at hr
    have := hr.bound (n := ht (X.x i)-1) (by omega)
      (fun k => by rw [p.rest_out hi]; exact Nat.le_sub_one_of_lt (X.low i k))
    omega
  have hbase : (p.base * m.turn q.t) i j =
      X.x i * m.f (q.t j i) + (X.u * m.turn q.t) i j := by
    calc
      _ = (X.full * m.turn q.t) i j := by simp only [Matrix.mul_apply, p.base_out hi]
      _ = _ := by rw [Side.full, Matrix.add_mul, Matrix.add_apply, diagonal_mul]; rfl
  have hu : ht ((X.u * m.turn q.t) i j) < ht (X.x i) := by
    rw [Matrix.mul_apply]
    apply ht_sum_lt (by omega)
    intro k _
    have := ht_mul_of_le (a.left.ub i k) (m.constant q.ts k j).le
    have := X.cap_lt a.pos i
    omega
  rw [Pivot.extra, Matrix.add_apply, hbase, ← add_assoc]
  refine ht_add_lt ?_ hu
  have h := ht_add_lt hb (a.lone_terms q hi j)
  rwa [← add_assoc, CharTwo.add_cancel_right] at h

end Stage
end Malcev
