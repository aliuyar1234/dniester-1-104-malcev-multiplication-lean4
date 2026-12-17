module
public import Malcev.Pivots

/-! # The two new diagonal entries on a selected row -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev.Pivot

open Matrix
open scoped Classical

variable {R I J : Type} [Ring R] [Scale R] [CharP R 2]
  {X : Side R I J} {d : ℕ} (p : Pivot X d)

theorem break_eq (i : X.Sel d) : X.x i = p.b i * p.h i + p.r i := by
  rw [r, add_comm (X.x i.val), CharTwo.add_cancel_left]

omit [CharP R 2] in
theorem top (i : X.Sel d) : Near (X.x i) (p.b i*p.h i) :=
  (p.rh i).trans (X.low i (p.pick i))

theorem hh (i : X.Sel d) : ht (p.h i) = d+1 := by
  have e := (p.top i).eq
  obtain ⟨hb, hh⟩ := ht_prod_inputs (p.top i).symm.pos
  have := ht_mul_eq hb hh
  have := p.lay i
  omega

theorem h_high (i : X.Sel d) : 1 < ht (p.h i) := by rw [p.hh]; exact Nat.succ_lt_succ p.pos

theorem h_lt (i : X.Sel d) : ht (p.h i) < ht (X.x i) := by
  have := p.b_high i
  have := p.hh i
  have := p.lay i
  omega

variable [Fintype I] [DecidableEq I]

def H : Matrix (X.Sel d) I R := p.across + p.C

def base : Matrix I I R := X.full + p.down * p.H

def block : Matrix (I ⊕ X.Sel d) (I ⊕ X.Sel d) R :=
  fromBlocks p.base p.down p.H 1

theorem base_out {i : I} (hi : ¬ X.cut d i) (k : I) :
    p.base i k = X.full i k := by rw [base, Matrix.add_apply, p.down_out _ hi, add_zero]

theorem base_at (i : X.Sel d) :
    p.base i i = p.r i + (X.u i i + p.b i * p.C i i) := by
  rw [base, Matrix.add_apply, p.down_mul, Side.full, Matrix.add_apply, diagonal_apply_eq,
    H, Matrix.add_apply, p.across_at, mul_add, add_add_add_comm]
  rfl

theorem base_off (i : X.Sel d) {k : I} (hk : i.val ≠ k) :
    p.base i k = X.u i k + p.b i * p.C i k := by
  rw [base, Matrix.add_apply, p.down_mul, Side.full, Matrix.add_apply,
    diagonal_apply_ne _ hk, zero_add, H, Matrix.add_apply]
  have h : p.across i k = 0 := by simp [across, Ne.symm hk]
  rw [h, zero_add]

omit [CharP R 2] in
theorem span_lt (i : X.Sel d) {w : R} (h : Span (p.rest i) w) :
    ht w < ht (p.b i) := by
  have := p.b_high i
  have := h.bound (n := ht (p.b i)-1) (by omega)
    (fun j => Nat.le_sub_one_of_lt (p.rest_lt i j))
  omega

theorem base_lt (i : X.Sel d) (k : I) : ht (p.base i k) < ht (p.b i) := by
  by_cases e : i.val = k
  · rw [← e, p.base_at]
    exact ht_add_lt (p.rh i) (p.span_lt i (p.residual i _))
  rw [p.base_off i e]
  exact p.span_lt i (p.residual i k)

theorem base_span (i : X.Sel d) (K : I → R) (hk : ∀ k, Scalar (K k))
    (hi : K i = 1) : Span (p.rest i) ((∑ k, p.base i k * K k) + p.r i) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.val), add_right_comm, hi, mul_one,
    p.base_at, add_comm (p.r i), CharTwo.add_cancel_right]
  refine (p.residual i i).add (Span.sum ?_)
  intro k h
  rw [p.base_off i (Ne.symm (Finset.mem_erase.mp h).1)]
  exact (p.residual i k).mul_sc (hk k)

theorem base_span_all (i : X.Sel d) {W : R → Prop}
    (s : ∀ c, Span (p.rest i) c → W c)
    (ad : ∀ u v, W u → W v → W (u+v)) (r : W (p.r i)) (k : I) : W (p.base i k) := by
  by_cases e : i.val = k
  · rw [← e, p.base_at]
    exact ad _ _ r (s _ (p.residual i _))
  rw [p.base_off i e]
  exact s _ (p.residual i k)

end Malcev.Pivot
