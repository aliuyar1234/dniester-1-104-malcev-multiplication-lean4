module
public import Malcev.Trace

/-! # Equality of leading forms -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev

variable {R : Type} [Ring R] [Scale R] [CharP R 2]

def Near (x y : R) : Prop := ht (x+y) < ht x

namespace Near

variable {u v w x y z : R} {n : ℕ}

omit [CharP R 2] in
theorem of_lt (h : ht (x+y) < ht x) : Near x y := h

theorem eq (h : Near x y) : ht x = ht y := (ht_drop h).symm

theorem symm (h : Near x y) : Near y x := by
  unfold Near
  rw [add_comm, ← h.eq]
  exact h

theorem trans (h : Near x y) (g : Near y z) : Near x z := by
  have e : ht (y+z) < ht x := by rw [h.eq]; exact g
  have t := ht_add_lt (show ht (x+y) < ht x from h) e
  rwa [← add_assoc, CharTwo.add_cancel_right] at t

omit [CharP R 2] in
theorem pos (h : Near x y) : 0 < ht x := Nat.zero_lt_of_lt h

theorem refl (h : 0 < ht x) : Near x x := by
  rwa [Near, CharTwo.add_self_eq_zero, ht_zero]

omit [CharP R 2] in
theorem left (h : Near x y) (hz : 0 < ht z) : Near (z*x) (z*y) := by
  rw [Near, ← mul_add]
  have := ht_mul_eq hz h.pos
  exact (ht_prod_strict' hz h).trans_le (by omega)

omit [CharP R 2] in
theorem right (h : Near x y) (hz : 0 < ht z) : Near (x*z) (y*z) := by
  rw [Near, ← add_mul]
  have := ht_mul_eq h.pos hz
  exact (ht_prod_strict h hz).trans_le (by omega)

theorem mul (h : Near x y) (g : Near v w) : Near (x*v) (y*w) :=
  (h.right g.pos).trans (g.left h.symm.pos)

omit [CharP R 2] in
theorem cancel_right (h : Near (x*z) (y*z)) : Near x y := by
  have hp := (ht_prod_inputs h.pos).2
  rw [Near, ← add_mul] at h
  exact ht_lt_cancel hp h

omit [CharP R 2] in
theorem cancel_left (h : Near (z*x) (z*y)) : Near x y := by
  have hp := (ht_prod_inputs h.pos).1
  rw [Near, ← mul_add] at h
  by_contra hn
  change ¬ ht (x+y) < ht x at hn
  have hx := (ht_prod_inputs (Nat.zero_lt_of_lt h)).2
  have := ht_mul_eq hp (hx.trans_le (le_of_not_gt hn))
  have := ht_mul_eq hp hx
  omega

theorem split [Slide R] (h : Near (x*v) (y*w)) (e : ht y ≤ ht x) :
    ∃ z, Near x (y*z) ∧ Near w (z*v) :=
  Slide.step (nz_of_ht (ht_prod_inputs h.symm.pos).1) e h

theorem same_cut [Slide R] (h : Near (x*v) (y*w)) (e : ht x = ht y) :
    Near x y ∧ Near v w := by
  obtain ⟨z, hx, hw⟩ := h.split e.ge
  have ⟨hy, hz⟩ := ht_prod_inputs hx.symm.pos
  have hz1 := ht_mul_eq hy hz
  have he := hx.eq
  have : ht z = 1 := by omega
  rw [ht_one_eq this, mul_one] at hx
  rw [ht_one_eq this, one_mul] at hw
  exact ⟨hx, hw.symm⟩

omit [CharP R 2] in
theorem opp (h : Near x y) : Near (MulOpposite.op x) (MulOpposite.op y) := h

end Near

end Malcev
