module
public import Malcev.Height

/-!
# Division at two cuts

The single leading slide can be iterated while leaving a prescribed
low-order error unchanged.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev

variable {R : Type} [Ring R] [Scale R]
variable {p a b q x y z : R} {n : ℕ}

theorem ht_lt_cancel {u v w : R} (hw : 0 < ht w) (h : ht (u*w) < ht (v*w)) :
    ht u < ht v := by
  have ha := ht_mul v w
  have hv : 0 < ht v := by
    by_contra! e
    rw [ht_eq_zero.mp (Nat.eq_zero_of_le_zero e), zero_mul, ht_zero] at h
    omega
  by_cases e : ht u = 0
  · omega
  have := ht_mul_eq (Nat.pos_of_ne_zero e) hw
  omega

theorem ht_prod_inputs (h : 0 < ht (x*y)) : 0 < ht x ∧ 0 < ht y := by
  constructor
  · exact Scale.pos fun hx => (nz_of_ht h) (by rw [hx, zero_mul])
  · exact Scale.pos fun hy => (nz_of_ht h) (by rw [hy, mul_zero])

theorem ht_prod_strict (hx : ht x < n) (hy : 0 < ht y) :
    ht (x*y) < n + ht y - 1 := by
  have := ht_mul x y
  omega

theorem ht_prod_strict' (hx : 0 < ht x) (hy : ht y < n) :
    ht (x*y) < ht x + n - 1 := by
  have := ht_mul x y
  omega

theorem ht_diff_mul (hx : ht x = ht y) (hz : 0 < ht z)
    (h : ht (x*z+y*z) < ht (x*z)) : ht (x+y) < ht y := by
  rw [← add_mul] at h
  exact (ht_lt_cancel hz h).trans_eq hx

variable [CharP R 2]

theorem ht_tie (h : ht (p*a+b*q) < ht (p*a)) :
    ht p + ht a = ht b + ht q ∧
    0 < ht p ∧ 0 < ht a ∧ 0 < ht b ∧ 0 < ht q := by
  have he := ht_drop h
  have ⟨hp, ha⟩ := ht_prod_inputs (Nat.zero_lt_of_lt h)
  have ⟨hb, hq⟩ := ht_prod_inputs (x := b) (y := q) (by omega)
  have := ht_mul_eq hp ha
  have := ht_mul_eq hb hq
  exact ⟨by omega, hp, ha, hb, hq⟩

open MulOpposite

omit [CharP R 2] in
instance instScaleOp : Scale Rᵐᵒᵖ where
  ht x := ht x.unop
  zero := ht_zero
  one := ht_one
  pos h := Scale.pos (by simpa using h)
  small h := by
    rcases Scale.small h with a | a
    · exact .inl (unop_injective a)
    · exact .inr (unop_injective a)
  plus x y := Scale.plus x.unop y.unop
  times := by
    intro x y hx hy
    change ht (y.unop*x.unop) + 1 = ht x.unop + ht y.unop
    rw [add_comm (ht x.unop)]
    exact Scale.times (by simpa using hy) (by simpa using hx)

omit [CharP R 2] in
@[simp] theorem ht_op (x : R) : ht (op x) = ht x := rfl

omit [CharP R 2] in
theorem ht_unop (x : Rᵐᵒᵖ) : ht x.unop = ht x := rfl

variable [Slide R]

instance instSlideOp : Slide Rᵐᵒᵖ where
  step := by
    intro p a b q _ hbp h
    change ht (a.unop * p.unop + q.unop * b.unop) < ht (a.unop * p.unop) at h
    change ht b.unop ≤ ht p.unop at hbp
    obtain ⟨he, ha, _, _, _⟩ := ht_tie h
    have eq := ht_drop h
    rw [add_comm] at h
    obtain ⟨z, hq, hp⟩ := Slide.step (nz_of_ht ha) (by omega : ht a.unop ≤ ht q.unop)
      (h.trans_eq eq.symm)
    exact ⟨op z, hp, hq⟩

theorem joint_division (hb : 0 < ht b) (ha : 0 < ht a)
    (hr : ht (p*a+b*q) < ht b + ht a - 1) :
    ∃ z, ht (p+b*z) < ht b ∧ ht (q+z*a) < ht a := by
  classical
  have hex : ∃ k : ℕ, ∃ z, ht (p+b*z) = k := ⟨_, 0, rfl⟩
  obtain ⟨z, hz⟩ := Nat.find_spec hex
  have er : (p+b*z)*a+b*(q+z*a) = p*a+b*q := by
    rw [add_mul, mul_add, mul_assoc, add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  have h₁ : ht (p+b*z) < ht b := by
    by_contra! he
    have hx := ht_mul_eq (hb.trans_le he) ha
    have hl : ht ((p+b*z)*a+b*(q+z*a)) < ht ((p+b*z)*a) := by rw [er]; omega
    obtain ⟨w, hw, _⟩ := Slide.step (nz_of_ht hb) he hl
    rw [add_assoc, ← mul_add] at hw
    exact (hz.le.trans (Nat.find_min' hex ⟨z+w, rfl⟩)).not_gt hw
  refine ⟨z, h₁, ?_⟩
  have h₂ : ht (b*(q+z*a)) < ht b + ht a - 1 :=
    ht_rev_lt (x := (p+b*z)*a) (by rw [er]; exact hr) (ht_prod_strict h₁ ha)
  by_contra! he
  have := ht_mul_eq hb (ha.trans_le he)
  omega

end Malcev
