module
public import Malcev.Total

/-! # An obstruction to a trace in either direction -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev

open MulOpposite
variable {R : Type} [Ring R] [Scale R] [CharP R 2] {x p y : R}
  {n : ℕ} {L : R → Prop}

omit [CharP R 2] in
theorem skip_height (h : ∀ z, L z → ht z < ht p) {z : R} (hz : Extend L p Scalar z) :
    ht z ≤ ht p := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hz
  apply ht_add (h a ha).le
  rcases hb with rfl|rfl <;> simp

theorem Trace.increasing (h : Trace (Ordinary n) p L) :
    0 < ht p ∧ ∀ z, L z → ht z < ht p := by
  induction h with
  | start =>
    refine ⟨by simp,?_⟩
    rintro _ rfl
    simp
  | @next q K a W z _ ha hz ih =>
    obtain ⟨hi,_,rfl⟩ := ha
    have eq := ht_mul_eq ih.1 (Nat.zero_lt_of_lt hi)
    have le := skip_height ih.2 hz
    have e := ht_add_of_lt (by omega : ht z < ht (q*a))
    refine ⟨by omega,fun u hu => ?_⟩
    have := skip_height ih.2 hu
    omega

theorem Expressed.factor (h : Expressed x) (hx : 1 < ht x) :
    ∃ p y : R, 1 < ht p ∧ 1 < ht y ∧ ht (x+p*y) < ht x := by
  obtain ⟨q,L,t,hs⟩ := h
  cases t with
  | start => exact (not_start hx hs).elim
  | @next p K y W z t hy hz =>
    obtain ⟨hi,lo,rfl⟩ := hy
    obtain ⟨hp,hl⟩ := t.increasing
    have eq := ht_mul_eq hp (Nat.zero_lt_of_lt hi)
    have le := skip_height hl hz
    have e := ht_add_of_lt (by omega : ht z < ht (p*y))
    have he := ht_drop (hs.le.trans_lt hx)
    have h := ht_add (hs.le.trans hp) le
    rw [← add_assoc x, CharTwo.add_cancel_right] at h
    exact ⟨p,y,by omega,hi,by omega⟩

theorem letter_of_nosplit (hx : 1 < ht x)
    (h : ∀ p y : R, 1 < ht p → 1 < ht y → ht (x+p*y) < ht x → False) :
    Letter x := by
  refine ⟨hx,?_,?_⟩
  · intro e
    obtain ⟨p,y,hp,hy,g⟩ := e.factor hx
    exact h p y hp hy g
  · intro e
    obtain ⟨p,y,hp,hy,g⟩ := e.factor hx
    exact h (unop y) (unop p) hy hp g

end Malcev
