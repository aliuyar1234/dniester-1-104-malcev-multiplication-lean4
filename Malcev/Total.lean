module
public import Malcev.Coverage

/-! # Existence of a representative in every fiber -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev

open MulOpposite

variable {T R : Type} [Ring T] [Ring R] [Scale R] [CharP R 2] {x : R}

theorem not_start (hx : 1 < ht x) (h : Scalar (x+1)) : False := by
  have := h.le
  rw [ht_add_of_lt (by simpa using hx : ht (1 : R) < ht x)] at this
  exact hx.not_ge this

theorem low_not_expressed (hx : ht x = 2) : ¬ Expressed x := by
  rintro ⟨p,L,t,h⟩
  have hp : p = 1 := by
    cases t with
    | start => rfl
    | next _ hy _ =>
      obtain ⟨a,b,_⟩ := hy
      omega
  exact not_start (by omega : 1 < ht x) (hp ▸ h)

theorem letter_low (hx : ht x = 2) : Letter x :=
  ⟨by omega, low_not_expressed hx, low_not_expressed hx⟩

theorem expressed_add_one (h : Expressed (x+1)) (hx : 1 < ht x) : Expressed x := by
  obtain ⟨p,L,t,hp⟩ := h
  rw [ht_add_of_lt (by simpa using hx : ht (1 : R) < ht x)] at t
  refine ⟨p,L,t,?_⟩
  rw [add_right_comm] at hp
  simpa only [CharTwo.add_cancel_right] using hp.add scalar_one

theorem Letter.shift (h : Letter x) : Letter (x+1) := by
  refine ⟨?_, fun t => h.2.1 (expressed_add_one t h.1),
    fun t => h.2.2 (expressed_add_one t h.1)⟩
  rw [ht_add_of_lt (by simpa using h.1 : ht (1 : R) < ht x)]
  exact h.1

variable [CharP T 2] {A : T → Prop} {φ : T →+* R}

/-- The labels meet every letter class modulo the two scalars. -/
def Exhausts (A : T → Prop) (φ : T →+* R) : Prop :=
  ∀ x, Letter x → ∃ a, A a ∧ Scalar (x + φ a)

omit [Scale R] in
theorem Covered.translate {p : R} (h : Covered A φ p) (hs : Scalar (x+p)) : Covered A φ x := by
  simpa only [add_comm x p, CharTwo.add_cancel_left] using h.shift hs

theorem Exhausts.covered (H : Exhausts A φ) (x : R) (hx : 1 < ht x) : Covered A φ x := by
  induction x using (measure (fun z : R => ht z)).wf.induction with
  | h x ih =>
    have smaller : ∀ y : R, 1 < ht y → ht y < ht x → Covered A φ y :=
      fun y hy e => ih y e hy
    by_cases a : Expressed x
    · obtain ⟨p,L,t,g⟩ := a
      rcases from_left t smaller with ⟨rfl,_⟩ | ⟨r,I,_,_,B,e,_⟩
      · exact (not_start hx g).elim
      · exact Covered.translate ⟨r,B.realized,e⟩ g
    by_cases b : Expressed (op x)
    · obtain ⟨p,L,t,g⟩ := b
      rcases from_right t smaller with ⟨rfl,_⟩ | ⟨r,I,_,_,B,e,_⟩
      · exact (not_start (x := op x) hx g).elim
      · have hg : Scalar (x + unop p) := by
          change Scalar (unop (op x + p))
          rcases g with g|g <;> simp [g]
        exact Covered.translate ⟨r,B.realized,e⟩ hg
    obtain ⟨r,hr,h⟩ := H x ⟨hx,a,b⟩
    exact Covered.translate ⟨r,(Circuit.atom hr).realized,rfl⟩ h

theorem Exhausts.total (H : Exhausts A φ) (x : R) : ∃ t, Related A t ∧ φ t = x := by
  by_cases h : 1 < ht x
  · obtain ⟨t,ht',e⟩ := H.covered x h
    exact ⟨t,.inr ht',e⟩
  obtain ⟨t,ht',e⟩ := (Scale.small (le_of_not_gt h)).preimage φ
  exact ⟨t,.inl ht',e⟩

end Malcev
