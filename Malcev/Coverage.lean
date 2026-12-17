module
public import Malcev.Skips

/-! # Lifting traces of smaller factors -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev

open Matrix MulOpposite
variable {T R : Type} [Ring T] [Ring R] {A : T → Prop} {φ : T →+* R} {x : R}

/-- The projection of a value with a bordered realization. -/
def Covered (A : T → Prop) (φ : T →+* R) (x : R) : Prop :=
  ∃ r, Realized A r ∧ φ r = x

def LeftTrace (A : T → Prop) (φ : T →+* R) (p : R) (L : R → Prop) : Prop :=
  (p = 1 ∧ ∀ z, L z → z = 0) ∨
  ∃ (r : T) (I : Type) (_ : Fintype I) (_ : DecidableEq I) (B : Circuit A r I),
    φ r = p ∧ ∀ z, L z → B.Prefix φ z

def RightTrace (A : T → Prop) (φ : T →+* R) (p : Rᵐᵒᵖ) (L : Rᵐᵒᵖ → Prop) : Prop :=
  (p = 1 ∧ ∀ z, L z → z = 0) ∨
  ∃ (r : T) (I : Type) (_ : Fintype I) (_ : DecidableEq I) (B : Circuit A r I),
    φ r = unop p ∧ ∀ z, L z → B.Suffix φ (unop z)

variable [CharP T 2]

theorem Covered.shift {y : R} (h : Covered A φ x) (hy : Scalar y) : Covered A φ (x+y) := by
  obtain ⟨r, ⟨I,_,_,⟨B⟩⟩, rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := hy.preimage φ
  exact ⟨_, (B.shift ht).realized, map_add _ _ _⟩

theorem LeftTrace.next {p z : R} {L : R → Prop} (hp : LeftTrace A φ p L)
    (hx : Covered A φ x) (hz : Extend L p Scalar z) :
    LeftTrace A φ (p*x+z) (Extend L p Scalar) := by
  obtain ⟨y,w,hy,hw,rfl⟩ := hz
  obtain ⟨s, ⟨J,_,_,⟨F⟩⟩, es⟩ := hx.shift hw
  right
  rcases hp with ⟨rfl, h⟩ | ⟨r,I,_,_,B,rfl,h⟩
  · refine ⟨s,J,_,_,F,by rw [es, h y hy, zero_add, one_mul, one_mul], ?_⟩
    rintro _ ⟨a,b,ha,hb,rfl⟩
    rw [h _ ha, zero_add, one_mul]
    exact F.scalar_prefix φ _ hb
  · obtain ⟨c,hc,ec⟩ := h y hy
    refine ⟨_, I ⊕ J, _, _, B.splice F (hc.mul F.outBit), ?_, ?_⟩
    · rw [Circuit.val_prefix, map_add, map_mul, es, ec, mul_add, add_assoc, add_comm _ y]
    · rintro _ ⟨a,b,ha,hb,rfl⟩
      exact B.prefix_splice F φ _ (h _ ha) hb

theorem RightTrace.next {p x z : Rᵐᵒᵖ} {L : Rᵐᵒᵖ → Prop} (hp : RightTrace A φ p L)
    (hx : Covered A φ (unop x)) (hz : Extend L p Scalar z) :
    RightTrace A φ (p*x+z) (Extend L p Scalar) := by
  obtain ⟨y,w,hy,hw,rfl⟩ := hz
  have hw' : Scalar (unop w) := by rcases hw with rfl|rfl <;> simp
  obtain ⟨s, ⟨J,_,_,⟨F⟩⟩, es⟩ := hx.shift hw'
  right
  rcases hp with ⟨rfl, h⟩ | ⟨r,I,_,_,B,e,h⟩
  · refine ⟨s,J,_,_,F,by rw [es, h y hy, zero_add, one_mul, one_mul, unop_add], ?_⟩
    rintro _ ⟨a,b,ha,hb,rfl⟩
    rw [h _ ha, zero_add, one_mul]
    exact F.scalar_suffix φ _ (by rcases hb with rfl|rfl <;> simp)
  · obtain ⟨c,hc,ec⟩ := h y hy
    refine ⟨_, J ⊕ I, _, _, F.splice B (F.inBit.mul hc), ?_, ?_⟩
    · rw [Circuit.val_suffix, map_add, map_mul, es, ec, add_mul, e, unop_add,
        unop_add, unop_mul, unop_mul, add_assoc, add_comm _ (unop y)]
    · rintro _ ⟨a,b,ha,hb,rfl⟩
      rw [unop_add, unop_mul, ← e]
      exact F.suffix_splice B φ _ (h _ ha) (by rcases hb with rfl|rfl <;> simp)

variable [Scale R] {n : ℕ}

theorem from_left {p : R} {L : R → Prop} (h : Trace (Ordinary n) p L)
    (ih : ∀ y : R, 1 < ht y → ht y < n → Covered A φ y) :
    LeftTrace A φ p L := by
  induction h with
  | start => exact .inl ⟨rfl, fun _ hz => hz⟩
  | @next q K y W z _ hy hz t =>
    obtain ⟨a,b,rfl⟩ := hy
    exact t.next (ih y a b) hz

theorem from_right {p : Rᵐᵒᵖ} {L : Rᵐᵒᵖ → Prop} (h : Trace (Ordinary n) p L)
    (ih : ∀ y : R, 1 < ht y → ht y < n → Covered A φ y) :
    RightTrace A φ p L := by
  induction h with
  | start => exact .inl ⟨rfl, fun _ hz => hz⟩
  | @next q K y W z _ hy hz t =>
    obtain ⟨a,b,rfl⟩ := hy
    exact t.next (ih (unop y) a b) hz

end Malcev
