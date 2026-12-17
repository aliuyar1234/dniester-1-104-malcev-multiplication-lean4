module
public import Malcev.Uniqueness

/-!
# The prefixes and suffixes available as skips

In a splice the old prefixes remain accessible, and the left value
becomes a prefix. The dual statement holds for suffixes.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev.Circuit

open Matrix

variable {T R I J : Type} [Ring T] [Ring R] {A : T → Prop} {r s : T}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (B : Circuit A r I) (F : Circuit A s J)

def Prefix (φ : T →+* R) (z : R) : Prop :=
  ∃ c : Matrix I Unit T, Constant c ∧ φ (entry (B.P * c)) = z

def Suffix (φ : T →+* R) (z : R) : Prop :=
  ∃ c : Matrix Unit I T, Constant c ∧ φ (entry (c * B.Q)) = z

variable (φ : T →+* R)

theorem scalar_prefix (z : R) (hz : Scalar z) : B.Prefix φ z := by
  rcases hz with rfl | rfl
  · exact ⟨0, .zero, by rw [Matrix.mul_zero]; exact map_zero φ⟩
  · exact ⟨B.u, B.inBit, by rw [B.pu]; exact map_one φ⟩

theorem scalar_suffix (z : R) (hz : Scalar z) : B.Suffix φ z := by
  rcases hz with rfl | rfl
  · exact ⟨0, .zero, by rw [Matrix.zero_mul]; exact map_zero φ⟩
  · exact ⟨B.v, B.outBit, by rw [B.vq]; exact map_one φ⟩

variable [CharP T 2] {C : Matrix I J T}

theorem prefix_splice (h : Constant C) {z w : R} (hz : B.Prefix φ z) (hw : Scalar w) :
    (B.splice F h).Prefix φ (z+φ r*w) := by
  obtain ⟨c,hc,rfl⟩ := hz
  obtain ⟨a,ha,rfl⟩ := hw.preimage φ
  refine ⟨fromRows c (F.u*box a), hc.rows (F.inBit.mul ha.boxed), ?_⟩
  change φ (entry (fromCols B.P (B.rightRow F C) * _)) = _
  rw [fromCols_mul_fromRows, ← Matrix.mul_assoc, row_u, ← box_mul, ← box_entry (B.P*c),
    ← box_add, entry_box, map_add, map_mul, entry_box]

theorem suffix_splice (h : Constant C) {z w : R} (hz : F.Suffix φ z) (hw : Scalar w) :
    (B.splice F h).Suffix φ (z+w*φ s) := by
  obtain ⟨c,hc,rfl⟩ := hz
  obtain ⟨a,ha,rfl⟩ := hw.preimage φ
  refine ⟨fromCols (box a*B.v) c, (ha.boxed.mul B.outBit).cols hc, ?_⟩
  change φ (entry (_ * fromRows (B.leftCol F C) F.Q)) = _
  rw [fromCols_mul_fromRows, Matrix.mul_assoc, v_col, ← box_mul, ← box_entry (c*F.Q),
    add_comm (box _), ← box_add, entry_box, map_add, map_mul, entry_box]

omit [CharP T 2] in
theorem val_prefix (c : Matrix I Unit T) :
    B.val F (c * F.v) = r*s + entry (B.P * c) := by
  rw [val, Matrix.mul_assoc B.P, Matrix.mul_assoc, F.vq, Matrix.mul_one]

omit [CharP T 2] in
theorem val_suffix (c : Matrix Unit J T) :
    B.val F (B.u * c) = r*s + entry (c * F.Q) := by
  rw [val, ← Matrix.mul_assoc B.P, B.pu, Matrix.one_mul]

end Malcev.Circuit
