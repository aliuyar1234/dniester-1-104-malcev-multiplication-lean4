module
public import Malcev.Refine

/-! # Simulating the old traces at a finer scale -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev

open Matrix
open scoped Classical

variable {R S I J : Type} [Ring R] [Ring S] [Scale R] [Scale S]
  {X : Side R I J} {Y : Side S J I} {d : ℕ}

/-- Every allowed trace with this row data can be replaced by scalar skips
under the same strict height limit. -/
def Side.Complete (X : Side R I J) : Prop :=
  ∀ {n v L}, Trace (RowStep X.x X.b n) v L → ∃ K, Trace (Ordinary n) v K

theorem Side.complete_of_constant [CharP R 2] (h : Constant X.b) : X.Complete := by
  intro n v L t
  have sim : ∀ {u K x W z}, Trace (Ordinary n) u K → RowStep X.x X.b n x W →
      Extend K u W z → ∃ K', Trace (Ordinary n) (u*x+z) K' ∧
        ∀ c, Extend K u W c → K' c := by
    rintro u K x W z t' ⟨i, hi, rfl, rfl⟩ hz
    exact t'.direct ⟨X.high i, hi, rfl⟩ (fun _ l => l.small (h i)) hz
  obtain ⟨K, e, _⟩ := t.transform sim
  exact ⟨K, e⟩

namespace Match

variable [CharP R 2] [CharP S 2]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {m : Mirror R S} {p : Pivot X d} {q : Pivot Y d}
  (c : Match m p q)

theorem two (i : X.Sel d) {n : ℕ} (hi : ht (X.x i) ≤ n)
    {u : R} {K : R → Prop} (t : Trace (RowStep c.next.x c.next.b n) u K)
    {z : R} (hz : Extend K u (Span (X.b i)) z) :
    ∃ K', Trace (RowStep c.next.x c.next.b n) (u*X.x i+z) K' ∧
        ∀ r, Extend K u (Span (X.b i)) r → K' r := by
  have hb : RowStep c.next.x c.next.b n (p.b i) (Span (c.next.b (.inl i))) := by
    refine ⟨.inl i, ?_, (p.label_in i).symm, rfl⟩
    change ht (p.label (.inl i)) < n
    rw [p.label_in]
    exact (X.low i (p.pick i)).trans_le hi
  have hh : RowStep c.next.x c.next.b n (p.h i) (Span (c.next.b (.inr i))) :=
    ⟨.inr i, (p.h_lt i).trans_le hi, rfl, rfl⟩
  exact t.double t.zero_mem hb hh (p.break_eq i) (c.table_span _ (c.remainder i))
    (fun _ => c.coefficient i) (Span.zero _) (fun _ _ => Span.add) hz

theorem simulate (g : c.next.Complete) : X.Complete := by
  intro n v L t
  have sim : ∀ {u K x W z}, Trace (RowStep c.next.x c.next.b n) u K →
      RowStep X.x X.b n x W → Extend K u W z →
        ∃ K', Trace (RowStep c.next.x c.next.b n) (u*x+z) K' ∧ ∀ r, Extend K u W r → K' r := by
    rintro u K x W z t' ⟨i, hi, rfl, rfl⟩ hz
    by_cases e : X.cut d i
    · exact c.two ⟨i,e⟩ hi.le t' hz
    have h : RowStep c.next.x c.next.b n (X.x i) (Span (c.next.b (.inl i))) :=
      ⟨.inl i, by change ht (p.label (.inl i)) < n; rwa [p.label_out e], (p.label_out e).symm, rfl⟩
    refine t'.direct h (fun w hw => c.rest_span i (hw.lift ?_)) hz
    intro j
    rw [← p.rest_out e j]
    exact .gen j
  obtain ⟨_, t', _⟩ := t.transform sim
  exact g t'

theorem smaller (g : c.next.Complete) (i : X.Sel d) : Expressed (X.x i) := by
  have h : Extend (· = 0) (1 : R) (Span (X.b i)) 0 := ⟨0,0,rfl,Span.zero _, by simp⟩
  obtain ⟨_, t, _⟩ := c.two i le_rfl .start h
  rw [one_mul, add_zero] at t
  obtain ⟨K, t'⟩ := g t
  exact ⟨_, K, t', by rw [CharTwo.add_self_eq_zero]; exact scalar_zero⟩

end Match

namespace Side

def occurs (X : Side R I J) (e : ℕ) : Prop :=
  ∃ i j, X.tight e i j

theorem witness (h : ¬Constant X.b) : ∃ e, X.occurs e := by
  unfold Constant at h
  push Not at h
  obtain ⟨i, j, hj⟩ := h
  exact ⟨ht (X.x i) - ht (X.b i j), i, j, lt_of_not_ge (mt Scale.small hj),
    Nat.add_sub_of_le (X.low i j).le⟩

theorem occurs.pos (h : X.occurs d) : 0 < d := by
  obtain ⟨i,j,_, e⟩ := h
  have := X.low i j
  omega

theorem occurs.card [Fintype I] (h : X.occurs d) : 0 < Fintype.card (X.Sel d) := by
  obtain ⟨i,j,e⟩ := h
  exact Fintype.card_pos_iff.mpr ⟨i,j,e⟩

theorem gap_min (h : ∀ e, X.occurs e → d ≤ e) : X.gap d := by
  intro i j hj
  have := h (ht (X.x i)-ht (X.b i j))
    ⟨i, j, hj, Nat.add_sub_of_le (X.low i j).le⟩
  have := X.low i j
  omega

end Side

end Malcev
