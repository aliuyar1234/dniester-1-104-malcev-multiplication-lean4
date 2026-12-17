module
public import Malcev.Simulate

/-! # Rigidity of the normalized comparison -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev

open scoped Classical

variable {R S I J : Type} [Ring R] [Ring S] [Scale R] [Scale S] [CharP R 2] [CharP S 2]
  [Slide R] [Slide S] {m : Mirror R S}

def Side.Obstruction (X : Side R I J) : Prop :=
  ∃ i, Expressed (X.x i)

def Resolved (X : Side R I J) (Y : Side S J I) : Prop :=
  X.Complete ∧ Y.Complete ∧
    ((Constant X.b ∧ Constant Y.b) ∨ X.Obstruction ∨ Y.Obstruction)

namespace Link

theorem descent (n : ℕ) :
    ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      {X : Side R I J} {Y : Side S J I}, Link m X Y → X.weight + Y.weight = n →
        Resolved X Y := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro I J fI fJ dI dJ X Y a hn
    by_cases e : Constant X.b ∧ Constant Y.b
    · exact ⟨Side.complete_of_constant e.1, Side.complete_of_constant e.2, .inl e⟩
    have hex : ∃ k, X.occurs k ∨ Y.occurs k := by
      rcases not_and_or.mp e with h|h
      · obtain ⟨k, hk⟩ := Side.witness h
        exact ⟨k, .inl hk⟩
      · obtain ⟨k, hk⟩ := Side.witness h
        exact ⟨k, .inr hk⟩
    let k := Nat.find hex
    have hk : X.occurs k ∨ Y.occurs k := Nat.find_spec hex
    have s : Stage m X Y k :=
      ⟨a, hk.elim Side.occurs.pos Side.occurs.pos,
        Side.gap_min fun _ h => Nat.find_min' hex (.inl h),
        Side.gap_min fun _ h => Nat.find_min' hex (.inr h)⟩
    obtain ⟨p⟩ := s.pivot
    obtain ⟨q⟩ := s.symm.pivot
    obtain ⟨c⟩ := s.match_pivots p q
    have lt : c.next.weight + c.symm.next.weight < n := by
      have hx := c.weight
      have hy := c.symm.weight
      rcases hk with g|g
      · have := g.card
        omega
      · have := g.card
        omega
    obtain ⟨hx,hy,_⟩ := ih _ lt c.next_link rfl
    refine ⟨c.simulate hx, c.symm.simulate hy, .inr ?_⟩
    rcases hk with ⟨i,j,e⟩ | ⟨j,i,e⟩
    · exact .inl ⟨i, c.smaller hx ⟨i, j, e⟩⟩
    · exact .inr ⟨j, c.symm.smaller hy ⟨j, i, e⟩⟩

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {X : Side R I J} {Y : Side S J I}

theorem rigid (a : Link m X Y)
    (x : ∀ i, ¬ Expressed (X.x i)) (y : ∀ j, ¬ Expressed (Y.x j)) :
    Constant X.b ∧ Constant Y.b := by
  rcases (descent _ a rfl).2.2 with h | ⟨i,h⟩ | ⟨j,h⟩
  · exact h
  · exact (x i h).elim
  · exact (y j h).elim

end Link
end Malcev
