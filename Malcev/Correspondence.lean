module
public import Malcev.Total

/-!
# Extending a bijection of the alphabets

The resulting bijection preserves multiplication and translation by one.
No compatibility with general addition is required.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev

variable {R S : Type} [Ring R] [Ring S] [Scale R] [Scale S]

/-- A choice of one element from each pair differing by one. -/
structure Marking (R : Type) [Ring R] where
  marked : R → Prop
  flip : ∀ x, marked (x+1) ↔ ¬ marked x

namespace Marking

def Basis (B : Marking R) := {x : R // Letter x ∧ B.marked x}

instance (B : Marking R) [Countable R] : Countable B.Basis :=
  inferInstanceAs (Countable {x : R // Letter x ∧ B.marked x})

theorem infinite (B : Marking R) [CharP R 2] (f : ℕ → R) (hf : Function.Injective f)
    (h : ∀ n, ht (f n) = 2) (m : ∀ n, B.marked (f n)) : Infinite B.Basis := by
  let g : ℕ → B.Basis := fun n => ⟨f n,letter_low (h n),m n⟩
  exact Infinite.of_injective g (fun i j e => hf (congrArg Subtype.val e))

variable [CharP R 2] [CharP S 2]

theorem unique (B : Marking R) (x y : B.Basis) (h : Scalar (x.val+y.val)) : x = y := by
  rcases h with h|h
  · exact Subtype.ext (CharTwo.add_eq_zero.mp h)
  · have e : x.val = y.val+1 := by
      rw [← h, add_comm x.val, CharTwo.add_cancel_left]
    exact False.elim ((B.flip y.val).mp (e ▸ x.property.2) y.property.2)

theorem covers (B : Marking R) {x : R} (h : Letter x) :
    ∃ a : B.Basis, Scalar (x + a.val) := by
  by_cases m : B.marked x
  · exact ⟨⟨x,h,m⟩, by change Scalar (x+x); simp [CharTwo.add_self_eq_zero]⟩
  · exact ⟨⟨x+1,h.shift,(B.flip x).mpr m⟩,
      by change Scalar (x+(x+1)); rw [CharTwo.add_cancel_left]; exact scalar_one⟩

variable {B : Marking R} {F : Marking S} (e : B.Basis ≃ F.Basis)

def graph (z : R × S) : Prop := ∃ a : B.Basis, z = (a.val, (e a).val)

omit [CharP S 2] in
theorem first : Alphabet (graph e) (RingHom.fst R S) where
  letters := by rintro _ ⟨a,rfl⟩; exact a.property.1
  separate := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ h
    rw [B.unique a b h]

omit [CharP R 2] in
theorem second : Alphabet (graph e) (RingHom.snd R S) where
  letters := by rintro _ ⟨a,rfl⟩; exact (e a).property.1
  separate := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ h
    rw [e.injective (F.unique (e a) (e b) h)]

omit [CharP S 2] in
theorem exhausts_first : Exhausts (graph e) (RingHom.fst R S) := by
  intro x h
  obtain ⟨a,ha⟩ := B.covers h
  exact ⟨_, ⟨a,rfl⟩, ha⟩

omit [CharP R 2] in
theorem exhausts_second : Exhausts (graph e) (RingHom.snd R S) := by
  intro x h
  obtain ⟨b,hb⟩ := F.covers h
  obtain ⟨a,rfl⟩ := e.surjective b
  exact ⟨_, ⟨a,rfl⟩, hb⟩

variable [Nontrivial R] [Nontrivial S] [Slide R] [Slide S]

theorem extend : ∃ f : R ≃* S, (∀ x, f (x+1) = f x + 1) ∧
    ∀ a : B.Basis, f a.val = (e a).val := by
  choose g hg eg using (exhausts_first e).total
  have ev (x : R) : (g x).1 = x := eg x
  let t (x : R) := (g x).2
  have spec (z : R × S) (h : Related (graph e) z) : t z.1 = z.2 :=
    congrArg Prod.snd (Related.reflect (first e) (hg z.1) h (ev z.1))
  have inj : Function.Injective t := by
    intro x y h
    have a := Related.reflect (second e) (hg x) (hg y) h
    exact (ev x).symm.trans ((congrArg Prod.fst a).trans (ev y))
  have sur : Function.Surjective t := by
    intro y
    obtain ⟨z,hz,ez⟩ := (exhausts_second e).total y
    exact ⟨z.1,(spec z hz).trans ez⟩
  have mul (x y : R) : t (x*y) = t x * t y := by
    have eq : t ((g x).1*(g y).1) = t x*t y := spec _ ((hg x).mul (hg y))
    rwa [ev,ev] at eq
  refine ⟨⟨Equiv.ofBijective t ⟨inj,sur⟩,mul⟩, ?_, ?_⟩
  · intro x
    have eq : t ((g x).1+1) = t x+1 := spec _ ((hg x).shift scalar_one)
    rw [ev] at eq
    exact eq
  · intro a
    exact spec (a.val,(e a).val) (.inr (Circuit.atom (A := graph e) ⟨a,rfl⟩).realized)

omit [CharP R 2] [CharP S 2] [Nontrivial R] [Nontrivial S] [Slide R] [Slide S] in
theorem number (B : Marking R) [Countable R] [Infinite B.Basis] :
    Nonempty (B.Basis ≃ ℕ) := by
  let := Encodable.ofCountable B.Basis
  let := Denumerable.ofEncodableOfInfinite B.Basis
  exact ⟨Denumerable.eqv _⟩

theorem correspond (B : Marking R) (F : Marking S)
    [Countable R] [Countable S] [Infinite B.Basis] [Infinite F.Basis] :
    ∃ f : R ≃* S, ∀ x, f (x+1) = f x + 1 := by
  obtain ⟨b⟩ := number B
  obtain ⟨c⟩ := number F
  obtain ⟨f,hf,_⟩ := extend (b.trans c.symm)
  exact ⟨f,hf⟩

end Marking
end Malcev
