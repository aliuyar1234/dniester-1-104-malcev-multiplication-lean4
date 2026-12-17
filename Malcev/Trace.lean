module
public import Malcev.Division

/-!
# Polynomial expressions with scalar skips

After a multiplication one may add a linear combination of earlier
prefixes. During refinement each prefix can carry a whole space of
coefficients. At the end these spaces consist just of scalars.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Malcev

open MulOpposite

variable {R I J : Type} [Ring R]

/-- The binary span of a family together with the scalars. -/
inductive Span (f : J → R) : R → Prop where
  | sc {r} : Scalar r → Span f r
  | gen (j) : Span f (f j)
  | add {r s} : Span f r → Span f s → Span f (r+s)

namespace Span

variable {f : J → R} {u v : R}

theorem zero (f : J → R) : Span f 0 := sc scalar_zero
theorem one (f : J → R) : Span f 1 := sc scalar_one

theorem mul_sc (h : Span f u) (e : Scalar v) : Span f (u*v) := by
  rcases e with rfl | rfl
  · rw [mul_zero]
    exact zero f
  · rwa [mul_one]

theorem sc_mul (e : Scalar v) (h : Span f u) : Span f (v*u) := by
  rcases e with rfl | rfl
  · rw [zero_mul]
    exact zero f
  · rwa [one_mul]

theorem sum {K : Type} {c : K → R} {s : Finset K}
    (hc : ∀ k ∈ s, Span f (c k)) : Span f (∑ k ∈ s, c k) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero f
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hc i (by simp)).add (ih (fun k hk => hc k (by simp [hk])))

theorem lift {K : Type} {g : K → R} (h : Span f u)
    (e : ∀ j, Span g (f j)) : Span g u := by
  induction h with
  | sc h => exact sc h
  | gen j => exact e j
  | add _ _ ih ih' => exact ih.add ih'

theorem small [CharP R 2] (h : Span f u) (e : ∀ j, Scalar (f j)) : Scalar u := by
  induction h with
  | sc h => exact h
  | gen j => exact e j
  | add _ _ ih ih' => exact ih.add ih'

theorem bound [Scale R] {n : ℕ} (h : Span f u)
    (hn : 1 ≤ n) (hf : ∀ j, ht (f j) ≤ n) : ht u ≤ n := by
  induction h with
  | sc h => exact h.le.trans hn
  | gen j => exact hf j
  | add _ _ ih ih' => exact ht_add ih ih'

theorem split [CharP R 2] {K : Type} {g : K → R} {b : R} (h : Span f u)
    (e : ∀ j, ∃ t, Scalar t ∧ Span g (f j + b*t)) :
    ∃ t, Scalar t ∧ Span g (u+b*t) := by
  induction h with
  | sc h => exact ⟨0, scalar_zero, by rw [mul_zero, add_zero]; exact sc h⟩
  | gen j => exact e j
  | add _ _ ih ih' =>
    obtain ⟨s, hs, es⟩ := ih
    obtain ⟨t, ht, et⟩ := ih'
    exact ⟨s+t, hs.add ht, by rw [mul_add, add_add_add_comm]; exact es.add et⟩

theorem opp (h : Span f u) : Span (fun j => op (f j)) (op u) := by
  induction h with
  | sc h => apply sc; rcases h with rfl | rfl <;> simp
  | gen j => exact gen (f := fun j => op (f j)) j
  | add _ _ ih ih' => exact ih.add ih'

end Span

/-- Enlarge the space of allowed skips by the current prefix. -/
def Extend (L : R → Prop) (p : R) (W : R → Prop) (t : R) : Prop :=
  ∃ z w, L z ∧ W w ∧ t = z+p*w

/-- A trace includes the space of skips available after its last step. -/
inductive Trace (E : R → (R → Prop) → Prop) : R → (R → Prop) → Prop where
  | start : Trace E 1 (· = 0)
  | next {p L x W z} : Trace E p L → E x W → Extend L p W z →
      Trace E (p*x+z) (Extend L p W)

variable [Scale R]

def Ordinary (n : ℕ) (x : R) (W : R → Prop) : Prop :=
  1 < ht x ∧ ht x < n ∧ W = Scalar

def RowStep (x : I → R) (B : Matrix I J R) (n : ℕ) (a : R) (W : R → Prop) : Prop :=
  ∃ i, ht (x i) < n ∧ a = x i ∧ W = Span (B i)

def Expressed (x : R) : Prop :=
  ∃ p L, Trace (Ordinary (ht x)) p L ∧ Scalar (x+p)

/-- A letter cannot be expressed, even up to a scalar, by a trace in
strictly smaller positive degrees, in either direction. -/
def Letter (x : R) : Prop :=
  1 < ht x ∧ ¬ Expressed x ∧ ¬ Expressed (op x)

namespace Trace

variable {E F : R → (R → Prop) → Prop} {p : R} {L : R → Prop}

section
omit [Scale R]

theorem transform (h : Trace E p L)
    (sim : ∀ {q K x W z}, Trace F q K → E x W → Extend K q W z →
      ∃ K', Trace F (q*x+z) K' ∧ ∀ c, Extend K q W c → K' c) :
    ∃ K, Trace F p K ∧ ∀ c, L c → K c := by
  induction h with
  | start => exact ⟨_, .start, fun _ h => h⟩
  | @next q K x W z _ hx hz ih =>
    obtain ⟨K', t, e⟩ := ih
    have m : ∀ c, Extend K q W c → Extend K' q W c := by
      rintro _ ⟨u, w, hu, hw, rfl⟩
      exact ⟨u, w, e _ hu, hw, rfl⟩
    obtain ⟨K'', t', e'⟩ := sim t hx (m _ hz)
    exact ⟨_, t', fun c hc => e' c (m _ hc)⟩

theorem direct {x : R} {W W' : R → Prop} {z : R} (t : Trace F p L)
    (hx : F x W') (hw : ∀ c, W c → W' c) (hz : Extend L p W z) :
    ∃ K, Trace F (p*x+z) K ∧ ∀ c, Extend L p W c → K c := by
  have m : ∀ c, Extend L p W c → Extend L p W' c := by
    rintro _ ⟨u, w, hu, he, rfl⟩
    exact ⟨u, w, hu, hw _ he, rfl⟩
  exact ⟨_, .next t hx (m _ hz), m⟩

theorem double {x b h r z : R} {W W' W'' : R → Prop} (t : Trace F p L)
    (hL : L 0) (hb : F b W') (hh : F h W'') (e : x = b*h+r)
    (hr : W' r) (hw : ∀ c, W c → ∃ u v, W' u ∧ W'' v ∧ c = u+b*v)
    (h₀ : W' 0) (hu : ∀ u v, W' u → W' v → W' (u+v))
    (hz : Extend L p W z) :
    ∃ K, Trace F (p*x+z) K ∧ ∀ c, Extend L p W c → K c := by
  let D := Extend L p W'
  have hD : D 0 := ⟨0, 0, hL, h₀, by simp⟩
  have tb : Trace F (p*b) D := by simpa only [add_zero] using t.next hb hD
  let D' := Extend D (p*b) W''
  have lift : ∀ c d, Extend L p W c → W' d → D' (c+p*d) := by
    rintro _ d ⟨w, a, hw', ha, rfl⟩ hd
    obtain ⟨u, v, e₁, e₂, rfl⟩ := hw _ ha
    refine ⟨w+p*(u+d), v, ⟨w, _, hw', hu u d e₁ hd, rfl⟩, e₂, ?_⟩
    rw [mul_add, mul_add, mul_assoc]
    abel
  have et : p*x+z = p*b*h+(z+p*r) := by rw [e, mul_add, mul_assoc]; abel
  refine ⟨D', et.symm ▸ tb.next hh (lift z r hz hr), fun c hc => ?_⟩
  simpa only [mul_zero, add_zero] using lift c 0 hc h₀

end

theorem zero_mem {x : I → R} {B : Matrix I J R} {n : ℕ}
    (h : Trace (RowStep x B n) p L) : L 0 := by
  induction h with
  | start => rfl
  | next _ hx _ ih =>
    obtain ⟨i, _, rfl, rfl⟩ := hx
    exact ⟨0, 0, ih, Span.zero _, by simp⟩

end Trace

end Malcev
