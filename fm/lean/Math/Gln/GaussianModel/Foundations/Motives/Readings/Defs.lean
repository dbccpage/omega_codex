import Gln.GaussianModel.Foundations.Motives.FlagAutomorphisms

noncomputable section
namespace GaussianFoundations.Motives
open Set MeasureTheory ProbabilityTheory
variable {I A α β : Type} {S T : Set I} {γ δ : Equiv.Perm (I → A)}

structure GateOn (T : Set I) (γ : Equiv.Perm (I → A)) : Prop where
  writes (x) : ∀ i ∉ T, γ x i = x i
  reads {x y} : EqOn x y T → EqOn (γ x) (γ y) T

theorem GateOn.one : GateOn T (1 : Equiv.Perm (I → A)) := ⟨by simp, id⟩

theorem GateOn.mul (h : GateOn T γ) (k : GateOn T δ) : GateOn T (γ * δ) :=
  ⟨fun x i m => (h.writes _ i m).trans (k.writes x i m), fun e => h.reads (k.reads e)⟩

theorem GateOn.mono (h : GateOn S γ) (l : S ⊆ T) : GateOn T γ := ⟨fun x i m => h.writes x i (mt (@l i) m), fun e i m => by
  by_cases s : i ∈ S; exacts [h.reads (e.mono l) s, by rw [h.writes _ i s, h.writes _ i s, e m]]⟩

theorem GateOn.eqOn (h : GateOn T γ) {x y} : EqOn (γ x) (γ y) T ↔ EqOn x y T := by
  classical
  refine ⟨fun e => ?_, h.reads⟩
  have : γ x = γ (T.piecewise y x) := funext fun i => by
    by_cases s : i ∈ T; exacts [(e s).trans (h.reads (T.piecewise_eqOn y x) s).symm, by simp [h.writes _ i s, s]]
  exact γ.injective this ▸ T.piecewise_eqOn y x

theorem GateOn.inv (h : GateOn T γ) : GateOn T γ⁻¹ :=
  ⟨fun x i m => by simpa using (h.writes (γ⁻¹ x) i m).symm, fun e => h.eqOn.1 (by simpa)⟩

variable (I A) in
def Gate : Subgroup (Equiv.Perm (I → A)) where
  carrier := {γ | ∃ T : Set I, T.Finite ∧ GateOn T γ}
  one_mem' := ⟨∅, finite_empty, .one⟩
  mul_mem' := fun ⟨_, s, h⟩ ⟨_, t, k⟩ => ⟨_, s.union t, (h.mono subset_union_left).mul (k.mono subset_union_right)⟩
  inv_mem' := fun ⟨_, s, h⟩ => ⟨_, s, h.inv⟩

def Finitary (k : (I → A) → α) : Prop := ∃ T : Finset I, DependsOn k T

def ones (T : Finset I) : I →₀ ℝ := Finsupp.indicator T fun _ _ => 1

section
variable [MeasurableSpace A] [Fintype A]

def unif : Measure (I → A) := Measure.infinitePi fun _ => uniformOn univ

structure Reads (k : (I → A) → α) (n : ℕ) : Prop where
  finitary : Finitary k
  fibre (x) : unif.real {y | k y = k x} = (Fintype.card A : ℝ)⁻¹ ^ n

def condEntropy (k : (I → A) → α) (k' : (I → A) → β) : ℝ :=
  ∫ x, Real.logb (Fintype.card A) (unif.real {y | k' y = k' x} / unif.real {y | k y = k x ∧ k' y = k' x}) ∂unif

end

structure Charts (L : Lin) [World L] (ℓ : ℕ) (I : Type) where
  gate : Gate I (Fin ℓ) →* Aut L
  q : (I →₀ ℝ) → L.SubspaceFlag
  neutral_q (c) : (q c).In (Neutral ·)
  law_q (c) : (q c).law = gaussianReal 0 (c.sum fun _ a => a ^ 2).toNNReal
  pair_q (c c') : (q c).pair (q c') = c.sum fun i a => a * c' i
  gate_q {γ : Gate I (Fin ℓ)} {c c' : I →₀ ℝ} : (∀ τ x y, EqOn x y {i | τ ≤ c i} ↔ EqOn (γ.1 x) (γ.1 y) {i | τ ≤ c' i}) → gate γ • q c = q c'

def Charts.flags {L : Lin} [World L] {ℓ : ℕ} (R : Charts L ℓ I) (S : Set I) : Set L.SubspaceFlag :=
  {y | ∃ (γ : Gate I (Fin ℓ)) (c : I →₀ ℝ), GateOn S γ.1 ∧ ↑c.support ⊆ S ∧ R.gate γ • R.q c = y}

def Charts.flag {L : Lin} [World L] {ℓ : ℕ} (R : Charts L ℓ I) (k : (I → Fin ℓ) → α) : L.SubspaceFlag :=
  @Classical.epsilon _ ⟨0⟩ fun z => ∃ (γ : Gate I (Fin ℓ)) (T : Finset I),
    (∀ x y, k x = k y ↔ EqOn (γ.1 x) (γ.1 y) T) ∧ z = R.gate γ⁻¹ • R.q (ones T)

def Charts.Entropic {L : Lin} [World L] {ℓ : ℕ} (R : Charts L ℓ I) : Prop := ∀ {α β : Type} {k : _ → α} {k' : _ → β} {n n'},
  Reads k n → Reads k' n' → (R.flag k).d2 (R.flag k') ≤ √(condEntropy k k') + √(condEntropy k' k)

structure Readings (L : Lin) [World L] (ℓ : ℕ) (I : Type) extends Charts L ℓ I where
  d2_flag_le : toCharts.Entropic
  site : I → Site
  on_site (γ c) : (gate γ • q c).In (On (range site) ·)
  split (S : Set I) : ∃ (τ : Aut L) (U : Set Site), (∀ y ∈ toCharts.flags S, (τ • y).In (On U ·)) ∧ ∀ y ∈ toCharts.flags Sᶜ, (τ • y).In (On Uᶜ ·)

structure SitedCharts (L : Lin) [World L] (ℓ : ℕ) (I : Type) extends Charts L ℓ I where
  site : I ↪ Site
  on_q (c) : (q c).In (On (site '' c.support) ·)
  on_gate {γ : Gate I (Fin ℓ)} {T} : GateOn T γ.1 → On (site '' T) (Aut.graph (gate γ))

class HasReadings (L : Lin) [World L] : Prop where
  sited (ℓ : ℕ) [Fact (1 < ℓ)] (I : Type) [Countable I] [Infinite I] : ∃ R : SitedCharts L ℓ I, R.Entropic

end GaussianFoundations.Motives
