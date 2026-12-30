import Gln.GaussianModel.Ramanujan.Labels.Digits.RealPadicDigits
import Gln.GaussianModel.Ramanujan.Labels.Defs
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.NumberTheory.PrimeCounting

noncomputable section

namespace RamanujanBound.Labels.Digits
open MeasureTheory Set

variable {Γ Ω G F : Type} [Group Γ] [MulAction Γ Ω] [MeasurableSpace Ω] [Group G] [NormedField F] {a : Γ → Ω → G}

structure Place (a : Γ → Ω → G) where
  F : Type
  [field : NormedField F]
  [charZero : CharZero F]
  [proper : ProperSpace F]
  c : Coords a F
  base (n : ℕ) : ∃ b ≥ n, Nonempty (Base F b)

attribute [instance] Place.field Place.charZero Place.proper

scoped instance instFactPrimeNth (n : ℕ) : Fact (Nat.nth Nat.Prime n).Prime := ⟨Nat.prime_nth_prime n⟩

def place (c : AdelicCoords Γ Ω) : ℕ → Place c.a
  | 0 => ⟨ℝ, c.real, fun n => ⟨n + 2, by omega, nonempty_real (by omega)⟩⟩
  | v + 1 => ⟨_, c.adic (Nat.nth Nat.Prime v), fun n =>
    ⟨_, (n.lt_succ_self.trans (Nat.lt_pow_self (Nat.prime_nth_prime v).one_lt)).le, nonempty_adic n.succ_ne_zero⟩⟩

theorem place_injective (c : AdelicCoords Γ Ω)
    (sep : ∀ ω ω', c.real.u ω = c.real.u ω' → (∀ (ℓ : ℕ) [Fact ℓ.Prime], (c.adic ℓ).u ω = (c.adic ℓ).u ω') → ω = ω') :
    Function.Injective fun ω v => (place c v).c.u ω := fun ω ω' h => sep ω ω' (congrFun h 0) fun ℓ p => by
  obtain ⟨v, rfl⟩ : ∃ v, Nat.nth Nat.Prime v = ℓ := ⟨_, Nat.nth_count p.1⟩
  exact congrFun h (v + 1)

abbrev Point (p : ℕ → Place a) (n : ℕ) := Fin n × ∀ v, (p v).c.ι → (p v).F

theorem exists_apart [StandardBorelSpace Ω] (p : ℕ → Place a) (inj : Function.Injective fun ω v => (p v).c.u ω) (μ : Measure Ω) [IsFiniteMeasure μ]
    {κ : Type} [Finite κ] (P : SimpleFunc Ω κ) {ε : ℝ} (pos : 0 < ε) : ∃ Ω₀, MeasurableSet Ω₀ ∧ μ.real Ω₀ᶜ ≤ ε ∧
      (∀ v, ∃ K ≥ 1, ∀ ω ∈ Ω₀, ∀ i, ‖(p v).c.u ω i‖ ≤ K) ∧ ∃ r, ∃ δ > 0, ∀ ω ∈ Ω₀, ∀ ω' ∈ Ω₀, P ω ≠ P ω' →
        ∃ (v : Fin (r + 1)) (i : _), δ < ‖(p v).c.u ω i - (p v).c.u ω' i‖ := by
  let _i (v) : MeasurableSpace (p v).F := borel _
  have _j (v) : BorelSpace (p v).F := ⟨rfl⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  let f (ω) : Point p n := (e (P ω), fun v => (p v).c.u ω)
  have m : Measurable f := (P.map e).measurable.prodMk (measurable_pi_iff.2 fun v => measurable_pi_iff.2 (p v).c.measurable)
  have : PolishSpace (Point p n) := inferInstance
  have : BorelSpace (Point p n) := Prod.borelSpace
  have emb := m.measurableEmbedding fun _ _ h => inj (congrArg Prod.snd h)
  obtain ⟨C, sub, cpt, lt⟩ := emb.measurableSet_range.exists_isCompact_sdiff_lt (μ := μ.map f) (by finiteness) (ENNReal.ofReal_pos.2 pos).ne'
  refine ⟨f ⁻¹' C, m cpt.measurableSet, ENNReal.toReal_le_of_le_ofReal pos.le ?_, fun v => ?_, ?_⟩
  · simpa [emb.map_apply, compl_eq_univ_sdiff] using lt.le
  · obtain ⟨K, h⟩ := cpt.exists_bound_of_continuousOn (f := fun x : Point p n => x.2 v) (Continuous.continuousOn (by fun_prop))
    exact ⟨max K 1, le_max_right .., fun ω k i => ((norm_le_pi_norm _ i).trans (h _ k)).trans (le_max_left ..)⟩
  let U (r : ℕ) : Set (Point p n × Point p n) := ⋃ v ≤ r, ⋃ i, {x | 1 / (r + 1 : ℝ) < ‖x.1.2 v i - x.2.2 v i‖}
  have cl : IsClosed {x : Point p n × Point p n | x.1.1 ≠ x.2.1} :=
    (isClosed_discrete {x : Fin n × Fin n | x.1 ≠ x.2}).preimage (f := fun x : Point p n × Point p n => (x.1.1, x.2.1)) (by fun_prop)
  obtain ⟨r, h⟩ := ((cpt.prod cpt).inter_right cl).elim_directed_cover U
    (fun r => isOpen_iUnion fun v => isOpen_iUnion fun _ => isOpen_iUnion fun i => isOpen_lt continuous_const (by fun_prop)) (by
      rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, ne⟩
      obtain ⟨ω, rfl⟩ := sub hx
      obtain ⟨ω', rfl⟩ := sub hy
      obtain ⟨v, ne⟩ := Function.ne_iff.1 (inj.ne (show ω ≠ ω' from fun h => ne (by rw [h])))
      obtain ⟨i, ne⟩ := Function.ne_iff.1 ne
      obtain ⟨r, l⟩ := exists_nat_one_div_lt (norm_sub_pos_iff.2 ne)
      exact mem_iUnion.2 ⟨r + v, mem_iUnion₂.2 ⟨v, by omega, mem_iUnion.2 ⟨i, lt_of_le_of_lt (Nat.one_div_le_one_div (by omega)) l⟩⟩⟩)
    (Monotone.directed_le fun r r' l => iUnion₂_mono' fun v h => ⟨v, h.trans l, iUnion_mono fun i x k => (Nat.one_div_le_one_div (α := ℝ) l).trans_lt k⟩)
  refine ⟨r, 1 / (r + 1), by positivity, fun ω k ω' k' ne => ?_⟩
  obtain ⟨v, l, h⟩ := mem_iUnion₂.1 (@h (f ω, f ω') ⟨⟨k, k'⟩, e.injective.ne ne⟩)
  exact ⟨⟨v, by omega⟩, mem_iUnion.1 h⟩

def simplePi {ι : Type} [Finite ι] {κ : ι → Type} [∀ i, Finite (κ i)] (Q : ∀ i, SimpleFunc Ω (κ i)) : SimpleFunc Ω (∀ i, κ i) :=
  ⟨fun ω i => Q i ω, fun y => by convert MeasurableSet.iInter fun i => (Q i).measurableSet_fiber (y i); ext; simp [funext_iff], toFinite _⟩

theorem Base.exists_round {b : ℕ} (B : Base F b) (c : Coords a F) {Ω₀ : Set Ω} {K : ℝ} (one : 1 ≤ K) (h : ∀ ω ∈ Ω₀, ∀ i, ‖c.u ω i‖ ≤ K) (j : ℕ) :
    ∃ (s : Finset F) (q : SimpleFunc Ω (c.ι → s)), s.Nonempty ∧ s.card ≤ 4 * (K * b ^ j) ∧ ∀ ω ∈ Ω₀, ∀ i, q ω i = B.cut j (c.u ω i) := by
  classical
  obtain ⟨s, card, mem⟩ := B.count j 0 (one_le_mul_of_one_le_of_one_le one (one_le_pow₀ (n := j) B.one_le))
  simp only [sub_zero, mul_div_cancel_right₀ _ (pow_ne_zero j (Nat.cast_ne_zero (R := ℝ).2 B.pos.ne'))] at mem
  have z : s := ⟨_, mem 0 (by simp; linarith)⟩
  let r (x : F) : s := if h : x ∈ s then ⟨x, h⟩ else z
  refine ⟨s, ⟨fun ω i => r (B.cut j (c.u ω i)), fun y => ?_, toFinite _⟩, ⟨_, z.2⟩, card, fun ω k i => by simp [r, mem _ (h ω k i)]⟩
  let : MeasurableSpace s := ⊤
  refine (measurable_pi_iff (X := fun _ => s)).2 (fun i => ?_) (measurableSet_singleton y)
  let m : MeasurableSpace F := .map (fun ω => B.cut j (c.u ω i)) ‹_›
  have _ : MeasurableSingletonClass F := ⟨fun x => c.measurable i (B.measurable j x)⟩
  exact Measurable.measurable_of_countable_ne (mβ := this) (g := r) (measurable_const (a := z))
    (s.countable_toSet.mono fun x h => by_contra fun n : x ∉ s => by simp [r, n] at h)

end RamanujanBound.Labels.Digits
