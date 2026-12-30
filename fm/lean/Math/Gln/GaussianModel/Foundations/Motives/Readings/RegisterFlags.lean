import Gln.GaussianModel.Foundations.Motives.Readings.Basic
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Symmetry

noncomputable section
namespace GaussianFoundations.Motives
open Set Function GaussianFoundations.Flag
variable {L : Lin} [World L] {ℓ n : ℕ} {I α : Type} {S T : Set I} {k : (I → Fin ℓ) → α} {γ δ : Gate I (Fin ℓ)} {y z : L.SubspaceFlag} {σ τ : Aut L}
  {U : Set Site}

theorem GateOn.commute (g : GateOn S γ.1) (h : GateOn T δ.1) (d : Disjoint S T) : γ * δ = δ * γ := by
  have key {S T} {γ δ : Gate I (Fin ℓ)} (g : GateOn S γ.1) (h : GateOn T δ.1) (d : Disjoint S T) (x) {i} (m : i ∈ S) : γ.1 (δ.1 x) i = δ.1 (γ.1 x) i :=
    (g.reads (fun j s => h.writes x j (disjoint_left.1 d s)) m).trans (h.writes _ i (disjoint_left.1 d m)).symm
  refine Subtype.ext (Equiv.ext fun x => funext fun i => show γ.1 (δ.1 x) i = δ.1 (γ.1 x) i from ?_)
  by_cases s : i ∈ S; · exact key g h d x s
  by_cases t : i ∈ T; · exact (key h g d.symm x t).symm
  simp only [g.writes _ i s, h.writes _ i t]

def Kept (σ τ : Aut L) (U : Set Site) (X : L.Sub Unit) : Prop := σ • X = X ∧ On U (τ • X)

theorem in_kept : y.In (Kept σ τ U) ↔ σ • y = y ∧ (τ • y).In (On U ·) :=
  ⟨fun h => ⟨Flag.ext fun t => (h t).1, fun t => (h t).2⟩, fun h t => ⟨congr($(h.1) t), h.2 t⟩⟩

namespace Charts
variable (R : Charts L ℓ I)

def Made (S : Set I) (X : L.Sub Unit) : Prop := ∀ σ τ U, (∀ y ∈ R.flags S, y.In (Kept σ τ U)) → Kept σ τ U X

theorem isLat_made (S) : IsLat (R.Made S) where
  bot _ _ _ _ := by simp [Kept]
  top _ _ _ _ := by simp [Kept]
  sup h k σ τ U b := ⟨by simp [(h σ τ U b).1, (k σ τ U b).1], by rw [Aut.smul_sup]; exact (On U).sup (h σ τ U b).2 (k σ τ U b).2⟩
  inf h k σ τ U b := ⟨by simp [(h σ τ U b).1, (k σ τ U b).1], by rw [Aut.smul_inf]; exact (On U).inf (h σ τ U b).2 (k σ τ U b).2⟩

theorem closed_made (S) : IsClosed {X | R.Made S X} := by
  simp only [Made, ofPred_forall]
  exact isClosed_iInter fun σ => isClosed_iInter fun τ => isClosed_iInter fun U => isClosed_iInter fun _ =>
    (isClosed_eq (continuous_const_smul σ) continuous_id).inter ((On.closed U Unit).preimage (continuous_const_smul τ))

abbrev DependsOnlyOnDigits (S : Set I) (y : L.SubspaceFlag) : Prop := y.In (R.Made S)

variable {R}

theorem of_iff : R.DependsOnlyOnDigits S y ↔ ∀ σ τ U, (∀ y ∈ R.flags S, y.In (Kept σ τ U)) → y.In (Kept σ τ U) :=
  ⟨fun h σ τ U b t => h t σ τ U b, fun h t σ τ U b => h σ τ U b t⟩

theorem of_flags (h : y ∈ R.flags S) : R.DependsOnlyOnDigits S y := of_iff.2 fun _ _ _ b => b y h

theorem Made.mono {X} (h : R.Made S X) (l : S ⊆ T) : R.Made T X :=
  fun σ τ U b => h σ τ U fun y ⟨γ, c, g, s, e⟩ => b y ⟨γ, c, g.mono l, s.trans l, e⟩

theorem Made.on {X} (h : R.Made S X) (b : ∀ y ∈ R.flags S, (τ • y).In (On U ·)) : On U (τ • X) :=
  (h 1 τ U fun y m => in_kept.2 ⟨one_smul _ y, b y m⟩).2

theorem DependsOnlyOnDigits.mono (h : R.DependsOnlyOnDigits S y) (l : S ⊆ T) : R.DependsOnlyOnDigits T y := fun t => (h t).mono l
theorem DependsOnlyOnDigits.add (h : R.DependsOnlyOnDigits S y) (h' : R.DependsOnlyOnDigits S z) : R.DependsOnlyOnDigits S (y + z) := In.add h h' (R.isLat_made S) (R.closed_made S)

theorem DependsOnlyOnDigits.fix (h : R.DependsOnlyOnDigits S y) (g : GateOn T γ.1) (d : Disjoint T S) : R.gate γ • y = y := by
  refine (in_kept.1 (of_iff.1 h _ 1 univ fun z m => in_kept.2 ⟨?_, fun t => On.mono ((exists_sites _).choose_spec.2 t) (subset_univ _)⟩)).1
  obtain ⟨δ, c, k, s, rfl⟩ := m
  have zero {i} (m : i ∈ T) : c i = 0 := Finsupp.support_subset_iff.1 s i (disjoint_left.1 d m)
  rw [smul_smul, ← map_mul, g.commute k d, map_mul, mul_smul, R.gate_smul_q_of_const_on g (by simp +contextual [zero])]

variable (R)

theorem of_q {c : I →₀ ℝ} (h : ∀ i ∉ S, c i = 0) : R.DependsOnlyOnDigits S (R.q c) := of_flags ⟨1, c, .one, Finsupp.support_subset_iff.2 h, by simp⟩
theorem of_ones (T : Finset I) : R.DependsOnlyOnDigits T (R.q (ones T)) := R.of_q fun _ => ones_of_notMem
theorem of_neg_ones (T : Finset I) : R.DependsOnlyOnDigits T (R.q (-ones T)) := R.of_q (by simp +contextual)

theorem of_flag [Fact (1 < ℓ)] (h : Reads k n) (d : DependsOn k S) : R.DependsOnlyOnDigits S (R.flag k) := by
  obtain ⟨T, s, d⟩ := h.finitary.exists_subset d
  obtain ⟨γ, U, g, u, -, e⟩ := h.exists_chart d
  exact DependsOnlyOnDigits.mono (of_flags ⟨γ⁻¹, ones U, g.inv, by simpa, (R.flag_eq e).symm⟩) s

def IsMadeWithAuxDigits (S : Set I) (X : L.Sub Unit) : Prop := ∀ A, S ⊆ A → A.Infinite → R.Made A X

theorem isLat_isMadeWithAuxDigits (S) : IsLat (R.IsMadeWithAuxDigits S) where
  bot A _ _ := (R.isLat_made A).bot
  top A _ _ := (R.isLat_made A).top
  sup h k A l i := (R.isLat_made A).sup (h A l i) (k A l i)
  inf h k A l i := (R.isLat_made A).inf (h A l i) (k A l i)

theorem closed_isMadeWithAuxDigits (S) : IsClosed {X | R.IsMadeWithAuxDigits S X} := by
  simp only [IsMadeWithAuxDigits, ofPred_forall]; exact isClosed_iInter fun A => isClosed_iInter fun _ => isClosed_iInter fun _ => R.closed_made A

abbrev From (S : Set I) (y : L.SubspaceFlag) : Prop := y.In (R.IsMadeWithAuxDigits S)

variable {R}

theorem DependsOnlyOnDigits.from (h : R.DependsOnlyOnDigits S y) : R.From S y := fun t _ l _ => (h t).mono l
theorem From.mono (h : R.From S y) (l : S ⊆ T) : R.From T y := fun t A k => h t A (l.trans k)
theorem From.add (h : R.From S y) (h' : R.From S z) : R.From S (y + z) := In.add h h' (R.isLat_isMadeWithAuxDigits S) (R.closed_isMadeWithAuxDigits S)

theorem From.of [Infinite I] {T : Finset I} (h : R.From S y) (d : Disjoint ↑T S) : R.DependsOnlyOnDigits (↑T)ᶜ y :=
  fun t => h t _ d.subset_compl_left T.finite_toSet.infinite_compl

theorem From.fix [Infinite I] {T : Finset I} (h : R.From S y) (g : GateOn T γ.1) (d : Disjoint ↑T S) : R.gate γ • y = y :=
  (h.of d).fix g disjoint_compl_right

variable (R)

theorem from_q {c : I →₀ ℝ} (h : ∀ i ∉ S, c i = 0) : R.From S (R.q c) := (R.of_q h).from
theorem from_ones (T : Finset I) : R.From T (R.q (ones T)) := (R.of_ones T).from
theorem from_neg_ones (T : Finset I) : R.From T (R.q (-ones T)) := (R.of_neg_ones T).from
theorem from_flag [Fact (1 < ℓ)] (h : Reads k n) (d : DependsOn k S) : R.From S (R.flag k) := (R.of_flag h d).from

theorem From.on_site [Infinite I] {R : Readings L ℓ I} (h : R.From S y) : y.In (On (range R.site) ·) := fun t => by
  simpa using (h t univ (subset_univ _) infinite_univ).on (τ := 1) fun _ ⟨γ, c, _, _, e⟩ => by simpa [← e] using R.on_site γ c

end Charts

namespace Readings
variable (R : Readings L ℓ I)

theorem factors_made (d : Disjoint S T) : Factors (R.Made S) (R.Made T) :=
  have ⟨τ, U, a, b⟩ := R.split S
  ⟨R.isLat_made S, R.isLat_made T, R.closed_made S, R.closed_made T, fun x y => by
    simpa only [← Aut.smul_inf, Aut.rk_smul] using (factors_on disjoint_compl_right).rk_inf (x.on a) ((y.mono d.subset_compl_left).on b)⟩

variable [Infinite I] {S T : Finset I} (d : Disjoint (S : Set I) T)
include d

theorem exists_apart : ∃ (τ : Aut L) (U : Set Site), (∀ {X}, R.IsMadeWithAuxDigits S X → On U (τ • X)) ∧ ∀ {X}, R.IsMadeWithAuxDigits T X → On Uᶜ (τ • X) := by
  obtain ⟨A, B, e, a, b⟩ : ∃ A B : Set I, Disjoint A B ∧ A.Infinite ∧ B.Infinite :=
    let f := Equiv.natSumNatEquivNat.toEmbedding.trans (_root_.Infinite.natEmbedding I)
    ⟨_, _, disjoint_range_iff.2 fun _ _ e => Sum.inl_ne_inr (f.injective e), infinite_range_of_injective (f.injective.comp Sum.inl_injective),
      infinite_range_of_injective (f.injective.comp Sum.inr_injective)⟩
  obtain ⟨τ, U, h, k⟩ := R.split (S ∪ A \ T)
  exact ⟨τ, U, fun x => (x _ subset_union_left ((a.sdiff T.finite_toSet).mono subset_union_right)).on h,
    fun x => (x _ (by grind) ((b.sdiff S.finite_toSet).mono (by grind))).on k⟩

theorem factors : Factors (R.IsMadeWithAuxDigits S) (R.IsMadeWithAuxDigits T) :=
  have ⟨τ, U, a, b⟩ := R.exists_apart d
  ⟨R.isLat_isMadeWithAuxDigits S, R.isLat_isMadeWithAuxDigits T, R.closed_isMadeWithAuxDigits S, R.closed_isMadeWithAuxDigits T, fun x y => by
    simpa only [← Aut.smul_inf, Aut.rk_smul] using (factors_on disjoint_compl_right).rk_inf (a x) (b y)⟩

end Readings

theorem SitedCharts.on_flags (R : SitedCharts L ℓ I) : y ∈ R.flags S → y.In (On (R.site '' S) ·) :=
  fun ⟨_, c, g, s, e⟩ => e ▸ fun t => Aut.on_smul (R.on_gate g) (On.mono (R.on_q c t) (image_mono s))

theorem SitedCharts.on_of (R : SitedCharts L ℓ I) (h : R.DependsOnlyOnDigits S y) : y.In (On (R.site '' S) ·) := fun t => by
  simpa using (h t).on (τ := 1) fun _ m => by simpa using R.on_flags m

theorem HasReadings.out [h : HasReadings L] (ℓ : ℕ) [Fact (1 < ℓ)] (I : Type) [Countable I] [Infinite I] : Nonempty (Readings L ℓ I) :=
  have ⟨R, e⟩ := h.sited ℓ I
  ⟨R.toCharts, e, R.site, fun γ c => image_univ ▸ R.on_flags ⟨γ, c, γ.2.choose_spec.2.mono (subset_univ _), subset_univ _, rfl⟩,
    fun S => ⟨1, R.site '' S, fun _ m => by simpa using R.on_flags m, fun _ m t => by simpa using On.mono (R.on_flags m t) (image_compl_subset R.site.injective)⟩⟩

end GaussianFoundations.Motives
