import Gln.GaussianModel.RankTwo.Descent.Sides.FlatAuxiliarySystems
import Gln.GaussianModel.RankTwo.Descent.Frames.GenericSurface
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Family
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.NefClasses
import Gln.GaussianModel.RankTwo.Points.Values.SystemLattices
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Separation

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Descent Points MeasureTheory
variable {p : ℝ × ℝ} {a b c d R R' ε ε' μ μ' x y κ τ : ℝ}

namespace Descent

theorem eventually_iff_nhdsGT_zero_atTop {P : ℝ × ℝ → Prop} : (∀ᶠ p in late, P p) ↔ ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ r in atTop, P (δ, r) := eventually_curry_iff

instance limitFilter_neBot : late.NeBot := ⟨fun h => (eventually_iff_nhdsGT_zero_atTop.1 (eventually_false_iff_eq_bot.2 h)).exists.elim fun _ h => h.exists.elim fun _ => id⟩

theorem tendsto_fst_nhdsGT_zero : Tendsto Prod.fst late (𝓝[>] 0) := fun _ h => eventually_iff_nhdsGT_zero_atTop.2 (mem_of_superset h fun _ h => .of_forall fun _ => h)

theorem tendsto_snd_eventualFilter_atTop : Tendsto Prod.snd late atTop := fun _ h => eventually_iff_nhdsGT_zero_atTop.2 (.of_forall fun _ => h)

theorem eventually_pos_and_pos : ∀ᶠ p in late, 0 < p.1 ∧ 0 < p.2 := (tendsto_fst_nhdsGT_zero.eventually self_mem_nhdsWithin).and (tendsto_snd_eventualFilter_atTop.eventually_gt_atTop 0)

@[simp] theorem blocksOf_zero : blocksOf p 0 0 = 0 := by simp [blocksOf, blocks]

theorem blocksOf_split (p a b) : blocksOf p a b = blocksOf p a 0 + blocksOf p 0 b := by simp [blocksOf, blocks]

theorem card_blocksOf : (blocksOf p a b).card = ⌊a / p.1⌋₊ + ⌊b / p.1⌋₊ := by simp [blocksOf, blocks]

theorem degree_blocks {δ r : ℝ} (d : 0 < δ) (p : 0 < r) (j k : ℕ) : Member.degree (blocks δ r j k) = ![j * δ + k * δ / r, k * δ + j * δ / r] := by
  ext i; fin_cases i <;> simp [blocks, d, p] <;> ring

theorem floor_mul_mem {δ : ℝ} (d : 0 < δ) (p : 0 ≤ a) : ⌊a / δ⌋₊ * δ ∈ Set.Icc (a - δ) a :=
  ⟨by linarith [(div_lt_iff₀ d).1 (Nat.lt_floor_add_one (a / δ))], (le_div_iff₀ d).1 (Nat.floor_le (by positivity))⟩

theorem eventually_abs_degree_blocksOf_sub_le (R : ℝ) (e : 0 < ε) : ∀ᶠ p in late, ∀ a ∈ Set.Icc 0 R, ∀ b ∈ Set.Icc 0 R, ∀ i, |Member.degree (blocksOf p a b) i - ![a, b] i| ≤ ε := by
  filter_upwards [eventually_pos_and_pos, (tendsto_fst_nhdsGT_zero.mono_right nhdsWithin_le_nhds).eventually_le_const e,
    (tendsto_snd_eventualFilter_atTop.const_div_atTop R).eventually_le_const e] with p ⟨d, r⟩ h k
  have {a b} (m : a ∈ Set.Icc 0 R) (n : b ∈ Set.Icc 0 R) : |⌊a / p.1⌋₊ * p.1 + ⌊b / p.1⌋₊ * p.1 / p.2 - a| ≤ ε := by
    have : ⌊b / p.1⌋₊ * p.1 / p.2 ∈ Set.Icc 0 ε := ⟨by positivity, by grw [(floor_mul_mem d n.1).2, n.2, k]⟩
    have := floor_mul_mem d m.1
    grind
  intro a m b n i
  rw [blocksOf, degree_blocks d r]; fin_cases i; exacts [this m n, this n m]

end Descent

namespace Points
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] (S : GenericSurface Ω) (f : SitedFieldEmbedding S.const.lin K) {X Y : Sys (Fun K)} {T : Sys Ω}

theorem toMap_eq_sysOver (T : Sys Ω) : (S.toMap f).sys T = sysOver S f T := by simpa [sysOver, fnOver] using S.toMap_sys f T.source T.kernel

theorem tendsto_sysOver_pads (t : 0 < τ) : Tendsto (fun q => (sysOver S f q.1, q.2)) (S.variety.pads τ) ((S.surf.map f).V.pads τ) := by
  simpa only [toMap_eq_sysOver] using (S.toMap f).tendsto_pads t

variable {S f} in
theorem over_iff_fnField : X.Over (S.surf.map f).V.const (S.surf.map f).V.field ↔ X.Over (Fun.const K).range (fnField S f) := by
  rw [Surf.const_eq, (S.surf.isChange f).field_eq_fnField]

variable {S} in
theorem fixed_sysOver {d : Fin 2 → ℝ} (o : T.Over S.const ⊤) (h : ∀ i, ∀ Λ ≥ 0, (S.height i).tilt T Λ ≤ d i) :
    (S.surf.map f).Fixed (sysOver S f T) ∧ ∀ i, (S.surf.map f).degrees (sysOver S f T) i ≤ d i := by
  have o : S.variety.family.Over fun _ => T := .of_forall fun _ => o
  have ⟨r, l⟩ := o.rational (a := d) fun i Λ => (Change.tilt_family ..).trans_le (h i _ Λ.cast_nonneg)
  rw [← toMap_eq_sysOver]
  have x : (S.surf.map f).Fixed ((S.toMap f).sys T) := (S.toMap f).family.rational r
  exact ⟨x, fun i => ((x.cls_fst i).trans (congrFun ((S.toMap f).family.deg o) i)).trans_le (l i)⟩

theorem fixed_prod (s) : (S.surf.map f).Fixed (sysOver S f (S.prod s)) := (fixed_sysOver f (S.over_prod s) fun i _ => S.tilt_prod s i).1

theorem degrees_prod_le (s i) : (S.surf.map f).degrees (sysOver S f (S.prod s)) i ≤ Member.degree s i :=
  (fixed_sysOver f (S.over_prod s) fun i _ => S.tilt_prod s i).2 i

variable {S f}

theorem degrees_mul (x : (S.surf.map f).Fixed X) (y : (S.surf.map f).Fixed Y) (i) :
    (S.surf.map f).degrees (X * Y) i = (S.surf.map f).degrees X i + (S.surf.map f).degrees Y i := congrArg (·.1 i) (Surf.cls_mul x y)

theorem degrees_nonneg (x : (S.surf.map f).Fixed X) (i) : 0 ≤ (S.surf.map f).degrees X i := (Varieties.deg_nonneg ..).trans (x.cls_fst i).ge

namespace Quadrics
variable (Q : Quadrics S f) {U U' : Set Lattices.Lat} {F G : Samp K.Res Q.P} {M : Samp K Q.P}

theorem above_univ : Q.above .univ = Q.w := by simp [above]

theorem above_le (U) : Q.above U ≤ Q.w := Weight.restrict_le _ _

theorem above_mono (h : U ⊆ U') : Q.above U ≤ Q.above U' := Weight.restrict_le_restrict _ (Set.preimage_mono h)

theorem mass_above (u : MeasurableSet U) : (Q.above U).mass = volume.real U := by
  rw [← integral_indicator_one u, ← Q.law (measurable_one.indicator u) ((Bdd.const 1).indicator U)]; simp; rfl

theorem blockFibre_zero : Q.blockFibre p 0 0 = 1 := by simp [blockFibre]

theorem blockFibre_split (p a b) : Q.blockFibre p a b = Q.blockFibre p a 0 * Q.blockFibre p 0 b := by simp [blockFibre, blocksOf_split p a b]

theorem rank_blockFibre (z) : (Q.blockFibre p a b).rank z = (S.prod (blocksOf p a b)).rank := by simp [S.rank_prod]

theorem hasRank_blockFibre (w p a b) : (Q.blockFibre p a b).HasRank w (S.prod (blocksOf p a b)).rank := .of_forall Q.rank_blockFibre

variable {Q}

theorem deficit_above (r : F.HasRank Q.w x) (u : MeasurableSet U) (Λ) : F.deficit (Q.above U) Λ = Λ * (volume.real U * x) - F.hull (Q.above U) Λ := by
  rw [Samp.deficit, (r.restrict _).mean_eq, Q.mass_above u]

theorem full_iff (r : F.HasRank Q.w x) (u : MeasurableSet U) : Q.Full F x κ U p a b μ ε ↔
    κ * (x * (S.prod (blocksOf p a b)).rank) * (volume.real U * μ - ε) ≤ (F * Q.blockFibre p a b).hull (Q.above U) (κ * μ) := by
  rw [Full, deficit_above (r.mul (Q.hasRank_blockFibre ..)) u]; constructor <;> intro <;> linarith

theorem full_zero : Q.Full F x κ U p 0 0 μ ε ↔ F.deficit (Q.above U) (κ * μ) ≤ ε * κ * x := by simp [Full, Q.blockFibre_zero]

theorem Full.mono (h : Q.Full F x κ U p a b μ ε) (u : U' ⊆ U := by simp) (m : μ' ≤ μ := by linarith) (e : ε ≤ ε' := by linarith)
    (m0 : 0 ≤ μ' := by positivity) (k : 0 ≤ κ := by positivity) (x0 : 0 ≤ x := by first | positivity | simp [mul_nonneg, Sys.rank_nonneg]) : Q.Full F x κ U' p a b μ' ε' := by
  have := (S.prod (blocksOf p a b)).rank_nonneg
  exact ((Samp.deficit_le_of_le _ (Q.above_mono u)).trans (Samp.deficit_mono _ _ (by gcongr))).trans (le_trans h (by gcongr))

theorem Full.mul_left (h : Q.Full F x κ U p a b μ ε) (r : G.RankLE Q.w y) (y0 : 0 ≤ y := by first | positivity | simp [mul_nonneg, Sys.rank_nonneg])
    (l : 0 ≤ κ * μ := by positivity) : Q.Full (G * F) (y * x) κ U p a b μ ε := by
  rw [Full] at h ⊢
  grw [mul_assoc, (r.restrict _).deficit_mul_le, h]; exact le_of_eq (by ring)

theorem IsFlat.mono {q : Sys Ω × ℝ} (h : Q.IsFlat q M p R ε) (k : 0 ≤ q.2) (r : R' ≤ R := by linarith) (e : ε ≤ ε' := by linarith) : Q.IsFlat q M p R' ε' :=
  ⟨h.lattice, fun a m b n => (h.full a ⟨m.1, m.2.trans r⟩ b ⟨n.1, n.2.trans r⟩).mono (m0 := mul_nonneg m.1 n.1)⟩

theorem _root_.RankTwoForms.Points.Sample.IsLattice.fibreRank (l : Q.IsLattice Q.w X M) : (M.map red).HasRank Q.w X.rank := (l.hasRank Q.generic).map _

end Quadrics
end RankTwoForms.Points
