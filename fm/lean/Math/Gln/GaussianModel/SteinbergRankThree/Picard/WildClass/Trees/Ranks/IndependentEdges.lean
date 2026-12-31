import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Ranks.IndependentIdealSum
import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Forests.SaturatedIdeal
import Gln.GaussianModel.SteinbergRankThree.LineBundles.IntersectionForm.Forests.LevelFunctionsFactors
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Kunneth.LatticeGenerators

noncomputable section

namespace SteinbergRankThree.Lam.Widths

open GaussianFoundations Maass RankTwoForms Half Bundles Finset Filter MulOpposite
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι κ : Type} [Fintype ι]
  (L : Label K (ι → Hs) (ι → Γ) (ι → G)) {ρ τ : σ → (ι → G) → (ι → Hs) → ℝ≥0}

variable (σ ι) in
def bounded : Submonoid ((σ → (ι → G) → (ι → Hs) → ℝ≥0) × (σ → (ι → G) → (ι → Hs) → ℝ≥0)) where
  carrier := {p | ∃ μ, IsMetric μ ∧ p.1 ≤ᶠ[σ.𝒰] μ * p.2}
  one_mem' := ⟨1, .const one_pos, by simp [EventuallyLE]⟩
  mul_mem' := fun ⟨μ, a, b⟩ ⟨ν, c, d⟩ => ⟨μ * ν, a.mul c, mul_mul_mul_comm μ _ ν _ ▸ b.mul_le_mul' d⟩

theorem bounded_metric (a : IsMetric ρ) (b : IsMetric τ) (p : ∀ i g z, τ i g z ≠ 0) : (ρ, τ) ∈ bounded σ ι :=
  ⟨_, a.div b, .of_forall fun i g z => (div_mul_cancel₀ _ (p i g z)).ge⟩

theorem T_le_of_bounded {j : Cocycle σ _ _} (h : (ρ, τ) ∈ bounded σ ι) (a : IsNef ρ) (b : IsNef τ) (k : j.Keeps τ) : L.T j ρ ≤ L.T j τ := fun _ m =>
  let ⟨_, u, l⟩ := h
  let ⟨s, t, m⟩ := (Label.mem_T a.1).1 m
  Label.mem_T_of_le s b k ((IsMetric.size t).mul u) (m.mono fun _ => l.mono fun _ l g _ z _ => (mul_le_mul_right (l g z) _).trans (mul_assoc ..).ge)

theorem eventually_keeps {ν} (m : ν ∈ Bundles.powers (ι → G) (.pi fun _ : ι => polarisation)) {t : ℝ} (p : 0 ≤ t) : ∀ᶠ w : ι → ℝ in atTop, ∃ v : ι → ℝ,
    (Cocycle.pi fun b => canonical (σ := σ) (w b)).Keeps ((piWeight fun b => metric (v b)) * ν.weight t) := by
  obtain ⟨k, e⟩ := m.2
  filter_upwards [eventually_ge_atTop fun _ => (2 * k : ℕ) * t] with w l
  refine ⟨(w · - (2 * k : ℕ) * t), ((Cocycle.Keeps.pi fun _ => keeps_metric _).mul (ν.keeps_weight t)).same fun γ => ?_⟩
  filter_upwards [eventually_all.2 fun b => scaledExponent_add (σ := σ) (sub_nonneg.2 (l b)) (mul_nonneg (2 * k).cast_nonneg p), eventually_exponent_nat_mul (2 * k) t] with i x y
  simp only [sub_add_cancel, y] at x
  ext z
  change (∏ b, _ ^ _) * ν.factor γ z ^ _ = ∏ b, _ ^ _
  rw [e]; change _ * ((∏ b, _ ^ 6) ^ _) ^ _ = _
  simp only [x, ← prod_pow, ← prod_mul_distrib, ← pow_mul, ← pow_add]
  congr! 2; ring

theorem tame_hsMap (c : ι) : (hsMap c).TameCanon (.pi fun _ => polarisation) := by
  classical
  have n (c : ι) := (hsMap c).nef (nef_line polarisation)
  refine ⟨⟨_, 1, .sum (s := univ.erase c) fun c _ => n c, fun γ z => ?_⟩, _, 0, n c, by simp⟩
  rw [← Line.factor_add, add_sum_erase _ (fun c => (hsMap c).line (polarisation.line G)) (mem_univ c)]
  simp [Polarisation.pi]

theorem independent [DecidableEq ι] [Fintype κ] {a b : κ → ι} {d : κ → ℕ} {ψ : κ → Gt → ℝ} {o} (h : ∀ c, IsLogEdge (ψ c)) (inj : b.Injective)
    (deep : ∀ c k, a k = b c → d c < d k) (needs : ∀ S : Finset κ, Needs o (∏ c ∈ S, graphWeight (σ := σ) (a c) (b c) (ψ c))) :
    Independent L (fun c => graphWeight (a c) (b c) (ψ c)) d := fun S E l => by
  classical
  obtain ⟨μ, m, div⟩ := (isForest_hsBranch (fun c e => (deep c c e).false) h inj deep).divides (K := K) fun _ => ⟨tame_hsMap _, tame_hsMap _⟩
  choose ν n nef using fun c => (h c).exists_power (σ := σ) (tame_hsMap (a c)) (tame_hsMap (b c))
  obtain ⟨t, p, le⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun c => (h c).finite.eventually_all.2 fun x _ => eventually_ge_atTop x)).exists
  filter_upwards [eventually_keeps (σ := σ) (add_mem (sum_mem (t := univ) fun c _ => n c) m) p.le, eventually_ge_atTop o] with w ⟨v, k⟩ wide
  rw [Line.add_weight, ← mul_assoc] at k
  set ρ := (piWeight fun b => metric (σ := σ) (v b)) * (∑ c, ν c).weight t
  let r (c) := logWeight (σ := σ) (hsMap (a c)) (hsMap (b c)) (ψ c)
  have M : IsMetric ρ := (IsMetric.pi fun _ => isMetric_metric _).mul (Line.isMetric _ t)
  have N (U : Finset κ) : IsNef (ρ * ∏ c ∈ U, r c) := by
    have e : (∑ c, ν c).weight (σ := σ) t = ∏ c, (ν c).weight t := by induction (univ : Finset κ) using Finset.induction <;> simp [*, Line.add_weight]
    rw [mul_assoc, e, ← Fintype.prod_ite_mem U, ← prod_mul_distrib]
    refine (IsNef.pi fun _ => isNef_metric _).mul (prod_induction _ IsNef (fun _ _ => .mul) .one fun c _ => ?_)
    split_ifs
    exacts [nef c _ t (h c).1 le_rfl fun u => le c _ ⟨u, rfl⟩, by simpa using (n c).1.isNef t]
  have same (U : Finset κ) : ideal L (∏ c ∈ U, graphWeight (a c) (b c) (ψ c)) w = L.T (.pi fun b => canonical (w b)) (ρ * μ.weight t * ∏ c ∈ U, r c) := by
    have x : IsNef (ρ * μ.weight t * ∏ c ∈ U, r c) := mul_right_comm ρ .. ▸ (N U).mul (m.1.isNef t)
    have y := ((needs U).mono wide).isNef
    have A := IsMetric.pi fun b => isMetric_metric (σ := σ) (w b)
    have B := M.mul (μ.isMetric t)
    have C := mul_mem (bounded_metric A B fun i g z => by simp [ρ, piWeight, prod_eq_zero_iff, metric, Line.weight]) (prod_mem (t := U) fun c _ =>
      show (graphWeight (a c) (b c) (ψ c), r c) ∈ _ from ⟨1, .const one_pos, .of_forall fun i g z => by simpa using (h c).gapWeight_le (hsMap (a c)) (hsMap (b c)) i g z⟩)
    have D := mul_mem (bounded_metric B A fun i g z => by simp [piWeight, prod_eq_zero_iff, metric]) (prod_mem (t := U) fun c _ =>
      show (r c, graphWeight (a c) (b c) (ψ c)) ∈ _ from ⟨_, .size _, ((h c).le_gapWeight (hsMap (a c)) (hsMap (b c))).choose_spec⟩)
    rw [← prod_mk_prod] at C D
    exact (T_le_of_bounded L C y x (k.mul_right (.of_invariant (by simp [r])))).antisymm (T_le_of_bounded L D x y ((needs U).keeps_mul w))
  rintro s ⟨x, y⟩
  obtain ⟨u, x⟩ := Label.mem_T_iff_dilate.1 ((same S).le x)
  have := div L _ ρ M (fun c i g => .mul (fun z y e => prod_congr rfl fun k _ => by
    by_cases n : k = b c <;> simp [metric, n, ← canon_congr e]) (Line.level _ _ t i g)) N t p k S E l _ x
      (Submodule.smul_mem _ _ (SetLike.le_def.1 (iSup₂_mono fun c _ => by simpa only [prod_singleton] using! (same {c}).le) y))
  rw [← one_smul (Bop K)ᵐᵒᵖ s, ← op_one, ← dilate_zero (K := K), ← add_neg_cancel u, dilate_add, op_mul, mul_smul]
  refine Submodule.smul_mem _ _ ((Submodule.restrictScalars_mem (UnitBallSubring₆ K) ..).1 (SetLike.le_def.1 (iSup₂_le fun c i s m => ?_) this))
  refine Submodule.mem_iSup_of_mem c (Submodule.mem_iSup_of_mem i ?_)
  have e := same (insert c S)
  simp only [prod_insert fun m => (l c i c m).1 rfl] at e
  rw [e, mul_comm (r c), ← mul_assoc]
  exact Label.mem_T_of_lat m

end SteinbergRankThree.Lam.Widths
