import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.EtaleSheets
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.LengthSuperharmonic
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.Hypersurface
import Gln.GaussianModel.SteinbergForms.Deformation.Grid.EtaleCover
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

noncomputable section
namespace SteinbergForms.Length
open Filter Topology GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half Set MvPolynomial
open SteinbergRankThree (AdicField)
open SteinbergRankThree.Half.Vertex (κ res ellAdicClosureIntegers residue res_ne_zero)
open SteinbergForms.Deform (IsCover Tame nearVertex)
open scoped NNReal

theorem monotone_of_concave {f : ℝ → ℝ} (p : ∀ θ ≥ 0, 0 ≤ f θ) (c : ConcaveOn ℝ (Ici 0) f) {s t} (q : 0 ≤ s) (l : s ≤ t) : f s ≤ f t := by
  refine le_of_tendsto (x := 𝓝[>] 0) ((Continuous.tendsto' (f := fun w : ℝ => (1 - w) * f s) (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with w ⟨a, b⟩
  have m : 0 ≤ s + (t - s) / w := add_nonneg q (div_nonneg (sub_nonneg.2 l) a.le)
  exact (le_add_of_nonneg_right (mul_nonneg a.le (p _ m))).trans ((c.2 q m (sub_nonneg.2 b.le) a.le (by ring)).trans_eq (by
    congr 1; simp only [smul_eq_mul]; field_simp; ring))

theorem exists_image_poly {L ι : Type} [Field L] [Fintype ι] {S : Set (ι → L)} (ne : S.Nonempty) (p q : ι → MvPolynomial ι L) (n : ∀ i, ∀ y ∈ S, (q i).eval y ≠ 0)
    {f : MvPolynomial ι L} (nf : f ≠ 0) : ∃ c ≠ (0 : MvPolynomial ι L), ∀ y ∈ S, f.eval y = 0 → c.eval (fun i => (p i).eval y / (q i).eval y) = 0 := by
  let M : Submonoid (MvPolynomial ι L) := ⟨⟨{q | ∀ y ∈ S, q.eval y ≠ 0}, fun a b y m => by simp [a y m, b y m]⟩, by simp⟩
  have le : M ≤ nonZeroDivisors _ := le_nonZeroDivisors_of_noZeroDivisors fun h => ne.elim fun y m => h y m (map_zero _)
  have := IsLocalization.isDomain_localization le
  have inj := IsLocalization.injective (Localization M) le
  have := (faithfulSMul_iff_algebraMap_injective ..).2 inj
  have := IsLocalization.isAlgebraic (Localization M) M
  let x (i) := IsLocalization.mk' (Localization M) (p i) (⟨q i, n i⟩ : M)
  obtain ⟨c, nc, g, e⟩ : ∃ c ≠ (0 : MvPolynomial ι L), algebraMap _ _ f ∣ c.aeval x := by
    by_cases h : AlgebraicIndependent L x
    swap
    · obtain ⟨c, z, n⟩ := not_forall₂.1 (mt algebraicIndependent_iff.2 h); exact ⟨c, n, z ▸ dvd_zero _⟩
    have a := (h.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [← trdeg_add_eq L (MvPolynomial ι L), trdeg_eq_zero (A := Localization M)]; simp)).isAlgebraic
    obtain ⟨⟨r, m⟩, n, d⟩ := (a.1 (algebraMap _ _ f)).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _ inj).2 nf))
    obtain ⟨c, rfl⟩ := (Algebra.adjoin_range_eq_range_aeval L x).le m
    exact ⟨c, by rintro rfl; exact n (Subtype.ext (map_zero _)), d⟩
  refine ⟨c, nc, fun y m z => ?_⟩
  let φ := IsLocalization.liftAlgHom (S := Localization M) (f := aeval (R := L) y) fun q : M => (q.2 y m).isUnit
  have k (i) : φ (x i) = (p i).eval y / (q i).eval y := (IsLocalization.lift_mk'_spec ..).2 (mul_div_cancel₀ _ (n i y m)).symm
  have e := congrArg φ e
  rw [comp_aeval_apply, funext k] at e; simpa [show φ (algebraMap _ _ f) = 0 from (IsLocalization.lift_eq ..).trans z] using e

variable [SteinbergRankThree.Datum] {σ : Scale} {P : Type} [Leaf P] {Y : Set P} {z : P} {t : P → Var P → Cl}

theorem exists_reduction (m : z ∈ region P 0) {p : MvPolynomial (Var P) Cl} (l : ∀ y ∈ region P 0, ‖p.eval (coord y)‖ ≤ 1) :
    ∃ q : MvPolynomial (Var P) κ, ∀ y ∈ region P 0, q.eval (fun v => res (coord y v)) = res (p.eval (coord y)) := by
  obtain rfl | n := eq_or_ne p 0
  · exact ⟨0, by simp⟩
  obtain ⟨d, md, mx⟩ := p.support.exists_max_image (‖p.coeff ·‖) (by simpa)
  rw [mem_support_iff] at md
  obtain ⟨q, e⟩ : (p.coeff d)⁻¹ • p ∈ range (MvPolynomial.map (algebraMap ellAdicClosureIntegers Cl)) := mem_range_map_iff_coeffs_subset.2 fun c mc => by
    obtain ⟨e, k, rfl⟩ := mem_coeffs_iff.1 mc
    exact ⟨⟨_, show ‖((p.coeff d)⁻¹ • p).coeff e‖ ≤ 1 by simpa using inv_mul_le_one_of_le₀ (mx e (support_smul k)) (norm_nonneg _)⟩, rfl⟩
  have k (x) : p.eval x = p.coeff d * q.aeval x := by rw [← aeval_map_algebraMap Cl, e]; simp [md]
  have one : q.coeff d = 1 := Subtype.ext (by simpa [coeff_map, md] using congr(($e).coeff d))
  obtain ⟨y, my, u⟩ := Deform.exists_nnnorm_aeval m (p := q) (ne_zero_iff.2 ⟨d, by simp [coeff_map, one]⟩)
  have b : ‖p.coeff d‖₊ ≤ 1 := by simpa [k, u] using show ‖p.eval (coord y)‖₊ ≤ 1 from l y my
  exact ⟨(C (⟨_, b⟩ : ellAdicClosureIntegers) * q).map residue, fun y m => by rw [← Deform.res_aeval m.1, k, map_mul, aeval_C]; rfl⟩

theorem exists_base_poly (m : z ∈ region P 0) (h : ∀ i, (t · i) ∈ Tame P) {f : MvPolynomial (Var P) κ} (n : f ≠ 0) :
    ∃ (c : MvPolynomial (Var P) ellAdicClosureIntegers) (x : Var P → Cl), ‖x‖ ≤ 1 ∧ ∀ y ∈ region P 0, ‖c.aeval x‖ ≤ ‖c.aeval (t y)‖ → f.eval (fun v => res (coord y v)) ≠ 0 := by
  have frac (i) : ∃ p q : MvPolynomial (Var P) κ, ∀ y ∈ region P 0, q.eval (fun v => res (coord y v)) ≠ 0 ∧
      p.eval (fun v => res (coord y v)) / q.eval (fun v => res (coord y v)) = res (t y i) := by
    obtain ⟨_, fn⟩ := (h i).1
    obtain ⟨p, q, ⟨s, es⟩, e⟩ := exists_quotient fn
    replace e (y : P) : p.eval (coord y) = t y i * q.eval (coord y) := by simpa [fn.constantCoeff_taylor] using congr(($(e y)).constantCoeff).symm
    have u (y) (m : y ∈ region P 0) : ‖q.eval (coord y)‖ = 1 := es y ▸ norm_wallProd m s
    obtain ⟨⟨a, ea⟩, b, eb⟩ := And.intro (exists_reduction m (p := p) fun y m => by rw [e, norm_mul, u y m, mul_one]; exact Tame.le_one (f := (t · i)) (h i) m)
      (exists_reduction m fun y m => (u y m).le)
    refine ⟨a, b, fun y m => ?_⟩
    have n := res_ne_zero.2 (NNReal.eq (u y m))
    rw [ea y m, eb y m, e, Vertex.res_mul (Tame.le_one (h i) m) (u y m).le]; exact ⟨n, mul_div_cancel_right₀ _ n⟩
  choose p q k using frac
  obtain ⟨c, n, van⟩ := exists_image_poly (S := (fun (y : P) v => res (coord y v)) '' region P 0) (.image _ ⟨z, m⟩) p q (fun i => forall_mem_image.2 fun y m => (k i y m).1) n
  obtain ⟨c, rfl⟩ := map_surjective residue IsLocalRing.residue_surjective c
  obtain ⟨x, n⟩ := not_forall.1 (mt MvPolynomial.funext n)
  choose a la ea using fun v => Vertex.exists_res (x v)
  have u : ‖c.aeval a‖₊ = 1 := res_ne_zero.1 (by rwa [Deform.res_aeval la, _root_.funext ea])
  refine ⟨c, a, pi_nnnorm_le_iff.2 la, fun y m l z => ?_⟩
  have lt (i) := Tame.le_one (h i) m
  have z := van _ ⟨y, m, rfl⟩ z
  simp only [(k _ y m).2, ← Deform.res_aeval lt] at z
  refine res_ne_zero.2 (le_antisymm ?_ (u.ge.trans l)) z
  exact (congrArg _ (aeval_algebraMap_apply Cl (fun i => (⟨_, lt i⟩ : ellAdicClosureIntegers)) c)).trans_le (aeval (S₁ := ellAdicClosureIntegers) _ c).2

theorem inner_height (m : z ∈ region P 0) {a b : ℝ≥0} (p : 1 ≤ a) (l : a < b) : Inner {z : P | height z ≤ a} {z | height z ≤ b} := by
  obtain ⟨R, lR⟩ := pow_unbounded_of_one_lt a one_lt_ell
  have u {w} (k : w ∈ walls (P := P)) : ‖w (coord z)‖ = 1 := by simpa [wallProd] using norm_wallProd m {⟨w, k⟩}
  have inv {w} (k : w ∈ walls (P := P)) (y : P) (a : ℝ≥0) : ‖(w (coord y))⁻¹‖ ≤ a ↔ ‖w (coord z)‖ ≤ a * ‖w (coord y)‖ := by
    rw [u k, norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.2 (wall_ne_zero k y))]
  refine ((inner_around (R := R) z (δ := a) (δ' := b) (one_pos.trans_le p) l).sep (isFn_coord (𝕜 := ⊥)) a.2 l).mono (fun y (h : _ ≤ a) => ?_) fun y h =>
    height_le.2 ⟨p.trans l.le, ?_⟩
  · refine ⟨⟨mem_region_iff_height.2 (h.trans lR.le), fun w k => ⟨?_, (inv k y a).1 ((le_height (.inr ⟨w, k, rfl⟩) y).trans h)⟩⟩,
      pi_nnnorm_le_iff.2 fun i => (coord_le_height y i).trans h⟩
    obtain ⟨c, n, e⟩ := Leaf.isWall w k
    rw [u k, mul_one, e]
    exact ultrametric_norm_add_le₇ (by grw [norm_algebraMap', norm_fst_le, n]; exact p)
      (ultrametric_norm_sum_le₈ fun i _ => by grw [norm_smul, norm_le_pi_norm c.2, norm_snd_le, n, one_mul]; exact (coord_le_height y i).trans h)
  rintro _ (⟨i, rfl⟩ | ⟨w, k, rfl⟩)
  exacts [(norm_le_pi_norm (coord y) i).trans h.2, (inv k y b).2 (h.1.2 w k).2]

theorem exists_fibred_cover (c : IsCover t) (m : z ∈ region P 0) (i : Y ∈ nearVertex P) : ∃ (μ : Cl) (Z : Set P), ∃ b > (1 : ℝ), 1 < ‖μ‖ ∧ Z ⊆ Y ∧ Inner (region P 0) Z ∧
    (∀ z ∈ Z, ‖t z‖ ≤ 1 → z ∈ region P 0) ∧ ∀ r ∈ Ico 0 b, ∀ τ : Var P → Cl, ‖τ‖ < 1 →
      ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d), Nonempty d ∧ Nonempty (Fibred d {z ∈ Z | ‖t z‖ ≤ 1 ⊔ r} Z (fun z => μ⁻¹ • (t z - τ)) (‖μ‖⁻¹ * (1 ⊔ r))) := by
  obtain ⟨𝕜, fn⟩ := c.eventually_isFn.exists
  obtain ⟨ρ, ρ₁, near⟩ := Deform.eventually_nearVertex.1 (Eventually.and i (c.height_le.and (eventually_all.2 fun i => eventually_all.2 fun j =>
    Deform.eventually_lt m (((fn i).sub (isFn_coord i)).coeff_taylor (.single j 1)) fun z m => (c.near i j z m).trans_lt (inv_lt_one_of_one_lt₀ one_lt_ell))))
  obtain ⟨μ, (μ₁ : 1 < ‖μ‖), lμ⟩ := exists_nnnorm_between ρ₁
  obtain ⟨b, b₁, lb⟩ := exists_between μ₁
  have q := one_pos.trans μ₁
  have inn := inner_height m (a := ‖μ‖₊) μ₁.le lμ
  refine ⟨μ, {z | height z ≤ ρ}, b, b₁, μ₁, fun z h => (near z h).1, inn.mono (fun z m => (Deform.height_eq_one m).trans_le μ₁.le) .rfl,
    fun z h l => mem_region_iff_height.2 ((near z h).2.1.trans (max_le le_rfl l)), fun r mr τ lτ => ?_⟩
  have iff (z) {r : ℝ} (p : 1 ≤ r) : ‖μ⁻¹ • (t z - τ)‖ ≤ ‖μ‖⁻¹ * r ↔ ‖t z‖ ≤ r := by
    rw [norm_smul, norm_inv, mul_le_mul_iff_right₀ (inv_pos.2 q), ← mem_closedBall_iff_norm,
      ← IsUltrametricDist.closedBall_eq_of_mem (mem_closedBall_zero_iff.2 (lτ.le.trans p)), mem_closedBall_zero_iff]
  have low (z h) (l : ‖t z‖ ≤ ‖μ‖) : height z ≤ ‖μ‖₊ := (near z h).2.1.trans (max_le μ₁.le l)
  have lr := max_lt b₁ mr.2
  have inn' : Inner {z ∈ {z | height z ≤ ρ} | ‖t z‖ ≤ 1 ⊔ r} {z ∈ {z | height z ≤ ρ} | ‖t z‖ ≤ b} :=
    (inn.sep fn (by positivity) lr).mono (fun z h => ⟨low z h.1 (h.2.trans (lr.trans lb).le), h.2⟩) .rfl
  obtain ⟨𝕜', le, hμ, hτ⟩ := ((eventually_ge_atTop 𝕜).and ((Coef.eventually_mem μ⁻¹).and (eventually_all.2 fun v => Coef.eventually_mem (τ v)))).exists
  refine exists_fibred inn (fun v => (isFn_const hμ).mul (((fn v).mono le).sub (isFn_const (hτ v))))
    (fun z h l => low z h ((iff z μ₁.le).1 (by rwa [inv_mul_cancel₀ q.ne']))) inn' ⟨by positivity, (inv_mul_lt_one₀ q).2 lb⟩ (fun z h => ⟨h.1, (iff z b₁.le).2 h.2⟩)
    ((inv_mul_lt_one₀ q).2 (lr.trans lb)) (fun z h l => ⟨h, (iff z le_sup_left).1 l⟩)
    ((inn'.lifts fn (B := b + ρ) (fun z h v => norm_sub_le_of_le ((norm_le_pi_norm _ v).trans h.2) ((coord_le_height z v).trans h.1))
      fun z h => (near z h.1).2.2).affine fn (norm_pos_iff.1 q) τ) fun _ F n => ?_
  have lz : ‖t z‖ ≤ 1 := pi_nnnorm_le_iff.2 fun i => Tame.le_one (c.tame i) m
  obtain ⟨y, l, n⟩ := exists_tate_ne_near n (inv_pos.2 q) (inv_lt_one_of_one_lt₀ μ₁) (mul_one ‖μ‖⁻¹ ▸ (iff z le_rfl).2 lz)
  have l : ‖t z + μ • y - t z‖ < 1 := by rwa [add_sub_cancel_left, norm_smul, ← lt_div_iff₀' q, one_div]
  obtain ⟨w, e, d⟩ := c.hensel m l
  have mw := Deform.mem_vertex m (d.trans_lt l)
  exact ⟨w, ⟨(Deform.height_eq_one mw).trans_le ρ₁.le, le_trans (pi_nnnorm_le_iff.2 fun i => Tame.le_one (f := (t · i)) (c.tame i) mw) b₁.le⟩, by
    rwa [e, add_sub_right_comm, smul_add, inv_smul_smul₀ (norm_pos_iff.1 q)]⟩

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

theorem _root_.SteinbergForms.Deform.IsCover.schwarz (c : IsCover t) (i : Y ∈ nearVertex P) : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ u, IsLength K Y u →
    (∀ z ∈ Y, (∀ θ ≥ 0, 0 ≤ u θ z) ∧ ConcaveOn ℝ (Ici 0) (u · z)) → ∀ τ : Var P → Cl, ‖τ‖ < 1 → ∀ η > 0, ∀ θ ≥ 0, ∀ a κ b C : ℝ,
      (∀ z ∈ Y, ‖t z‖ ≤ (ℓ : ℝ) ^ s → a ≤ u θ z) → (∀ᶠ θ' in atTop, ∀ z ∈ region P 0, ‖t z - τ‖ ≤ (ℓ : ℝ) ^ (-C - θ' / η) → κ * θ' - b ≤ u θ' z) →
        ∀ z ∈ region P 0, a + κ * (η * s) ≤ u (θ + η * s) z := by
  obtain e | ⟨z₀, m₀⟩ := (region P 0).eq_empty_or_nonempty
  · simp [e]
  obtain ⟨μ, Z, r, r₁, μ₁, sub, inn, vert, fib⟩ := exists_fibred_cover c m₀ i
  filter_upwards [nhdsWithin_le_nhds ((Real.continuousAt_const_rpow (b := 0) l_pos.ne').eventually_lt_const (u := r) (by simpa)), self_mem_nhdsWithin]
    with s (ls : _ < r) (ps : 0 < s) u h hu τ lτ η pη θ pθ a k b C ha hb z m
  obtain ⟨d, _, _, _, ⟨S⟩⟩ := fib _ ⟨by positivity, ls⟩ τ lτ
  have one := Real.one_le_rpow one_lt_l.le ps.le
  rw [max_eq_right one] at S
  replace h := h.mono sub
  have qμ := one_pos.trans μ₁
  have nμ := norm_pos_iff.1 qμ
  have mono {z} (m : z ∈ Z) {s t} := monotone_of_concave (s := s) (t := t) (hu z (sub m)).1 (hu z (sub m)).2
  by_contra! bad
  obtain ⟨s₀, l₀, bad⟩ := exists_Ioc_subset_of_mem_nhds ((eventually_gt_nhds ps).and
    ((Continuous.tendsto (f := fun s => a + k * (η * s)) (by fun_prop) s).eventually_const_lt bad)) (exists_lt s)
  obtain ⟨π, (lo : (ℓ : ℝ) ^ (-s) < ‖π‖), (hi : ‖π‖ < (ℓ : ℝ) ^ (-s₀))⟩ := exists_nnnorm_between (NNReal.rpow_lt_rpow_of_exponent_lt one_lt_ell (neg_lt_neg l₀))
  have qs := Real.rpow_pos_of_pos l_pos (-s)
  have qπ := qs.trans lo
  have nπ := norm_pos_iff.1 qπ
  obtain ⟨s', eπ⟩ := SteinbergRankThree.Bop.exists_rpow qπ
  have ms : s' ∈ Ioc s₀ s := by simpa [← eπ, Real.rpow_lt_rpow_left_iff one_lt_l, Real.rpow_le_rpow_left_iff one_lt_l] using And.intro hi lo.le
  obtain ⟨ps', bad⟩ := bad ms
  refine bad.not_ge (le_trans (le_of_forall_pos_le_add fun ε pε => ?_) (mono (inn.subset m) (s := θ + η * s') (by positivity) (by grw [ms.2])))
  obtain ⟨f, nf, least⟩ := h.exists_hypersurface inn (θ := θ + η * s') (by positivity) pε m
  obtain ⟨g, x, lx, good⟩ := exists_base_poly m c.tame nf
  have top : Tendsto (fun M : ℕ => η * (M * s' + -(s' + |C|))) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const ps')).const_mul_atTop pη
  refine (sub_zero _).ge.trans (le_of_tendsto ((tendsto_const_div_atTop_nhds_zero_nat (a + b + k * η * (s' + |C|))).const_sub _) ?_)
  filter_upwards [eventually_gt_atTop 1, top.eventually hb, top.eventually_ge_atTop 0] with M big hb pM
  have lt : ‖π‖ < 1 := eπ ▸ Real.rpow_lt_one_of_one_lt_of_neg one_lt_l (neg_neg_of_pos ps')
  have ltM := pow_le_one₀ (n := M) qπ.le lt.le
  obtain ⟨y, ly, ny⟩ := exists_tate_ne S.ne (r := ‖μ‖⁻¹ * ‖π‖ ^ M) (by positivity) ((inv_mul_lt_one₀ qμ).2 (ltM.trans_lt μ₁))
  have ly' : ‖μ • y‖ ≤ ‖π‖ ^ M := by rwa [norm_smul, ← le_inv_mul_iff₀ qμ]
  have add {v w : Var P → Cl} {r} (a : ‖v‖ ≤ r) (b : ‖w‖ ≤ r) := (IsUltrametricDist.norm_add_le_max v w).trans (max_le a b)
  obtain ⟨w, lw, rfl⟩ : ∃ w, ‖w‖ ≤ 1 ∧ x = τ + μ • y + w := ⟨-(τ + μ • y) + x, add ((norm_neg _).trans_le (add lτ.le (ly'.trans ltM))) lx, by abel⟩
  have key := S.circles (w := (π⁻¹ * μ⁻¹) • w) h (fun z m => (hu z (sub m.1)).1) nπ lt (by grw [ly, ltM, ← one])
    (by grw [norm_smul, lw, norm_mul, norm_inv, ← lo, Real.rpow_neg l_pos.le]; simp [mul_comm]) ny pθ (mul_pos pη ps').le big (fun z m => ha z (sub m.1) m.2)
    (b := k * (η * (M * s' + -(s' + |C|))) - b) fun z m l => by
      have l : ‖t z - τ‖ ≤ ‖π‖ ^ M * ‖π‖⁻¹ := by
        convert add (v := μ • (μ⁻¹ • (t z - τ) - y)) (by grw [norm_smul, l, norm_smul, lw]; simp; field_simp; rfl)
          (ly'.trans (le_mul_of_one_le_right (by positivity) ((one_le_inv₀ qπ).2 lt.le))) using 2
        rw [smul_sub μ, smul_inv_smul₀ nμ, sub_add_cancel]
      refine (hb z (vert z m.1 (by simpa using add (l.trans (mul_inv_le_one_of_le₀ (pow_le_of_le_one qπ.le lt.le (by omega)) qπ.le)) lτ.le)) (l.trans ?_)).trans
        (mono m.1 pM (by linarith [show 0 ≤ η * (s' + |C|) by positivity]))
      rw [← eπ, ← Real.rpow_mul_natCast l_pos.le, ← Real.rpow_neg l_pos.le, ← Real.rpow_add l_pos, Real.rpow_le_rpow_left_iff one_lt_l, mul_div_cancel_left₀ _ pη.ne']
      linarith [le_abs_self C]
  obtain ⟨v, ⟨p, mp, e, l⟩, uv, big'⟩ := (((tendsto_shift norm_one.le).eventually key).and (gauss_norm.and (gauss_le_aeval g (τ + μ • y + w) w))).exists
  have e : t p = τ + μ • y + w + v • w := by rw [eq_add_of_sub_eq ((inv_smul_eq_iff₀ nμ).1 e)]; match_scalars <;> field_simp
  have mp := vert p mp.1 (e ▸ add lx (by simpa [norm_smul, uv]))
  grw [least p mp (good p mp (e ▸ big'))] at l
  field_simp; linarith

end SteinbergForms.Length
