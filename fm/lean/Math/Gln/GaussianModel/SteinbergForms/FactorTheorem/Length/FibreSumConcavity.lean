import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.ArcLifting
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.SmallStars

noncomputable section
namespace SteinbergForms.Length
open Filter Topology GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half Finset
open Fintype (card)
open scoped PowerSeries Polynomial

variable [SteinbergRankThree.Datum] {σ : Scale} {P d : Type} [Leaf P] [Fintype d] [DecidableEq d] {U Z : Set P} {x : P → Var P → Cl} {ρ : ℝ}

variable (d U Z x ρ) in
structure Fibred where
  V : Set P
  inner : Inner U V
  subset : V ⊆ Z
  𝕜 : Coef
  isFn (v) : IsFn 𝕜 (x · v)
  r : ℝ
  mem : r ∈ Set.Ico 0 1
  le : ∀ z ∈ V, ‖x z‖ ≤ r
  lt : ρ < 1
  lifts : Lifts U x
  e : d → P → Cl
  int (p) : e p ∈ Integral 𝕜 V
  (Δ D : MvPowerSeries (Var P) 𝕜.int)
  ne : D ≠ 0
  span (𝕜') : ∃ (n : ℕ) (b : Fin n → Cl), ∀ f ∈ Integral 𝕜' Z, ∀ p, ∃ G : Fin n → d → MvPowerSeries (Var P) 𝕜.int, ∀ z ∈ V,
    tate (x z) Δ * e p z * f z = ∑ q, (∑ k, b k * tate (x z) (G k q)) * e q z
  pt : (Var P → Cl) → d → P
  good (y) : ‖y‖ ≤ ρ → tate y D ≠ 0 → (∀ a, pt y a ∈ U ∧ x (pt y a) = y) ∧ ‖tate y D‖ ≤ ‖tate y Δ‖ ∧
    ‖tate y D‖ ≤ ‖tate y Δ‖ ^ card d * ‖(Matrix.of fun p a => e p (pt y a)).det‖

namespace Fibred
variable (S : Fibred d U Z x ρ)

theorem exists_poly (𝕜₁ : Coef) (T : ℕ) {δ : ℝ} (pδ : 0 < δ) : ∃ 𝕜 ≥ S.𝕜, 𝕜₁ ≤ 𝕜 ∧ ∃ D, ∀ N > 0, ∃ Δ : MvPolynomial (Var P) Cl, (fun z => Δ.aeval (x z)) ∈ Integral 𝕜 S.V ∧
    (∀ z ∈ S.V, ‖Δ.aeval (x z) - tate (x z) S.Δ‖ < δ) ∧ ∀ f ∈ Integral 𝕜₁ Z, ∀ p, ∃ G : d → MvPolynomial (Var P) Cl, (∀ q, (G q).totalDegree ≤ D * N) ∧
      (fun z => Δ.aeval (x z) * S.e p z * f z - ∑ q, (G q).aeval (x z) * S.e q z) ∈ Sec 𝕜 S.V fun _ => ‖(ℓ : Cl)‖₊ ^ (T * N) := by
  obtain ⟨n, b, span⟩ := S.span 𝕜₁
  obtain ⟨𝕜, l₀, l₁, mb⟩ := ((eventually_ge_atTop S.𝕜).and ((eventually_ge_atTop 𝕜₁).and (eventually_all.2 fun k => Coef.eventually_mem (b k)))).exists
  obtain ⟨r₀, r₁⟩ := S.mem
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one r₀ r₁
  obtain ⟨k, lδ, ll, lb⟩ := ((lim.eventually_lt_const pδ).and ((lim.eventually_le_const (norm_pos_iff.2 l_ne)).and
    (eventually_all.2 fun j => (lim.const_mul ‖b j‖).eventually_le_const (u := 1) (by simp)))).exists
  refine ⟨𝕜, l₀, l₁, k + k * T, fun N pN => ?_⟩
  have (F : MvPowerSeries (Var P) S.𝕜.int) : ∃ p : MvPolynomial (Var P) Cl, p.totalDegree ≤ (k + k * T) * N ∧ (IsFn 𝕜 fun z => p.aeval (x z)) ∧
      ∀ z ∈ S.V, ‖p.aeval (x z) - tate (x z) F‖ ≤ S.r ^ k * ‖(ℓ : Cl)‖ ^ (T * N) := by
    obtain ⟨p, dp, h⟩ := exists_truncation F (k + k * (T * N))
    refine ⟨p.map (algebraMap _ _), (sup_mono (p.support_map_subset _)).trans (dp.trans (by nlinarith)), ?_⟩
    simp only [MvPolynomial.aeval_map_algebraMap]
    refine ⟨.mono ?_ l₀, fun z m => by grw [h _ ((S.le z m).trans_lt r₁), S.le z m, pow_add, pow_mul, ← ll]⟩
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']; exact .sum fun _ _ => (isFn_int _).mul (.prod fun v _ => (S.isFn v).pow _)
  choose tr deg fn near using this
  have one := pow_le_one₀ (n := T * N) (norm_nonneg _) norm_l_lt.le
  have one' := pow_le_one₀ (n := k) r₀ r₁.le
  refine ⟨tr S.Δ, ⟨fn _, fun z m => ?_⟩, fun z m => by grw [near _ z m, one, mul_one]; exact lδ, fun f mf p => ?_⟩
  · exact (congrArg norm (sub_add_cancel ..)).ge.trans (ultrametric_norm_add_le₇ (r := 1) (by grw [near _ z m, one, one', mul_one]) (norm_tate_le_one ((S.le z m).trans_lt r₁) S.Δ))
  obtain ⟨G, eq⟩ := span f mf p
  refine ⟨fun q => ∑ j, b j • tr (G j q), fun q => MvPolynomial.totalDegree_finsetSum_le fun j _ => (MvPolynomial.totalDegree_smul_le ..).trans (deg _), ?_⟩
  simp only [map_sum, map_smul, smul_eq_mul]
  refine ⟨(((fn _).mul ((S.int p).1.mono l₀)).mul (mf.1.mono l₁)).sub (.sum fun q _ => .mul (.sum fun j _ => (isFn_const (mb j)).mul (fn _)) ((S.int q).1.mono l₀)), fun z m => ?_⟩
  have be (q) : ‖S.e q z‖ ≤ 1 := (S.int q).2 z m
  change ‖_ - _‖ ≤ ‖(ℓ : Cl)‖ ^ (T * N)
  rw [← sub_sub_sub_cancel_right _ _ (tate (x z) S.Δ * S.e p z * f z), ← sub_mul, eq z m]; simp only [← sum_sub_distrib, ← sub_mul, ← mul_sub]
  refine ultrametric_norm_sub_le₇ (by grw [norm_mul, norm_mul, near _ z m, one', be, show ‖f z‖ ≤ 1 from mf.2 z (S.subset m)]; simp) (ultrametric_norm_sum_le₈ fun q _ => ?_)
  grw [norm_mul, be, mul_one]; exact ultrametric_norm_sum_le₈ fun j _ => by grw [norm_mul, near _ z m, ← mul_assoc, lb, one_mul]

theorem hasTaylor_aeval {z} (h : ∀ v, HasTaylor z (x · v) (taylor z (x · v))) (p : MvPolynomial (Var P) Cl) :
    HasTaylor z (fun z => p.aeval (x z)) (p.aeval fun v => taylor z (x · v)) := by
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']; exact .sum fun _ _ => (hasTaylor_const ..).mul (.prod fun v _ => (h v).pow _)

theorem exists_unit {𝕜 : Coef} {C δ} {z : d → P} {s : d → Arc (Var P)} (p : δ ∈ Set.Ioc 0 1) (deep : ∀ a, Deep C Z (z a))
    (hz : ∀ a, 𝕜.Has (z a) ∧ (∀ v, SeriesBound₂ 𝕜 δ ((s a).toFun v)) ∧ ∀ r F, SeriesBound₂ 𝕜 r F → SeriesBound₂ 𝕜 r ((s a).hom F)) (g : d → P → Cl) (m : ∀ p, g p ∈ Integral 𝕜 Z)
    (l : δ ≤ ‖(Matrix.of fun p a => g p (z a)).det‖) :
    ∃ E : (Matrix d d Cl⟦X⟧)ˣ, E.1 = .of (fun p a => (s a).hom (seriesAt C (z a) (g p))) ∧ Bd 𝕜 1 E.1 ∧ Bd 𝕜 δ⁻¹ E⁻¹.1 := by
  refine exists_unit_matrix p.1 (fun q a => ?_) (l.trans_eq (congrArg (‖Matrix.det ·‖) (Matrix.ext fun q a => ?_)))
  · have b := (deep a).bound (r := 1) (m q).1 (hz a).1 (m q).2
    simpa only [one_mul, Matrix.of_apply, Arc.constantCoeff_hom] using And.intro ((hz a).2.2 _ _ b) (Arc.small (hz a).2.1 ⟨p.1.le, p.2⟩ b)
  · rw [Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, Arc.constantCoeff_hom, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_seriesAt]
    simp [(m q).1.constantCoeff_taylor]

theorem unfolds_of {𝕜 𝕜₁ C T l β r} {G : (σ → P → Cl) → σ → Matrix d d Cl[X]} {z : d → P} (s : d → Arc (Var P)) (E : σ → (Matrix d d Cl⟦X⟧)ˣ) (F : (Matrix d d Cl⟦X⟧)ˣ) (m : ∀ a, z a ∈ U)
    (b : ∀ i, Bd 𝕜 1 (E i).1 ∧ Bd 𝕜 r (E i)⁻¹.1) (b' : Bd 𝕜 1 F.1 ∧ Bd 𝕜 r F⁻¹.1) (h : ∀ f : σ → P → Cl, (∀ i, f i ∈ Integral 𝕜₁ Z) → ∀ i p a, SeriesBound₂ 𝕜 (‖(ℓ : Cl)‖ ^ (T * σ.N i))
      ((E i).1 p a * (s a).hom (seriesAt C (z a) (f i)) - ∑ q, ex l β (G f i p q) * F.1 q a)) : Unfolds U Z 𝕜₁ C T l G β z 0 := by
  have sz {r} {M : σ → Matrix d d Cl⟦X⟧} (b : ∀ i, Bd 𝕜 r (M i)) : Sized 0 M :=
    ⟨𝕜, |r|, abs_nonneg r, .of_forall fun i => Sizes.mono (b i) le_rfl (by simp [le_abs_self])⟩
  have inv := sz fun i => (b i).2
  refine ⟨s, fun i => (E i)⁻¹, fun _ => F, m, ⟨inv.mono (by simp), sz fun i => (b i).1⟩, ⟨.const b'.1, .const b'.2⟩, fun f mf => ?_⟩
  have : Sized (-T) fun i => (E i).1 * Matrix.diagonal (fun a => (s a).hom (seriesAt C (z a) (f i))) - (G f i).map (ex l β) * F.1 :=
    ⟨𝕜, 1, zero_le_one, .of_forall fun i p a => by
      dsimp only; rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.mul_apply]
      exact (h f mf i p a).mono (by rw [neg_mul, Real.rpow_neg l_pos.le, ← Nat.cast_mul, Real.rpow_natCast]; simp)⟩
  exact ((inv.mul this).mono (by simp)).congr fun i => by rw [mul_sub, Units.inv_mul_cancel_left, mul_assoc]

theorem hom_aeval {C z} {l β : Cl} {y w : Var P → Cl} {s : Arc (Var P)} (h : ∀ v, s.hom (seriesAt C z (x · v)) = .C ((y + β • w) v) + .C ((l • w) v) * .X) (p : MvPolynomial (Var P) Cl) :
    s.hom (MvPowerSeries.rescale (fun _ => (ℓ : Cl) ^ C) (p.aeval fun v => taylor z (x · v))) = ex l β (p.aeval fun v => .C (w v) * .X + .C (y v)) := by
  rw [← MvPowerSeries.rescaleAlgHom_apply]; simp only [MvPolynomial.comp_aeval_apply]; refine congrArg (MvPolynomial.aeval · p) (funext fun v => ?_)
  rw [MvPowerSeries.rescaleAlgHom_apply, h]; simp; ring

variable [Nonempty d]

variable (σ) in
theorem unfolds (𝕜₁ : Coef) (T : ℕ) {δ ε : ℝ} (pδ : δ ∈ Set.Ioc 0 1) (pε : 0 < ε) (y w : Var P → Cl) : ∀ᶠ C in atTop, ∃ l ≠ 0, ∃ (D : ℕ) (G : (σ → P → Cl) → σ → Matrix d d Cl[X]),
    ‖l‖ ≤ ε ∧ (∀ f : σ → P → Cl, (∀ i, f i ∈ Integral 𝕜₁ Z) → ∀ i a b, (G f i a b).natDegree ≤ D * σ.N i) ∧
      ∀ β : Cl, ‖y + β • w‖ ≤ ρ → δ ≤ ‖tate (y + β • w) S.D‖ → Unfolds U Z 𝕜₁ C T l G β (S.pt (y + β • w)) 0 := by
  obtain ⟨𝕜₂, l₀, l₁, D, h⟩ := S.exists_poly 𝕜₁ T pδ.1
  choose! Δ iΔ nΔ G deg err using fun i => h _ (σ.N_pos i)
  filter_upwards [S.lifts, S.inner.deep] with C lift deep
  obtain ⟨ε', p', lift⟩ := lift δ pδ
  obtain ⟨ε'', p'', lε⟩ := exists_pos_mul_lt p' ‖w‖
  obtain ⟨l, pl, ll⟩ := NormedField.exists_norm_lt Cl (lt_min pε p'')
  rw [lt_min_iff] at ll
  refine ⟨l, norm_pos_iff.1 pl, D, fun f i => .of fun p q => (G i (f i) p q).aeval (S₁ := Cl[X]) fun v => .C (w v) * .X + .C (y v), ll.1.le, fun f m i p q => ?_, fun β lβ big => ?_⟩
  · simp only [Matrix.of_apply]; rw [← mul_one (D * _)]; exact MvPolynomial.aeval_natDegree_le _ (deg i _ (m i) p q) _ fun _ => by compute_degree
  obtain ⟨pt, bΔ, bE⟩ := S.good _ lβ (norm_pos_iff.1 (pδ.1.trans_le big))
  generalize S.pt (y + β • w) = z at *
  choose s bs es using fun a => lift _ (pt a).1 (l • w) (by grw [norm_smul, ll.2, mul_comm, lε])
  obtain ⟨𝕜, l₂, hz⟩ := ((eventually_ge_atTop 𝕜₂).and (eventually_all.2 fun a => (Coef.eventually_has (z a)).and ((bs a).and (s a).bound))).exists
  have unit := exists_unit pδ (fun a => deep _ (pt a).1) hz
  have ie (p) : S.e p ∈ Integral 𝕜 S.V := ⟨(S.int p).1.mono (le_trans l₀ l₂), (S.int p).2⟩
  obtain ⟨F, eF, bF⟩ := unit S.e ie (by grw [big, bE, norm_tate_le_one (lβ.trans_lt S.lt)]; simp)
  choose E eE b using fun i => unit (fun p z => (Δ i).aeval (x z) * S.e p z) (fun p => (Integral 𝕜 S.V).mul_mem ⟨(iΔ i).1.mono l₂, (iΔ i).2⟩ (ie p)) (by
    obtain ⟨a⟩ := ‹Nonempty d›
    have := nΔ i _ (S.inner.subset (pt a).1)
    simp only [(pt _).2] at this ⊢
    grw [big, bE, ← norm_eq_of_lt (this.trans_le (big.trans bΔ)), ← norm_pow, ← norm_mul, ← Matrix.det_smul]; rfl)
  refine unfolds_of s E F (fun a => (pt a).1) b bF fun f mf i p a => ?_
  have e := err i _ (mf i) p
  have ht := hasTaylor_aeval (z := z a) fun v => (S.isFn v).hasTaylor _
  have t := (ht (Δ i)).mul ((S.int p).1.hasTaylor _)
  have k := (hz a).2.2 _ _ ((deep _ (pt a).1).bound (r := ‖(ℓ : Cl)‖ ^ (T * σ.N i)) (e.1.mono l₂) (hz a).1 e.2)
  rw [seriesAt, ((t.mul ((mf i).1.hasTaylor _)).sub (.sum fun q _ => (ht (G i (f i) p q)).mul ((S.int q).1.hasTaylor _))).eq, ← t.eq] at k
  simpa only [eE, eF, Matrix.of_apply, map_sub, map_sum, map_mul, hom_aeval ((pt a).2 ▸ es a)] using k

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {u : ℝ → P → ℝ} {y w : Var P → Cl} {π : Cl}

omit [Nonempty d] in
theorem gauss_good (hy : ‖y‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) : ∀ᶠ t in gaussPoint, ‖y + t • w‖ ≤ ρ ∧ ‖tate y S.D‖ ≤ ‖tate (y + t • w) S.D‖ :=
  (gauss_norm.mono fun t u => (IsUltrametricDist.norm_add_le_max ..).trans (max_le hy (by rwa [norm_smul, u, one_mul]))).and
    (gauss_le_tate _ (hy.trans_lt S.lt) (hw.trans_lt S.lt))

theorem midpoint (h : IsLength K Z u) (n : π ≠ 0) (lt : ‖π‖ < 1) (hy : ‖y‖ ≤ ρ) (hw : ‖π⁻¹ • w‖ ≤ ρ) (n₀ : tate y S.D ≠ 0) (n₁ : tate (y + w) S.D ≠ 0)
    {θ θ₀ θ₁ a b : ℝ} (p₀ : 0 ≤ θ₀) (p₁ : 0 ≤ θ₁) (e : θ₀ + θ₁ = 2 * θ) (far : ∀ᶠ t in gaussPoint, a ≤ ∑ j, u θ₀ (S.pt (y + t • π⁻¹ • w) j))
    (near : ∀ᶠ t in gaussPoint, b ≤ ∑ j, u θ₁ (S.pt (y + t • π • w) j)) : a + b ≤ 2 * ∑ j, u θ (S.pt (y + w) j) := by
  have sm {w : Var P → Cl} (l : ‖w‖ ≤ ρ) : ‖π • w‖ ≤ ρ := by grw [norm_smul, lt, l, one_mul]
  have lw : ‖w‖ ≤ ρ := by simpa [n] using sm hw
  have l₁ := (IsUltrametricDist.norm_add_le_max y w).trans (max_le hy lw)
  have e₀ (t : Cl) : y + w + endAt π (fun _ : Unit => -1) none t • w = y + w + t • π⁻¹ • w := by simp only [endAt, Option.elim]; module
  have e₁ (j) (t : Cl) : y + w + endAt π (fun _ : Unit => -1) (some j) t • w = y + t • π • w := by simp only [endAt, Option.elim]; module
  refine (h.sum_le (α := fun _ : Unit => -1) (θ := θ) (θs := (·.elim θ₀ fun _ => θ₁)) (S.inner.mono .rfl S.subset) lt.le (by simpa) (by simp) (fun β => S.pt (y + w + β • w))
    (fun 𝕜 T => Eventually.frequently ?_) (Option.rec p₀ fun _ => p₁) (by norm_num [e]) (Eventually.frequently ?_)).trans (by norm_num)
  · filter_upwards [S.unfolds σ 𝕜 T ⟨lt_min (norm_pos_iff.2 n₀) (norm_pos_iff.2 n₁), inf_le_left.trans (norm_tate_le_one (hy.trans_lt S.lt) _)⟩
      (norm_pos_iff.2 n) (y + w) w] with C ⟨l, nl, D, G, ll, deg, k⟩
    refine ⟨l, nl, D, G, 0, 0, ll, by simp, deg, k 0 (by simpa) (by simp), ?_⟩
    rintro (_ | j)
    · exact (S.gauss_good l₁ hw).mono fun t g => k _ (e₀ t ▸ g.1) (e₀ t ▸ inf_le_right.trans g.2)
    · exact (S.gauss_good hy (sm lw)).mono fun t g => k _ (e₁ j t ▸ g.1) (e₁ j t ▸ inf_le_left.trans g.2)
  filter_upwards [(tendsto_shift lt.le).eventually far, near] with t a b
  rw [add_smul, smul_inv_smul₀ n, ← add_assoc] at a
  simpa [e₀, e₁] using add_le_add a b

theorem circles (h : IsLength K Z u) (pos : ∀ z ∈ U, ∀ θ ≥ 0, 0 ≤ u θ z) (n : π ≠ 0) (lt : ‖π‖ < 1) (hy : ‖y‖ ≤ ρ) (hw : ‖w‖ ≤ ρ) (n₀ : tate y S.D ≠ 0)
    {θ s a b : ℝ} (p : 0 ≤ θ) (q : 0 ≤ s) {M : ℕ} (big : 1 < M) (ha : ∀ z ∈ U, a ≤ u θ z) (hb : ∀ z ∈ U, ‖x z - y‖ ≤ ‖π‖ ^ M * ‖w‖ → b ≤ u (θ + M * s) z) :
    ∀ᶠ t in gaussPoint, ∃ z ∈ U, x z = y + t • π • w ∧ (M - 1) * a + b ≤ M * u (θ + s) z := by
  have lw (k : ℕ) : ‖π ^ k • w‖ ≤ ρ := by grw [norm_smul, norm_pow, lt, hw]; simp
  let G (k : ℕ) := {t : Cl | ‖t‖ = 1 ∧ ‖y + t • π ^ k • w‖ ≤ ρ ∧ tate (y + t • π ^ k • w) S.D ≠ 0}
  have ev (k) : ∀ᶠ t in gaussPoint, t ∈ G k := gauss_norm.and ((S.gauss_good hy (lw k)).mono fun _ h => ⟨h.1, norm_pos_iff.1 ((norm_pos_iff.2 n₀).trans_le h.2)⟩)
  have ne (k) : Nonempty (G k) := (ev k).exists.elim fun t m => ⟨t, m⟩
  have pt {k} (t : G k) := (S.good _ t.2.2.1 t.2.2.2).1
  let g (k : ℕ) := ⨅ t : G k, ∑ j, u (θ + k * s) (S.pt (y + t.1 • π ^ k • w) j)
  have le (k : ℕ) : ∀ᶠ t in gaussPoint, g k ≤ ∑ j, u (θ + k * s) (S.pt (y + t • π ^ k • w) j) := (ev k).mono fun t m =>
    ciInf_le_of_le ⟨0, Set.forall_mem_range.2 fun t => sum_nonneg fun j _ => pos _ (pt t j).1 _ (by positivity)⟩ ⟨t, m⟩ le_rfl
  have c := discrete_concave (g := g) (fun k _ => (div_le_iff₀' two_pos).1 (le_ciInf fun t => (div_le_iff₀' two_pos).2 ?_)) big.le
  · have g₀ : card d • a ≤ g 0 := le_ciInf fun t => card_nsmul_le_sum _ _ _ fun j _ => by simpa using ha _ (pt t j).1
    have g₁ : card d • b ≤ g M := le_ciInf fun t => card_nsmul_le_sum _ _ _ fun j _ => hb _ (pt t j).1 (by simp [(pt t j).2, norm_smul, t.2.1])
    filter_upwards [ev 1, le 1] with t m l
    obtain ⟨j, -, l⟩ := exists_le_of_sum_le (f := fun _ => (M - 1) * a + b) (g := fun j => M * u (θ + (1 : ℕ) * s) (S.pt (y + t • π ^ 1 • w) j)) univ_nonempty (by
      have : 0 ≤ (M - (1 : ℕ) : ℝ) := sub_nonneg.2 (mod_cast big.le)
      grw [← mul_sum, ← l, ← c, ← g₀, ← g₁]; simp [mul_left_comm])
    exact ⟨_, (pt ⟨t, m⟩ j).1, by simpa using And.intro (pt ⟨t, m⟩ j).2 l⟩
  have e : π⁻¹ • t.1 • π ^ (k + 1) • w = t.1 • π ^ k • w := by match_scalars; field_simp; ring
  have tt := tendsto_affine (a := 0) (by simp) t.2.1
  refine S.midpoint (θ₀ := θ + k * s) (θ₁ := θ + (k + 2 : ℕ) * s) h n lt hy (by rw [e, norm_smul, t.2.1, one_mul]; exact lw k) n₀ t.2.2.2 (by positivity) (by positivity)
    (by push_cast; ring) ((tt.eventually (le k)).mono fun v l => ?_) ((tt.eventually (le (k + 2))).mono fun v l => ?_)
  · rw [e]; convert l using 4; module
  · convert l using 4; module

end Fibred
end SteinbergForms.Length
