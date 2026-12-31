import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.InteriorRanks

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Second

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.True Set
open FormsAsCovers.Blur.ModuleRanks.Layer (lin lin_apply unshared HasConsts moveConsts berth relationSites spare)
open GaussianFoundations.TestsBoundedBy (even odd)
open QuaternionForms (Gauge consts move moveHom)
open Grand.Variety (ev od)
open scoped ENNReal NNReal

set_option maxHeartbeats 1600000

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup L n}

theorem capped_mono {Λ : Type} [Ring Λ] {k G} {M : Presentation c.R Λ k} {a K lo hi e S lo' hi' e'} (h : IsCapped c G M a K lo hi e S) (x : lo ≤ lo') (y : hi' ≤ hi) (z : e ≤ e')
    (pos : 0 ≤ S) : IsCapped c G M a K lo' hi' e' S :=
  ⟨fun t m => h.1 t (Icc_subset_Icc x y m), fun t m => (h.2 t (Icc_subset_Icc x y m)).trans (mul_le_mul_of_nonneg_right z pos)⟩

variable (c) in
theorem eventually_stencil {k x : ℝ} (pk : 0 ≤ k) (px : 0 < x) : ∀ᶠ κ : c.Cell in c.small, ∃ s > (0 : ℚ), ∀ᶠ b : ℚ in atTop, ∀ {𝓓 : Finset ℚ} {T : ℚ} {𝔣},
    (∀ t ∈ insert T 𝓓, (t : ℝ) ∈ Icc (b : ℝ) (k * b)) → AreSquareEquations c 𝔣 → letI y := x * b ^ (2 * frank n - 2)
    (∀ t ∈ 𝓓, letI I := Fixed.mult c.square (c.square.eqs c.square.graded (κ.𝓒.set ⊥)) (t, T); letI I' := Fixed.mult c.square 𝔣 (t, T)
      c.square.G I I' ≤ slack κ y ∧ c.square.G I' I ≤ slack κ y) → IsStencil κ 𝓓 T s y 𝔣 := by
  obtain ⟨κ₀, lt, h⟩ := Fixed.exists_sharp c.square pk (mul_pos (div_pos c.M.X.tower.v_pos c.square.vol_pos) px)
  filter_upwards [mem_inf_of_left ((eventually_ge_nhds lt).comap Setup.Cell.κ)] with κ le
  obtain ⟨C, -, small⟩ := κ.small
  obtain ⟨s, big⟩ := exists_rat_gt (C + C)
  refine ⟨s, Rat.cast_pos.1 ((add_nonneg small.nonneg small.nonneg).trans_lt big), ?_⟩
  filter_upwards [(tendsto_ratCast_atTop_iff.2 tendsto_id).eventually (h κ.sharp κ.ρ_pos le C small.nonneg s), eventually_gt_atTop s, eventually_gt_atTop 0]
    with b thin bs pb 𝓓 T 𝔣 range eqs near
  refine ⟨eqs, by positivity, C, small, big, fun t m => ⟨?_, (near t m).1, (near t m).2⟩⟩
  have mt := range t (Finset.mem_insert_of_mem m); have mT := range T (Finset.mem_insert_self ..)
  rw [slack, ← mul_assoc _ x]
  exact ⟨(Rat.cast_lt.2 bs).trans_le mt.1, (Rat.cast_lt.2 bs).trans_le mT.1, thin (Fixed.realDeg (t, T)) ⟨⟨mt.1, mT.1⟩, mt.2, mT.2⟩⟩

theorem twice_scaled (once : FirstSmoothing c) (moved : GradesMoved c) (stencils : HasNearSpanningEquations c) (thick : c.IsThick) : ∃ A : ℕ, 1 ≤ A ∧ ∀ ε > (0 : ℝ), ∃ k₀ : ℚ, ∀ k₁ ≥ (0 : ℚ),
    ∀ β ∈ 𝓝 (1 : c.𝔾), ∀ b > (0 : ℚ), ∀ 𝓓 : Finset ℚ, 𝓓.Nonempty → (∀ t ∈ 𝓓, t ∈ Icc (k₀ * b) (k₁ * b)) → ∀ τ > (k₁ + 7) * b, ∃ w > (0 : ℚ), ∀ᶠ v in 𝓝[>] (0 : ℚ), ∃ s > (0 : ℚ),
    ∀ δ₁ > (0 : ℝ), ∃ F ⊆ (sections c.R).letters, F.Finite ∧ (∀ p ∈ F, p.src ∈ Ioc 0 ((τ - v) * s) ∧ p.tgt ∈ Ioc 0 ((τ - v) * s)) ∧ ∃ δ > (0 : ℝ), ∃ ν > (0 : ℚ), ∃ r > (0 : ℝ),
    ∀ a ∈ Icc 0 (v * s), ∀ m₀ k, ∃ η > 0, ∀ ⦃Λ : Type⦄ [Ring Λ] (G : Gauge Λ) (J : Joint c.R Λ (k + 1)), (∀ j, IsSlow c G (w * s) m₀ η (J.side j)) →
    (∀ j, IsCapped c G (J.side j) a (A * v * s) (w * s) (τ * s) w (s ^ (2 * frank n - 2))) → ∃ P : Bool → Formal c.R (k + 1),
      (∀ j, IsBlur c G (J.side j) β (𝓓.image (· * s)) a (b * s) r ε (s ^ (2 * frank n - 2)) (P j)) ∧ (∀ j, ∀ x ∈ (P j).gen, x.src = none) ∧
      (J.MixesInside G a (c.Θ a) F ν δ → ∀ u ≥ 0, ∀ σ, IsTaut (J.side true) G (𝓓.image (· * s)) u σ → |σ (P true) - σ (P false)| ≤ r * δ₁) := by
  obtain ⟨A, once, ⟨β₀, near₀, moved⟩, one⟩ := (Eventually.and once (Eventually.and moved (eventually_ge_atTop 1))).exists
  refine ⟨A, one, fun ε pε => (moved ε pε).imp fun k₀ ⟨big, moved⟩ k₁ pk β near b pb 𝓓 ne range τ high => ?_⟩
  obtain ⟨e, pe, moved⟩ := moved k₁ pk
  obtain ⟨V, near, split⟩ := exists_nhds_one_split near
  obtain ⟨B, pB, up⟩ := upper c k₁
  obtain ⟨y, ⟨py, ly⟩, 𝓔, net, down⟩ := lower c k₁ pε
  have pkb := mul_nonneg pk pb.le
  have wide (t) (m : t ∈ 𝓓) : b ≤ t := (le_mul_of_one_le_left pb.le big).trans (range t m).1
  obtain ⟨𝓓₁, inside, m₁, m₂, m₃, m₄⟩ : ∃ 𝓓₁ : Finset ℚ, (∀ t ∈ 𝓓₁, t ∈ Ioo 0 τ) ∧ 4 * b ∈ 𝓓₁ ∧ 11 / 2 * b ∈ 𝓓₁ ∧ (∀ z ∈ 𝓔, z * b ∈ 𝓓₁) ∧ ∀ t ∈ 𝓓, t + 11 / 2 * b + y * b ∈ 𝓓₁ := by
    clear * - pb pkb wide range high net py ly
    refine ⟨insert (4 * b) (insert (11 / 2 * b) (𝓔.image (· * b) ∪ 𝓓.image (· + 11 / 2 * b + y * b))), ?_, by grind, by grind, by grind, by grind⟩
    simp only [Finset.forall_mem_insert, Finset.forall_mem_union, Finset.forall_mem_image]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun z m => ⟨mul_pos (net z m).1 pb, (mul_le_mul_of_nonneg_right (net z m).2 pb.le).trans_lt high⟩,
      fun t m => ⟨by nlinarith [wide t m], by nlinarith [(range t m).2]⟩⟩
  obtain ⟨w₁, pw₁, once⟩ := once ⟨_, m₁⟩ inside (half_pos pb) (div_pos pε (one_pos.trans_le pB)) (inter_mem near near₀)
  obtain ⟨w, pw, l₁, l₂, l₃⟩ : ∃ w > (0 : ℚ), w ≤ w₁ ∧ w ≤ b / 2 ∧ w ≤ e :=
    ((eventually_le_nhds pw₁).and ((eventually_le_nhds (half_pos pb)).and ((Rat.continuous_coe_real.tendsto 0).eventually_le_const (by simpa using pe)))).exists_gt
  refine ⟨w, pw, ?_⟩
  filter_upwards [once, self_mem_nhdsWithin, nhdsWithin_le_nhds (((continuous_const_mul (A : ℚ)).tendsto 0).eventually_le_const (u := b / 2) (by simpa using pb))]
    with v ⟨m, pm, once⟩ (pv : 0 < v) (lv : A * v ≤ b / 2)
  have := thick.neBot
  obtain ⟨κ, moved, up, down, z, pz, fine⟩ := ((moved _ (inter_mem near near₀)).and <| up.and <| down.and <|
    eventually_stencil c (k := (k₁ + 6 : ℚ)) (x := ε / m / b ^ (2 * frank n - 2)) (by positivity) (by positivity)).exists
  obtain ⟨s, ps, moved, up, down, fine, lz⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_mul_atTop pb).eventually
    (moved.and (up.and (down.and (fine.and (eventually_ge_atTop (2 * z)))))))).exists
  dsimp only [id] at moved up down fine lz
  refine ⟨s, ps, fun δ₁ pδ₁ => ?_⟩
  have pbs := mul_pos pb ps; have pρ := κ.ρ_pos; have pvol := c.square.vol_pos; have pv' := c.M.X.tower.v_pos
  have pS : (0 : ℝ) < s ^ (2 * frank n - 2) := by positivity
  have eq : m * (ε / m / b ^ (2 * frank n - 2) * (b * s : ℚ) ^ (2 * frank n - 2)) = ε * s ^ (2 * frank n - 2) := by rw [Rat.cast_mul, mul_pow]; field_simp
  have px : 0 < ε / m / b ^ (2 * frank n - 2) * (b * s : ℚ) ^ (2 * frank n - 2) := by positivity
  generalize ε / m / b ^ (2 * frank n - 2) * (b * s : ℚ) ^ (2 * frank n - 2) = x at fine eq px
  have ranges : ∀ t ∈ 𝓓.image (· * s), b * s ≤ t ∧ t ∈ Icc (k₀ * (b * s)) (k₁ * (b * s)) := Finset.forall_mem_image.2 fun t m => by
    simp only [← mul_assoc, mem_Icc, mul_le_mul_iff_left₀ ps]; exact ⟨wide t m, range t m⟩
  have mem {t t'} (m : t ∈ 𝓓₁) (e : t * s = t') : t' ∈ 𝓓₁.image (· * s) := Finset.mem_image.2 ⟨t, m, e⟩
  obtain ⟨T, eT⟩ : ∃ T, 11 / 2 * b * s = T := ⟨_, rfl⟩
  have mT : T ∈ Icc (5 * (b * s)) (6 * (b * s)) := by constructor <;> linarith only [eT, pbs]
  have mz : z ∈ Icc 0 (b * s / 2) := ⟨pz.le, by linarith only [lz]⟩
  obtain ⟨ε₂, pε₂, tiny⟩ := exists_pos_mul_lt (show 0 < κ.ρ / c.square.vol * δ₁ / 2 by positivity) (4 * s ^ (2 * frank n - 2))
  obtain ⟨𝔣, eqs, spans, F₂, sub, finite, tgt, N, link⟩ := stencils (κ.𝓒.set ⊥) (𝓓.image (· * s)) T (fun t m => pbs.trans_le (ranges t m).1) (by linarith only [eT, pbs])
    (slack κ x) (ENNReal.ofReal_pos.2 (by positivity)) ε₂ pε₂
  replace fine := fine (fun t m => by
    suffices b * s ≤ t ∧ t ≤ (k₁ + 6) * (b * s) from ⟨Rat.cast_le.2 this.1, mod_cast this.2⟩
    obtain rfl | m := Finset.mem_insert.1 m
    · constructor <;> linarith only [eT, pbs, mul_nonneg pk pbs.le]
    · exact ⟨(ranges t m).1, by linarith only [(ranges t m).2.2, pbs]⟩) eqs spans
  obtain ⟨δ₂, pδ₂, tiny'⟩ := exists_pos_mul_lt (show 0 < κ.ρ / c.square.vol * δ₁ / 2 by positivity) N
  obtain ⟨τ₂, link, up, down, low, top, top'⟩ := (link.and <| up.and <| ((𝓓.image (· * s)).eventually_all.2 fun t m => down t ⟨(ranges t m).1, (ranges t m).2.2⟩ T mT).and <|
    ((𝓓.image (· * s)).eventually_all.2 fun t _ => eventually_ge_atTop t).and <| (eventually_gt_atTop (7 * (b * s))).and (eventually_ge_atTop (3 * k₁ * (b * s)))).exists
  have pτ : 0 ≤ τ₂ := by linarith only [top, pbs]
  obtain ⟨ν₀, pν₀, small⟩ := exists_pos_mul_lt one_pos ((τ₂ : ℝ) ^ (2 * frank n - 2))
  obtain ⟨F, sub, finite, deg, δ, pδ, ν, pν, lν, r, pr, once⟩ := once s ps F₂ sub finite tgt δ₂ pδ₂ ν₀ pν₀
  have room : Room n ν τ₂ := ⟨Rat.cast_pos.2 pν, pτ, (mul_comm ..).trans_lt ((mul_le_mul_of_nonneg_left lν (by positivity)).trans_lt small)⟩
  have pg := gain_pos κ room
  refine ⟨F, sub, finite, deg, δ, pδ, ν, pν, _, mul_pos pg pr, fun a ma m₀ k => ?_⟩
  obtain ⟨𝓣, twists, once⟩ := once a ma
  obtain ⟨η₁, pη₁, once⟩ := once m₀ k
  obtain ⟨η, pη, lη, moved⟩ := ((eventually_le_nhds pη₁).and (𝓣.eventually_all.2 fun e m => moved _ (ne.image (· * s)) (ranges · · |>.2) ν room.pos τ₂ top' _ pS m₀ k (T - e)
    (by constructor <;> linarith only [eT, (twists e m).1, (twists e m).2]) z mz)).exists_gt
  refine ⟨η, pη, fun Λ _ G J slow cap => ?_⟩
  obtain ⟨Ω, _, U, C, first, alike⟩ := once G J (fun j => (slow j).mono (by grw [l₁]) lη) fun j => capped_mono (cap j) (by grw [l₁]) le_rfl (Rat.cast_le.2 l₁) pS.le
  rw [div_mul_eq_mul_div] at first twists
  have := room.neBot (c := c)
  obtain ⟨Φ, each, link⟩ := ((eventually_all.2 fun j => (eventually_frequently (ν := ν) (τ := τ₂) (first j).fits eqs T).and <| (fits_smear (first j).fits eqs le_rfl T).and <|
    (𝓓.image (· * s)).eventually_all.2 fun t i => down t i room fine i low (slow j).fin (first j).fits ((sub_zero T).trans_le (by linarith only [mT.2, top, pbs])) (first j).thick
      (mul_pos pr pm).le (mul_pos pr (mul_pos two_pos pS)) fun z i => (first j).upper _ (mem (m₃ z i) (mul_assoc ..))).and
    (eventually_imp_distrib_left.2 fun h => eventually_images.2 (link (slow true).fin (first · |>.fits) (mul_pos pr pδ₂).le (alike h)))).exists
  refine ⟨fun j => smear (onX c) Φ T 𝔣 ⟨0, U, C j⟩, fun j => ⟨fun _ => fits_mono (each j).2.1, ?_, ?_⟩, fun j => forall_mem_image2.2 fun x m _ _ => (first j).src x m,
    fun h u pu σ taut => (link h u pu σ taut).trans ?_⟩
  · obtain ⟨e, me, len⟩ := (first j).lower
    refine ⟨T + y * (b * s) + e, by constructor <;> nlinarith only [eT, me.1, me.2, py, ly, pbs], fun t i => le_trans ?_ ((each j).2.2 t i)⟩
    obtain ⟨t, k, rfl⟩ := Finset.mem_image.1 i
    rw [← add_assoc, ← add_assoc]
    linear_combination gain κ ν * len (t * s + T + y * (b * s)) (mem (m₄ t k) (by rw [← eT]; ring)) + gain κ ν * r * s ^ (2 * frank n - 2) * div_le_self pε.le pB +
      2 * gain κ ν * r * eq
  · have narrow : A * (v * s) ≤ b * s / 2 := by linear_combination s * lv
    have short : w * s ≤ b * s / 2 := by linear_combination s * l₂
    refine ((first j).rank_le (β := β) (ε := ε) (slow j).fin room low rfl fine (ne.image _) ((slow j).fitting ma.1 le_rfl) pr.le pm.le (one_pos.trans_le pB) mz
      ⟨ma.1, ma.2.trans ((le_mul_of_one_le_left (ma.1.trans ma.2) (Nat.one_le_cast.2 one)).trans (narrow.trans (half_le_self pbs.le)))⟩ ⟨by linarith only [eT, pbs], mT.2⟩ top
      (mem m₁ (mul_assoc ..)) (fun g x g' y => split g x.1 g' y.1)
      (fun t i => up ν room (slow j).fin _ (by constructor <;> linarith only [(ranges t i).1, (ranges t i).2.2, pz, lz]) _ (by constructor <;> linarith only [eT, pz, lz]))
      (fun e i => ⟨twists e i, fun g k => (moved e i ma narrow ((slow j).mono short le_rfl) short (mul_assoc (A : ℚ) v s ▸ capped_mono (cap j) le_rfl
        (by linear_combination s * high.le) l₃ pS.le) g k.2).mono fun _ h => h.mono fun _ => eventually_images.2⟩) (each j).1).imp fun e =>
          .imp_right fun h u l σ bracket i μ bound => (h u l σ bracket i μ bound).trans
            (mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))) (mul_pos pg pr).le)
    rw [eq, mul_div_cancel₀ _ (one_pos.trans_le pB).ne']; linarith only [mul_pos pε pS]
  have len (j) : (Formal.mk 0 U (C j)).len (J.side true) G T ≤ _ := (first j).upper T (mem m₂ eT)
  have := room.pos
  rw [Fintype.sum_bool, gain]
  linear_combination ν * ε₂ * (len true + len false) + ν * r * (tiny.le + tiny'.le)

end FormsAsCovers.Summit.Robustness.Second
