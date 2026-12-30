import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.SoundFrames.Charts
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.SoundFrames.ThinProfiles

noncomputable section
namespace FormsAsCovers.Blur.Sound
open Grand GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Filter Topology MeasureTheory FormsAsCovers.Blur.True 𝔸 Finset
open QuaternionForms hiding red ulim Profile
open Maass (Profile)
open Curves (V)
open Grand.Variety (late od)
open scoped Pointwise

section
variable {R ι : Type} [Fintype ι]

theorem exists_weights [OpField R] {w : ι → ℝ} (p : ∀ i, 0 ≤ w i) (one : ∑ i, w i = 1) : ∃ π : ι → R, CompleteOrthogonalIdempotents π ∧ ∀ i, ‖π i‖ ≤ w i := by
  classical
  have (s : Finset ι) : ∀ f : R, f * f = f → ‖f‖ = ∑ i ∈ s, w i → ∃ π : ι → R, ∑ i ∈ s, π i = f ∧
      ∀ i ∈ s, (‖π i‖ ≤ w i ∧ f * π i = π i ∧ π i * f = π i) ∧ ∀ j ∈ s, π i * π j = if i = j then π i else 0 := by
    induction s using Finset.induction with
    | empty => simp +contextual
    | insert a s new h =>
      intro f i rank
      rw [sum_insert new] at rank
      obtain ⟨e, j, x, y, r⟩ := exists_part i (p a) (rank ▸ le_add_of_nonneg_right (sum_nonneg fun _ _ => p _))
      have k : (f - e) * (f - e) = f - e := by simp [mul_sub, sub_mul, i, j, x, y]
      obtain ⟨π, sum, all⟩ := h _ k (by linarith [add_sub_cancel e f ▸ rank_add j k (by simp [mul_sub, j, y]) (by simp [sub_mul, j, x])])
      have zero (l) (m : l ∈ s) : e * π l = 0 ∧ π l * e = 0 :=
        ⟨by rw [← (all l m).1.2.1, ← mul_assoc, mul_sub, y, j]; simp, by rw [← (all l m).1.2.2, mul_assoc, sub_mul, x, j]; simp⟩
      refine ⟨Function.update π a e, by simp [new, sum_update_of_notMem, sum], ?_⟩
      simp only [sub_mul, mul_sub] at all
      simp +contextual only [zero, sub_zero] at all
      simp only [Function.update_apply]; clear h k sum rank one; grind
  obtain ⟨π, sum, all⟩ := this univ 1 (one_mul 1) (by simp [one])
  exact ⟨π, ⟨OrthogonalIdempotents.iff_mul_eq.2 fun i j => (all i (mem_univ _)).2 j (mem_univ _), sum⟩, fun i => (all i (mem_univ _)).1.1⟩

theorem corank_mean_le [OpField R] {π : ι → R} (o : CompleteOrthogonalIdempotents π) (s : ι → R) : 1 - ‖∑ a, Variety.ev (π a) * od (s a)‖ ≤ ∑ a, ‖π a‖ * (1 - ‖s a‖) := by
  classical
  choose u e using fun a => OpField.regular (s a)
  have : (∑ a, Variety.ev (π a) * od (s a)) * (∑ a, Variety.ev (π a) * od (u a)) + ∑ a, Variety.ev (π a) * od (1 - s a * u a) = 1 := by
    have comm (a b c d : R) : Variety.ev a * od b * (Variety.ev c * od d) = Variety.ev a * Variety.ev c * (od b * od d) := (Variety.commute_evenEmbedding_oddEmbedding c b).symm.mul_mul_mul_comm ..
    simp only [sum_mul_sum, comm, ← map_mul, o.mul_eq, apply_ite Variety.ev, map_zero, ite_mul, zero_mul, Fintype.sum_ite_eq,
      ← sum_add_distrib, ← mul_add, ← map_add, add_sub_cancel, map_one, mul_one, ← map_sum, o.complete]
  rw [sub_le_iff_le_add']
  refine ((congrArg norm this).trans norm_one).ge.trans (norm_add_le_of_le (rank_mul_le_left ..) (norm_sum_le_of_le _ fun a _ => ?_))
  rw [(Variety.evenEmbedding_apart_oddEmbedding ..).rank_mul, ← rank_mul_quasi (e a), ← rank_one_sub (by rw [← mul_assoc, e])]
  exact (congrArg₂ _ (rank_smul ..) (rank_smul ..)).le

theorem exists_column [CField R] {k : ℕ} (p : Fin k → R) : ∃ c : Fin k → consts R, ∀ l, ∃ z, p l = z * ∑ l, (c l).1 * p l := by
  induction k with
  | zero => simp
  | succ k h =>
    obtain ⟨c, h⟩ := h (p ·.succ)
    obtain ⟨γ, g⟩ := (CField.serves R).exists_generic (Set.toFinite {∑ l, (c l).1 * p l.succ, p 0}).countable
    obtain ⟨x, y, a, b⟩ := g.column
    refine ⟨Fin.cons γ c, ?_⟩
    rw [Fin.sum_univ_succ, add_comm (_ * p 0)]
    exact Fin.cases ⟨y, b⟩ fun l => let ⟨z, e⟩ := h l; ⟨z * x, e.trans ((congrArg _ a).trans (mul_assoc ..).symm)⟩

theorem exists_compress {k : Lin} [Tensor k] [Complete k] [Products k] [CField R] (j : Op k →ₒ R) {m : ℕ} (p : Fin m → R) : ∃ c : Fin m → consts R,
    ∀ (q : Fin m → Op k) (u : Fin m → R), (∀ l, IsUnit (u l)) → 1 - ‖∑ l, (c l).1 * p l‖ ≤ rk (univ.inf fun l => (q l).ker) + ∑ l, ‖p l + u l * j (q l)‖ := by
  obtain ⟨c, h⟩ := exists_column p
  choose z e using h
  refine ⟨c, fun q u unit => ?_⟩
  generalize ∑ l, (c l).1 * p l = s at e
  choose w inv using fun l => (unit l).exists_left_inv
  let _ : CField (Op k) := {
    const := ⊤, isClosed_const := isClosed_univ, smul_const := by simp, regular_const := fun {c} _ => (OpField.regular c).imp fun _ e => ⟨trivial, e⟩
    fraction_const := by simpa using OpField.exists_fraction (R := Op k), swaps_const := by simpa using OpField.swaps (R := Op k) }
  obtain ⟨y, gcd⟩ := exists_column q
  have ker : (∑ l, (y l).1 * q l).ker ≤ univ.inf fun l => (q l).ker := Finset.le_inf fun l _ v m => by
    obtain ⟨z, e⟩ := gcd l
    exact Op.mem_ker.2 ((DFunLike.congr_fun e _).trans ((congrArg z (Op.mem_ker.1 m)).trans (map_zero z)))
  have : j (∑ l, (y l).1 * q l) = ∑ l, j (y l) * w l * (p l + u l * j (q l)) - (∑ l, j (y l) * w l * z l) * s := by
    simp [mul_add, sum_add_distrib, sum_mul, e, mul_assoc, ← mul_assoc (w _) (u _), inv]
  have := (congrArg norm this).le
  grw [j.rank_map, norm_sub_le, rank_mul_le_right _ s, norm_sum_le_of_le _ fun l _ => rank_mul_le_right (j (y l) * w l) _] at this
  have le := GaussianFoundations.rk_mono ker
  rw [Op.rk_ker] at le; linarith

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {K σ : Type} [OpField K] [Fintype σ] {d : ℕ} [NeZero d]
  (X : Polarised K σ d) (j : Op (Sht (matrices L) n) →ₒ X.F) {W δ ε : ℝ} {α₀ : Profile (FarGroup n)}

def HasLineRatios : Prop := ∃ S : Finset (FarHeightComposite L n), (∀ s ∈ S, Thin.IsLegLineHeight s.toSight) ∧ ∀ C, ∀ δ > 0, ∃ t > (0 : ℕ), ∀ m > 0, ∃ η > 0,
  ∀ q : Op (Sht (matrices L) n), ‖q‖ = m → (∀ s ∈ S, HasSize (s.emb q.ker) (C * m) η) →
    ∃ p ∈ sec X.Lim t, ∃ u, IsUnit u ∧ ‖p + u * UltraPower.diag late (j q)‖ ≤ δ * m

variable {X j}

set_option maxHeartbeats 800000 in
theorem exists_chart_one_sub_le_norm_test (h : HasLineRatios X j) (smooth : α₀ ∈ Base.smooth n) (pos : 0 < α₀.mass) (w : 0 < W) (δ₀ : 0 < δ) (ε₀ : 0 < ε) :
    ∃ t > 0, ∀ U ∈ 𝓝 0, ∀ B, IsCompact B → ∃ C : MeasuredChart X j W t δ, C.Good α₀ U B ∧ 1 - ε ≤ ‖C.test‖ := by
  classical
  obtain ⟨γ, γ₀, low, small⟩ : ∃ γ > 0, γ ≤ δ ∧ γ ≤ ε / 4 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨S, line, h⟩ := h
  obtain ⟨C, jets⟩ := Thin.thin_jets S line w smooth pos
  obtain ⟨t, t₀, h⟩ := h (C * W) γ γ₀
  refine ⟨t, t₀, fun U nhd B cpt => ?_⟩
  obtain ⟨α, fits, thin, m₀, light⟩ := exists_thin pos w nhd (mul_pos γ₀ w)
  obtain ⟨k, lo, hi⟩ : ∃ k : ℕ, k * α.mass ≤ W ∧ W < (k + 1) * α.mass := ⟨_, (le_div_iff₀ m₀).1 (Nat.floor_le (by positivity)), (div_lt_iff₀ m₀).1 (Nat.lt_floor_add_one _)⟩
  obtain ⟨η, η₀, h⟩ := h _ (div_pos m₀ w)
  obtain ⟨Q, q, N⟩ := exists_compact_mem_nhds (0 : V n)
  have sub {A B : Set (V n)} (a : IsCompact A) (b : IsCompact B) : IsCompact (A - B) := sub_eq_add_neg A B ▸ a.add b.neg
  have supp : IsCompact (tsupport (α ∘ shift) - Q) := sub (α.hasCompactSupport.comp_homeomorph shift) q
  obtain ⟨ρ, ρ₀, rare⟩ := exists_pos_mul_lt γ₀ (k * (1 + k))
  obtain ⟨B₁, b₁, apart⟩ := exists_apart (sub supp supp) ρ₀
  obtain ⟨δ₂, d₂, B₂, b₂, jets⟩ := jets _ (half_pos ρ₀)
  obtain ⟨ν, far⟩ := exists_far (cpt.union (b₁.union b₂)) (lt_min δ₀ (lt_min (half_pos ρ₀) d₂))
  have := far.prob
  obtain ⟨T, mem, width, top, most⟩ := jets ν (far_mono far (fun _ m => .inr (.inr m)) (by simp)) α fits η η₀
  have unit : T.unit = W⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [top, width, w.le] using (T.rk_K 0).symm)
  obtain ⟨ι, _, cell, pt, ok, meas, good, near, lost⟩ := exists_cells (ν := ν) (S := {a | ∀ s ∈ S, HasSize (s.emb (T.K (α.about a))) (C * α.mass) η})
    (by simpa [Set.compl_def] using most.trans_lt (half_lt_self ρ₀))
    (inter_mem N ((α.tendsto_mass_about.comp (shift.continuous.tendsto (0 : V n))).eventually_le_const (mul_pos δ₀ m₀)))
  have (i : ι) : ∃ q : Op (Sht (matrices L) n), q.ker = T.K (α.about (pt i)) ∧ ∃ p ∈ sec X.Lim t, ∃ u,
      (ok i → IsUnit u) ∧ ‖p + u * UltraPower.diag late (j (if ok i then q else 0))‖ ≤ γ * (α.mass / W) := by
    obtain ⟨Z, c⟩ := exists_isCompl (T.K (α.about (pt i)))
    obtain ⟨q, -, -, e⟩ := Op.exists_proj c.symm
    refine ⟨q, e, ?_⟩
    by_cases o : ok i; swap; exact ⟨0, zero_mem _, 1, by simp, by simp [o]; positivity⟩
    have rank := congrArg GaussianFoundations.rk e
    rw [Op.rk_ker, T.rk_K_of_le (by simp only [Maass.Divisor.mass_about, width]; linarith [fits.1]), unit, width, Maass.Divisor.mass_about, mul_sub, inv_mul_cancel₀ w.ne'] at rank
    simpa [o] using h q (by rw [div_eq_inv_mul]; linarith) (by rw [e, mul_assoc, mul_div_cancel₀ _ w.ne']; exact good i o)
  choose q ker p deg u inv close using this
  let _ : MeasurableSpace ι := ⊤
  let μ := Measure.pi fun _ : Fin k => ν
  have mc : Measurable fun x : Fin k → V n => cell ∘ x := measurable_pi_iff.2 fun l => (measurable_to_countable' meas).comp (measurable_pi_apply l)
  obtain ⟨π, orth, weight⟩ := exists_weights (R := Const X.Lim) (w := fun a => (μ.map (cell ∘ ·)).real {a}) (fun _ => measureReal_nonneg) (by
    rw [sum_measureReal_singleton, coe_univ, map_measureReal_apply mc .univ]; simp [μ])
  choose c rank using fun a : Fin k → ι => exists_compress (R := X.Lim) ((UltraPower.diag late).comp j) (p <| a ·)
  refine ⟨{
    T, α, ι, cell, p, ν, k, π, c, full := ⟨mem, width, top⟩, pos := m₀, wide := fits.1, measurable := meas, mem := deg, fits := lo
    ψ := fun i => if ok i then α.about (shift (pt i)) else 0
    near := fun a => ?_, kills := fun i => ⟨_, u i, ?_, (close i).trans (by gcongr)⟩, weight := fun a => (weight a).trans_eq ?_ }, ⟨thin, far_mono far (by simp) (by simp)⟩, ?_⟩
  · split_ifs with o
    · refine le_trans (le_of_eq (.trans (congrArg _ ?_) (Maass.Divisor.mass_translate (g := shift (pt (cell a))) ..))) (near a o).2
      refine Maass.Divisor.ext (shift.surjective.forall.2 fun x => ?_)
      simp only [Maass.Divisor.sub_apply, Maass.Divisor.translate_apply, smul_eq_mul, shift_inv, shift_mul, about_apply, neg_add_eq_sub, sub_sub_sub_cancel_right]
    · simp; positivity
  · split_ifs
    · simp [Maass.Divisor.about_about, ker]
    · exact fun _ _ => Op.mem_ker.2 rfl
  · rw [map_measureReal_apply mc .of_discrete, show (cell ∘ ·) ⁻¹' {a} = Set.univ.pi fun l => cell ⁻¹' {a l} by ext; simp [funext_iff]]
    simp [μ, Measure.real]
  let bad := ⋃ l, {a : Fin k → ι | ¬ok (a l)} ∪ ⋃ l', {a | l ≠ l' ∧ ok (a l) ∧ ok (a l') ∧ ¬Disjoint (α.about (pt (a l))) (α.about (pt (a l')))}
  have few : (μ.map (cell ∘ ·)).real bad ≤ γ := by
    rw [map_measureReal_apply mc .of_discrete]
    simp only [bad, Set.preimage_iUnion, Set.preimage_union]
    refine (measureReal_iUnion_fintype_le _).trans ((sum_le_card_nsmul _ _ (ρ + k * ρ) fun l _ => (measureReal_union_le ..).trans (add_le_add ?_ ?_)).trans (by simp; linarith))
    · exact ((measurePreserving_eval (fun _ => ν) l).measureReal_preimage (measurable_to_countable' meas (t := {i | ¬ok i}) trivial).nullMeasurableSet).trans_le lost
    refine (measureReal_iUnion_fintype_le _).trans ((sum_le_card_nsmul _ _ ρ fun l' _ => ?_).trans (by simp))
    obtain rfl | ne := eq_or_ne l l'
    · simp [ρ₀.le]
    refine le_trans (measureReal_mono ?_) (apart ν (far_mono far (fun _ m => .inr (.inl m)) (by simp)) ne)
    rintro x ⟨-, a, b, meet⟩
    simp only [Maass.Divisor.disjoint_def, not_forall, not_or, about_shift] at meet
    obtain ⟨y, s, s'⟩ := meet
    exact ⟨_, ⟨_, subset_tsupport (α ∘ shift) s, _, (near (x l) a).1, rfl⟩, _, ⟨_, subset_tsupport (α ∘ shift) s', _, (near (x l') b).1, rfl⟩, by simp⟩
  have each (a) : 1 - ‖∑ l, (c a l).1 * p (a l)‖ ≤ 2 * γ + bad.indicator 1 a := by
    by_cases b : a ∈ bad
    · rw [Set.indicator_of_mem b, Pi.one_apply]; linarith [norm_nonneg (∑ l, (c a l).1 * p (a l))]
    have o (l) : ok (a l) := by_contra fun o => b (Set.mem_iUnion.2 ⟨l, .inl o⟩)
    have := T.K_sum (s := univ) (E := fun l => α.about (pt (a l))) fun l _ l' _ ne => by_contra fun d => b (Set.mem_iUnion.2 ⟨l, .inr (Set.mem_iUnion.2 ⟨l', ne, o l, o l', d⟩)⟩)
    have le := rank a (q <| a ·) (u <| a ·) fun l => inv _ (o l)
    rw [top, top_inf_eq] at this
    simp only [ker, ← this, T.rk_K, unit, width] at le
    refine le.trans ((add_le_add le_rfl (sum_le_card_nsmul _ _ _ fun l _ => by simpa [o l] using close (a l))).trans ?_)
    simp [b, lo]; field_simp; nlinarith
  have mean := (corank_mean_le (orth.map (Const.incl X.Lim).toRingHom) fun a => ∑ l, (c a l).1 * p (a l)).trans
    (sum_le_sum fun a _ => mul_le_mul (weight a) (each a) (sub_nonneg.2 (rank_le_one _)) measureReal_nonneg)
  have sum := integral_fintype (μ := μ.map (cell ∘ ·)) (f := fun a => 2 * γ + bad.indicator 1 a) .of_finite
  rw [integral_add .of_finite .of_finite, integral_const, integral_indicator_one .of_discrete, map_measureReal_apply mc .univ, Set.preimage_univ, probReal_univ, one_smul] at sum
  exact sub_le_comm.1 (mean.trans (sum.ge.trans (show _ ≤ ε by linarith)))

end FormsAsCovers.Blur.Sound
