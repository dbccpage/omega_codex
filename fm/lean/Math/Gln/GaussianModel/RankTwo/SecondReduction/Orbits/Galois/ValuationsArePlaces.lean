import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.AlmostInvariantFunctionBound
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Functions.MaximumPrinciple
import Gln.GaussianModel.RankTwo.Leaf.Heights.DirectImageRank
import Gln.GaussianModel.RankTwo.Leaf.Heights.GeneralConstants

noncomputable section
namespace RankTwoForms.Integers.Orbits.Galois
open GaussianFoundations GaussianFoundations.Galois Maass Planes Leaf Lin.Sub Filter Topology Finset ValuedField
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} {s η : ℝ}
  {A : Pt → F.Sub ι}

theorem mul_defect_le {X : K.Sub ι} {I : K.Sub Unit} {S} (i : On S I) (x : On Sᶜ X) (Y) (f : Mat ι κ) (p : 0 < s) :
    rk I * (rk X - test s f X) ≤ rk Y - test s f Y + exc (X ⊓ I.pow ι) Y := by
  have : test s f (X ⊓ I.pow ι) = test s f X * rk I := by
    rw [test_eq_integral _ _ p, test_eq_integral _ _ p, ← lat_smul_lat, ← smul_map f, ← intervalIntegral.integral_mul_const]
    congr! 2
    rw [lead_lat_smul _, rk_inf_pow (by sites), Spec.rk_eq]
  linarith [test_le_add_excess f Y (X ⊓ I.pow ι) p, excess_swap₂ Y (X ⊓ I.pow ι), rk_inf_pow (On.indep_compl i x).symm]

theorem exists_spots (p : 0 < s) : ∃ n > 0, ∀ᶠ k in atTop, ∃ B ⊆ range (n * k), #B = k ∧ ∀ i ∈ B, ‖Angle.spot (n * k) i‖ ≤ s := by
  obtain ⟨δ, q, h⟩ := Cover.exists_nodes (Metric.isOpen_ball.preimage Angle.continuous_coe) ((Metric.measure_ball_pos MeasureTheory.volume (0 : Angle) p).trans_eq
    (Angle.preserving_coe.measure_preimage measurableSet_ball.nullMeasurableSet).symm)
  obtain ⟨n, z, l⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos q)).eventually_ge_atTop 1)).exists
  refine ⟨n, z, ((tendsto_id.const_mul_atTop' z).eventually h).mono fun k ⟨B, a, c, m⟩ => ?_⟩
  obtain ⟨C, b, e⟩ := exists_subset_card_eq (s := B) (n := k) (Nat.cast_le (α := ℝ).1 ((le_mul_of_one_le_left k.cast_nonneg l).trans (by simpa [mul_assoc] using c)))
  exact ⟨C, b.trans a, e, fun i j => le_of_lt (by simpa using m i (b j))⟩

variable [Complete F] [IsRich F] [LabelClaim]

theorem exists_loss_of_off (h : 𝓕.Fn A) (o : ∀ z, On 𝒜.sitesᶜ (A z)) (f : Mat ι κ) (p : 0 < η) :
    ∃ (v : ℕ) (Γ : F.Sub (Fin v × ι)) (C : ℝ), ∀ {K : Lin} [Tensor K] [ValuedField K] (V : Valuation K 𝒜) (t : ℚ) (c), V.abs c = (V.p : ℝ) ^ (-t : ℝ) → ∀ s > 0,
      ∀ᶠ z : Pt in (disc V.abs V.p 0 t).comap Prod.snd, rk ((A z).map f) ≤ test s f (V.emb (A z)) + 125 * η + C * V.loss c s f Γ := by
  obtain ⟨ρ, ρ0, coarse⟩ := 𝓕.continuous h.choose_spec η p
  obtain ⟨n, n0, share⟩ := exists_spots ρ0
  obtain ⟨ξ, rfl⟩ : ∃ ξ, η = n * ξ := ⟨η / n, by field_simp⟩
  have n1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 n0
  replace p : 0 < ξ := pos_of_mul_pos_right p n.cast_nonneg
  obtain ⟨G, oG, general⟩ : ∃ G, On 𝒜.sitesᶜ G ∧ ∀ᶠ z in generic, rk (A z ⊓ ker f ⊓ G) ≤ ξ ∧ exc ⊤ (A z ⊓ ker f ⊔ G) ≤ ξ := by
    have k := h.inf (.const (ker f))
    obtain ⟨G, oG, r, l⟩ : ∃ G, On 𝒜.sitesᶜ G ∧ rk G = Nat.card ι - (rank fun z => A z ⊓ ker f) ∧ ∀ᶠ z in generic, rk (G ⊓ (A z ⊓ ker f)) ≤ ξ / 2 := by
      obtain ⟨⟨G, r, l⟩, S, c, oA⟩ := And.intro (k.exists_compl (half_pos p)) h.exists_on
      obtain ⟨g, T, fix, -, -, d, oG⟩ := exists_perm_fresh (c.mono (Set.sdiff_subset (t := 𝒜.sites))) 𝒜.countable G
      exact ⟨perm g G, by sites, by simpa, l.mono fun z l => by rwa [← On.fixed (g := g) (X := A z ⊓ ker f) (Class.inf _ (On.inter (oA z) (o z)) (by sites)) fix, ← Hom.map_inf, Emb.rk_eq]⟩
    refine ⟨G, oG, (l.and (k.near (half_pos p))).mono fun z ⟨l, e⟩ => ?_⟩
    rw [inf_comm] at l; rw [excess_of_ge₂ le_top, rk_top]
    constructor <;> linarith [(abs_le.1 e).1, rk_sup_add_inf (A z ⊓ ker f) G]
  let X (z) := A z ⊓ G
  have fX : 𝓕.Fn X := h.inf (.const G)
  have lip (z w) : dist (X z) (X w) ≤ dist (A z) (A w) := by simpa using dist_inf_inf (A z) G (A w) G
  obtain ⟨γ, γ0, hγ⟩ := (Cover.eventually_small overlap p).exists
  obtain ⟨k, k0, ⟨B, sub, card, close⟩, fine⟩ := ((eventually_gt_atTop 0).and (share.and ((tendsto_id.const_mul_atTop' n0).eventually (fX.eventually_arc γ0)))).exists
  obtain ⟨d, hd⟩ : ∃ d, n * k = d := ⟨_, rfl⟩
  have d0 : 0 < d := hd ▸ Nat.mul_pos n0 k0
  have kd : k ≤ d := hd ▸ Nat.le_mul_of_pos_left _ n0
  have ratio : (k / d : ℝ) = 1 / n := by rw [← hd]; push_cast; field_simp
  obtain ⟨δ, ⟨δ0, δ1⟩, -, δ2⟩ := ((Cover.eventually_small (Nat.card ι * d) p).and (Cover.eventually_small (2 * n * d) one_pos)).exists
  have δ3 : d * δ ≤ 1 / n / 2 := by field_simp; linarith
  have δ4 : d * δ ≤ 1 := by linarith [div_le_one_of_le₀ n1 n.cast_nonneg]
  obtain ⟨S, cS, oX⟩ := fX.exists_on
  obtain ⟨T, label, R, -, dis, oT⟩ := exists_label 𝓕 d0 δ0 (cS.union 𝒜.countable)
  rw [id, hd] at fine; rw [hd] at sub close
  have inv : ∀ᶠ x in cofinite, ∀ θ, dist (direct d T X (θ, x)) (direct d T X (0, x)) ≤ 10 * ξ :=
    (eventually_generic.1 (label.dist_direct (fun _ _ => by sites) fine)).mono fun x l θ => by
      have := l 0 (θ, 0) rfl
      rw [Prod.mk_add_mk, zero_add, add_zero, dist_comm] at this
      refine this.trans ?_; grw [mul_comm _ γ, hγ]; field_simp; nlinarith
  obtain ⟨v, Γ, loss⟩ := exists_loss_of_invariant (𝓕 := 𝓕) (X := direct d T X) (.finsetInf fun _ => (fX.add _).sup (label.fn.add _).pow)
    (on_direct (fun z => Class.inf _ (o z) oG) fun _ => by sites) (by positivity) f inv (by
      filter_upwards [label.abs_excess_directImage_sub_mean_le (A := X) oT fun _ => by sites, eventually_rotate general] with z e g
      replace e := (abs_le.1 (e (ker f) (by sites))).1
      grw [← card_nsmul_le_sum _ _ (rk (ker f : F.Sub ι) - ξ) fun i _ => by rw [excess_eq_rank_sub_rank_inf₂, inf_comm, inf_right_comm]; linarith [(g (arc d i) rfl).1],
        card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ (by positivity), excess_eq_rank_sub_rank_inf₂, inf_comm] at e
      linarith)
  refine ⟨v, Γ, 2 * n, fun V t c e s q => ?_⟩
  have le : (disc V.abs V.p 0 t).comap Prod.snd ≤ generic := comap_mono (V.disc_le t)
  filter_upwards [(loss V t c e s q).comap _, le (inv.comap _), le general, le coarse, le (eventually_rotate label.rk_near)] with z l inv g coarse r
  let I := (range d \ B).inf fun i => T (z + arc d i)
  have oI : On R I := Class.finsetInf _ fun _ _ => oT _
  replace r (i : ℕ) : 1 - rk (T (z + arc d i)) ≤ 1 / d + δ := by linarith [(abs_le.1 (r (arc d i) rfl)).2]
  have big : 1 / n / 2 ≤ rk I := by
    have := (Cover.excess_finsetInf_right_le_sum (range d \ B) ⊤ _).trans (sum_le_card_nsmul _ _ (1 / d + δ) fun i _ => (by simp [exc] : exc ⊤ (T (z + arc d i)) = _).trans_le (r i))
    rw [card_sdiff_of_subset sub, card_range, card, nsmul_eq_mul, Nat.cast_sub kd, excess_of_ge₂ le_top, rk_top, Nat.card_unique, Nat.cast_one, sub_mul, mul_add, mul_add, mul_one_div, mul_one_div,
      ratio, div_self (by positivity)] at this
    linarith [mul_nonneg k.cast_nonneg δ0.le]
  have inside : exc (X z ⊓ I.pow ι) (direct d T X z) ≤ 2 * ξ := by
    refine (Cover.excess_finsetInf_right_le_sum ..).trans ?_
    rw [← sum_sdiff sub, sum_eq_zero (s := range d \ B) fun i m => excess_eq_zero₂.2 (inf_le_of_right_le (le_sup_of_le_right (pow_mono (inf_le m)))), zero_add]
    refine (sum_le_card_nsmul _ _ (n * ξ * (1 / d + δ)) fun i m => (excess_mono₃ inf_le_left le_rfl).trans ?_).trans ?_
    · have near : dist (A z) (A (z + arc d i)) ≤ n * ξ := (dist_comm ..).trans_le (coarse _ (close i m))
      refine le_trans (le_of_eq ?_) (mul_le_mul ((excess_le_dist₂ ..).trans ((lip ..).trans near)) (r i) (sub_nonneg.2 (rk_le_one _)) (by positivity))
      rw [exc, ← sup_assoc, rk_sup_pow (by sites), rk_sup_pow (by sites), exc]; ring
    · rw [card, nsmul_eq_mul, mul_left_comm, mul_add, mul_one_div, ratio]; grw [kd, δ3]; field_simp; norm_num
  have defect := mul_defect_le (V.emb.on oI) (V.emb.on (show On Rᶜ (X z) by sites)) (V.emb (direct d T X (0, z.2))) f q
  rw [← Lax.map_pow, ← Hom.map_inf, Emb.excess_hom_eq, V.emb.rk_eq I] at defect
  have low := (mul_le_mul_of_nonneg_right big (sub_nonneg.2 (test_le_rk f (V.emb (X z)) q))).trans defect
  simp only [Emb.rk_eq] at low
  replace low : rk (X z) - test s f (V.emb (X z)) ≤ 2 * n * (62 * ξ + V.loss c s f Γ) := by
    rw [← inv_mul_le_iff₀ (by positivity), show (2 * n : ℝ)⁻¹ = 1 / n / 2 by ring]
    linarith [excess_triangle₄ (X z ⊓ I.pow ι) (direct d T X z) (direct d T X (0, z.2)), (excess_le_dist₂ (direct d T X z) _).trans (inv z.1)]
  have := g.2
  rw [excess_of_ge₂ le_top] at this
  linarith [test_le_test f q le_rfl (V.emb.mono (inf_le_left : X z ≤ A z)), rk_exact f (A z), rk_sup_le (A z ⊓ ker f) G, rk_sup_add_inf (A z) G,
    rk_mono (le_top (a := A z ⊔ G)), le_mul_of_one_le_left p.le n1]

theorem exists_loss (h : 𝓕.Fn A) (f : Mat ι κ) (p : 0 < η) :
    ∃ (v : ℕ) (Γ : F.Sub (Fin v × ι)) (C : ℝ), ∀ {K : Lin} [Tensor K] [ValuedField K] (V : Valuation K 𝒜) (t : ℚ) (c), V.abs c = (V.p : ℝ) ^ (-t : ℝ) → ∀ s > 0,
      C * V.loss c s f Γ ≤ η / 2 → ∀ᶠ z : Pt in (disc V.abs V.p 0 t).comap Prod.snd, rk ((A z).map f) ≤ test s f (V.emb (A z)) + η := by
  obtain ⟨g, o⟩ := h.exists_off 𝒜.countable
  obtain ⟨v, Γ, C, l⟩ := exists_loss_of_off (h.perm g) o f (η := η / 250) (by positivity)
  exact ⟨v, Γ, C, fun V t c e s q b => (l V t c e s q).mono fun z l => by rw [← Hom.map_map, Emb.rk_eq, SitedFieldEmbedding.map_perm, test_perm] at l; linarith⟩

variable (𝓕) in
def Valuation.place (V : Valuation K 𝒜) : Place 𝓕 K where
  __ := V
  tight f t h η p := by
    obtain ⟨v, Γ, C, l⟩ := exists_loss h f p
    obtain ⟨c, c0, e⟩ := V.exists_abs t
    have := ((tendsto_test_atTop (f.right _) (V.dilate c Γ)).const_sub (rk (Γ.map (f.right _)))).const_mul C
    rw [V.rk_map_dilate c0, sub_self, mul_zero] at this
    exact ((eventually_gt_atTop 0).and (this.eventually_le_const (half_pos p))).exists.imp fun s h => ⟨h.1, l V t c e s h.1 h.2⟩

theorem liouville {I : Type} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] (V : ∀ i, Place 𝓕 (K i)) {l : Filter I}
    (h : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : F.Sub ι), ∀ s > 0, Tendsto (fun i => test s f ((V i).emb X)) l (𝓝 (rk (X.map f)))) :
    Liouville V l := fun {ι _ _ _ _} f a η p s q => by
  obtain ⟨v, Γ, C, e⟩ := exists_loss a f p
  have := ((h (f.right _) Γ s q).const_sub (rk (Γ.map (f.right _)))).const_mul C
  rw [sub_self, mul_zero] at this
  refine (this.eventually_le_const (half_pos p)).mono fun i b => e {V i with} 0 1 (by simp) s q ?_
  have : (1 : (K i).Map (Fin v) (Fin v)).left ι = 1 := by ext; simp
  simpa [Valuation.loss, Valuation.dilate, this] using b

end RankTwoForms.Integers.Orbits.Galois
