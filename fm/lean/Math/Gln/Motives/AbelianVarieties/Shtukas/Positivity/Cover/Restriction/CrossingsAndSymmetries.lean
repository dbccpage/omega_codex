import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.Restriction.Grid
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Positive.Cover.Restrict
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Finset
open AbelianMotives (Z kappa logPrime QGroup)
open ShtukaTheory.Scaling (step tail prim Slot Indep gap_le_sum)

variable {𝒲 : HeightedPlaceSystem} {X : Colours 𝒲} {k : ℕ} {p q : Nat.Primes} {N : OpenNormalSubgroup GalQ} {S : Stage X k p N}
  {ε ρ r ξ Δ H η : ℝ} {Ω : Type} [Finite Ω] [Nonempty Ω] (M : StageLattice S Ω)

namespace Grid
variable (G : Grid S ε ρ r ξ) {K K' : M.V} {Y : ℝ → X.Γ → 𝒲.Flag Ω} {D : Set ℝ} {Φ : Fibres S Y D ε} {θ : Z S.L.G}
  {U : Set (Z S.L.G)}

def Cross (x : S.Pl q) (Δ : ℝ) (θ : Z S.L.G) : Prop := ∀ z ∈ S.L.period p ξ, ∀ w ∈ Set.Icc ε 1,
  M.sp x Δ (M.kf G.h₂ (S.L.thick ρ {z * θ}) w) ≤ M.sp x Δ (M.kf G.h (S.L.thick r {z}) w)

theorem kf_thick {h h' r r' : ℝ} (h0 : 0 ≤ h) (le : h ≤ h') (le' : r ≤ r') (z w) :
    M.kf h' (S.L.thick r' {z}) w ≤ M.kf h (S.L.thick r {z}) w :=
  inf_le_inf_right _ (M.ker_anti (over_thick S z le_rfl) (over_thick S z le_rfl).measurable (thick_mono S le' _) h0 le)

theorem cross_one (x : S.Pl q) (Δ) : G.Cross M x Δ 1 := fun z _ w _ =>
  (M.sp x Δ).monotone (by rw [mul_one]; exact kf_thick M G.h0.le G.h_le G.r_le z w)

theorem cross_good (good : q ∈ S.Good) (small : r ≤ 1 / 4) (thin : G.h * logPrime q ≤ ε) (thick : 5 * G.h ≤ G.h₂)
    (hΔ : 0 < Δ) (le : Δ ≤ G.h * Real.exp ξ) :
    ∀ᵐ x ∂S.law q, ∀ j : ℕ, G.Cross M x Δ ⟨j * logPrime q, S.g q x ^ j⟩ := by
  filter_upwards [M.cross good] with x h j z hz w hw
  have P := half_le q
  have h0 := G.h0
  have := h (z.t - 1 / 4) (S.L.thick r {z}) j G.h G.h₂ Δ w (by convert over_thick S z small using 2; norm_num) h0.le
    ⟨thin.trans hw.1, hw.2⟩ hΔ <| le.trans <| by
      rw [min_eq_left (le_add_of_nonneg_right (by positivity))]
      have a : Real.exp ξ / 2 ≤ Real.exp (z.t - 1 / 4) := by
        refine le_trans ?_ (Real.exp_le_exp.2 (show ξ + -(1 / 4) ≤ _ by linarith [hz.1]))
        rw [Real.exp_add]
        nlinarith [Real.add_one_le_exp (-(1 / 4)), Real.exp_pos ξ]
      have b : 2 * G.h ≤ (G.h₂ - G.h) * logPrime q := by nlinarith
      linarith [mul_le_mul b a (by positivity) (by linarith)]
  rw [thick_mul, zpow_natCast, mk_pow] at this
  exact ((M.sp x Δ).monotone (kf_thick M (by linarith) le_rfl G.r_le _ w)).trans this

theorem sum_obey {x : S.Pl q} (s : Φ.Sections M ρ H K) (H0 : 0 ≤ H) (low : H ≤ ε * G.h / 4 * Real.exp ξ) (θ0 : 0 ≤ θ.t)
    (dom : ∀ z ∈ S.L.period p ξ, (z * θ).t ∈ D) (cross : G.Cross M x Δ θ) {g : GaussianFoundations.Flag.Map M.V M.V} {e : 𝒲.Flag Ω → 𝒲.Flag Ω}
    (hg : GaussianFoundations.Flag.Map.IsEmb g) (fix : ∀ T, M.Left T → g T = T) (right : ∀ y u, g (M.right (step y u)) = M.right (step (e y) u))
    (z : Fin G.n → Z S.L.G) (hz : ∀ i, z i ∈ G.A i) :
    ∑ t ∈ range G.m, GaussianFoundations.exc (M.sp x Δ (g K ⊓ M.fil (G.w (t + 1)))) (G.obey M x Δ (fun i => e (Φ.y (z i * θ))) t) ≤ ε := by
  refine (sum_le_card_nsmul _ _ (G.n * G.η * S.L.unit * G.h₂ + H / Real.exp ξ) fun t h => ?_).trans ?_
  · have w := G.w_mem (mem_range.1 h)
    refine le_trans ?_ (s.upper (fun i => z i * θ) (fun i => ⟨dom _ (G.sub i (hz i)),
      le_add_of_le_of_nonneg (G.sub i (hz i)).1 θ0⟩) G.hη ⟨G.h0.trans_le G.h_le, G.thin⟩ w)
    refine le_trans ?_ ((exc_sp_le M x Δ _ _).trans_eq (hg.excess_map₃ _ _))
    rw [hg.inf, fix _ (M.left_fil _)]
    refine FiniteCoverTheory.Flags.excess_anti_right _ (Finset.le_inf fun i hi => ((M.sp x Δ).monotone (g.monotone (inf_le hi))).trans ?_)
    rw [hg.sup, fix _ (left_kf ..), right, sp_sup_right M x Δ (left_kf ..), sp_sup_right M x Δ (left_kf ..)]
    exact sup_le_sup_right ((cross _ (G.sub i (hz i)) _ w).trans ((M.sp x Δ).monotone (inf_le_inf_right _
      (M.ker_anti (over_thick S _ le_rfl) (G.measurable i) (G.small i _ (hz i)) G.h0.le le_rfl)))) _
  · rw [card_range, nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_left ((div_le_iff₀ (Real.exp_pos ξ)).2 low) (G.m.cast_nonneg (α := ℝ))
    nlinarith [G.error, G.mh, G.ε0]

theorem len_le (Φ : Fibres S Y D ε) {z : Z S.L.G} (h : z.t ∈ D) : GaussianFoundations.Flag.mean (Φ.y z) ≤ Φ.f z :=
  (le_add_of_nonneg_right (d1_nonneg ..)).trans (Φ.le z (S.L.φ z.g, (S.L.κ z.g).out) h ⟨rfl, by simp⟩)

theorem holds {x : S.Pl q} (s : Φ.Sections M ρ H K) (H0 : 0 ≤ H) (low : H ≤ ε * G.h / 4 * Real.exp ξ) (θ0 : 0 ≤ θ.t)
    (dom : Set.Icc ξ (ξ + θ.t + logPrime p) ⊆ D) (cross : G.Cross M x Δ θ) :
    G.Holds M x (fun t => M.sp x Δ (K ⊓ M.fil (G.w (t + 1)))) Φ.c (fun z => Φ.y (z * θ)) fun z => Φ.f (z * θ) := by
  have sub : Set.Ico (ξ + θ.t) (ξ + θ.t + logPrime p) ⊆ D := fun t h => dom ⟨by linarith [h.1], h.2.le⟩
  have e : (· * θ) ⁻¹' S.L.period p (ξ + θ.t) = S.L.period p ξ := by
    ext z; simp [CompositumGroupData.period, add_right_comm ξ θ.t]
  have d : ∀ z ∈ S.L.period p ξ, (z * θ).t ∈ D := fun z h => sub (e.ge h)
  obtain ⟨int, mean⟩ := Φ.mean _ sub
  have mp := measurePreserving_mul_right (kappa S.L.G) θ
  rw [← mp.integrableOn_comp_preimage (measurableEmbedding_mulRight θ), e] at int
  rw [← mp.setIntegral_preimage_emb (measurableEmbedding_mulRight θ), e] at mean
  exact ⟨fun z h => Φ.cap _ (d z h), fun z h => len_le Φ (d z h), int, mean, fun z hz =>
    (G.sum_obey M s H0 low θ0 d cross (e := id) .id (fun _ _ => rfl) (fun _ _ => rfl) z hz).trans (by linarith [G.ε0])⟩

theorem agree {x : S.Pl q} (s : Φ.Sections M ρ H K) (H0 : 0 ≤ H) (low : H ≤ ε * G.h / 4 * Real.exp ξ) (θ0 : 0 ≤ θ.t)
    (dom : Set.Icc ξ (ξ + θ.t + logPrime p) ⊆ D) (cross : G.Cross M x Δ θ) (fill : GaussianFoundations.rk K - 4 * ε ≤ G.fill M x Δ K)
    (poles : ∑ t ∈ range G.m, G.poles M x Δ t ≤ ε) (big : Large S ε ξ η U) :
    ∃ z ∈ U, ∀ γ c, S.Lifts z.g γ → S.Lifts θ.g c → SingleIndex.dAt (S.pl x) Δ (Y z.t γ) (Y (z.t + θ.t) (γ * c)) ≤ η := by
  obtain ⟨z, m, h⟩ := G.exists_close M x (fun _ => (M.sp x Δ).monotone inf_le_right)
    (G.holds M s H0 low (θ := 1) le_rfl ((Set.Icc_subset_Icc_right (by simpa)).trans dom) (G.cross_one M x Δ))
    (G.holds M s H0 low θ0 dom cross) (le_trans (by linarith [s.rank]) fill) poles big
  obtain ⟨a, b⟩ := big.sub m
  rw [mul_one] at h
  exact ⟨z, m, fun γ c l l' => h _ _ (Φ.le z γ (dom ⟨a, by linarith⟩) l) (Φ.le (z * θ) _
    (dom ⟨by rw [Z.t_mul]; linarith, by rw [Z.t_mul]; linarith⟩) ⟨by simp [l.1, l'.1], by simp [l.2, l'.2]⟩)⟩

theorem sum_obey_le {x : S.Pl p} (hΔ : 0 < Δ) (le : Δ ≤ ε * G.h / 2 * Real.exp ξ) {B : M.R x Δ} (sub : B ≤ M.sp x Δ K)
    (h : GaussianFoundations.rk K - 2 * ε ≤ ∑ t ∈ range G.m, GaussianFoundations.exc (M.sp x Δ (K ⊓ M.fil (G.w (t + 1)))) (M.sp x Δ (M.fil (G.w t)))) {y}
    (o : ∑ t ∈ range G.m, GaussianFoundations.exc (M.sp x Δ (K ⊓ M.fil (G.w (t + 1)))) (G.obey M x Δ y t) ≤ ε) :
    ∑ t ∈ range G.m, GaussianFoundations.exc (B ⊓ M.sp x Δ (M.fil (G.w (t + 1)))) (G.obey M x Δ y t) ≤ 3 * ε := by
  have key {A B C D E : M.R x Δ} (a : A ≤ B) (c : C ≤ B) (d : D ≤ E) : GaussianFoundations.exc A E + GaussianFoundations.exc C D ≤ GaussianFoundations.exc B D + GaussianFoundations.exc C E := by
    have t := GaussianFoundations.excess_triangle₄ (B ⊔ D) (C ⊔ D) E
    have s := GaussianFoundations.excess_sup_sup C D E E
    rw [GaussianFoundations.excess_of_ge₂ (sup_le_sup_right c D)] at t
    rw [sup_idem, FiniteCoverTheory.Flags.exc_eq_zero_of_le d] at s
    linarith [FiniteCoverTheory.Flags.excess_mono_left (a.trans (le_sup_left (b := D))) E, FiniteCoverTheory.Flags.excess_eq_rank_sup_sub B D, FiniteCoverTheory.Flags.excess_eq_rank_sup_sub C D]
  have := sum_le_sum (s := range G.m) fun t ht => key (inf_le_inf_right (M.sp x Δ (M.fil (G.w (t + 1)))) sub)
    ((M.sp x Δ).monotone.map_inf_le ..) (E := G.obey M x Δ y t) <| (G.vanish M x hΔ le (mem_range.1 ht)).trans <|
      Finset.le_inf fun i _ => (M.sp x Δ).monotone <| le_sup_of_le_left <| inf_le_inf_right _ <|
        M.ker_anti (over_period S ξ) (G.measurable i) (G.sub i) G.h0.le le_rfl
  simp only [sum_add_distrib] at this
  linarith [(G.sum_gap M (M.grade x Δ) (M.sp x Δ K)).2, rk_sp₂ M x Δ K]

theorem fixed {x : S.Pl p} (s : Φ.Sections M ρ H K) (s' : Φ.Sections M ρ H K') (H0 : 0 ≤ H)
    (low : H ≤ ε * G.h / 4 * Real.exp ξ) (dom : Set.Ico ξ (ξ + logPrime p) ⊆ D) (good : p ∈ S.Good) (hΔ : 0 < Δ)
    (le : Δ ≤ ε * G.h / 2 * Real.exp ξ)
    (h : GaussianFoundations.rk K - 2 * ε ≤ ∑ t ∈ range G.m, GaussianFoundations.exc (M.sp x Δ (K ⊓ M.fil (G.w (t + 1)))) (M.sp x Δ (M.fil (G.w t))))
    (h' : GaussianFoundations.rk K' - 2 * ε ≤ ∑ t ∈ range G.m, GaussianFoundations.exc (M.sp x Δ (K' ⊓ M.fil (G.w (t + 1)))) (M.sp x Δ (M.fil (G.w t))))
    {e : Ω ≃ Ω} {g : GaussianFoundations.Flag.Map M.V M.V} (hg : GaussianFoundations.Flag.Map.IsEmb g) (fix : ∀ T, M.Left T → g T = T)
    (right : ∀ Y, g (M.right Y) = M.right (𝒲.map e Y))
    (keep : ∀ Y Y', GaussianFoundations.rk (M.sp x Δ (g Y) ⊓ M.sp x Δ (g Y')) = GaussianFoundations.rk (M.sp x Δ Y ⊓ M.sp x Δ Y'))
    (near : GaussianFoundations.exc (M.sp x Δ K) (M.sp x Δ (g K')) ≤ 2 * ε) (big : Large S ε ξ η U) :
    ∃ z ∈ U, ∀ γ, S.Lifts z.g γ → SingleIndex.dAt (S.pl x) Δ (Y z.t γ) (𝒲.move e (Y z.t γ)) ≤ η := by
  have ge := (𝒲.embed_map e).toIsSpec
  have l (y : 𝒲.Flag Ω) : GaussianFoundations.Flag.mean (𝒲.move e y) = GaussianFoundations.Flag.mean y := by
    rw [𝒲.move_eq]; exact Scaling.mean_map₂ ge y
  have dm (y y' : 𝒲.Flag Ω) : dist₁ (𝒲.move e y) (𝒲.move e y') ≤ dist₁ y y' := by
    rw [𝒲.move_eq, 𝒲.move_eq]; exact Scaling.dist1_map_le ge y y'
  obtain ⟨int, mean⟩ := Φ.mean _ dom
  have d : ∀ z ∈ S.L.period p ξ, (z * 1).t ∈ D := fun z h => by rw [mul_one]; exact dom h
  obtain ⟨z, m, h⟩ := G.exists_close M x (B := fun t => M.sp x Δ K ⊓ M.sp x Δ (g K') ⊓ M.sp x Δ (M.fil (G.w (t + 1))))
    (y := Φ.y) (y' := fun z => 𝒲.move e (Φ.y z)) (fun _ => inf_le_right)
    ⟨fun z h => Φ.cap z (dom h), fun z h => len_le Φ (dom h), int, mean, fun z hz => G.sum_obey_le M hΔ le inf_le_left h (by
      simpa using G.sum_obey M s H0 low le_rfl d (G.cross_one M x Δ) (e := id) .id (fun _ _ => rfl) (fun _ _ => rfl) z hz)⟩
    ⟨fun z h => by simp only [𝒲.move_eq]; exact Scaling.cap_push ge (Φ.cap z (dom h)), fun z h => (l _).trans_le (len_le Φ (dom h)), int, mean,
      fun z hz => G.sum_obey_le M hΔ le inf_le_right (by
        rw [hg.rk_eq]
        refine h'.trans_eq (sum_congr rfl fun t _ => ?_)
        rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, ← keep, rk_sp₂, ← hg.rk_eq (K' ⊓ _), hg.inf, fix _ (M.left_fil _), fix _ (M.left_fil _),
          GaussianFoundations.excess_eq_rank_sub_rank_inf₂, rk_sp₂]) (by
        simpa using G.sum_obey M s' H0 low le_rfl d (G.cross_one M x Δ) (e := 𝒲.move e) hg fix
          (fun y u => by rw [right, 𝒲.move_eq, Scaling.step_push ge, 𝒲.coe_mapM]) z hz)⟩
    (by
      have := (G.sum_gap M (M.grade x Δ) (M.sp x Δ K ⊓ M.sp x Δ (g K'))).1.trans (G.sum_whole M x hΔ le _)
      rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, rk_sp₂] at near
      linarith [s.rank])
    (G.poles_good M x good le_rfl (G.hP_le.trans G.a_le) hΔ) big
  refine ⟨z, m, fun γ lift => ?_⟩
  have := Φ.le z γ (dom (big.sub m)) lift
  exact h _ _ this ((add_le_add (l _).le (dm ..)).trans this)

end Grid

variable (X k p) in
theorem exists_large (hη : 0 < η) {U : Set X.Γ} (hU : U ∈ 𝓝 1) : ∃ ε ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ {N} (S : Stage X k p N),
    ∀ s > 0, ∃ V, Large S ε (Real.log s) (min η 1) V ∧
      ∀ z ∈ V, ∃ ν ∈ Set.Icc 1 (1 + η), Real.exp z.t = ν * s ∧ ∃ γ ∈ U, S.Lifts z.g γ := by
  obtain ⟨v, v0, h⟩ := exists_share (X := X) (k := k) (p := p) hU
  have P : 0 < logPrime p := by linarith [half_le p]
  set l := min (Real.log (1 + η)) (logPrime p)
  have l0 : 0 < l := lt_min (Real.log_pos (by linarith)) P
  refine ⟨min (min η 1 * (l * v) / (40 * logPrime p)) (1 / 2), ⟨by positivity, min_le_right ..⟩, fun S s s0 => ?_⟩
  obtain ⟨V, m, le, lift⟩ := h S
  refine ⟨{z | z.t ∈ Set.Ico (Real.log s) (Real.log s + l) ∧ z.g ∈ V}, ⟨min_le_right ..,
    (Z.measurable_t measurableSet_Ico).inter (Z.measurable_g m),
    fun z h => ⟨h.1.1, h.1.2.trans_le (by gcongr; exact min_le_right ..)⟩, ?_⟩, fun z h =>
    ⟨Real.exp (z.t - Real.log s), ⟨Real.one_le_exp (sub_nonneg.2 h.1.1), (Real.le_log_iff_exp_le (by linarith)).1
      (le_trans (b := l) (by linarith [h.1.2]) (min_le_left ..))⟩, by rw [Real.exp_sub, Real.exp_log s0]; field_simp, lift _ h.2⟩⟩
  rw [Measure.real, kappa_prod, ENNReal.toReal_mul, Real.volume_Ico, add_sub_cancel_left, ENNReal.toReal_ofReal l0.le]
  refine le_trans (b := min η 1 * (l * v)) ?_ (by gcongr; exact le)
  linarith [(le_div_iff₀ (by positivity)).1 (min_le_left (min η 1 * (l * v) / (40 * logPrime p)) (1 / 2))]

variable (X k) in
theorem exists_grid (cells : HasCells X.G) (K₁ J : ℕ) : ∃ K₂ : ℕ, ∀ p, ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ᶠ R : ℝ in atTop,
    ∀ {N} (S : Stage X k p N) (ξ), ∃ G : Grid S ε (R ^ K₁)⁻¹ (R ^ (K₁ + 2))⁻¹ ξ,
      G.h₂ = R ^ J * G.h ∧ (R ^ K₂)⁻¹ ≤ G.h ∧ G.h₂ ≤ (R ^ 2)⁻¹ ∧
      ∀ i j, i ≠ j → Disjoint (S.L.thick (R ^ (K₁ + 3))⁻¹ (G.A i)) (S.L.thick (R ^ (K₁ + 3))⁻¹ (G.A j)) := by
  obtain ⟨d, cells⟩ := cells
  obtain ⟨e, he⟩ : ∃ e, e = (K₁ + 3) * d + J + 1 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (e + K₁) * (k + 1) + K₁ * (k + 1) := ⟨_, rfl⟩
  refine ⟨T + 2 + J + 1, fun p ε ⟨ε0, ε1⟩ => ?_⟩
  obtain ⟨c, ⟨c0, -⟩, cells⟩ := cells ε ε0 (logPrime p)
  have P := half_le p
  have P0 : 0 < logPrime p := by linarith
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop c⁻¹, eventually_ge_atTop (4 / ε),
    eventually_ge_atTop (12 * logPrime p)] with R R1 Rc Rε RP N S ξ
  have R0 : 0 < R := by linarith
  have inv {a b : ℕ} (h : a ≤ b) : (R ^ b)⁻¹ ≤ (R ^ a)⁻¹ := by gcongr
  have unit (a : ℕ) : (R ^ a)⁻¹ ∈ Set.Ioc 0 1 := ⟨by positivity, by simpa using inv a.zero_le⟩
  obtain ⟨n, A, count, -, hA, dj, most⟩ := cells S.L (kappa S.L.G) (.Ico ξ (ξ + logPrime p)) ξ _ measurableSet_Ico
    Set.Ico_subset_Icc_self ((kappa_period S ξ).trans_ne (by simp)) (unit (K₁ + 2))
  have rc : (R ^ (K₁ + 3))⁻¹ ≤ c * (R ^ (K₁ + 2))⁻¹ := by
    rw [pow_succ', mul_inv]; gcongr; exact inv_le_of_inv_le₀ c0 Rc
  replace dj (i j h) := (dj i j h).mono (thick_mono S rc _) (thick_mono S rc _)
  set B := R ^ (T + 2 + J)
  have B1 : R ≤ B := le_self_pow₀ R1 (by omega)
  obtain ⟨m, lo, hi⟩ : ∃ m : ℕ, 2 * B ≤ m ∧ m ≤ 3 * B :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)⟩
  have m0 : (0 : ℝ) < m := by linarith
  have e1 : 0 < 1 - ε := by linarith
  obtain ⟨h, hh⟩ : ∃ h, h = (1 - ε) ^ 2 / (m * logPrime p) := ⟨_, rfl⟩
  have h0 : 0 < h := by rw [hh]; positivity
  have mh : m * h * logPrime p = (1 - ε) ^ 2 := by rw [hh]; field_simp
  have mh2 : m * h ≤ 2 := by nlinarith [mul_pos m0 h0]
  have thin : R ^ J * h ≤ (R ^ (T + 2))⁻¹ := by
    rw [← one_div, le_div_iff₀' (by positivity), ← mul_assoc, ← pow_add]
    change B * h ≤ 1
    nlinarith
  rw [div_le_iff₀ ε0] at Rε
  have self (i) : A i ⊆ S.L.thick (R ^ (K₁ + 3))⁻¹ (A i) := fun z h => ⟨z, h, by simp [CompositumGroupData.Near, R0]⟩
  refine ⟨{
    m, n, h, A, ε0, ε1, h0, a := (1 - ε) / m, h₂ := R ^ J * h, η := (R ^ e)⁻¹, a0 := by positivity
    a_le := (div_le_iff₀ m0).2 (by nlinarith), ma := by field_simp, hP := by rw [hh]; field_simp
    h_le := le_mul_of_one_le_left h0.le (one_le_pow₀ R1), r_le := inv (by omega), hη := unit e
    thin := (thin.trans (inv (a := T) (by omega))).trans_eq (by rw [hT]; ring), error := ?_
    measurable := fun i => (hA i).1, pos := fun i => (hA i).2.1, sub := fun i z h => ((hA i).2.2 z h).1
    small := fun i z h y k => ⟨z, rfl, ((hA i).2.2 z h).2 y k⟩, disjoint := fun i j h => (dj i j h).mono (self i) (self j)
    most := most.trans_eq (congrArg _ (real_period S ξ)) }, rfl, ?_, thin.trans (inv (by omega)), dj⟩
  · have u : 0 ≤ S.L.unit := measureReal_nonneg
    have : n * S.L.unit * (R ^ (K₁ + 3))⁻¹ ^ d ≤ 1 := le_trans (by gcongr) count
    calc _ = m * h * (n * S.L.unit * (R ^ (K₁ + 3))⁻¹ ^ d) / R := by
          rw [he, pow_succ, pow_add _ _ J, pow_mul, inv_pow]; field_simp
      _ ≤ 2 * 1 / R := by gcongr
      _ ≤ _ := (div_le_iff₀ R0).2 (by linarith)
  · rw [pow_succ, inv_le_iff_one_le_mul₀ (by positivity)]
    change 1 ≤ h * (B * R)
    have : m * h * (12 * logPrime p) ≤ 3 * B * h * R := by gcongr
    nlinarith

end ShtukaTheory.Positive.Cover.Restrict
