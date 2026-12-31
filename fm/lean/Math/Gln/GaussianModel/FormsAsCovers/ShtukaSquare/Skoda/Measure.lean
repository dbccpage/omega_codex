import Gln.GaussianModel.AllRanks.ModeratePlaces.MeanPolesToPlaces

noncomputable section
namespace FormsAsCovers.Blur.Skoda
open GaussianFoundations.Laurent QuaternionForms Grand.Place Set Filter Topology MeasureTheory
open QuaternionForms.Valued.LengthLaw (area toReal_poleAt)
open scoped ENNReal

section
variable {E : Type} [VField E] {a a' c : E} {r r' : ℝ} {k : ℕ}

theorem monotone_rks (a : E) : Monotone (rks · a) := fun _ _ l => by dsimp only; gcongr

def truncatedPoleArea (r : ℝ) (f f' : ℝ → ℝ) : ℝ := max r 0 - f' (max r 0) - f (max (-r) 0)

theorem area_eq_bend_sub_bend (e : a' * a = 1) (r r' : ℝ) : area r r' a = truncatedPoleArea r' (poleTo · a) (poleTo · a') - truncatedPoleArea r (poleTo · a) (poleTo · a') := by
  have int (s t) : IntervalIntegrable (rks · a) volume s t := (monotone_rks a).intervalIntegrable
  have k (r) : truncatedPoleArea r (poleTo · a) (poleTo · a') = ∫ s in (0)..r, rks s a := by
    obtain p | p := le_total 0 r
    · simp only [truncatedPoleArea, max_eq_left p, max_eq_right (neg_nonpos.2 p)]
      rw [poleTo_eq p e, lenTo, ← intervalIntegral.integral_of_le p, intervalIntegral.integral_sub (by simp) (int ..)]; simp [poleTo]
    · simp only [truncatedPoleArea, max_eq_right p, max_eq_left (neg_nonneg.2 p), poleTo]
      rw [← intervalIntegral.integral_of_le (neg_nonneg.2 p), intervalIntegral.integral_comp_neg (rks · a), intervalIntegral.integral_symm]; simp
  rw [k, k, intervalIntegral.integral_interval_sub_left (int ..) (int ..), area]

theorem abs_area_le (r r' : ℝ) (a : E) : |area r r' a| ≤ |r' - r| :=
  (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := r) (b := r') (f := (rks · a)) fun s _ => (abs_of_nonneg (by simp)).trans_le (by simp)).trans_eq (one_mul _)

theorem area_mem (l : r ≤ r') (a : E) : area r r' a ∈ Icc ((r' - r) * rks r a) ((r' - r) * rks r' a) := by
  have int : IntervalIntegrable (rks · a) volume r r' := (monotone_rks a).intervalIntegrable
  constructor
  · simpa [area] using intervalIntegral.integral_mono_on (f := fun _ => rks r a) l (by simp) int fun _ m => monotone_rks a m.1
  · simpa [area] using intervalIntegral.integral_mono_on (g := fun _ => rks r' a) l int (by simp) fun _ m => monotone_rks a m.2

theorem sub_area (h : r ≤ v a) (p : 0 ≤ r') (l : r ≤ r') : r' - area r r' a = lenTo r' a - (pole a).toReal := by
  have f := Valued.LengthLaw.pole_ne_top h
  have k := congrArg ENNReal.toReal (poleAt_add_lenTo p a)
  rw [ENNReal.toReal_add (poleAt_ne_top.2 f) (by simp), ENNReal.toReal_add f (by simp), toReal_poleAt f l, poleAt_eq_zero.2 h] at k
  simp [p] at k; linarith

theorem le_v_of_isPow (p : IsPow a k c) (z : 0 < k) (h : (k * r : ℝ) ≤ v c) : r ≤ v a := le_v_iff_rks.2 fun s l => by
  have n : rks s a ^ k ≤ rks (k * s) c := by
    clear z h
    induction p with
    | zero => simp [rks_one]
    | succ g _ o ih => grw [pow_succ, Nat.cast_succ, add_one_mul, ← mul_le_rks_mul o, ← ih] <;> simp
  rw [rks_eq_zero_of_le h (by gcongr)] at n
  exact eq_zero_of_pow_eq_zero (n.antisymm (pow_nonneg (by simp) _))

theorem len_of_isPow (p : IsPow a k c) (h : r ≤ v a) : len c + k * pole a = pole c + k * len a := by
  induction p with
  | zero => simp
  | @succ k c g p _ ih =>
    have e := len_mul_add_pole c (g • a)
    simp only [len_smul, pole_smul] at e
    refine (ENNReal.add_left_inj (Valued.LengthLaw.pole_ne_top (p.le_v h))).1 ?_
    calc _ = len (c * g • a) + pole c + pole a + k * pole a := by push_cast; ring
      _ = pole (c * g • a) + (len c + k * pole a) + len a := by rw [e]; ring
      _ = _ := by rw [ih]; push_cast; ring

end

abbrev Bar := Icc (-3 : ℝ) 1

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {E : X → Type} [∀ x, VField (E x)] {a : ∀ x, E x} {w : X → Bar}
  (h : LawMeasurable a) (m : Measurable w)
include h m

theorem integrable_test (r r' : ℝ) {Ψ : Bar × ℝ → ℝ} (c : Continuous Ψ) : Integrable (fun x => Ψ (w x, area r r' (a x))) μ := by
  obtain ⟨C, l⟩ := (isCompact_univ.prod (isCompact_Icc (a := -|r' - r|) (b := |r' - r|))).exists_bound_of_continuousOn c.continuousOn
  have k (s : Set ℝ) := (h.uncurry.stronglyMeasurable.integral_prod_right' (ν := volume.restrict s)).measurable
  exact .of_bound (c.measurable.comp (m.prodMk ((k _).sub (k _)))).aestronglyMeasurable C (.of_forall fun x => l _ ⟨trivial, abs_le.1 (abs_area_le ..)⟩)

theorem ae_le_v {φ : Bar → ℝ} (c : Continuous φ) (k : ∀ r r' : ℝ, r ≤ r' → ∫ x, max (φ (w x) - r') 0 * area r r' (a x) ∂μ ≤ 0) : ∀ᵐ x ∂μ, φ (w x) ≤ v (a x) := by
  have z (r r' : ℚ) (l : (r : ℝ) ≤ r') : ∀ᵐ x ∂μ, max (φ (w x) - r') 0 * area r r' (a x) = 0 :=
    have p (x) : 0 ≤ max (φ (w x) - r') 0 * area r r' (a x) := mul_nonneg le_sup_right ((mul_nonneg (sub_nonneg.2 l) (by simp)).trans (area_mem l _).1)
    (integral_eq_zero_iff_of_nonneg p (integrable_test h m r r' (Ψ := fun p => max (φ p.1 - r') 0 * p.2) (by fun_prop))).1 ((k _ _ l).antisymm (integral_nonneg p))
  filter_upwards [ae_all_iff.2 fun r => ae_all_iff.2 fun r' => eventually_imp_distrib_left.2 (z r r')] with x z
  refine le_v_iff_rks.2 fun s l => le_antisymm ?_ (by simp)
  obtain ⟨r, p, l⟩ := exists_rat_btwn l
  obtain ⟨r', q, l⟩ := exists_rat_btwn l
  have e := (mul_eq_zero.1 (z r r' q.le)).resolve_left (by simpa)
  exact (monotone_rks _ p.le).trans (nonpos_of_mul_nonpos_right (e ▸ (area_mem q.le _).1) (sub_pos.2 q))

end

variable {L : Type} [CField L]

theorem poleTo_special {y : Pt (Entire L)} {a : L} {n : ℝ} (f : a ∈ (special y).finite) (p : 0 ≤ n) : poleTo n (special y a) = y.lenTo n (resolvent a) := by
  obtain ⟨γ, e⟩ := resolvent_spec a
  rw [← Pt.lenTo_hom, ← poleTo_eq p (special_resolvent f e), sub_eq_add_neg, poleTo_add_int (by simpa using special_const γ)]

theorem exists_joint {ι : Type} (𝒱 : Filter ι) [𝒱.NeBot] {B : ι → CSubring L} (S : ∀ i, Eigen (B i)) {w : ∀ i, (S i).X → Bar} (mw : ∀ i, Measurable (w i))
    (dense : Fractions fun b => ∀ᶠ i in 𝒱, b ∈ B i) : ∃ μ : Measure (Pt (Entire L) × Bar), IsProbabilityMeasure μ ∧ ∀ b, (∀ᶠ i in 𝒱, b ∈ B i) →
      (∀ l : ℝ, 0 ≤ l → ((∀ᶠ i in 𝒱, ∫⁻ x, pole ((S i).hom x b) ∂(S i).μ ≤ .ofReal l) → height μ.fst b ≤ .ofReal l) ∧
        (IsUnit b → (∀ᶠ i in 𝒱, ∫⁻ x, len ((S i).hom x b) ∂(S i).μ ≤ .ofReal l) → height μ.fst (Ring.inverse b) ≤ .ofReal l)) ∧
      (IsUnit b → (∀ a, ∀ᵐ p ∂μ, a ∈ (special p.1).finite) → ∀ (r r' : ℝ) (Ψ : Bar × ℝ → ℝ), Continuous Ψ →
        (∀ᶠ i in 𝒱, ∫ x, Ψ (w i x, area r r' ((S i).hom x b)) ∂(S i).μ ≤ 0) → ∫ p, Ψ (p.2, area r r' (special p.1 b)) ∂μ ≤ 0) := by
  let 𝒜 : Filter (Σ i, (S i).X) := 𝒱.bind fun i => (ae (S i).μ).map (Sigma.mk i)
  have mem {b} (m : ∀ᶠ i in 𝒱, b ∈ B i) : ∀ᶠ j in 𝒜, b ∈ B j.1 := eventually_bind.2 (m.mono fun i m => eventually_map.2 (.of_forall fun _ => m))
  have rank (b) : ∀ᶠ j in 𝒜, b ∈ B j.1 → ‖(S j.1).hom j.2 b‖ = ‖b‖ := eventually_bind.2 <| .of_forall fun i => eventually_map.2 <|
    eventually_imp_distrib_left.2 fun m : b ∈ B i => by simpa [(S i).hom_apply m] using (S i).rank (.mk b m)
  choose y hy using fun (𝒲 : Ultrafilter (Σ i, (S i).X)) (l : ↑𝒲 ≤ 𝒜) =>
    exists_limit_point 𝒲 (fun j => (S j.1).hom j.2) (fun b => l (rank b)) (dense.mono fun _ m => l (mem m))
  choose ω hω using fun 𝒲 : Ultrafilter (Σ i, (S i).X) => show ∃ ω, Tendsto (fun j : Σ i, (S i).X => w j.1 j.2) 𝒲 (𝓝 ω) from ⟨_, (𝒲.map fun j : Σ i, (S i).X => w j.1 j.2).le_nhds_lim⟩
  obtain ⟨μ, -, prob, h⟩ := Rigid.exists_probability (X := Pt (Entire L) × Bar)
    (C := {f | ∃ F : (Σ i, (S i).X) → ℝ, (∀ᶠ i in 𝒱, Integrable (F ⟨i, ·⟩) (S i).μ ∧ ∫ x, F ⟨i, x⟩ ∂(S i).μ ≤ 0) ∧
      ∀ (𝒲 : Ultrafilter _) l, Tendsto F 𝒲 (𝓝 (f (y 𝒲 l, ω 𝒲)))})
    (fun f ⟨F, i, t⟩ g ⟨G, j, u⟩ a b p q _ => ⟨fun j => a * F j + b * G j, by
      filter_upwards [i, j] with _ i j
      refine ⟨(i.1.const_mul a).add (j.1.const_mul b), ?_⟩
      rw [integral_add (i.1.const_mul a) (j.1.const_mul b), integral_const_mul, integral_const_mul]
      nlinarith [i.2, j.2], fun 𝒲 l => ((t 𝒲 l).const_mul a).add ((u 𝒲 l).const_mul b)⟩)
    ⟨0, by simp, fun _ _ => tendsto_const_nhds⟩ fun f ⟨F, i, t⟩ => by
      have : ∃ᶠ j in 𝒜, F j ≤ 0 := frequently_bind.2 (i.mono fun i k =>
        frequently_map.2 ((frequently_ae_iff.2 (measure_le_integral_pos k.1).ne').mono fun _ l => l.trans k.2)).frequently
      obtain ⟨𝒲, l⟩ := exists_ultrafilter_iff.2 (frequently_iff_neBot.1 this)
      exact ⟨_, le_of_tendsto (t 𝒲 (l.trans inf_le_left)) (le_principal_iff.1 (l.trans inf_le_right))⟩
  have int (n a) : Integrable (fun p : Pt (Entire L) × Bar => p.1.lenTo n a) μ := Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  have up {g : L} {a : ∀ i x, (S i).E x} {l : ℝ} (p : 0 ≤ l)
      (t : ∀ n ≥ 0, ∀ (𝒲 : Ultrafilter _) l, Tendsto (fun j : Σ i, (S i).X => poleTo n (a j.1 j.2)) 𝒲 (𝓝 ((y 𝒲 l).lenTo n (resolvent g))))
      (k : ∀ᶠ i in 𝒱, LawMeasurable (a i) ∧ ∫⁻ x, pole (a i x) ∂(S i).μ ≤ .ofReal l) : height μ.fst g ≤ .ofReal l := by
    refine (lintegral_iSup (by fun_prop) fun _ _ l y => ENNReal.ofReal_le_ofReal (y.lenTo_mono _ (by simpa))).trans_le (iSup_le fun n => ?_)
    rw [Measure.fst, lintegral_map (by fun_prop) measurable_fst, ← ofReal_integral_eq_lintegral_ofReal (int ..) (.of_forall (by simp))]
    have := h ⟨fun p => p.1.lenTo n (resolvent g) - l, by fun_prop⟩ ⟨fun j => poleTo n (a j.1 j.2) - l, k.mono fun i k => by
      have j := k.1.integrable_poleTo n.cast_nonneg (S i).μ
      refine ⟨j.sub (by simp), ?_⟩
      rw [integral_sub j (by simp), integral_const, probReal_univ, one_smul, sub_nonpos, ← ENNReal.ofReal_le_ofReal_iff p,
        ofReal_integral_eq_lintegral_ofReal j (.of_forall fun x => (poleTo_spec n.cast_nonneg _).1)]
      exact (lintegral_mono fun _ => (poleTo_spec n.cast_nonneg _).2.2.1).trans k.2, fun 𝒲 k => (t n (by simp) 𝒲 k).sub_const l⟩
    exact ENNReal.ofReal_le_ofReal (by simpa [integral_sub (int ..)] using this)
  refine ⟨μ, prob, fun b m => ?_⟩
  have t (n) (p : 0 ≤ n) (𝒲 l) := hy 𝒲 l b 1 n (l (mem m)) (by simp) isUnit_one p
  have t' (u : IsUnit b) (n) (p : 0 ≤ n) (𝒲 l) := hy 𝒲 l 1 b n (by simp) (l (mem m)) u p
  simp only [PartialHom.map_one, Ring.inverse_one, mul_one, one_mul] at t t'
  refine ⟨fun l p => ⟨fun k => up (a := fun i x => (S i).hom x b) p t ((m.mono fun i => (S i).lawMeasurable).and k),
    fun u k => up (a := fun i x => Ring.inverse ((S i).hom x b)) p (t' u) ?_⟩, fun u fin r r' Ψ c k => ?_⟩
  · filter_upwards [m, k] with i m k
    refine ⟨((S i).lawMeasurable m).inverse, (lintegral_congr_ae (((S i).rank (.mk b m)).mono fun x r => Valued.LengthLaw.pole_inverse ?_)).trans_le k⟩
    rwa [(S i).hom_apply m, isUnit_iff_rank, r, ← isUnit_iff_rank]
  let A (r) (y : Pt (Entire L)) := truncatedPoleArea r (y.lenTo · (resolvent b)) (y.lenTo · (resolvent (Ring.inverse b)))
  refine (integral_congr_ae ?_).trans_le (h ⟨fun p => Ψ (p.2, A r' p.1 - A r p.1), by simp only [A, truncatedPoleArea]; fun_prop⟩
    ⟨fun j => Ψ (w j.1 j.2, area r r' ((S j.1).hom j.2 b)), (m.mono fun i m => integrable_test ((S i).lawMeasurable m) (mw i) r r' c).and k, fun 𝒲 l => ?_⟩)
  · filter_upwards [fin b, fin (Ring.inverse b)] with p f f'
    rw [area_eq_bend_sub_bend (((special p.1).map_mul f' f).symm.trans (by simp [Ring.inverse_mul_cancel _ u]))]
    simp only [A, truncatedPoleArea, poleTo_special f le_sup_right, poleTo_special f' le_sup_right, ContinuousMap.coe_mk]
  have a (r : ℝ) := ((t' u (max r 0) le_sup_right 𝒲 l).const_sub (max r 0)).sub (t (max (-r) 0) le_sup_right 𝒲 l)
  refine (c.tendsto _).comp ((hω 𝒲).prodMk_nhds (((a r').sub (a r)).congr' ?_))
  filter_upwards [l (mem m), l (rank b)] with j m e
  exact (area_eq_bend_sub_bend (Ring.inverse_mul_cancel _ (isUnit_iff_rank.2 ((e m).trans (isUnit_iff_rank.1 u)))) ..).symm

end FormsAsCovers.Blur.Skoda
