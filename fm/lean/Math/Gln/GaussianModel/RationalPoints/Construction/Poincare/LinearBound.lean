import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.LimitFiltrationRules
import Gln.GaussianModel.RationalPoints.Construction.Poincare.DiagonalSlopes
import Gln.GaussianModel.RationalPoints.Construction.Poincare.EventDensity

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Zeros MeasureTheory Filter Topology Herm
open scoped ComplexOrder

def FlatSheaf.Values.sec {Z : Flow} {S : Spectrum Z} {k ι U : Type} [Field k] [Finite ι] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] {K : Lin} [Ranked K]
    [Module k K.M] [Linear k K] {W : FlatSheaf k U K} {N : Submodule ℝ S.N} [IsProbeSpace N] (G : W.Values N) (a : ℝ) (Y : K.Sub ι) : G.lin.Sub ι :=
  G.Φ Y ⊓ (G.T a).pow ι

namespace Poincare
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] [Ground k] [Uncountable k] {ι κ E Ω : Type} [Finite ι] [Finite κ] [MeasurableSpace Ω]
  [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]
  {W : FlatSheaf k (Fin 2 → E) K} {e : S.N} (P : Pair W e Ω) {B B' : Set Ω} {H : ℕ+} {s : Fin 2 → ℝ} {N : Herm Four} {i : Fin 2} {a c t A : ℝ} {d : Four → ℤ}

def Fits (s : Fin 2 → ℝ) (H : ℕ+) (d : Four → ℤ) (c : ℝ) : Prop := ∀ i, ∑ j, |(d (i, j) : ℝ)| * s j ≤ H ^ 2 * c

theorem Fits.neg (h : Fits s H d c) : Fits s H (-d) c := by simpa [Fits] using h
theorem Fits.mono (h : Fits s H d c) (l : c ≤ t) : Fits s H d t := fun i => (h i).trans (by gcongr)

theorem eventually_fits (s H d) : ∀ᶠ c in atTop, Fits s H d c :=
  eventually_all.2 fun _ => (tendsto_id.const_mul_atTop (by positivity)).eventually_ge_atTop _

namespace Pair

structure Bounded (B : Set Ω) (s : Fin 2 → ℝ) : Prop where
  event : MeasurableSet B
  le : ∀ᵐ ω ∂P.Λ.law, ω ∈ B → ∀ j, P.η j ω ≤ s j

section
omit [Uncountable k]

theorem posSemidef : ∀ᵐ ω ∂P.Λ.law, (P.gram ω).PosSemidef := ae_of_ae_map P.measurable.aemeasurable P.labelled.posSemidef
theorem nonneg : ∀ᵐ ω ∂P.Λ.law, ∀ j, 0 ≤ P.η j ω := P.posSemidef.mono fun _ h _ => h.diag_nonneg.1
@[fun_prop] theorem measurable_η (j) : Measurable (P.η j) := by simpa [η] using! P.measurable_height (Pi.single j 1)

variable {P}

theorem Bounded.mono (h : P.Bounded B' s) (b : MeasurableSet B) (l : B ⊆ B') : P.Bounded B s := ⟨b, h.le.mono fun _ h m => h (l m)⟩

theorem Bounded.exists_compact (h : P.Bounded B s) : ∃ C : Set Gram, IsCompact C ∧ ∀ᵐ ω ∂P.Λ.law, ω ∈ B → P.gram ω ∈ C := by
  refine ⟨_, (isCompact_closedBall (0 : ℂ) (s 0 + s 1)).matrix, ?_⟩
  filter_upwards [h.le, P.posSemidef, P.nonneg] with ω l p z m i j
  have b j : P.η j ω ≤ s 0 + s 1 := by fin_cases j <;> simp <;> linarith [l m 0, l m 1, z 0, z 1]
  have q := (p.submatrix ![i, j]).det_nonneg.1
  rw [Matrix.det_fin_two] at q
  simp [← p.1.apply j i, ← (p.diag_nonneg (i := i)).2] at q
  rw [mem_closedBall_zero_iff]
  refine le_of_sq_le_sq ?_ ((z i).trans (b i))
  rw [Complex.sq_norm, Complex.normSq_apply, sq]; exact q.trans (mul_le_mul (b i) (b j) (z j) ((z i).trans (b i)))

theorem Bounded.integrable {V : Type} [NormedAddCommGroup V] (h : P.Bounded B s) (f : Gram → V) (c : Continuous f := by fun_prop) :
    IntegrableOn (fun ω => f (P.gram ω)) B P.Λ.law := by
  obtain ⟨C, k, m⟩ := h.exists_compact
  obtain ⟨r, l⟩ := k.exists_bound_of_continuousOn c.continuousOn
  have : SecondCountableTopology Gram := inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  exact (integrable_const r).mono' (c.stronglyMeasurable.comp_measurable P.measurable).aestronglyMeasurable
    ((ae_restrict_iff' h.event).2 (m.mono fun _ h x => l _ (h x)))

theorem Bounded.abs_slope_le (h : P.Bounded B s) (f : Fits s H d c) (i) : ∀ᵐ ω ∂P.Λ.law.restrict B, |slope i (P.gram ω) (diag d) / H ^ 2| ≤ c := by
  rw [ae_restrict_iff' h.event]
  filter_upwards [h.le, P.nonneg] with ω l z m
  rw [abs_div, abs_sq, div_le_iff₀' (by positivity), slope_diag]
  refine (Finset.abs_sum_le_sum_abs ..).trans (le_trans (Finset.sum_le_sum fun j _ => ?_) (f i))
  rw [abs_mul]; gcongr; exact (abs_of_nonneg (z j)).trans_le (l m j)

end

variable (F : (Four → M k) → Submodule k (ι → k))

theorem on_le : P.on B H F ≤ (P.Λ B).pow ι := inf_le_right

omit [Uncountable k] in
theorem disjoint_pow (b : MeasurableSet B) (d : Disjoint B B') : Disjoint ((P.Λ B).pow ι) ((P.Λ B').pow ι) :=
  (P.Λ.isCompl_pow b).disjoint.mono_right (P.pow_mono b.compl d.subset_compl_left)

theorem on_union (b : MeasurableSet B) (b' : MeasurableSet B') (d : Disjoint B B') : P.on (B ∪ B') H F = P.on B H F ⊔ P.on B' H F := by
  refine (eq_of_le_of_rk_le (sup_le ?_ ?_) ?_).symm
  · exact inf_le_inf_left _ (P.pow_mono (b.union b') (by simp))
  · exact inf_le_inf_left _ (P.pow_mono (b.union b') (by simp))
  have r {B} (b : MeasurableSet B) : rk (P.on B H F) = rk (P.z.div H F) * P.Λ.law.real B := P.Λ.rk_eq b ▸ ((P.invariant B).preserves H).rk_eq F
  have := rk_sup_add_inf (P.on B H F) (P.on B' H F)
  rw [((P.disjoint_pow b d).mono (P.on_le F) (P.on_le F)).eq_bot, r b, r b', rk_bot] at this
  rw [r (b.union b'), measureReal_union d b']; linarith

def wide (B : Set Ω) (H : ℕ+) (F : (Four → M k) → Submodule k (ι → k)) : K.Sub ι := P.on B H F ⊔ (P.Λ Bᶜ).pow ι

theorem fin_wide (x) : W.Fin x (P.wide B H F) := Class.sup _ (P.fin_on ..) (W.fin_of_neutral (P.neutral ..))

theorem subquotient_wide_bot_top (x) (V : QuotientVectorBundle (Four → M k)) : W.IsBundleQuotientAlong x (P.wide B H V.bot) (P.wide B H V.top) :=
  ⟨P.fin_wide .., P.fin_wide .., sup_le_sup_right ((P.exact B H x).subquotient_pullback_vectorBundle V).le _⟩

theorem wide_union (b : MeasurableSet B) (b' : MeasurableSet B') (d : Disjoint B B') : P.wide (B ∪ B') H F = P.wide B H F ⊓ P.wide B' H F := by
  have l := (P.on_le (H := H) F).trans (P.pow_mono b'.compl d.subset_compl_right)
  have l' := (P.on_le (H := H) F).trans (P.pow_mono b.compl d.subset_compl_left)
  rw [wide, wide, wide, sup_inf_assoc_of_le _ (le_sup_of_le_right l), inf_comm, sup_inf_assoc_of_le _ l', P.on_union F b b' d, sup_assoc, Set.compl_union,
    P.Λ.inter b.compl b'.compl]
  congr 2; ext; simp [forall_and, and_comm]

theorem on_inf_wide (b : MeasurableSet B) (V : QuotientVectorBundle (Four → M k)) : P.on B H V.top ⊓ P.wide B H V.bot = P.on B H V.bot := by
  rw [inf_comm, wide, sup_inf_assoc_of_le _ ((P.exact B H 0).subquotient_pullback_vectorBundle V).le, ((P.Λ.isCompl_pow b).disjoint.mono_left (P.on_le _)).symm.eq_bot, sup_bot_eq]

theorem rk_wide (b : MeasurableSet B) (V : QuotientVectorBundle (Four → M k)) : rk (P.wide B H V.top) - rk (P.wide B H V.bot) = Vect.rank V.cls * P.Λ.law.real B := by
  have r (F : _ → Submodule k (V.ι → k)) := rk_sup_add_inf (P.on B H F) ((P.Λ Bᶜ).pow _)
  have z (F : _ → Submodule k (V.ι → k)) := ((P.Λ.isCompl_pow b).disjoint.mono_left (P.on_le (H := H) F)).eq_bot
  simp only [z] at r
  unfold wide; linarith [r V.top, r V.bot, P.rk_on (H := H) b V]

theorem h0_wide (b : MeasurableSet B) (V : QuotientVectorBundle (Four → M k)) (x t) :
    W.h0 x (P.wide B H V.bot) (P.wide B H V.top) t = W.h0 x (P.on B H V.bot) (P.on B H V.top) t := by
  classical
  have r (F : _ → Submodule k (V.ι → k)) : W.ht x (P.wide B H F) = _ :=
    W.ht_direct_sum (P.neutral ..) (P.neutral ..) (P.Λ.isCompl_pow b).disjoint (P.fin_on ..) (W.fin_of_neutral (P.neutral ..)) (P.on_le F) le_rfl
  refine (W.h0_eq_of_bijective (f := (1 : Matrix _ _ k)) ((P.exact B H x).subquotient_pullback_vectorBundle V) (P.subquotient_wide_bot_top x V) ?_ (by rw [scalarComap_one, P.on_inf_wide b]) (by simp [r]) t).1.symm
  rw [scalarMap_one, wide, ← sup_assoc, sup_eq_left.2 ((P.exact B H x).subquotient_pullback_vectorBundle V).le, wide]

variable {P F} {V : QuotientVectorBundle (Four → M k)} {n : ℕ}

theorem Predicts.near (h : P.Predicts i H N) (e : V.cls = n * Vect.L k N) (m) (p : 0 < c) : ∃ U ∈ 𝓝 m, ∀ B, MeasurableSet B → B ⊆ P.gram ⁻¹' U →
    W.h0 (P.axis i) (P.wide B H V.bot) (P.wide B H V.top) (-(slope i m N / H ^ 2 + c)) ≤ 0 := by
  obtain ⟨U, o, mem, h⟩ := h m _ (lt_add_of_pos_right _ p)
  refine ⟨U, o.mem_nhds mem, fun B b l => ?_⟩
  rw [P.h0_wide b, ← (P.exact ..).pullbackH0_class, e, (FlatSheaf.Exact.sec_natCast_mul ..).1]
  exact mul_nonpos_of_nonneg_of_nonpos n.cast_nonneg (h.mono (P.measurable o.measurableSet) l)

theorem Bounded.h0_le_of_local (h : P.Bounded B s) {U : Type} [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] {K' : Lin} [Ranked K'] [Module k K'.M] [Linear k K']
    {W' : FlatSheaf k U K'} {x : U} (Θ : K.Sub V.ι → K'.Sub V.ι) (inf : ∀ X Y, Θ (X ⊓ Y) = Θ X ⊓ Θ Y) (fin : ∀ Y, (∀ x, W.Fin x Y) → W'.Fin x (Θ Y))
    (f : ℝ → Gram → ℝ) (cont : Continuous f.uncurry) (loc : ∀ δ > 0, ∀ m, ∃ U ∈ 𝓝 m, ∀ A, MeasurableSet A → A ⊆ B → A ⊆ P.gram ⁻¹' U →
      W'.h0 x (Θ (P.wide A H V.bot)) (Θ (P.wide A H V.top)) t ≤ f δ m * P.Λ.law.real A) :
    W'.h0 x (Θ (P.on B H V.bot)) (Θ (P.on B H V.top)) t ≤ ∫ ω in B, f 0 (P.gram ω) ∂P.Λ.law := by
  obtain ⟨C, c, mem⟩ := h.exists_compact
  have q A : W'.IsBundleQuotientAlong x (Θ (P.wide A H V.bot)) (Θ (P.wide A H V.top)) :=
    ⟨fin _ (P.fin_wide _), fin _ (P.fin_wide _), Monotone.of_map_inf inf (P.subquotient_wide_bot_top 0 V).le⟩
  refine le_trans ?_ (le_integral_of_local (F := fun A => W'.h0 x (Θ (P.wide A H V.bot)) (Θ (P.wide A H V.top)) t) P.measurable h.event c mem
    (h.integrable (f 0) (cont.uncurry_left 0)) (fun A A' a a' d => ?_) (fun A a z => ?_) fun ε p m => ?_)
  · convert W'.h0_inf_le (q B) (fin _ (P.fin_on B H · V.top)) t <;> rw [← inf, inf_comm]
    exacts [by rw [P.on_inf_wide h.event], by rw [wide, inf_sup_self]]
  · simpa only [P.wide_union _ a a' d, inf] using W'.h0_inf_inf_le (q A) (q A') t
  · rw [eq_of_le_of_rk_le (P.subquotient_wide_bot_top 0 V).le (sub_nonpos.1 (by simp [P.rk_wide a, Measure.real, z])), W'.h0_self (q A).2]
  · obtain ⟨δ, l, pos⟩ := ((((cont.uncurry_right m).tendsto 0).eventually_lt_const (lt_add_of_pos_right _ p)).and_frequently (frequently_gt_nhds 0)).exists
    obtain ⟨U, u, le⟩ := loc δ pos m
    refine ⟨_, inter_mem u ((((cont.uncurry_left 0).tendsto m).add_const ε).eventually_const_le l), fun A a s k => (le A a s fun _ x => (k x).1).trans ?_⟩
    exact setIntegral_ge_of_const_le_real a (measure_ne_top _ _) (fun _ x => (k x).2) ((h.mono a s).integrable (f 0 · + ε) ((cont.uncurry_left 0).add_const ε))

theorem Predicts.h0_le (p : P.Predicts i H N) (h : P.Bounded B s) (e : V.cls = n * Vect.L k N) (t) :
    W.h0 (P.axis i) (P.on B H V.bot) (P.on B H V.top) t ≤ n * ∫ ω in B, max (slope i (P.gram ω) N / H ^ 2 + t) 0 ∂P.Λ.law := by
  refine (h.h0_le_of_local id (fun _ _ => rfl) (fun _ h => h _) (fun δ m => n * max (slope i m N / H ^ 2 + δ + t) 0) (by fun_prop) fun δ pos m => ?_).trans
    (by simp [integral_const_mul])
  obtain ⟨U, u, l⟩ := p.near e m pos
  exact ⟨U, u, fun A a _ s => (W.h0_le_mul_rk (P.subquotient_wide_bot_top ..) (l A a s) t).trans_eq (by simp [P.rk_wide a, e]; ring)⟩

theorem Bounded.h0_sec_le (h : P.Bounded B s) (p : ∀ i, P.Predicts i H N) (e : V.cls = n * Vect.L k N) (G : W.Untwisted (P.axis 0) P.N A)
    (cap : W.Capped (P.axis 0) (A - a) (P.on B H V.top)) (le : a ≤ A) (t) :
    A * G.sheaf.h0 (P.axis 1, 0) (G.sec a (P.on B H V.bot)) (G.sec a (P.on B H V.top)) t ≤
      n * ∫ ω in B, max (slope 1 (P.gram ω) N / H ^ 2 + t) 0 * max (slope 0 (P.gram ω) N / H ^ 2 + a) 0 ∂P.Λ.law := by
  have pos := G.pos
  have fT : G.sheaf.Fin (P.axis 1, 0) ((G.T a).pow V.ι) := Class.pow _ (G.fin_T ..)
  rw [← le_inv_mul_iff₀ pos]
  refine (h.h0_le_of_local (G.sec a) (fun _ _ => by simp only [FlatSheaf.Values.sec, Hom.map_inf]; exact inf_inf_distrib_right ..)
    (fun _ h => Class.inf _ (G.fin_Φ _ (h _)) fT) (fun δ m => A⁻¹ * (n * (max (slope 1 m N / H ^ 2 + δ + t) 0 * max (slope 0 m N / H ^ 2 + δ + a) 0)))
    (by fun_prop) fun δ d m => ?_).trans (by simp [integral_const_mul])
  choose U u l using fun i => (p i).near e m d
  refine ⟨_, inter_mem (u 0) (u 1), fun R r s k => ?_⟩
  have q := G.subquotient_Phi 0 (P.subquotient_wide_bot_top (B := R) (H := H) (P.axis 1) V)
  have q' := P.subquotient_wide_bot_top (B := R) (H := H) (P.axis 0) V
  have z := (G.sheaf.h0_inf_le q fT _).trans ((congrFun (G.h0_Φ 0 (P.fin_wide ..) (P.fin_wide ..) q'.le) _).trans_le (l 1 R r fun _ x => (k x).2))
  refine (G.sheaf.h0_le_mul_rk ⟨Class.inf _ q.1 fT, Class.inf _ q.2 fT, inf_le_inf_right _ q.le⟩ z t).trans ?_
  have top : W.h0 (P.axis 0) (P.wide R H V.top) ⊤ (a - A) = 0 := by
    have w := P.h0_wide (H := H) r (.quot V.top_bundle) (P.axis 0) (a - A)
    have := W.h0_inf_le (W.isBundleQuotientAlong_top cap.fin) (W.fin_of_neutral (P.neutral R _)) (a - A)
    rw [cap.eq (by simp), P.on_inf h.event s, top_inf_eq] at this
    rw [wide.eq_1 P R H fun _ => ⊤, on_top, (P.Λ.isCompl_pow r).sup_eq_top] at w
    exact (w.trans_le this).antisymm (W.h0_nonneg (W.isBundleQuotientAlong_top q'.2) _)
  have rank : A * (rk (G.Φ (P.wide R H V.top) ⊓ (G.T a).pow _) - rk (G.Φ (P.wide R H V.bot) ⊓ (G.T a).pow _)) ≤
      max (slope 0 m N / H ^ 2 + δ + a) 0 * (n * P.Λ.law.real R) := by
    have := W.h0_le_mul_rk q' (l 0 R r fun _ x => (k x).1) a
    simp only [P.rk_wide r, e, map_mul, map_natCast, Vect.rank_L, mul_one, Nat.cast_id] at this
    grw [← G.Ψ_eq q'.2 le top, ← le_inf (G.Ψ_le_Φ (Y := P.wide R H V.bot)) (G.Ψ_le_T (a := a)), mul_sub, G.rk_Ψ q'.1 le, G.rk_Ψ q'.2 le]
    linarith [W.h0_subadd (W.isBundleQuotientAlong_bot q'.1) q' a]
  grw [(le_inv_mul_iff₀ pos).2 rank]; apply le_of_eq; ring

variable [Complete K]

theorem Bounded.below (h : P.Bounded B s) (f : Fits s H d c) (i) : P.Below i B H (diag d) c := by
  rw [Below]; generalize e : Vect.L k (diag d) = w
  induction w with | cls V =>
  refine ((P.predicts_diag i H d).h0_le h (n := 1) (by simp [e]) _).trans ?_
  rw [integral_eq_zero_of_ae ((h.abs_slope_le f i).mono fun _ l => by simpa using le_of_abs_le l), mul_zero]

theorem Bounded.capped (h : P.Bounded B s) (f : Fits s H d c) (p : 0 ≤ c) (b : Subbundle F) {w}
    (x : Vect.Exact (QuotientVectorBundle.quot b).cls (n * Vect.L k (diag d)) w) (i) : W.Capped (P.axis i) c (P.on B H F) :=
  .of_le (P.fin_on ..) (P.neutral B _) (P.on_le F) p (by simpa [FlatSheaf.Exact.pullbackH0_class] using FlatSheaf.Exact.pullbackH0_nonpos _ x (h.below f i))

theorem Bounded.h1_eq (h : P.Bounded B s) (f : Fits s H d c) (b : Subbundle F) (cov : Covered F (diag d)) (i) : W.h1 (P.axis i) ⊥ (P.on B H F) c = 0 := by
  obtain ⟨_, _, C, g, n, b', e, m⟩ := cov
  rw [Vect.of_eq b', ← map_neg] at e
  have q := W.isBundleQuotientAlong_bot (P.fin_on B H (P.axis i) C)
  have h₁ := (P.predicts_diag i H _).h0_le h e c
  have h₂ := P.deg_axis h.event e H i
  have h₃ := P.rk_on (H := H) h.event (.sub b')
  have h₄ := W.h1_scalarMap_le g q c
  rw [integral_congr_ae ((h.abs_slope_le f.neg i).mono fun _ l => max_eq_left (by linarith [neg_le_of_abs_le l])),
    integral_add (h.integrable fun m => slope i m (diag (-d)) / H ^ 2) (integrable_const _), setIntegral_const, smul_eq_mul] at h₁
  rw [scalarMap_bot, ← LPoint.image _ g b' b m] at h₄
  simp only [LPoint.bot, e, map_mul, map_natCast, Vect.rank_L, mul_one, Nat.cast_id] at h₁ h₂ h₃
  linarith [h₃ ▸ W.h0_sub_h1 q c, W.h1_nonneg (W.isBundleQuotientAlong_bot (P.fin_on B H (P.axis i) F)) c]

theorem _root_.GaussianFoundations.Points.Herm.nsmul_one_eq {σ : Type} (m : ℕ) : (m • 1 : Herm σ) = diag fun _ => m := by classical exact ext' (by simp)

theorem Bounded.eventually (h : P.Bounded B s) (b : Subbundle F) (H) : ∀ᶠ c in atTop, W.h1 (P.axis 0) ⊥ (P.on B H F) c = 0 ∧ W.Capped (P.axis 0) c (P.on B H F) := by
  obtain ⟨m, cov⟩ := b.exists_covered
  obtain ⟨n, m', w, x⟩ := Vect.exists_into_diag (QuotientVectorBundle.quot b).cls
  rw [nsmul_one_eq] at cov x
  filter_upwards [eventually_fits s H fun _ => m, eventually_fits s H fun _ => m', eventually_ge_atTop 0] with c f f' p
  exact ⟨h.h1_eq f b cov 0, h.capped f' p b x 0⟩

end Pair
end Poincare
end GaussianFoundations.Points.Construction
