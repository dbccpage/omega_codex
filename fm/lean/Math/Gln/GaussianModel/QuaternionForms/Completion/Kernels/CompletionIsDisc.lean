import Gln.GaussianModel.QuaternionForms.Completion.Kernels.SymmetryBinomial
import Gln.GaussianModel.QuaternionForms.Completion.Kernels.JetEigenvalues
import Gln.GaussianModel.QuaternionForms.Completion.Kernels.ProfileExtension
import Gln.GaussianModel.QuaternionForms.Disc.GreenMeasure.Theorems

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology Global MeasureTheory Cocompact PowerSeries
open GaussianFoundations (Flow)
open scoped ENNReal MvPowerSeries.WithPiTopology

variable {L : Type} [CField L] {Z : Flow} {α : Translations L Z} {o : α.Place} {A : o.Germ} {Γ : Ideals α} {T : SeriesSpace A.F} {P : Profile Z}

namespace Kernels
variable (j : A.Jets Γ T) (n : A.Normal Γ)

def disc : Disc A.S where
  toSeriesSpace := T
  K P := ker Γ T (wide P)
  isKernel _ := isKernel_ker j n _
  len_eq P _ := T.len_eq_of_support A.S (fun _ => isKernel_ker j n _) (fun _ _ l => ker_le_ker j n (by simpa)) (by simp [rk_ker j n])
    (fun P => (ae_translate (isKernel_ker j n (wide P))).mono fun _ ⟨σ, m, e⟩ => ⟨σ, tsupport_wide m, e⟩) P
  anti _ _ l := ker_le_ker j n (by simpa)
  shift_le τ P := (ker_shift τ).trans (ker_le_ker j n (by erw [Profile.comap_shift (incl o.D) τ]; simp))
  adj_le P := (ker_adj j n).trans (T.ideal_mono (ker_le_ker j n (by simp)) ..)
  binomial_le Q h := let ⟨_, _, b, c, f⟩ := exists_fits h
    (ker_binomial j n f).trans (sup_le_sup (T.ideal_mono (ker_le_ker j n (by simp [b])) ..) (T.ideal_mono (ker_le_ker j n (by simp [c])) ..))
  residue := residue A

theorem disc_K (P) : (disc j n).K (P.comap (incl o.D)) = ker Γ T P := (ker_le_ker j n (by simp)).antisymm (ker_le_ker j n (by simp))

theorem entire_mem {K : ConstSubfield A.F} (h : ∀ P, DefinedOver K ((disc j n).K P)) {a : Entire L} (d : a ⫫ T.frames 0) : A.ι a ∈ K := by
  refine K.isClosed.closure_subset (Metric.mem_closure_iff.2 fun ε pos => ?_)
  obtain ⟨P, one, f, m, small⟩ := Γ.values a (ε := ε / 3) (by simpa)
  obtain ⟨β, ⟨l, z⟩, b⟩ := (((Profile.thin_inside (P := P.comap (incl o.D)) (σ := 1) one).and (Profile.thin_ne_zero 1)).and
    ((Profile.tendsto_mass_thin 1).eventually (nhdsWithin_le_nhds (eventually_le_nhds one_pos)))).exists
  obtain ⟨u, p, lies, -, B⟩ := T.exists_complements
  obtain ⟨r, B⟩ := B β.mass ⟨by simp, b⟩
  have far {δ : Type} [MulAction 𝔖 δ] {x : δ} (h : x ⫫ T.frames 0) : x ⫫ u ∧ x ⫫ p β.mass :=
    (apart_prod.1 (lies.of_frame h)).imp_right fun h => (h.symm.apart_apply_dependent (α := fun _ => Const A.F) _).symm
  generalize p β.mass = p at r B far
  replace far {δ : Type} [MulAction 𝔖 δ] {x : δ} (h : x ⫫ T.frames 0) : x ⫫ u * C p ∧ x ⫫ p := by obtain ⟨_, k⟩ := far h; exact ⟨by apart, k⟩
  generalize u * C p = u at B far
  replace B := isBasisMod_ker j n (P := wide β) (by rw [comap_wide]; exact B)
  obtain ⟨q, U, W, lq, e⟩ := small
  obtain ⟨g, fix, fresh⟩ := d.exists_copy (q, U)
  obtain ⟨dq, dU⟩ : g • q ⫫ T.frames 0 ∧ g • U ⫫ T.frames 0 := prod_apart.1 fresh
  have stab {b : Pair A.F} (h : b ⫫ T.frames 0) : T.pair b ∈ (ker Γ T (wide β)).stab :=
    pair_induction (p := (T.pair · ∈ _)) h (fun a h => by
      rw [T.pair_fst h, T.pair_snd h]
      obtain ⟨f, _, _, _, l, e, -⟩ := (isKernel_ker j n (wide β)).exists_division
      exact ⟨stable_ker (T.frames_zero_fst ▸ Frame.apart_fst h), e ▸ (Series.C_apart₁ (apart_prod.1 (l.of_frame h)).1).comm.mem_stab⟩)
      (by simp +contextual [add_mem]) (by simp +contextual [mul_mem])
  have scalar {b : 𝒪 A.F} (h : b ⫫ T.frames 0) : B.matrix (T.pair (ConfigurationRing.var _ 1 b)) () () = 𝒪.ofConst _ p * b := by
    obtain ⟨_, _⟩ := far h
    rw [T.pair_snd h, B.matrix_apply, Apart.comm (a := C b) (Series.C_apart₁ (Apart.symm (by apart))), B.rem_mul, B.rem_basis () ()]; rfl
  have near : ‖((B.matrix (T.actOver (𝒪.ofConst _) (A.y a)) () ()).val - p * A.ι a)‖ ≤ ‖p‖ * (ε / 3) := by
    have zero : B.matrix (T.pair (two A (g • f))) () () = 0 :=
      congrFun (B.rem_eq_zero.2 (RIdeal.mul_mem (ker_le_ker j n (by simpa using l.le) (mem_ker (Γ.smul_mem g m))) _)) ()
    have := congrArg (fun b => ‖(B.matrix (T.pair (two A (g • b))) () () - 𝒪.ofConst _ p * A.y a).val‖) (eq_add_of_sub_eq (eq_add_of_sub_eq e)) |>.le
    have dq' := A.base.apart dq
    have add (x y) : B.matrix (x + y) () () = B.matrix x () () + B.matrix y () () := by rw [B.matrix_add]; rfl
    simp only [smul_add, smul_mul', ← map_smul (Two.x L).hom, ← map_smul (Two.y L).hom, ← map_smul (Two.base L), fix, map_add, map_mul, two_x, two_y,
      add, zero, scalar (A.y.hom.apart d), add_zero, add_sub_cancel_right, T.pair_fst (A.y.hom.apart d)] at this
    rw [← (Two.y L).const, two_y, Var.const, mul_assoc, B.matrix_mul (stab ((two A).apart dU)), B.matrix_mul (stab (NHom.apart _ dq'))] at this
    simp only [Matrix.mul_apply, Fintype.sum_unique, PUnit.default_eq_unit, scalar dq', 𝒪.coe_mul] at this
    refine this.trans ?_
    grw [rank_mul_le_right, rank_mul_le_left, ← lq]
    exact ((far (A.const.toNHom.apart dq)).2.symm.rank_mul.trans (congrArg _ ((A.const.rank_map _).trans (rank_smul g q)))).le
  have mem : (B.matrix (T.actOver (𝒪.ofConst _) (A.y a)) () ()).val ∈ K := by
    obtain ⟨r, k, m⟩ := ((isKernel_ker j n _).definedOver_iff_basis B).1 (h β) (T.act (A.y a) * u)
    rw [map_mul] at m
    exact (B.rem_eq m ()).symm.subst (motive := fun x : 𝒪 A.F => x.val ∈ K) (mul_mem (K.coe_const_mem p) (k ()))
  generalize (B.matrix (T.actOver (𝒪.ofConst _) (A.y a)) () ()).val = M at near mem
  have pp : 0 < ‖p‖ := by simpa [r]
  obtain ⟨x, y, e, dx, dy⟩ : ∃ x y : Fin ⌈‖p‖⁻¹⌉₊ → Const A.F, ∑ i, x i * p * y i = 1 ∧ x ⫫ a ∧ y ⫫ a := by
    obtain ⟨x, y, e⟩ := exists_compression ((inv_le_iff_one_le_mul₀ pp).1 (Nat.le_ceil _))
    obtain ⟨g, f, k⟩ := (far d).2.symm.exists_copy (x, y)
    exact ⟨g • x, g • y, by simpa [Finset.smul_sum, f] using congrArg (g • ·) e, prod_apart.1 k⟩
  refine ⟨∑ i, x i * M * y i, sum_mem fun i _ => mul_mem (mul_mem (by simp) mem) (by simp), ?_⟩
  have : A.ι a = ∑ i, x i * (p * A.ι a) * y i := by
    have c (i) : Commute (A.ι a) (y i) := (((A.ι.toNHom.comp (entire L).incl).apart ((Const.incl _).toNHom.apart (dy.apply i)).symm)).comm
    simpa [Finset.sum_mul, mul_assoc, (c _).eq] using congrArg (Const.incl _ · * A.ι a) e.symm
  rw [this]
  refine (dist_sum_sum_le_of_le _ (d := fun _ => ‖p‖ * (ε / 3)) fun i _ => ?_).trans_lt ?_
  · grw [dist_eq_norm', ← sub_mul, ← mul_sub, rank_mul_le_left, rank_mul_le_right, near]
  · have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (inv_pos.2 pp).le) pp
    rw [add_mul, inv_mul_cancel₀ pp.ne'] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; nlinarith

theorem generated : (disc j n).Generated := fun K h x s ε p => by
  obtain ⟨a, l⟩ := A.dense x (s + 1)
  refine ⟨A.ι a, ?_, by rwa [rks_eq_zero_of_le l (by simp)]⟩
  obtain ⟨γ, c, ρ, m, e⟩ := resolves_entire L a
  obtain ⟨g, d⟩ := exists_apart_copy (.mk ρ m : Entire L) (T.frames 0)
  have := K.inverse_mem (a := A.ι ρ) (by simpa using entire_mem j n h d)
  rw [Valued.Basic.inverse_eq (b := A.ι (a - γ)) (by rw [← map_mul, mul_eq_one_symm e, map_one])] at this
  simpa using add_mem this (K.const_mem (A.mem_consts.2 ⟨γ, c, rfl⟩))

omit j n in
theorem ker_cover {B Q : Profile Z} {s : ℝ} (h : ∀ f ∈ Γ.I P, s ≤ v (A.y.pair A.y f : A.F)) (fits : B.FitsInside P Q) :
    ker Γ T Q ≤ cl (ker Γ T B ⊔ deep s) := ker_le isClosed_cl () fun f m _ => by
  have := Γ.binomial (A := 0) (g := 1) fits m (by simp [Γ.zero]) one_apart.symm (pt A (ConfigurationRing.var _ (0 : Fin 2))) (pt A (ConfigurationRing.var _ 1)) (pt A (ConfigurationRing.var _ 1))
  rw [map_one, mul_one, zero_add] at this
  refine hull_pair isClosed_cl (hull_mono (sup_le ((RIdeal.push_le _).2 fun _ m => ?_) (of_le_pull (hull_pair isClosed_cl) (T.frames 0) fun f m d => ?_)) this)
  · exact (RIdeal.mem_pull _).2 (le_cl (Submodule.mem_sup_left (mem_ker m)))
  rw [← Var.map_pair (x := A.y) (y := A.y) (ConfigurationRing.var A.F (1 : Fin 2)).hom (pt A (ConfigurationRing.var _ 1)) (pt A (ConfigurationRing.var _ 1)), T.pair_snd (NHom.apart _ d)]
  exact le_cl (Submodule.mem_sup_right (mem_deep.2 fun k => by rw [C, MvPowerSeries.coeff_C]; split <;> simp [h f m]))

section
variable {F D : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {S : Scaling F D} (Δ : Disc S)

theorem green_self_lt_top {K : Set D} (s : K ⊆ {1}ᶜ) (c : IsCompact K) : Δ.green (.id F) (.id F) K < ∞ :=
  Δ.green_lt_top c fun σ m e => s m (S.move_injective (x := .id _) (by simp [Point.depth]) (by simpa using e.symm))

theorem le_G {B Q : Profile D} {s : ℝ} (cover : Δ.K Q ≤ cl (Δ.K B ⊔ deep s)) (pos : 0 < B 1) (one : 1 ∉ tsupport Q) :
    .ofReal s ≤ Δ.G Q (.id F) (.id F) := by
  have depth : (Point.id F).depth ≠ 0 := by simp [Point.depth]
  have c : ContinuousAt (Δ.G · (.id F) (.id F)) Q :=
    Profile.continuousAt_lintegral isOpen_compl_singleton (fun _ => green_self_lt_top Δ) (subset_compl_singleton_iff.2 one)
  refine ge_of_tendsto (c.tendsto.comp Q.tendsto_thin_adj_conv) ?_
  filter_upwards [Profile.thin_inside pos, Profile.thin_ne_zero 1] with β l z
  have len := Δ.len_ker (s := s) depth (Profile.zero_le β)
  obtain ⟨N, x⟩ := Δ.exists_X_pow_mem β s
  have null := levelLE_cl (Δ.K B ⊔ deep s) N s
  rw [iSup_unique] at null
  replace null : SLen (Δ.K Q) (Δ.K β ⊔ deep s) ≤ 0 := null ▸ Gauge.mono _ cover
    (sup_le (sup_le (sup_le_sup_right (Δ.anti l.le) _) le_sup_right) (img_le.2 x))
  rw [comp_apply, Δ.G_smul, ← Δ.len_crossing depth depth, ENNReal.ofReal_inv_of_pos (by simpa), ← ENNReal.mul_le_iff_le_inv (by simpa) (by simp), mul_comm]
  simp only [PreDisc.ker_id, PreDisc.K_zero, Profile.mass_zero, sub_zero] at len ⊢
  grw [← len, Gauge.triangle _ ⊤ (Δ.K β ⊔ Δ.K Q), Gauge.sup_le_add, null, SLen.eq_zero (le_sup_left (a := Δ.K β))]; simp

end

theorem len_diagonal (one : 1 ∉ tsupport P) : Len ⊤ (Γ.of P A.y A.y) = (disc j n).G (P.comap (incl o.D)) (.id _) (.id _) := by
  refine le_antisymm (le_of_forall_lt_imp_le_of_dense fun s l => ?_) ?_
  · lift s to NNReal using l.ne_top
    have h : ∀ f ∈ Γ.I P, (s : ℝ) ≤ v (A.y.pair A.y f : A.F) := fun f m => by
      by_contra h
      obtain ⟨τ, m, w⟩ := exists_within_mem (N := Γ.of P A.y A.y) (residue A) (A.surjective_const.forall.2 fun q => RIdeal.mem_stab_iff_le.2 <|
        (RIdeal.push_le _).2 fun f m => Submodule.subset_span ⟨_, Γ.mul_mem (Two.base L q) m, by rw [map_mul, Var.pair_base]; rfl⟩)
        (RIdeal.mem_push _ m) h
      exact l.not_ge ((Gauge.anti_right _ (img_le.2 m)).trans (by simpa using w.len_le))
    have e (Q : Profile Z) : ∫⁻ σ, .ofReal (Q σ) ∂((disc j n).green (.id _) (.id _)).map (↑) = (disc j n).G (Q.comap (incl o.D)) (.id _) (.id _) :=
      lintegral_map (by fun_prop) measurable_subtype_coe
    have sub := subset_compl_singleton_iff.2 one
    rw [← e]
    refine isClosed_Ici.mem_of_frequently_of_tendsto ((P.frequently_outside.and_eventually (Profile.eventually_subset isOpen_compl_singleton sub)).mono
      fun Q k => ?_) (Profile.continuousAt_lintegral isOpen_compl_singleton (fun K s c => ?_) sub)
    · obtain ⟨B, pos, fits⟩ := ((Profile.frequently_thin_pos 1).and_eventually k.1.thin_left).exists
      rw [mem_Ici, e, ← ENNReal.ofReal_coe_nnreal]
      exact le_G (disc j n) (B := B.comap (incl o.D)) (Q := Q.comap (incl o.D)) (by rw [disc_K, disc_K]; exact ker_cover h fits) pos
        fun m => k.2 (Profile.tsupport_comap _ m) rfl
    · rw [Measure.map_apply measurable_subtype_coe c.measurableSet]
      exact green_self_lt_top _ (subset_compl_singleton_iff.2 fun m => s m rfl) ((incl o.D).isCompact_preimage c)
  · refine le_of_forall_lt_imp_le_of_dense fun s l => ?_
    lift s to NNReal using l.ne_top
    rw [← ENNReal.ofReal_coe_nnreal, ← Levels.Len_top_self (E := A.F)]
    refine Gauge.anti_right _ ((RIdeal.push_le _).2 fun f m => mem_mulϖ_top.2 ?_)
    have := (disc j n).G_le_v (x := .id _) (y := .id _) (P := P.comap (incl o.D)) (a := two A f) fun g _ => by
      rw [disc_K, ← map_smul]; exact mem_ker (Γ.smul_mem g m)
    rw [pair_two] at this
    exact (EReal.coe_ennreal_le_coe_ennreal_iff.2 l.le).trans this

end Kernels

open Kernels in
theorem Translations.Place.Germ.Jets.exists_disc (j : A.Jets Γ T) (n : A.Normal Γ) : ∃ Δ : Disc A.S, Δ.Generated ∧
    ∀ P : Profile Z, 1 ∉ tsupport P → Len ⊤ (Γ.of P A.y A.y) = ∫⁻ σ : o.D, .ofReal (P σ) ∂Δ.crossing :=
  ⟨disc j n, generated j n, fun P h => (len_diagonal j n h).trans
    (setLIntegral_eq_of_support_subset (subset_compl_singleton_iff.2 (by simp [P.eq_zero_of_notMem h]))).symm⟩

end QuaternionForms
