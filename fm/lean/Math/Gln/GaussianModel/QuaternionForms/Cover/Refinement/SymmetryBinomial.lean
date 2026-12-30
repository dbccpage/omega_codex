import Gln.GaussianModel.QuaternionForms.Cover.Refinement.FineKernels

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function MeasureTheory Filter Topology
open scoped ENNReal PowerSeries
set_option linter.unusedSectionVars false

variable {F D D' : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D']

namespace Refine

variable {T : SeriesSpace F} {S : Scaling F D'} {π : ScaledHom D' D} {K : Profile D → RIdeal (𝒪 F)⟦X⟧} {L : Profile D' → RIdeal (𝒪 F)⟦X⟧}
  {A A' B C P Q : Profile D'} {i j : Fin 2} {o : Option (Fin 2)} {σ τ : D'} {f : MvPowerSeries (Fin 2) (𝒪 F)} {a b c : ℝ}

theorem exists_value (σ : D) (h : 0 ≤ a) {U} (u : U ∈ 𝓝 σ) : ∃ α : Profile D, α σ = a ∧ ∀ τ, 0 < α τ → τ ∈ U ∧ α τ ≤ a := by
  obtain ⟨γ, o, s, l⟩ := Profile.exists_bump isCompact_singleton isOpen_interior (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 u))
  exact ⟨a • γ, by simp [o, h], fun τ p => ⟨interior_subset (s (subset_tsupport _ (right_ne_zero_of_mul p.ne'))), by simpa [h] using mul_le_of_le_one_right h (l τ)⟩⟩

theorem exists_fits (σ τ : D) (p : 0 ≤ b) (q : 0 ≤ c) (h : b + c / expo σ < a) : ∃ β γ α : Profile D, β.Fits γ α ∧ β σ = b ∧ γ τ = c ∧ α (σ * τ) < a := by
  obtain ⟨a, h, k⟩ := exists_between h
  obtain ⟨α, rfl, -⟩ := exists_value (σ * τ) ((add_nonneg p (div_nonneg q (by simp))).trans h.le) univ_mem
  have : ∀ᶠ x : D × D in 𝓝 (σ, τ), b + c / expo x.1 < α (x.1 * x.2) := ContinuousAt.eventually_lt (by fun_prop (disch := simp)) (by fun_prop) h
  obtain ⟨U, u, V, v, s⟩ := mem_nhds_prod_iff.1 this
  obtain ⟨β, e, l⟩ := exists_value σ p u
  obtain ⟨γ, f, m⟩ := exists_value τ q v
  refine ⟨β, γ, α, fun σ τ p q => le_trans ?_ (le_of_lt (s (mk_mem_prod (l σ p).1 (m τ q).1))), e, f, k⟩
  exact add_le_add (l σ p).2 (div_le_div_of_nonneg_right (m τ q).2 (by simp))

theorem near (h : P σ < Q σ) : ∀ᶠ τ in 𝓝 σ, P τ ≤ Q τ := (P.continuous.continuousAt.eventually_lt Q.continuous.continuousAt h).mono fun _ => le_of_lt

namespace Family
variable (k : Family S T L)
include k

theorem rk (P) : SRk ⊤ (L P) = .ofReal P.mass :=
  (along_eq ..).trans ((lat (k.isKernel P)).meas_univ.symm.trans (by simp [k.meas, (embedding_graph S).map_apply]))

theorem eq_top : L P = ⊤ ↔ P = 0 := by
  rw [eq_top_iff, ← sub_le, ← (lat (k.isKernel P)).saturated.eq_zero_iff, ← along_eq, ← SRk, k.rk]; simp [← not_lt]

theorem lat (d : i ≠ j) (n : o ≠ some i) (P A) : Lat (triple T) (sub (tower T (L P) (L A) i j o)) := lat_tower (k.isKernel P) (k.isKernel A) d n

theorem stalk_le (d : i ≠ j) (n : o ≠ some i) (p : ∀ᶠ σ in 𝓝 σ, P σ ≤ Q σ) (a : ∀ᶠ τ in 𝓝 τ, A τ ≤ A' τ) :
    stalk (triple T) (spot S i o (σ, τ)) (sub (tower T (L Q) (L A') i j o)) ⊆ stalk (triple T) (spot S i o (σ, τ)) (sub (tower T (L P) (L A) i j o)) := by
  refine ((k.lat d n Q A').stalk_mono (J := sub (tower T (L (P ⊓ Q)) (L (A ⊓ A')) i j o))
    (sub_le.2 (sup_le_sup (T.ideal_mono (k.anti inf_le_right) ..) (T.ideal_mono (k.anti inf_le_right) ..)))).trans ?_
  rintro f ⟨W, w, m, h⟩
  obtain ⟨U, p, u, s⟩ := eventually_nhds_iff.1 p
  obtain ⟨V, a, v, t⟩ := eventually_nhds_iff.1 a
  have e := (continuous_spot S i o).measurableEmbedding (injective_spot S i o)
  have x := w.sdiff (((P.compact.isCompact.prod A.compact.isCompact).diff (u.prod v)).image (continuous_spot S i o)).isClosed
  refine ⟨_, x, ⟨m, fun m => (e.injective.mem_set_image.1 m).2 ⟨s, t⟩⟩, ?_⟩
  rw [(k.lat d n P A).part_eq (k.lat d n (P ⊓ Q) (A ⊓ A')) (sub_le.2 (sup_le_sup (T.ideal_mono (k.anti inf_le_left) ..) (T.ideal_mono (k.anti inf_le_left) ..)))
    x.measurableSet]
  · exact (k.lat d n ..).part_anti sdiff_le x.measurableSet w.measurableSet h
  have c (P A : Profile D') := prod_withDensity (μ := haar D') (ν := haar D') P.continuous.measurable.ennreal_ofReal A.continuous.measurable.ennreal_ofReal
  simp only [k.meas_tower d n, e.map_apply, Profile.measure, c, withDensity_apply']
  refine setLIntegral_mono' (e.measurable x.measurableSet) fun q m => ?_
  by_cases h : P q.1 = 0 ∨ A q.2 = 0
  · obtain h | h := h <;> simp [h]
  have : q ∈ U ×ˢ V := by_contra fun n => m.2 ⟨q, ⟨(not_or.1 h).imp (subset_tsupport _ ·) (subset_tsupport _ ·), n⟩, rfl⟩
  simp [p _ this.1, a _ this.2]

theorem mem_tower (d : i ≠ j) (n : o ≠ some i)
    (h : ∀ σ ∈ tsupport P, ∀ τ, f ∈ stalk (triple T) (spot S i o (σ, τ)) (sub (tower T (L P) (L A) i j o))) : f ∈ tower T (L P) (L A) i j o := by
  have e := (continuous_spot S i o).measurableEmbedding (injective_spot S i o)
  refine (k.lat d n P A).mem_of_stalk ((P.compact.isCompact.prod A.compact.isCompact).image (continuous_spot S i o)) ?_ (forall_mem_image.2 fun q m => h _ m.1 _)
  rw [k.meas_tower d n, e.map_apply, preimage_compl, e.injective.preimage_image]
  have t (P : Profile D') : P.measure (tsupport P)ᶜ = 0 := P.ae_pos.mono fun _ p => subset_tsupport _ p.ne'
  exact Measure.measure_prod_compl_eq_zero (t P) (t A)

end Family

theorem mem_of_const {K K'} (h : T.IsKernel K) (k : T.IsKernel K') (z : ∀ φ, (𝒪.ofConst F).series φ ∈ K' → φ = 0) {g}
    (m : (𝒪.ofConst F).series g ∈ tower T K K' 1 0 (some 0)) : (𝒪.ofConst F).series g ∈ T.ideal K 1 (.var 0 : Arg 2 (𝒪.ofConst F)) := by
  obtain ⟨B⟩ := nonempty_basis h
  obtain ⟨B'⟩ := nonempty_basis k
  have c := h.basis_ideal_const one_ne_zero (p := fun _ => B.p) (B.lies.of (by simp +contextual [Pi.smul_def])) B.basis
  refine (h.series_mem_iff one_ne_zero).2 (c.rem_eq_zero.1 (funext fun l => z _ (B'.basis.rem_eq_zero.1 (funext fun n => ?_))))
  have p : 𝒪.ofConst F (T.perm (1 : Fin 2) • B.p) ⫫ T.frames 0 := NHom.apart _ (T.perm_apart (T.apart_others_of_lies (lies_prod.1 (lies_prod.1 B.lies).2).1) one_ne_zero)
  have s := B'.scal_const p
  simp only [B'.gen] at s
  rw [← c.idem_rem, map_mul, NHom.series_C₁, s.rem B'.basis, ← (((𝒪.ofConst F).lies (lies_prod.1 (lies_prod.1 B'.lies).2).1).of_frame p).comm.eq]
  refine Eq.trans (by simp) ((B.tower B' h k one_ne_zero (o := some 0) (by simp)).free (fun x => B'.basis.rem ((𝒪.ofConst F).series (c.rem g x.1)) x.2) ?_ (l, n))
  have t (l) : B.vec 1 l ∈ RIdeal.stab (T.ideal K' 0 (.pt (.id F))) := by
    rw [SeriesSpace.IsKernel.ideal_eq B'.gen (lies_prod.1 B'.lies).1]
    exact ((B.lies_vec _).of_frame (T.subst_apart (by simp) (T.perm_apart (T.apart_others_of_lies (lies_prod.1 B'.lies).1) (by simp)))).symm.comm.mem_stab
  convert sub_mem m (Submodule.add_mem_sup ((h.series_mem_iff one_ne_zero).2 (c.sub_rem g))
    (Submodule.sum_mem (t := .univ) _ fun l _ => t l _ (k.subst_mem (B'.basis.sub_rem ((𝒪.ofConst F).series (c.rem g l))) _))) using 1
  simp [T.subst_pt, Basis.vec, mul_sub, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

variable (h : T.Coarse S π K) (k : Family S T L) (e : ∀ α : Profile D, L (α.comap π) = K α)
include h k e

theorem const_eq_zero {α : Profile D} (n : α ≠ 0) (φ) (m : (𝒪.ofConst F).series φ ∈ K α.adj) : φ = 0 := by
  wlog l : Lies (range (T.frames 0)) φ generalizing φ
  · obtain ⟨g, f, l⟩ := exists_onto T φ
    exact (smul_eq_zero_iff_eq g).1 (this _ (by rwa [map_smul, ← fixed (h.isKernel _).lies f, RIdeal.smul_mem_copy]) l)
  obtain ⟨B⟩ := nonempty_basis (h.isKernel α)
  have m := (h.isKernel _).subst_mem (i := 0) m (.var 1 : Arg 2 (𝒪.ofConst F))
  rw [h.adj _ zero_ne_one, Profile.adj_adj, T.subst_const (by simp) (T.apart_others_of_lies l), Fin.val_zero, T.perm_zero, one_smul] at m
  have p : φ ⫫ T.frames 1 := (l.of_frame (T.frames_apart one_ne_zero)).symm
  have z := ((h.isKernel α).basis_ideal (e := 𝒪.ofConst F) one_ne_zero (p := fun _ => B.p) (B.lies.of (by simp +contextual [Pi.smul_def])) B.basis).free
    (fun _ => (𝒪.ofConst F).series φ) (Submodule.sum_mem _ fun l _ => by
      rw [NHom.series_inVar, ← Basis.vec, ← ((B.lies_vec (i := 1) l).of_frame (Series.inVar_apart (NHom.apart _ p))).comm.eq]; exact RIdeal.mul_mem m _)
    (Classical.arbitrary _)
  refine PowerSeries.ext fun i => by_contra fun c => n ?_
  have z : T.perm 1 • B.p * PowerSeries.coeff i φ = 0 := Const.ext (by simpa using congrArg (𝒪.val <| PowerSeries.coeff i ·) z)
  have q := ((T.lies_perm (lies_prod.1 (lies_prod.1 B.lies).2).1 1).of_frame (Series.coeff_apart₁ (n := i) p)).symm.rank_mul
  have z : B.p = 0 := by simpa [z, show PowerSeries.coeff i φ ≠ 0 from c] using q
  have z := k.eq_top.1 ((e α).trans (RIdeal.eq_top_iff.2 (B.basis.rem_eq_zero.1 (funext fun l => by rw [← B.basis.idem_rem]; simp [z]))))
  rw [← Profile.mass_eq_zero, ← α.mass_comap h.surjective, z, Profile.mass_zero]

theorem exists_le_tower (d : i ≠ j) (β γ δ : Profile D) : ∃ α ≥ δ, T.ideal (K α) i (.pt (.id F)) ≤ tower T (K β) (K γ) i j (some j) := by
  obtain ⟨α, f⟩ := β.exists_fitsInside γ
  have t : K 0 = ⊤ := e 0 ▸ k.eq_top.2 rfl
  exact ⟨α ⊔ δ, le_sup_right, by simpa [t, tower] using h.binomial 0 d (f.fits.mono le_rfl le_rfl le_sup_left)⟩

theorem le_tower (l : P ⋐ Q) (α) : T.ideal (L Q) 0 (.var 1 : Arg 2 (𝒪.ofConst F)) ≤ tower T (L P.adj) (K α) 1 0 (some 0) := fun f m => by
  refine e α ▸ k.mem_tower one_ne_zero (by simp) fun σ s τ => ?_
  obtain ⟨b, p, q⟩ := exists_between (show P σ⁻¹ < Q σ⁻¹ by simpa using l.adj σ s)
  obtain ⟨β, rfl, -⟩ := exists_value (π σ⁻¹) ((P.nonneg _).trans p.le) univ_mem
  obtain ⟨γ, -, g⟩ := exists_le_tower h k e one_ne_zero β.adj α 0
  refine k.stalk_le (Q := β.adj.comap π) one_ne_zero (by simp) (near (by simpa using p)) (.of_forall fun _ => le_rfl) ?_
  rw [show spot S 1 (some 0) (σ, τ) = spot S 0 (some 1) (σ⁻¹, σ * τ) from congrArg (cfg S) (funext (by simp [Option.forall, place]))]
  refine (k.lat zero_ne_one (by simp) (β.comap π) (γ.comap π)).stalk_mono ?_
    (k.stalk_le zero_ne_one (by simp) (near q) (.of_forall fun _ => le_rfl) (mem_stalk (Submodule.mem_sup_left (S := T.ideal ..) m)))
  simp only [sub_le, e]
  exact sup_le ((h.adj β zero_ne_one).trans_le le_sup_left) g

theorem adj_le (P : Profile D') : T.ideal (L P) 0 (.var 1 : Arg 2 (𝒪.ofConst F)) ≤ T.ideal (L P.adj) 1 (.var 0 : Arg 2 (𝒪.ofConst F)) := by
  have t {Q} (l : P ⋐ Q) : T.ideal (L Q) 0 (.var 1 : Arg 2 (𝒪.ofConst F)) ≤ T.ideal (L P.adj) 1 (.var 0 : Arg 2 (𝒪.ofConst F)) := by
    obtain ⟨α, n⟩ := (Profile.thin_ne_zero (1 : D)).exists
    refine Submodule.span_le.2 (image_subset_iff.2 fun f m => ?_)
    have m := le_tower h k e l α.adj ((k.isKernel Q).subst_mem m.1 _)
    have c : _ = T.subst 0 (.var 1 : Arg 2 (𝒪.ofConst F)) f := T.series_subst (𝒪.ofConst F) (NHom.comp_id _) (.var 1)
    rw [← c] at m; rw [mem_preimage, ← c]
    exact mem_of_const (k.isKernel _) (h.isKernel _) (const_eq_zero h k e n) m
  refine (k.isKernel _).levelClosed_ideal (by simp) _ fun N s => le_zero_iff.1 ?_
  have c : Tendsto (fun Q : Profile D' => ENNReal.ofReal s * N ^ 1 * .ofReal (Q.mass - P.mass)) (𝓝 P) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := .ofReal s * N) (ENNReal.tendsto_ofReal ((Profile.continuous_mass.tendsto P).sub_const P.mass)) (.inr (by finiteness))
  refine isClosed_Ici.mem_of_frequently_of_tendsto (P.frequently_outside.mono fun Q l => ?_) c
  have r : SRk (L P) (L Q) = .ofReal (Q.mass - P.mass) := by
    rw [ENNReal.ofReal_sub _ P.mass_nonneg, ← k.rk Q, ← SRk.add_of_le le_top (k.anti l.le), k.rk]; simp
  exact (SLen.anti_right (sup_le_sup (sup_le_sup_right (t l) _) (iSup₂_le_iSup ..))).trans (r ▸ (k.isKernel P).len_ideal_le (k.isKernel Q) (by simp) N s)

theorem binomial_stalk {α β γ δ : Profile D} (fit : β.Fits γ δ) (p : ∀ᶠ σ in 𝓝 σ, δ.comap π σ ≤ P σ) (a : ∀ᶠ τ in 𝓝 τ, α.comap π τ ≤ A τ)
    (m : f ∈ T.ideal (L P) 0 (.pt (.id F)) ⊓ T.ideal (L A) 1 (.pt (.id F))) :
    f ∈ stalk (triple T) (spot S 0 none (σ, τ)) (sub (tower T (K β) (K (α + γ)) 0 1 (some 1))) := by
  obtain ⟨ω, w, u⟩ := exists_le_tower h k e zero_ne_one β (α + γ) δ
  have n : none ≠ some (0 : Fin 2) := by simp
  have X (α β) := lat_tower (h.isKernel α) (h.isKernel β) zero_ne_one n
  have w := T.ideal_mono (n := 2) (h.anti w) 0 (.pt (.id F))
  have v := T.ideal_mono (n := 2) (h.anti (le_add_of_nonneg_right γ.zero_le : α ≤ α + γ)) 1 (.pt (.id F))
  have Y := (X ω (α + γ)).inf (X δ (α + γ)) (X ω α) (by simp only [← sub_inf, sub_le, tower, args]; exact le_inf (sup_le_sup_right w _) (sup_le_sup_left v _))
  have p := k.stalk_le (A := (α + γ).comap π) (τ := τ) zero_ne_one n p (.of_forall fun _ => le_rfl) (mem_stalk (mem_sub.2 (Submodule.mem_sup_left m.1)))
  have a := k.stalk_le (P := ω.comap π) (σ := σ) zero_ne_one n (.of_forall fun _ => le_rfl) a (mem_stalk (mem_sub.2 (Submodule.mem_sup_right m.2)))
  simp only [e] at p a
  refine Y.stalk_mono ?_ (Y.stalk_inf (X ..) (X ..) p a)
  simp only [← sub_inf, sub_le, tower, args] at u ⊢
  rw [inf_comm, sup_inf_assoc_of_le _ (w.trans le_sup_left), sup_le_iff, ← inf_sup_assoc_of_le _ v, inf_comm]
  exact ⟨u, sup_le (h.binomial α zero_ne_one fit) le_sup_right⟩

theorem binomial_le (A) (l : B.FitsInside C P) : T.ideal (L P) 0 (.pt (.id F)) ⊓ T.ideal (L A) 1 (.pt (.id F)) ≤ tower T (L B) (L (A + C)) 0 1 (some 1) := by
  refine fun f m => k.mem_tower zero_ne_one (by simp) fun σ s τ => ?_
  by_cases t : τ ∉ tsupport C
  · exact k.stalk_le zero_ne_one (by simp) (.of_forall fun _ => le_rfl) ((notMem_tsupport_iff_eventuallyEq.1 t).mono (by simp +contextual))
      (mem_stalk (Submodule.mem_sup_right (T := T.ideal ..) m.2))
  obtain ⟨ε, p, q⟩ := ContinuousAt.eventually_lt (f := fun ε => B σ + ε + (C τ + 2 * ε) / expo (π σ)) (x₀ := 0) (by fun_prop)
    (continuousAt_const (y := P (σ * τ))) (by simpa using l σ s τ (not_not.1 t)) |>.exists_gt
  obtain ⟨β, γ, δ, fit, b, c, d⟩ := exists_fits (π σ) (π τ) (by linarith [B.nonneg σ]) (by linarith [C.nonneg τ]) q
  obtain ⟨α, a, a'⟩ : ∃ α : Profile D, (∀ᶠ τ in 𝓝 τ, α.comap π τ ≤ A τ) ∧ A τ - ε ≤ α (π τ) := by
    obtain l | l := le_total (A τ - ε) 0
    · exact ⟨0, by simp, l⟩
    · exact (exists_value (π τ) l univ_mem).imp fun α e => ⟨near (by simpa [e.1]), e.1.ge⟩
  refine k.stalk_le (Q := β.comap π) (A' := (α + γ).comap π) zero_ne_one (by simp) (near (by simpa [b]))
    (near (by simp only [Profile.comap_apply, Profile.add_apply]; linarith)) ?_
  rw [show spot S 0 (some 1) (σ, τ) = spot S 0 none (σ * τ, τ) by simp [spot], e, e]
  exact binomial_stalk h k e fit (near (by simpa)) a m

end Refine

theorem SeriesSpace.Coarse.exists_preDisc {T : SeriesSpace F} {S : Scaling F D'} {π : ScaledHom D' D} {K} (h : T.Coarse S π K) :
    ∃ Δ : PreDisc S, Δ.toSeriesSpace = T ∧ ∀ P : Profile D, Δ.K (P.comap π) = K P :=
  let ⟨L, k, e⟩ := Refine.exists_family h
  ⟨⟨T, L, k.isKernel, fun P _ p => by simpa [Refine.graph] using k.len_eq P p, k.anti,
    fun τ P => (k.shift τ P).le, Refine.adj_le h k e, Refine.binomial_le h k e⟩, rfl, e⟩

end QuaternionForms
