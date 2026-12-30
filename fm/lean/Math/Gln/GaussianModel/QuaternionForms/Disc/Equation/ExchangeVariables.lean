import Gln.GaussianModel.QuaternionForms.Disc.Equation.Basic

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory PowerSeries
open scoped ENNReal Pointwise

variable {F D : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  {S : Scaling F D} {P : Profile D} {a : Pair F} {f u : (𝒪 F)⟦X⟧}

namespace Equations

omit [VComplete F] in
theorem mem_of_levels {n : ℕ} (h : ∀ s, SLen (img u) (img f ⊔ img (X ^ n) ⊔ deep s) = 0) : u ∈ img f ⊔ img (X ^ n) := by
  let up := Gauge.Build.up (P := (𝒪 F)⟦X⟧) (C (R := 𝒪 F)).op
  let τ (f : (𝒪 F)⟦X⟧) : Gauge.Build.Down (C (R := 𝒪 F)).op (𝒪 F)⟦X⟧ →ₗ[(𝒪 F)ᵐᵒᵖ] Fin n → 𝒪 F :=
    ⟨⟨fun z i => coeff i (f * up z), fun _ _ => by ext1; simp [mul_add]⟩, fun _ _ => by ext1; simp [← mul_assoc]⟩
  have eq {f f' z z'} : τ f z = τ f' z' ↔ X ^ n ∣ f * up z - f' * up z' := by simp [τ, funext_iff, X_pow_dvd_iff, sub_eq_zero, Fin.forall_iff]
  have ker : (τ 1).ker ≤ (τ f).ker := fun z m => (eq.2 (by
    have : X ^ n ∣ up z := by simpa using (eq (f' := 1) (z' := 0)).1 (m.trans (map_zero _).symm)
    simpa using mem_img.1 ((commute_X_pow f n).mem_stab _ (mem_img.2 this)))).trans (map_zero (τ f))
  have onto : Surjective (τ 1) := fun r => ⟨PowerSeries.mk fun i => if h : i < n then r ⟨i, h⟩ else 0, funext fun i => by
    change coeff i ((1 : (𝒪 F)⟦X⟧) * PowerSeries.mk _) = _; simp⟩
  have : Module.Finite (𝒪 F)ᵐᵒᵖ (_ ⧸ (τ 1).ker) := .equiv ((τ 1).quotKerEquivOfSurjective onto).symm
  have fg : (τ f).range.FG := Submodule.range_liftQ _ _ ker ▸ Submodule.fg_range _
  have := Levels.presentation fg
  have z (s : ℝ) : Len (((img u).comap up).map (τ 1)) (mulϖ s ⊤ ⊔ (τ f).range) = 0 := by
    rw [Gauge.map_left, ← nonpos_iff_eq_zero, ← h (s + 1)]
    refine Len.anti_right fun z m => ?_
    obtain ⟨x, p, y, q, rfl⟩ := Submodule.mem_sup.1 (show up z ∈ img f ⊔ img (X ^ n) ⊔ deep (s + 1) from m)
    obtain ⟨w, p⟩ := mem_img_sup.1 p
    refine Submodule.add_mem _ (x := x) (y := y) (Submodule.mem_sup_right (T := (τ f).range) ⟨w, (eq.2 ?_).symm⟩)
      (Submodule.mem_sup_left (mem_mulϖ_top_pi_of_lt (fun i => ?_) (lt_add_one s)))
    · rw [one_mul]; exact mem_img.1 p
    · change _ ≤ v ((coeff i (1 * y) : 𝒪 F) : F); rw [one_mul]; exact q _
  obtain ⟨w, e⟩ := closed_of_fg fg (tendsto_nhds_unique (tendsto_Len_level _) (by simpa only [z] using tendsto_const_nhds))
    (show τ 1 u ∈ ((img u).comap up).map (τ 1) from ⟨u, self_mem_img u, rfl⟩)
  exact mem_img_sup.2 ⟨w, mem_img.2 (one_mul u ▸ eq.1 e.symm)⟩

omit [VComplete F] in
theorem X_pow_dvd_cancel (i : IsUnit ((constantCoeff f : 𝒪 F) : F)) {n} (h : X ^ n ∣ f * u) : X ^ n ∣ u := by
  obtain ⟨w, e⟩ := (Series.isUnit_of_constantCoeff (f := (𝒪.incl F).series f) i).exists_left_inv
  have := (commute_X_pow w n).mem_stab _ (mem_img.2 (by simpa using map_dvd (𝒪.incl F).series h))
  rw [← mul_assoc, e, one_mul, mem_img] at this
  exact X_pow_dvd_iff.2 fun m l => 𝒪.ext (X_pow_dvd_iff.1 this m l)

omit [VComplete F] in
theorem eq_zero_of_dvd (h : ∀ n, X ^ n ∣ u) : u = 0 := ext fun n => X_pow_dvd_iff.1 (h _) n n.lt_succ_self

omit [VComplete F] in
theorem cancel_left (i : IsUnit ((constantCoeff f : 𝒪 F) : F)) {w} (h : f * u = f * w) : u = w :=
  sub_eq_zero.1 (eq_zero_of_dvd fun _ => X_pow_dvd_cancel i (by simp [mul_sub, h]))

omit [VComplete F] in
theorem dvd_of_truncations (i : IsUnit ((constantCoeff f : 𝒪 F) : F)) (h : ∀ n, u ∈ img f ⊔ img (X ^ n)) : f ∣ u := by
  choose q m using fun n => mem_img_sup.1 (h n)
  refine ⟨mk fun n => coeff n (q (n + 1)), sub_eq_zero.1 (eq_zero_of_dvd fun n => mem_img.1 ?_)⟩
  have : X ^ n ∣ q n - mk fun n => coeff n (q (n + 1)) := X_pow_dvd_iff.2 fun k l => by
    have := X_pow_dvd_cancel (u := q n - q (k + 1)) i (by simpa [mul_sub] using dvd_sub (mem_img.1 (m (k + 1))) ((pow_dvd_pow X l).trans (mem_img.1 (m n))))
    simpa using X_pow_dvd_iff.1 this k k.lt_succ_self
  simpa [mul_sub] using add_mem (m n) ((commute_X_pow f n).mem_stab _ (mem_img.2 this))

omit [VComplete F] in
theorem colattice_X_pow (n : ℕ) : Colattice (img (X ^ n : (𝒪 F)⟦X⟧)) := by
  have e (r : Fin n → 𝒪 F) (i : Fin n) : coeff i (∑ j : Fin n, X ^ (j : ℕ) * C (r j)) = r i := by simp [coeff_X_pow, Fin.val_inj]
  refine ⟨n, 1, fun i => X ^ (i : ℕ), by simp, by simp, fun f => ⟨(coeff · f), mem_img.2 (X_pow_dvd_iff.2 fun m l => ?_)⟩, fun r m i => ?_⟩
  · rw [map_sub, e _ ⟨m, l⟩, sub_self]
  · rw [← e r, X_pow_dvd_iff.1 (mem_img.1 m) i i.2, mul_zero]

variable (Δ : PreDisc S)

theorem len_act_le {ξ : 𝒪 F} {r s t : ℝ} (h : ξ ⫫ Δ.frames 0) (w : Within r s (ξ : F)) (k : ∀ σ ∈ tsupport P, expo σ * s ≤ t) :
    SLen ⊤ (Δ.K P ⊔ img (Δ.actOver (𝒪.ofConst F) ξ)) ≤ .ofReal t * .ofReal P.mass := by
  rw [← Δ.pair_fst h, len_eq₀ (NHom.apart _ h), ← P.measure_univ, ← lintegral_const]
  refine lintegral_mono_ae (P.ae_pos.mono fun σ p => ?_)
  simpa using (S.within_apply (σ := σ) w).len_le.trans (ENNReal.ofReal_le_ofReal (k σ (Profile.mem_tsupport p)))

theorem isUnit_constantCoeff (h : Δ.K P ≤ img f ⊔ img X) : IsUnit ((constantCoeff f : 𝒪 F) : F) := by
  obtain ⟨M, p, k⟩ := Δ.exists_cofinal
  obtain ⟨ξ, w, q⟩ := exists_within_apart (E := F) (lt_add_one M) Δ.frames
  lift ξ to 𝒪 F using le_v_of_le w.le p.le
  rw [𝒪.coe_apart_iff] at q
  obtain ⟨t, b⟩ := (P.isCompact_tsupport.image (f := (expo · * (M + 1))) (by fun_prop)).bddAbove
  have d : X ∣ Δ.actOver (𝒪.ofConst F) ξ := by
    simpa [Δ.actOver_apply] using map_dvd (𝒪.ofConst F).series ((k ξ 1 (Δ.apart_frame q)).1 (by simpa using w.le))
  refine isUnit_of_len (ne_top_of_le_ne_top (by finiteness) (le_trans ?_ (len_act_le Δ (Δ.apart_frames q 0) w fun σ m => b ⟨σ, m, rfl⟩)))
  refine le_trans ?_ (SLen.anti_right (Y := RIdeal.pull (constantCoeff (R := 𝒪 F)) (img (constantCoeff f)))
    (sup_le (h.trans (by simp)) (by simp [X_dvd_iff.1 d])))
  rw [Gauge.along_eq_pull _ le_top fun b _ => ⟨constantCoeff b, show constantCoeff (b - C _) ∈ img _ by simp⟩, ← Len_top_img]
  exact le_rfl

omit [VComplete F] in
theorem subst_swap {R : Type} [NRing R] (T : SeriesSpace F) (c : Const F →ᵣ R) (h : a ⫫ T.frames) :
    T.subst 1 (.var 0 : Arg 2 c) (T.pair ((ConfigurationRing.var F 1).pair (ConfigurationRing.var F 0) a)) = T.subst 0 (.var 1 : Arg 2 c) (T.pair a) := by
  rw [T.subst_pair (by simp) (NHom.apart _ h), T.subst_pair (by simp) h, T.arg₂_swap _ _ h]

omit [VComplete F] in
theorem swap_move (σ : D) : (ConfigurationRing.var F 1).pair (ConfigurationRing.var F 0) ((ConfigurationRing.var F 0).pair (S.move σ (ConfigurationRing.var F 1)) ((ConfigurationRing.var F 1).pair (ConfigurationRing.var F 0) a)) =
    (S.move σ (ConfigurationRing.var F 0)).pair (ConfigurationRing.var F (1 : Fin 2)) a := by
  simp only [← NHom.comp_apply]; congr 1; ext i
  · simp
  · fin_cases i <;> simp

end Equations

open Equations PreDisc

theorem PreDisc.Vanishes.swap {Δ : PreDisc S} (h : Δ.Vanishes P a) : Δ.Vanishes P.adj ((ConfigurationRing.var F 1).pair (ConfigurationRing.var F 0) a) := by
  obtain ⟨g, p⟩ := exists_apart_copy a Δ.frames
  obtain ⟨f, e, l⟩ := (Δ.isKernel P.adj).exists_img
  rw [← vanishes_smul (g := g), ← map_smul, vanishes_iff (NHom.apart _ p), ← e, mem_img,
    ← Δ.subst_dvd_iff (e := 𝒪.ofConst F) (e ▸ (Δ.isKernel _).colattice) (one_ne_zero (α := Fin 2)), subst_swap _ _ p, ← mem_img,
    ← SeriesSpace.IsKernel.ideal_eq e l, ← 𝒦, ← Δ.𝒦_adj zero_ne_one]
  exact (Δ.isKernel P).subst_mem (h g p) _

theorem PreDisc.Vanishes.move_left {Δ : PreDisc S} (h : Δ.Vanishes P a) (σ : D) :
    Δ.Vanishes (P.sharp σ) ((S.move σ (ConfigurationRing.var F 0)).pair (ConfigurationRing.var F 1) a) := by
  simpa only [swap_move, Profile.adj_shift, Profile.adj_adj] using (h.swap.move_right σ).swap

namespace Disc

variable (Δ : Disc S)

theorem spans_swap (h : Δ.Spans P a) : Δ.Spans P.adj ((ConfigurationRing.var F 1).pair (ConfigurationRing.var F 0) a) := by
  obtain ⟨g, p⟩ := exists_apart_copy a Δ.frames
  rw [← spans_smul (g := g), ← map_smul, spans_iff (NHom.apart _ p)]
  have key (n : ℕ) : Δ.K P.adj ≤ img (Δ.pair ((ConfigurationRing.var F 1).pair (ConfigurationRing.var F 0) (g • a))) ⊔ img (X ^ n) := fun u m => mem_of_levels fun s => by
    rw [← Δ.rk_subst (colattice_X_pow n) le_sup_right one_ne_zero]
    refine Gauge.eq_zero _ (le_sup_of_le_left (le_trans ?_ (RIdeal.push_mono _ le_sup_left)))
    have := (Δ.isKernel _).subst_mem (i := 1) m (.var 0 : Arg 2 (.id _))
    rw [← 𝒦, ← Δ.𝒦_adj zero_ne_one, 𝒦, (Δ.isKernel _).ideal_eq_push] at this
    simpa only [RIdeal.push_img, img_le, subst_swap _ _ p] using RIdeal.push_mono _ (h g p) this
  exact fun u m => mem_img.2 (dvd_of_truncations (isUnit_constantCoeff _ (pow_one (X : (𝒪 F)⟦X⟧) ▸ key 1)) (key · m))

theorem spans_move_left (h : Δ.Spans P a) (σ : D) : Δ.Spans (P.sharp σ) ((S.move σ (ConfigurationRing.var F 0)).pair (ConfigurationRing.var F 1) a) := by
  simpa only [swap_move, Profile.adj_shift, Profile.adj_adj] using Δ.spans_swap ((Δ.spans_swap h).move_right σ)

end Disc
end QuaternionForms
