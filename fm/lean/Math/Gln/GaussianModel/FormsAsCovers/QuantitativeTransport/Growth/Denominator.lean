import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Growth.FlandersFactor
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Growth.Defs
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Volume.Sequence

namespace FormsAsCovers.Rate
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety FormsAsCovers.Sheaf FormsAsCovers.Sheaf.Ring Set Filter Topology
open Submodule (span subset_span span_le)
open Powers (IsEven)
open scoped Pointwise

variable {K E : Type} [OpField K] [AddCommGroup E] [Module ℚ E] {d : ℕ} {X : Variety K E d} {D : Val E → ℝ} {δ ε η : ℝ}

theorem exists_subsystem_span_le {F : Type} [OpField F] [Consts K F] [Serves K F] {S B : Set F} (f : B.Finite) {κ v θ : ℝ} (k0 : 0 < κ) (v0 : 0 < v) {y u : F}
    (share : ∀ s ∈ S, y ∣ s) (near : excess K κ S B < θ) (su : ‖u‖ ≤ θ) (few : Rk (span Kᵐᵒᵖ B) (ideal K u) ≤ .ofReal (κ * (v + θ)))
    (rich : 1 - θ ≤ excess K (κ * v) B ∅) : ∃ w : F, ‖w‖ ≤ 2 * θ ∧ Rk (span Kᵐᵒᵖ S) (ideal K w) ≤ .ofReal (κ * (v * ‖y‖ + (3 * v + 2) * θ)) := by
  obtain ⟨x, r, r0, near, small⟩ := exists_of_excess_lt near
  obtain ⟨w, a, b, sw⟩ := exists_ideal_sup K x u
  obtain ⟨t, c, e, st⟩ := exists_ideal_sup K y w
  have x0 := norm_nonneg x
  have θ0 := (norm_nonneg u).trans su
  have low := Growth.le_Rk (Y := span Kᵐᵒᵖ S ⊔ ideal K w) (θ := ‖t‖) f (mul_pos k0 v0) fun _ _ m => by
    obtain ⟨_, rfl⟩ := sup_le (span_le.2 fun s m => c (share s m)) e m; exact rank_mul_le_left ..
  have sum := (Rk.sup_left (span Kᵐᵒᵖ S) (span Kᵐᵒᵖ B) (ideal K w)).ge
  grw [← low, sup_comm (span _ S), Rk.sup_left, (Rk.anti_right b).trans few, (Rk.anti_right (sup_le_sup_left a _)).trans near,
    ← ENNReal.ofReal_add (by positivity) (by positivity)] at sum
  refine ⟨w, by linarith, ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (sum.trans ((ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le))⟩
  rw [mul_assoc, ← mul_add, ← mul_add]; gcongr _ * ?_; nlinarith

variable (even : IsEven X.toPads) (p : IsPolytope D) (ab : Ring.Absorbs X D) (m : ℕ) [NeZero m]
include even p ab

theorem eventually_factors (pos : 0 < η) {U} (u : U ∈ X.sections D) : ∀ᶠ N in X.sections D, ∀ y : X.F, ‖y‖ ≤ (3 ^ (d + 1) * m ^ 2 : ℝ)⁻¹ → (∀ s ∈ N, y ∣ s) →
    ∃ A ∈ U, Factors K N A (m : ℝ)⁻¹ η := by
  have m0 : (0 : ℝ) < m := mod_cast NeZero.pos m
  have v := ab.vol_pos
  obtain ⟨t, t0, low⟩ := ab
  set δ := (3 ^ (d + 1) * m ^ 2 : ℝ)⁻¹
  have δ0 : 0 < δ := by positivity
  have st : IsStable K late X.κ (od '' X.pad (((3 : ℕ) : ℝ) • D) ·) (3 ^ d * X.vol D) := fun Λ z =>
    (vol_nat_smul X p 3 ▸ even _ (p.natCast_smul 3) Λ z).congr fun i => by rw [← excess_image_oddEmbedding (X.finite_pad ..) finite_empty, image_empty]
  have v' : 0 < 3 ^ d * X.vol D := by positivity
  have lim (c : ℝ) : Tendsto (c * ·) (𝓝[>] 0) (𝓝 0) := ((continuous_const_mul c).tendsto' 0 0 (mul_zero c)).mono_left nhdsWithin_le_nhds
  obtain ⟨θ, ⟨a, b⟩, θ0⟩ := ((((lim 2).eventually_lt_const pos).and ((lim (3 * (3 ^ d * X.vol D) + 2)).eventually_le_const (mul_pos v' δ0))).and self_mem_nhdsWithin).exists
  filter_upwards [X.eventually_finite D, X.eventually_excess D D t0 (half_pos θ0)] with N f near y small share
  obtain ⟨i, near, ⟨x, sx, few⟩, rich, big, mem⟩ := (near.and <| (st.dimLe.near θ0).and <| ((st _ v').eventually_const_le (u := 1 - θ) (by simpa [v'.ne'])).and <|
    ((even D p _ v).eventually_const_lt (u := 1 - (3 * m : ℝ)⁻¹) (by simp [v.ne', NeZero.pos])).and <| (X.tendsto_pad D).eventually (X.eventually_span u)).exists
  have k0 := Nat.cast_pos (α := ℝ).2 (X.κ_pos i)
  obtain ⟨w, sw, few⟩ := exists_subsystem_span_le (S := tens N (X.pad D i)) (y := ev y) ((X.finite_pad ..).image od) k0 v'
    (tens_subset (A := {s | ev y ∣ s}).2 fun s k _ _ => (map_dvd ev (share s k)).mul_right _)
    (((excess_mono le_rfl le_rfl (image_mono (X.pad_mono fun G => by have := low G; simp at this ⊢; linarith))).trans near).trans_lt (half_lt_self θ0)) sx
    (by simpa using few) rich
  obtain ⟨g, h⟩ := exists_factors (z := 2 * 3 ^ d * δ) f (X.finite_pad D i) (mul_pos k0 v) (by positivity)
    (few.trans (ENNReal.ofReal_le_ofReal (by grw [norm_hom, small, b]; linarith))) m le_rfl
    (lt_sub_iff_add_lt.2 (big.trans_eq' (by simp only [δ]; field_simp; ring))) (sw.trans_lt a)
  exact ⟨_, mem g⁻¹ _ ((X.finite_pad ..).image _) (by simp only [image_image, inv_smul_smul, image_id', subset_span]), h⟩

theorem exists_denominator (N : Finset X.Lim) {y : X.Lim} (small : ‖y‖ < (3 ^ (d + 1) * m ^ 2 : ℝ)⁻¹) (h : ∀ s ∈ N, s ∈ X.𝒜 D ∧ y ∣ s) :
    ∃ σ ∈ X.𝒜 D, 1 - (m : ℝ)⁻¹ ≤ ‖σ‖ ∧ ∃ b ∈ X.𝒜 D, ∃ c : UltraPower K late, ‖c‖ ≤ (m : ℝ)⁻¹ ∧ ∀ s ∈ N, ∃ a ∈ X.𝒜 D, σ * s = b * emb _ X.Lim c * a := by
  choose r e using UltraPower.mk_surjective (F := X.F) late
  choose! x dvd using fun s k => (h s k).2
  have highIterateCombination_smul : Tendsto (fun n => (r · n) '' N) late (X.sections D) := by
    clear dvd
    induction N using Finset.cons_induction with
    | empty => exact fun U u => mem_map.2 (((X.tendsto_pad D).eventually (X.eventually_span u)).mono fun _ k => k 1 _ (by simp) (by simp))
    | cons s N _ ih =>
      rw [Finset.forall_mem_cons] at h
      simpa [Function.comp_def, image_insert_eq] using X.tendsto_union.comp ((X.mk_mem_iff.1 ((e s).symm ▸ h.1.1)).prodMk (ih h.2))
  have lim := (UltraPower.tendsto_rank late (r y)).add <| tendsto_finsetSum N fun s k =>
    (UltraPower.mk_eq_mk late (x := r s) (y := r y * r (x s))).1 (by simpa only [map_mul, e] using dvd s k)
  obtain ⟨b, mem, k⟩ := X.exists_limit (D := fun _ : Fin 3 ⊕ N => D) (P := fun η n b => (1 - (m : ℝ)⁻¹ ≤ ‖b (.inl 0)‖ ∧ ∃ c, ‖c‖ ≤ (m : ℝ)⁻¹ ∧ emb K X.F c = b (.inl 2)) ∧
      ∀ s : N, ‖b (.inl 0) * r s n - b (.inl 1) * b (.inl 2) * b (.inr s)‖ ≤ η) (fun l h => ⟨h.1, fun s => (h.2 s).trans l⟩) fun U u η pos => by
    have all : ∀ᶠ A in X.sections D, ∀ s ∈ span Kᵐᵒᵖ A, ∀ {j}, {s} ∈ U j :=
      (X.eventually_span (iInter_mem.2 u)).mono fun _ k s m => mem_iInter.1 (k 1 {s} (by simp) (by simpa)) _
    filter_upwards [highIterateCombination_smul.eventually (all.and (eventually_factors even p ab m pos all)), lim.eventually_le_const (u := (3 ^ (d + 1) * m ^ 2 : ℝ)⁻¹) (by simpa [e] using small)]
      with n ⟨own, k⟩ le
    obtain ⟨z, each, sz⟩ := exists_dvd_all N fun s => r s n - (r y * r (x s)) n
    obtain ⟨t, left, right, st⟩ := exists_ideal_sup K (r y n) z
    obtain ⟨A, pad, σ, ms, big, b, mb, c, w, sc, sw, k⟩ := k t (by linarith)
      (forall_mem_image.2 fun s i => by simpa using add_mem (left (dvd_mul_right _ (r (x s) n))) (right (each s i)))
    choose a ma q eq using fun s : N => k _ ⟨s, s.2, rfl⟩
    refine ⟨Sum.elim ![σ, b, emb K _ c] a, Sum.rec (fun i => ?_) fun s => pad _ (ma s), ⟨big, c, sc, rfl⟩, fun s => (congrArg _ (eq s)).trans_le ((rank_mul_le_left ..).trans sw)⟩
    fin_cases i
    exacts [pad σ ms, own b mb, X.one_mem_sections (X.sections_mono ab.nonneg all) _ (Submodule.mem_span_singleton.2 ⟨.op c, by simp⟩)]
  obtain ⟨c, const⟩ := ((k 1 one_pos).mono fun _ k => k.1.2).choice
  refine ⟨_, mem (.inl 0), ge_of_tendsto (UltraPower.tendsto_rank ..) ((k 1 one_pos).mono fun _ k => k.1.1), _, mem (.inl 1), .mk late c,
    le_of_tendsto (UltraPower.tendsto_rank ..) (const.mono fun _ => And.left), fun s i => ⟨_, mem (.inr ⟨s, i⟩), ?_⟩⟩
  conv_lhs => rw [← e s]
  rw [emb_mk, UltraPower.mk_congr late (const.mono fun _ => And.right), ← map_mul, ← map_mul, ← map_mul, UltraPower.mk_eq_mk]
  exact Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun η pos => (k η pos).mono fun _ k => by simpa using k.2 ⟨s, i⟩

end FormsAsCovers.Rate
