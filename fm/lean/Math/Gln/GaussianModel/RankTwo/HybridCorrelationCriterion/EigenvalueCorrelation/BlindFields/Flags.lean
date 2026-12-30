import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.BlindFields.TypicalStates
import Gln.GaussianModel.RankTwo.Algebraicity.DeFinetti.Main

noncomputable section
namespace RankTwoForms.Hybrid.EigenvalueCorrelation.BlindTypicalPointUltraproduct
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass GaussianFoundations.Flag Filter Topology Algebraicity₂ Algebraicity₂.DeFinettiTheory

variable {K F M : Ground} {e : K.Hom F} {j : F.Hom M} (gal : j.emb.range.IsGalois) {Ω : Lin} [Tensor Ω] [Complete Ω] {f : SitedFieldEmbedding M.k Ω} {Y : Ω.Sub Unit}
include gal

theorem exists_flag (h : Averaged e.emb (f.comp j.emb) Y) (big : 1 / 2 ≤ rk Y) :
    ∃ S : Set Site, S.Countable ∧ ∀ P : Spins, S ⊆ P.sites {0} → ∀ (tests : Finset (ℕ × M.k.Sub Unit)), ∀ ε > 0,
      ∃ (Q : Residue (j.comp e)) (x : RankOneConstantFlag Q.Ω.k), IsLimit Q ∧ (∀ t, On (P.sites {0}) (x t) ∧ Q.near.emb.range (x t)) ∧ x.mean = rk Y ∧ Varies x (1 + ε) ∧
        ∀ t ∈ tests, (copySum P (ind Y) t.1).meanOn (f t.2) - ε ≤ (copySum P x t.1).meanOn (Q.far.emb t.2) := by
  obtain ⟨S, s, h⟩ := exists_state gal h big
  refine ⟨S, s, fun P l tests ε ε0 => ?_⟩
  have small (d : ℕ) : ∀ᶠ δ in 𝓝 0, ‖remainder (δ * 3) d‖ ≤ ε / 3 * ‖δ‖ :=
    (((((hasDerivAt_id (0 : ℝ)).mul_const 3).const_add 1).pow d).isLittleO.def (by positivity : 0 < ε / 3)).mono fun δ k => by
      convert k using 2 <;> simp [remainder]; ring
  obtain ⟨δ, rem, δ0, lt⟩ := (((tests.eventually_all.2 fun t _ => small t.1).filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (lt_min ε0 (by simp : (0 : ℝ) < 1 / 3)))).exists
  rw [lt_min_iff] at lt
  replace h := h P l tests δ δ0
  have a0 : 0 < (1 + δ * rk Y)⁻¹ := by positivity
  have sum := inv_inv (1 + δ * rk Y)
  generalize (1 + δ * rk Y)⁻¹ = a at h a0 sum
  obtain ⟨η, err, pos⟩ := ((tests.eventually_all.2 fun t _ => Ioo_mem_nhdsGT (by positivity : 0 < ε / 3 * δ * a ^ t.1)).and self_mem_nhdsWithin).exists
  obtain ⟨Q, ρ, lim, st, ratio, le⟩ := h η pos
  let x := δ⁻¹ • (a⁻¹ • img Q.near.emb.toEmb ρ).shift (-1)
  have q t : x t = Q.near.emb (ρ ((t * δ + 1) * a)) := by simp [x, Flag.smul_apply, δ0, a0]
  have mean : x.mean = rk Y := by
    rw [mean_smul _ (by positivity), mean_shift, mean_smul _ (by positivity), (Map.isEmb_ofEmb _).mean, st.mean, sum]; simp [δ0.ne']
  have var : Varies x (1 + δ) := fun s t l => (ratio ((t * δ + 1) * a)).symm.imp (fun k => by
    have top : x ((t - 1) / (1 + δ)) = ⊤ := by rw [q, ← Lax.map_top Q.near.emb.toLax, ← k]; congr 2; field_simp; ring
    have one : (t - 1) / (1 + δ) ≤ 1 := le_trans (by simpa [mean] using Shadow.le_meanOn_sub bot_le top.ge) (rk_le_one Y)
    refine top_unique (top ▸ x.antitone ?_)
    rw [div_le_one (by positivity)] at one; rw [le_div_iff₀ (by positivity)]; nlinarith) fun k => by simp [q, k]
  refine ⟨Q, x, lim, fun t => q t ▸ ⟨SitedFieldEmbedding.on _ (st.on _), SitedFieldEmbedding.range_self ..⟩, mean, fun s t l => var s t (by linarith), fun t m => ?_⟩
  have a₁ := meanOn_state (P := P) ((var.lawSupportedIn_of_varies .id).mono (by rw [Flag.map_id, mean]; gcongr <;> linarith [rk_le_one Y])) a0 δ0.le (by linarith) t.1 (Q.far.emb t.2)
  have a₂ := meanOn_state (P := P) ((Shadow.lawSupportedIn_ind Y).mono (by gcongr <;> simp)) a0 δ0.le (by linarith) t.1 (f t.2)
  rw [show state a δ x = img Q.near.emb.toEmb ρ from GaussianFoundations.Flag.ext fun t => by simp [state, Flag.smul_apply, δ0, a0, q, δ0.ne', a0.ne']] at a₁
  simp only [Emb.rk_eq, abs_le] at a₁ a₂
  replace le := div_le_div_of_nonneg_right (le t m) (pow_pos a0 t.1).le
  replace rem := (le_abs_self _).trans (rem t m)
  rw [sub_div] at le; rw [Real.norm_of_nonneg δ0.le] at rem
  exact le_of_mul_le_mul_left (by linarith [(div_lt_iff₀ (by positivity)).2 (err t m).2]) δ0

theorem exists_single (h : Y ∈ closure {Y | Averaged e.emb (f.comp j.emb) Y}) (big : 1 / 2 < rk Y) :
    ∃ Q : Residue (j.comp e), IsLimit Q ∧ ∃ x, Single f Q.far.emb Q.near.emb.range Y x := by
  obtain ⟨X, m, t⟩ := mem_closure_iff_seq_limit.1 ((isOpen_lt continuous_const continuous_rk).inter_closure ⟨big, h⟩)
  choose S s h using fun n => exists_flag gal (m n).2 (le_of_lt (m n).1)
  obtain ⟨T, n, o⟩ := exists_on Y
  obtain ⟨P, q, -⟩ := exists_spins (n.union (Set.countable_iUnion s)) Set.countable_empty
  choose Q x lim mem mean var le using fun p : ℕ × Finset _ =>
    h p.1 P (q ▸ (Set.subset_iUnion S _).trans Set.subset_union_right) p.2 (1 / (p.1 + 1)) (by positivity)
  obtain ⟨𝒰, l⟩ := Ultrafilter.exists_le (atTop ×ˢ atTop : Filter (ℕ × Finset (ℕ × M.k.Sub Unit)))
  have zero := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_fst.mono_left l)
  replace t := t.comp (tendsto_fst.mono_left l)
  obtain ⟨y, k⟩ := exists_limit (.of_forall mem) (fun r l => (zero.eventually_le_const (sub_pos.2 l)).mono fun p k s t l => var p s t (by dsimp at k; linarith))
    ((tendsto_rk t).congr fun p => (mean p).symm)
  refine ⟨_, .uprod 𝒰 lim, y, SitedFieldEmbedding.range_uprod (𝒰 := 𝒰) (fun p => (Q p).near.emb) ▸ k (q ▸ On.inl o) rfl fun d Z => ⟨_, _, inferInstance, rfl, ?_,
    ((tendsto_snd.mono_left l).eventually (eventually_mem_finset (d, Z))).mono fun p => le p _⟩⟩
  have : Continuous (ind : Ω.Sub Unit → _) := continuous_iff_continuousAt.2 fun Y => Converges.tendsto <| .of_le
    (Continuous.tendsto' (f := fun X => √(dist X Y)) (by fun_prop) _ _ (by simp)) (.of_forall fun _ => (d2_ind ..).le)
  simpa using ((Continuous.tendsto (f := fun Y => (copySum P (ind Y) d).meanOn (f Z)) (by fun_prop) _).comp t).sub zero

theorem exists_all {Q : Residue (j.comp e)} (h : Dense {Y | Averaged e.emb (Q.far.emb.comp j.emb) (Q.near.emb Y)}) : ∃ Q' : Residue (j.comp e), IsLimit Q' ∧
    ∀ Y, Q.near.emb.range Y → ∃ x, Single Q.far.emb Q'.far.emb Q'.near.emb.range Y x := by
  have (A : Finset (Q.N.k.Sub Unit)) : ∃ Q' : Residue (j.comp e), IsLimit Q' ∧
      ∀ Y ∈ A, ∃ x, Single Q.far.emb Q'.far.emb Q'.near.emb.range (Q.near.emb Y) x := by
    obtain ⟨Y, m, big, k⟩ := exists_packed (H := Q.near.emb.range) (j.comp e).emb (fun _ _ X => Q.comm_apply X ▸ SitedFieldEmbedding.range_self ..)
      (by rintro _ ⟨Y, -, rfl⟩; exact Q.near.emb.range_self Y) (A.finite_toSet.image fun Y => ⟨Q.near.emb Y⟩)
    obtain ⟨Y, rfl⟩ := Q.near.emb.range_apply.1 m
    obtain ⟨Q', lim, y, s⟩ := exists_single gal (map_mem_closure Q.near.emb.continuous (h Y) fun _ => id) big
    obtain ⟨x, p⟩ := k (G := Q'.near.emb.range) (fun _ _ X => Q'.comm_apply X ▸ SitedFieldEmbedding.range_self ..) s
    exact ⟨Q', lim, fun Y m => ⟨_, p.single ⟨Y, m, rfl⟩⟩⟩
  choose Q' lim k using this
  refine ⟨_, .uprod (.of atTop) lim, fun Y m => ?_⟩
  obtain ⟨Y, rfl⟩ := Q.near.emb.range_apply.1 m
  exact SitedFieldEmbedding.range_uprod (𝒰 := .of atTop) (fun A => (Q' A).near.emb) ▸ Single.ulim (((eventually_mem_finset Y).filter_mono (Ultrafilter.of_le _)).mono (k · Y))

end RankTwoForms.Hybrid.EigenvalueCorrelation.BlindTypicalPointUltraproduct
