import Gln.GaussianModel.RankTwo.Algebraicity.DeFinetti.LargeNumbers
import Gln.GaussianModel.RankTwo.Algebraicity.DeFinetti.DegenerationLimits
import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.Main
import Gln.GaussianModel.Foundations.Nullstellensatz.Hensel.Main
import Gln.GaussianModel.Foundations.Nullstellensatz.Imaginaries.SeparablyClosed

noncomputable section
namespace RankTwoForms.Algebraicity₂.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass GaussianFoundations.Flag Filter Topology Surf
open scoped RealInnerProductSpace

variable {K F C M : Ground} {e : K.Hom F} {i : K.Hom C} {τ : C.Hom M} {j : F.Hom M} {D : M.S.Prim} {E : C.S.Prim} {I : Type}

theorem isTrue_prim {D : F.S.Prim} (h : IsTrue D) (j : F.Hom M) : IsTrue (j.prim D) := h.imp fun _ n => ⟨j.change.nef n.1, map_neg j.prim D ▸ j.change.nef n.2⟩

namespace Component
variable (c : Component τ D E) (𝒰 : Ultrafilter I)
include c

theorem blind_inner_prim_eq_zero_ultralimit {Q : I → Residue τ} (h : ∀ n, (Q n).BlindNearClassesOrthogonal (D - τ.prim E)) {U W} (u : C.S.IsChange U (.ulim 𝒰 fun n => (Q n).base.emb))
    (v : U.IsChange W (.uprod 𝒰 fun n => (Q n).near.emb)) (w : M.S.IsChange W (.ulim 𝒰 fun n => (Q n).far.emb)) (V) : ⟪v.prim V, w.prim (D - τ.prim E)⟫ = 0 :=
  Gauss.blind_inner_eq_zero_ultraproduct (g := τ) (D := E) (by simpa using c.isTrue) 𝒰 (fun n => ⟨_, _, _, (Q n).comm⟩) h u v w V

theorem uprod {Q : I → Residue τ} (h : ∀ n, (Q n).BlindNearClassesOrthogonal (D - τ.prim E)) : (Residue.uprod 𝒰 Q).BlindNearClassesOrthogonal (D - τ.prim E) :=
  c.blind_inner_prim_eq_zero_ultralimit 𝒰 h (Residue.uprod 𝒰 Q).base.change (Residue.uprod 𝒰 Q).near.change (Residue.uprod 𝒰 Q).far.change

theorem upow [Unbounded (𝒰 : Filter I)] : Component (τ.upow 𝒰) ((M.diag 𝒰).prim D) ((C.diag 𝒰).prim E) := by
  refine ⟨?_, isTrue_prim c.isTrue _, fun V => ?_⟩
  · have := theorem89Closed 𝒰 _ (fun _ => rich_top) _ (FieldUltraproduct.ultra 𝒰 fun _ => C.k) fun _ M g _ _ _ => M.j.range_apply.1 (c.closed.2 _ M.j ⊤ g.top trivial)
    simpa only [show (SitedFieldEmbedding.id (FieldUltrapower 𝒰 C.k)).range = ⊤ from top_unique fun _ _ X _ => (SitedFieldEmbedding.id _).range_self X] using
      Imaginaries.isClosure_range IsRich.out this (.id _)
  rw [square_prim, ← map_sub]
  exact c.blind_inner_prim_eq_zero_ultralimit 𝒰 (Q := fun _ => ⟨C, M, C.id, τ, M.id, rfl⟩) (fun _ V => (congrArg _ (M.id.change.prim_id _)).trans (c.orth V))
    (C.diag 𝒰).change (τ.upow 𝒰).change (M.diag 𝒰).change V

variable [BlindUltrapowerModulePoints] (comm : τ.comp i = j.comp e) {Ω : Lin} [Tensor Ω] [Complete Ω] {f : SitedFieldEmbedding F.k Ω} {Y : Ω.Sub Unit}
include comm

theorem exists_flag (h : Averaged e.emb f Y) (big : 1 / 2 ≤ rk Y) :
    ∃ S : Set Site, S.Countable ∧ ∀ P : Spins, S ⊆ P.sites {0} → ∀ (tests : Finset (ℕ × F.k.Sub Unit)), ∀ ε > 0,
      ∃ (Q : Residue τ) (x : RankOneConstantFlag Q.Ω.k), Q.BlindNearClassesOrthogonal (D - τ.prim E) ∧ (∀ t, On (P.sites {0}) (x t) ∧ Q.near.emb.range (x t)) ∧ x.mean = rk Y ∧ Varies x (1 + ε) ∧
        ∀ t ∈ tests, (copySum P (ind Y) t.1).meanOn (f t.2) - ε ≤ (copySum P x t.1).meanOn (Q.far.emb (j.emb t.2)) := by
  obtain ⟨S, s, h⟩ := exists_state comm (c.upow _) h big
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
  obtain ⟨Q, ρ, blind, st, ratio, le⟩ := h η pos
  let x := δ⁻¹ • (a⁻¹ • img Q.near.emb.toEmb ρ).shift (-1)
  have q t : x t = Q.near.emb (ρ ((t * δ + 1) * a)) := by simp [x, Flag.smul_apply, δ0, a0]
  have mean : x.mean = rk Y := by
    rw [mean_smul _ (by positivity), mean_shift, mean_smul _ (by positivity), (Map.isEmb_ofEmb _).mean, st.mean, sum]; simp [δ0.ne']
  have var : Varies x (1 + δ) := fun s t l => (ratio ((t * δ + 1) * a)).symm.imp (fun k => by
    have top : x ((t - 1) / (1 + δ)) = ⊤ := by rw [q, ← Lax.map_top Q.near.emb.toLax, ← k]; congr 2; field_simp; ring
    have one : (t - 1) / (1 + δ) ≤ 1 := le_trans (by simpa [mean] using Shadow.le_meanOn_sub bot_le top.ge) (rk_le_one Y)
    refine top_unique (top ▸ x.antitone ?_)
    rw [div_le_one (by positivity)] at one; rw [le_div_iff₀ (by positivity)]; nlinarith) fun k => by simp [q, k]
  refine ⟨Q, x, blind, fun t => q t ▸ ⟨SitedFieldEmbedding.on _ (st.on _), SitedFieldEmbedding.range_self ..⟩, mean, fun s t l => var s t (by linarith), fun t m => ?_⟩
  have a₁ := meanOn_state (P := P) ((var.lawSupportedIn_of_varies .id).mono (by rw [Flag.map_id, mean]; gcongr <;> linarith [rk_le_one Y])) a0 δ0.le (by linarith) t.1 (Q.far.emb (j.emb t.2))
  have a₂ := meanOn_state (P := P) ((Shadow.lawSupportedIn_ind Y).mono (by gcongr <;> simp)) a0 δ0.le (by linarith) t.1 (f t.2)
  rw [show state a δ x = img Q.near.emb.toEmb ρ from GaussianFoundations.Flag.ext fun t => by simp [state, Flag.smul_apply, δ0, a0, q, δ0.ne', a0.ne']] at a₁
  simp only [Emb.rk_eq, abs_le] at a₁ a₂
  replace le := div_le_div_of_nonneg_right (le t m) (pow_pos a0 t.1).le
  replace rem := (le_abs_self _).trans (rem t m)
  rw [sub_div] at le; rw [Real.norm_of_nonneg δ0.le] at rem
  exact le_of_mul_le_mul_left (by linarith [(div_lt_iff₀ (by positivity)).2 (err t m).2]) δ0

theorem exists_single (h : Y ∈ closure {Y | Averaged e.emb f Y}) (big : 1 / 2 < rk Y) :
    ∃ Q : Residue τ, Q.BlindNearClassesOrthogonal (D - τ.prim E) ∧ ∃ x, Single f (Q.far.emb.comp j.emb) Q.near.emb.range Y x := by
  obtain ⟨X, m, t⟩ := mem_closure_iff_seq_limit.1 ((isOpen_lt continuous_const continuous_rk).inter_closure ⟨big, h⟩)
  choose S s h using fun n => c.exists_flag comm (m n).2 (le_of_lt (m n).1)
  obtain ⟨T, n, o⟩ := exists_on Y
  obtain ⟨P, q, -⟩ := exists_spins (n.union (Set.countable_iUnion s)) Set.countable_empty
  choose Q x blind mem mean var le using fun p : ℕ × Finset _ =>
    h p.1 P (q ▸ (Set.subset_iUnion S _).trans Set.subset_union_right) p.2 (1 / (p.1 + 1)) (by positivity)
  obtain ⟨𝒰, l⟩ := Ultrafilter.exists_le (atTop ×ˢ atTop : Filter (ℕ × Finset (ℕ × F.k.Sub Unit)))
  have zero := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_fst.mono_left l)
  replace t := t.comp (tendsto_fst.mono_left l)
  obtain ⟨y, k⟩ := exists_limit (.of_forall mem) (fun r l => (zero.eventually_le_const (sub_pos.2 l)).mono fun p k s t l => var p s t (by dsimp at k; linarith))
    ((tendsto_rk t).congr fun p => (mean p).symm)
  refine ⟨_, c.uprod 𝒰 blind, y, SitedFieldEmbedding.range_uprod (𝒰 := 𝒰) (fun p => (Q p).near.emb) ▸ k (q ▸ On.inl o) rfl fun d Z => ⟨_, _, inferInstance, rfl, ?_,
    ((tendsto_snd.mono_left l).eventually (eventually_mem_finset (d, Z))).mono fun p => le p _⟩⟩
  have : Continuous (ind : Ω.Sub Unit → _) := continuous_iff_continuousAt.2 fun Y => Converges.tendsto <| .of_le
    (Continuous.tendsto' (f := fun X => √(dist X Y)) (by fun_prop) _ _ (by simp)) (.of_forall fun _ => (d2_ind ..).le)
  simpa using ((Continuous.tendsto (f := fun Y => (copySum P (ind Y) d).meanOn (f Z)) (by fun_prop) _).comp t).sub zero

omit c [BlindUltrapowerModulePoints] in
theorem base_mem (Q : Residue τ) ⦃ι : Type⦄ [Finite ι] (X : K.k.Sub ι) : Q.near.emb.range (Q.far.emb.comp j.emb (e.emb X)) :=
  SitedFieldEmbedding.range_apply _ |>.2 ⟨_, (Q.comm_apply (i.emb X)).trans (congrArg (Q.far.emb <| ·.emb X) comm)⟩

theorem exists_all {Q : Residue e} (h : Q.Averaged) : ∃ Q' : Residue τ, Q'.BlindNearClassesOrthogonal (D - τ.prim E) ∧
    ∀ Y, Q.near.emb.range Y → ∃ x, Single Q.far.emb (Q'.far.emb.comp j.emb) Q'.near.emb.range Y x := by
  have (A : Finset (Q.N.k.Sub Unit)) : ∃ Q' : Residue τ, Q'.BlindNearClassesOrthogonal (D - τ.prim E) ∧
      ∀ Y ∈ A, ∃ x, Single Q.far.emb (Q'.far.emb.comp j.emb) Q'.near.emb.range (Q.near.emb Y) x := by
    obtain ⟨Y, m, big, k⟩ := exists_packed (H := Q.near.emb.range) e.emb (fun _ _ X => Q.comm_apply X ▸ SitedFieldEmbedding.range_self ..)
      (by rintro _ ⟨Y, -, rfl⟩; exact Q.near.emb.range_self Y) (A.finite_toSet.image fun Y => ⟨Q.near.emb Y⟩)
    obtain ⟨Y, rfl⟩ := Q.near.emb.range_apply.1 m
    obtain ⟨Q', blind, y, s⟩ := c.exists_single comm (map_mem_closure Q.near.emb.continuous (h Y) fun _ => id) big
    obtain ⟨x, p⟩ := k (base_mem comm Q') s
    exact ⟨Q', blind, fun Y m => ⟨_, p.single ⟨Y, m, rfl⟩⟩⟩
  choose Q' blind k using this
  refine ⟨_, c.uprod (.of atTop) blind, fun Y m => ?_⟩
  obtain ⟨Y, rfl⟩ := Q.near.emb.range_apply.1 m
  exact SitedFieldEmbedding.range_uprod (𝒰 := .of atTop) (fun A => (Q' A).near.emb) ▸ Single.ulim (((eventually_mem_finset Y).filter_mono (Ultrafilter.of_le _)).mono (k · Y))

end Component

theorem nonempty_degeneration {Q Q' : Residue e} (h : ∀ Y, Q.near.emb.range Y → ∃ x, Single Q.far.emb Q'.far.emb Q'.near.emb.range Y x) :
    Nonempty (Degeneration Q Q') := by
  have base (Q : Residue e) ⦃ι : Type⦄ [Finite ι] (X : K.k.Sub ι) : Q.near.emb.range (Q.far.emb (e.emb X)) := Q.comm_apply X ▸ SitedFieldEmbedding.range_self ..
  obtain ⟨x, p, o⟩ := exists_whole (H := Q.near.emb.range) fun Λ l f =>
    let ⟨Y, m, _, k⟩ := exists_packed e.emb (base Q) l f; (h Y m).elim fun _ => k (base Q')
  have m {ι : Type} [Finite ι] (Y : Q.N.k.Sub ι) : (⟨Q.near.emb Y⟩ : FiniteIndexedSubspace _) ∈ {a | Q.near.emb.range a.val} := SitedFieldEmbedding.range_self ..
  choose y q using fun (ι : Type) [Finite ι] (Y : Q.N.k.Sub ι) => Shadow.exists_img Q'.near.emb.toEmb fun t => Q'.near.emb.range_apply.1 (p.mem _ (m Y) t)
  have step {ι : Type} [Finite ι] (Y : Q.N.k.Sub ι) t : Q'.near.emb (y ι Y t) = x ⟨Q.near.emb Y⟩ t := congrArg (· t) (q ι Y)
  have sc {ι : Type} [Finite ι] (Y : Q.N.k.Sub ι) : (y ι Y).LawSupportedIn (.Icc 0 1) := by
    simpa only [← q, LawSupportedIn, (Map.isEmb_ofEmb _).law] using p.scoresIn _ (m Y)
  refine ⟨@y, sc, fun Y => ?_, fun {_ _ Y _} k t => Q'.near.emb.on_iff.1 (step Y t ▸ o _ _ (m Y) (Q.near.emb.on k) t), fun X => ?_, fun l t => ?_,
    fun {ι _} P Y d Z k => ?_⟩
  · simpa only [← q, (Map.isEmb_ofEmb _).mean, Emb.rk_eq] using p.mean _ (m Y)
  · refine (Map.isEmb_ofEmb Q'.near.emb.toEmb).map_inj.1 ((q ..).trans ?_)
    rw [Q.comm_apply, p.base (base Q X)]; simp [Q'.comm_apply]
  · rw [← Q'.near.emb.le_iff, Hom.map_comap, step, step]; exact p.le_comap _ (m _) _ (m _) _ (Q.near.emb.le_comap l) t
  have e {L Ω : Lin} [Tensor L] [Tensor Ω] [Complete L] [Complete Ω] (σ : SitedFieldEmbedding L Ω) {z : ι → RankOneConstantFlag L} (s : ∀ a, (z a).LawSupportedIn (.Icc 0 1)) Z :
      ∫ t in (0)..d, rk (σ (.pi fun a => copySum P (z a) d t) ⊓ Z) = (piFlag fun a => copySum P (img σ.toEmb (z a)) d).meanOn Z := by
    replace s a := lawSupportedIn_Icc_iff.1 (lawSupportedIn_copySum (P := P) (s a) d)
    rw [meanOn_eq_integral (lawSupportedIn_Icc_iff.2 ⟨?_, fun t l => ?_⟩) d.cast_nonneg] <;> simp [← img_copySum, *]
  rw [e _ fun _ => Shadow.lawSupportedIn_ind _, e _ fun _ => sc _]
  simpa [q] using p.passes ι (Q.near.emb <| Y ·) (m <| Y ·) P (Q.near.emb.on <| k ·) (fun a => o _ _ (m _) (Q.near.emb.on (k a))) d Z

instance [BlindUltrapowerModulePoints] : Blindings where
  out {K F e D} tr no := by
    simp only [Algebraic, not_forall, not_exists] at no
    obtain ⟨C, M, i, τ, j, comm, closed, no⟩ := no
    have : CompleteSpace τ.prim.toLinearMap.range := τ.prim.isometry.isUniformInducing.isComplete_range.completeSpace_coe
    obtain ⟨_, ⟨E, rfl⟩, orth⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := τ.prim.toLinearMap.range) (j.prim D)
    have c : Component τ (j.prim D) E := ⟨closed, isTrue_prim tr j, fun V => orth _ ⟨V, rfl⟩⟩
    have pos : 0 < ‖j.prim D - τ.prim E‖ := norm_sub_pos_iff.2 (Ne.symm (no E))
    refine ⟨_, half_pos pos, fun P l Q h I 𝒰 R r n => ?_⟩
    obtain ⟨B, blind, k⟩ := c.exists_all comm h
    let Q' : Residue e := ⟨_, _, B.base.comp i, B.near, B.far.comp j, (congrArg (·.comp i) B.comm).trans (congrArg B.far.comp comm)⟩
    obtain ⟨x⟩ := nonempty_degeneration (Q := Q.upow 𝒰) (Q' := Q'.upow 𝒰) fun Y => by
      simpa only [Ground.Hom.upow_emb, SitedFieldEmbedding.range_uprod] using! Single.upow (Y := Y) k
    let g := (B.Ω.diag 𝒰).comp B.far
    refine x.blinding (Δ := ‖j.prim D - τ.prim E‖⁻¹ • g.prim (j.prim D - τ.prim E)) (fun V => ?_) (by simp [_root_.norm_smul, -map_sub, pos.ne']) ?_ r n
    · rw [inner_smul_right]
      exact mul_eq_zero_of_right _ (c.blind_inner_prim_eq_zero_ultralimit 𝒰 (fun _ => blind) ((B.N.diag 𝒰).comp B.base).change (B.near.upow 𝒰).change g.change V)
    rw [← Ground.Hom.prim_comp, show (Q'.upow 𝒰).far.comp (F.diag 𝒰) = g.comp j from Ground.Hom.ext (by simp [Q', g]; rfl), Ground.Hom.prim_comp g,
      inner_smul_right, LinearIsometry.inner_map_map, le_inv_mul_iff₀ pos]
    have a := (abs_le.1 (abs_real_inner_le_norm (j.prim (P - D)) (j.prim D - τ.prim E))).1
    have b := real_inner_self_eq_norm_sq (j.prim D - τ.prim E)
    rw [LinearIsometry.norm_map, map_sub, inner_sub_left] at a; rw [inner_sub_left, c.orth] at b
    nlinarith

end RankTwoForms.Algebraicity₂.DeFinettiTheory
