import Gln.GaussianModel.QuaternionForms.Disc.Comparison.ChartRules
import Gln.GaussianModel.QuaternionForms.Disc.Comparison.SeriesTimesConstant
import Gln.GaussianModel.QuaternionForms.Disc.Comparison.BorelRules

noncomputable section
namespace QuaternionForms.DiscComparison
open GaussianFoundations.Laurent Set Function MeasureTheory
open scoped Pointwise

variable {F F' D : Type} [VField F] [VField F'] [VComplete F] [VComplete F'] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  {S : Scaling F D} {S' : Scaling F' D} {r : ℝ}

namespace Chart

variable (Δ : QuaternionForms.Disc S) {U : Space F'} {c : Const F →ᵣ 𝒪 F'} {y : Point c} (Γ : Chart Δ.toSeriesSpace U y) {J : (D → ℝ) → Jets U} (t : 0 ≤ r)
  (j : ∀ P, IsProfile P → (J P).ker = Γ.ker (borel Δ (r • P))) {g h : 𝔖} {A B C P : D → ℝ}
include t j

theorem symmetry (a : g • U.sites ⫫ h • U.sites) (l : IsProfile P) :
    U.subst g h (J P).ker ⊑ flip '' U.subst h g (J (adjointProfile P)).ker ∧ flip '' U.subst h g (J (adjointProfile P)).ker ⊑ U.subst g h (J P).ker := by
  have n : (0 : Fin 2) ≠ 1 := by simp
  obtain ⟨q, e, f⟩ := Frame.exists_perm₂ (perm_apart n Γ.sites Γ.sites) a
  rw [← Space.smul_subst (J _).lies e f, ← Space.smul_subst (J _).lies f e, ← smul_flip, j _ l, j _ l.adj]
  have u := Γ.corr_copy_subst_ker n (isKernel_borel Δ (l.smul t))
  have v := (Γ.corr_copy_subst_ker n.symm (isKernel_borel Δ (l.adj.smul t))).flip
  rw [flip_vecs₂] at v
  refine ⟨(u.included v ((included_vecs₂ n).2 ?_)).smul q, (v.included u ((included_vecs₂ n).2 ?_)).smul q⟩
  · rw [show r • adjointProfile P = adjointProfile (r • P) by ext; simp [adjointProfile, mul_left_comm]]; exact borel_adj Δ n (l.smul t)
  · rw [show r • P = adjointProfile (r • adjointProfile P) by ext; simp [adjointProfile, mul_left_comm]]; exact borel_adj Δ n.symm (l.adj.smul t)

theorem binomial (d : y.depth ≠ 0) (a : g • U.sites ⫫ h • U.sites) (hA : IsProfile A) (hB : IsProfile B) (hC : IsProfile C) (hP : IsProfile P)
    (l : Inside (composite B C) P) : U.tensor g h (J P).ker (J A).ker ⊑ U.subst g h (J B).ker ∪ U.tensor g h univ (J (A + C)).ker := by
  have n : (0 : Fin 2) ≠ 1 := by simp
  have k {P : D → ℝ} (h : IsProfile P) := isKernel_borel Δ (h.smul t)
  obtain ⟨q, e, f⟩ := Frame.exists_perm₂ (perm_apart n Γ.sites Γ.sites) a
  obtain ⟨B', C', P', l, lB, lC, lP⟩ := exists_fits hB hC hP l
  rw [← Space.smul_subst (J _).lies e f, ← Space.smul_tensor (J _).lies (J _).lies e f,
    ← Space.smul_tensor (X := univ) (.of_fixed (by simp)) (J _).lies e f, ← smul_set_union, j _ hA, j _ hB, j _ hP, j _ (hA.add hC)]
  have u := Γ.corr_copy_tensor_ker d n isKernel_top (k (hA.add hC))
  rw [Δ.ideal_top, top_inf_eq, ker_top] at u
  refine ((Γ.corr_copy_tensor_ker d n (k hP) (k hA)).included ((Γ.corr_copy_subst_ker n (k hB)).union u) ?_).smul q
  rw [← vecs₂_sup n, included_vecs₂ n, smul_add]
  refine borel_binomial Δ n d (hA.smul t) (hB.smul t) (hC.smul t) (hP.smul t) (l.smul r) ?_ ?_ ?_
  all_goals intro σ; rw [Profile.smul_apply, max_eq_left t]; exact mul_le_mul_of_nonneg_left (by apply_assumption) t

end Chart

theorem exists_matches (Δ : QuaternionForms.Disc S) {κ : Const F →ᵣ Const F'} (o : Bijective κ) {y : Point ((𝒪.ofConst F').comp κ)} (b : Bijective y.hom)
    (p : 0 < r) (d : y.depth = .ofReal r) (c : ∀ σ a, S'.int σ (y a) = y (S.int σ a)) : ∃ Δ' : DiscComparison.Disc S', Δ'.Matches Δ y r⁻¹ := by
  obtain ⟨U, Γ, s, w⟩ := exists_chart Δ.toSeriesSpace o b p d
  have d' : y.depth ≠ 0 := by simpa [d]
  have ap {a} : y a ⫫ U.sites ↔ a ⫫ Δ.frames 0 := s ▸ NHom.apart_iff b.1
  have t := (inv_pos.2 p).le
  have one : Γ.weight * .ofReal r⁻¹ = 1 := by rw [w, ← ENNReal.ofReal_mul p.le]; simp [p.ne']
  have coe (P : Profile D) : r⁻¹ • ⇑P = ⇑(r⁻¹ • P) := by ext; simp [t]
  have k {P : D → ℝ} (h : IsProfile P) := isKernel_borel Δ (h.smul t)
  have jets {P} (h : IsProfile P) : ∃ J : Jets U, J.ker = Γ.ker (borel Δ (r⁻¹ • P)) := by
    obtain ⟨f, _, _, _, l, e, -, B⟩ := (k h).exists_division
    obtain ⟨M, m⟩ := (h.smul t).exists_le
    have : IsLat (𝒪 F') (_ ⧸ Γ.ker (borel Δ (r⁻¹ • P))) :=
      Split.isLat _ (by rw [← e, RIdeal.push_img]; exact (B _ _ y d').1) (C_mem_stab (k h) _ (NHom.apart _ Γ.apart))
    refine exists_jets (Γ.S.open_at Γ.apart (k h) (fun s => (Δ.exists_X_pow_mem M s).imp fun _ n =>
      SetLike.le_def.1 (sup_le_sup_right ((borel_coe Δ M).ge.trans (borel_anti Δ (isProfile M) (h.smul t) m)) _) n) d')
      (fun g i φ m => ?_) (b.2.forall.2 fun a i φ m => ?_)
    · have := (Split.smul_pull (g := g) _).le (smul_mem_smul_set m)
      have i : ∀ s ∈ range (Δ.frames 0), g s = s := forall_mem_range.2 (Frame.smul_eq_iff.1 (s ▸ i))
      rwa [Split.smul_map, Γ.lies.fixed i, ← e, RIdeal.push_img, RIdeal.copy_img, ← map_smul, (lies_prod.1 l).1.fixed i, ← RIdeal.push_img, e] at this
    · refine (Split.mem_pull _).2 fun j => ?_
      obtain ⟨g, m, e⟩ := (mem_push_iff (series_bijective b).2).1 ((Split.mem_pull _).1 m j)
      rw [Γ.act (ap.1 i), ← e]
      simpa [SeriesSpace.actOver_apply] using RIdeal.mem_push y.hom.series ((k h).stable (apart_of_frames (ap.1 i)) g m)
  obtain ⟨J, j⟩ : ∃ J : (D → ℝ) → Jets U, ∀ P, IsProfile P → (J P).ker = Γ.ker (borel Δ (r⁻¹ • P)) := by
    have := (jets (isProfile 0)).nonempty
    choose! J j using @jets
    exact ⟨@J, @j⟩
  have shift {P} (h : IsProfile P) τ : ∀ φ ∈ (J P).ker, S'.int τ ∘ φ ∈ (J (shift P τ)).ker := by
    rw [j _ h, j _ (h.shift τ)]
    refine fun φ m => (Split.mem_pull _).2 fun i => ?_
    obtain ⟨f, m, e⟩ := (mem_push_iff (series_bijective b).2).1 ((Split.mem_pull _).1 m i)
    rw [show r⁻¹ • shift P τ = shift (r⁻¹ • P) τ from rfl]
    convert RIdeal.mem_push y.hom.series (borel_shift Δ (h.smul t) τ (RIdeal.mem_push _ m)) using 1
    ext n : 1
    rw [coeff_ser, NHom.coeff_series₁, NHom.coeff_series₁, ← c, ← NHom.coeff_series₁, e, coeff_ser]
    refine congrFun (Eq.trans (DFunLike.congr_fun (Row.ext ?_) _) (Row.map_apply _ (S'.int τ).toRingHom)) n
    simp
  refine ⟨⟨b.2.forall.2 fun a => ?_, U, J, fun {P} h a => ?_, fun {P} h τ => ?_, fun {P Q} h l => ?_, Γ.symmetry Δ t j,
    Γ.binomial Δ t j d'⟩, b.2, d', c, Γ, one, fun P => (j _ (isProfile P)).trans (by rw [coe, borel_coe])⟩
  · obtain ⟨e, m, h⟩ := Δ.residue a
    exact ⟨κ (.mk e m), by simp, by simpa using (y.hom.rks_zero_depth d' (a - 𝒪.ofConst F (.mk e m))).trans h⟩
  · obtain ⟨f, m⟩ : ∃ f, Chart.Means Δ.toSeriesSpace y a f := by
      induction a with
      | x a h => obtain ⟨a, rfl⟩ := b.2 a; exact ⟨_, .fst h (ap.1 h)⟩
      | y a h => obtain ⟨a, rfl⟩ := b.2 a; exact ⟨_, .snd h (ap.1 h)⟩
      | add _ _ h k => exact ⟨_, h.choose_spec.add k.choose_spec⟩
      | mul _ _ h k => exact ⟨_, h.choose_spec.mul k.choose_spec⟩
    obtain ⟨g, i⟩ := exists_apart_copy f Δ.frames
    rw [j _ h, Γ.len_eq b d' (k h) m, ← len_pair_copy (k h) m.apart (i.symm.apply 0).symm, len_borel Δ (h.smul t) i,
      ← lintegral_const_mul' _ _ (by simp [d]), ← lintegral_const_mul' _ _ (by simp [w])]
    refine lintegral_congr fun σ => ?_
    rw [m.value (p := S.move σ (.id F)) (q := .id F) y.hom (c σ) fun _ => rfl, y.hom.len_depth (.inl d'), map_smul, 𝒪.coe_smul, len_smul,
      Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul t, ← one_mul (ENNReal.ofReal (P σ) * _), ← one]
    ring
  · refine subset_antisymm (forall_mem_image.2 (shift h τ)) fun φ m => ⟨S'.int τ⁻¹ ∘ φ, ?_, by ext; simp⟩
    convert shift (h.shift τ) τ⁻¹ φ m; ext; simp [DiscComparison.shift]
  · rw [j _ h, j _ l, j _ (h.sup l), show r⁻¹ • (P ⊔ Q) = r⁻¹ • P ⊔ r⁻¹ • Q from funext fun _ => mul_max_of_nonneg _ _ t, borel_sup Δ (h.smul t) (l.smul t),
      ← Submodule.coe_inf, Chart.ker, Chart.ker, Chart.ker, ← Split.pull_inf]
    congr 2
    exact Submodule.ext ((series_bijective b).2.forall.2 (by simp [apply_mem_push (series_bijective b)]))

end QuaternionForms.DiscComparison
