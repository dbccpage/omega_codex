import Gln.GaussianModel.QuaternionForms.Cover.SeriesSpace
import Gln.GaussianModel.QuaternionForms.Disc.Configurations.Theorems

noncomputable section
namespace QuaternionForms.Covering
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped PowerSeries

variable {F N ι : Type} [VField F] [VField N] {T : SeriesSpace F} {T' : SeriesSpace N} {j : F →ᵥ N} {K : RIdeal (𝒪 F)⟦X⟧}
  {γ : Type*} [MulAction 𝔖 γ] {z : γ}

theorem pair_mem {Q : Subring (Pair F)} (h : ∀ i a, a ⫫ z → ConfigurationRing.var F i a ∈ Q) {a : Pair F} (p : a ⫫ z) : a ∈ Q := by
  have two {a b c : Pair F} (k : ∀ g : 𝔖, g • a ∈ Q → g • b ∈ Q → g • c ∈ Q) :
      (∃ f : Frame, ∀ g : 𝔖, g • f ⫫ z → g • a ∈ Q) → (∃ f : Frame, ∀ g : 𝔖, g • f ⫫ z → g • b ∈ Q) → ∃ f : Frame, ∀ g : 𝔖, g • f ⫫ z → g • c ∈ Q :=
    fun ⟨f, p⟩ ⟨f', q⟩ => (exists_frame (f, f')).imp fun w l g r =>
      have := prod_apart.1 ((Frame.image_range ▸ l.image g).of_frame r.symm).symm; k g (p g this.1) (q g this.2)
  let R : Subring (Pair F) := {
    carrier := {a | ∃ f : Frame, ∀ g : 𝔖, g • f ⫫ z → g • a ∈ Q}
    zero_mem' := by simp
    one_mem' := by simp
    neg_mem' := by simp
    add_mem' := two fun _ => by rw [smul_add]; exact add_mem
    mul_mem' := two fun _ => by rw [smul_mul']; exact mul_mem }
  have var i a : ConfigurationRing.var F i a ∈ R := (exists_frame a).imp fun _ l g r => by rw [← map_smul (ConfigurationRing.var F i).hom]; exact h i _ ((Frame.image_range ▸ l.image g).of_frame r.symm).symm
  obtain ⟨f, k⟩ : a ∈ R := RTensor.mem (c := fun _ : Fin 2 => 𝒪.ofConst F) (Q := R) (fun a => by have := var 0 (𝒪.ofConst F a); rwa [Point.const] at this) var a
  obtain ⟨g, e, r⟩ := p.exists_copy f
  exact e ▸ k g r

theorem pair_eq {m : Pair F →ᵣ Pair N} (e : ∀ i a, a ⫫ z → T'.pair (m (ConfigurationRing.var F i a)) = j.int.series (T.pair (ConfigurationRing.var F i a))) {a} (p : a ⫫ z) :
    T'.pair (m a) = j.int.series (T.pair a) :=
  pair_mem (Q := (T'.pair.toRingHom.comp m.toRingHom).eqLocus (j.int.series.toRingHom.comp T.pair.toRingHom)) e p

theorem smul_push {A B : Type} [NRing A] [NRing B] (φ : A →ᵣ B) (I : RIdeal A) (g : 𝔖) : g • I.push φ = RIdeal.push φ (g • I) := by
  simp only [RIdeal.copy_eq_push]
  rw [RIdeal.push_push φ _ (φ.toRingHom.comp (MulSemiringAction.toRingHom 𝔖 A g)) (by simp), RIdeal.push_push _ φ (φ.toRingHom.comp (MulSemiringAction.toRingHom 𝔖 A g))]
  simp

variable [VComplete F] [VComplete N]

theorem measure_map [Nominal γ] (k : T.IsKernel K) (k' : T'.IsKernel (K.push j.int.series)) {m : Pair F →ᵣ Pair N}
    (e : ∀ a, a ⫫ z → T'.pair (m a) = j.int.series (T.pair a)) (d : ∀ a, m (ConfigurationRing.var F 1 a) = ConfigurationRing.var N 1 (j.int a)) :
    (T'.measure (K.push j.int.series)).map (Pt.comap m) = T.measure K := by
  have := k'.regular_measure
  have := regular_map (μ := T'.measure (K.push j.int.series)) (Pt.continuous_comap m)
  refine (k.measure_eq (z, T.frames, T'.frames) ((ae_map_iff (Pt.measurable_comap m).aemeasurable
    (isClosed_eq (Point.continuous_depthAt _) continuous_const).measurableSet).2 (k'.ae_depth.mono fun p h => ?_)) fun a p => ?_).symm
  · have := j.int.depth_comp ((ConfigurationRing.var N 1).map p.hom).hom (by simp)
    rw [j.depth_int, mul_one] at this
    rw [Point.depthAt_comap]
    exact .trans (congrArg NHom.depth (NHom.ext (ψ := ((ConfigurationRing.var N 1).map p.hom).hom.comp j.int) fun a => congrArg p.hom (d a))) (this.trans h.2)
  simp only [apart_prod] at p
  rw [← len_push k j, ← e a p.1, k'.len_eq (m.apart p.2.2), lintegral_map (by fun_prop) (Pt.measurable_comap m)]
  · rfl
  refine pair_mem (Q := (RIdeal.stab K).comap T.pair.toRingHom) (Fin.forall_fin_two.2 ⟨fun a q => ?_, fun a q => ?_⟩) p.2.1
  · simpa [T.pair_fst (q.symm.apply 0).symm] using k.stable (T.apart_frame q)
  · obtain ⟨f, -, -, -, -, rfl, -⟩ := k.exists_division
    simpa [T.pair_snd (q.symm.apply 0).symm] using mem_stab_of_apart (Series.C_apart₁ (k.lies.of_frame (T.apart_frame q))).symm

namespace Extends
variable (h : Extends T T' j)
include h

theorem isKernel (k : T.IsKernel K) : T'.IsKernel (K.push j.int.series) :=
  ⟨(k.lies.mono (Frame.lies_iff.1 h.lies)).of fun g e => by rw [smul_push, e], h.stable k, let ⟨_, _, _, B⟩ := exists_basis k; ⟨_, _, _, B j⟩⟩

theorem exists_hom : ∃ ψ : MvPowerSeries (Fin 2) (𝒪 F) →+* MvPowerSeries (Fin 2) (𝒪 N), ∀ {K}, T.IsKernel K → ∃ f f', img f = K ∧ img f' = K.push j.int.series ∧
    Lies (range (T.frames 0)) f ∧ Lies (range (T'.frames 0)) f' ∧ ∀ i : Fin 2, T'.subst i (.pt (.id N)) f' = ψ (T.subst i (.pt (.id F)) f) ∧
      ∀ k ≠ i, T'.subst i (.var k : Arg 2 (𝒪.ofConst N)) f' = ψ (T.subst i (.var k : Arg 2 (𝒪.ofConst F)) f) := by
  obtain ⟨g₀, p, q⟩ := Frame.exists_perm₁ (a := (T.frames 0).snd) (b := (T'.frames 0).snd) (x := T.frame) (by rw [← T.frames_zero_fst]; exact Frame.snd_apart_fst)
    (h.lies.of_frame (by rw [← T'.frames_zero_fst]; exact Frame.snd_apart_fst))
  have fix {α : Type} [MulAction 𝔖 α] {x : α} {f : Frame} {g g' : 𝔖} (l : Lies (range f) x) (e : g • f = g' • f) : g • x = g' • x :=
    l.congr (forall_mem_range.2 (Frame.smul_eq_iff.1 e))
  have l : Lies (range (T'.frames 0)) (g₀ • T.frames 0) := (Frame.lies _).of fun g e => Frame.ext_parts
    (by simpa only [← Frame.smul_fst, T.frames_zero_fst, p, one_smul] using fix (g := g) (g' := 1) h.lies (by rw [one_smul, ← T'.frames_zero_fst, Frame.smul_fst, e]))
    (by rw [← Frame.smul_snd, ← Frame.smul_snd, q, Frame.smul_snd, e])
  have l' i : Lies (range (T'.frames i)) (T'.perm i • g₀ • T.frames 0) := by simpa only [Frame.image_range, T'.perm_frames] using l.image (T'.perm i)
  obtain ⟨g, -, e⟩ := Frame.exists_perm (a := fun i : Fin 2 => T.frames i) (b := fun i => T'.perm i • g₀ • T.frames 0) (x := ())
    (fun _ _ n => T.frames_apart (Fin.val_injective.ne n))
    (fun _ _ n => (l' _).of_frame ((l' _).of_frame (T'.frames_apart (Fin.val_injective.ne n.symm))).symm) (fun _ => apart_unit) fun _ => apart_unit
  have mv {α : Type} [MulAction 𝔖 α] {x : α} (l : Lies (range (T.frames 0)) x) (i : Fin 2) : T'.perm i • g₀ • x = g • T.perm i • x := by
    simpa only [mul_smul] using fix (g := T'.perm i * g₀) (g' := g * T.perm i) l (by simp only [mul_smul, T.perm_frames, e])
  let ψ := (MulSemiringAction.toRingHom 𝔖 (MvPowerSeries (Fin 2) (𝒪 N)) g).comp j.int.series.toRingHom
  refine ⟨ψ, fun k => ?_⟩
  obtain ⟨f, _, _, _, o, rfl, -⟩ := k.exists_division
  replace o := (lies_prod.1 o).1
  have o' : Lies (range (T'.frames 0)) (g₀ • f) := (Frame.image_range ▸ o.image g₀).mono (Frame.lies_iff.1 l)
  refine ⟨f, j.int.series (g₀ • f), rfl, ?_, o, NHom.lies _ o', fun i => ?_⟩
  · rw [← RIdeal.push_img, ← RIdeal.copy_img, fix (g' := 1) k.lies (by simpa using p), one_smul]
  have key (y : Arg 2 (𝒪.ofConst F)) (y' : Arg 2 (𝒪.ofConst N))
      (r : ∀ n, T'.arg y' (j.int (g • T.perm i • MvPowerSeries.coeff n f)) = ψ (T.arg y (T.perm i • MvPowerSeries.coeff n f))) :
      T'.subst i y' (j.int.series (g₀ • f)) = ψ (T.subst i y f) := by
    change (T'.arg y').subst _ (T'.perm i • _) = g • j.int.series ((T.arg y).subst _ (T.perm i • f))
    rw [← map_smul, mv o]
    refine MvPowerSeries.ext fun n => ?_
    simp only [Act.subst_apply, Series.coeff_subst, Series.coeff_copy, NHom.coeff_series, Act.coe_toNonUnitalRingHom, r, map_sum, Finset.smul_sum]; rfl
  refine ⟨key _ _ (by simp [SeriesSpace.arg, ψ]), fun k d => key _ _ fun n => ?_⟩
  have z : (T'.perm k)⁻¹ • g • T.perm i • MvPowerSeries.coeff n f ⫫ T'.frame := by
    have := (Series.lies_coeff o' n).image (T'.perm i)
    rw [Frame.image_range, T'.perm_frames, Series.coeff_copy, mv (Series.lies_coeff o n)] at this
    rw [← smul_apart_smul (g := T'.perm k), smul_inv_smul, ← T'.frames_zero_fst, Frame.smul_fst, T'.perm_frames]
    exact Frame.apart_fst (this.of_frame (T'.frames_apart (Fin.val_injective.ne d))).symm
  have a : Lies (range T.frame) (T.actOver (𝒪.ofConst F)) := T.lies.of (by simp +contextual [SeriesSpace.actOver])
  have := mv (a.mono (by rw [← T.frames_zero_fst]; exact range_subset_iff.2 fun _ => mem_range_self _)) k
  rw [fix (g := g₀) (g' := 1) a (by simpa using p), one_smul] at this
  change Series.inVar k ((T'.perm k • T'.actOver _) _) = g • j.int.series (Series.inVar k ((T.perm k • T.actOver _) _))
  rw [Act.smul_apply, ← map_smul j.int, h.act z, ← map_smul j.int.series, ← Act.smul_apply, this, Act.smul_apply_smul]; simp

end QuaternionForms.Covering.Extends
