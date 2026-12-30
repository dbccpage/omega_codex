import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Lattice
import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.MeanField

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open _root_.GaussianFoundations.Flag Galois Equiv Set

variable {K L : Lin} [Sited K] [Sited L] {ι : Type} [Finite ι] {T T' U : Set Site} {a b a' b' c : ℝ} {X Z : L.Sub ι}
  {C C' E z : Flag (L.Sub ι)} {d : L.Sub ι → ℝ} {P : L.Sub ι → Prop} {φ : ℝ → ℝ}

namespace Shadow

theorem exists_countable (o : ∀ t, On U (C t)) : ∃ S ⊆ U, S.Countable ∧ ∀ t, On S (C t) :=
  let ⟨S, l, c, o⟩ := On.exists_countable_family fun q : ℚ => o q
  ⟨S, l, c, C.in_of_dense (On.closed S ι) (Rat.denseRange_cast.mono (range_subset_iff.2 o))⟩

theorem meanOn_perm (o : ∀ t, On U (C t)) {g : Perm Site} (f : ∀ s ∈ U, g s = s) (X : L.Sub ι) : C.meanOn (perm g X) = C.meanOn X := by
  rw [← (Map.isEmb_ofEmb (perm g)).meanOn C X]; congr 1; exact Flag.ext fun t => (On.fixed (o t) f).symm

variable {J : Type*} {F : Finset J} {w lo hi : J → ℝ} {D : J → Flag (L.Sub ι)}

theorem on_of_mix {k : SubField L} (h : IsShadow (fun X => k X ∧ On T X) (mix F w D) E) (o : ∀ j ∈ F, ∀ t, On U (D j t)) (l : Uᶜ ⊆ T)
    (c : U.Countable) (t) : On U (E t) := (on_iff c).2 fun g f => by
  have e : g ⁻¹' T = T := compl_injective <| (g.preimage_eq_iff_eq_image Tᶜ Tᶜ).2 (Site.image_of_fix fun s m => f s (compl_subset_comm.1 l m)).symm
  refine DFunLike.congr_fun ((h.map (Map.isEmb_ofEmb (perm g)) (fun Y => ?_) fun X => Finset.sum_congr rfl fun j m => ?_).unique h) t
  · obtain ⟨Y, rfl⟩ : ∃ X, perm g X = Y := ⟨_, perm_perm_inv g Y⟩
    simp [on_perm, e]
  · simp [meanOn_perm (o j m) f]

variable [Complete L] [Complete K]

theorem isShadow_mix (k : SubField L) (h : Terms F w D lo hi) (o : ∀ j ∈ F, ∀ t, On U (D j t)) :
    ∃ E, IsShadow (fun X => k X ∧ On (T ∪ Uᶜ) X) (mix F w D) E ∧ ∀ t, On (T ∩ U) (E t) := by
  choose! S l c o using fun j m => exists_countable (o j m)
  let V := ⋃ j ∈ F, S j
  have v : V ⊆ U := iUnion₂_subset l
  obtain ⟨E, s⟩ := h.supermodular.exists_shadow (P := fun X => k X ∧ On (T ∪ Vᶜ) X) ((isLat_class k.toClass).and (isLat_class (On _)))
    ((k.closed ι).inter (On.closed _ ι))
  have e t : On (T ∩ U) (E t) := On.mono (On.inter (s.mem t).2 (on_of_mix (U := V) s
    (fun j m t => On.mono (o j m t) (Finset.subset_set_biUnion_of_mem m)) subset_union_right (F.countable_toSet.biUnion c) t)) (by grind)
  exact ⟨E, s.restrict (fun Z z => ⟨z.1, On.mono z.2 (by gcongr)⟩) fun t => ⟨(s.mem t).1, On.mono (e t) (by grind)⟩, e⟩

abbrev ofMix (T : Set Site) (F : Finset J) (w : J → ℝ) (D : J → Flag (L.Sub ι)) := shadowOf (On T ·) (mix F w D)

theorem ofMix_spec (h : Terms F w D lo hi) (o : ∀ j ∈ F, ∀ t, On U (D j t)) :
    IsShadow (On (T ∪ Uᶜ) ·) (mix F w D) (ofMix T F w D) ∧ ∀ t, On (T ∩ U) (ofMix T F w D t) := by
  obtain ⟨E, s, e⟩ := isShadow_mix (T := T) ⊤ h o
  simp only [SubField.top_apply, true_and] at s
  rw [ofMix, (s.restrict (fun _ => On.inl) fun t => On.mono (e t) inter_subset_left).shadowOf_eq]; exact ⟨s, e⟩

omit [Complete L] in
theorem mix_single (C : Flag (L.Sub ι)) : mix {()} (fun _ => 1) (fun _ => C) = C.meanOn := by ext; simp [mix]

theorem exists_over (k : SubField L) (h : C.LawSupportedIn (Icc a b)) (o : ∀ t, On U (C t)) :
    ∃ E, IsShadow (fun X => k X ∧ On (T ∪ Uᶜ) X) C.meanOn E ∧ ∀ t, On (T ∩ U) (E t) :=
  mix_single C ▸ isShadow_mix (lo := fun _ => a) (hi := fun _ => b) k ⟨by simp, fun _ _ => h⟩ fun _ _ => o

omit [Complete K] [Complete L] in
theorem exists_img (j : Emb K L) (h : ∀ t, ∃ X, j X = C t) : ∃ D, img j D = C := by
  choose Y e using h
  exact ⟨⟨Y, fun s t l => j.le_iff.1 (by simpa [e] using C.antitone l), C.law, inferInstance, by simp, by simp [← e], C.memLp⟩, Flag.ext e⟩

end Shadow
open Shadow

variable [Complete L] [Complete K]

def shadowOver (j : SitedFieldEmbedding K L) (C : Flag (L.Sub ι)) : Flag (K.Sub ι) := shadowOf (fun _ => True) fun Z => C.meanOn (j Z)

section
variable (j : SitedFieldEmbedding K L) (h : C.LawSupportedIn (Icc a b))
include h

theorem shadowOver_spec (o : ∀ t, On U (C t)) :
    IsShadow (j.range ·) C.meanOn (img j.toEmb (shadowOver j C)) ∧ ∀ t, On U (shadowOver j C t) := by
  obtain ⟨E, s, e⟩ := exists_over (T := univ) j.range h o
  simp only [univ_union, on_univ, and_true, univ_inter] at s e
  obtain ⟨E, rfl⟩ := exists_img j.toEmb fun t => j.range_apply.1 (s.mem t)
  rw [show shadowOver j C = E from (s.of_map (Map.isEmb_ofEmb _) (by simp) fun _ => rfl).shadowOf_eq]
  exact ⟨s, fun t => j.on_iff.1 (e t)⟩

theorem isShadow_shadowOver : IsShadow (j.range ·) C.meanOn (img j.toEmb (shadowOver j C)) := (shadowOver_spec j h fun _ => on_univ _).1

theorem shadowOver_on (o : ∀ t, On U (C t)) (t) : On U (shadowOver j C t) := (shadowOver_spec j h o).2 t

theorem lawSupportedIn_shadowOver : (shadowOver j C).LawSupportedIn (Icc a b) := by
  simpa only [LawSupportedIn, (Map.isEmb_ofEmb _).law] using (isShadow_shadowOver j h).lawSupportedIn_of_supermodular (isLat_class _) (supermodular_meanOn h)

theorem mean_shadowOver : (shadowOver j C).mean = C.mean := by rw [← (isShadow_shadowOver j h).mean_eq, (Map.isEmb_ofEmb _).mean]

theorem pair_le_shadowOver (z : Flag (K.Sub ι)) : pair C (img j.toEmb z) ≤ pair (shadowOver j C) z :=
  ((isShadow_shadowOver j h).pair_le fun _ => j.range_self _).trans_eq ((Map.isEmb_ofEmb _).pair ..)

theorem pair_shadowOver_comp (k : Score φ) :
    pair C (img j.toEmb ((shadowOver j C).comp φ k)) = pair (shadowOver j C) ((shadowOver j C).comp φ k) := by
  rw [← (Map.isEmb_ofEmb j.toEmb).pair, img, Flag.map_comp]; exact (isShadow_shadowOver j h).pair_comp k

theorem shadowOver_mono (h' : C'.LawSupportedIn (Icc a' b')) (l : C ≤ C') : shadowOver j C ≤ shadowOver j C' := fun t =>
  j.le_iff.1 ((isShadow_shadowOver j h).flag_mono (isShadow_shadowOver j h') (isLat_class _) h l t)

omit h [Complete L] in
theorem IsShadow.shadowOver_eq {E} (s : IsShadow (j.range ·) C.meanOn (img j.toEmb E)) : shadowOver j C = E :=
  (s.of_map (Map.isEmb_ofEmb _) (by simp) fun _ => rfl).shadowOf_eq

theorem shadowOver_smul (k : 0 ≤ c) : shadowOver j (c • C) = c • shadowOver j C :=
  IsShadow.shadowOver_eq j (by rw [img, Flag.map_smul]; exact (isShadow_shadowOver j h).flag_smul (isLat_class _) k)

theorem shadowOver_perm (g : Perm Site) : shadowOver j (img (perm g) C) = img (perm g) (shadowOver j C) := by
  refine IsShadow.shadowOver_eq j ?_
  rw [show img j.toEmb (img (perm g) (shadowOver j C)) = img (perm g) (img j.toEmb (shadowOver j C)) from Flag.ext fun _ => j.map_perm ..]
  refine (isShadow_shadowOver j h).map (Map.isEmb_ofEmb _) (fun Y => ?_) ((Map.isEmb_ofEmb _).meanOn C)
  obtain ⟨Y, rfl⟩ : ∃ X, perm g X = Y := ⟨_, perm_perm_inv g Y⟩
  simp [-SitedFieldEmbedding.range_apply]

end

theorem Shadow.ofMix_img {J : Type*} {F : Finset J} {w lo hi : J → ℝ} {D : J → Flag (K.Sub ι)} (j : SitedFieldEmbedding K L) (h : Terms F w D lo hi) :
    ofMix T F w (fun i => img j.toEmb (D i)) = img j.toEmb (ofMix T F w D) := by
  have k := (h.map (.ofEmb j.toEmb)).supermodular
  obtain ⟨E, s⟩ := k.exists_shadow (isLat_class (On T)) (On.closed T ι)
  obtain ⟨s', o⟩ := shadowOver_spec j (s.lawSupportedIn_of_supermodular (isLat_class _) k) s.mem
  generalize shadowOver j E = E' at s' o
  obtain rfl : E = img j.toEmb E' := eq_of_le_pair <| by
    have := (s.integral_eq (integrates_mix ..) s.eq).symm.trans_le <| le_trans (Finset.sum_le_sum fun i m =>
      mul_le_mul_of_nonneg_left (s'.pair_le fun _ => j.range_self _) (h.nonneg i m)) (s.integral_le (integrates_mix ..) fun t => j.on (o t))
    linarith [s'.pair_self, pair_self E]
  refine s.shadowOf_eq.trans (congrArg _ (s.of_map (Map.isEmb_ofEmb _) (fun _ => j.on_iff) fun X => ?_).shadowOf_eq.symm)
  simp only [mix, (Map.isEmb_ofEmb _).meanOn]

def shadow (T : Set Site) (C : Flag (L.Sub ι)) : Flag (L.Sub ι) := shadowOf (On T ·) C.meanOn

section
variable (h : C.LawSupportedIn (Icc a b))
include h

theorem isShadow_shadow (T : Set Site) : IsShadow (On T ·) C.meanOn (shadow T C) :=
  (supermodular_meanOn h).isShadowOf (isLat_class _) (On.closed T ι)

theorem shadow_spec (o : ∀ t, On U (C t)) (T : Set Site) :
    IsShadow (On (T ∪ Uᶜ) ·) C.meanOn (shadow T C) ∧ ∀ t, On (T ∩ U) (shadow T C t) := by
  rw [shadow, ← mix_single]; exact ofMix_spec (lo := fun _ => a) (hi := fun _ => b) ⟨by simp, fun _ _ => h⟩ fun _ _ => o

theorem shadow_on (T : Set Site) (t) : On T (shadow T C t) := (isShadow_shadow h T).mem t

theorem shadow_on_inter (o : ∀ t, On U (C t)) (T : Set Site) (t) : On (T ∩ U) (shadow T C t) := (shadow_spec h o T).2 t

theorem shadow_congr (o : ∀ t, On U (C t)) (e : T ∩ U = T' ∩ U) : shadow T C = shadow T' C :=
  ((shadow_spec h o T').1.restrict (fun _ z => On.mono z fun s => by have := Set.ext_iff.1 e s; grind)
    fun t => On.mono (shadow_on_inter h o T' t) (e ▸ inter_subset_left)).shadowOf_eq

theorem lawSupportedIn_shadow (T : Set Site) : (shadow T C).LawSupportedIn (Icc a b) := (isShadow_shadow h T).lawSupportedIn_of_supermodular (isLat_class _) (supermodular_meanOn h)

theorem mean_shadow (T : Set Site) : (shadow T C).mean = C.mean := (isShadow_shadow h T).mean_eq

theorem pair_le_shadow (o : ∀ t, On U (C t)) (o' : ∀ t, On T' (z t)) (l : T' ∩ U ⊆ T) : pair C z ≤ pair (shadow T C) z :=
  (shadow_spec h o T).1.pair_le fun t => On.mono (o' t) (by grind)

theorem meanOn_le_shadow (o : ∀ t, On U (C t)) (o' : On T' Z) (l : T' ∩ U ⊆ T) : C.meanOn Z ≤ (shadow T C).meanOn Z :=
  (shadow_spec h o T).1.le (On.mono o' (by grind))

theorem pair_shadow_comp (T : Set Site) (k : Score φ) : pair C ((shadow T C).comp φ k) = pair (shadow T C) ((shadow T C).comp φ k) :=
  (isShadow_shadow h T).pair_comp k

theorem shadow_mono (h' : C'.LawSupportedIn (Icc a' b')) (l : C ≤ C') (T : Set Site) : shadow T C ≤ shadow T C' :=
  (isShadow_shadow h T).flag_mono (isShadow_shadow h' T) (isLat_class _) h l

theorem dist_shadow_le (h' : C'.LawSupportedIn (Icc a' b')) (T : Set Site) : dist (shadow T C) (shadow T C') ≤ dist C C' :=
  (isShadow_shadow h T).dist_le (isShadow_shadow h' T) (isLat_class _) (On.closed T ι) h h'

theorem shadow_smul (k : 0 ≤ c) (T : Set Site) : shadow T (c • C) = c • shadow T C := ((isShadow_shadow h T).flag_smul (isLat_class _) k).shadowOf_eq

theorem shadow_shift (c : ℝ) (T : Set Site) : shadow T (C.shift c) = (shadow T C).shift c := ((isShadow_shadow h T).flag_shift c).shadowOf_eq

theorem shadow_perm (g : Perm Site) (T : Set Site) : shadow (g '' T) (img (perm g) C) = img (perm g) (shadow T C) := by
  refine ((isShadow_shadow h T).map (Map.isEmb_ofEmb _) (fun Y => ?_) ((Map.isEmb_ofEmb _).meanOn C)).shadowOf_eq
  obtain ⟨Y, rfl⟩ : ∃ X, perm g X = Y := ⟨_, perm_perm_inv g Y⟩
  simp

theorem shadow_img (j : SitedFieldEmbedding L K) (T : Set Site) : shadow T (img j.toEmb C) = img j.toEmb (shadow T C) := by
  simp only [shadow, ← mix_single]; exact ofMix_img (lo := fun _ => a) (hi := fun _ => b) j ⟨by simp, fun _ _ => h⟩

end

omit [Complete L] in
theorem shadow_eq_self (o : ∀ t, On T (C t)) : shadow T C = C := IsShadow.shadowOf_eq ⟨o, fun _ => le_rfl, fun _ => rfl, by simp⟩

theorem Shadow.lawSupportedIn_ind {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] (X : α) : (ind X).LawSupportedIn (Icc 0 1) :=
  lawSupportedIn_Icc_iff.2 ⟨by simp [ind_apply], fun t l => by simp [ind_apply, l.not_ge, (one_pos.trans l).not_ge]⟩

def nearestOn (T : Set Site) (X : L.Sub ι) : L.Sub ι := shadow T (ind X) 2⁻¹

theorem nearestOn_on (T : Set Site) (X : L.Sub ι) : On T (nearestOn T X) := shadow_on (lawSupportedIn_ind X) T _

theorem nearestOn_on_inter (o : On U X) (T : Set Site) : On (T ∩ U) (nearestOn T X) :=
  shadow_on_inter (lawSupportedIn_ind X) ((isLat_class (On U)).ind o) T _

theorem dist_nearestOn (o : On U X) (z : On T' Z) (l : T' ∩ U ⊆ T) : dist X (nearestOn T X) ≤ dist X Z :=
  (shadow_spec (lawSupportedIn_ind X) ((isLat_class (On U)).ind o) T).1.dist_half (On.mono z (by grind))

theorem nearestOn_map (j : SitedFieldEmbedding L K) (T : Set Site) (X : L.Sub ι) : nearestOn T (j X) = j (nearestOn T X) := by
  simpa [nearestOn] using DFunLike.congr_fun (shadow_img (lawSupportedIn_ind X) j T) 2⁻¹

end GaussianFoundations.Nullstellensatz
