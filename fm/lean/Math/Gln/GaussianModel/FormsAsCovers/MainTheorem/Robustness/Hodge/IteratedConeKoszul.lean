import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.KoszulHomology
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Inverse.KoszulHomology.KoszulLengths

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Hodge
open CategoryTheory RamanujanBound RamanujanBound.Axes RamanujanBound.Pairing Finset Function Grand
open FormsAsCovers.Sheaf (kos kos_apply KoszulIndex)
open Infinity.True.Inverse.Down (kl rl gradedHomologyLength_eq_elength_part twistMulComplexHom)
open CochainComplex (mappingCone)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {B' S' : Type} [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : ℤ → S'} [GradedRing 𝒜']
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] {M : GrMod 𝒜 (ModuleCat.{0} R)} {c : G} {y : Fin (r + 1) → Subring.center B'} {K L : GradedComplex 𝒜' R} {n : ℕ}

open CochainComplex.mappingCone in
theorem exists_pairs (f : K ⟶ L) : ∃ u : ∀ j a, (K.X (j + 1)).obj a × (L.X j).obj a →ₗ[R] ((mappingCone f).X j).obj a, ∀ j a, Bijective (u j a) ∧
    (∀ x z, ((mappingCone f).d j (j + 1)).app a (u j a (x, z)) = u (j + 1) a (-(K.d _ _).app a x, (f.f _).app a x + (L.d _ _).app a z)) ∧
    ∀ b s x z, ((mappingCone f).X j).act a b s (u j a (x, z)) = u j b ((K.X _).act a b s x, (L.X j).act a b s z) := by
  refine ⟨fun j a => (((inl f).v (j + 1) j (by omega)).app a).hom.coprod (((inr f).f j).app a).hom, fun j a => ⟨bijective_iff_has_inverse.2
    ⟨fun v => (((fst f).1.v j _ rfl).app a v, ((snd f).v j j (add_zero j)).app a v), fun ⟨x, z⟩ => Prod.ext ?_ ?_, fun v => congr(($(id_X f j _ rfl)).app a v)⟩, fun x z => ?_,
    fun b s x z => (map_add ..).trans congr($(((inl f).v (j + 1) j (by omega)).comm a b s) x + $(((inr f).f j).comm a b s) z).symm⟩⟩
  · exact (map_add ..).trans (congr(($(inl_v_fst_v f (j + 1) j rfl)).app a x + ($(inr_f_fst_v f j _ rfl)).app a z).trans (add_zero x))
  · exact (map_add ..).trans (congr(($(inl_v_snd_v f (j + 1) j (by omega))).app a x + ($(inr_f_snd_v f j)).app a z).trans (zero_add z))
  refine (map_add ..).trans (congr(($(inl_v_d f (j + 1) j (j + 1 + 1) (by omega) (by omega))).app a x + ($(inr_f_d f j (j + 1))).app a z).trans ?_)
  simp only [LinearMap.coprod_apply, map_neg, map_add, ← add_assoc, neg_add_eq_sub]; rfl

variable (𝔸 M c y n K) in
structure Presents (π : ∀ j a b, (KoszulIndex r → M.obj b) →ₗ[R] (K.X j).obj a) : Prop where
  onto {j a b} : (a + j) • 𝔸.h + c = b → Surjective (π j a b)
  ker {j a b v} : (a + j) • 𝔸.h + c = b → (π j a b v = 0 ↔ ∀ T : KoszulIndex r, (∀ i ∈ T, i.1 < n) → #T = j + n → v T = 0)
  d {j k a b b'} (v) : j + 1 = k → (a + j) • 𝔸.h + c = b → b + 𝔸.h = b' → (K.d j k).app a (π j a b v) = π k a b' (kos 𝔸 M b b' v)
  act {j a a' b b'} (i v) : a + 1 = a' → (a + j) • 𝔸.h + c = b → b + 𝔸.h = b' → (K.X j).act a a' (y i) (π j a b v) = π j a' b' (M.act b b' (𝔸.x i) <| v ·)

theorem Presents.succ {i : Fin (r + 1)} {π} (h : Presents 𝔸 M c y K i π) : ∃ π, Presents 𝔸 M c y (mappingCone (twistMulComplexHom (y i) K)) (i + 1) π := by
  obtain ⟨u, k⟩ := exists_pairs (twistMulComplexHom (y i) K)
  have left {j a : ℤ} {b} (e : (a + j) • 𝔸.h + c = b) : (a + -1 + (j + 1)) • 𝔸.h + c = b := e ▸ by module
  have out {T : KoszulIndex r} (l : ∀ k ∈ T, k.1 < i) : i ∉ T := fun m => lt_irrefl _ (l i m)
  let P j a b : (KoszulIndex r → M.obj b) →ₗ[R] (K.X (j + 1)).obj (a + -1) × (K.X j).obj a :=
    (π (j + 1) (a + -1) b ∘ₗ .pi fun T => Koszul.sign i T • .proj T).prod (π j a b ∘ₗ .funLeft _ _ (insert i))
  have eq j a b v : P j a b v = (π (j + 1) (a + -1) b fun T => Koszul.sign i T • v T, π j a b fun T => v (insert i T)) := rfl
  refine ⟨fun j a b => u j a ∘ₗ P j a b, fun {j a b} e => (k j a).1.2.comp fun ⟨x, z⟩ => ?_, fun {j a b v} e => (map_eq_zero_iff _ (k j a).1.1).trans ?_, ?_, ?_⟩
  · obtain ⟨⟨x, rfl⟩, z, rfl⟩ := And.intro (h.onto (left e) x) (h.onto e z)
    refine ⟨fun T => if i ∈ T then z (T.erase i) else Koszul.sign i T • x T, (eq ..).trans (Prod.ext ?_ ?_)⟩
    · exact LinearMap.sub_mem_ker_iff.1 ((h.ker (left e)).2 fun T l _ => by simp [out l, smul_smul, Koszul.sign_mul_self])
    · exact LinearMap.sub_mem_ker_iff.1 ((h.ker e).2 fun T l _ => by simp [out l])
  · refine (Prod.mk_eq_zero.trans (and_congr (h.ker (left e)) (h.ker e))).trans ⟨fun ⟨x, z⟩ T l card => ?_, fun x => ⟨fun T l _ => ?_, fun T l _ => ?_⟩⟩
    · by_cases m : i ∈ T
      · simpa [m] using z (T.erase i) (by grind) (by have := card_erase_add_one m; omega)
      · simpa [smul_smul, Koszul.sign_mul_self] using congrArg (Koszul.sign i T • ·) (x T (by grind) (by omega))
    · simp [x T (by grind) (by omega)]
    · exact x _ (by grind) (by rw [card_insert_of_notMem (out l)]; omega)
  · rintro j _ a b b' v rfl e f
    refine ((k j a).2.1 ..).trans (congrArg (u _ a) (Prod.ext ?_ ?_))
    · refine (congrArg (-·) (h.d _ rfl (left e) f)).trans ((map_neg ..).symm.trans <| LinearMap.sub_mem_ker_iff.1 <|
        (h.ker (by subst e f; module)).2 fun T l _ => sub_eq_zero.2 ?_)
      simp only [Pi.neg_apply, kos_apply, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_sum, ← sum_neg_distrib]
      exact sum_congr rfl fun k m => by simp [Koszul.sign_erase i m, show k < i from l k m, smul_comm (Koszul.sign i T)]
    refine (congrArg₂ (· + ·) (h.act (j := j + 1) (a' := a) i _ (by omega) (left e) f) (h.d _ rfl e f)).trans ((map_add ..).symm.trans <| LinearMap.sub_mem_ker_iff.1 <|
      (h.ker (by subst e f; module)).2 fun T l _ => sub_eq_zero.2 (Tot.of_injective M b' ?_))
    simp [of_kos f, Koszul.d_insert 𝔸.cen l, Tot.of_act M (show 𝔸.x i ∈ 𝒜 (b' - b) by simpa [← f] using 𝔸.mem i)]; rfl
  rintro j a _ b b' l v rfl e f
  refine ((k j a).2.2 ..).trans (congrArg (u j _) (Prod.ext ((h.act (a' := a + 1 + -1) l _ (by omega) (left e) f).trans (congrArg (π _ _ b') ?_)) (h.act l _ rfl e f)))
  ext; simp

theorem presents_single {N : GrMod 𝒜' (ModuleCat.{0} R)} (u : ∀ a : ℤ, M.obj (a • 𝔸.h + c) ≃ₗ[R] N.obj a)
    (act : ∀ i a v, N.act a (a + 1) (y i) (u a v) = u _ (M.act _ _ (𝔸.x i) v)) : ∃ π, Presents 𝔸 M c y ((HomologicalComplex.single _ _ 0).obj N) 0 π := by
  let e := HomologicalComplex.singleObjXSelf (.up ℤ) 0 N
  have z {j} (n : j ≠ 0) (a) : Subsingleton ((((HomologicalComplex.single _ (.up ℤ) 0).obj N).X j).obj a) :=
    ModuleCat.subsingleton_of_isZero ((GrMod.eval 𝒜' _ a).map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ n))
  obtain ⟨ι, k⟩ : ∃ ι : ∀ j, N ⟶ ((HomologicalComplex.single _ (.up ℤ) 0).obj N).X j, ι 0 = e.inv := ⟨Pi.single 0 e.inv, Pi.single_eq_same ..⟩
  have bij a : Bijective ((ι 0).app a) := k ▸ ((GrMod.eval 𝒜' _ a).mapIso e).symm.toLinearEquiv.bijective
  refine ⟨fun j a b => ((ι j).app a).hom ∘ₗ (u a).toLinearMap ∘ₗ (M.act b _ 1).hom ∘ₗ .proj ∅, ?_, ?_, ?_, ?_⟩
  · intro j a b f v
    obtain rfl | n := eq_or_ne j 0
    · rw [add_zero] at f; subst f
      obtain ⟨w, rfl⟩ := (bij a).2.comp (u a).surjective v
      exact ⟨fun _ => w, by simp⟩
    exact ⟨0, (z n a).elim ..⟩
  · intro j a b v f
    have empty (T : KoszulIndex r) : (∀ i ∈ T, i.1 < 0) ↔ T = ∅ := by simp [eq_empty_iff_forall_notMem]
    simp only [empty, forall_eq]
    obtain rfl | n := eq_or_ne j 0
    · rw [add_zero] at f; subst f
      exact (map_eq_zero_iff _ (bij a).1).trans (by simp)
    exact iff_of_true ((z n a).elim ..) (by simp [n.symm])
  · intros; simp [kos_apply]
  rintro j a _ b b' i v rfl f g
  refine congr($((ι j).comm a (a + 1) (y i)) _).symm.trans (congrArg ((ι j).app _) ((act ..).trans (congrArg (u _) ?_)))
  refine congr($(M.act_comp' (show 𝔸.x i ∈ 𝒜 ((a + 1) • 𝔸.h + c - (a • 𝔸.h + c)) by convert 𝔸.mem i; module) b 1) _).trans (.trans ?_ (act_act (𝔸.mem i) g _).symm)
  simp

variable [BigLength R]

theorem elength_homology (T : ShortComplex (ModuleCat.{0} R)) : elen T.homology = ParametrisedFamilies.gauge R T.g.hom.ker T.f.hom.range := by
  have k := (ShortComplex.exact_of_f_is_kernel (.mk _ _ T.iCycles_g) T.cyclesIsKernel).moduleCat_range_eq_ker
  have l := (ShortComplex.exact_of_g_is_cokernel (.mk _ _ T.f_pOpcycles) T.opcyclesIsCokernel).moduleCat_range_eq_ker
  dsimp only at k l
  rw [← imageLength_of_epi T.homologyπ, ← imageLength_comp_mono _ T.homologyι, T.homology_π_ι, erank, ModuleCat.hom_comp, LinearMap.range_comp, ParametrisedFamilies.moduleLength_map, ← l, k,
    ← Submodule.ker_mkQ T.f.hom.range, ← ParametrisedFamilies.moduleLength_map, Submodule.ker_mkQ]; rfl

theorem Presents.rowLength_eq_homology {π} (h : Presents 𝔸 M c y K (r + 1) π) {a j p : ℤ} {b} (i : j + (r + 1) = p) (e : (a + j) • 𝔸.h + c = b) : rl K a j = homol 𝔸 M p b := by
  have same {j p : ℤ} {b} (i : j + (r + 1) = p) (e : (a + j) • 𝔸.h + c = b) v w : π j a b v = π j a b w ↔ part M p b v = part M p b w := by
    rw [← sub_eq_zero, ← map_sub, h.ker e]; simp [funext_iff, i, sub_eq_zero, Fin.is_le]
  have last : (a + (j - 1)) • 𝔸.h + c = b - 𝔸.h := e ▸ by module
  rw [gradedHomologyLength_eq_elength_part, objectLength_congr (HomologicalComplex.homologyIsoSc' _ (j - 1) j (j + 1) (by simp) (by simp)), elength_homology, homol,
    ← (ParametrisedFamilies.gauge R).comap_eq (part_surjective (r := r) (M := M) p b)]
  refine ((ParametrisedFamilies.gauge R).comap_eq (h.onto e) ..).symm.trans (congrArg₂ (ParametrisedFamilies.gauge R).of (Submodule.ext fun v => ?_) (Submodule.ext fun v => ?_))
  · change (K.d j (j + 1)).app a (π j a b v) = 0 ↔ delta 𝔸 M _ _ _ _ _ = 0
    rw [h.d v rfl e rfl, delta_part rfl rfl]
    simpa only [map_zero] using same (j := j + 1) (p := p + 1) (b := b + 𝔸.h) (by omega) (e ▸ by module) _ 0
  refine (h.onto last).exists.trans (.trans (exists_congr fun w => ?_) (part_surjective (p - 1) _).exists.symm)
  change (K.d (j - 1) j).app a (π _ a _ w) = π j a b v ↔ _
  rw [h.d w (sub_add_cancel ..) last (sub_add_cancel ..), delta_part (sub_add_cancel ..) (sub_add_cancel ..), same i e]

theorem Presents.kl_eq {π} (h : Presents 𝔸 M c y K 0 π) {a j p : ℤ} {b} (i : j + (r + 1) = p) (e : (a + j) • 𝔸.h + c = b) : kl (.ofFn y) K a j = homol 𝔸 M p b := by
  suffices ∀ n : ℕ, n ≤ r + 1 → ∃ (L : GradedComplex 𝒜' R) (π : _), Presents 𝔸 M c y L n π ∧ kl (.ofFn y) K = kl ((List.ofFn y).drop n) L by
    obtain ⟨L, _, h, k⟩ := this _ le_rfl
    rw [k, List.drop_of_length_le List.length_ofFn.le]; exact h.rowLength_eq_homology i e
  intro n l
  induction n with
  | zero => exact ⟨_, _, h, rfl⟩
  | succ n ih =>
    obtain ⟨L, _, h, k⟩ := ih (by omega)
    obtain ⟨_, h⟩ := h.succ (i := ⟨n, l⟩)
    exact ⟨_, _, h, by rw [k, List.drop_eq_getElem_cons (by rwa [List.length_ofFn]), List.getElem_ofFn]; rfl⟩

end FormsAsCovers.Summit.Robustness.Hodge
