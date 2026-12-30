import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs
import Gln.GaussianModel.Foundations.Sites.Words
import Gln.GaussianModel.MaassForms.RemoteFields.MeanIntersection.Basic
import Gln.GaussianModel.MaassForms.RichFields.Point
import Gln.GaussianModel.RankTwo.Algebraicity.Defs

namespace RankTwoForms.Arithmetic.Stepanov
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Flag Maass Maass.Remote Maass.Remote.Average Finset

variable {K F Ω : Lin} [Tensor K] [Tensor F] [Tensor Ω] {P : Spins} {Y : Ω.Sub Unit} {m : ℕ}

abbrev PermFixingGe (m : ℕ) := {π : Equiv.Perm ℕ // ∀ i ≥ m, π i = i}

theorem PermFixingGe.lt (π : PermFixingGe m) {i} (l : i < m) : π.1 i < m := by
  by_contra! k; have := π.1.injective (π.2 _ k); omega

instance : Finite (PermFixingGe m) := .of_injective (fun π (i : Fin m) => (⟨_, π.lt i.2⟩ : Fin m)) fun π ρ e => by
  ext i; obtain l | l := lt_or_ge i m
  exacts [congr(($e ⟨i, l⟩).1), (π.2 i l).trans (ρ.2 i l).symm]

theorem threshold_eq (A j) : Algebraicity₂.atLeast P Y A j = atLeast A (P.copy · Y) j := rfl

theorem threshold_mem {k : SubField Ω} (y : k Y) (A j) : k (Algebraicity₂.atLeast P Y A j) := k.toClass.atLeast fun _ _ => k.perm_mem _ y

variable (o : On (P.sites {0}) Y)
include o

theorem on_threshold (A : Finset ℕ) (j) : On (P.sites A) (Algebraicity₂.atLeast P Y A j) := (On _).atLeast fun n _ => P.on_mono (P.on_copy o n)

theorem rk_threshold (A j) : rk (Algebraicity₂.atLeast P Y A j) = binTail (rk Y) #A j :=
  rk_atLeast (fun a _ b _ _ => P.indep (P.on_copy o a) (P.on_copy o b)) (fun _ _ => Emb.rk_eq ..) j

theorem point_threshold (x : Point Ω K) (A j) : x (Algebraicity₂.atLeast P Y A j) = Algebraicity₂.atLeast P (x Y) A j := by
  have e B : x (prodOn P Y B) = prodOn P (x Y) B := eq_of_le_of_rk_le
    (Finset.le_inf fun n m => (x.mono (Finset.inf_le m)).trans_eq (x.map_perm _ _)) (by simp [rk_prodOn o, rk_prodOn (x.on o)])
  refine (eq_of_le_of_rk_le ?_ (by simp [rk_threshold o, rk_threshold (x.on o)])).symm
  exact Finset.sup_le fun B m => (e B).ge.trans (x.mono (le_sup m))

theorem exists_thresholds [Complete K] [Complete F] (e : SitedFieldEmbedding K F) {V : Finset ℕ → ℕ → K.Sub Unit} {S} (sub : P.sites .univ ⊆ S)
    (v : ∀ A ⊆ range m, ∀ j, On (P.sites A ∪ Sᶜ) (V A j)) (r : ∀ A ⊆ range m, ∀ j, rk (V A j) = rk (Algebraicity₂.atLeast P Y A j))
    (le : ∀ A ⊆ range m, ∀ B ⊆ range m, ∀ j k (π : PermFixingGe m),
      perm (P.move π) (Algebraicity₂.atLeast P Y A j) ≤ Algebraicity₂.atLeast P Y B k → perm (P.move π) (V A j) ≤ V B k) :
    ∃ u, Algebraicity₂.Thresholds P (rk Y) m u ∧ ∀ A ⊆ range m, ∀ j Z, On S Z → rk (e (V A j) ⊓ Z) ≤ (img e.toEmb (u A j)).meanOn Z := by
  have sc (X : K.Sub Unit) := Shadow.lawSupportedIn_ind X
  have steps {K} [Tensor K] {X : K.Sub Unit} {T} (o : On T X) (t) : On T (ind X t) := by rw [ind_apply]; split_ifs <;> in_class
  have mono {A B j k} (a : A ⊆ range m) (b : B ⊆ range m) (l : atLeast A (P.copy · Y) j ≤ atLeast B (P.copy · Y) k) :
      shadow (P.sites .univ) (ind (V A j)) ≤ shadow (P.sites .univ) (ind (V B k)) := by
    have := le A a B b j k ⟨1, by simp⟩
    simp only [P.move_one, perm_one] at this
    exact shadow_mono (sc _) (sc _) (fun t => by simp only [ind_apply]; split_ifs; exacts [le_rfl, this l, le_rfl]) _
  refine ⟨fun A j => shadow (P.sites .univ) (ind (V A j)), ⟨fun j t a => On.mono (shadow_on_inter (sc _) (steps (v _ a j)) _ t) (by grind),
    fun _ _ => lawSupportedIn_shadow (sc _) _, fun j a => by rw [mean_shadow (sc _), mean_ind, r _ a, rk_threshold o, binTail_eq_sum],
    fun j a => mono (by grind) a (atLeast_mono (subset_insert ..) (by simp) j), fun {A i} j a => mono a (by grind) ?_, fun {π A} j t p a => ?_⟩,
    fun A a j Z z => ?_⟩
  · exact atLeast_le_iff.2 fun B b c => (inf_mono (erase_subset i B)).trans (inf_le_atLeast (by grind) (le_trans (by omega) pred_card_le_card_erase))
  · have b : A.image π ⊆ range m := image_subset_iff.2 fun i k => mem_range.2 (PermFixingGe.lt ⟨π, p⟩ (mem_range.1 (a k)))
    have s : perm (P.move π) (V A j) = V (A.image π) j := eq_of_le_of_rk_le
      (le _ a _ b _ _ ⟨π, p⟩ (by
        rw [threshold_eq, threshold_eq, ← show A.map π.toEmbedding = A.image π from map_eq_image .., atLeast_map]; simp [P.move_copy o]))
      (by simp [r _ a, r _ b, rk_threshold o, card_image_of_injective _ π.injective])
    simpa [← s, img] using congr($((shadow_perm (sc (V A j)) (P.move π) (P.sites .univ)).symm) t)
  · rw [← shadow_img (sc _), img, map_ind, ← meanOn_ind]
    exact meanOn_le_shadow (Shadow.lawSupportedIn_ind _) (steps (e.on (v A a j))) z (by have := P.sites_mono (Set.subset_univ A); grind)

end RankTwoForms.Arithmetic.Stepanov
