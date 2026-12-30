import Gln.GaussianModel.QuaternionForms.Length.Matrix.Theorems
import Gln.GaussianModel.QuaternionForms.Rings.Weierstrass.Main

noncomputable section
namespace QuaternionForms.Resultant
open GaussianFoundations.Laurent Set Function MulOpposite Matrix
open scoped ENNReal

variable {Λ Z Y E ι κ : Type} [Ring Λ] [Ring Z] [Ring Y] [VField E] [Fintype κ] (G : Gauge Λᵐᵒᵖ)

abbrev sumOfImages₄ (s : Set Λ) : RIdeal Λ := Submodule.span Λᵐᵒᵖ s

def colen (s : Set Λ) : ℝ≥0∞ := G ⊤ (sumOfImages₄ s)

theorem imgs_range_eq_iSup_img (a : ι → Λ) : sumOfImages₄ (range a) = ⨆ i, img (a i) := Submodule.span_range_eq_iSup
theorem imgs_insert_eq_img_sup (b : Λ) (s) : sumOfImages₄ (insert b s) = img b ⊔ sumOfImages₄ s := Submodule.span_insert ..

theorem along_along (φ : Λ →+* Z) (ψ : Z →+* Y) : (G.along φ).along ψ = G.along (ψ.comp φ) := rfl

theorem colen_image {φ : Λ →+* Z} (b : Bijective φ) (s) : colen (G.along φ) (φ '' s) = colen G s := by
  rw [colen, G.along_eq_pull le_top fun z _ => (b.2 z).imp fun _ e => by simp [e]]
  refine congrArg (G ⊤) (le_antisymm (fun x m => ?_) (Submodule.span_le.2 fun x m => Submodule.subset_span (mem_image_of_mem φ m)))
  let e := RingEquiv.ofBijective φ b
  have i (x) : e.symm (φ x) = x := e.symm_apply_apply x
  have : sumOfImages₄ (φ '' s) ≤ RIdeal.pull e.symm (sumOfImages₄ s) :=
    Submodule.span_le.2 (image_subset_iff.2 fun x m => by simpa [i] using Submodule.subset_span m)
  simpa [i] using this m

theorem Len_along_copy (g : 𝔖) : Len.along (MulSemiringAction.toRingHom 𝔖 (𝒪 E) g) = Len := Gauge.ext_cyclic fun I => by
  have s := (opLinearEquiv (𝒪 E)ᵐᵒᵖ (M := 𝒪 E)).surjective
  rw [← Gauge.comap_eq _ (f := (opLinearEquiv (𝒪 E)ᵐᵒᵖ).toLinearMap) s, ← Gauge.comap_eq Len (f := (opLinearEquiv (𝒪 E)ᵐᵒᵖ).toLinearMap) s,
    Submodule.comap_top, Gauge.along_eq_pull _ le_top fun b _ => ⟨g⁻¹ • b, by simp⟩]
  exact RIdeal.Len_copy (I := ⊤) g⁻¹

abbrev seriesQuotientLength (s : Set (MvPowerSeries ι (𝒪 E))) : ℝ≥0∞ := colen (Len.along MvPowerSeries.C) s

theorem seriesQuotientLength_copy (g : 𝔖) (s : Set (MvPowerSeries ι (𝒪 E))) : seriesQuotientLength ((g • ·) '' s) = seriesQuotientLength s := by
  refine Eq.trans ?_ (colen_image _ (φ := MulSemiringAction.toRingHom 𝔖 _ g) (MulAction.bijective g) s)
  rw [seriesQuotientLength]; nth_rw 1 [← Len_along_copy g]
  rw [along_along, along_along]; congr 2; ext1; simp

variable [DecidableEq κ]

theorem top_diagonal (w : κ → Λ) (t : Set Λ) : G ⊤ (Mx.img (diagonal w) ⊔ .pi univ fun _ => sumOfImages₄ t) = ∑ k, colen G (insert (w k) t) := by
  simp only [colen, ← G.pi, Submodule.pi_top, Mx.img_diagonal, imgs_insert_eq_img_sup]
  simp only [← Submodule.iSup_map_single, Submodule.map_sup, iSup_sup_eq]

theorem top_conj {S : Matrix κ κ Λ} (i : S * S = 1) {t : Set Λ} (c : ∀ x ∈ t, ∀ j k, Commute (S j k) x) (M : Matrix κ κ Λ) :
    G ⊤ (Mx.img (S * M * S) ⊔ .pi univ fun _ => sumOfImages₄ t) = G ⊤ (Mx.img M ⊔ .pi univ fun _ => sumOfImages₄ t) := by
  have h (M : Matrix κ κ Λ) : G ⊤ (Mx.img (S * M * S) ⊔ .pi univ fun _ => sumOfImages₄ t) ≤ G ⊤ (Mx.img M ⊔ .pi univ fun _ => sumOfImages₄ t) := by
    refine le_trans (G.mono (fun x _ => ?_) ?_) (G.map_le (Mx.lin S) _ _)
    · exact ⟨S *ᵥ x, trivial, by simp [i]⟩
    rw [Submodule.map_sup, ← Mx.img_mul]
    refine sup_le_sup (Mx.img_le_img.2 ⟨S, by simp [mul_assoc, i]⟩) (Submodule.map_le_iff_le_comap.2 fun x m j _ => ?_)
    have (k : κ) : sumOfImages₄ t ≤ RIdeal.colon (sumOfImages₄ t) (S j k) :=
      Submodule.span_le.2 fun x m => by simpa [(c x m j k).eq] using RIdeal.mul_mem (Submodule.subset_span m) _
    exact (sumOfImages₄ t).sum_mem fun k _ => this k (m k trivial)
  exact (h M).antisymm (by simpa [mul_assoc, i, ← mul_assoc S S] using h (S * M * S))

variable {C : Λ →+* Z} {a : ι → Z} {e : κ → Λ} {β : κ → Z} (h : IsBasisMod C (⨆ i, img (a i)) e β) {b : Z} {t : Set Λ}

theorem mem_stab (c : ∀ i, Commute b (a i)) : b ∈ RIdeal.stab (⨆ i, img (a i)) := RIdeal.mem_stab_iSup fun i => (c i).mem_stab

theorem colen_eq_matrix (c : ∀ i, Commute b (a i)) (d : ∀ x ∈ t, (∀ i, Commute (C x) (a i)) ∧ ∀ k, Commute (C x) (β k)) :
    colen (G.along C) (insert b (range a) ∪ C '' t) = G ⊤ (Mx.img (h.matrix b + (1 - diagonal e)) ⊔ .pi univ fun _ => sumOfImages₄ t) := by
  let L : (κ → Λ) →ₛₗ[C.op] Z := ⟨⟨fun r => ∑ k, β k * C (r k), by simp [mul_add, Finset.sum_add_distrib]⟩, by simp [Finset.sum_mul, mul_assoc]⟩
  have eL (r) : L r = ∑ k, β k * C (r k) := rfl
  rw [colen]
  set K := sumOfImages₄ (insert b (range a) ∪ C '' t)
  have le : ⨆ i, img (a i) ≤ K := iSup_le fun i => img_le.2 (Submodule.subset_span (by simp))
  have rL (r) : h.rem (L r) = diagonal e *ᵥ r := funext fun k => by rw [h.rem_eq (r := r) (by simp [eL]), mulVec_diagonal]
  have er (f) : diagonal e *ᵥ h.rem f = h.rem f := funext fun k => by rw [mulVec_diagonal, h.idem_rem]
  have Me : h.matrix b * diagonal e = h.matrix b := by simpa using (h.matrix_mul (b := 1) (mem_stab c)).symm
  have eM : diagonal e * h.matrix b = h.matrix b := by simpa using (h.matrix_mul (b := b) (one_mem _)).symm
  have ee : diagonal e * diagonal e = diagonal e := by simp [h.idem]
  have xL (x) (m : x ∈ t) (r : κ → Λ) : L (fun k => x * r k) = C x * L r := by simp [eL, Finset.mul_sum, ((d x m).2 _).left_comm]
  refine (G.comap_apply L (X := ⊤) (by simp) fun f _ => ⟨h.rem f, trivial, le (h.sub_rem f)⟩).trans (congrArg (G ⊤) (le_antisymm ?_ (sup_le ?_ ?_)))
  · set T := Mx.img (h.matrix b + (1 - diagonal e)) ⊔ .pi univ fun _ => sumOfImages₄ t
    have key (f) (m : f ∈ K) : ∀ q, h.rem (f * q) ∈ T := by
      induction m using Submodule.span_induction with
      | zero => simp
      | add _ _ _ _ i j => exact fun q => by simpa [add_mul] using add_mem (i q) (j q)
      | smul x _ _ i => exact fun q => by simpa [mul_assoc] using i (x.unop * q)
      | mem f m =>
        intro q
        rcases m with (rfl | ⟨i, rfl⟩) | ⟨x, m, rfl⟩
        · exact Submodule.mem_sup_left (Mx.mem_img.2 ⟨h.rem q, by simp [add_mulVec, sub_mulVec, er, h.rem_stab (mem_stab c)]⟩)
        · simp [h.rem_eq_zero.2 (Submodule.mem_iSup_of_mem i (mul_mem_img _ q))]
        · rw [h.rem_congr (b := L fun k => x * h.rem q k) (by rw [xL x m, ← mul_sub]; exact mem_stab (d x m).1 _ (h.sub_rem q)), rL]
          refine Submodule.mem_sup.2 ⟨_, Mx.mem_img.2 ⟨(diagonal e - 1) *ᵥ fun k => x * h.rem q k, rfl⟩, fun k => x * h.rem q k,
            fun k _ => RIdeal.mul_mem (Submodule.subset_span m) _, ?_⟩
          simp only [mulVec_mulVec, add_mul, sub_mul, mul_sub, Me, ee]; simp [sub_mulVec]
    intro r m
    convert add_mem (key _ m 1) (Submodule.mem_sup_left (Mx.mem_img.2 ⟨(1 - diagonal e) *ᵥ r, rfl⟩))
    simp only [mulVec_mulVec, add_mul, sub_mul, mul_sub, Me, ee]; simp [sub_mulVec, rL]
  · rintro _ ⟨r, rfl⟩
    have : L ((h.matrix b + (1 - diagonal e)) *ᵥ r) - b * L r ∈ K := le <| h.rem_eq_zero.1 <| by
      simp only [map_sub, rL, h.rem_stab (mem_stab c), mulVec_mulVec, mul_add, mul_sub, ee, Me, eM]; simp
    simpa using add_mem this (RIdeal.mul_mem (a := b) (Submodule.subset_span (by simp)) (L r))
  · rw [← Submodule.iSup_map_single]
    refine iSup_le fun k => Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 fun x m => ?_)
    have : L (Pi.single k x) = C x * L (Pi.single k 1) := by rw [← xL x m]; congr; ext; simp [Pi.single_apply]
    change L (Pi.single k x) ∈ K
    exact this ▸ RIdeal.mul_mem (Submodule.subset_span (.inr (mem_image_of_mem C m))) _

omit [DecidableEq κ] in
include h in
theorem colen_eq_sum (d : ∀ x ∈ t, (∀ i, Commute (C x) (a i)) ∧ ∀ k, Commute (C x) (β k)) :
    colen (G.along C) (range a ∪ C '' t) = ∑ k, colen G (insert (1 - e k) t) := by
  classical
  have z : h.matrix 0 = 0 := by ext; simp [h.matrix_apply]
  rw [← top_diagonal]
  simpa [colen, insert_union, z, ← diagonal_sub] using colen_eq_matrix G h (b := 0) (by simp) d

end QuaternionForms.Resultant
