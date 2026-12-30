import Gln.Reciprocity.RegularWeight.Lattices.GeometryOfNumbers.ShortVectorsTheorem
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.MatrixInequalities
import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.ConvexitySublevelSets
import Gln.Reciprocity.RegularWeight.Analysis.HermitianMatrices.HermitianProjector
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.StabiliserUnit
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace FrameStability
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def IsBoundedSeq (u : ℕ → ℂ) : Prop := ∃ C : ℝ, ∀ m, ‖u m‖ ≤ C

theorem IsBoundedSeq.add {u v : ℕ → ℂ} (hu : IsBoundedSeq u) (hv : IsBoundedSeq v) : IsBoundedSeq (fun m => u m + v m) := by
  obtain ⟨C, hC⟩ := hu
  obtain ⟨D, hD⟩ := hv
  exact ⟨C + D, fun m => (norm_add_le _ _).trans (add_le_add (hC m) (hD m))⟩

theorem IsBoundedSeq.mul {u v : ℕ → ℂ} (hu : IsBoundedSeq u) (hv : IsBoundedSeq v) : IsBoundedSeq (fun m => u m * v m) := by
  obtain ⟨C, hC⟩ := hu
  obtain ⟨D, hD⟩ := hv
  refine ⟨C * D, fun m => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC m) (hD m) (norm_nonneg _) ((norm_nonneg _).trans (hC m))

theorem IsBoundedSeq.const (c : ℂ) : IsBoundedSeq (fun _ => c) := ⟨‖c‖, fun _ => le_rfl⟩

theorem IsBoundedSeq.neg {u : ℕ → ℂ} (hu : IsBoundedSeq u) : IsBoundedSeq (fun m => -u m) := by
  obtain ⟨C, hC⟩ := hu
  exact ⟨C, fun m => by simpa using hC m⟩

theorem IsBoundedSeq.of_tendsto {u : ℕ → ℂ} {l : ℂ} (h : Tendsto u atTop (𝓝 l)) : IsBoundedSeq u := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto u h).exists_norm_le
  exact ⟨C, fun m => hC _ ⟨m, rfl⟩⟩


theorem IsBoundedSeq.sum {ι : Type} (s : Finset ι) {u : ι → ℕ → ℂ} (h : ∀ i, IsBoundedSeq (u i)) : IsBoundedSeq fun m => ∑ i ∈ s, u i m := by
  choose C hC using h
  exact ⟨∑ i ∈ s, C i, fun m => norm_sum_le_of_le _ fun i _ => hC i m⟩

def IsBoundedMatrixSeq (X : ℕ → RankComplexMatrix) : Prop := ∀ i j, IsBoundedSeq fun m => X m i j

theorem IsBoundedMatrixSeq.add {X Y : ℕ → RankComplexMatrix} (hX : IsBoundedMatrixSeq X) (hY : IsBoundedMatrixSeq Y) : IsBoundedMatrixSeq fun m => X m + Y m :=
  fun i j => (hX i j).add (hY i j)

theorem IsBoundedMatrixSeq.sub {X Y : ℕ → RankComplexMatrix} (hX : IsBoundedMatrixSeq X) (hY : IsBoundedMatrixSeq Y) : IsBoundedMatrixSeq fun m => X m - Y m :=
  fun i j => by simpa only [Matrix.sub_apply, sub_eq_add_neg] using (hX i j).add (hY i j).neg

theorem IsBoundedMatrixSeq.mul {X Y : ℕ → RankComplexMatrix} (hX : IsBoundedMatrixSeq X) (hY : IsBoundedMatrixSeq Y) : IsBoundedMatrixSeq fun m => X m * Y m :=
  fun i j => IsBoundedSeq.sum Finset.univ fun k => (hX i k).mul (hY k j)

theorem IsBoundedMatrixSeq.const (X : RankComplexMatrix) : IsBoundedMatrixSeq fun _ => X := fun i j => IsBoundedSeq.const (X i j)

theorem IsBoundedMatrixSeq.adj {X : ℕ → RankComplexMatrix} (hX : IsBoundedMatrixSeq X) : IsBoundedMatrixSeq fun m => (X m)ᴴ := fun i j => by
  obtain ⟨C, hC⟩ := hX j i
  exact ⟨C, fun m => by simpa using hC m⟩

theorem IsBoundedMatrixSeq.of_tendsto {X : ℕ → RankComplexMatrix} {Y : RankComplexMatrix} (h : Tendsto X atTop (𝓝 Y)) : IsBoundedMatrixSeq X :=
  fun i j => IsBoundedSeq.of_tendsto (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j)

theorem IsBoundedMatrixSeq.unif {X : ℕ → RankComplexMatrix} (hX : IsBoundedMatrixSeq X) : ∃ C : ℝ, ∀ m i j, ‖X m i j‖ ≤ C := by
  choose C hC using hX
  obtain ⟨K, hK⟩ := (Set.finite_range fun q : Fin IwahoriModel.Rank.r × Fin IwahoriModel.Rank.r => C q.1 q.2).bddAbove
  exact ⟨K, fun m i j => (hC i j m).trans (hK ⟨(i, j), rfl⟩)⟩

variable {c : Fin IwahoriModel.Rank.r} {A B C D : RankComplexMatrix}

theorem IsParabolicBlock.cont (h : IsParabolicBlock c A B C D) {z : Matrix (BIx c) (BIx c) ℂ} (hz : (-(z + zᴴ)).PosDef) :
    ContinuousAt (fun x => (C * domainPointOverBoundary c x + D)⁻¹) z := by
  have h1 : Continuous fun x => C * domainPointOverBoundary c x + D := by unfold domainPointOverBoundary; fun_prop
  have h2 : ContinuousAt Inv.inv (C * domainPointOverBoundary c z + D) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (h.unit_low (ext_dom hz)).ne_zero
  exact ContinuousAt.comp (f := fun x => C * domainPointOverBoundary c x + D) h2 h1.continuousAt

theorem cut_lim {ζ : ℕ → RankComplexMatrix} {z : Matrix (BIx c) (BIx c) ℂ}
    (hl : ∀ i j : BIx c, Tendsto (fun m => ζ m i.1 j.1) atTop (𝓝 (z i j))) :
    Tendsto (fun m => tailBlock c (ζ m)) atTop (𝓝 z) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => by
    simpa only [tailBlock, tailCoordInclusion_conj_apply] using hl i j

theorem IsParabolicBlock.lim_new (h : IsParabolicBlock c A B C D) {ζ : ℕ → RankComplexMatrix} {z : Matrix (BIx c) (BIx c) ℂ}
    (hd : ∀ m, (-(ζ m + (ζ m)ᴴ)).PosDef) (hz : (-(z + zᴴ)).PosDef)
    (hl : ∀ i j : BIx c, Tendsto (fun m => ζ m i.1 j.1) atTop (𝓝 (z i j))) (i j : BIx c) :
    Tendsto (fun m => actionImageCoord (fromBlocks A B C D) (ζ m) i.1 j.1) atTop
      (𝓝 (tailBlock c (actionImageCoord (fromBlocks A B C D) (domainPointOverBoundary c z)) i j)) := by
  have h1 : Continuous fun x => A * domainPointOverBoundary c x + B := by unfold domainPointOverBoundary; fun_prop
  have h2 : Continuous (tailBlock c) := by unfold tailBlock; fun_prop
  have h3 : ContinuousAt (fun x => tailBlock c (actionImageCoord (fromBlocks A B C D) (domainPointOverBoundary c x))) z := by
    simp only [new_blocks]
    exact h2.continuousAt.comp (h1.continuousAt.mul (h.cont hz))
  have h4 := h3.tendsto.comp (cut_lim hl)
  have h5 := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h4 i) j
  refine h5.congr fun m => ?_
  simp only [Function.comp]
  rw [← h.cut_new (hd m), tailBlock, tailCoordInclusion_conj_apply]

theorem IsParabolicBlock.bdd_new (h : IsParabolicBlock c A B C D) {ζ : ℕ → RankComplexMatrix} {z : Matrix (BIx c) (BIx c) ℂ}
    (hd : ∀ m, (-(ζ m + (ζ m)ᴴ)).PosDef) (hz : (-(z + zᴴ)).PosDef)
    (hl : ∀ i j : BIx c, Tendsto (fun m => ζ m i.1 j.1) atTop (𝓝 (z i j))) {C₀ : ℝ}
    (hb : ∀ m i j, ‖(ζ m - (ζ m)ᴴ) i j‖ ≤ C₀ ∧ (c < i ∨ c < j → ‖ζ m i j‖ ≤ C₀)) :
    ∃ C₁ : ℝ, ∀ m i j, ‖(actionImageCoord (fromBlocks A B C D) (ζ m) - (actionImageCoord (fromBlocks A B C D) (ζ m))ᴴ) i j‖ ≤ C₁ ∧
      (c < i ∨ c < j → ‖actionImageCoord (fromBlocks A B C D) (ζ m) i j‖ ≤ C₁) := by
  set H : ℕ → RankComplexMatrix := fun m => initialProjector c * ((2⁻¹ : ℂ) • (ζ m + (ζ m)ᴴ)) * initialProjector c with hH
  set K : ℕ → RankComplexMatrix := fun m => ζ m - H m with hK
  have hHK : ∀ m, H m + K m = ζ m := fun m => by simp [hK]
  have hHP : ∀ m, H m * initialProjector c = H m := fun m => by simp only [hH]; rw [Matrix.mul_assoc, projC_mul_self]
  have hPH : ∀ m, initialProjector c * H m = H m := fun m => by
    simp only [hH]; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, projC_mul_self]
  have hHh : ∀ m, (H m)ᴴ = H m := fun m => by
    simp only [hH, conjTranspose_mul, hermitian_projC_conjTranspose, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
    rw [add_comm]; simp
  have bK : IsBoundedMatrixSeq K := fun i j => by
    refine ⟨C₀, fun m => ?_⟩
    have h0 : 0 ≤ C₀ := (norm_nonneg _).trans (hb m i j).1
    simp only [hK, hH, Matrix.sub_apply, mul_projC_apply, projC_mul_apply]
    by_cases hj : j ≤ c
    · by_cases hi : i ≤ c
      · have e : ζ m i j - ((2⁻¹ : ℂ) • (ζ m + (ζ m)ᴴ)) i j = 2⁻¹ * (ζ m - (ζ m)ᴴ) i j := by
          simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; ring
        rw [if_pos hj, if_pos hi, e, norm_mul]
        have := (hb m i j).1
        have e2 : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by simp
        rw [e2]; linarith
      · rw [if_pos hj, if_neg hi, sub_zero]; exact (hb m i j).2 (Or.inl (not_le.mp hi))
    · rw [if_neg hj, sub_zero]; exact (hb m i j).2 (Or.inr (not_le.mp hj))
  have bT : IsBoundedMatrixSeq fun m => (C * domainPointOverBoundary c (tailBlock c (ζ m)) + D)⁻¹ := IsBoundedMatrixSeq.of_tendsto ((h.cont hz).tendsto.comp (cut_lim hl))
  have hCK : ∀ m, C * ζ m = C * K m := fun m => by
    rw [← hHK m, Matrix.mul_add, ← hPH, ← Matrix.mul_assoc, h.hC]; simp
  have bN : IsBoundedMatrixSeq fun m => (C * ζ m + D)⁻¹ := by
    have := bT.mul ((IsBoundedMatrixSeq.const 1).sub (((IsBoundedMatrixSeq.const C).mul bK).mul (IsBoundedMatrixSeq.const (initialProjector c * Aᴴ))))
    simpa only [← hCK, ← h.inv_low (hd _)] using this
  have bE : IsBoundedMatrixSeq fun m => (A * K m + B) * (C * ζ m + D)⁻¹ := (((IsBoundedMatrixSeq.const A).mul bK).add (IsBoundedMatrixSeq.const B)).mul bN
  have hsp : ∀ m, actionImageCoord (fromBlocks A B C D) (ζ m) = A * H m * Aᴴ + (A * K m + B) * (C * ζ m + D)⁻¹ := fun m => by
    have := h.new_split (H := H m) (K := K m) (by rw [hHK]; exact hd m) (hHP m)
    rwa [hHK] at this
  have hG : ∀ m, (A * H m * Aᴴ)ᴴ = A * H m * Aᴴ := fun m => by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hHh, Matrix.mul_assoc]
  have hG1 : ∀ m, initialProjector c * (A * H m * Aᴴ) = A * H m * Aᴴ := fun m => by
    rw [← hPH m]; simp only [← Matrix.mul_assoc, h.hA]
  have hG2 : ∀ m, (A * H m * Aᴴ) * initialProjector c = A * H m * Aᴴ := fun m => by
    have := congrArg conjTranspose (hG1 m)
    rwa [conjTranspose_mul, hG, hermitian_projC_conjTranspose] at this
  obtain ⟨C₁, h1⟩ := bE.unif
  obtain ⟨C₂, h2⟩ := (bE.sub bE.adj).unif
  refine ⟨max C₁ C₂, fun m i j => ⟨?_, fun hij => ?_⟩⟩
  · rw [hsp, conjTranspose_add, hG, add_sub_add_left_eq_sub]
    exact (h2 m i j).trans (le_max_right _ _)
  · have e : (A * H m * Aᴴ) i j = 0 := by
      rcases hij with hi | hj
      · rw [← hG1, projC_mul_apply, if_neg (not_le.mpr hi)]
      · rw [← hG2, mul_projC_apply, if_neg (not_le.mpr hj)]
    rw [hsp, Matrix.add_apply, e, zero_add]
    exact (h1 m i j).trans (le_max_left _ _)

theorem stab_std {p : GL BlockIndex₅ F} (hp : IsUni p) {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F}
    (hW : ∀ v, p.val *ᵥ v ∈ standardIsotropicSubspace F δ.1 ↔ v ∈ standardIsotropicSubspace F δ.1) (hs : IsStandardBoundarySequence ζ δ) :
    IsStandardBoundarySequence (fun m w => actionImageCoord (p.val.map w.embedding) (ζ m w))
      ⟨δ.1, fun w => tailBlock δ.1 (actionImageCoord (p.val.map w.embedding) (domainPointOverBoundary δ.1 (δ.2 w)))⟩ := by
  choose A B C D hE hP using par_place hp hW
  refine ⟨(stab_seq hp hs.dom).1, fun w => ?_, fun w i j => ?_, ?_, fun w R => ?_⟩
  · exact cut_dom (stab_place _ (uni_place hp w) _ (ext_dom (hs.neg w))).2.2
  · simp only [hE]
    exact (hP w).lim_new (fun m => hs.dom m w) (hs.neg w) (hs.lim w) i j
  · obtain ⟨C₀, hC⟩ := hs.bdd
    choose K hK using fun w => (hP w).bdd_new (fun m => hs.dom m w) (hs.neg w) (hs.lim w) (fun m => hC m w)
    obtain ⟨C₁, h1⟩ := finite_bound K
    refine ⟨C₁, fun m w i j => ?_⟩
    simp only [hE]
    exact ⟨(hK w m i j).1.trans (h1 w), fun hij => ((hK w m i j).2 hij).trans (h1 w)⟩
  · obtain ⟨R', hR⟩ := (hP w).top_new R
    filter_upwards [hs.top w R'] with m hm
    simp only [hE]
    exact hR _ (hs.dom m w) hm

end FrameStability

theorem stdStabA (F : Type) [Field F] [NumberField F] [IsCMField F] : TStdStab F := by
  intro ζ δ h
  refine ⟨fun p hp hW => ?_, fun t a b ha ht => FrameStability.scale_std h t a b ha ht⟩
  have hq := FrameStability.stab_seq hp h.dom
  exact ⟨_, _, _, FrameStability.stab_std hp hW h, rfl, hq.2.1, hq.2.2⟩

end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace FrameStability
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem val_mul_inv (a : GL BlockIndex₅ F) : a.val * a⁻¹.val = 1 := by
  rw [← Units.val_mul]; simp

theorem val_inv_mul (a : GL BlockIndex₅ F) : a⁻¹.val * a.val = 1 := by
  rw [← Units.val_mul]; simp

theorem uni_prod {a b : GL BlockIndex₅ F} (ha : IsUni a) (hb : IsUni b) : IsUni (a * b) := by
  have ha' : (a.val.map (cmConjugation F))ᵀ * Sfm F * a.val = Sfm F := ha
  have hb' : (b.val.map (cmConjugation F))ᵀ * Sfm F * b.val = Sfm F := hb
  change ((a * b).val.map (cmConjugation F))ᵀ * Sfm F * (a * b).val = Sfm F
  rw [Units.val_mul, Matrix.map_mul, Matrix.transpose_mul]
  calc _ = (b.val.map (cmConjugation F))ᵀ * ((a.val.map (cmConjugation F))ᵀ * Sfm F * a.val) * b.val := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [ha', hb']

theorem uni_inverse {a : GL BlockIndex₅ F} (ha : IsUni a) : IsUni a⁻¹ := by
  have ha' : (a.val.map (cmConjugation F))ᵀ * Sfm F * a.val = Sfm F := ha
  change ((a⁻¹).val.map (cmConjugation F))ᵀ * Sfm F * (a⁻¹).val = Sfm F
  have h1 : (a⁻¹.val.map (cmConjugation F))ᵀ * (a.val.map (cmConjugation F))ᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Matrix.map_mul, val_mul_inv]
    simp
  conv_lhs => rw [← ha']
  calc _ = ((a⁻¹.val.map (cmConjugation F))ᵀ * (a.val.map (cmConjugation F))ᵀ) * Sfm F * (a.val * a⁻¹.val) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h1, val_mul_inv]; simp

theorem mem_cusp (k : GL BlockIndex₅ F) (one : Fin IwahoriModel.Rank.r) (u : BlockIndex₅ → F) :
    k.val *ᵥ u ∈ cuspSubspace k one ↔ u ∈ standardIsotropicSubspace F one := by
  unfold cuspSubspace
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, he⟩
    have h : y = u := by
      have := congrArg (fun x => k⁻¹.val *ᵥ x) he
      simpa [mulVec_mulVec, val_inv_mul] using this
    rwa [← h]
  · intro h
    exact ⟨u, h, rfl⟩

theorem majorantNormSq_unitary_invariant (P : Matrix BlockIndex₅ BlockIndex₅ ℂ) (hU : Pᴴ * Sfm ℂ * P = Sfm ℂ) (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ)
    (x : BlockIndex₅ → ℂ) : majorantNormSq (P * z) (P *ᵥ x) = majorantNormSq z x := by
  have e : Pᴴ * majorantMatrix (P * z) * P = majorantMatrix z := by
    unfold majorantMatrix
    rw [form_act P hU]
    set W := (zᴴ * Sfm ℂ * z)⁻¹
    have e1 : Pᴴ * (Sfm ℂ * (P * z) * W * (P * z)ᴴ * Sfm ℂ) * P =
        (Pᴴ * Sfm ℂ * P) * z * W * zᴴ * (Pᴴ * Sfm ℂ * P) := by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hU] at e1
    rw [Matrix.mul_sub, Matrix.sub_mul, hU, Matrix.mul_smul, Matrix.smul_mul, e1]
  unfold majorantNormSq
  have e2 : star (P *ᵥ x) ⬝ᵥ (majorantMatrix (P * z) *ᵥ (P *ᵥ x)) = star x ⬝ᵥ ((Pᴴ * majorantMatrix (P * z) * P) *ᵥ x) := by
    rw [star_mulVec, ← dotProduct_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  rw [e2, e]

theorem nrm_act {g : GL BlockIndex₅ F} (hg : IsUni g) (Z : InfiniteFrame F) (u : BlockIndex₅ → F) :
    nrmF (actF g.val Z) (g.val *ᵥ u) = nrmF Z u := by
  unfold nrmF
  refine Finset.prod_congr rfl fun w _ => ?_
  have e : (fun i => w.embedding ((g.val *ᵥ u) i)) =
      g.val.map w.embedding *ᵥ (fun i => w.embedding (u i)) := by
    funext i
    exact RingHom.map_mulVec w.embedding g.val u i
  rw [e]
  exact majorantNormSq_unitary_invariant _ (uni_place hg w) _ _

theorem lat_mul {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} (hs : Submodule.span F (Λ : Set (BlockIndex₅ → F)) = ⊤)
    (x : BlockIndex₅ → F) : ∃ d : 𝓞 F, d ≠ 0 ∧ d • x ∈ Λ := by
  have hx : x ∈ Submodule.span F (Λ : Set (BlockIndex₅ → F)) := by rw [hs]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by simpa using hx⟩
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨d, hd, h1⟩ := ihx
    obtain ⟨e, he, h2⟩ := ihy
    refine ⟨d * e, mul_ne_zero hd he, ?_⟩
    have : (d * e) • (x + y) = e • (d • x) + d • (e • y) := by
      rw [smul_add, mul_smul, mul_comm, mul_smul, smul_comm d e x, smul_comm e d y]
    rw [this]
    exact Λ.add_mem (Λ.smul_mem _ h1) (Λ.smul_mem _ h2)
  | smul c x _ ih =>
    obtain ⟨d, hd, h1⟩ := ih
    obtain ⟨p, q, hq, hc⟩ := IsFractionRing.div_surjective (A := 𝓞 F) c
    have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
    have hqF : algebraMap (𝓞 F) F q ≠ 0 := by simpa using hq0
    refine ⟨q * d, mul_ne_zero hq0 hd, ?_⟩
    have : (q * d) • (c • x) = p • (d • x) := by
      ext i
      simp only [Pi.smul_apply]
      simp only [Algebra.smul_def, smul_eq_mul, map_mul, ← hc, Algebra.algebraMap_self, RingHom.id_apply]
      field_simp
    rw [this]
    exact Λ.smul_mem _ h1

theorem std_dom {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (h : IsStandardBoundarySequence ζ δ) : ∀ m, InDom (ζ m) := h.dom

theorem single_mem (one : Fin IwahoriModel.Rank.r) : (Pi.single (Sum.inl one) 1 : BlockIndex₅ → F) ∈ standardIsotropicSubspace F one :=
  Submodule.subset_span ⟨one, le_rfl, rfl⟩

end FrameStability

theorem stdA (F : Type) [Field F] [NumberField F] [IsCMField F] : THtInf F → WittIsotropicSubspaceIsCusp F → TStd F := by
  intro hH _
  refine ⟨fun ζ hζ g hg => FrameStability.act_neg hg (FrameStability.std_neg hζ), fun Z g hg hZ => FrameStability.act_neg hg hZ,
    fun Z h hd hZ => FrameStability.isNeg_frameChange_of_detProd_ne_zero hd hZ, ?_, ?_⟩
  · intro g g' ζ δ hg hg' hs hW
    have hp : IsUni (g'⁻¹ * g) := FrameStability.uni_prod (FrameStability.uni_inverse hg') hg
    have hg'p : g'.val * (g'⁻¹ * g).val = g.val := by
      rw [Units.val_mul, ← Matrix.mul_assoc, FrameStability.val_mul_inv, Matrix.one_mul]
    have hstab : ∀ v, (g'⁻¹ * g).val *ᵥ v ∈ standardIsotropicSubspace F δ.1 ↔ v ∈ standardIsotropicSubspace F δ.1 := by
      intro v
      rw [← FrameStability.mem_cusp g', mulVec_mulVec, hg'p, hW, FrameStability.mem_cusp]
    obtain ⟨ζ', δ', h, hstd, hsome, hdet, heq⟩ := (stdStabA F ζ δ hs).1 _ hp hstab
    refine ⟨ζ', δ', h, hsome, hstd, fun m => ⟨hdet m, ?_⟩⟩
    have e1 : actF g.val (standardFrame (ζ m)) = actF g'.val (actF (g'⁻¹ * g).val (standardFrame (ζ m))) := by
      funext w
      simp only [actF]
      rw [← Matrix.mul_assoc, ← Matrix.map_mul, hg'p]
    rw [e1, heq m]
    funext w
    simp only [actF, changeFrame₂, Matrix.mul_assoc]
  · intro Γ Λ n g ζ δ hA hg hs Z₀ φ γ h hZ₀ hφ hγ hdet hT
    obtain ⟨d, hd, hv⟩ := FrameStability.lat_mul hA.span (g.val *ᵥ (Pi.single (Sum.inl δ.1) 1 : BlockIndex₅ → F))
    set u : BlockIndex₅ → F := d • (Pi.single (Sum.inl δ.1) 1 : BlockIndex₅ → F) with hu
    have hgu : g.val *ᵥ u = d • (g.val *ᵥ (Pi.single (Sum.inl δ.1) 1 : BlockIndex₅ → F)) := by
      ext i
      simp [hu, mulVec, dotProduct, Algebra.smul_def, Finset.mul_sum, Pi.single_apply]
      ring
    have hu0 : u ≠ 0 := by
      intro h0
      have := congrFun h0 (Sum.inl δ.1)
      simp [hu, hd] at this
    have hv0 : g.val *ᵥ u ≠ 0 := by
      intro h0
      apply hu0
      have := congrArg (fun x => g⁻¹.val *ᵥ x) h0
      simpa [mulVec_mulVec, FrameStability.val_inv_mul] using this
    have huW : u ∈ standardIsotropicSubspace F δ.1 := by
      have h1 := FrameStability.single_mem (F := F) δ.1
      have e : u = (algebraMap (𝓞 F) F d) • (Pi.single (Sum.inl δ.1) 1 : BlockIndex₅ → F) := by
        ext i
        simp [hu, Algebra.smul_def]
      rw [e]
      exact Submodule.smul_mem _ _ h1
    have hshort := (FrameStability.short_top hs u huW).comp hφ.tendsto_atTop
    refine hH Γ Λ n hA (fun m => actF g.val (standardFrame (ζ (φ m)))) (fun _ => g.val *ᵥ u)
      (fun m => FrameStability.act_neg hg (FrameStability.std_neg (FrameStability.std_dom hs _)))
      (fun _ => ⟨by rw [hgu]; exact hv, hv0⟩) ?_
      ⟨fun m => ⟨γ m, hγ m⟩, h, Z₀, hZ₀, hdet, hT⟩
    simp only [FrameStability.nrm_act hg]
    exact hshort

end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace SeriesFamilyConstruction

def szF (f : InfiniteFrame F → ℂ) (k : ℕ) (Z : InfiniteFrame F) : ℝ := ‖f Z‖ ^ 2 * petF Z ^ k

lemma peterssonFactor_unitary_invariant {g : GL BlockIndex₅ F} (hg : IsUni g) (Z : InfiniteFrame F) : petF (actF g.val Z) = petF Z := by
  unfold petF
  refine Finset.prod_congr rfl fun w _ => ?_
  simp only [actF]
  rw [FrameStability.form_act _ (FrameStability.uni_place hg w)]

lemma peterssonFactor_changeFrame (Z : InfiniteFrame F) (h : PlacewiseMatrix F) : petF (changeFrame₂ Z h) = petF Z * ‖placeDetProduct h‖ ^ 2 := by
  unfold petF placeDetProduct
  rw [norm_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  simp only [changeFrame₂]
  have e : -((Z w * h w)ᴴ * Sfm ℂ * (Z w * h w)) = (h w)ᴴ * (-((Z w)ᴴ * Sfm ℂ * Z w)) * h w := by
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
  have e2 : star (h w).det * (h w).det = ((‖(h w).det‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
  rw [e, det_mul, det_mul, det_conjTranspose]
  have e3 : star (h w).det * (-((Z w)ᴴ * Sfm ℂ * Z w)).det * (h w).det =
      (-((Z w)ᴴ * Sfm ℂ * Z w)).det * (star (h w).det * (h w).det) := by ring
  rw [e3, e2, Complex.re_mul_ofReal]

variable {Γ : Subgroup (GL BlockIndex₅ F)} {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} {n k : ℕ} {f : InfiniteFrame F → ℂ}

lemma sz_chg (hf : IsUnitaryModularForm Γ k f) {Z : InfiniteFrame F} (hZ : IsNeg Z) {h : PlacewiseMatrix F} (hh : placeDetProduct h ≠ 0) :
    szF f k (changeFrame₂ Z h) = szF f k Z := by
  have e := hf.hom Z h hZ hh
  unfold szF
  rw [peterssonFactor_changeFrame, ← e, norm_mul, norm_pow]
  ring

lemma sz_act (hA : Arith Γ Λ n) (hf : IsUnitaryModularForm Γ k f) {γ : GL BlockIndex₅ F} (hγ : γ ∈ Γ) {Z : InfiniteFrame F} (hZ : IsNeg Z) :
    szF f k (actF γ.val Z) = szF f k Z := by
  unfold szF
  rw [hf.inv γ hγ Z hZ, peterssonFactor_unitary_invariant (hA.uni γ hγ)]

lemma sz_pow (e : ℕ) (Z : InfiniteFrame F) : szF (fun Z => f Z ^ e) (k * e) Z = szF f k Z ^ e := by
  unfold szF
  rw [norm_pow]
  ring

lemma sz_nonneg {Z : InfiniteFrame F} (hZ : IsNeg Z) : 0 ≤ szF f k Z := by
  have := ArcDecayEstimates.peterssonFactor_pos hZ
  unfold szF
  positivity

lemma isUnitaryModularForm_pow (hf : IsUnitaryModularForm Γ k f) (e : ℕ) : IsUnitaryModularForm Γ (k * e) (fun Z => f Z ^ e) := by
  let _ : NormedAddCommGroup (Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℂ (Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) := Matrix.normedSpace
  refine ⟨hf.hol.pow e, fun Z h hZ hd => ?_, fun γ hγ Z hZ => ?_⟩
  · have := hf.hom Z h hZ hd
    rw [← this, mul_pow, pow_mul]
  · rw [hf.inv γ hγ Z hZ]

lemma mod_pow (hf : HasLatticeModerateGrowth Λ k f) (e : ℕ) : HasLatticeModerateGrowth Λ (k * e) (fun Z => f Z ^ e) := by
  obtain ⟨C, c, hb⟩ := hf
  refine ⟨C ^ e, c * e, fun Z hZ H hH hv => ?_⟩
  have h1 := hb Z hZ H hH hv
  have h0 : 0 ≤ ‖f Z‖ ^ 2 * petF Z ^ k := sz_nonneg hZ
  calc ‖f Z ^ e‖ ^ 2 * petF Z ^ (k * e) = (‖f Z‖ ^ 2 * petF Z ^ k) ^ e := by rw [norm_pow]; ring
    _ ≤ (C * H ^ c) ^ e := pow_le_pow_left₀ h0 h1 e
    _ = C ^ e * H ^ (c * e) := by
      rw [mul_pow, ← Real.rpow_natCast (H ^ c) e, ← Real.rpow_mul (by linarith)]

lemma hasBoundaryValues_pow (hf : HasBoundaryValuesVariant f) (e : ℕ) : HasBoundaryValuesVariant (fun Z => f Z ^ e) := fun g hg => by
  obtain ⟨v, hd, ht⟩ := hf g hg
  refine ⟨fun b => v b ^ e, fun c => ?_, fun ζ δ h => (ht ζ δ h).pow e⟩
  let _ : NormedAddCommGroup (Matrix (BIx c) (BIx c) ℂ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℂ (Matrix (BIx c) (BIx c) ℂ) := Matrix.normedSpace
  exact (hd c).pow e

lemma peterssonFactor_standardFrame (ζ : PlacewiseMatrix F) : petF (standardFrame ζ) = ∏ w, (-(ζ w + (ζ w)ᴴ)).det.re := by
  unfold petF
  refine Finset.prod_congr rfl fun w _ => ?_
  simp only [standardFrame]
  rw [FrameStability.std_form]

lemma vectorNormSq_pos {x : Fin IwahoriModel.Rank.r → ℂ} (hx : x ≠ 0) : 0 < FrameStability.euclideanNormSq x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  have h1 : 0 < ‖x i‖ := norm_pos_iff.2 hi
  exact lt_of_lt_of_le (by positivity) (FrameStability.norm_sq_le_euclideanNormSq x i)

lemma pos_of_low {H : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hH : H.IsHermitian) {κ : ℝ} (hκ : 0 < κ)
    (hq : ∀ b, κ * FrameStability.euclideanNormSq b ≤ FrameStability.matrixQuadForm H b) :
    (H - ((κ / 2 : ℝ) : ℂ) • (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ)).PosDef := by
  refine FrameStability.posdef_of_quad (FrameStability.herm_sub_smul hH _) fun x hx => ?_
  rw [FrameStability.quad_sub_smul]
  have h1 := vectorNormSq_pos hx
  have h2 := hq x
  nlinarith

lemma det_of_low {H : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hH : H.IsHermitian) {κ : ℝ} (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) (hq : ∀ b, κ * FrameStability.euclideanNormSq b ≤ FrameStability.matrixQuadForm H b) {c : Fin IwahoriModel.Rank.r}
    (ht : (H - (((2 * (1 / (κ / 4)) ^ IwahoriModel.Rank.r : ℝ)) : ℂ) • initialProjector c).PosDef) : 1 ≤ H.det.re := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = κ / 4 := ⟨_, rfl⟩
  rw [← hp] at ht
  have hp0 : 0 < p := by rw [hp]; positivity
  have hp1 : p ≤ 1 := by rw [hp]; linarith
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (1 / p) ^ IwahoriModel.Rank.r := ⟨_, rfl⟩
  rw [← hT] at ht
  have hT0 : 0 < T := by rw [hT]; positivity
  let d : Fin IwahoriModel.Rank.r → ℝ := fun i => p + if i ≤ c then T else 0
  have hd : ∀ i, p ≤ d i := fun i => by
    simp only [d]
    split_ifs <;> linarith
  have hA : (diagonal fun i => (d i : ℂ)).PosSemidef := by
    refine PosSemidef.diagonal fun i => ?_
    exact Complex.zero_le_real.2 (hp0.le.trans (hd i))
  have e : H - diagonal (fun i => (d i : ℂ)) = ((1 / 2 : ℝ) : ℂ) • (H - ((2 * T : ℝ) : ℂ) • initialProjector c) +
      ((1 / 2 : ℝ) : ℂ) • (H - ((κ / 2 : ℝ) : ℂ) • (1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hc : i ≤ c
      · simp [d, initialProjector, hc, hp]; ring
      · simp [d, initialProjector, hc, hp]; ring
    · simp [initialProjector, hij]; ring
  have h2 : (H - diagonal (fun i => (d i : ℂ))).PosSemidef := by
    rw [e]
    refine PosSemidef.add ?_ ?_
    · exact ht.posSemidef.smul (Complex.zero_le_real.2 (by norm_num))
    · exact (pos_of_low hH hκ hq).posSemidef.smul (Complex.zero_le_real.2 (by norm_num))
  have h3 := ComplexMatrixInequalities.det_mono hA h2
  refine le_trans ?_ h3
  rw [det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re, ← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ c)]
  have h4 : p ^ IwahoriModel.Rank.r ≤ ∏ i ∈ Finset.univ.erase c, d i := by
    calc p ^ IwahoriModel.Rank.r ≤ p ^ (Finset.univ.erase c).card :=
          pow_le_pow_of_le_one hp0.le hp1 (by simp)
      _ = ∏ _i ∈ Finset.univ.erase c, p := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hp0.le) (fun i _ => hd i)
  have h5 : T ≤ d c := by simp [d]; linarith
  have h6 : T * p ^ IwahoriModel.Rank.r = 1 := by
    rw [hT, ← mul_pow]
    field_simp
    simp
  calc (1 : ℝ) = T * p ^ IwahoriModel.Rank.r := h6.symm
    _ ≤ _ := mul_le_mul h5 h4 (by positivity) (hT0.le.trans h5)

lemma eventually_one_le_peterssonFactor {ζ : ℕ → PlacewiseMatrix F} {δ : CuspBoundaryDatum F} (h : IsStandardBoundarySequence ζ δ) : ∀ᶠ m in atTop, 1 ≤ petF (standardFrame (ζ m)) := by
  have hp : ∀ w, ∀ᶠ m in atTop, 1 ≤ (-(ζ m w + (ζ m w)ᴴ)).det.re := by
    intro w
    obtain ⟨κ, hκ, hq⟩ := FrameStability.low_q h w
    have hκ' : 0 < min κ 1 := lt_min hκ one_pos
    filter_upwards [hq, h.top w (2 * (1 / (min κ 1 / 4)) ^ IwahoriModel.Rank.r)] with m h1 h2
    refine det_of_low (h.dom m w).isHermitian hκ' (min_le_right _ _) (fun b => ?_) h2
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (FrameStability.euclideanNormSq_nonneg b)).trans (h1 b)
  filter_upwards [eventually_all.2 hp] with m hm
  rw [peterssonFactor_standardFrame]
  calc (1 : ℝ) = ∏ _w : InfinitePlace F, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun w _ => hm w)

end SeriesFamilyConstruction
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace SeriesFamilyConstruction

lemma countable_field : Countable F := by
  have e := (Module.finBasis ℚ F).equivFun
  exact e.toEquiv.injective.countable

lemma countable_pairs : Countable (Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F × ℕ) := by
  have : Countable F := countable_field
  have : Countable (Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) := inferInstanceAs (Countable (BlockIndex₅ → Fin IwahoriModel.Rank.r → F))
  infer_instance

lemma act_std_cont (g : Matrix BlockIndex₅ BlockIndex₅ F) : Continuous (fun ζ : PlacewiseMatrix F => actF g (standardFrame ζ)) := by
  refine continuous_pi fun w => ?_
  simp only [actF, standardFrame]
  refine continuous_const.matrix_mul ?_
  refine continuous_matrix fun i j => ?_
  rcases i with i | i
  · simp only [fromRows_apply_inl]
    exact (continuous_apply_apply i j).comp (continuous_apply w)
  · simpa using continuous_const

lemma continuous_peterssonFactor : Continuous (petF : InfiniteFrame F → ℝ) := by
  unfold petF
  refine continuous_finsetProd _ fun w _ => Complex.continuous_re.comp (Continuous.matrix_det ?_)
  exact ((((continuous_apply w).matrix_conjTranspose).matrix_mul continuous_const).matrix_mul
    (continuous_apply w)).neg

variable {Γ : Subgroup (GL BlockIndex₅ F)} {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} {n : ℕ}

lemma seq_red {G₀ : Finset (GL BlockIndex₅ F)} {𝔖 : Set (PlacewiseMatrix F)} (hS : IsSieg Γ G₀ 𝔖) {Zs : ℕ → InfiniteFrame F}
    (hZ : ∀ m, IsNeg (Zs m)) :
    ∃ (g : GL BlockIndex₅ F) (ζ : ℕ → PlacewiseMatrix F) (θ : ℕ → ℕ), g ∈ G₀ ∧ StrictMono θ ∧
      (∀ m, ∃ γ ∈ Γ, ∃ h, placeDetProduct h ≠ 0 ∧ actF γ.val (Zs (θ m)) = changeFrame₂ (actF g.val (standardFrame (ζ m))) h) ∧
      (∀ m, InDom (ζ m)) ∧ ((∃ ζ₀, InDom ζ₀ ∧ Tendsto ζ atTop (𝓝 ζ₀)) ∨ ∃ δ, IsStandardBoundarySequence ζ δ) := by
  choose γ hγ g hg ζ hζ h hh e using fun m => hS.cov (Zs m) (hZ m)
  have hfr : ∃ g₀ ∈ G₀, ∃ᶠ m in atTop, g m = g₀ := by
    by_contra hc
    push Not at hc
    have h1 : ∀ᶠ m in atTop, ∀ g₀ ∈ G₀, g m ≠ g₀ :=
      (Filter.eventually_all_finset G₀).2 fun g₀ h₀ => by simpa using hc g₀ h₀
    obtain ⟨m, hm⟩ := h1.exists
    exact hm _ (hg m) rfl
  obtain ⟨g₀, hg₀, hf⟩ := hfr
  obtain ⟨θ₁, hθ₁, hs₁⟩ := extraction_of_frequently_atTop hf
  obtain ⟨φ, hφ, halt⟩ := hS.sub (ζ ∘ θ₁) fun m => hζ _
  refine ⟨g₀, ζ ∘ θ₁ ∘ φ, θ₁ ∘ φ, hg₀, hθ₁.comp hφ, fun m => ?_, fun m => hS.dom _ (hζ _), halt⟩
  refine ⟨γ (θ₁ (φ m)), hγ _, h (θ₁ (φ m)), hh _, ?_⟩
  have := e (θ₁ (φ m))
  rw [hs₁] at this
  exact this

theorem low_exists {G₀ : Finset (GL BlockIndex₅ F)} {𝔖 : Set (PlacewiseMatrix F)} (hA : Arith Γ Λ n) (hS : IsSieg Γ G₀ 𝔖)
    (hE : ∀ L, IsSemi L → ∀ k, IsWt k → IsUnitaryModularForm Γ k (poincareEisensteinSeries Γ L k)) (hNz : TNz F) (hNzI : InteriorNonvanishingSeparation F) :
    ∃ (S : Finset (Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F × ℕ)) (c : ℝ), 0 < c ∧ (∀ p ∈ S, IsSemi p.1 ∧ IsWt p.2) ∧
      ∀ Z, IsNeg Z → ∃ p ∈ S, c ≤ szF (poincareEisensteinSeries Γ p.1 p.2) p.2 Z := by
  classical
  have := countable_pairs (F := F)
  obtain ⟨e, he⟩ := exists_surjective_nat (Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F × ℕ)
  by_contra hcon
  push Not at hcon
  let Sn : ℕ → Finset (Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F × ℕ) := fun N =>
    ((Finset.range N).image e).filter (fun p => IsSemi p.1 ∧ IsWt p.2)
  have step : ∀ N : ℕ, ∃ Z, IsNeg Z ∧ ∀ p ∈ Sn N, szF (poincareEisensteinSeries Γ p.1 p.2) p.2 Z < 1 / ((N : ℝ) + 1) :=
    fun N => hcon (Sn N) (1 / ((N : ℝ) + 1)) (by positivity) (fun p hp => (Finset.mem_filter.1 hp).2)
  choose Zs hZ hsm using step
  obtain ⟨g, ζ, θ, hg, hθ, hrel, hdom, halt⟩ := seq_red hS hZ
  have hgU := hS.uni g hg
  have hW : ∀ m, IsNeg (actF g.val (standardFrame (ζ m))) := fun m => FrameStability.act_neg hgU (FrameStability.std_neg (hdom m))
  have hto : ∀ L k, IsSemi L → IsWt k →
      Tendsto (fun m => szF (poincareEisensteinSeries Γ L k) k (actF g.val (standardFrame (ζ m)))) atTop (𝓝 0) := by
    intro L k h1 h2
    obtain ⟨j, hj⟩ := he (L, k)
    have hmf := hE L h1 k h2
    have hbd : ∀ m, j < m → szF (poincareEisensteinSeries Γ L k) k (actF g.val (standardFrame (ζ m))) ≤ 1 / ((m : ℝ) + 1) := by
      intro m hm
      obtain ⟨γ, hγ, h, hh, e1⟩ := hrel m
      have e2 : szF (poincareEisensteinSeries Γ L k) k (actF g.val (standardFrame (ζ m))) = szF (poincareEisensteinSeries Γ L k) k (Zs (θ m)) := by
        rw [← sz_chg hmf (hW m) hh, ← e1, sz_act hA hmf hγ (hZ _)]
      rw [e2]
      have hjm : j < θ m := lt_of_lt_of_le hm (hθ.id_le m)
      have hmem : (L, k) ∈ Sn (θ m) :=
        Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨j, Finset.mem_range.2 hjm, hj⟩, h1, h2⟩
      refine (hsm (θ m) _ hmem).le.trans ?_
      have : (m : ℝ) ≤ θ m := by exact_mod_cast hθ.id_le m
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    refine squeeze_zero' (Eventually.of_forall fun m => sz_nonneg (hW m)) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_gt_atTop j] with m hm using hbd m hm
  rcases halt with ⟨ζ₀, hd₀, ht⟩ | ⟨δ, hδ⟩
  · have hW₀ : IsNeg (actF g.val (standardFrame ζ₀)) := FrameStability.act_neg hgU (FrameStability.std_neg hd₀)
    have hWt : Tendsto (fun m => actF g.val (standardFrame (ζ m))) atTop (𝓝 (actF g.val (standardFrame ζ₀))) :=
      ((act_std_cont g.val).tendsto ζ₀).comp ht
    obtain ⟨⟨L, hL, k₀, hk⟩, -⟩ := hNzI Γ Λ n hA _ hW₀
    have hkw : IsWt (2 * (k₀ + (2 * IwahoriModel.Rank.r) ^ IwahoriModel.Rank.r + 1)) := ⟨even_two_mul _, by omega⟩
    have hne := hk _ (by omega) hkw
    have hmf := hE L hL _ hkw
    have h1 : Tendsto (fun m => poincareEisensteinSeries Γ L (2 * (k₀ + (2 * IwahoriModel.Rank.r) ^ IwahoriModel.Rank.r + 1)) (actF g.val (standardFrame (ζ m)))) atTop
        (𝓝 (poincareEisensteinSeries Γ L (2 * (k₀ + (2 * IwahoriModel.Rank.r) ^ IwahoriModel.Rank.r + 1)) (actF g.val (standardFrame ζ₀)))) :=
      (hmf.hol.continuousOn _ hW₀).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hWt, Eventually.of_forall hW⟩)
    have h2 := (h1.norm.pow 2).mul (((continuous_peterssonFactor.tendsto _).comp hWt).pow (2 * (k₀ + (2 * IwahoriModel.Rank.r) ^ IwahoriModel.Rank.r + 1)))
    have h3 := tendsto_nhds_unique h2 (hto L _ hL hkw)
    have h4 := ArcDecayEstimates.peterssonFactor_pos hW₀
    have h5 : 0 < ‖poincareEisensteinSeries Γ L (2 * (k₀ + (2 * IwahoriModel.Rank.r) ^ IwahoriModel.Rank.r + 1)) (actF g.val (standardFrame ζ₀))‖ := norm_pos_iff.2 hne
    have h6 := mul_pos (pow_pos h5 2) (pow_pos h4 (2 * (k₀ + (2 * IwahoriModel.Rank.r) ^ IwahoriModel.Rank.r + 1)))
    linarith
  · obtain ⟨L, k₀, hL, -, hk⟩ := hNz Γ Λ n hA g hgU ζ δ hδ
    have hkw : IsWt (2 * (k₀ + (2 * IwahoriModel.Rank.r) ^ IwahoriModel.Rank.r + 1)) := ⟨even_two_mul _, by omega⟩
    refine hk _ (by omega) hkw ?_
    have h1 : Tendsto (fun m => ‖poincareEisensteinSeries Γ L (2 * (k₀ + (2 * IwahoriModel.Rank.r) ^ IwahoriModel.Rank.r + 1)) (actF g.val (standardFrame (ζ m)))‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_ (hto L _ hL hkw)
      filter_upwards [eventually_one_le_peterssonFactor hδ] with m hm
      unfold szF
      rw [peterssonFactor_unitary_invariant hgU]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hm)
    have h2 := (Real.continuous_sqrt.tendsto _).comp h1
    simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h2
    exact tendsto_zero_iff_norm_tendsto_zero.2 (by simpa using h2)

end SeriesFamilyConstruction
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def seriesTerm₂ (Γ : Subgroup (GL BlockIndex₅ F)) (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) (k : ℕ) (q : Γ ⧸ subspaceStabiliser Γ (spanL L))
    (Z : InfiniteFrame F) : ℂ :=
  ((planeFramePairing (q.out.1.val * L) Z) ^ k)⁻¹

def SeriesTermsDominated (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ L, IsSemi L → ∀ k, IsWt k →
    ∀ g : GL BlockIndex₅ F, IsUni g → ∀ ζ δ, IsStandardBoundarySequence ζ δ → ∃ b : Γ ⧸ subspaceStabiliser Γ (spanL L) → ℝ, Summable b ∧
      ∀ᶠ m in atTop, ∀ q, ‖seriesTerm₂ Γ L k q (actF g.val (standardFrame (ζ m)))‖ ≤ b q

def TermwiseBoundaryLimits (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ M : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F, IsSemi M → ∀ k : ℕ, 0 < k → ∀ g : GL BlockIndex₅ F, IsUni g →
    ∃ ℓ : CuspBoundaryDatum F → ℂ, (∀ ζ δ, IsStandardBoundarySequence ζ δ →
        Tendsto (fun m => ((planeFramePairing M (actF g.val (standardFrame (ζ m)))) ^ k)⁻¹) atTop (𝓝 (ℓ δ))) ∧
      ∀ δ, ℓ δ ≠ 0 → cuspSubspace g δ.1 ≤ spanL M

def BoundaryValueHolomorphic (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ L, IsSemi L → ∀ k, IsWt k →
    ∀ g : GL BlockIndex₅ F, IsUni g → ∀ v : CuspBoundaryDatum F → ℂ,
      (∀ ζ δ, IsStandardBoundarySequence ζ δ → Tendsto (fun m => poincareEisensteinSeries Γ L k (actF g.val (standardFrame (ζ m)))) atTop (𝓝 (v δ))) →
      ∀ c, DifferentiableOn ℂ (fun z : BoundaryCoordinates F c => v ⟨c, z⟩) {z | InBoundaryDomain z}

namespace SeriesBoundaryLimits

theorem vec_map (w : InfinitePlace F) {n m : Type} [Fintype m] (M : Matrix n m F) (v : m → F) :
    (fun i => w.embedding ((M *ᵥ v) i)) = M.map w.embedding *ᵥ fun i => w.embedding (v i) := by
  funext i
  exact RingHom.map_mulVec w.embedding M v i

theorem form_vec {m : Type} [Fintype m] (B : Matrix BlockIndex₅ m ℂ) (v : m → ℂ) :
    star v ⬝ᵥ ((Bᴴ * Sfm ℂ * B) *ᵥ v) = star (B *ᵥ v) ⬝ᵥ (Sfm ℂ *ᵥ (B *ᵥ v)) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

theorem iso_std (y : BlockIndex₅ → ℂ) (h0 : ∀ i, y (Sum.inr i) = 0) :
    star y ⬝ᵥ (Sfm ℂ *ᵥ y) = 0 := by
  simp [Sfm, dotProduct, mulVec, fromBlocks, Fintype.sum_sum_type, h0]

theorem std_low {one : Fin IwahoriModel.Rank.r} {y : BlockIndex₅ → F} (hy : y ∈ standardIsotropicSubspace F one) (i : Fin IwahoriModel.Rank.r) :
    y (Sum.inr i) = 0 := by
  induction hy using Submodule.span_induction with
  | mem x hx => obtain ⟨j, _, rfl⟩ := hx; simp
  | zero => rfl
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]

theorem form_map (w : InfinitePlace F) (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) :
    ((L.map (cmConjugation F))ᵀ * Sfm F * L).map w.embedding =
      (L.map w.embedding)ᴴ * Sfm ℂ * L.map w.embedding := by
  rw [Matrix.map_mul, Matrix.map_mul, FrameStability.splitForm_map_place_embedding]
  congr 2
  ext i j
  simp [conjTranspose_apply, FrameStability.conj_place]

theorem semi_act {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} (hL : IsSemi L) {γ : GL BlockIndex₅ F} (hγ : IsUni γ) :
    IsSemi (γ.val * L) := by
  refine ⟨fun v v' h => hL.1 ?_, fun w => ?_⟩
  · have h' := congrArg (fun x => γ⁻¹.val *ᵥ x) h
    simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, FrameStability.val_inv_mul] using h'
  · have e1 : ((γ.val * L).map w.embedding)ᴴ * Sfm ℂ * (γ.val * L).map w.embedding =
        (L.map w.embedding)ᴴ * ((γ.val.map w.embedding)ᴴ * Sfm ℂ * γ.val.map w.embedding) *
          L.map w.embedding := by
      rw [Matrix.map_mul, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [e1, FrameStability.uni_place hγ w]
    exact hL.2 w

end SeriesBoundaryLimits
end UnitaryCusps

namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace SeriesBoundaryLimits
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem rad_of_cusp {L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F} (hL : IsSemi L) {g γ : GL BlockIndex₅ F} (hg : IsUni g)
    (hγ : IsUni γ) (one : Fin IwahoriModel.Rank.r) (h : cuspSubspace g one ≤ spanL (γ.val * L)) :
    (cuspSubspace g one).map (γ⁻¹).val.mulVecLin ≤ planeRadical L := by
  intro u hu
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hu
  obtain ⟨a, ha⟩ := h hx
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
  simp only [Matrix.mulVecLin_apply] at ha ⊢
  have hinv : γ⁻¹.val *ᵥ ((γ.val * L) *ᵥ a) = L *ᵥ a := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, FrameStability.val_inv_mul, Matrix.one_mul]
  have hLa : L *ᵥ a = (γ⁻¹ * g).val *ᵥ y := by
    rw [← hinv, ha, Units.val_mul, ← Matrix.mulVec_mulVec]
  have hP := FrameStability.uni_prod (FrameStability.uni_inverse hγ) hg
  have y0 := std_low hy
  have hker : ((L.map (cmConjugation F))ᵀ * Sfm F * L) *ᵥ a = 0 := by
    funext i
    refine (map_eq_zero_iff _ (InfinitePlace.embedding (Classical.arbitrary (InfinitePlace F))).injective).1 ?_
    set w := Classical.arbitrary (InfinitePlace F)
    have e2 := congrFun (vec_map w ((L.map (cmConjugation F))ᵀ * Sfm F * L) a) i
    rw [e2, form_map]
    have hz : star (fun j => w.embedding (a j)) ⬝ᵥ (((L.map w.embedding)ᴴ * Sfm ℂ * L.map w.embedding) *ᵥ
        fun j => w.embedding (a j)) = 0 := by
      rw [form_vec, ← vec_map, hLa, vec_map, ← form_vec, FrameStability.uni_place hP w]
      exact iso_std _ fun i => by simp [y0]
    rw [(hL.2 w).dotProduct_mulVec_zero_iff] at hz
    rw [hz]; rfl
  exact ⟨a, hker, hLa.trans (by rw [Units.val_mul, ← Matrix.mulVec_mulVec])⟩

end SeriesBoundaryLimits

variable {F : Type} [Field F] [NumberField F] [IsCMField F]
open SeriesBoundaryLimits in
theorem boundaryValues_of_dominated_termwise_holomorphic (hD : SeriesTermsDominated F) (hT : TermwiseBoundaryLimits F) (hH : BoundaryValueHolomorphic F) : SeriesBoundaryValues F := by
  intro Γ Λ n hA L hL k hk
  have hk0 : 0 < k := by obtain ⟨_, h⟩ := hk; omega
  have key : ∀ g : GL BlockIndex₅ F, IsUni g → ∃ ℓ : (Γ ⧸ subspaceStabiliser Γ (spanL L)) → CuspBoundaryDatum F → ℂ,
      (∀ ζ δ, IsStandardBoundarySequence ζ δ → Tendsto (fun m => poincareEisensteinSeries Γ L k (actF g.val (standardFrame (ζ m)))) atTop
        (𝓝 (∑' q, ℓ q δ))) ∧ ∀ q δ, ℓ q δ ≠ 0 → cuspSubspace g δ.1 ≤ spanL (q.out.1.val * L) := by
    intro g hg
    choose ℓ hℓ hℓ' using fun q : Γ ⧸ subspaceStabiliser Γ (spanL L) =>
      hT _ (semi_act hL (hA.uni _ q.out.2)) k hk0 g hg
    refine ⟨ℓ, fun ζ δ hs => ?_, hℓ'⟩
    obtain ⟨b, hb, hbd⟩ := hD Γ Λ n hA L hL k hk g hg ζ δ hs
    exact tendsto_tsum_of_dominated_convergence hb (fun q => hℓ q ζ δ hs) hbd
  refine ⟨fun g hg => ?_, fun g hg ζ δ hs hn => ?_⟩
  · obtain ⟨ℓ, h1, _⟩ := key g hg
    exact ⟨_, hH Γ Λ n hA L hL k hk g hg _ h1, h1⟩
  · obtain ⟨ℓ, h1, h2⟩ := key g hg
    have hne : ∑' q, ℓ q δ ≠ 0 := fun h0 => hn (h0 ▸ h1 ζ δ hs)
    obtain ⟨q, hq⟩ : ∃ q, ℓ q δ ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hne (by simp [hc])
    exact ⟨(q.out.1)⁻¹, Γ.inv_mem q.out.2, rad_of_cusp hL hg (hA.uni _ q.out.2) _ (h2 q δ hq)⟩

end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace SeriesBoundaryLimits
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
open FrameStability

theorem peterssonFactor_pos_of_isNeg {Z : InfiniteFrame F} (hZ : IsNeg Z) : 0 < petF Z :=
  Finset.prod_pos fun w _ => (Complex.pos_iff.1 (hZ w).det_pos).1

theorem sum_at (h1 : TermGramDeterminantBound F) (h2 : EpsteinOrbitSummability F) {Γ : Subgroup (GL BlockIndex₅ F)} {Λ n} (hA : Arith Γ Λ n) {L}
    (hL : IsSemi L) {k} (hk : IsWt k) {Z₀ : InfiniteFrame F} (hZ : IsNeg Z₀) :
    (∀ q : Γ ⧸ subspaceStabiliser Γ (spanL L), 0 < ‖planeFramePairing (q.out.1.val * L) Z₀‖) ∧
      Summable fun q => ‖seriesTerm₂ Γ L k q Z₀‖ := by
  obtain ⟨c, hc, hc1⟩ := h1
  obtain ⟨hpos, hsum⟩ := h2 Γ Λ n hA L hL k hk Z₀ hZ
  have hp := peterssonFactor_pos_of_isNeg hZ
  have key : ∀ q : Γ ⧸ subspaceStabiliser Γ (spanL L),
      c * petF Z₀ * gdet Z₀ (q.out.1.val * L) ≤ ‖planeFramePairing (q.out.1.val * L) Z₀‖ ^ 2 := fun q => by
    have := hc1 Z₀ hZ _ (semi_act hL (hA.uni _ q.out.2))
    linarith
  have hq : ∀ q : Γ ⧸ subspaceStabiliser Γ (spanL L), 0 < ‖planeFramePairing (q.out.1.val * L) Z₀‖ := by
    intro q
    have h0 : 0 < c * petF Z₀ * gdet Z₀ (q.out.1.val * L) := by have := hpos q; positivity
    have h3 := h0.trans_le (key q)
    by_contra hh
    have : ‖planeFramePairing (q.out.1.val * L) Z₀‖ = 0 := le_antisymm (not_lt.1 hh) (norm_nonneg _)
    rw [this] at h3
    norm_num at h3
  refine ⟨hq, ?_⟩
  refine Summable.of_nonneg_of_le (fun q => norm_nonneg _) (fun q => ?_)
    (hsum.mul_left (((c * petF Z₀) ^ (k / 2))⁻¹))
  set j := k / 2 with hj
  have hk2 : k = 2 * j := by obtain ⟨i, hi⟩ := hk.1; omega
  unfold seriesTerm₂
  rw [norm_inv, norm_pow, hk2, pow_mul, ← mul_inv, ← mul_pow]
  have h0 : 0 < c * petF Z₀ * gdet Z₀ (q.out.1.val * L) := by have := hpos q; positivity
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ h0.le (key q) j)

end SeriesBoundaryLimits

variable {F : Type} [Field F] [NumberField F] [IsCMField F]
open SeriesBoundaryLimits FrameStability in
theorem bvDom (h1 : TermGramDeterminantBound F) (h2 : EpsteinOrbitSummability F) (h4 : TermDominationOnRegion F) : SeriesTermsDominated F := by
  intro Γ Λ n hA L hL k hk g hg ζ δ hs
  obtain ⟨c, C, hc, hev⟩ := std_reg hs
  obtain ⟨κ, hκ, hκb⟩ := h4 c C hc
  have hdom1 : InDom (fun _ => (-1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) : PlacewiseMatrix F) := by
    intro w
    show (-((-1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) + (-1)ᴴ)).PosDef
    have e : -((-1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) + (-1)ᴴ) = 1 + 1 := by
      rw [conjTranspose_neg, conjTranspose_one, neg_add, neg_neg]
    rw [e]
    exact Matrix.PosDef.one.add Matrix.PosDef.one
  have hZ₀ : IsNeg (actF g.val (standardFrame fun _ => (-1 : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ))) :=
    act_neg hg (std_neg hdom1)
  obtain ⟨hq, hsum⟩ := sum_at h1 h2 hA hL hk hZ₀
  refine ⟨fun q => (κ ^ k)⁻¹ * ‖seriesTerm₂ Γ L k q (actF g.val (standardFrame fun _ => -1))‖, hsum.mul_left _, ?_⟩
  filter_upwards [hev] with m hm q
  have hγ := hA.uni _ q.out.2
  have hM : IsSemi (g⁻¹.val * (q.out.1.val * L)) := semi_act (semi_act hL hγ) (uni_inverse hg)
  have e : ∀ Z, planeFramePairing (q.out.1.val * L) (actF g.val Z) =
      StabiliserUnitReal.embeddingProduct g.val.det * planeFramePairing (g⁻¹.val * (q.out.1.val * L)) Z := by
    intro Z
    rw [← StabiliserUnitReal.planeFramePairing_act, ← Matrix.mul_assoc, val_mul_inv, Matrix.one_mul]
  have hb := hκb (ζ m) (hs.dom m) hm _ hM
  have hq0 := hq q
  unfold seriesTerm₂
  rw [e] at hq0
  rw [e, e, norm_inv, norm_inv, norm_pow, norm_pow, norm_mul, norm_mul]
  rw [norm_mul] at hq0
  set d := ‖StabiliserUnitReal.embeddingProduct g.val.det‖
  set p₀ := ‖planeFramePairing (g⁻¹.val * (q.out.1.val * L)) (standardFrame fun _ => -1)‖
  have hd : 0 < d := by
    by_contra h
    have h0 : d = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [h0, zero_mul] at hq0
    exact lt_irrefl 0 hq0
  have hp0 : 0 < p₀ := by
    by_contra h
    have h0 : p₀ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [h0, mul_zero] at hq0
    exact lt_irrefl 0 hq0
  calc ((d * ‖planeFramePairing (g⁻¹.val * (q.out.1.val * L)) (standardFrame (ζ m))‖) ^ k)⁻¹ ≤ ((d * (κ * p₀)) ^ k)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hb hd.le) k)
    _ = (κ ^ k)⁻¹ * ((d * p₀) ^ k)⁻¹ := by rw [mul_left_comm, mul_pow, mul_inv]

end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps.StabiliserUnitReal
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem posDef_ev {X : Type} [TopologicalSpace X] (P : X → Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (hP : Continuous P)
    (hH : ∀ x, (P x).IsHermitian) (x₀ : X) (h0 : (P x₀).PosDef) : ∀ᶠ x in 𝓝 x₀, (P x).PosDef := by
  have hc : Continuous fun p : X × (Fin IwahoriModel.Rank.r → ℂ) => (star p.2 ⬝ᵥ (P p.1) *ᵥ p.2).re := by
    refine Complex.continuous_re.comp (Continuous.dotProduct (continuous_star.comp continuous_snd) ?_)
    exact Continuous.matrix_mulVec (hP.comp continuous_fst) continuous_snd
  have hK : IsCompact (Metric.sphere (0 : Fin IwahoriModel.Rank.r → ℂ) 1) := isCompact_sphere 0 1
  have h1 := hK.eventually_forall_of_forall_eventually (x₀ := x₀)
    (P := fun x v => 0 < (star v ⬝ᵥ (P x) *ᵥ v).re) fun v hv => by
    have hv0 : v ≠ 0 := by
      rintro rfl
      simp at hv
    have h0' : 0 < (star v ⬝ᵥ (P x₀) *ᵥ v).re := (Complex.pos_iff.1 (h0.dotProduct_mulVec_pos hv0)).1
    exact (hc.tendsto (x₀, v)).eventually (lt_mem_nhds h0')
  filter_upwards [h1] with x hx
  refine PosDef.of_dotProduct_mulVec_pos (hH x) fun v hv => ?_
  have hre : 0 < (star v ⬝ᵥ (P x) *ᵥ v).re := by
    have hr : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have h2 := hx (((‖v‖ : ℂ)⁻¹) • v) (by simp [norm_smul, hr])
    have e : star (((‖v‖ : ℂ)⁻¹) • v) ⬝ᵥ (P x) *ᵥ (((‖v‖ : ℂ)⁻¹) • v) =
        (((‖v‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * (star v ⬝ᵥ (P x) *ᵥ v) := by
      rw [star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul]
      simp [smul_eq_mul, ← mul_assoc]
      left
      field_simp
    rw [e, Complex.re_ofReal_mul] at h2
    exact (pos_iff_pos_of_mul_pos h2).1 (by positivity)
  have him := (hH x).im_star_dotProduct_mulVec_self v
  rw [Complex.pos_iff]
  exact ⟨hre, by simpa using him.symm⟩

theorem splitForm_isHermitian : (Sfm ℂ).IsHermitian := by
  simp [Sfm, IsHermitian, fromBlocks_conjTranspose]

theorem neg_ev {Z₀ : InfiniteFrame F} (h : IsNeg Z₀) : ∀ᶠ Z in 𝓝 Z₀, IsNeg Z := by
  refine Filter.eventually_all.2 fun w => posDef_ev (fun Z : InfiniteFrame F => -((Z w)ᴴ * Sfm ℂ * Z w)) ?_ ?_ Z₀ (h w)
  · have hw : Continuous fun Z : InfiniteFrame F => Z w := continuous_apply w
    exact ((hw.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hw).neg
  · intro Z
    exact (isHermitian_conjTranspose_mul_mul (Z w) splitForm_isHermitian).neg

end UnitaryCusps.StabiliserUnitReal
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps.StabiliserUnitReal
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem conv_of (h1 : TermGramDeterminantBound F) (h2 : EpsteinOrbitSummability F) (h3 : GramDeterminantMonotonicity F) : SeriesLocalSummableBound F := by
  intro Γ Λ n hA L hL k hk Z₀ hZ₀
  obtain ⟨c₁, hc₁, hE1⟩ := h1
  obtain ⟨hgpos, hsum⟩ := h2 Γ Λ n hA L hL k hk Z₀ hZ₀
  obtain ⟨c, C, hc, hC, hev⟩ := MajorantFreeAction.frame_bound hZ₀
  have hp0 := SeriesBoundaryLimits.peterssonFactor_pos_of_isNeg hZ₀
  set ρ : ℝ := max 1 (∑ w, C w / c w) with hρ
  have hρ1 : 1 ≤ ρ := le_max_left _ _
  have hρ0 : 0 < ρ := by linarith
  set K : ℝ := c₁ * (ρ ^ (IwahoriModel.Rank.r * Fintype.card (InfinitePlace F)))⁻¹ * (petF Z₀ / 2) with hK
  have hK0 : 0 < K := by positivity
  have hpet : ∀ᶠ Z in 𝓝 Z₀, petF Z₀ / 2 < petF Z :=
    (SeriesFamilyConstruction.continuous_peterssonFactor.tendsto Z₀).eventually (lt_mem_nhds (by linarith))
  have hcmp : ∀ᶠ Z in 𝓝 Z₀, ∀ w v, majorantNormSq (Z₀ w) v ≤ ρ * majorantNormSq (Z w) v := by
    filter_upwards [hev] with Z hZ w v
    have a1 := ((hev.self_of_nhds) w v).2
    have a2 := (hZ w v).1
    have hle : C w / c w ≤ ρ :=
      (Finset.single_le_sum (fun w _ => (div_pos (hC w) (hc w)).le) (Finset.mem_univ w)).trans
        (le_max_right _ _)
    have hcw := hc w
    have hcc : 0 ≤ C w / c w := (div_pos (hC w) hcw).le
    have hm0 : 0 ≤ majorantNormSq (Z w) v := le_trans (by positivity) a2
    calc majorantNormSq (Z₀ w) v ≤ C w * ‖v‖ ^ 2 := a1
      _ = C w / c w * (c w * ‖v‖ ^ 2) := by field_simp
      _ ≤ C w / c w * majorantNormSq (Z w) v := by gcongr
      _ ≤ ρ * majorantNormSq (Z w) v := by gcongr
  refine ⟨_, (neg_ev hZ₀).and (hpet.and hcmp),
    fun q => (K ^ (k / 2))⁻¹ * (gdet Z₀ (q.out.1.val * L) ^ (k / 2))⁻¹, hsum.mul_left _, ?_⟩
  rintro q Z ⟨hZ, hpZ, hcZ⟩
  have hsemi : IsSemi (q.out.1.val * L) := SeriesBoundaryLimits.semi_act hL (hA.uni q.out.1 q.out.2)
  have hg := hgpos q
  have e1 := hE1 Z hZ _ hsemi
  have e3 := h3 Z₀ Z ρ hZ₀ hZ hρ1 hcZ _ hsemi
  have hA' : (ρ ^ (IwahoriModel.Rank.r * Fintype.card (InfinitePlace F)))⁻¹ * gdet Z₀ (q.out.1.val * L) ≤
      gdet Z (q.out.1.val * L) := by
    rw [inv_mul_le_iff₀ (by positivity)]; exact e3
  have hgZ : 0 ≤ gdet Z (q.out.1.val * L) := le_trans (by positivity) hA'
  have key : K * gdet Z₀ (q.out.1.val * L) ≤ ‖planeFramePairing (q.out.1.val * L) Z‖ ^ 2 := by
    calc K * gdet Z₀ (q.out.1.val * L)
        = c₁ * ((ρ ^ (IwahoriModel.Rank.r * Fintype.card (InfinitePlace F)))⁻¹ * gdet Z₀ (q.out.1.val * L)) *
            (petF Z₀ / 2) := by rw [hK]; ring
      _ ≤ c₁ * gdet Z (q.out.1.val * L) * petF Z :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA' hc₁.le) hpZ.le (by positivity)
            (mul_nonneg hc₁.le hgZ)
      _ ≤ ‖planeFramePairing (q.out.1.val * L) Z‖ ^ 2 := e1
  have hpos : 0 < K * gdet Z₀ (q.out.1.val * L) := mul_pos hK0 hg
  refine ⟨fun h0 => ?_, ?_⟩
  · rw [h0, norm_zero] at key
    linarith [show (0 : ℝ) ^ 2 = 0 by norm_num]
  · have hk2 : 2 * (k / 2) = k := Nat.two_mul_div_two_of_even hk.1
    beta_reduce
    rw [norm_inv, norm_pow, ← mul_inv, ← mul_pow]
    conv_lhs => rw [← hk2, pow_mul]
    exact inv_anti₀ (pow_pos hpos _) (pow_le_pow_left₀ hpos.le key _)

end UnitaryCusps.StabiliserUnitReal
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace GramDeterminantEstimate

theorem posSemidef_of_re_nonneg {n : Type} [Fintype n] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (h : ∀ x, 0 ≤ (star x ⬝ᵥ (A *ᵥ x)).re) : A.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg hA fun x =>
    Complex.nonneg_iff.mpr ⟨h x, by simpa using (hA.im_star_dotProduct_mulVec_self x).symm⟩

theorem det_mono {A B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ} (hA : A.PosSemidef) (hD : (B - A).PosSemidef) :
    A.det.re ≤ B.det.re := ComplexMatrixInequalities.det_mono hA hD

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem quad_gram (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (M : Matrix BlockIndex₅ BlockIndex₅ ℂ) (x : Fin IwahoriModel.Rank.r → ℂ) :
    star x ⬝ᵥ ((Lᴴ * M * L) *ᵥ x) = star (L *ᵥ x) ⬝ᵥ (M *ᵥ (L *ᵥ x)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]

theorem majorantMatrix_posSemidef (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) : (majorantMatrix z).PosSemidef :=
  posSemidef_of_re_nonneg (MonodromySchwarzBound.hermitian_majorantMatrix_conjTranspose z) fun x => MajorantFreeAction.majorantNormSq_nonneg_of_negative_frame z hz x

theorem gram_majorantMatrix_posSemidef (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef) (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) :
    (Lᴴ * majorantMatrix z * L).PosSemidef := (majorantMatrix_posSemidef z hz).conjTranspose_mul_mul_same L

theorem gram_mono (z₀ z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (h0 : (-(z₀ᴴ * Sfm ℂ * z₀)).PosDef)
    (h : (-(zᴴ * Sfm ℂ * z)).PosDef) (ρ : ℝ) (hρ : 0 ≤ ρ) (hm : ∀ v, majorantNormSq z₀ v ≤ ρ * majorantNormSq z v)
    (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) :
    (Lᴴ * majorantMatrix z₀ * L).det.re ≤ ρ ^ IwahoriModel.Rank.r * (Lᴴ * majorantMatrix z * L).det.re := by
  have hA := gram_majorantMatrix_posSemidef z₀ h0 L
  have hX := gram_majorantMatrix_posSemidef z h L
  have hD : ((ρ : ℂ) • (Lᴴ * majorantMatrix z * L) - Lᴴ * majorantMatrix z₀ * L).PosSemidef := by
    refine posSemidef_of_re_nonneg ((hX.smul (by exact_mod_cast hρ)).1.sub hA.1) fun x => ?_
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, quad_gram, quad_gram]
    have := hm (L *ᵥ x)
    simp only [majorantNormSq] at this
    simp only [Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul]
    linarith
  have := det_mono (B := (ρ : ℂ) • (Lᴴ * majorantMatrix z * L)) hA hD
  rw [Matrix.det_smul, Fintype.card_fin] at this
  simpa [← Complex.ofReal_pow, Complex.re_ofReal_mul] using this

theorem gramDet_nonneg₂ (Z : InfiniteFrame F) (hZ : IsNeg Z) (L : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) F) : 0 ≤ gdet Z L :=
  Finset.prod_nonneg fun w _ => (Complex.nonneg_iff.mp (gram_majorantMatrix_posSemidef (Z w) (hZ w) _).det_nonneg).1

end GramDeterminantEstimate

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem gramDeterminantMonotonicity_holds : GramDeterminantMonotonicity F := by
  intro Z₀ Z ρ h0 h hρ hmaj L _
  unfold gdet
  have hn : ρ ^ (IwahoriModel.Rank.r * Fintype.card (InfinitePlace F)) = ∏ _w : InfinitePlace F, ρ ^ IwahoriModel.Rank.r := by
    rw [Finset.prod_const, Finset.card_univ, pow_mul]
  rw [hn, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun w _ => ?_) (fun w _ => ?_)
  · exact (Complex.nonneg_iff.mp (GramDeterminantEstimate.gram_majorantMatrix_posSemidef (Z₀ w) (h0 w) _).det_nonneg).1
  · exact GramDeterminantEstimate.gram_mono (Z₀ w) (Z w) (h0 w) (h w) ρ (by linarith) (hmaj w) _

end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace GramDeterminantEstimate

section Loc
variable (z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef)
include hz

theorem form_unit : IsUnit (zᴴ * Sfm ℂ * z).det := by
  have h := hz.isUnit
  have : IsUnit (zᴴ * Sfm ℂ * z) := by simpa using h.neg
  exact (Matrix.isUnit_iff_isUnit_det _).mp this

theorem majorantMatrix_mul_frame : majorantMatrix z * z = -(Sfm ℂ * z) := by
  have hQ : (zᴴ * Sfm ℂ * z)⁻¹ * (zᴴ * Sfm ℂ * z) = 1 := Matrix.nonsing_inv_mul _ (form_unit z hz)
  have h1 : Sfm ℂ * z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ * z = Sfm ℂ * z := by
    calc _ = Sfm ℂ * z * ((zᴴ * Sfm ℂ * z)⁻¹ * (zᴴ * Sfm ℂ * z)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQ, Matrix.mul_one]
  rw [majorantMatrix, Matrix.sub_mul, Matrix.smul_mul, h1, two_smul]
  abel

theorem frame_mul_majorantMatrix : zᴴ * majorantMatrix z = -(zᴴ * Sfm ℂ) := by
  calc zᴴ * majorantMatrix z = (majorantMatrix z * z)ᴴ := by rw [conjTranspose_mul, MonodromySchwarzBound.hermitian_majorantMatrix_conjTranspose]
    _ = _ := by rw [majorantMatrix_mul_frame z hz, conjTranspose_neg, conjTranspose_mul, MonodromySchwarzBound.hermitian_conjTranspose_splitForm]

theorem inv_negQ : (-(zᴴ * Sfm ℂ * z))⁻¹ = -(zᴴ * Sfm ℂ * z)⁻¹ :=
  Matrix.inv_eq_left_inv (by rw [neg_mul_neg, Matrix.nonsing_inv_mul _ (form_unit z hz)])

theorem norm_det_majorantMatrix : ‖(majorantMatrix z).det‖ = 1 := by
  have h1 := congrArg Matrix.det (MonodromySchwarzBound.sig_sq z hz)
  have h2 := congrArg Matrix.det MonodromySchwarzBound.splitForm_complex_mul_self
  simp only [det_mul, det_one] at h1 h2
  have h3 : ((majorantMatrix z).det) ^ 2 = 1 := by
    have : (Sfm ℂ).det * (Sfm ℂ).det * ((majorantMatrix z).det ^ 2) = 1 := by rw [← h1]; ring
    rwa [h2, one_mul] at this
  have h4 : ‖(majorantMatrix z).det‖ ^ 2 = 1 := by rw [← norm_pow, h3, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h4

end Loc

section Loc2
variable (z l : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (hz : (-(zᴴ * Sfm ℂ * z)).PosDef)
include hz

theorem gram_blocks : (fromCols l z)ᴴ * majorantMatrix z * fromCols l z =
    fromBlocks (lᴴ * majorantMatrix z * l) (-(lᴴ * (Sfm ℂ * z))) (-(zᴴ * Sfm ℂ * l)) (-(zᴴ * Sfm ℂ * z)) := by
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, fromRows_mul_fromCols,
    frame_mul_majorantMatrix z hz, Matrix.mul_assoc lᴴ (majorantMatrix z) z, majorantMatrix_mul_frame z hz]
  simp [Matrix.neg_mul, Matrix.mul_neg]

theorem gram_majorantMat : lᴴ * majorantMatrix z * l = lᴴ * Sfm ℂ * l -
    (2 : ℂ) • (lᴴ * Sfm ℂ * z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ * l) := by
  simp only [majorantMatrix, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

theorem gram_schur : ((fromCols l z)ᴴ * majorantMatrix z * fromCols l z).det =
    (-(zᴴ * Sfm ℂ * z)).det * (lᴴ * Sfm ℂ * l - lᴴ * Sfm ℂ * z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ * l).det := by
  let _ : Invertible (-(zᴴ * Sfm ℂ * z)) := (-(zᴴ * Sfm ℂ * z)).invertibleOfIsUnitDet (hz.isUnit.map Matrix.detMonoidHom)
  rw [gram_blocks z l hz, det_fromBlocks₂₂, invOf_eq_nonsing_inv, inv_negQ z hz, gram_majorantMat z l hz]
  congr 2
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc, two_smul]
  abel

theorem neg_frame_projection_form_posSemidef : (-(lᴴ * Sfm ℂ * z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ * l)).PosSemidef := by
  have h := hz.inv.posSemidef.conjTranspose_mul_mul_same (zᴴ * Sfm ℂ * l)
  rw [inv_negQ z hz] at h
  have e : -(lᴴ * Sfm ℂ * z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ * l) =
      (zᴴ * Sfm ℂ * l)ᴴ * -(zᴴ * Sfm ℂ * z)⁻¹ * (zᴴ * Sfm ℂ * l) := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, MonodromySchwarzBound.hermitian_conjTranspose_splitForm, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_assoc]
  rw [e]; exact h

theorem gram_pair (hl : (lᴴ * Sfm ℂ * l).PosSemidef) :
    (lᴴ * majorantMatrix z * l).det.re * (-(zᴴ * Sfm ℂ * z)).det.re ≤ 2 ^ IwahoriModel.Rank.r * ‖(fromCols l z).det‖ ^ 2 := by
  set X := lᴴ * Sfm ℂ * z * (zᴴ * Sfm ℂ * z)⁻¹ * zᴴ * Sfm ℂ * l
  set T := lᴴ * Sfm ℂ * l
  have hK := neg_frame_projection_form_posSemidef z l hz
  have hTK : (T - X).PosSemidef := by simpa [sub_eq_add_neg] using hl.add hK
  have hA : (T - (2 : ℂ) • X).PosSemidef := by rw [← gram_majorantMat z l hz]; exact gram_majorantMatrix_posSemidef z hz l
  have hmono := det_mono (B := (2 : ℂ) • (T - X)) hA (by
    have : (2 : ℂ) • (T - X) - (T - (2 : ℂ) • X) = T := by rw [two_smul, two_smul]; abel
    rw [this]; exact hl)
  rw [Matrix.det_smul, Fintype.card_fin] at hmono
  have hP := Complex.nonneg_iff.mp hz.posSemidef.det_nonneg
  have hS := Complex.nonneg_iff.mp hTK.det_nonneg
  have hsch := gram_schur z l hz
  have hnorm : ‖((fromCols l z)ᴴ * majorantMatrix z * fromCols l z).det‖ = ‖(fromCols l z).det‖ ^ 2 := by
    rw [det_mul, det_mul, det_conjTranspose, norm_mul, norm_mul, norm_star, norm_det_majorantMatrix z hz]; ring
  have hre : (-(zᴴ * Sfm ℂ * z)).det.re * (T - X).det.re ≤ ‖(fromCols l z).det‖ ^ 2 := by
    rw [← hnorm, hsch]
    have : ((-(zᴴ * Sfm ℂ * z)).det * (T - X).det).re = (-(zᴴ * Sfm ℂ * z)).det.re * (T - X).det.re := by
      rw [Complex.mul_re, ← hP.2, ← hS.2]; ring
    rw [← this]; exact Complex.re_le_norm _
  rw [gram_majorantMat z l hz]
  have h4 : ((2 : ℂ) ^ IwahoriModel.Rank.r * (T - X).det).re = 2 ^ IwahoriModel.Rank.r * (T - X).det.re := by
    rw [show (2 : ℂ) ^ IwahoriModel.Rank.r = ((2 ^ IwahoriModel.Rank.r : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  rw [h4] at hmono
  have h2 : (0 : ℝ) < 2 ^ IwahoriModel.Rank.r := by positivity
  calc _ ≤ 2 ^ IwahoriModel.Rank.r * (T - X).det.re * (-(zᴴ * Sfm ℂ * z)).det.re :=
        mul_le_mul_of_nonneg_right hmono hP.1
    _ = 2 ^ IwahoriModel.Rank.r * ((-(zᴴ * Sfm ℂ * z)).det.re * (T - X).det.re) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hre h2.le

end Loc2

end GramDeterminantEstimate

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem termGramDeterminantBound_holds : TermGramDeterminantBound F := by
  refine ⟨(1 / 2 ^ IwahoriModel.Rank.r) ^ Fintype.card (InfinitePlace F), by positivity, fun Z hZ L hL => ?_⟩
  unfold gdet petF planeFramePairing
  rw [norm_prod, ← Finset.prod_pow]
  have hc : ((1 : ℝ) / 2 ^ IwahoriModel.Rank.r) ^ Fintype.card (InfinitePlace F) = ∏ _w : InfinitePlace F, (1 : ℝ) / 2 ^ IwahoriModel.Rank.r := by
    rw [Finset.prod_const, Finset.card_univ]
  rw [hc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun w _ => ?_) (fun w _ => ?_)
  · have h1 := (Complex.nonneg_iff.mp (GramDeterminantEstimate.gram_majorantMatrix_posSemidef (Z w) (hZ w) (L.map w.embedding)).det_nonneg).1
    have h2 := (Complex.nonneg_iff.mp (hZ w).posSemidef.det_nonneg).1
    positivity
  · have := GramDeterminantEstimate.gram_pair (Z w) (L.map w.embedding) (hZ w) (hL.2 w)
    have h2 : (0 : ℝ) < 2 ^ IwahoriModel.Rank.r := by positivity
    rw [mul_comm (1 / 2 ^ IwahoriModel.Rank.r : ℝ), mul_one_div, div_mul_eq_mul_div, div_le_iff₀ h2,
      mul_comm _ ((2 : ℝ) ^ IwahoriModel.Rank.r)]
    exact this

end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open GramDeterminantEstimate
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem seriesLocalSummableBound_of_epstein (h2 : EpsteinOrbitSummability F) : StabiliserUnitReal.SeriesLocalSummableBound F := StabiliserUnitReal.conv_of termGramDeterminantBound_holds h2 gramDeterminantMonotonicity_holds

theorem eisensteinModerateGrowth_of_epstein (h2 : EpsteinOrbitSummability F) (hG : StabiliserUnitReal.PGrowth F) : EisensteinModerateGrowth F := eisensteinModerateGrowth_of_summable_of_growth (seriesLocalSummableBound_of_epstein h2) hG

end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]

variable {F : Type} [Field F] [NumberField F] [IsCMField F]
open SeriesBoundaryLimits FrameStability in
theorem bvTerm : TermwiseBoundaryLimits F := by
  intro M hM k hk g hg
  have hN : IsSemi (g⁻¹.val * M) := semi_act hM (uni_inverse hg)
  have e : ∀ Z, planeFramePairing M (actF g.val Z) = StabiliserUnitReal.embeddingProduct g.val.det * planeFramePairing (g⁻¹.val * M) Z := fun Z => by
    rw [← StabiliserUnitReal.planeFramePairing_act, ← Matrix.mul_assoc, val_mul_inv, Matrix.one_mul]
  obtain ⟨ℓ, h1, h1'⟩ := std_term term_domination hN hk
  have hle : ∀ one, standardIsotropicSubspace F one ≤ spanL (g⁻¹.val * M) → cuspSubspace g one ≤ spanL M := by
    intro one h v hv
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hv
    obtain ⟨a, ha⟩ := h hu
    refine ⟨a, ?_⟩
    simp only [Matrix.mulVecLin_apply] at ha ⊢
    rw [← ha, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, val_mul_inv, Matrix.one_mul]
  refine ⟨fun δ => ((StabiliserUnitReal.embeddingProduct g.val.det) ^ k)⁻¹ * ℓ δ, fun ζ δ hs => ?_,
    fun δ hδ => ?_⟩
  · simp only [e, mul_pow, mul_inv]
    exact Tendsto.const_mul _ (h1 ζ δ hs)
  · exact hle δ.1 (h1' δ (right_ne_zero_of_mul hδ))

theorem seriesBoundaryValues_of_holomorphic (h1 : TermGramDeterminantBound F) (h2 : EpsteinOrbitSummability F) (h4 : TermDominationOnRegion F) (hH : BoundaryValueHolomorphic F) : SeriesBoundaryValues F :=
  boundaryValues_of_dominated_termwise_holomorphic (bvDom h1 h2 h4) bvTerm hH

end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace SeriesFamilyConstruction

lemma exists_near : ∃ α : F, ∀ w : InfinitePlace F, ‖w.embedding α - Complex.I‖ < 1 / 2 := by
  have hc : ∀ w : InfinitePlace F, w.IsComplex := IsTotallyComplex.isComplex
  let t : InfiniteAdeleRing F := fun v =>
    (InfinitePlace.Completion.ringEquivComplexOfIsComplex (hc v)).symm Complex.I
  let U : Set (InfiniteAdeleRing F) :=
    {x | ∀ v, ‖InfinitePlace.Completion.extensionEmbedding v (x v) - Complex.I‖ < 1 / 2}
  have hU : IsOpen U := by
    have : U = ⋂ v, {x | ‖InfinitePlace.Completion.extensionEmbedding v (x v) - Complex.I‖ < 1 / 2} := by
      ext x; simp [U]
    rw [this]
    refine isOpen_iInter_of_finite fun v => isOpen_lt ?_ continuous_const
    have h1 : Continuous fun x : InfiniteAdeleRing F => x v := continuous_apply v
    exact (((InfinitePlace.Completion.isometry_extensionEmbedding v).continuous.comp h1).sub
      continuous_const).norm
  have hne : U.Nonempty := by
    refine ⟨t, fun v => ?_⟩
    have : InfinitePlace.Completion.extensionEmbedding v (t v) = Complex.I :=
      (InfinitePlace.Completion.ringEquivComplexOfIsComplex (hc v)).apply_symm_apply Complex.I
    rw [this]
    norm_num
  obtain ⟨y, hy⟩ := (InfiniteAdeleRing.denseRange_algebraMap F).exists_mem_open hU hne
  refine ⟨y, fun w => ?_⟩
  have h := hy w
  simpa [InfiniteAdeleRing.algebraMap_apply] using h

lemma conj_conj (x : F) : cmConjugation F (cmConjugation F x) = x := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  apply w.embedding.injective
  rw [FrameStability.conj_place, FrameStability.conj_place, star_star]

lemma exists_beta : ∃ β : F, cmConjugation F β = -β ∧ ∀ w : InfinitePlace F, 0 < (w.embedding β).im := by
  obtain ⟨α, hα⟩ := exists_near (F := F)
  refine ⟨α - cmConjugation F α, ?_, fun w => ?_⟩
  · rw [map_sub, conj_conj]; ring
  · rw [map_sub, FrameStability.conj_place, Complex.sub_im, Complex.star_def, Complex.conj_im]
    have h1 := (Complex.abs_im_le_norm _).trans_lt (hα w)
    have h2 := (abs_lt.1 h1).1
    simp only [Complex.sub_im, Complex.I_im] at h2
    linarith

lemma nat_mem {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} (hs : Submodule.span F (Λ : Set (BlockIndex₅ → F)) = ⊤)
    (x : BlockIndex₅ → F) : ∃ t : ℕ, 0 < t ∧ t • x ∈ Λ := by
  obtain ⟨d, hd, hx⟩ := FrameStability.lat_mul hs x
  have hI : Ideal.span {d} ≠ ⊥ := by simpa using hd
  have h1 := Ideal.absNorm_mem (Ideal.span {d})
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h1
  refine ⟨Ideal.absNorm (Ideal.span {d}), Nat.pos_of_ne_zero (by simpa using hI), ?_⟩
  rw [← Nat.cast_smul_eq_nsmul (𝓞 F), ← hc, mul_smul]
  exact Λ.smul_mem _ hx

lemma exists_scale {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} (hfg : Λ.FG)
    (hs : Submodule.span F (Λ : Set (BlockIndex₅ → F)) = ⊤) (A : Matrix BlockIndex₅ BlockIndex₅ F) :
    ∃ T : ℕ, 0 < T ∧ ∀ v ∈ Λ, T • (A *ᵥ v) ∈ Λ := by
  classical
  obtain ⟨s, hsp⟩ := hfg
  choose t ht hm using fun x : BlockIndex₅ → F => nat_mem hs (A *ᵥ x)
  refine ⟨∏ x ∈ s, t x, Finset.prod_pos fun x _ => ht x, fun v hv => ?_⟩
  rw [← hsp] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    have e : (∏ y ∈ s, t y) = (∏ y ∈ s.erase x, t y) * t x := by
      rw [mul_comm, Finset.mul_prod_erase s t hx]
    rw [e, mul_smul]
    exact nsmul_mem (hm x) _
  | zero => simp
  | add x y _ _ ihx ihy =>
    rw [mulVec_add, smul_add]
    exact Λ.add_mem ihx ihy
  | smul c x _ ih =>
    rw [mulVec_smul, smul_comm]
    exact Λ.smul_mem _ ih

def TranslationBlock (one : Fin IwahoriModel.Rank.r) (β : F) : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) F :=
  diagonal fun i => if i ≤ one then β else 0

def CentralUnipotentMatrix (one : Fin IwahoriModel.Rank.r) (β : F) : Matrix BlockIndex₅ BlockIndex₅ F := fromBlocks 1 (TranslationBlock one β) 0 1

lemma translationBlock_neg (one : Fin IwahoriModel.Rank.r) (β : F) : TranslationBlock one (-β) = -TranslationBlock one β := by
  ext i j
  by_cases h : i = j
  · subst h
    by_cases hi : i ≤ one <;> simp [TranslationBlock, hi]
  · simp [TranslationBlock, h]

lemma translationBlock_nsmul (one : Fin IwahoriModel.Rank.r) (T : ℕ) (β : F) : TranslationBlock one (T • β) = T • TranslationBlock one β := by
  ext i j
  by_cases h : i = j
  · subst h
    by_cases hi : i ≤ one <;> simp [TranslationBlock, hi]
  · simp [TranslationBlock, h]

lemma translationBlock_conj (one : Fin IwahoriModel.Rank.r) {β : F} (hβ : cmConjugation F β = -β) :
    ((TranslationBlock one β).map (cmConjugation F))ᵀ = TranslationBlock one (-β) := by
  ext i j
  by_cases h : i = j
  · subst h
    by_cases hi : i ≤ one <;> simp [TranslationBlock, hi, hβ]
  · simp [TranslationBlock, h, Ne.symm h]

lemma centralUnipotentMatrix_mul_neg (one : Fin IwahoriModel.Rank.r) (β : F) : CentralUnipotentMatrix one β * CentralUnipotentMatrix one (-β) = 1 := by
  simp [CentralUnipotentMatrix, fromBlocks_multiply, translationBlock_neg, ← fromBlocks_one]

lemma centralUnipotentMatrix_neg_mul (one : Fin IwahoriModel.Rank.r) (β : F) : CentralUnipotentMatrix one (-β) * CentralUnipotentMatrix one β = 1 := by
  simp [CentralUnipotentMatrix, fromBlocks_multiply, translationBlock_neg, ← fromBlocks_one]

def CentralUnipotentUnit (one : Fin IwahoriModel.Rank.r) (β : F) : GL BlockIndex₅ F := ⟨CentralUnipotentMatrix one β, CentralUnipotentMatrix one (-β), centralUnipotentMatrix_mul_neg one β, centralUnipotentMatrix_neg_mul one β⟩

lemma centralUnipotentUnit_unitary (one : Fin IwahoriModel.Rank.r) {β : F} (hβ : cmConjugation F β = -β) : IsUni (CentralUnipotentUnit one β) := by
  have e : ((CentralUnipotentMatrix one β).map (cmConjugation F))ᵀ = fromBlocks 1 0 (TranslationBlock one (-β)) 1 := by
    rw [CentralUnipotentMatrix, fromBlocks_map, fromBlocks_transpose, translationBlock_conj one hβ]
    simp
  show ((CentralUnipotentMatrix one β).map (cmConjugation F))ᵀ * Sfm F * CentralUnipotentMatrix one β = Sfm F
  rw [e]
  simp [CentralUnipotentMatrix, Sfm, fromBlocks_multiply, translationBlock_neg]

variable {Γ : Subgroup (GL BlockIndex₅ F)} {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} {n : ℕ}

theorem exists_gamma (hA : Arith Γ Λ n) {g : GL BlockIndex₅ F} (hg : IsUni g) (one : Fin IwahoriModel.Rank.r) :
    ∃ β : F, cmConjugation F β = -β ∧ (∀ w : InfinitePlace F, 0 < (w.embedding β).im) ∧
      g * CentralUnipotentUnit one β * g⁻¹ ∈ Γ := by
  obtain ⟨β₀, hc, hp⟩ := exists_beta (F := F)
  obtain ⟨m, hm0, hm⟩ := hA.cong
  set A : Matrix BlockIndex₅ BlockIndex₅ F := g.val * fromBlocks 0 (TranslationBlock one β₀) 0 0 * g⁻¹.val with hAdef
  obtain ⟨T₀, hT₀, hsc⟩ := exists_scale hA.fg hA.span A
  have hcT : cmConjugation F ((m * T₀) • β₀) = -((m * T₀) • β₀) := by
    rw [map_nsmul, hc, smul_neg]
  refine ⟨(m * T₀) • β₀, hcT, fun w => ?_, ?_⟩
  · have hpos : 0 < m * T₀ := Nat.mul_pos hm0 hT₀
    have e : (w.embedding ((m * T₀) • β₀)).im = ((m * T₀ : ℕ) : ℝ) * (w.embedding β₀).im := by
      rw [map_nsmul, nsmul_eq_mul]; simp
    rw [e]
    exact mul_pos (by exact_mod_cast hpos) (hp w)
  · refine hm _ (FrameStability.uni_prod (FrameStability.uni_prod hg (centralUnipotentUnit_unitary one hcT)) (FrameStability.uni_inverse hg)) fun v hv => ?_
    refine ⟨T₀ • (A *ᵥ v), hsc v hv, ?_⟩
    have eU : CentralUnipotentMatrix one ((m * T₀) • β₀) = 1 + (m * T₀) • fromBlocks 0 (TranslationBlock one β₀) 0 0 := by
      have e1 : (1 : Matrix BlockIndex₅ BlockIndex₅ F) = fromBlocks 1 0 0 1 := fromBlocks_one.symm
      rw [CentralUnipotentMatrix, translationBlock_nsmul, e1, fromBlocks_smul, fromBlocks_add]
      simp
    have eG : (g * CentralUnipotentUnit one ((m * T₀) • β₀) * g⁻¹).val = 1 + (m * T₀) • A := by
      show g.val * CentralUnipotentMatrix one ((m * T₀) • β₀) * g⁻¹.val = _
      rw [eU, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, FrameStability.val_mul_inv, hAdef]
      simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [eG, add_mulVec, one_mulVec, smul_mulVec, add_sub_cancel_left, mul_smul]

end SeriesFamilyConstruction
end UnitaryCusps
end
end
