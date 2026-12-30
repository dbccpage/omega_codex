import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.SiegelSets
import Gln.Reciprocity.RegularWeight.RealGroups.UnitaryDomain.BorelElements
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace AdelicSiegelSets
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eR)
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem cplx (w : InfinitePlace F) : w.IsComplex := IsTotallyComplex.isComplex w

def infinitePlaceHom (w : InfinitePlace F) : AdeleRingProduct F →+* ℂ := eC ⟨w, cplx w⟩

theorem continuous_infinitePlaceHom (w : InfinitePlace F) : Continuous (infinitePlaceHom w) := LocalHarmonicAnalysis.FlathNumberField.continuous_complexComponent _

def adelicMatrixAtPlace (w : InfinitePlace F) (g : GL BlockIndex₅ (AdeleRingProduct F)) : Matrix BlockIndex₅ BlockIndex₅ ℂ := g.val.map (infinitePlaceHom w)

theorem adelicMatrixAtPlace_mul (w : InfinitePlace F) (g h : GL BlockIndex₅ (AdeleRingProduct F)) : adelicMatrixAtPlace w (g * h) = adelicMatrixAtPlace w g * adelicMatrixAtPlace w h := by
  simp only [adelicMatrixAtPlace, Units.val_mul]; exact Matrix.map_mul

theorem infinitePlaceHom_star (w : InfinitePlace F) (x : AdeleRingProduct F) : infinitePlaceHom w (star x) = star (infinitePlaceHom w x) := rfl

theorem conjTranspose_map_infinitePlaceHom (w : InfinitePlace F) (M : Matrix BlockIndex₅ BlockIndex₅ (AdeleRingProduct F)) : Mᴴ.map (infinitePlaceHom w) = (M.map (infinitePlaceHom w))ᴴ := by
  ext i j; simp [conjTranspose_apply, infinitePlaceHom_star]

theorem splitForm_map_infinitePlaceHom (w : InfinitePlace F) : (UnitaryLift.EvenFormMatrix IwahoriModel.Rank.r (AdeleRingProduct F)).map (infinitePlaceHom w) = Sfm ℂ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [UnitaryLift.EvenFormMatrix, Sfm, Matrix.one_apply]

theorem adelicMatrixAtPlace_preserves_splitForm (w : InfinitePlace F) (g : UnitaryLift.UG (UnitaryLift.EvenFormMatrix IwahoriModel.Rank.r (AdeleRingProduct F))) :
    adelicMatrixAtPlace w g.1 * Sfm ℂ * (adelicMatrixAtPlace w g.1)ᴴ = Sfm ℂ := by
  have h := congrArg (fun M => M.map (infinitePlaceHom w)) g.2
  simp only [Matrix.map_mul, conjTranspose_map_infinitePlaceHom, splitForm_map_infinitePlaceHom] at h
  exact h

theorem adelicMatrixAtPlace_mul_conjTranspose (w : InfinitePlace F) {k : GL BlockIndex₅ (AdeleRingProduct F)} (hk : k ∈ LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ F BlockIndex₅) :
    adelicMatrixAtPlace w k * (adelicMatrixAtPlace w k)ᴴ = 1 :=
  (LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.1 hk).1.2 ⟨w, cplx w⟩

theorem adelicMatrixAtPlace_rational (w : InfinitePlace F) (γ : GL BlockIndex₅ F) :
    adelicMatrixAtPlace w (GeneralLinearGroup.map (φK F) γ) = γ.val.map w.embedding := rfl

theorem infinitePlaceHom_exp (w : InfinitePlace F) (τ : ℝ) : infinitePlaceHom w (LocalHarmonicAnalysis.FlathNumberField.eA τ) = (Real.exp τ : ℂ) := rfl

theorem adelicMatrixAtPlace_diagonal_exp (w : InfinitePlace F) {a : GL BlockIndex₅ (AdeleRingProduct F)} {t : BlockIndex₅ → ℝ}
    (ha : a.val = diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t i)) : adelicMatrixAtPlace w a = diagonal fun i => (Real.exp (t i) : ℂ) := by
  rw [adelicMatrixAtPlace, ha]; ext i j; by_cases h : i = j
  · subst h; simp [infinitePlaceHom_exp]
  · simp [h]

theorem up_blk (w : InfinitePlace F) {ω : UnitaryLift.UG (UnitaryLift.EvenFormMatrix IwahoriModel.Rank.r (AdeleRingProduct F))} (h : UnitaryWhittaker.Up (UnitaryWhittaker.unitaryDatumH F IwahoriModel.Rank.r).wt ω) :
    (adelicMatrixAtPlace w ω.1).toBlocks₂₁ = 0 ∧ ∀ i j : Fin IwahoriModel.Rank.r, j < i → adelicMatrixAtPlace w ω.1 (Sum.inl i) (Sum.inl j) = 0 := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [toBlocks₂₁, adelicMatrixAtPlace, Matrix.map_apply, Matrix.of_apply, Matrix.zero_apply]
    rw [show ω.1.val (Sum.inr i) (Sum.inl j) = 0 from h _ _ (by
      have := i.2; have := j.2; simp only [UnitaryWhittaker.unitaryDatumH, SymplecticTransfer.wtB, Sum.elim_inl, Sum.elim_inr]; omega), map_zero]
  · intro i j hij
    simp only [adelicMatrixAtPlace, Matrix.map_apply]
    rw [show ω.1.val (Sum.inl i) (Sum.inl j) = 0 from h _ _ (by
      have : (j : ℕ) < i := hij
      simp only [UnitaryWhittaker.unitaryDatumH, SymplecticTransfer.wtB, Sum.elim_inl]; omega), map_zero]

abbrev finPart : GL BlockIndex₅ (AdeleRingProduct F) →* GL BlockIndex₅ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := GeneralLinearGroup.map (RingHom.snd (ArchimedeanCompletionProduct F) (AutomorphicRepresentationsGL.FiniteAdeles₄ F))

theorem map_star_mul (f : AdeleRingProduct F →+* ℂ) (hf : ∀ x, f (star x) = star (f x)) (A B : Matrix BlockIndex₅ BlockIndex₅ (AdeleRingProduct F)) :
    (A * B * Aᴴ).map f = A.map f * B.map f * (A.map f)ᴴ := by
  rw [Matrix.map_mul, Matrix.map_mul]; congr 1; ext i j; simp [conjTranspose_apply, hf]

theorem glue (gw : InfinitePlace F → Matrix BlockIndex₅ BlockIndex₅ ℂ) (hg : ∀ w, gw w * Sfm ℂ * (gw w)ᴴ = Sfm ℂ) :
    ∃ g : UnitaryLift.UG (UnitaryLift.EvenFormMatrix IwahoriModel.Rank.r (AdeleRingProduct F)), (∀ w, adelicMatrixAtPlace w g.1 = gw w) ∧ finPart g.1 = 1 := by
  classical
  let G : Matrix BlockIndex₅ BlockIndex₅ (AdeleRingProduct F) := fun i j =>
    ((fun _ => if i = j then 1 else 0, fun c => gw c.1 i j), if i = j then 1 else 0)
  have hC : ∀ w : InfinitePlace F, G.map (infinitePlaceHom w) = gw w := fun w => by ext i j; rfl
  have hF : G.map (RingHom.snd (ArchimedeanCompletionProduct F) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = 1 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.map_apply]
    by_cases h : i = j <;> simp [G, h, Matrix.one_apply]
  have hG : G * UnitaryLift.EvenFormMatrix IwahoriModel.Rank.r (AdeleRingProduct F) * Gᴴ = UnitaryLift.EvenFormMatrix IwahoriModel.Rank.r (AdeleRingProduct F) := by
    refine Matrix.ext fun i j => ?_
    refine LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => absurd (cplx w.1) (InfinitePlace.not_isComplex_iff_isReal.2 w.2)) (fun w => ?_) ?_
    · have e := congrArg (fun M => M i j) (map_star_mul (infinitePlaceHom w.1) (infinitePlaceHom_star w.1) G (UnitaryLift.EvenFormMatrix IwahoriModel.Rank.r (AdeleRingProduct F)))
      simp only [hC, splitForm_map_infinitePlaceHom, hg] at e
      have e2 := congrArg (fun M => M i j) (splitForm_map_infinitePlaceHom (F := F) w.1)
      exact e.trans e2.symm
    · have e3 : Gᴴ.map (RingHom.snd (ArchimedeanCompletionProduct F) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = (G.map (RingHom.snd (ArchimedeanCompletionProduct F) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)))ᴴ := by
        ext a b; rfl
      have e : (G * UnitaryLift.EvenFormMatrix IwahoriModel.Rank.r (AdeleRingProduct F) * Gᴴ).map (RingHom.snd (ArchimedeanCompletionProduct F) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) =
          (UnitaryLift.EvenFormMatrix IwahoriModel.Rank.r (AdeleRingProduct F)).map (RingHom.snd (ArchimedeanCompletionProduct F) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := by
        rw [Matrix.map_mul, Matrix.map_mul, e3, hF]; simp
      exact congrArg (fun M => M i j) e
  refine ⟨UnitaryLift.mkU UnitaryLift.evenFormMatrix_mul_self G hG, fun w => hC w, ?_⟩
  exact Units.ext (Matrix.ext fun i j => congrArg (fun M => M i j) hF)

end AdelicSiegelSets
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace AdelicSiegelSets
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eR)
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def CompactBoundedDenominators (F : Type) [Field F] [NumberField F] : Prop := ∀ C : Set (GL BlockIndex₅ (AutomorphicRepresentationsGL.FiniteAdeles₄ F)), IsCompact C →
  ∃ N : 𝓞 F, N ≠ 0 ∧ ∀ γ : GL BlockIndex₅ F, GeneralLinearGroup.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) γ ∈ C → ∀ i j,
    (∃ a : 𝓞 F, (a : F) = N * γ.val i j) ∧ ∃ a : 𝓞 F, (a : F) = N * (γ⁻¹).val i j

def BoundedDenominatorFiniteCosets (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL BlockIndex₅ F)) Λ n, Arith Γ Λ n → ∀ N : 𝓞 F, N ≠ 0 →
    ∃ G₁ : Finset (GL BlockIndex₅ F), (∀ g ∈ G₁, IsUni g) ∧ ∀ γ : GL BlockIndex₅ F, IsUni γ →
      (∀ i j, (∃ a : 𝓞 F, (a : F) = N * γ.val i j) ∧ ∃ a : 𝓞 F, (a : F) = N * (γ⁻¹).val i j) →
        ∃ g ∈ G₁, g⁻¹ * γ ∈ Γ

def IsUnitaryBorel (M : Matrix BlockIndex₅ BlockIndex₅ ℂ) : Prop :=
  M.toBlocks₂₁ = 0 ∧ (∀ i j : Fin IwahoriModel.Rank.r, j < i → M (Sum.inl i) (Sum.inl j) = 0) ∧ M * Sfm ℂ * Mᴴ = Sfm ℂ

def InSiegelSet (K : Set (InfinitePlace F → Matrix BlockIndex₅ BlockIndex₅ ℂ)) (c : ℝ) (ζ : PlacewiseMatrix F) : Prop :=
  ∃ M ∈ K, ∃ s : Fin IwahoriModel.Rank.r → ℝ, (∀ i, -c ≤ s i) ∧ (∀ i j, i < j → s j - s i ≤ 2 * c) ∧ ∀ w, ζ w = zetaPt (M w) s

def SiegelSetSequences (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (K : Set (InfinitePlace F → Matrix BlockIndex₅ BlockIndex₅ ℂ)) (c : ℝ), IsCompact K → (∀ M ∈ K, ∀ w, IsUnitaryBorel (M w)) →
    ∀ ζ : ℕ → PlacewiseMatrix F, (∀ m, InSiegelSet K c (ζ m)) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ ζ₀, InDom ζ₀ ∧ Tendsto (ζ ∘ φ) atTop (𝓝 ζ₀)) ∨ ∃ δ, IsStandardBoundarySequence (ζ ∘ φ) δ)

theorem splitForm_sq_eq_one : Sfm ℂ * Sfm ℂ = 1 := UnitaryLift.evenFormMatrix_mul_self

theorem conj_transpose_map_embedding (γ : GL BlockIndex₅ F) (w : InfinitePlace F) :
    ((γ.val.map (cmConjugation F))ᵀ).map w.embedding = (γ.val.map w.embedding)ᴴ := by
  ext i j; simp [cmConjugation, conjTranspose_apply, IsCMField.complexEmbedding_complexConj]

omit [NumberField F] [IsCMField F] in
theorem map_embedding_splitForm (w : InfinitePlace F) : (Sfm F).map w.embedding = Sfm ℂ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Sfm, Matrix.one_apply]

theorem uni_of_place (γ : GL BlockIndex₅ F) (w : InfinitePlace F)
    (h : γ.val.map w.embedding * Sfm ℂ * (γ.val.map w.embedding)ᴴ = Sfm ℂ) : IsUni γ := by
  set M := γ.val.map w.embedding
  have h1 : M * (Sfm ℂ * Mᴴ * Sfm ℂ) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, splitForm_sq_eq_one]
  have h2 : Mᴴ * Sfm ℂ * M = Sfm ℂ := by
    have h3 := mul_eq_one_comm.1 h1
    have h4 := congrArg (Sfm ℂ * ·) h3
    simp only [← Matrix.mul_assoc, splitForm_sq_eq_one, Matrix.one_mul, Matrix.mul_one] at h4
    exact h4
  apply Matrix.map_injective w.embedding.injective
  show (((γ.val.map (cmConjugation F))ᵀ * Sfm F * γ.val)).map w.embedding = (Sfm F).map w.embedding
  rw [Matrix.map_mul, Matrix.map_mul, conj_transpose_map_embedding, map_embedding_splitForm]
  exact h2

theorem row_place {γ : GL BlockIndex₅ F} (hγ : IsUni γ) (w : InfinitePlace F) :
    γ.val.map w.embedding * Sfm ℂ * (γ.val.map w.embedding)ᴴ = Sfm ℂ := by
  set M := γ.val.map w.embedding
  have h0 : Mᴴ * Sfm ℂ * M = Sfm ℂ := by
    have := congrArg (fun A => A.map w.embedding) hγ
    simp only [Matrix.map_mul, conj_transpose_map_embedding, map_embedding_splitForm] at this
    exact this
  have h1 : (Sfm ℂ * Mᴴ * Sfm ℂ) * M = 1 := by
    rw [Matrix.mul_assoc (Sfm ℂ * Mᴴ), show Sfm ℂ * Mᴴ * (Sfm ℂ * M) = Sfm ℂ * (Mᴴ * Sfm ℂ * M) by
      simp only [Matrix.mul_assoc], h0, splitForm_sq_eq_one]
  have h3 := mul_eq_one_comm.1 h1
  have h4 := congrArg (· * Sfm ℂ) h3
  simp only [Matrix.mul_assoc, splitForm_sq_eq_one, Matrix.one_mul, Matrix.mul_one] at h4
  simpa only [Matrix.mul_assoc] using h4

theorem uni_inv {g : GL BlockIndex₅ F} (hg : IsUni g) : IsUni g⁻¹ := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  apply uni_of_place _ w
  set M := g.val.map w.embedding
  set Mi := (g⁻¹).val.map w.embedding
  have hM := row_place hg w
  have h1 : Mi * M = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : M * Mi = 1 := mul_eq_one_comm.1 h1
  have e : Mi * Sfm ℂ * Miᴴ = Mi * (M * Sfm ℂ * Mᴴ) * Miᴴ := by rw [hM]
  rw [e]
  calc Mi * (M * Sfm ℂ * Mᴴ) * Miᴴ = (Mi * M) * Sfm ℂ * (Mi * M)ᴴ := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = Sfm ℂ := by rw [h1]; simp

theorem finPart_rational (γ : GL BlockIndex₅ F) :
    finPart (GeneralLinearGroup.map (φK F) γ) = GeneralLinearGroup.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) γ := rfl

theorem finPart_diagonal_exp {a : GL BlockIndex₅ (AdeleRingProduct F)} {t : BlockIndex₅ → ℝ} (ha : a.val = diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t i)) : finPart a = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show (a.val i j).2 = (1 : Matrix BlockIndex₅ BlockIndex₅ (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) i j
  rw [ha]; by_cases h : i = j
  · subst h; simp [LocalHarmonicAnalysis.FlathNumberField.eA]
  · simp [h]

theorem continuous_finPart₂ : Continuous (finPart (F := F)) := SymplecticTransfer.glMap_cont continuous_snd

theorem continuous_adelicMatrixAtPlace (w : InfinitePlace F) : Continuous fun g : GL BlockIndex₅ (AdeleRingProduct F) => adelicMatrixAtPlace w g :=
  Units.continuous_val.matrix_map (continuous_infinitePlaceHom w)

def archimedeanPlaceAlgHom (w : InfinitePlace F) : ArchimedeanCompletionProduct F →ₐ[ℝ] ℂ :=
  (Pi.evalAlgHom ℝ (fun _ : AutomorphicRepresentationsGL.CP F => ℂ) ⟨w, cplx w⟩).comp (AlgHom.snd ℝ _ _)

theorem detProd_ne_zero {h : PlacewiseMatrix F} (hh : ∀ w, (h w).det ≠ 0) : placeDetProduct h ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun w _ => hh w

theorem siegel_property_of_reductions (hD : CompactBoundedDenominators F) (hFin : BoundedDenominatorFiniteCosets F) (hS : SiegelSetSequences F) (hU : UnitaryLift.Unr F) : TSiegA F := by
  classical
  intro Γ Λ n hA
  obtain ⟨Ω, c, hΩ, hcov⟩ := UnitaryWhittaker.tSieg F BlockIndex₅ (UnitaryLift.EvenFormMatrix IwahoriModel.Rank.r (AdeleRingProduct F)) (UnitaryWhittaker.unitaryDatumH F IwahoriModel.Rank.r) hU
  let Φ : UnitaryLift.UG (UnitaryLift.EvenFormMatrix IwahoriModel.Rank.r (AdeleRingProduct F)) → (InfinitePlace F → Matrix BlockIndex₅ BlockIndex₅ ℂ) := fun ω w => adelicMatrixAtPlace w ω.1
  have hΦ : Continuous Φ := continuous_pi fun w => (continuous_adelicMatrixAtPlace w).comp continuous_subtype_val
  have hBor : ∀ ω ∈ Ω, ∀ w, IsUnitaryBorel (adelicMatrixAtPlace w ω.1) := fun ω hω w =>
    ⟨(up_blk w (hΩ.2 ω hω)).1, (up_blk w (hΩ.2 ω hω)).2, adelicMatrixAtPlace_preserves_splitForm w ω⟩
  have hK : ∀ M ∈ Φ '' Ω, ∀ w, IsUnitaryBorel (M w) := by
    rintro M ⟨ω, hω, rfl⟩ w; exact hBor ω hω w
  obtain ⟨w0⟩ : Nonempty (InfinitePlace F) := inferInstance
  let C : Set (GL BlockIndex₅ (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := (fun p : GL BlockIndex₅ (AdeleRingProduct F) × GL BlockIndex₅ (AdeleRingProduct F) => finPart p.1 * finPart p.2) ''
    ((Subtype.val '' Ω) ×ˢ (LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ F BlockIndex₅ : Set (GL BlockIndex₅ (AdeleRingProduct F))))
  have hC : IsCompact C := ((hΩ.1.image continuous_subtype_val).prod (LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ (archimedeanPlaceAlgHom w0))).image
    ((continuous_finPart₂.comp continuous_fst).mul (continuous_finPart₂.comp continuous_snd))
  obtain ⟨N, hN, hNd⟩ := hD C hC
  obtain ⟨G₁, hG₁u, hG₁⟩ := hFin Γ Λ n hA N hN
  refine ⟨G₁.image (·⁻¹), {ζ | InSiegelSet (Φ '' Ω) c ζ}, ⟨?_, ?_, ?_, fun ζ hζ => hS _ c (hΩ.1.image hΦ) hK ζ hζ⟩⟩
  · intro g hg
    obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hg
    exact uni_inv (hG₁u g' hg')
  · rintro ζ ⟨M, ⟨ω, hω, rfl⟩, s, -, -, hs⟩ w
    rw [hs w]; exact posDef_neg_zetaPt_add_conjTranspose _ (hBor ω hω w).1 (hBor ω hω w).2.2 s
  · intro Z hZ
    choose gw hgd hgu h hhd hh using fun w => secFrame (Z w) (hZ w)
    obtain ⟨g, hgC, hgF⟩ := glue gw hgu
    obtain ⟨γ', hγ', t, ω, hω, a, k, hk, he, ha, hcone⟩ := hcov g
    obtain ⟨γ, hγ⟩ := (Subgroup.mem_subgroupOf.1 hγ')
    have hk' : k.1 ∈ LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ F BlockIndex₅ := Subgroup.mem_subgroupOf.1 hk
    have hγu : IsUni γ := by
      apply uni_of_place γ w0
      have := adelicMatrixAtPlace_preserves_splitForm w0 γ'
      rwa [← hγ, adelicMatrixAtPlace_rational] at this
    have hfin : GeneralLinearGroup.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) γ ∈ C := by
      refine ⟨(ω.1, k.1), ⟨⟨ω, hω, rfl⟩, hk'⟩, ?_⟩
      have e := congrArg (fun x : UnitaryLift.UG (UnitaryLift.EvenFormMatrix IwahoriModel.Rank.r (AdeleRingProduct F)) => finPart x.1) he
      simp only [Subgroup.coe_mul, map_mul, hgF, mul_one, finPart_diagonal_exp ha] at e
      rw [← finPart_rational, hγ, e]
    obtain ⟨r, hr, hrΓ⟩ := hG₁ γ hγu (hNd γ hfin)
    set s : Fin IwahoriModel.Rank.r → ℝ := fun i => t (Sum.inl i) - t (Sum.inr i)
    choose h3 h3d h3e using fun w => borel_mul_diagonal_mul_baseFrame (adelicMatrixAtPlace w ω.1) (hBor ω hω w).1 (hBor ω hω w).2.2 t
    choose h2 h2d h2e using fun w => k_base (adelicMatrixAtPlace w k.1) (adelicMatrixAtPlace_mul_conjTranspose w hk') (adelicMatrixAtPlace_preserves_splitForm w k)
    refine ⟨r⁻¹ * γ, hrΓ, r⁻¹, Finset.mem_image_of_mem _ hr, fun w => zetaPt (adelicMatrixAtPlace w ω.1) s,
      ⟨_, ⟨ω, hω, rfl⟩, s, ?_, ?_, fun w => rfl⟩, fun w => h3 w * h2 w * (h w)⁻¹, detProd_ne_zero fun w => ?_, ?_⟩
    · intro i
      have := hcone (Sum.inl i) (Sum.inr i) (by
        have := i.2; simp only [UnitaryWhittaker.unitaryDatumH, SymplecticTransfer.wtB, Sum.elim_inl, Sum.elim_inr]; omega)
      simp only [s]; linarith
    · intro i j hij
      have hij' : (i : ℕ) < j := hij
      have h1 := hcone (Sum.inl i) (Sum.inl j) (by simp only [UnitaryWhittaker.unitaryDatumH, SymplecticTransfer.wtB, Sum.elim_inl]; omega)
      have h2 := hcone (Sum.inr j) (Sum.inr i) (by simp only [UnitaryWhittaker.unitaryDatumH, SymplecticTransfer.wtB, Sum.elim_inr]; omega)
      simp only [s]; linarith
    · rw [det_mul, det_mul]
      exact mul_ne_zero (mul_ne_zero (h3d w) (h2d w)) (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 (hhd w))).ne_zero
    · funext w
      have e1 : γ.val.map w.embedding * gw w = adelicMatrixAtPlace w ω.1 * diagonal (fun i => (Real.exp (t i) : ℂ)) * adelicMatrixAtPlace w k.1 := by
        have := congrArg (fun x : UnitaryLift.UG (UnitaryLift.EvenFormMatrix IwahoriModel.Rank.r (AdeleRingProduct F)) => adelicMatrixAtPlace w x.1) he
        simp only [Subgroup.coe_mul, adelicMatrixAtPlace_mul] at this
        rw [← hγ, adelicMatrixAtPlace_rational, hgC w, adelicMatrixAtPlace_diagonal_exp w ha] at this
        exact this
      have e2 : γ.val.map w.embedding * Z w * h w = fromRows (zetaPt (adelicMatrixAtPlace w ω.1) s) 1 * h3 w * h2 w := by
        rw [Matrix.mul_assoc, ← hh w, ← Matrix.mul_assoc, e1, Matrix.mul_assoc _ (adelicMatrixAtPlace w k.1), h2e w,
          ← Matrix.mul_assoc, h3e w]
      have hu : IsUnit (h w).det := isUnit_iff_ne_zero.2 (hhd w)
      simp only [actF, changeFrame₂, standardFrame, Units.val_mul, Matrix.map_mul]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (fromRows _ _), ← Matrix.mul_assoc (fromRows _ _), ← e2]
      rw [Matrix.mul_assoc (γ.val.map w.embedding * Z w), Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]

end AdelicSiegelSets
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace AdelicSiegelSets
open AdelicSymplecticBasics (Pl toV)
variable {F : Type} [Field F] [NumberField F]

theorem exists_common_denominator_of_isCompact (K : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (hK : IsCompact K) :
    ∃ N : 𝓞 F, N ≠ 0 ∧ ∀ x : F, algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) x ∈ K → ∀ v : Pl F, ‖toV v ((N : F) * x)‖ ≤ 1 := by
  classical
  obtain ⟨T, hT⟩ := AutomorphicRepresentationsGL.exists_subset_integralOutside_of_isCompact hK
  have hB : ∀ v : Pl F, ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ K, ‖AutomorphicRepresentationsGL.ev v y‖ ≤ B := fun v => by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (AutomorphicRepresentationsGL.ev_cont v).continuousOn
    exact ⟨max B 0, le_max_right _ _, fun y hy => (hB y hy).trans (le_max_left _ _)⟩
  choose B hB0 hBK using hB
  choose d hd0 hd using fun v : Pl F => SymplecticTransfer.exists_small v (B v)
  refine ⟨∏ v ∈ T, d v, Finset.prod_ne_zero_iff.2 fun v _ => hd0 v, fun x hx v => ?_⟩
  have hNle : ∀ u, ‖toV u ((∏ v ∈ T, d v : 𝓞 F) : F)‖ ≤ 1 := fun u => SymplecticTransfer.norm_toCompletion_integer_le_one _
  have hx' : ‖toV v x‖ = ‖AutomorphicRepresentationsGL.ev v (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) x)‖ := by rw [AutomorphicRepresentationsGL.ev_alg]
  rw [map_mul, norm_mul]
  by_cases hv : v ∈ T
  · have e : ((∏ u ∈ T, d u : 𝓞 F) : F) = (d v : F) * ((∏ u ∈ T.erase v, d u : 𝓞 F) : F) := by
      rw [← Finset.mul_prod_erase T d hv]; push_cast; rfl
    rw [e, map_mul, norm_mul, hx']
    have h1 := SymplecticTransfer.norm_toCompletion_integer_le_one (v := v) (∏ u ∈ T.erase v, d u)
    have h2 := hBK v _ hx
    have h3 := hd v
    calc ‖toV v (d v : F)‖ * ‖toV v ((∏ u ∈ T.erase v, d u : 𝓞 F) : F)‖ * ‖AutomorphicRepresentationsGL.ev v (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) x)‖
        ≤ ‖toV v (d v : F)‖ * 1 * B v := by gcongr
      _ ≤ 1 := by rw [mul_one]; exact h3
  · rw [hx']
    exact mul_le_one₀ (hNle v) (norm_nonneg _) (hT hx v hv)

theorem pden : CompactBoundedDenominators F := by
  intro C hC
  let K : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := ⋃ p : BlockIndex₅ × BlockIndex₅, ((fun g : GL BlockIndex₅ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) => g.val p.1 p.2) '' C ∪
    (fun g : GL BlockIndex₅ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) => (g⁻¹).val p.1 p.2) '' C)
  have hK : IsCompact K := isCompact_iUnion fun p =>
    (hC.image ((Units.continuous_val (M := Matrix BlockIndex₅ BlockIndex₅ (AutomorphicRepresentationsGL.FiniteAdeles₄ F))).matrix_elem p.1 p.2)).union
      (hC.image ((Units.continuous_coe_inv (M := Matrix BlockIndex₅ BlockIndex₅ (AutomorphicRepresentationsGL.FiniteAdeles₄ F))).matrix_elem p.1 p.2))
  obtain ⟨N, hN0, hN⟩ := exists_common_denominator_of_isCompact K hK
  refine ⟨N, hN0, fun γ hγ i j => ⟨LocalHarmonicAnalysis.Red.int_of (hN _ ?_), LocalHarmonicAnalysis.Red.int_of (hN _ ?_)⟩⟩
  · exact Set.mem_iUnion.2 ⟨(i, j), Or.inl ⟨_, hγ, rfl⟩⟩
  · refine Set.mem_iUnion.2 ⟨(i, j), Or.inr ⟨_, hγ, ?_⟩⟩
    show ((GeneralLinearGroup.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) γ)⁻¹).val i j = _
    rw [← map_inv]; rfl

end AdelicSiegelSets
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace AdelicSiegelSets
variable {F : Type} [Field F] [NumberField F]

def IsIntegralVector₂ (v : BlockIndex₅ → F) : Prop := ∀ i, ∃ a : 𝓞 F, (a : F) = v i

theorem isIntegralVector_add {u v : BlockIndex₅ → F} (hu : IsIntegralVector₂ u) (hv : IsIntegralVector₂ v) : IsIntegralVector₂ (u + v) := fun i => by
  obtain ⟨a, ha⟩ := hu i; obtain ⟨b, hb⟩ := hv i
  exact ⟨a + b, by rw [Pi.add_apply, ← ha, ← hb]; push_cast; rfl⟩

theorem isIntegralVector_smul (a : 𝓞 F) {v : BlockIndex₅ → F} (hv : IsIntegralVector₂ v) : IsIntegralVector₂ ((a : F) • v) := fun i => by
  obtain ⟨b, hb⟩ := hv i
  exact ⟨a * b, by rw [Pi.smul_apply, smul_eq_mul, ← hb]; push_cast; rfl⟩

theorem isIntegralVector_smul_of_dvd {d c : 𝓞 F} (h : d ∣ c) {v : BlockIndex₅ → F} (hv : IsIntegralVector₂ ((d : F) • v)) : IsIntegralVector₂ ((c : F) • v) := by
  obtain ⟨e, rfl⟩ := h
  have := isIntegralVector_smul e hv
  rw [smul_smul, mul_comm] at this
  convert this using 2; push_cast; ring

theorem exists_ringOfIntegers_denominator (x : F) : ∃ d : 𝓞 F, d ≠ 0 ∧ ∃ a : 𝓞 F, (a : F) = d * x := by
  obtain ⟨a, d, hd, e⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  refine ⟨d, hd0, a, ?_⟩
  have hd' : algebraMap (𝓞 F) F d ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)]; exact hd0
  rw [← e, mul_div_cancel₀ _ hd']

theorem smul_O (a : 𝓞 F) (v : BlockIndex₅ → F) : a • v = (a : F) • v := by
  funext i; rw [Pi.smul_apply, Pi.smul_apply, Algebra.smul_def]; rfl

theorem lattice_exists_denominator_of_fg (Λ : Submodule (𝓞 F) (BlockIndex₅ → F)) (hfg : Λ.FG) :
    ∃ c : 𝓞 F, c ≠ 0 ∧ ∀ v ∈ Λ, IsIntegralVector₂ ((c : F) • v) := by
  classical
  obtain ⟨S, hS⟩ := hfg
  choose d hd0 a ha using fun (s : BlockIndex₅ → F) (i : BlockIndex₅) => exists_ringOfIntegers_denominator (s i)
  refine ⟨∏ s ∈ S, ∏ i, d s i, Finset.prod_ne_zero_iff.2 fun s _ => Finset.prod_ne_zero_iff.2 fun i _ => hd0 s i, ?_⟩
  intro v hv
  rw [← hS] at hv
  induction hv using Submodule.span_induction with
  | mem s hs =>
    intro i
    obtain ⟨e, he⟩ : d s i ∣ ∏ s ∈ S, ∏ i, d s i :=
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans (Finset.dvd_prod_of_mem _ hs)
    refine ⟨e * a s i, ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, he]; push_cast; linear_combination (e : F) * ha s i
  | zero => intro i; exact ⟨0, by simp⟩
  | add x y _ _ hx hy => rw [smul_add]; exact isIntegralVector_add hx hy
  | smul r x _ hx => rw [smul_O, smul_comm]; exact isIntegralVector_smul r hx

theorem coe_smul_mem_lattice (Λ : Submodule (𝓞 F) (BlockIndex₅ → F)) (d : 𝓞 F) {w : BlockIndex₅ → F} (hw : w ∈ Λ) : (d : F) • w ∈ Λ := by
  rw [← smul_O]; exact Λ.smul_mem d hw

theorem lattice_exists_smul_integralVector_mem (Λ : Submodule (𝓞 F) (BlockIndex₅ → F)) (hsp : Submodule.span F (Λ : Set (BlockIndex₅ → F)) = ⊤) :
    ∃ c : 𝓞 F, c ≠ 0 ∧ ∀ x, IsIntegralVector₂ x → (c : F) • x ∈ Λ := by
  classical
  let L' : Submodule F (BlockIndex₅ → F) :=
    { carrier := {v | ∃ d : 𝓞 F, d ≠ 0 ∧ (d : F) • v ∈ Λ}
      zero_mem' := ⟨1, one_ne_zero, by simpa using Λ.zero_mem⟩
      add_mem' := by
        rintro u v ⟨d1, h1, hu⟩ ⟨d2, h2, hv⟩
        refine ⟨d1 * d2, mul_ne_zero h1 h2, ?_⟩
        have e : ((d1 * d2 : 𝓞 F) : F) • (u + v) = (d2 : F) • ((d1 : F) • u) + (d1 : F) • ((d2 : F) • v) := by
          funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
        rw [e]; exact Λ.add_mem (coe_smul_mem_lattice Λ d2 hu) (coe_smul_mem_lattice Λ d1 hv)
      smul_mem' := by
        rintro f v ⟨d, hd, hv⟩
        obtain ⟨e, he, a, ha⟩ := exists_ringOfIntegers_denominator f
        refine ⟨e * d, mul_ne_zero he hd, ?_⟩
        have e2 : ((e * d : 𝓞 F) : F) • (f • v) = (a : F) • ((d : F) • v) := by
          funext i; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; rw [ha]; ring
        rw [e2]; exact coe_smul_mem_lattice Λ a hv }
  have hle : Submodule.span F (Λ : Set (BlockIndex₅ → F)) ≤ L' :=
    Submodule.span_le.2 fun v hv => ⟨1, one_ne_zero, by simpa using hv⟩
  rw [hsp] at hle
  choose d hd0 hd using fun k : BlockIndex₅ => hle (Submodule.mem_top (x := Pi.single k (1 : F)))
  refine ⟨∏ k, d k, Finset.prod_ne_zero_iff.2 fun k _ => hd0 k, fun x hx => ?_⟩
  choose a ha using hx
  have e1 : ((∏ k, d k : 𝓞 F) : F) • x =
      ∑ k, ((a k * ∏ j ∈ Finset.univ.erase k, d j : 𝓞 F) : F) • ((d k : F) • Pi.single k (1 : F)) := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_apply, Ne.symm hk])
      (by simp)]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
    rw [← ha i, ← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)]; push_cast; ring
  rw [e1]; exact Submodule.sum_mem _ fun k _ => coe_smul_mem_lattice Λ _ (hd k)

end AdelicSiegelSets
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace AdelicSiegelSets
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem isIntegralVector_mulVec₂ (A : Matrix BlockIndex₅ BlockIndex₅ (𝓞 F)) {x : BlockIndex₅ → F} (hx : IsIntegralVector₂ x) :
    IsIntegralVector₂ (A.map (fun a => (a : F)) *ᵥ x) := by
  choose x0 hx0 using hx
  intro i
  refine ⟨(A *ᵥ x0) i, ?_⟩
  simp only [mulVec, dotProduct, Matrix.map_apply, ← hx0]
  push_cast; rfl

theorem uni_mul {a b : GL BlockIndex₅ F} (ha : IsUni a) (hb : IsUni b) : IsUni (a * b) := by
  unfold IsUni at *
  rw [Units.val_mul, Matrix.map_mul, transpose_mul]
  calc (b.val.map (cmConjugation F))ᵀ * (a.val.map (cmConjugation F))ᵀ * Sfm F * (a.val * b.val)
      = (b.val.map (cmConjugation F))ᵀ * ((a.val.map (cmConjugation F))ᵀ * Sfm F * a.val) * b.val := by
        simp only [Matrix.mul_assoc]
    _ = Sfm F := by rw [ha, hb]

theorem step {Λ : Submodule (𝓞 F) (BlockIndex₅ → F)} {cA cB N : 𝓞 F} (hA : ∀ v ∈ Λ, IsIntegralVector₂ ((cA : F) • v))
    (hB : ∀ x, IsIntegralVector₂ x → (cB : F) • x ∈ Λ) (hcA : cA ≠ 0) (hN : N ≠ 0) (m : ℕ)
    (γ γ' : GL BlockIndex₅ F) (Bi : Matrix BlockIndex₅ BlockIndex₅ (𝓞 F)) (hBi : (N : F) • (γ'⁻¹).val = Bi.map (fun a => (a : F)))
    (b : Matrix BlockIndex₅ BlockIndex₅ (𝓞 F))
    (hb : (N : F) • (γ.val - γ'.val) = ((m : F) * cB * cA * N * N) • b.map (fun a => (a : F))) :
    ∀ v ∈ Λ, ∃ v' ∈ Λ, (γ'⁻¹ * γ).val *ᵥ v - v = m • v' := by
  intro v hv
  set u := (cA : F) • v with hu
  have hw : IsIntegralVector₂ (Bi.map (fun a => (a : F)) *ᵥ (b.map (fun a => (a : F)) *ᵥ u)) :=
    isIntegralVector_mulVec₂ Bi (isIntegralVector_mulVec₂ b (hA v hv))
  refine ⟨(cB : F) • (Bi.map (fun a => (a : F)) *ᵥ (b.map (fun a => (a : F)) *ᵥ u)), hB _ hw, ?_⟩
  have e0 : (γ'⁻¹ * γ).val *ᵥ v - v = (γ'⁻¹).val *ᵥ ((γ.val - γ'.val) *ᵥ v) := by
    have e1 : (γ'⁻¹).val * γ'.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [sub_mulVec, mulVec_sub, mulVec_mulVec, mulVec_mulVec, e1, one_mulVec, Units.val_mul]
  have hN' : (N : F) ≠ 0 := by exact_mod_cast hN
  have hcA' : (cA : F) ≠ 0 := by exact_mod_cast hcA
  have hk : (N : F) * N * cA ≠ 0 := mul_ne_zero (mul_ne_zero hN' hN') hcA'
  apply smul_right_injective _ hk
  simp only
  rw [e0]
  calc ((N : F) * N * cA) • ((γ'⁻¹).val *ᵥ ((γ.val - γ'.val) *ᵥ v))
      = ((N : F) • (γ'⁻¹).val) *ᵥ (((N : F) • (γ.val - γ'.val)) *ᵥ u) := by
        simp only [hu, smul_mulVec, mulVec_smul, smul_smul]; congr 1; ring
    _ = ((m : F) * cB * cA * N * N) • (Bi.map (fun a => (a : F)) *ᵥ (b.map (fun a => (a : F)) *ᵥ u)) := by
        rw [hBi, hb, smul_mulVec, mulVec_smul]
    _ = _ := by rw [← Nat.cast_smul_eq_nsmul F, smul_smul, smul_smul]; congr 1; ring

theorem siegelSet_finiteness : BoundedDenominatorFiniteCosets F := by
  classical
  intro Γ Λ n hA N hN
  obtain ⟨m, hm, hcong⟩ := hA.cong
  obtain ⟨cA, hcA, hA'⟩ := lattice_exists_denominator_of_fg Λ hA.fg
  obtain ⟨cB, hcB, hB'⟩ := lattice_exists_smul_integralVector_mem Λ hA.span
  set M : 𝓞 F := (m : 𝓞 F) * cB * cA * N * N with hMd
  have hm' : (m : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hM : M ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hm' hcB) hcA) hN) hN
  have : Finite (𝓞 F ⧸ Ideal.span {M}) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (by rwa [Ne, Ideal.span_singleton_eq_bot])
  let X := {γ : GL BlockIndex₅ F // IsUni γ ∧ ∀ i j, (∃ a : 𝓞 F, (a : F) = N * γ.val i j) ∧
    ∃ a : 𝓞 F, (a : F) = N * (γ⁻¹).val i j}
  let key : X → (BlockIndex₅ → BlockIndex₅ → 𝓞 F ⧸ Ideal.span {M}) := fun γ i j =>
    Ideal.Quotient.mk _ ((γ.2.2 i j).1.choose)
  let rep : Set.range key → GL BlockIndex₅ F := fun q => (q.2.choose).1
  have hfin : (Set.range rep).Finite := Set.finite_range rep
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · intro g hg
    obtain ⟨q, rfl⟩ := hfin.mem_toFinset.1 hg
    exact q.2.choose.2.1
  · intro γ hγu hγN
    let x : X := ⟨γ, hγu, hγN⟩
    let q : Set.range key := ⟨key x, x, rfl⟩
    refine ⟨rep q, hfin.mem_toFinset.2 ⟨q, rfl⟩, ?_⟩
    have hyx : key q.2.choose = key x := q.2.choose_spec
    set y := q.2.choose
    apply hcong _ (uni_mul (uni_inv y.2.1) hγu)
    obtain ⟨Bi, hBi⟩ : ∃ Bi : Matrix BlockIndex₅ BlockIndex₅ (𝓞 F), (N : F) • (y.1⁻¹).val = Bi.map (fun a => (a : F)) :=
      ⟨fun i j => (y.2.2 i j).2.choose, by
        ext i j; simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]; exact (y.2.2 i j).2.choose_spec.symm⟩
    have hdiff : ∀ i j, ∃ b : 𝓞 F, b * M = (x.2.2 i j).1.choose - (y.2.2 i j).1.choose := fun i j => by
      have := congrFun (congrFun hyx i) j
      exact Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 this.symm)
    choose b hb using hdiff
    refine step hA' hB' hcA hN m γ y.1 Bi hBi (fun i j => b i j) ?_
    ext i j
    have h1 := (x.2.2 i j).1.choose_spec
    have h2 := (y.2.2 i j).1.choose_spec
    have h3 := congrArg (fun z : 𝓞 F => (z : F)) (hb i j)
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, smul_eq_mul]
    simp only [hMd] at h3
    push_cast at h3
    rw [mul_sub, ← h1, ← h2, ← h3]
    show _ = (_ : F) * ((b i j : 𝓞 F) : F)
    ring

end AdelicSiegelSets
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
namespace AdelicSiegelSets
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem isUnitaryBorel_blocks_mul_eq_one {M : Matrix BlockIndex₅ BlockIndex₅ ℂ} (hB : IsUnitaryBorel M) : M.toBlocks₁₁ * (M.toBlocks₂₂)ᴴ = 1 :=
  (blk_rel M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₂ (blk_eq M hB.1 ▸ hB.2.2)).1

theorem isUnitaryBorel_blockTriangular {M : Matrix BlockIndex₅ BlockIndex₅ ℂ} (hB : IsUnitaryBorel M) : M.toBlocks₁₁.BlockTriangular id :=
  fun _ _ h => hB.2.1 _ _ h

theorem tendsto_lowerRightBlock_conjTranspose {Mq : ℕ → Matrix BlockIndex₅ BlockIndex₅ ℂ} {Ml : Matrix BlockIndex₅ BlockIndex₅ ℂ} (hM : Tendsto Mq atTop (𝓝 Ml)) :
    Tendsto (fun n => ((Mq n).toBlocks₂₂)ᴴ) atTop (𝓝 ((Ml.toBlocks₂₂)ᴴ)) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have h := (continuous_star.tendsto _).comp (ent_tend hM (Sum.inr j) (Sum.inr i))
  exact h

theorem core (Mq : ℕ → InfinitePlace F → Matrix BlockIndex₅ BlockIndex₅ ℂ) (Ml : InfinitePlace F → Matrix BlockIndex₅ BlockIndex₅ ℂ)
    (hM : ∀ w, Tendsto (fun n => Mq n w) atTop (𝓝 (Ml w))) (hB : ∀ n w, IsUnitaryBorel (Mq n w))
    (hBl : ∀ w, IsUnitaryBorel (Ml w)) (sq : ℕ → Fin IwahoriModel.Rank.r → ℝ) (cc : ℝ)
    (hs2 : ∀ n i j, i < j → sq n j - sq n i ≤ 2 * cc) (hcod : ∀ i, ConvergesOrTendsAtTop (fun n => sq n i)) :
    (∃ ζ₀, InDom ζ₀ ∧ Tendsto (fun n (w : InfinitePlace F) => zetaPt (Mq n w) (sq n)) atTop (𝓝 ζ₀)) ∨
      ∃ δ, IsStandardBoundarySequence (fun n (w : InfinitePlace F) => zetaPt (Mq n w) (sq n)) δ := by
  classical
  by_cases hall : ∀ i, ∃ L, Tendsto (fun n => sq n i) atTop (𝓝 L)
  · choose L hL using hall
    refine Or.inl ⟨fun w => zetaPt (Ml w) L, fun w => posDef_neg_zetaPt_add_conjTranspose _ (hBl w).1 (hBl w).2.2 L,
      tendsto_pi_nhds.2 fun w => tendsto_zetaPt (hM w) (tendsto_pi_nhds.2 hL)⟩
  simp only [not_forall, not_exists] at hall
  right
  set S := Finset.univ.filter (fun i => Tendsto (fun n => sq n i) atTop atTop) with hS
  have hne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hall
    rcases hcod i with ⟨L, hL⟩ | h
    · exact absurd hL (hi L)
    · exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
  set c := S.max' hne
  have hc : Tendsto (fun n => sq n c) atTop atTop := (Finset.mem_filter.1 (S.max'_mem hne)).2
  have hinf : ∀ k ≤ c, Tendsto (fun n => sq n k) atTop atTop := fun k hk => by
    rcases eq_or_lt_of_le hk with rfl | hk
    · exact hc
    · exact tendsto_atTop_mono (fun n => by linarith [hs2 n k c hk])
        (tendsto_atTop_add_const_right _ (-(2 * cc)) hc)
  have hfin : ∀ k, c < k → ∃ L, Tendsto (fun n => sq n k) atTop (𝓝 L) := fun k hk => by
    rcases hcod k with h | h
    · exact h
    · exact absurd (S.le_max' k (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)) (not_le.2 hk)
  choose! L hL using hfin
  have hsc : Tendsto (fun n => sCut c (sq n)) atTop (𝓝 (sCut c L)) := by
    refine tendsto_pi_nhds.2 fun k => ?_
    by_cases hk : k ≤ c
    · simp only [sCut, hk, if_true]; exact tendsto_const_nhds
    · simp only [sCut, hk, if_false]; exact hL k (lt_of_not_ge hk)
  have hcut : ∀ w, Tendsto (fun n => zetaPt (Mq n w) (sCut c (sq n))) atTop (𝓝 (zetaPt (Ml w) (sCut c L))) :=
    fun w => tendsto_zetaPt (hM w) hsc
  have hz : ∀ w, Tendsto (fun n => zetaPt (Mq n w) 0 - (zetaPt (Mq n w) 0)ᴴ) atTop
      (𝓝 (zetaPt (Ml w) 0 - (zetaPt (Ml w) 0)ᴴ)) := fun w => by
    have h := tendsto_zetaPt (hM w) (tendsto_const_nhds (x := (0 : Fin IwahoriModel.Rank.r → ℝ)))
    exact h.sub (((continuous_id.matrix_conjTranspose).tendsto _).comp h)
  obtain ⟨C1, hC1⟩ := bdd_of_tendsto (ι := InfinitePlace F × Fin IwahoriModel.Rank.r × Fin IwahoriModel.Rank.r)
    (fun n p => (zetaPt (Mq n p.1) 0 - (zetaPt (Mq n p.1) 0)ᴴ) p.2.1 p.2.2) _ (fun p => ent_tend (hz p.1) p.2.1 p.2.2)
  obtain ⟨C2, hC2⟩ := bdd_of_tendsto (ι := InfinitePlace F × Fin IwahoriModel.Rank.r × Fin IwahoriModel.Rank.r)
    (fun n p => zetaPt (Mq n p.1) (sCut c (sq n)) p.2.1 p.2.2) _ (fun p => ent_tend (hcut p.1) p.2.1 p.2.2)
  refine ⟨⟨c, fun w => (zetaPt (Ml w) (sCut c L)).submatrix Subtype.val Subtype.val⟩, ⟨fun m w => posDef_neg_zetaPt_add_conjTranspose _ (hB m w).1 (hB m w).2.2 _,
    fun w => ?_, fun w i j => ?_, ⟨max C1 C2, fun n w i j => ⟨?_, fun h => ?_⟩⟩, fun w R => ?_⟩⟩
  · have h := (posDef_neg_zetaPt_add_conjTranspose _ (hBl w).1 (hBl w).2.2 (sCut c L)).submatrix (Subtype.val_injective (p := fun i => c < i))
    convert h using 1
    ext i j
    simp [conjTranspose_apply]
  · exact (ent_tend (hcut w) i.1 j.1).congr fun n => (zetaPt_apply_eq_sCut _ (hB n w).2.1 c _ _ _ (Or.inl i.2)).symm
  · rw [zetaPt_sub_conjTranspose_indep _ (sq n) 0]; exact (hC1 n (w, i, j)).trans (le_max_left _ _)
  · rw [zetaPt_apply_eq_sCut _ (hB n w).2.1 c _ i j h]; exact (hC2 n (w, i, j)).trans (le_max_right _ _)
  · have h := top_gen (P := fun n => (Mq n w).toBlocks₁₁) (N := fun n => ((Mq n w).toBlocks₂₂)ᴴ)
      (fun n => isUnitaryBorel_blocks_mul_eq_one (hB n w)) (tendsto_lowerRightBlock_conjTranspose (hM w)) (fun n => isUnitaryBorel_blockTriangular (hB n w))
      (fun n k => 2 * Real.exp (sq n k)) (fun n k => by positivity) c
      (fun k hk => (Real.tendsto_exp_atTop.comp (hinf k hk)).const_mul_atTop two_pos) R
    filter_upwards [h] with n hn
    rw [neg_zetaPt_add_conjTranspose _ (hB n w).1 (hB n w).2.2]
    exact hn

theorem psub : SiegelSetSequences F := by
  intro K cc hK hKB ζ hζ
  choose M hMK s hs1 hs2 hζe using hζ
  obtain ⟨Ml, hMlK, φ1, hφ1, hMl⟩ := hK.tendsto_subseq hMK
  obtain ⟨φ2, hφ2, hcod⟩ := subFin (fun n => s (φ1 n)) (-cc) (fun n i => hs1 _ i)
  have hψ : Tendsto (M ∘ φ1 ∘ φ2) atTop (𝓝 Ml) := hMl.comp hφ2.tendsto_atTop
  have hMw : ∀ w, Tendsto (fun n => M (φ1 (φ2 n)) w) atTop (𝓝 (Ml w)) := fun w => by
    have h := ((continuous_apply w).tendsto _).comp hψ
    exact h
  have hζφ : ζ ∘ (φ1 ∘ φ2) = fun n w => zetaPt (M (φ1 (φ2 n)) w) (s (φ1 (φ2 n))) := by
    funext n w; exact hζe _ w
  refine ⟨φ1 ∘ φ2, hφ1.comp hφ2, ?_⟩
  rw [hζφ]
  exact core (fun n w => M (φ1 (φ2 n)) w) Ml hMw (fun n w => hKB _ (hMK _) w) (fun w => hKB _ hMlK w)
    (fun n => s (φ1 (φ2 n))) cc (fun n i j h => hs2 _ i j h) hcod

end AdelicSiegelSets
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField
namespace UnitaryCusps
variable [IwahoriModel.Rank]

theorem sgA (F : Type) [Field F] [NumberField F] [IsCMField F] (hU : UnitaryLift.Unr F) : TSiegA F :=
  AdelicSiegelSets.siegel_property_of_reductions AdelicSiegelSets.pden AdelicSiegelSets.siegelSet_finiteness AdelicSiegelSets.psub hU

end UnitaryCusps
end
