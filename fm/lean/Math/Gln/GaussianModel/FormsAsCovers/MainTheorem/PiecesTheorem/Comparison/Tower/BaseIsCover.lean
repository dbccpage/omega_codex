import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.CountableFamily

noncomputable section
namespace FormsAsCovers.Summit
open Grand FormsAsCovers.Powers
open FormsAsCovers.Cover.ClassField (sqMap)

variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n))] [Graph.IsGauss (Fld n)]
  {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (Graph.base n)} {S : Total.Surface L n} {T : Total 𝓖 𝓗 S}

theorem Total.IsTarget.isCover (h : T.IsTarget) : Closed.IsCover S.F := let ⟨Y, N, _, e⟩ := h.4; ⟨Y, N, e.symm⟩

instance {G : Main.Given} (X : Main.Scene G) : Closed.IsCover X.surface.F := X.target.isCover

theorem Total.emb_sqMap_refl {F : CoverField L} (x : InvertibleMatrixClass F.Sq) : InvertibleMatrixClass.emb (sqMap (le_refl F.field)) x = x := by
  have e {ι : Type} [Finite ι] (A : F.lin.Sub ι) : GaussianFoundations.Galois.SubField.inclusion (le_refl F.field) A = A := F.incl.isometry.injective (by simp)
  have same : sqMap (le_refl F.field) = .id _ := GaussianFoundations.Galois.SitedFieldEmbedding.ext fun _ _ => CoverField.ext_legs _ _ (by simp [e]) (by simp [e])
  obtain ⟨a, rfl⟩ := x.exists_rep
  rw [same, InvertibleMatrixClass.emb_matrixClass]; exact congrArg _ (Auto.graph_inj.1 (Auto.graph_hom ..))

variable (T) in
def Total.Hom.refl : T.Hom T := ⟨⟨le_rfl, .refl _, fun χ H m => by
  simp only [Total.emb_sqMap_refl, show χ.mapDomain (Function.Embedding.refl ℕ) = χ from Finsupp.mapDomain_id]
  have := S.cauchy H m χ
  rw [H.agree_matrixSizes (by simp) (by simp)] at this ⊢
  simpa only [Function.comp_def, id] using this.comp (Filter.tendsto_id.prodMk Filter.tendsto_id)⟩, rfl, rfl, id, fun p _ => ⟨p, rfl, le_rfl, le_rfl⟩⟩

end FormsAsCovers.Summit
