import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.SymmetricSections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.Compositum
noncomputable section
namespace FormsAsCovers.Summit.Total
open GaussianFoundations GaussianFoundations.Galois Grand FormsAsCovers.Powers
open scoped Grand.Volume
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n}

omit [NeZero n] in
theorem Surface.mono {r a} (h : S.two.isUnits_sq.Agrees r a) : S.factor.monos.Mono (r, 0) fun i => Volume.ofMap (a i).1 :=
  ⟨a, fun H m => by simpa using (h H m).mul (S.isUnits.agrees_one H m), rfl⟩

def Core.holds (T : Core 𝓖 𝓗 S) : T.source.Holds S.two where
  emb := T.source.𝓚.emb none
  const A := ⟨(Cover.Model.has 𝓖 𝓗 S.moderate S.imitates T.ground.x T.ground.y S.isUnits S.cauchy).exists_const none A, fun ⟨_, m, e⟩ => e ▸ T.source.𝓚.const none m⟩
  tiny := T.source.𝓚.tinySet_op (j := none)
  exp := (AddMonoidHom.single (fun j => (T.source.𝓕 j).E) none).comp (.inl ..)
  mono h := T.source.𝓚.mono_op T.source.𝓢 (j := none) (S.mono h)

def Core.IsFull.holds {T : Core 𝓖 𝓗 S} (full : T.IsFull) : full.source.Holds S.two where
  emb := full.source.𝓚.emb none
  const A := ⟨full.exists_const A, fun ⟨_, m, e⟩ => e ▸ full.source.𝓚.const none m⟩
  tiny := full.source.𝓚.tinySet_op (j := none)
  exp := (AddMonoidHom.single (fun j => (full.source.𝓕 j).E) none).comp (.inl ..)
  mono h := full.source.𝓚.mono_op full.source.𝓢 (j := none) (S.mono h)

end FormsAsCovers.Summit.Total
