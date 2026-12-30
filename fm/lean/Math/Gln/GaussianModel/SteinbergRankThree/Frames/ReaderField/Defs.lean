import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.GenericTranslates
import Gln.GaussianModel.SteinbergRankThree.Shimura.ShimuraReciprocity
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.FaithfulAction
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Main

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Coordinates Filter Topology

variable [Datum] {Z : GaussianFoundations.Flow} {σ : Scale} {M K : Lin} [Tensor M] [Complete M] [IsRich M] [Tensor K] [ValuedField K] [AdicField σ K]

structure BasicPatternCoordinates (ρ : Action Z M) (j : SitedFieldEmbedding M K) where
  marks : SubField M
  marks_rich : marks.Rich
  fixed {ι : Type} [Finite ι] (z) {X : M.Sub ι} : marks X → ρ z X = X
  p : Coordinates.Pattern M
  basic : (p.map j).Basic
  Q : Set (Reader M)
  readBy : p.ReadBy Q
  in_marks : ∀ q ∈ Q, q.In marks.toClass
  periodic : ∃ N ≠ 0, ∀ v ∈ Addr.lattice N, p.pull 1 v = p
  in_p : p.In marks.toClass

structure GenericPointFieldData (W : Weil Z) (ρ : Action Z M) (j : SitedFieldEmbedding M K) (S₀ : Surface K 𝔾 Lam.Point) extends S₀.AtGeneric, BasicPatternCoordinates ρ j where
  lam : S₀.frames = Lam.frames K
  presents : Presents S₀.full
  lines : W.HasLines ρ j

namespace GenericPointFieldData
variable {W : Weil Z} {ρ : Action Z M} {j : SitedFieldEmbedding M K} {S₀ : Surface K 𝔾 Lam.Point} (R : GenericPointFieldData W ρ j S₀) {ι : Type} [Finite ι]

omit [IsRich M] in
theorem under : R.e.Under R.v := ⟨R.const_eq.ge, fun m => by rw [R.frames_eq, R.image_eq]; exact ⟨_, m, rfl⟩⟩

def emb : SitedFieldEmbedding M R.Ω := R.e.emb.comp j

abbrev Index := R.Q × ℝ × Addrˣ

def reader (a : R.Index) : Reader K := ((a.1.1.map j).translate a.2.2).scale a.2.1 a.2.1

def gen (a : R.Index) : R.Ω.Sub Unit := R.e.value R.v (R.reader a).atPoint

def field : SubField R.Ω := R.emb.range.adjoin R.gen

omit [IsRich M] in
theorem hasValue (a) : R.e.HasValue R.v (R.reader a).atPoint (R.gen a) := Presents.hasValue R.presents R.under _

theorem isRational (q : R.Q) : (q.1.map j).scaled.IsRational W ρ j :=
  R.lines.isRational fun z => Reader.map_eq_self (R.in_marks q q.2) fun _ => R.fixed z

omit [IsRich M] in
theorem reader_atPoint_toLam (a y) : (R.reader a).atPoint (CMPoint.toLam y) = (a.1.1.map j).scaled.cm y a.2 :=
  y.inductionOn fun y => show (R.reader a).coord y.1.1⁻¹ y.2.pt = ((a.1.1.map j).scale a.2.1 a.2.1).coord (y.1.1⁻¹ * a.2.2) y.2.pt by
    rw [Reader.coord_mul, Reader.translate_scale, reader]

theorem exists_act : ∃ τ : PAction W.pairs R.field, (∀ {ι : Type} [Finite ι] (φ) (X : M.Sub ι), τ φ (R.emb X) = R.emb (ρ φ.1.1 X)) ∧
    ∀ φ a, τ φ (R.gen a) = R.gen (a.1, Scaled.move φ.1 a.2) :=
  Scaled.exists_action_of_values R.under R.isRational (Lam.isGeneric R.lam) R.reader_atPoint_toLam R.hasValue

def act : PAction W.pairs R.field := R.exists_act.choose

@[simp] theorem act_emb (φ) (X : M.Sub ι) : R.act φ (R.emb X) = R.emb (ρ φ.1.1 X) := R.exists_act.choose_spec.1 φ X
@[simp] theorem act_gen (φ a) : R.act φ (R.gen a) = R.gen (a.1, Scaled.move φ.1 a.2) := R.exists_act.choose_spec.2 φ a

end GenericPointFieldData
end SteinbergRankThree
