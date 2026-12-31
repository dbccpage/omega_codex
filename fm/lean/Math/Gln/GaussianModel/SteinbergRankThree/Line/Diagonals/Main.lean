import Gln.GaussianModel.SteinbergRankThree.Line.Diagonals.PolynomialMultiplication
import Gln.GaussianModel.SteinbergRankThree.Line.Diagonals.Crossings
import Gln.GaussianModel.SteinbergRankThree.Line.Defs
import Gln.GaussianModel.MaassForms.Descent.Defs
import Gln.GaussianModel.MaassForms.Descent.Separation.Main

namespace SteinbergRankThree.Line
open GaussianFoundations Maass Maass.Line.Diagonals SteinbergRankThree.Line.Embedding Descent Diagonals
variable {K : Type} [Field K] [NumberField K] {v : Ideles.Place K} {σ : Scale} {m : σ → ℤ} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E] (F : Embedding v E)
  {k : Lin} [Tensor k] [Complete k] [IsRich k] (𝒜 : Adic σ E k) (h : IsLevel v σ m)

theorem multiplies_line : Maass.Line.Multiplies (line F 𝒜 h) := multiplies h (affineLine_spec F 𝒜 h).2.2.2

instance : Lines := ⟨fun F _ _ _ _ 𝒜 _ h => ⟨_, isLine_line F 𝒜 h, isFull_line F 𝒜 h⟩⟩

theorem isSpecial_affineLine (x) : IsSpecial (affineLine F 𝒜 h) x := special_of_shared (F.exists_stabilizer x) fun _ => sharedCrossings h (affineLine_spec F 𝒜 h).2.2.2

variable {F 𝒜} {C : Curve k (Shift v) (Away v)}

theorem IsLine.lift_mem (l : IsLine F 𝒜 m C) {T} (h : T ∈ C.frames) : F.lift T ∈ (affineLine F 𝒜 l.level).frames := l.full_frames.le (mem_full h)

theorem IsLine.multiplies (l : IsLine F 𝒜 m C) (f : C.IsFull) : Maass.Line.Multiplies C :=
  Diagonals.multiplies l.level fun T a => (l.frames_eq f).ge ((affineLine_spec F 𝒜 l.level).2.2.2 T a)

theorem IsLine.exists_special (l : IsLine F 𝒜 m C) :
    ∃ C' : Curve k F.Affine (Away v), C'.IsFull ∧ (∀ T ∈ C.frames, F.lift T ∈ C'.frames) ∧ IsSpecial C' 0 :=
  ⟨_, isFull_affineLine F 𝒜 l.level, fun _ => l.lift_mem, isSpecial_affineLine F 𝒜 _ 0⟩

end SteinbergRankThree.Line
