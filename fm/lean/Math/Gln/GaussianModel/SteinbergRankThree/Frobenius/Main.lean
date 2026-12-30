import Gln.GaussianModel.SteinbergRankThree.Frobenius.HeckePolynomialRoot
import Gln.GaussianModel.SteinbergRankThree.Frobenius.Cover.Main

namespace SteinbergRankThree.Frobenius
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Filter

variable [Datum] {L K : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] [Tensor K] [Complete K] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z}
  {W : Weil Z} {σ : Galois.Action Z K} {𝓕 : Functions W σ} {𝒞 : 𝓕.Classes} {f : SteinbergForm} {l : Filter (Prime W)}

theorem Algebraic.congruence (A : Algebraic 𝒞 f) {div} (a : Constants.Arithmetic N (W.artin embE) div) (h : HasReductions 𝒞 l) (all : Exhausts N div l) :
    Congruence f.α :=
  ⟨L, ‹_›, ‹_›, ‹_›, ‹_›, Θ, div, a.hasNumberFields, a.nonempty_code, congruenceIn a all A.pos A.τ fun _ p =>
    (A.eventually_near h all.large (Prime.tendsto_v all.large) p).mono fun x k z e => (Subtype.ext e : z = x.frob) ▸ k⟩

end SteinbergRankThree.Frobenius
