import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.Line
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Independence

namespace RankTwoForms.Points.Far
open GaussianFoundations Maass Planes RankTwoForms.Integers.Orbits

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [Countable F.I] {Q : Width τ} {S : Set Site}

theorem IsLimit.nonempty_twice {Φ : Frame W Q} {𝒜 : Ordinary (F.width Q) F.Integral F.K} (h : F.IsLimit (fun _ => Φ) 𝒜) (c : S.Countable)
    (o : Disjoint 𝒜.sites S) : Nonempty (𝒜.Twice S) :=
  have ⟨_, 𝒜', ℬ, d, _, s, w, _⟩ := h.exists_copy c
  ⟨𝒜', ℬ, w.1, w.2, d, by simp [s, o, (Set.disjoint_union_left.1 d).2.symm]⟩

end RankTwoForms.Points.Far
