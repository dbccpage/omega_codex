import Gln.GaussianModel.Foundations.Moduli.Primes
import Gln.GaussianModel.Foundations.Moduli.Tangent
import Gln.GaussianModel.Foundations.Moduli.Regular.Main
import Gln.GaussianModel.Foundations.Moduli.Regular.Flat
import Gln.GaussianModel.Foundations.Moduli.Germ.Main
import Gln.GaussianModel.Foundations.Moduli.Crossings.Main
import Gln.GaussianModel.Foundations.Moduli.Invariant.Main
import Gln.GaussianModel.Foundations.Moduli.Subcurve.Main
import Gln.GaussianModel.Foundations.Moduli.Integers.Main
import Gln.GaussianModel.Foundations.Moduli.Matrices.Main
import Gln.GaussianModel.Foundations.Moduli.Height.Main
import Gln.GaussianModel.Foundations.Moduli.PrimeMultiplicityOne.Main
import Gln.GaussianModel.Foundations.Moduli.HeightUniqueness.Main
import Gln.GaussianModel.Foundations.Moduli.Integers.Enlargement
import Gln.GaussianModel.Foundations.Motives.Crossings.LocalBounds
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Main

namespace GaussianFoundations.Moduli.SmoothCurve
open Galois (PartialFieldEmb)
variable {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L)

theorem exists_moduli_curve : ∃ c₀ : SmoothCurve L, c₀.field = c.moduli ∧ c₀.moduli = c₀.field ∧ c.Covers c₀ ∧ ∀ p, c₀.HasChar p → c.HasChar p := by
  obtain ⟨B, ξ, m, b, n⟩ := HasSubbundlesInSubfields.out c c.flowing_moduli
  obtain ⟨c₀, l, covers, ⟨q, p, same⟩, char⟩ := HasSubcurves.out c c.flowing_moduli m b n
  have e := same.moduli_eq p covers.consts
  have e' := l.antisymm (e ▸ c₀.moduli_le)
  exact ⟨c₀, e', e.trans e'.symm, covers, char⟩

theorem theorem5 : CurveModuliStructure c where
  generic := (Tripod.Moved.embed _).hasTangent
  unique := c.existsUnique_moduli
  consts_lt h := h.flowing_of_regularity.consts_le.lt_of_not_ge fun l => let ⟨_, _, _, _, m, n⟩ := h.flowing_of_regularity.moves; n (c.tr_const (l m))
  flow ξ _ h := h.flow ξ
  rich := c.rich
  finite h := Finiteness.out c h.flowing_of_regularity
  integers Θ e h := h.integers Θ e

section
variable {L' : Lin} [World L'] [Sheaves L'] [Places L'] (c' : SmoothCurve L')

theorem shared : {p | c.HasChar p ∧ c'.HasChar p}.Infinite := by
  obtain ⟨d, -, own, -, char⟩ := c.exists_moduli_curve
  obtain ⟨d', -, own', -, char'⟩ := c'.exists_moduli_curve
  exact ((Counted.out d (d.rigid own)).infinite (Counted.out d' (d'.rigid own'))).mono fun p => .imp (char p) (char' p)

theorem same_moduli {M M'} (e : PartialFieldEmb c.consts L') (h : c.IsModuli M) (h' : c'.IsModuli M') (onto : e.range = c'.consts) :
    ∃ τ : PartialFieldEmb M L', Extends τ e ∧ Commutes c c' τ ∧ τ.range = M' := by
  obtain ⟨τ, ext, flow, -, eq, -⟩ := c.theorem92 c' M M' e h h' onto.le (c.shared c')
  refine ⟨τ, ext, flow, ((eq (.inl onto)).trans (sup_eq_right.2 (onto ▸ ?_))).symm⟩
  rintro _ _ _ ⟨X, m, rfl⟩
  exact ⟨X, c.isModuli_iff.1 h ▸ c.consts_le_moduli m, ext m⟩

end

theorem theorem7 : CurveModuliLaws c := by
  obtain ⟨d, m, own, covers, char⟩ := c.exists_moduli_curve
  replace m := c.isModuli_iff.2 m
  refine ⟨⟨d, m, d.isModuli_iff.2 own.symm, covers, Counted.out d (d.rigid own), char⟩, c.shared, c.same_moduli, fun c' e onto => ?_⟩
  obtain ⟨d', m', -, covers', -⟩ := c'.exists_moduli_curve
  obtain ⟨τ, ext, comm, range⟩ := c.same_moduli c' e m (c'.isModuli_iff.2 m') onto
  have flow : Commutes d d' τ := fun _ _ X ξ x => by rw [covers.flow ξ x, comm ξ x, covers'.flow ξ (range.le ⟨X, x, rfl⟩)]
  exact ⟨d, d', τ, covers, covers', ext, flow, range, oneCurve d d' τ (e.restrict covers.consts.le) (fun _ _ _ x => ext (covers.consts.le x))
    (by rw [covers'.consts, ← onto]; ext; simp [PartialFieldEmb.range_apply, -consts_apply, covers.consts]) range flow⟩

theorem riemann (c : SmoothCurve L) : RiemannHypothesis :=
  let ⟨c₀, _, own, _⟩ := c.exists_moduli_curve
  Crossings.riemann_of_rigid (c₀.rigid own)

end GaussianFoundations.Moduli.SmoothCurve
