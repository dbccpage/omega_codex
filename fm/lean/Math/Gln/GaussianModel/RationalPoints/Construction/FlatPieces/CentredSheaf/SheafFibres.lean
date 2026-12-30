import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.CentredSheaf.Sheaf
import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.CentredSheaf.Signs
import Gln.GaussianModel.RationalPoints.Construction.FlatPieces.CentredSheaf.FiniteDegrees

noncomputable section
namespace GaussianFoundations.Points.Construction.GaussianMixingBounds
open Finset Lin.Sub Recording Filter Fam SlopeInstability Plane
open GaussianFoundations.Flag hiding Chain
variable (k : Type) [Field k] [Ground k] [Uncountable k] [CharZero k] {L : Lin} [World L] [Module k L.M] [Scalars k L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z}
  [c.Spectral] [c.Equipped k] {C : ℝ} {n N : ℕ} {b : WeightedConfiguration.Bond c.spectrum} {e : c.spectrum.N} (T : Tuned e b) (s : Setup b C n N) (ρ : Rec N s.h.R)

namespace Setup

def fibreAt (p : s.Pt k) (Y : s.Graded k ρ) : (s.fibre (s.lines p)).Member ρ := induce _ _ (Y.1.fibre p)

theorem val_fibreAt (Y) : ∀ᶠ p in general _, (s.fibreAt k ρ p Y).1 = Y.1.fibre p := by
  filter_upwards [Fam.le_iff.1 Y.le, Fam.le_iff.1 ((le_inf le_rfl (Layout.lower_le_upper ..)).trans Y.ge), s.fibre_upper k ρ, s.fibre_lower k ρ] with p a b u l
  rw [fibreAt, val_induce, ← u, ← l, inf_eq_left.2 a, sup_eq_left.2 (inf_le_left.trans b)]

theorem fibres : Fibres (general _) (s.fibreAt k ρ) where
  top := by filter_upwards [s.val_fibreAt k ρ ⊤, s.fibre_upper k ρ] with _ a b using Between.ext (a.trans b)
  inf X Y := by
    filter_upwards [s.val_fibreAt k ρ X, s.val_fibreAt k ρ Y, s.val_fibreAt k ρ (X ⊓ Y), fibre_inf X.1 Y.1] with _ a b e f
    ext1; simp only [Between.val_inf, a, b, e, f]
  rk_eq X := by
    filter_upwards [s.val_fibreAt k ρ X, s.fibre_lower k ρ, fibre_rk X.1, fibre_rk ((s.layout k).lower ρ)] with _ a b e f
    rw [Fibre.rk_eq, a, ← b, e, f, rk_eq]

theorem fibreAt_F₁ : ∀ᶠ p in general _, ∀ t, (s.fibre (s.lines p)).F₁ ρ t = s.fibreAt k ρ p (s.F₁ k ρ t) := by
  filter_upwards [s.fibre_F₁ k ρ, eventually_steps (s.isFinite_F₁ k ρ) (s.val_fibreAt k ρ)] with _ a b t using Between.ext ((b t).trans (a t)).symm

def signs : Recording.Action (s.Graded k ρ) (Equiv.Perm (Fin s.h.R) → ZMod 2) :=
  (famSigns s.ι s.h.partition (s.Pt k)).between
    (fun t => Fam.eq_iff.2 <| (fibre_famSigns ..).mp <| (s.fibre_lower k ρ).mono fun p a b => by rw [b, a, Layout.lower, Fibre.sup_eq_mix, signs_mix])
    fun t => Fam.eq_iff.2 <| (fibre_famSigns ..).mp <| (s.fibre_upper k ρ).mono fun p a b => by rw [b, a, Layout.upper, Fibre.sup_eq_mix, signs_mix]

end Setup

namespace Tuned
variable [c.spectrum.Growth]

abbrev bare : Member e (Bool × Fin s.h.R) (s.Graded k ρ) := (T.sheaf k s ρ).member _ (T.sheaf k s ρ).finite_split 0

theorem val_coarse (π) : ((T.bare k s ρ).summands.coarse Subtype.val π).1 =
    (({π} ∩ ρ.fits).sup fun π => (s.layout k).word π ρ.left ⊓ (s.layout k).H π) ⊔ (s.layout k).lower ρ := by
  change (Finset.sup {a : ρ.fits | a.1 = π} (T.sheaf k s ρ).H).1 = _
  by_cases f : π ∈ ρ.fits
  · rw [show ({a : ρ.fits | a.1 = π} : Finset _) = {⟨π, f⟩} by ext; simp [Subtype.ext_iff], sup_singleton, Sheaf.val_H, singleton_inter_of_mem f, sup_singleton]
    exact congrArg (· ⊔ _) ((s.regular_part k ρ π).trans (ite_eq_left f))
  · rw [filter_false_of_mem fun (a : ρ.fits) _ (e : a.1 = π) => f (e ▸ a.2)]; simp [f, Layout.lower_le_upper]

theorem realises : Realises s (general _) s.lines ρ (T.bare k s ρ) (s.F₁ k ρ) (s.fibreAt k ρ) T.bound where
  fibres := s.fibres k ρ
  finite := s.isFinite_F₁ k ρ
  mem := s.allFin_F₁ (T.sheaf k s ρ).fin_hi
  fibre_F₁ := s.fibreAt_F₁ k ρ
  summands := by
    refine ⟨Subtype.val, eventually_all.2 fun π => ?_, T.entry_γ k s ρ⟩
    have w π : ∀ᶠ p in general _, ((s.layout k).word π ρ.left ⊓ (s.layout k).H π).fibre p = (s.fibre (s.lines p)).word π ρ.left ⊓ (s.fibre (s.lines p)).H π :=
      (fibre_inf ..).mp (((s.fibre_word k π ρ.left).and (s.fibre_H k π)).mono fun _ a b => by rw [b, a.1, a.2])
    refine (s.val_fibreAt k ρ ((T.bare k s ρ).summands.coarse Subtype.val π)).mp ?_
    rw [val_coarse]
    refine (fibre_sup ..).mp (((fibre_finsetSup_eq ({π} ∩ ρ.fits) w).and (s.fibre_lower k ρ)).mono fun p a b e => Between.ext (.trans ?_ (e.trans b).symm))
    rw [a.1, a.2, ← Fibre.val_sup_summands, sup_singleton]
  signs t := by
    have q : s.h.partition.In (s.vars (active ρ)).Coef := fun π => s.coef_of_on _ (s.const_H π) (s.on_H π)
    have fin t X (h : (T.bare k s ρ).V.Fin X) : (T.bare k s ρ).V.Fin (s.signs k ρ t X) :=
      allFin_famSigns t q h ((s.signs k ρ t X).le.trans (T.sheaf k s ρ).fin_hi.le_ambient_pow)
    refine ⟨s.signs k ρ t, Recording.Action.isEmb .., fun X => ⟨s.signs k ρ (-t) X, by simp [← Recording.Action.add]⟩,
      fun X => ⟨fun h => by simpa only [← Recording.Action.add, neg_add_cancel, Recording.Action.zero] using fin (-t) _ h, fin t X⟩, fun X h => ?_, fun X => ?_⟩
    · exact congrArg₂ (· - · • _) (congrArg (· - _) (bothForms_famSigns t q h)) (Recording.Action.rk_eq ..)
    · filter_upwards [s.val_fibreAt k ρ X, s.val_fibreAt k ρ (s.signs k ρ t X), fibre_famSigns s.h.partition t _ X.1] with p a b e
      exact Between.ext ((congrArg (Recording.signs s.ι s.h.partition t) a).trans (b.trans e).symm)
  size σ ξ h := (T.size_le k s ρ σ ξ h).trans_eq <| by
    refine congrArg (_ * · * _) (.trans (sum_congr rfl fun a _ => ?_) (T.sheaf k s ρ).H.sum_rk)
    rw [← (T.sheaf k s ρ).rk_H, max_eq_left (rk_nonneg _)]

end Tuned
end GaussianFoundations.Points.Construction.GaussianMixingBounds
