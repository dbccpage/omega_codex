import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.OperatorField
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Realisation.Main
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.TateCurve.RationalUniformisation
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.Lemmas
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LeadingTerm.StandardTwistTori
namespace SteinbergRankThree.Isogeny
open GaussianFoundations GaussianFoundations.Laurent Maass

theorem givesCopies {K : Lin} [Tensor K] [Complete K] [IsRich K] (z : ∀ (n : ℕ) (v : K.M), n ≠ 0 → n • v = 0 → v = 0)
    (h : HardSubspace₂.Separating (⊤ : Class K)) {τ} {t : ℚ} (e : parameter τ = t) : GivesCopies K t := fun ι _ _ _ => by
  have c : HasCompl K := fun _ _ => ⟨exists_isCompl_of_richOperatorField IsRich.out⟩
  obtain ⟨L, _, _, _, _, d, F, v, k⟩ := Limit.exists_sheaf h z c (fun f => bif f then .I else τ) (.inr : Bool ↪ ι ⊕ Bool)
  obtain ⟨M, _, _, _, -, d', u, a⟩ := F.exists_copies rfl v k
  refine ⟨M, _, d.trans d', _, _, _, ?_, a.subfamily (.inl : ι ↪ ι ⊕ Bool)⟩
  rw [← map_natCast scalar, ← map_intCast scalar, ← map_mul, Bool.cond_false, e]; exact congrArg _ (mod_cast t.mul_den_eq_num)

theorem exists_origin [Datum] [Tate] : ∃ O : Origin, Nonempty (Over (Neutral : Class O.L) Tate.t) :=
  exists_origin_over fun _ _ _ _ z h => givesCopies z h Tate.parameter_eq

theorem exists_twist [Datum] [Tate] : ∃ O : Origin, ∀ {S : O.Stretch} {𝒱} (𝔊 : Ground S 𝒱), ∃ τ : Bundles.Twist 𝔊.K, τ.Regular ∧ τ.Exact ∧ τ.Leading := by
  obtain ⟨O, ⟨W⟩⟩ := exists_origin
  refine ⟨O, fun 𝔊 => ?_⟩
  obtain ⟨D, h⟩ := (W.nonempty_ground 𝔊).some.exists_standard fun _ => divisible_groundConstants
  exact ⟨_, D.regular, D.exact, h.leading⟩
