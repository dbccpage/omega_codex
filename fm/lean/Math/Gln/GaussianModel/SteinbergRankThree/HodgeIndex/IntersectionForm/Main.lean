import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.IntersectionForm.SerreHodge
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Powers.TermVolumes
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.Powers
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.CompletedSpan

namespace SteinbergRankThree.Hodge
open GaussianFoundations Maass Fixed Family

theorem Variety.nonempty_classes {Ω : Lin} [Tensor Ω] [Complete Ω] (V : Variety Ω) : Nonempty (Classes V.toPolarised) := by
  classical
  let M : Submonoid (Sys Ω) := ⟨⟨{X | V.Finite X}, .mul⟩, .one⟩
  have r (X : M) := rational_up (V := V) X.2
  let I : Pairing M := ⟨fun X Y => V.powers.inter (up X.1) (up Y.1), fun X Y => inter_comm (r X) (r Y),
    fun X Y Z => by rw [M.coe_mul, map_mul, inter_mul (r X) (r Y) (r Z)], fun X Y => by simpa only [inter_self (r _)] using vol_mul_vol_le (r X) (r Y)⟩
  have n (X Y) : 0 ≤ I.app X Y := inter_nonneg (r X) (r Y)
  have s (X) : I.app X X = V.powers.vol (up X.1) := inter_self (r X)
  obtain ⟨H, _, v, w, h, p⟩ := V.exists_big
  replace w := Polarised.Finite.of_width w
  obtain ⟨E, _, _, _, _, f, e, d, t, p, a⟩ := I.exists_space (H := ⟨H, w⟩) (by rwa [s, (pure_up_of w h).2]) n
  obtain ⟨c, yes, no⟩ : ∃ c : Sys Ω → E, (∀ X (x : V.Finite X), c X = f ⟨X, x⟩) ∧ ∀ X, ¬V.Finite X → c X = 0 :=
    ⟨fun X => if x : V.Finite X then f ⟨X, x⟩ else 0, by simp +contextual⟩
  refine ⟨⟨E, c, no _, fun {X Y} x y => ?_, fun x => ?_, d.mono (Submodule.span_mono ?_), ⟨H, t, p, yes H w ▸ a⟩, fun X Y => ?_⟩⟩
  · have : form (c (X * Y)) = form (c X + c Y) := ContinuousLinearMap.ext_on d <| by
      rintro _ ⟨Z, rfl⟩
      change _ ⬝ _ = _ ⬝ _
      simp only [add_dot, yes _ x, yes _ y, yes _ (x.mul y), e, I.comm _ Z]
      exact I.mul Z ⟨X, x⟩ ⟨Y, y⟩
    exact sub_eq_zero.1 (eq_zero_of_dot fun c => by rw [sub_dot, dot, dot, this, sub_self])
  · rw [yes _ x, e, s]; exact hasVolume_up x
  · rintro _ ⟨X, rfl⟩; exact ⟨X, yes X X.2⟩
  · by_cases x : V.Finite X <;> by_cases y : V.Finite Y <;> simp [yes, no, x, y, e, n]

end SteinbergRankThree.Hodge
