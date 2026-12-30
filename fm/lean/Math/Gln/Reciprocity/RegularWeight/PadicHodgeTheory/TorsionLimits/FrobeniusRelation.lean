import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TorsionLimits.AdmissibleLattices
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.Statements
open scoped Matrix
open PadicHodge BreuilKisin BreuilKisin.LimitsOfData FramedDeformation.CrystallineBox.AdmissibleRankRepresentation EichlerShimuraIwahori.AdmissibleLatticeOperators EichlerShimuraIwahori.LatticeLevelStep EichlerShimuraIwahori.AdmissibleLatticeLimit
set_option linter.unusedVariables false
namespace EichlerShimuraIwahori

theorem torsionLimitKeepsRelation_of_fixPhi_span_max (p : ℕ) [Fact p.Prime] (h1 : FixPhi p) (h2 : Span p) (h3 : Max p) : TorsionLimitKeepsRelation p := by
  intro N h f E H ρ A hH hRD hq
  obtain ⟨K, hK, rfl⟩ := BreuilKisin.GaloisInvariantsOfPeriods.ex_K hH
  have ne : ∀ m, Nonempty (LevelE K.fixingSubgroup ρ f E A h m) := fun m => by
    obtain ⟨n, σ, T, G, U, ad, kz, e1, e2, u⟩ := hq m
    exact ⟨⟨n, σ, T, G, U, ad, kilZ_iff_integralKilledMatrix.1 kz, e1, e2, u⟩⟩
  have st : ∀ k (a : LevelE K.fixingSubgroup ρ f E A h k), _ := fun k a =>
    exists_intertwiner_congr_mod_pow (FramedDeformation.CrystallineBox.subLat_holds p) (FramedDeformation.CrystallineBox.admissibleLatticeSum_holds p) a (ne (k + 1)).some
  choose nx T t1 t2 g1 using st
  let sq : ∀ k, LevelE K.fixingSubgroup ρ f E A h k := fun k => Nat.rec (ne 0).some nx k
  obtain ⟨d, P, Q, hP, hPQ, hK'⟩ := limE (iv' p) (ub' p) K h (fun g => (ρ g).val) 1 A f E
    (fun k => (sq k).rk) (fun k => (sq k).rep) (fun k => (sq k).Tm) (fun k => (sq k).Um)
    (fun k => (sq k).Gm) (fun k => T k (sq k)) (fun k => (sq k).adm) (fun k => (sq k).integralKilledMatrix₂)
    (fun k g hg => t1 k _ g hg) (fun k => t2 k _) (fun k => g1 k _) (fun k => (sq k).eqv)
    (fun k => by
      have := matrix_dvd_neg (sq k).uni
      rwa [neg_sub] at this) (fun k => (sq k).ops)
  exact (h3 N K.fixingSubgroup ρ f E A hH hRD).2 d h 0 P Q hP
    (by simpa [Matrix.map_one] using hPQ) hK'

end EichlerShimuraIwahori
