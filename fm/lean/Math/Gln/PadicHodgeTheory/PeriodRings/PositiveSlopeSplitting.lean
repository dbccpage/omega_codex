import Gln.PadicHodgeTheory.PeriodRings.ApproximateCoboundaries
import Gln.PadicHodgeTheory.PeriodRings.TopologicalGenerators
import Gln.PadicHodgeTheory.PeriodRings.KummerCocycle
import Gln.PadicHodgeTheory.PeriodRings.AlmostPurityCohomology

open WittVector NNReal Filter Topology Matrix
noncomputable section
namespace PeriodRingTheory

variable {p : ℕ} [Fact p.Prime] {O K : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]
  [CharP (IsLocalRing.ResidueField O) p] [PerfectField (IsLocalRing.ResidueField O)]

local notation "R" => AlgClosureIntegers O K
local notation "C" => CompletedAlgebraicClosure O K
local notation "B" => BB p (AlgClosureIntegers O K) (CompletedAlgebraicClosure O K)

theorem Eig.sub {h : ℕ} {a : ℤ} {x y : B} (hx : Eig h a x) (hy : Eig h a y) : Eig h a (x - y) := by
  rw [Eig, iterate_map_sub, hx, hy, mul_sub]

theorem fr_iterate_smul (n : ℕ) (g : GalK K) (x : B) : fr^[n] (g • x) = g • fr^[n] x :=
  (Function.Commute.iterate_left (f := fr) (g := (g • ·)) (fr_smul g) n) x

theorem teichmullerLog_one : lg p R C 1 = 0 := by
  simpa using teichmullerLog_mul (p := p) (η := (1 : PreTilt R p)) (η' := 1) («C» := C)
    (by simp [sharp_zero]) (by simp [sharp_zero])

theorem exists_split_of_lt {J : Subgroup (GalK K)} {h a : ℕ} (hh : 0 < h) {c : GalK K → B}
    (he : ∀ g ∈ J, fr^[h] (c g) = p ^ a * c g)
    (hx : ∀ j < h, ∃ x : DeRhamPeriodRingPlus₂ p R, ∀ g ∈ J, jB p R C (fr^[j] (c g)) = deRhamPlusAction p R g x - x) (j : ℕ) :
    ∃ x : DeRhamPeriodRingPlus₂ p R, ∀ g ∈ J, jB p R C (fr^[j] (c g)) = deRhamPlusAction p R g x - x := by
  induction j using Nat.strong_induction_on with | h j ih =>
  obtain hj | hj := lt_or_ge j h
  · exact hx j hj
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  obtain ⟨x, hx⟩ := ih j (by omega)
  refine ⟨p ^ a * x, fun g hg => ?_⟩
  rw [Function.iterate_add_apply, he g hg, fr_iterate_p_mul, map_mul, hx g hg]
  simp [mul_sub]

variable {U : Subgroup (GalK K)} {ϖ : PreTilt (AlgClosureIntegers O K) p}
  {E : Polynomial (Ainf p (AlgClosureIntegers O K))} (hK : IsKummer U ϖ E)
  (hμ : ∀ g ∈ U, ∀ ζ : CompletedAlgebraicClosure O K, ζ ^ p ^ 2 = 1 → g • ζ = ζ) {h : ℕ} (hh : 0 < h) {a : ℤ} (ha : 0 < a)

local notation "H" => Hin O U
local notation "H∞" => KummerTowerSubgroup U ϖ

include hK hμ hh ha

theorem ext_of_zero (c : GalK K → B) (hc : ContinuousOn c (H : Subgroup (GalK K)))
    (hm : ∀ g ∈ H, ∀ g' ∈ H, c (g * g') = c g + g • c g') (he : ∀ g ∈ H, Eig h a (c g))
    (hx : ∀ j, ∃ x : DeRhamPeriodRingPlus₂ p R, ∀ g ∈ H, jB p R C (fr^[j] (c g)) = deRhamPlusAction p R g x - x)
    (h₀ : ∀ g ∈ H∞, c g = 0) : ∃ y α : B, Eig h a y ∧ α ∈ K0 p O K ∧ Eig h (a - h) α ∧
      ∀ g ∈ H, c g = g • y - y + α * lg p R C (kummerCocycle₄ ϖ g) := by
  obtain ⟨τ, hτ, hη⟩ := hK.exists_tau
  obtain ⟨y, α, hy, hα, hα', hfix, e⟩ := exists_splitting_of_coboundary_near hK hh ha hτ hη (he τ hτ) fun ε hε =>
    exists_coboundary_near hK hh c hτ hη he (fun j => (hx j).imp fun x hx =>
      ⟨fun g hg => sub_eq_zero.1 ((hx g hg.1).symm.trans (by
        rw [h₀ g hg, iterate_map_zero, map_zero])), hx⟩) hε
  refine ⟨y, α, hy, hα, hα', fun g hg => sub_eq_zero.1 (eq_zero_of_tau hK hμ
    (fun g => c g - (g • y - y + α * lg p R C (kummerCocycle₄ ϖ g))) ?_ (fun g hg g' hg' => ?_)
    hτ hη (fun g hg => ?_) (sub_eq_zero.2 e) g hg)⟩
  · exact hc.sub (((continuous_galois_smul_tiltCompletion y).sub continuous_const).continuousOn.add
      (continuousOn_const.mul ((continuousOn_log_kummerCocycle hK.ne_zero').mono fun g hg => hK.fixed g hg.1)))
  · rw [hm g hg g' hg', log_kummerCocycle_mul hK.ne_zero' (hK.fixed g hg.1) (hK.fixed g' hg'.1), smul_sub,
      smul_add, smul_sub, smul_mul', smul_K0 hg.2 hα, mul_smul]
    ring
  · have h1 : kummerCocycle₄ ϖ g = 1 :=
      mul_right_cancel₀ hK.ne_zero' (by rw [← smul_eq_kummerCocycle_mul, one_mul]; exact hg.2)
    rw [h1, teichmullerLog_one, hfix g hg, h₀ g hg]
    ring

theorem ext (c : GalK K → B) (hc : ContinuousOn c (H : Subgroup (GalK K)))
    (hm : ∀ g ∈ H, ∀ g' ∈ H, c (g * g') = c g + g • c g') (he : ∀ g ∈ H, Eig h a (c g))
    (hx : ∀ j < h, ∃ x : DeRhamPeriodRingPlus₂ p R, ∀ g ∈ H, jB p R C (fr^[j] (c g)) = deRhamPlusAction p R g x - x) :
    ∃ y α : B, Eig h a y ∧ α ∈ K0 p O K ∧ Eig h (a - h) α ∧
      ∀ g ∈ H, c g = g • y - y + α * lg p R C (kummerCocycle₄ ϖ g) := by
  obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le ha.le
  have heig {x : B} : Eig h a x ↔ fr^[h] x = p ^ a * x := by simp [Eig]
  obtain ⟨z, hz, h₀⟩ := hK.h1_eig hh ha c (hc.mono fun _ hg => hg.1)
    (fun g hg g' hg' => hm g hg.1 g' hg'.1) fun g hg => he g hg.1
  obtain ⟨y, α, hy, hα, hα', e⟩ := ext_of_zero hK hμ hh ha (fun g => c g - (g • z - z))
    (hc.sub ((continuous_galois_smul_tiltCompletion z).sub continuous_const).continuousOn)
    (fun g hg g' hg' => by
      rw [hm g hg g' hg', smul_sub, smul_sub, mul_smul]
      ring)
    (fun g hg => (he g hg).sub (Eig.sub
      (heig.2 (by rw [fr_iterate_smul, heig.1 hz, smul_p_pow_mul])) hz))
    (fun j => by
      obtain ⟨x, hx⟩ := exists_split_of_lt hh (fun g hg => heig.1 (he g hg)) hx j
      refine ⟨x - jB p R C (fr^[j] z), fun g hg => ?_⟩
      rw [iterate_map_sub, iterate_map_sub, fr_iterate_smul, map_sub, map_sub, map_sub, hx g hg,
        toDeRham_smul₂]
      ring)
    fun g hg => sub_eq_zero.2 (h₀ g hg)
  refine ⟨z + y, α, heig.2 ?_, hα, hα', fun g hg => ?_⟩
  · rw [iterate_map_add, heig.1 hz, heig.1 hy, mul_add]
  · rw [smul_add]
    linear_combination e g hg

end PeriodRingTheory
