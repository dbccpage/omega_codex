import Mathlib
import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.CohomologyModPrimePower
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.RealPlaceTangentBound
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.TangentBound
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.Statements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.CrystallineLattices
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
section

open Polynomial

namespace FramedDeformation.UnipotentEllPowerOrder

theorem step_pow {S : Type} [CommRing S] {l : ℕ} (hl : l.Prime) (J : Ideal S) (hlJ : (l : S) ∈ J)
    (e : ℕ) (z : S) (hz : z ∈ J ^ (e + 1)) : (1 + z) ^ l - 1 ∈ J ^ (e + 2) := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hl (1 : S) z
  rw [hr, one_pow]
  have h1 : z ^ l ∈ J ^ (e + 2) := by
    have h2 : z ^ 2 ∈ J ^ (e + 2) := by
      have := Ideal.pow_mem_pow hz 2
      rw [← pow_mul] at this
      exact Ideal.pow_le_pow_right (by omega) this
    have e3 : z ^ l = z ^ 2 * z ^ (l - 2) := by rw [← pow_add]; congr 1; have := hl.two_le; omega
    rw [e3]; exact Ideal.mul_mem_right _ _ h2
  have h3 : (l : S) * 1 * z * r ∈ J ^ (e + 2) := by
    rw [mul_one]
    refine Ideal.mul_mem_right _ _ ?_
    rw [show e + 2 = (e + 1) + 1 by omega, pow_succ']
    exact Ideal.mul_mem_mul hlJ hz
  have e4 : 1 + z ^ l + (l : S) * 1 * z * r - 1 = z ^ l + (l : S) * 1 * z * r := by ring
  rw [e4]; exact Ideal.add_mem _ h1 h3

theorem iter {S : Type} [CommRing S] {l : ℕ} (hl : l.Prime) (J : Ideal S) (hlJ : (l : S) ∈ J)
    (x : S) (hx : x ∈ J) : ∀ e : ℕ, (1 + x) ^ (l ^ e) - 1 ∈ J ^ (e + 1)
  | 0 => by simpa using hx
  | e + 1 => by
    have h := step_pow hl J hlJ e _ (iter hl J hlJ x hx e)
    rw [add_sub_cancel, ← pow_mul, ← pow_succ] at h
    exact h

theorem unip {S : Type} [CommRing S] {l : ℕ} (hl : l.Prime) (K n : ℕ) (hK : (l : S) ^ K = 0)
    {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι S) (hM : M ^ n = 0) :
    (1 + M) ^ (l ^ (K + n)) = 1 := by
  let J : Ideal S[X] := Ideal.span {(C (l : S) : S[X])} ⊔ Ideal.span {X}
  have hlJ : ((l : ℕ) : S[X]) ∈ J := by
    rw [← map_natCast C]; exact Ideal.mem_sup_left (Ideal.subset_span rfl)
  have hX : (X : S[X]) ∈ J := Ideal.mem_sup_right (Ideal.subset_span rfl)
  have h1 := iter hl J hlJ X hX (K + n)
  have h2 : J ^ (K + n + 1) ≤ RingHom.ker (aeval M : S[X] →ₐ[S] Matrix ι ι S) := by
    refine (Ideal.pow_le_pow_right (by omega : K + n ≤ K + n + 1)).trans
      (Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le ?_ ?_))
    · rw [Ideal.span_singleton_pow, ← map_pow, hK, map_zero, Ideal.span_singleton_eq_bot.2 rfl]
      exact bot_le
    · rw [Ideal.span_singleton_pow, Ideal.span_le, Set.singleton_subset_iff]
      change aeval M (X ^ n) = 0
      rw [map_pow, aeval_X, hM]
  have h3 := h2 h1
  rw [RingHom.mem_ker] at h3
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_pow, map_add, map_one,
    aeval_X] at h3
  exact sub_eq_zero.1 h3

theorem krull {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (𝔭 : Ideal R)
    (h : 𝔭 ≠ ⊤) (r : R) (hr : ∀ K : ℕ, r ∈ 𝔭 ⊔ IsLocalRing.maximalIdeal R ^ K) : r ∈ 𝔭 := by
  haveI : Nontrivial (R ⧸ 𝔭) := Ideal.Quotient.nontrivial_iff.2 h
  haveI : IsLocalRing (R ⧸ 𝔭) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk 𝔭) Ideal.Quotient.mk_surjective
  have hm : (IsLocalRing.maximalIdeal R).map (Ideal.Quotient.mk 𝔭) ≤
      IsLocalRing.maximalIdeal (R ⧸ 𝔭) := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, hu⟩
    obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (R ⧸ 𝔭)ˣ).val
    have e : Ideal.Quotient.mk 𝔭 (x * v - 1) = 0 := by
      rw [map_sub, map_mul, ← hu, hv, Units.mul_inv, map_one, sub_self]
    have h1 : x * v - 1 ∈ IsLocalRing.maximalIdeal R :=
      IsLocalRing.le_maximalIdeal h (Ideal.Quotient.eq_zero_iff_mem.1 e)
    have h2 : x * v ∈ IsLocalRing.maximalIdeal R := Ideal.mul_mem_right _ _ hx
    exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top
      ((Ideal.eq_top_iff_one _).2 (by simpa using Ideal.sub_mem _ h2 h1))
  have key : Ideal.Quotient.mk 𝔭 r ∈ ⨅ K : ℕ, IsLocalRing.maximalIdeal (R ⧸ 𝔭) ^ K := by
    refine Ideal.mem_iInf.2 fun K => ?_
    have h1 := Ideal.mem_map_of_mem (Ideal.Quotient.mk 𝔭) (hr K)
    rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_pow] at h1
    exact Ideal.pow_right_mono hm K h1
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal _).ne_top,
    Ideal.mem_bot] at key
  exact Ideal.Quotient.eq_zero_iff_mem.1 key

end FramedDeformation.UnipotentEllPowerOrder
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace FramedDeformation.MatrixReductionEllPower
variable {l n : ℕ} [Fact l.Prime] {E : Cf l} {R : CompleteNoetherianLocalAlgebra E}

def md (I : Ideal R.R) (ρ : Rep n R.R) (g : G) : GL (Fin n) (R.R ⧸ I) :=
  Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) (ρ g)

theorem reductionModIdeal_val (I : Ideal R.R) (ρ : Rep n R.R) (g : G) :
    (md I ρ g).val = RingHom.mapMatrix (Ideal.Quotient.mk I) (ρ g).val := rfl

theorem isHom_reductionModIdeal {I : Ideal R.R} {ρ : Rep n R.R} {H : Subgroup G} (h : IsHom H ρ) : IsHom H (md I ρ) :=
  fun a ha b hb => by simp only [md, h a ha b hb, map_mul]

theorem reductionModIdeal_eq_one {I : Ideal R.R} {ρ : Rep n R.R} {g : G} (h : ∀ i j, ((ρ g).val - 1) i j ∈ I) :
    md I ρ g = 1 := by
  have e : RingHom.mapMatrix (Ideal.Quotient.mk I) ((ρ g).val - 1) = 0 := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact h i j
  refine Units.ext ?_
  rw [reductionModIdeal_val, Units.val_one, ← sub_add_cancel (ρ g).val 1, map_add, e, map_one, zero_add]

theorem sub_mem_of_reductionModIdeal_eq {I : Ideal R.R} {ρ : Rep n R.R} {g h : G} (e : md I ρ g = md I ρ h) (i j : Fin n) :
    (ρ g).val i j - (ρ h).val i j ∈ I := by
  have := congrArg (fun u : GL (Fin n) (R.R ⧸ I) => u.val i j) e
  simp only [reductionModIdeal_val, RingHom.mapMatrix_apply, Matrix.map_apply] at this
  exact Ideal.Quotient.eq.1 this

theorem hom_zpow {M : Type} [Group M] {H : Subgroup G} {f : G → M} (h : IsHom H f) {g : G}
    (hg : g ∈ H) (z : ℤ) : f (g ^ z) = f g ^ z := by
  cases z with
  | ofNat m => simpa using h.pow hg m
  | negSucc m =>
    rw [zpow_negSucc, zpow_negSucc, h.inv (H.pow_mem hg _), h.pow hg]

theorem l_mem (R : CompleteNoetherianLocalAlgebra E) : (l : R.R) ∈ maximalIdeal R.R := by
  have := R.lam (l : OE E) (by simpa using FramedDeformation.SmallMatrixNorm.norm_l_lt (l := l))
  simpa using this

theorem exists_finite_md_eq_one {H : Subgroup G} {ρ : Rep n R.R} (hc : Cont H (maximalIdeal R.R) ρ) {I : Ideal R.R}
    {K : ℕ} (hI : maximalIdeal R.R ^ K ≤ I) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ H, g ∈ Gal N → md I ρ g = 1 := by
  obtain ⟨U, hU, h⟩ := hc K
  obtain ⟨N, hN, hNU⟩ := LocalLiftingRing.nhds_Gal hU
  exact ⟨N, hN, fun g hg hgN => reductionModIdeal_eq_one fun i j => hI (h g (hNU hgN) hg i j)⟩

theorem md_pow_ell_pow_eq_one_of_unipotent {ρ : Rep n R.R} {I : Ideal R.R} {K : ℕ} (hI : maximalIdeal R.R ^ K ≤ I) {g : G}
    (hg : ∀ i j, (((ρ g).val - 1) ^ n) i j ∈ I) : md I ρ g ^ (l ^ (K + n)) = 1 := by
  have hK : ((l : ℕ) : R.R ⧸ I) ^ K = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact hI (Ideal.pow_mem_pow (l_mem R) K)
  have hM : ((md I ρ g).val - 1) ^ n = 0 := by
    rw [reductionModIdeal_val, ← map_one (RingHom.mapMatrix (Ideal.Quotient.mk I)), ← map_sub, ← map_pow]
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact hg i j
  have := FramedDeformation.UnipotentEllPowerOrder.unip (Fact.out : l.Prime) K n hK _ hM
  rw [add_sub_cancel] at this
  exact Units.ext (by rw [Units.val_pow_eq_pow_val, this, Units.val_one])

end FramedDeformation.MatrixReductionEllPower
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.InertiaDecompositionReduction
open FramedDeformation.MatrixReductionEllPower
variable {l n : ℕ} [Fact l.Prime] {E : Cf l} {R : CompleteNoetherianLocalAlgebra E} {k : Fld} {P : Ideal Zb} {ρ : Rep n R.R}
  {𝔭 : Ideal R.R}

theorem inertia_inf_gal_le_decomposition₂ : Ine P ⊓ Gal k ≤ AutomorphyLiftingStatement.loc k P := fun _ hg =>
  Subgroup.mem_inf.2 ⟨Ideal.inertia_le_stabilizer P (Subgroup.mem_inf.1 hg).1, (Subgroup.mem_inf.1 hg).2⟩

structure Hy (k : Fld) (P : Ideal Zb) (ρ : Rep n R.R) (𝔭 : Ideal R.R) : Prop where
  hom : IsHom (AutomorphyLiftingStatement.loc k P) ρ
  cont : Cont (AutomorphyLiftingStatement.loc k P) (maximalIdeal R.R) ρ
  uni : ∀ s ∈ Ine P ⊓ Gal k, ∀ i j, (((ρ s).val - 1) ^ n) i j ∈ 𝔭

def SupMaximalIdealPow (𝔭 : Ideal R.R) (K : ℕ) : Ideal R.R := 𝔭 ⊔ maximalIdeal R.R ^ K

theorem lp (h : Hy k P ρ 𝔭) (K : ℕ) {g : G} (hg : g ∈ Ine P ⊓ Gal k) :
    md (SupMaximalIdealPow 𝔭 K) ρ g ^ (l ^ (K + n)) = 1 :=
  md_pow_ell_pow_eq_one_of_unipotent le_sup_right fun i j => le_sup_left (a := 𝔭) (h.uni g hg i j)

theorem frob_loc (hP : P.IsMaximal) {φ : G} (hφ : IsFrob k P φ) : φ ∈ AutomorphyLiftingStatement.loc k P :=
  Subgroup.mem_inf.2 ⟨FramedDeformation.LocalCyclotomicFrobenius.frob_dec hP hφ, hφ.1⟩

theorem exists_reductionModIdeal_eq_tameGen_zpow (h : Hy k P ρ 𝔭) {τ : G} (hτ : TameGen l k P τ) (K : ℕ) {σ : G}
    (hσ : σ ∈ Ine P ⊓ Gal k) : ∃ z : ℤ, md (SupMaximalIdealPow 𝔭 K) ρ σ = md (SupMaximalIdealPow 𝔭 K) ρ (τ ^ z) := by
  obtain ⟨N, hN, hs⟩ := exists_finite_md_eq_one h.cont (I := SupMaximalIdealPow 𝔭 K) (le_sup_right (a := 𝔭))
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.1 (hτ.2 (GL (Fin n) (R.R ⧸ SupMaximalIdealPow 𝔭 K)) (md (SupMaximalIdealPow 𝔭 K) ρ)
    ((isHom_reductionModIdeal h.hom).mono inertia_inf_gal_le_decomposition₂) ⟨N, hN, fun g hg hgN => hs g (inertia_inf_gal_le_decomposition₂ hg) hgN⟩
    (fun g hg => ⟨K + n, lp h K hg⟩) σ hσ)
  exact ⟨z, by rw [hom_zpow (isHom_reductionModIdeal h.hom) (inertia_inf_gal_le_decomposition₂ hτ.1)]; exact hz.symm⟩

theorem reductionModIdeal_frob_mul_tameGen (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (h : Hy k P ρ 𝔭) {τ φ : G}
    (hτ : τ ∈ Ine P ⊓ Gal k) (hφ : IsFrob k P φ) (K : ℕ) :
    md (SupMaximalIdealPow 𝔭 K) ρ φ * md (SupMaximalIdealPow 𝔭 K) ρ τ =
      md (SupMaximalIdealPow 𝔭 K) ρ τ ^ Nat.card (𝓞 k ⧸ P.under (𝓞 k)) * md (SupMaximalIdealPow 𝔭 K) ρ φ := by
  haveI := hP
  obtain ⟨p, hp, hpP⟩ := CharactersWithLocalConditions.exists_prime_under P
  set q := Nat.card (𝓞 k ⧸ P.under (𝓞 k)) with hq
  have hφD : φ ∈ Dec P := FramedDeformation.LocalCyclotomicFrobenius.frob_dec hP hφ
  have hφH : φ ∈ AutomorphyLiftingStatement.loc k P := frob_loc hP hφ
  have hτI := (Subgroup.mem_inf.1 hτ).1
  have hτF := (Subgroup.mem_inf.1 hτ).2
  have hτH : τ ∈ AutomorphyLiftingStatement.loc k P := inertia_inf_gal_le_decomposition₂ hτ
  set x := φ * τ * φ⁻¹ * (τ ^ q)⁻¹ with hx
  have xI : x ∈ Ine P := mul_mem (LocalLiftingRing.B.conj_mem_inertia₅ hφD hτI) (inv_mem (pow_mem hτI _))
  have xF : x ∈ Gal k :=
    mul_mem (mul_mem (mul_mem hφ.1 hτF) (inv_mem hφ.1)) (inv_mem (pow_mem hτF _))
  have xIF : x ∈ Ine P ⊓ Gal k := Subgroup.mem_inf.2 ⟨xI, xF⟩
  have xH : x ∈ AutomorphyLiftingStatement.loc k P := inertia_inf_gal_le_decomposition₂ xIF
  have hf := isHom_reductionModIdeal (I := SupMaximalIdealPow 𝔭 K) h.hom
  obtain ⟨N, hN, hs⟩ := exists_finite_md_eq_one h.cont (I := SupMaximalIdealPow 𝔭 K) (le_sup_right (a := 𝔭))
  obtain ⟨j, hj⟩ := (LocalLiftingRing.tm p P N hp hP hpP hN).1 φ q hφD hφ.2 τ hτI
  have h1 : md (SupMaximalIdealPow 𝔭 K) ρ x ^ p ^ j = 1 := by
    rw [← hf.pow xH]; exact hs _ (pow_mem xH _) hj
  have h2 : md (SupMaximalIdealPow 𝔭 K) ρ x ^ l ^ (K + n) = 1 := lp h K xIF
  have hcop : Nat.Coprime (l ^ (K + n)) (p ^ j) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes Fact.out hp).2 fun e => hl (e ▸ hpP))
  have fx : md (SupMaximalIdealPow 𝔭 K) ρ x = 1 := by
    have := (pow_gcd_eq_one).2 ⟨h2, h1⟩
    rwa [Nat.Coprime.gcd_eq_one hcop, pow_one] at this
  have e : φ * τ = x * τ ^ q * φ := by rw [hx]; group
  calc md (SupMaximalIdealPow 𝔭 K) ρ φ * md (SupMaximalIdealPow 𝔭 K) ρ τ = md (SupMaximalIdealPow 𝔭 K) ρ (φ * τ) := (hf φ hφH τ hτH).symm
    _ = md (SupMaximalIdealPow 𝔭 K) ρ (x * τ ^ q * φ) := by rw [e]
    _ = md (SupMaximalIdealPow 𝔭 K) ρ x * md (SupMaximalIdealPow 𝔭 K) ρ (τ ^ q) * md (SupMaximalIdealPow 𝔭 K) ρ φ := by
        rw [hf _ (mul_mem xH (pow_mem hτH _)) _ hφH, hf _ xH _ (pow_mem hτH _)]
    _ = md (SupMaximalIdealPow 𝔭 K) ρ τ ^ q * md (SupMaximalIdealPow 𝔭 K) ρ φ := by rw [fx, one_mul, hf.pow hτH]

theorem exists_reductionModIdeal_eq_tameGen_zpow_mul_frob_pow (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal) (h : Hy k P ρ 𝔭) {τ φ : G}
    (hτ : TameGen l k P τ) (hφ : IsFrob k P φ) (K : ℕ) {g : G} (hg : g ∈ AutomorphyLiftingStatement.loc k P) :
    ∃ (z : ℤ) (a : ℕ), md (SupMaximalIdealPow 𝔭 K) ρ g = md (SupMaximalIdealPow 𝔭 K) ρ (τ ^ z * φ ^ a) := by
  obtain ⟨N, hN, hs⟩ := exists_finite_md_eq_one h.cont (I := SupMaximalIdealPow 𝔭 K) (le_sup_right (a := 𝔭))
  obtain ⟨a, σ, u, hσ, hu, huN, rfl⟩ := (LocalLiftingRing.unr k P φ hk hP hφ).1 N hN g hg
  obtain ⟨z, hz⟩ := exists_reductionModIdeal_eq_tameGen_zpow h hτ K hσ
  have hφH := frob_loc hP hφ
  have hf := isHom_reductionModIdeal (I := SupMaximalIdealPow 𝔭 K) h.hom
  have hτH : τ ∈ AutomorphyLiftingStatement.loc k P := inertia_inf_gal_le_decomposition₂ hτ.1
  refine ⟨z, a, ?_⟩
  rw [hf _ (mul_mem (inertia_inf_gal_le_decomposition₂ hσ) (pow_mem hφH a)) _ hu, hs u hu huN, mul_one,
    hf _ (inertia_inf_gal_le_decomposition₂ hσ) _ (pow_mem hφH a), hz, hf _ (zpow_mem hτH z) _ (pow_mem hφH a)]

theorem two_le_q (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal) :
    2 ≤ Nat.card (𝓞 k ⧸ P.under (𝓞 k)) := by
  have := CharactersWithLocalConditions.nf k
  haveI := hP
  have : Finite (𝓞 k ⧸ P.under (𝓞 k)) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (CharactersWithLocalConditions.under_ne_bot k P)
  have : Nontrivial (𝓞 k ⧸ P.under (𝓞 k)) :=
    Ideal.Quotient.nontrivial_iff.2 (Ideal.IsMaximal.under (𝓞 k) P).ne_top
  exact Finite.one_lt_card_iff_nontrivial.2 inferInstance

end FramedDeformation.InertiaDecompositionReduction
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation

noncomputable section
namespace FramedDeformation.IwahoriSelfPatching.T
def NilpotentRationalJordanForm : Prop := ∀ (n : ℕ) (F : Type) [Field F] [CharZero F] (N : Matrix (Fin n) (Fin n) F), N ^ n = 0 →
  ∃ (N₀ : Matrix (Fin n) (Fin n) ℤ) (g : Matrix (Fin n) (Fin n) F), N₀ ^ n = 0 ∧ g.det ≠ 0 ∧
    N * g = g * N₀.map (Int.cast : ℤ → F)
def RegEx : Prop := ∀ (n q : ℕ) (N₀ : Matrix (Fin n) (Fin n) ℚ), 2 ≤ q → N₀ ^ n = 0 →
  ∃ Φ : Matrix (Fin n) (Fin n) ℚ, Φ.det ≠ 0 ∧ Φ * (1 + N₀) = (1 + N₀) ^ q * Φ ∧ Φ.charpoly.discr ≠ 0
def Der {l : ℕ} [Fact l.Prime] {E : Cf l} {A : Type} [CommRing A] [Algebra (OE E) A] (y : A →ₐ[OE E] Ql l)
    (δ : A →ₗ[OE E] Ql l) : Prop := ∀ a b, δ (a * b) = y a * δ b + y b * δ a
def MinRel : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (A : Type) [CommRing A] [IsDomain A] [Algebra (OE E) A]
  (z : ℕ) (c : Fin z → A) (p : MvPolynomial (Fin z) (OE E)), (l : A) ≠ 0 → FiniteDimensional ℚ_[l] E → p ≠ 0 →
  MvPolynomial.aeval c p = 0 → ∃ s : Fin z → A, (∃ i, s i ≠ 0) ∧
    ∀ (y : A →ₐ[OE E] Ql l) δ, Der y δ → ∑ i, y (s i) * δ (c i) = 0
def AlgTan : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (A : Type) [CommRing A] [IsDomain A] [Algebra (OE E) A]
  (n q : ℕ) (U Φ : Matrix (Fin n) (Fin n) A), (l : A) ≠ 0 → FiniteDimensional ℚ_[l] E → 0 < n → 2 ≤ q →
  (U - 1) ^ n = 0 → Φ * U = U ^ q * Φ → Φ.det ≠ 0 →
  ∃ s : A, s ≠ 0 ∧ ∀ y : A →ₐ[OE E] Ql l, y s ≠ 0 →
    ∃ W : Submodule (Ql l) (Matrix (Fin n) (Fin n) (Ql l) × Matrix (Fin n) (Fin n) (Ql l)),
      (∀ δ, Der y δ → (U.map δ, Φ.map δ) ∈ W) ∧ Module.finrank (Ql l) W ≤ n ^ 2 ∧
      (Φ.charpoly.discr = 0 → Module.finrank (Ql l) W ≤ n ^ 2 - 1)
def UnipotentLiftsAreTame : Prop := ∀ (l n : ℕ) [Fact l.Prime] (E : Cf l) (k : Fld) (P : Ideal Zb) (ρb : Rep n (kl l)) (R : CompleteNoetherianLocalAlgebra E)
  (ρ : Rep n R.R) (𝔭 : Ideal R.R) (φ : G), FiniteDimensional ℚ k → P.IsMaximal → (l : Zb) ∉ P →
  FiniteDimensional ℚ_[l] E → IsUniv E (loc k P) ρb R ρ → 𝔭 ≠ ⊤ →
  (∀ s ∈ Ine P ⊓ Gal k, ∀ i j, (((ρ s).val - 1) ^ n) i j ∈ 𝔭) → IsFrob k P φ →
  ∃ (τ : G) (q : ℕ), τ ∈ Ine P ⊓ Gal k ∧ 2 ≤ q ∧
    (∀ i j, ((ρ φ).val * (ρ τ).val - (ρ τ).val ^ q * (ρ φ).val) i j ∈ 𝔭) ∧
    ∀ (y : Pt R), y ∈ V R 𝔭 → ∀ δ ∈ Tan R 𝔭 y, (∀ i j, δ ((ρ φ).val i j) = 0 ∧ δ ((ρ τ).val i j) = 0) → δ = 0
end FramedDeformation.IwahoriSelfPatching.T
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.DerivationMinimalRelation

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {A : Type} [CommRing A] [IsDomain A] [Algebra (OE E) A]

theorem algebraMap_ne (hl : (l : A) ≠ 0) {a : OE E} (ha : a ≠ 0) : algebraMap (OE E) A a ≠ 0 := by
  intro h
  have ha' : (a : PadicHodge.Qp l) ≠ 0 := fun e => ha (Subtype.ext e)
  have hpos : 0 < ‖(a : PadicHodge.Qp l)‖ := norm_pos_iff.2 ha'
  have hlt : ‖((l : ℕ) : ℂ_[l])‖ < 1 := PadicHodge.norm_p_lt
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ‖((l : ℕ) : ℂ_[l])‖ ^ k ≤ ‖(a : PadicHodge.Qp l)‖ := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos hlt
    exact ⟨k, hk.le⟩
  have hd : a ∣ (l : OE E) ^ k := by
    apply TameTaylorWilesSystems.FB.dvd_of_norm_le_integers E
    push_cast
    rw [norm_pow, PadicHodge.npQ]
    exact hk
  obtain ⟨b, hb⟩ := hd
  have : (algebraMap (OE E) A) ((l : OE E) ^ k) = 0 := by rw [hb, map_mul, h, zero_mul]
  rw [map_pow, map_natCast] at this
  exact hl (pow_eq_zero_iff'.1 this).1

theorem natCast_ne (m : ℕ) : ((m + 1 : ℕ) : OE E) ≠ 0 := by
  intro h
  have := congrArg (fun x : OE E => (x : Ql l)) h
  simp only [SubringClass.coe_natCast, ZeroMemClass.coe_zero] at this
  exact Nat.succ_ne_zero m (by exact_mod_cast this)

theorem const_of_pderiv {z : ℕ} (q : MvPolynomial (Fin z) (OE E))
    (h : ∀ i, MvPolynomial.pderiv i q = 0) : q = MvPolynomial.C (q.coeff 0) := by
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [MvPolynomial.coeff_C]
  split_ifs with hm
  · subst hm; rfl
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra hc; push Not at hc; exact hm (Finsupp.ext fun j => (hc j).symm)
    have e : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
      ext j; by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Finsupp.single_apply, Ne.symm hj]
    have := MvPolynomial.coeff_pderiv (i := i) q (m - Finsupp.single i 1)
    rw [h i, e, MvPolynomial.coeff_zero] at this
    have h2 := natCast_ne (E := E) ((m - Finsupp.single i 1 : Fin z →₀ ℕ) i)
    push_cast at h2
    exact (mul_eq_zero.1 this.symm).resolve_right h2

theorem deg_pderiv {z : ℕ} (q : MvPolynomial (Fin z) (OE E)) (i : Fin z) :
    (MvPolynomial.pderiv i q).totalDegree + 1 ≤ q.totalDegree ∨ MvPolynomial.pderiv i q = 0 := by
  by_cases h0 : MvPolynomial.pderiv i q = 0
  · exact Or.inr h0
  left
  obtain ⟨m, hm, hmd⟩ := Finset.exists_max_image _ (fun s : Fin z →₀ ℕ => s.sum fun _ e => e)
    (MvPolynomial.support_nonempty.2 h0)
  have hdeg : (MvPolynomial.pderiv i q).totalDegree = m.sum fun _ e => e :=
    le_antisymm (Finset.sup_le fun s hs => hmd s hs) (MvPolynomial.le_totalDegree hm)
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hm2 : m + Finsupp.single i 1 ∈ q.support :=
    MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hm)
  have := MvPolynomial.le_totalDegree hm2
  rw [hdeg]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at this
  exact this

theorem der_one (y : A →ₐ[OE E] Ql l) (δ : A →ₗ[OE E] Ql l) (hδ : FramedDeformation.IwahoriSelfPatching.T.Der y δ) : δ 1 = 0 := by
  have h := hδ 1 1
  have h1 : y 1 = 1 := map_one y
  rw [mul_one, h1, one_mul] at h
  linear_combination -h

theorem der_aeval (y : A →ₐ[OE E] Ql l) (δ : A →ₗ[OE E] Ql l) (hδ : FramedDeformation.IwahoriSelfPatching.T.Der y δ) {z : ℕ}
    (c : Fin z → A) (r : MvPolynomial (Fin z) (OE E)) :
    δ (MvPolynomial.aeval c r) = ∑ i, y (MvPolynomial.aeval c (MvPolynomial.pderiv i r)) * δ (c i) := by
  induction r using MvPolynomial.induction_on with
  | C a =>
    simp [Algebra.algebraMap_eq_smul_one, der_one y δ hδ]
  | add p r hp hr =>
    simp only [map_add, hp, hr, add_mul, Finset.sum_add_distrib]
  | mul_X p n ih =>
    rw [map_mul, MvPolynomial.aeval_X, hδ, ih]
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, MvPolynomial.aeval_X,
      add_mul, Finset.sum_add_distrib, Pi.single_apply]
    simp [Finset.mul_sum, mul_comm, mul_left_comm]
    ring

theorem minRel : FramedDeformation.IwahoriSelfPatching.T.MinRel := by
  intro l _ E A _ _ _ z c p hl hE hp hpc
  have hex : ∃ d, ∃ q : MvPolynomial (Fin z) (OE E), q ≠ 0 ∧ MvPolynomial.aeval c q = 0 ∧
      q.totalDegree = d := ⟨_, p, hp, hpc, rfl⟩
  obtain ⟨q, hq0, hqc, hqd⟩ := Nat.find_spec hex
  refine ⟨fun i => MvPolynomial.aeval c (MvPolynomial.pderiv i q), ?_, fun y δ hδ => ?_⟩
  · by_contra hall
    push Not at hall
    have hz : ∀ i, MvPolynomial.pderiv i q = 0 := fun i => by
      rcases deg_pderiv q i with h | h
      · by_contra hne
        have := Nat.find_min' hex ⟨_, hne, hall i, rfl⟩
        omega
      · exact h
    have hC := const_of_pderiv q hz
    have hc0 : q.coeff 0 ≠ 0 := fun h => hq0 (by rw [hC, h, map_zero])
    apply algebraMap_ne hl hc0
    rw [← MvPolynomial.aeval_C c, ← hC]; exact hqc
  · have := der_aeval y δ hδ c q
    rw [hqc, map_zero] at this
    exact this.symm

end FramedDeformation.DerivationMinimalRelation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.ZAtSt

def iM (K : Type) [Ring K] {n : ℕ} (N₀ : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) K :=
  N₀.map (Int.cast : ℤ → K)
def MatrixCentraliser (K : Type) [Field K] {n : ℕ} (N : Matrix (Fin n) (Fin n) K) : Submodule K (Matrix (Fin n) (Fin n) K) :=
  LinearMap.ker (LinearMap.mulRight K N - LinearMap.mulLeft K N)
def adR (K : Type) [Field K] {n : ℕ} (N : Matrix (Fin n) (Fin n) K) : Submodule K (Matrix (Fin n) (Fin n) K) :=
  LinearMap.range (LinearMap.mulRight K N - LinearMap.mulLeft K N)
def LLs (K : Type) [Field K] {n : ℕ} (N₀ : Matrix (Fin n) (Fin n) ℤ) (q : ℕ) :
    Submodule K (Matrix (Fin n) (Fin n) K) :=
  LinearMap.ker (LinearMap.mulRight K (1 + iM K N₀) - LinearMap.mulLeft K ((1 + iM K N₀) ^ q))

def Clear : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (A : Type) [CommRing A] [IsDomain A]
  [Algebra (OE E) A] (n : ℕ) (U : Matrix (Fin n) (Fin n) A), (l : A) ≠ 0 → FiniteDimensional ℚ_[l] E →
  (U - 1) ^ n = 0 → ∃ (N₀ : Matrix (Fin n) (Fin n) ℤ)
    (g₀ : Matrix (Fin n) (Fin n) (Algebra.adjoin (OE E) (Set.range fun p : Fin n × Fin n => U p.1 p.2))),
    N₀ ^ n = 0 ∧ (g₀.map (fun a => (a : A))).det ≠ 0 ∧
    (U - 1) * g₀.map (fun a => (a : A)) = g₀.map (fun a => (a : A)) * iM A N₀
def Coord : Prop := ∀ (n q : ℕ) (N₀ : Matrix (Fin n) (Fin n) ℤ), 2 ≤ q → N₀ ^ n = 0 →
  ∃ (z : ℕ) (pos : Fin z → Fin n × Fin n) (P : MvPolynomial (Fin z) ℤ), P ≠ 0 ∧
    ∀ (K : Type) [Field K] [CharZero K],
      (∀ v : Fin z → K, ∃ X ∈ LLs K N₀ q, ∀ k, X (pos k).1 (pos k).2 = v k) ∧
      Module.finrank K (LLs K N₀ q) = Module.finrank K (MatrixCentraliser K (iM K N₀)) ∧
      ∀ X ∈ LLs K N₀ q, X.charpoly.discr = 0 → MvPolynomial.aeval (fun k => X (pos k).1 (pos k).2) P = 0
def DiscConj : Prop := ∀ (F : Type) [Field F] (n : ℕ) (Φ g : Matrix (Fin n) (Fin n) F), g.det ≠ 0 →
  Φ.charpoly.discr = 0 → (g.adjugate * Φ * g).charpoly.discr = 0
def DiscMap : Prop := ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (p : Polynomial R), p.Monic →
  (p.map f).discr = f p.discr
def AdRank : Prop := ∀ (K : Type) [Field K] (n : ℕ) (N N' g : Matrix (Fin n) (Fin n) K), g.det ≠ 0 →
  N * g = g * N' → Module.finrank K (adR K N) + Module.finrank K (MatrixCentraliser K N') = n ^ 2

end FramedDeformation.ZAtSt
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace FramedDeformation.TangentDerivationSpace

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {A : Type} [CommRing A] [Algebra (OE E) A]

def IsPointDerivation (y : A →ₐ[OE E] Ql l) (f : A → Ql l) : Prop :=
  (∀ a b, f (a + b) = f a + f b) ∧ (∀ (o : OE E) a, f (o • a) = (o : Ql l) * f a) ∧
    ∀ a b, f (a * b) = y a * f b + y b * f a

def PointDerivations₂ (y : A →ₐ[OE E] Ql l) : Submodule (Ql l) (A → Ql l) where
  carrier := {f | IsPointDerivation y f}
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ => by simp, fun _ _ => by simp⟩
  add_mem' := by
    rintro f g ⟨f1, f2, f3⟩ ⟨g1, g2, g3⟩
    refine ⟨fun a b => ?_, fun o a => ?_, fun a b => ?_⟩
    · simp only [Pi.add_apply, f1, g1]; ring
    · simp only [Pi.add_apply, f2, g2]; ring
    · simp only [Pi.add_apply, f3, g3]; ring
  smul_mem' := by
    rintro c f ⟨f1, f2, f3⟩
    refine ⟨fun a b => ?_, fun o a => ?_, fun a b => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, f1]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, f2]; ring
    · simp only [Pi.smul_apply, smul_eq_mul, f3]; ring

theorem isPointDerivation_of_der (y : A →ₐ[OE E] Ql l) (δ : A →ₗ[OE E] Ql l) (h : FramedDeformation.IwahoriSelfPatching.T.Der y δ) : IsPointDerivation y δ :=
  ⟨fun a b => map_add δ a b, fun o a => by rw [map_smul]; rfl, h⟩

def toLin {y : A →ₐ[OE E] Ql l} {f : A → Ql l} (h : IsPointDerivation y f) : A →ₗ[OE E] Ql l where
  toFun := f
  map_add' := h.1
  map_smul' o a := by rw [h.2.1]; rfl

theorem der_toLin {y : A →ₐ[OE E] Ql l} {f : A → Ql l} (h : IsPointDerivation y f) : FramedDeformation.IwahoriSelfPatching.T.Der y (toLin h) := h.2.2

variable {y : A →ₐ[OE E] Ql l} {f : A → Ql l}

def toAdd (h : IsPointDerivation y f) : A →+ Ql l := AddMonoidHom.mk' f h.1

theorem f_sum (h : IsPointDerivation y f) {ι : Type} (s : Finset ι) (g : ι → A) : f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) :=
  map_sum (toAdd h) g s

theorem f_one (h : IsPointDerivation y f) : f 1 = 0 := by
  have e := h.2.2 1 1
  rw [mul_one, map_one, one_mul] at e
  linear_combination -e

theorem f_zero (h : IsPointDerivation y f) : f 0 = 0 := map_zero (toAdd h)

theorem f_sub (h : IsPointDerivation y f) (a b : A) : f (a - b) = f a - f b := map_sub (toAdd h) a b

theorem f_int (h : IsPointDerivation y f) (m : ℤ) : f (m : A) = 0 := by
  have : (m : A) = (m : OE E) • (1 : A) := by rw [Algebra.smul_def, mul_one, map_intCast]
  rw [this, h.2.1, f_one h, mul_zero]

theorem f_mul_mat (h : IsPointDerivation y f) {n : ℕ} (X Y : Matrix (Fin n) (Fin n) A) :
    (X * Y).map f = X.map y * Y.map f + X.map f * Y.map y := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, f_sum h, h.2.2, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem f_iM (h : IsPointDerivation y f) {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) : (FramedDeformation.ZAtSt.iM A C).map f = 0 := by
  ext i j; simp [FramedDeformation.ZAtSt.iM, f_int h]

theorem y_iM {n : ℕ} (C : Matrix (Fin n) (Fin n) ℤ) : (FramedDeformation.ZAtSt.iM A C).map y = FramedDeformation.ZAtSt.iM (Ql l) C := by
  ext i j; simp [FramedDeformation.ZAtSt.iM]

theorem f_one_mat (h : IsPointDerivation y f) {n : ℕ} : (1 : Matrix (Fin n) (Fin n) A).map f = 0 := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij, f_one h, f_zero h]

theorem f_sub_mat (h : IsPointDerivation y f) {n : ℕ} (X Y : Matrix (Fin n) (Fin n) A) :
    (X - Y).map f = X.map f - Y.map f := by
  ext i j; simp [f_sub h]

theorem f_adjoin (h : IsPointDerivation y f) {S : Set A} (hS : ∀ a ∈ S, f a = 0) {a : A}
    (ha : a ∈ Algebra.adjoin (OE E) S) : f a = 0 := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r => rw [Algebra.algebraMap_eq_smul_one, h.2.1, f_one h, mul_zero]
  | add x z _ _ hx hz => rw [h.1, hx, hz, add_zero]
  | mul x z _ _ hx hz => rw [h.2.2, hx, hz, mul_zero, mul_zero, add_zero]

theorem iM_eq {K : Type} [Ring K] {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    FramedDeformation.ZAtSt.iM K M = (Int.castRingHom K).mapMatrix M := rfl

theorem map_y_mul {n : ℕ} (X Y : Matrix (Fin n) (Fin n) A) : (X * Y).map y = X.map y * Y.map y :=
  Matrix.map_mul (f := (y : A →+* Ql l))

end FramedDeformation.TangentDerivationSpace
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing FramedDeformation.TangentDerivationSpace FramedDeformation.ZAtSt

noncomputable section
namespace FramedDeformation.ZAtCo

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {A : Type} [CommRing A] [Algebra (OE E) A]
variable {y : A →ₐ[OE E] Ql l} {f : A → Ql l} {n : ℕ}

theorem cancelR {K : Type} [Field K] {P Q g : Matrix (Fin n) (Fin n) K} (hg : g.det ≠ 0)
    (h : P * g = Q * g) : P = Q := by
  have hu : IsUnit g.det := isUnit_iff_ne_zero.2 hg
  calc P = P * g * g⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
    _ = Q * g * g⁻¹ := by rw [h]
    _ = Q := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]

theorem map_mem_adjointRange_of_intertwining (h : IsPointDerivation y f) (U g : Matrix (Fin n) (Fin n) A) (N₀ : Matrix (Fin n) (Fin n) ℤ)
    (hUg : (U - 1) * g = g * iM A N₀) (hy : (g.map y).det ≠ 0) :
    U.map f ∈ adR (Ql l) (U.map y - 1) := by
  set gy := g.map y
  set gf := g.map f
  set Ny := U.map y - 1
  have hNy : Ny * gy = gy * iM (Ql l) N₀ := by
    have := congrArg (fun X => X.map y) hUg
    simp only [map_y_mul, y_iM] at this
    have e : (U - 1).map y = Ny := by
      ext i j; simp [Ny, Matrix.sub_apply, Matrix.one_apply]
    rwa [e] at this
  have hf : U.map f * gy = gf * iM (Ql l) N₀ - Ny * gf := by
    have := congrArg (fun X => X.map f) hUg
    simp only [f_mul_mat h, f_iM h, y_iM, f_sub_mat h, f_one_mat h, sub_zero, Matrix.mul_zero, zero_add] at this
    have e : (U - 1).map y = Ny := by
      ext i j; simp [Ny, Matrix.sub_apply, Matrix.one_apply]
    rw [e] at this
    rw [← this]; abel
  have hu : IsUnit gy.det := isUnit_iff_ne_zero.2 hy
  refine ⟨gf * gy⁻¹, ?_⟩
  simp only [LinearMap.sub_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
  apply cancelR hy
  rw [hf, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, hNy, ← Matrix.mul_assoc gy⁻¹,
    Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, Matrix.mul_assoc Ny, Matrix.mul_assoc gf,
    Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]

theorem iM_one_add (K : Type) [Ring K] (N₀ : Matrix (Fin n) (Fin n) ℤ) (q : ℕ) :
    (1 + iM K N₀) ^ q = iM K ((1 + N₀) ^ q) := by
  simp [iM_eq, map_add, map_one, map_pow]

theorem map_mem_tameRelationSpace_padic (h : IsPointDerivation y f) (Ψ : Matrix (Fin n) (Fin n) A) (N₀ : Matrix (Fin n) (Fin n) ℤ) (q : ℕ)
    (hL : Ψ * (1 + iM A N₀) = (1 + iM A N₀) ^ q * Ψ) : Ψ.map f ∈ LLs (Ql l) N₀ q := by
  have e1 := iM_one_add A N₀ 1
  have eq := iM_one_add A N₀ q
  rw [pow_one, pow_one] at e1
  rw [eq, e1] at hL
  have := congrArg (fun X => X.map f) hL
  simp only [f_mul_mat h, f_iM h, y_iM, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero] at this
  simp only [LLs, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
  have e2 := iM_one_add (Ql l) N₀ 1
  rw [pow_one, pow_one] at e2
  rw [iM_one_add (Ql l) N₀ q, e2, this, sub_self]

theorem tanInj (h : IsPointDerivation y f) (Φ g : Matrix (Fin n) (Fin n) A) (hg0 : g.map f = 0)
    (ha0 : g.adjugate.map f = 0) (hy : (g.map y).det ≠ 0) (h0 : (g.adjugate * Φ * g).map f = 0) :
    Φ.map f = 0 := by
  have hadj : g.adjugate.map y = (g.map y).adjugate := RingHom.map_adjugate (y : A →+* Ql l) g
  rw [f_mul_mat h, f_mul_mat h, hg0, ha0, hadj] at h0
  simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero] at h0
  have h1 := congrArg (fun X => g.map y * X) h0
  simp only [Matrix.mul_zero, ← Matrix.mul_assoc, Matrix.mul_adjugate] at h1
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul] at h1
  have h2 : Φ.map f * g.map y = 0 * g.map y := by
    rw [Matrix.zero_mul]
    exact (smul_eq_zero.1 h1).resolve_left hy
  exact cancelR hy h2

end FramedDeformation.ZAtCo
end
end
