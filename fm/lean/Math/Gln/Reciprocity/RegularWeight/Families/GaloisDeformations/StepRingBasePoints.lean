import Gln.Reciprocity.RegularWeight.Families.WeightChange.StepData
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.GaloisPointData
import Gln.Reciprocity.RegularWeight.Families.WeightChange.PointEntries
import Gln.Reciprocity.RegularWeight.Families.WeightChange.WeightCombinatorics
import Gln.Reciprocity.RegularWeight.Families.WeightSteps.AntitoneWeights
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings

set_option linter.unusedVariables false
noncomputable section

namespace ChangeOfWeight.StepRingBasePoints
def EndsAreBasePoints : Prop := ChangeOfWeight.WeightChangeSteps.T.AllR fun I r b x T => letI := I.rk; ∀ (k : Fin I.Ks) (ε : Fin 2) Sv lam u,
  (∀ v δ, (T.S v k).IsB δ ↔ b.Pd.em v δ ∈ Sv) → PeriodModule.HasHodgeTateWeightsOfStep b.Pd (fun v => T.S v k) ε lam →
  b.Pd.Ord lam (fun v a => (T.S v k).twistedFrobeniusEigenvalue ε a ^ b.Pd.f v) (fun _ => 1) u →
  b.Pd.BaseAt (OPt.pt (x.yk (k + ε)) : I.D.R₀.R →+* _) Sv lam u

theorem endsAreBasePoints_holds (hB : ∀ (p : ℕ) [Fact p.Prime], ChangeOfWeight.T.BaseOf p) : EndsAreBasePoints := by
  intro L _ _ n₀ mC l _ ι E I r b e δ c₀ hc ε₀ T hA hR
  let _ := I.rk
  have := hA.fd
  intro k ε Sv lam u hIs hW hO
  have hk : (ε : ℕ) ≤ 1 := by omega
  have hd : 1 ≤ T.d := by have := hR.dep.1; omega
  have hy : (ChangeOfWeight.WeightChangeSteps.chainNumbersOf I e δ c₀ hc ε₀).yk (k + ε) = if ε = 0 then I.yk k.castSucc else I.yk k.succ := by
    fin_cases ε <;> simp [ChangeOfWeight.WeightChangeSteps.chainNumbersOf] <;> congr 1
  refine hB l n₀ mC T.c' ε I.D.R₀.R _ _ b.Pd E T.Hv T.C (fun v => T.S v k) Sv lam _ u hk hA.pd
    (fun v => ⟨(hR.plc v).1.ok k, (hR.plc v).2⟩) ?_ ?_ ?_ ?_
  · intro v h hh
    have hR' := ((hR.rdy k) v).2.1
    refine ⟨fun a b' => ?_, hR'.cyc h hh⟩
    exact (PeriodModule.StepPointIntegralEntries.pt_close _ _ hR' ε hk h hh a b').2.trans
      (pow_le_of_le_one (norm_nonneg _) PeriodModule.StepPointIntegralEntries.p_le (by omega))
  · intro v
    refine ⟨Matrix.GeneralLinearGroup.map (OE E).subtype (T.β v), fun γ hγ => ?_⟩
    have h1 := hR.real v k ε γ hγ
    rw [hy]
    by_cases hε : ε = 0
    · simp only [hε, ↓reduceIte] at h1 ⊢; exact h1
    · simp only [hε, ↓reduceIte] at h1 ⊢; exact h1
  · intro v i h1 h2
    exact hO.2 v i h2
  · intro v δ'
    refine ⟨hIs v δ', fun hm => ?_⟩
    have hS := (hR.plc v).1.ok k
    have hRd := ((hR.rdy k) v).2.1
    obtain ⟨θ, ρe, ηe, hIA⟩ := PeriodModule.inAEx l E n₀ mC (T.S v k) (T.C v) (T.Hv v) (b.Pd.H v) T.c' (b.Pd.f v) T.d hS
      (hR.plc v).2 hRd hd (hA.pd.big v) (hA.pd.emb v).rd
    have hWt := (PeriodModule.wtEx l E n₀ mC (T.S v k) (T.C v) (T.Hv v) (b.Pd.H v) T.c' (b.Pd.f v) T.d θ ρe ηe hS
      (hR.plc v).2 hRd.op (hA.pd.big v) hIA).1
    exact PeriodModule.HodgeWeightNormBound.hwB hWt hk ((hIs v δ').2 hm) (hW v δ').1 (hW v δ').2

end ChangeOfWeight.StepRingBasePoints
end
end
section

open ChangeOfWeight.PatchingLocalRings

namespace UnitaryCusps
namespace EmbeddingCoverWeights

theorem emCovHolds : UnitaryCusps.EmbeddingCoverWeights.EmCov := by
  intro L _ _ n₀ mC l _ ι E I r b e d c₀ hc ε₀ T hA hR
  let _rk := I.rk
  intro ε
  let v := b.Cp.pv.symm (b.W.LA.pl (b.W.D.em ε))
  have he : ε ∈ {e' | b.W.LA.pl (b.W.D.em e') = b.Cp.pv v} := by
    simp only [Set.mem_ofPred_eq, v, Equiv.apply_symm_apply]
  obtain ⟨δ, _, hem⟩ := (b.Cp.em v).surjOn he
  exact ⟨v, δ, hem⟩

theorem emSepHolds : UnitaryCusps.EmbeddingCoverWeights.EmSep := by
  intro L _ _ n₀ mC l _ ι E I r b e d c₀ hc ε₀ T hA hR
  let _rk := I.rk
  intro v δ v' δ' h
  have _fd := hA.fd
  obtain ⟨-, E₀, A₀, R', rad, K0, R, rt, x₀, y₀, y₁, β, CA, -, -, hP, -, -⟩ := hA.base
  have hok := hP.ok
  obtain ⟨t, ⟨ht, hst⟩, -⟩ := (hok.emb v).rep δ
  obtain ⟨t', ⟨ht', hst'⟩, -⟩ := (hok.emb v').rep δ'
  have h1 : b.W.LA.pl (b.W.D.em (b.Pd.em v δ)) = b.Cp.pv v := by
    rw [hok.same v δ t hst]
    exact (b.Cp.em v).mapsTo ht
  have h2 : b.W.LA.pl (b.W.D.em (b.Pd.em v' δ')) = b.Cp.pv v' := by
    rw [hok.same v' δ' t' hst']
    exact (b.Cp.em v').mapsTo ht'
  have hv : v = v' := b.Cp.pv.injective (h1.symm.trans (h ▸ h2))
  subst hv
  exact ⟨rfl, hP.same v δ δ' h⟩

end EmbeddingCoverWeights
end UnitaryCusps
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
open PadicHodge (Γ)

namespace ChangeOfWeight
namespace ProductProximityBound
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {O : Subring E} [IsLocalRing O] {LB : LocalDataAtP O} {ϖ₀ : O}

theorem unit_nrm (hn : ∀ o : O, ‖((o : E) : Ql l)‖ ≤ 1) (u : Oˣ) : ‖(((u : O) : E) : Ql l)‖ = 1 := by
  have h1 := hn u
  have h2 := hn (↑u⁻¹ : O)
  have h3 : (((u : O) : E) : Ql l) * (((↑u⁻¹ : O) : E) : Ql l) = 1 := by
    have e : (((((u : O) * (↑u⁻¹ : O)) : O) : E) : Ql l) = 1 := by rw [Units.mul_inv]; rfl
    exact_mod_cast e
  have h4 := congrArg norm h3
  rw [norm_mul, norm_one] at h4
  refine le_antisymm h1 ?_
  nlinarith [norm_nonneg (((u : O) : E) : Ql l), norm_nonneg (((↑u⁻¹ : O) : E) : Ql l)]

theorem tau_nrm (hH : LoFn.LocalBaseHypotheses LB ϖ₀) (hn : ∀ o : O, ‖((o : E) : Ql l)‖ ≤ 1) (hϖ : ‖((ϖ₀ : E) : Ql l)‖ < 1)
    (e : LB.Emb) : 0 < ‖(((LB.τ e LB.ϖp : O) : E) : Ql l)‖ ∧ ‖(((LB.τ e LB.ϖp : O) : E) : Ql l)‖ < 1 := by
  refine ⟨norm_pos_iff.2 ?_, ?_⟩
  · intro h0
    apply hH.tauNe e
    exact_mod_cast h0
  · obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (hH.inSpan e)
    rw [← ha]
    push_cast
    rw [norm_mul]
    calc ‖((a : E) : Ql l)‖ * ‖((ϖ₀ : E) : Ql l)‖ ≤ 1 * ‖((ϖ₀ : E) : Ql l)‖ :=
          mul_le_mul_of_nonneg_right (hn a) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hϖ

theorem upart_gen (hH : LoFn.LocalBaseHypotheses LB ϖ₀) (hn : ∀ o : O, ‖((o : E) : Ql l)‖ ≤ 1) (hϖ : ‖((ϖ₀ : E) : Ql l)‖ < 1)
    (em : Γ l → LB.Emb) (β : LB.Op) (k : ℕ) (hk : β ∣ LB.ϖp ^ k) (zβ zπ : Ql l)
    (hβ : ∀ δ : Γ l, (((LB.τ (em δ) β : O) : E) : Ql l) = δ zβ)
    (hπ : ∀ δ : Γ l, (((LB.τ (em δ) LB.ϖp : O) : E) : Ql l) = δ zπ) :
    ∃ j : ℕ, ‖zβ / zπ ^ j‖ = 1 ∧ ∀ δ : Γ l,
      ((((LoFn.upart (LB.τ (em δ) LB.ϖp) ((LB.τ (em δ) β : O) : E)) : O) : E) : Ql l) = δ (zβ / zπ ^ j) := by
  have key : ∀ δ : Γ l, ∃ (u : Oˣ) (j : ℕ), δ zβ = (((u : O) : E) : Ql l) * (δ zπ) ^ j ∧
      LoFn.upart (LB.τ (em δ) LB.ϖp) ((LB.τ (em δ) β : O) : E) = u := by
    intro δ
    obtain ⟨u, j, hj⟩ := hH.tauDiv (em δ) β k hk
    refine ⟨u, j, ?_, ?_⟩
    · rw [← hβ, ← hπ, hj]
      push_cast
      rfl
    · have hne : ((LB.τ (em δ) LB.ϖp : O) : E) ≠ 0 := by
        intro h0
        apply hH.tauNe (em δ)
        exact_mod_cast h0
      rw [hj, show ((u * LB.τ (em δ) LB.ϖp ^ j : O) : E) = ((u : O) : E) * ((LB.τ (em δ) LB.ϖp : O) : E) ^ j by
        push_cast; rfl]
      exact LoFn.upart_eq hne (hH.tauNu (em δ)) u j
  have hzπ : ∀ δ : Γ l, ‖δ zπ‖ = ‖zπ‖ := fun δ => PadicHodge.norm_gal δ zπ
  have hzβ : ∀ δ : Γ l, ‖δ zβ‖ = ‖zβ‖ := fun δ => PadicHodge.norm_gal δ zβ
  obtain ⟨hp0, hp1⟩ := tau_nrm hH hn hϖ (em 1)
  rw [hπ 1, hzπ 1] at hp0 hp1
  obtain ⟨u₁, j₁, e₁, -⟩ := key 1
  simp only [AlgEquiv.one_apply] at e₁
  have hzπ0 : zπ ≠ 0 := norm_pos_iff.1 hp0
  have hb : ‖zβ‖ = ‖zπ‖ ^ j₁ := by rw [e₁, norm_mul, norm_pow, unit_nrm hn u₁, one_mul]
  refine ⟨j₁, ?_, fun δ => ?_⟩
  · rw [e₁, mul_div_assoc, div_self (pow_ne_zero _ hzπ0), mul_one]
    exact unit_nrm hn u₁
  · obtain ⟨u, j, e, hup⟩ := key δ
    have hj : j = j₁ := by
      have h := congrArg norm e
      rw [norm_mul, norm_pow, unit_nrm hn u, one_mul, hzβ, hzπ, hb] at h
      exact (pow_right_injective₀ hp0 hp1.ne h).symm
    subst hj
    have hδ0 : δ zπ ≠ 0 := by
      intro h0; apply hzπ0; simpa using congrArg (fun y => δ.symm y) h0
    rw [hup, map_div₀, map_pow, e, mul_div_assoc, div_self (pow_ne_zero _ hδ0), mul_one]

end ProductProximityBound
end ChangeOfWeight
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace ChangeOfWeight
namespace ProductProximityBound
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem nrm_l : ‖((l : ℕ) : Ql l)‖ < 1 := by
  have e : ((l : ℕ) : Ql l) = algebraMap ℚ_[l] (Ql l) (l : ℚ_[l]) := by simp
  rw [e, PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem norm_coe_unit_integers_eq_one (w : (OE E)ˣ) : ‖((w : OE E) : Ql l)‖ = 1 := by
  have h1 := LocalLiftingRing.nle (w : OE E)
  have h2 := LocalLiftingRing.nle (↑w⁻¹ : OE E)
  have h3 : ((w : OE E) : Ql l) * ((↑w⁻¹ : OE E) : Ql l) = 1 := by
    have e : ((((w : OE E) * (↑w⁻¹ : OE E)) : OE E) : Ql l) = 1 := by rw [Units.mul_inv]; rfl
    exact_mod_cast e
  have h4 := congrArg norm h3
  rw [norm_mul, norm_one] at h4
  refine le_antisymm h1 ?_
  nlinarith [norm_nonneg ((w : OE E) : Ql l), norm_nonneg ((↑w⁻¹ : OE E) : Ql l)]

theorem unif_ne {ϖ : OE E} (hU : FramedDeformation.Unif ϖ) : ϖ ≠ 0 := by
  intro h0
  obtain ⟨y, hy⟩ := hU.2 ((l : ℕ) : OE E) (by
    have e : ((((l : ℕ) : OE E)) : Ql l) = ((l : ℕ) : Ql l) := by push_cast; rfl
    rw [e]; exact nrm_l)
  have e : ((((l : ℕ) : OE E)) : Ql l) = ((l : ℕ) : Ql l) := by push_cast; rfl
  have e2 := congrArg (fun o : OE E => (o : Ql l)) hy
  simp only [h0, zero_mul] at e2
  rw [e] at e2
  have : ((l : ℕ) : Ql l) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  exact this (by simpa using e2)

theorem dvd_of_nrm {ϖ : OE E} (hU : FramedDeformation.Unif ϖ) : ∀ (N : ℕ) (o : OE E),
    ‖(o : Ql l)‖ ≤ ‖(ϖ : Ql l)‖ ^ N → ϖ ^ N ∣ o
  | 0, o, _ => by simp
  | N + 1, o, h => by
    have hϖ0 : 0 < ‖(ϖ : Ql l)‖ := norm_pos_iff.2 (by
      intro h0; apply unif_ne hU; exact_mod_cast h0)
    have hlt : ‖(o : Ql l)‖ < 1 := lt_of_le_of_lt h (by
      calc ‖(ϖ : Ql l)‖ ^ (N + 1) ≤ ‖(ϖ : Ql l)‖ ^ 1 :=
            pow_le_pow_of_le_one (norm_nonneg _) hU.1.le (by omega)
        _ < 1 := by rw [pow_one]; exact hU.1)
    obtain ⟨o', rfl⟩ := hU.2 o hlt
    have h' : ‖(o' : Ql l)‖ ≤ ‖(ϖ : Ql l)‖ ^ N := by
      have e : (((ϖ * o' : OE E)) : Ql l) = (ϖ : Ql l) * (o' : Ql l) := rfl
      rw [e, norm_mul, pow_succ, mul_comm (‖(ϖ : Ql l)‖ ^ N)] at h
      exact le_of_mul_le_mul_left h hϖ0
    rw [pow_succ']
    exact mul_dvd_mul_left ϖ (dvd_of_nrm hU N o' h')

theorem nrm_bound {ϖ : OE E} (hU : FramedDeformation.Unif ϖ) {e c a d : ℕ} (w : (OE E)ˣ)
    (hw : ((l : ℕ) : OE E) = ϖ ^ e * w) (hd : a + 2 ≤ d) (hdv : ϖ ^ (c + 2) ∣ ((l : ℕ) : OE E) ^ a) :
    ‖((l : ℕ) : Ql l)‖ ^ d ≤ ‖(ϖ : Ql l)‖ ^ (c + 2 + 1 + e) := by
  set t := ‖(ϖ : Ql l)‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  have ht1 : t < 1 := hU.1
  have el : ((l : ℕ) : Ql l) = (ϖ : Ql l) ^ e * ((w : OE E) : Ql l) := by
    have h := congrArg (fun o : OE E => (o : Ql l)) hw
    have e1 : ((((l : ℕ) : OE E)) : Ql l) = ((l : ℕ) : Ql l) := by push_cast; rfl
    have e2 : (((ϖ ^ e * w : OE E)) : Ql l) = (ϖ : Ql l) ^ e * ((w : OE E) : Ql l) := by push_cast; rfl
    rw [← e1, ← e2]; exact h
  have hl : ‖((l : ℕ) : Ql l)‖ = t ^ e := by
    rw [el, norm_mul, norm_pow, norm_coe_unit_integers_eq_one, mul_one]
  have he : 1 ≤ e := by
    by_contra h
    have h0 : e = 0 := by omega
    have := nrm_l (l := l)
    rw [hl, h0, pow_zero] at this
    exact lt_irrefl _ this
  have ha : ‖((l : ℕ) : Ql l)‖ ^ a ≤ t ^ (c + 2) := by
    obtain ⟨y, hy⟩ := hdv
    have h := congrArg (fun o : OE E => (o : Ql l)) hy
    have e1 : ((((l : ℕ) : OE E) ^ a : OE E) : Ql l) = ((l : ℕ) : Ql l) ^ a := by push_cast; rfl
    have e2 : (((ϖ ^ (c + 2) * y : OE E)) : Ql l) = (ϖ : Ql l) ^ (c + 2) * (y : Ql l) := by push_cast; rfl
    rw [e1, e2] at h
    have h2 := congrArg norm h
    rw [norm_pow, norm_mul, norm_pow] at h2
    rw [h2]
    exact mul_le_of_le_one_right (pow_nonneg ht0 _) (LocalLiftingRing.nle y)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  have hk : ‖((l : ℕ) : Ql l)‖ ^ (2 + k) ≤ t ^ (1 + e) := by
    rw [hl, ← pow_mul]
    exact pow_le_pow_of_le_one ht0 ht1.le (by nlinarith)
  calc ‖((l : ℕ) : Ql l)‖ ^ (a + 2 + k) = ‖((l : ℕ) : Ql l)‖ ^ a * ‖((l : ℕ) : Ql l)‖ ^ (2 + k) := by
        rw [← pow_add]; ring_nf
    _ ≤ t ^ (c + 2) * t ^ (1 + e) := mul_le_mul ha hk (pow_nonneg (norm_nonneg _) _) (pow_nonneg ht0 _)
    _ = t ^ (c + 2 + 1 + e) := by rw [← pow_add]; ring_nf

end ProductProximityBound
end ChangeOfWeight
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

namespace ChangeOfWeight
namespace ProductProximityBound

theorem prod_places {p m : ℕ} [Fact p.Prime] {M R Em Tp : Type} [CommMonoid M] [CommRing R] [Fintype Em]
    (Pd : PlacesOverPData p m R Em Tp) (hrep : ∀ v δ, ∃! δ', δ' ∈ Pd.T v ∧ SameFixedFieldEmbedding (Pd.H v) δ δ')
    (hsame : ∀ v δ δ', SameFixedFieldEmbedding (Pd.H v) δ δ' → Pd.em v δ = Pd.em v δ')
    (hcov : ∀ ε, ∃ v δ, Pd.em v δ = ε)
    (hsep : ∀ v δ v' δ', Pd.em v δ = Pd.em v' δ' → v = v' ∧ SameFixedFieldEmbedding (Pd.H v) δ δ') (g : Em → M) :
    ∏ ε, g ε = ∏ v, ∏ δ ∈ Pd.T v, g (Pd.em v δ) := by
  rw [show (∏ v, ∏ δ ∈ Pd.T v, g (Pd.em v δ)) = ∏ a ∈ Finset.univ.sigma (fun v => Pd.T v), g (Pd.em a.1 a.2) from
    (Finset.prod_sigma Finset.univ (fun v => Pd.T v) (fun a => g (Pd.em a.1 a.2))).symm]
  symm
  refine Finset.prod_bij (fun a _ => Pd.em a.1 a.2) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨v, δ⟩ h₁ ⟨v', δ'⟩ h₂ h
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and] at h₁ h₂
    obtain ⟨rfl, hk⟩ := hsep v δ v' δ' h
    obtain ⟨δ0, -, huniq⟩ := hrep v δ
    have e1 := huniq δ ⟨h₁, fun _ _ => rfl⟩
    have e2 := huniq δ' ⟨h₂, hk⟩
    rw [e1, e2]
  · intro ε _
    obtain ⟨v, δ, rfl⟩ := hcov ε
    obtain ⟨δ', ⟨hm, hk⟩, -⟩ := hrep v δ
    exact ⟨⟨v, δ'⟩, by simp [hm], (hsame v δ δ' hk).symm⟩

variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp)

theorem o_nrm (o : b.O') : ‖((o : E) : Ql l)‖ ≤ 1 := by
  obtain ⟨y, rfl⟩ := b.W.D.oe.surjective o
  rw [b.W.D.coe_integerMap_eq_algebraMap]
  exact LocalLiftingRing.nle y

theorem loc_of {x : Cx D Λp} (hA : RingAndLocalBaseConditions b x) : @LoFn.LocalBaseHypotheses E _ b.O' b.LocalRingAtRank b.ϖ' b.lO := by
  obtain ⟨-, E₀, A₀, R', rad, K0, R, rt, x₀, y₀, y₁, β, CA, -, hyp232, -⟩ := hA.base
  exact (hyp232.rad 1 le_rfl).1.loc

theorem ϖ_nrm {x : Cx D Λp} (hA : RingAndLocalBaseConditions b x) : ‖((b.ϖ' : E) : Ql l)‖ < 1 := by
  rw [hA.hϖ, b.W.D.coe_integerMap_eq_algebraMap]
  exact hA.base.1.1

theorem upart_tau {x : Cx D Λp} (hA : RingAndLocalBaseConditions b x)
    (hT : ∀ (v : b.Pd.V) (z : b.LM.Op), ∃ z' : Ql l, (∀ h ∈ b.Pd.H v, h z' = z') ∧
      ∀ δ : PadicHodge.Γ l, (((b.LocalRingAtRank.τ (b.Pd.em v δ) z : b.O') : E) : Ql l) = δ z')
    (v : b.Pd.V) (β : b.LM.Op) (k : ℕ) (hk : β ∣ b.LM.ϖp ^ k) :
    ∃ y : Ql l, ‖y‖ = 1 ∧ (∀ h ∈ b.Pd.H v, h y = y) ∧ ∀ δ : PadicHodge.Γ l,
      ((((LoFn.upart (b.LocalRingAtRank.τ (b.Pd.em v δ) b.LocalRingAtRank.ϖp) ((b.LocalRingAtRank.τ (b.Pd.em v δ) β : b.O') : E)) : b.O') : E) : Ql l) =
        δ y := by
  let _ := b.lO
  obtain ⟨zβ, hfβ, hβ⟩ := hT v β
  obtain ⟨zπ, hfπ, hπ⟩ := hT v b.LM.ϖp
  obtain ⟨j, hn1, hval⟩ := upart_gen (loc_of b hA) (o_nrm b) (ϖ_nrm b hA) (b.Pd.em v) β k hk zβ zπ hβ hπ
  refine ⟨zβ / zπ ^ j, hn1, fun h hh => ?_, hval⟩
  rw [map_div₀, map_pow, hfβ h hh, hfπ h hh]

theorem dvd_O {ϖ : OE E} (hU : FramedDeformation.Unif ϖ) (hϖ : b.ϖ' = b.W.D.oe ϖ) (N : ℕ) (y : b.O')
    (h : ‖((y : E) : Ql l)‖ ≤ ‖(ϖ : Ql l)‖ ^ N) : b.ϖ' ^ N ∣ y := by
  obtain ⟨o, rfl⟩ := b.W.D.oe.surjective y
  rw [b.W.D.coe_integerMap_eq_algebraMap] at h
  rw [hϖ, ← map_pow]
  exact map_dvd b.W.D.oe (dvd_of_nrm hU N o h)

end ProductProximityBound
end ChangeOfWeight
end
