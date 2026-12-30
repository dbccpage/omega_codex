import Gln.Reciprocity.RegularWeight.Families.Classicality.TwistedExponents
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.UnitriangularMinors
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.IwahoriULDecomposition
section

open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.LoFn PhiModuleTheory.D PhiModuleTheory.O.TwistedExponentWeight PhiModuleTheory.O.PositiveRootIwahoriAnalytic IsLocalRing
noncomputable section
namespace PhiModuleTheory.TwistedCocycleKernel

variable {F : Type} [Field F] {O : Subring F} [IsLocalRing O] {L : LocalDataAtP O} {s : ℕ}
  (lam i : L.Emb → Fin L.m → ℤ) {B : Type} [CommRing B] [IsDomain B] [IsLocalRing B] [Algebra O B]

theorem ker_tw (hh : Hyp L s) (hU : LowUp L s Finset.univ) (hi : ∀ e, PhiModuleTheory.O.DomLe (i e) (lam e)) {ϖB : B} {ϖO : O}
    (hϖO : algebraMap O B ϖO = algebraMap B B ϖB) (hdiv : ∀ e, ϖO ∣ L.τ e L.ϖp) (hmem : ϖB ∈ maximalIdeal B)
    (hcpl : IsAdicComplete (Ideal.span {algebraMap B B ϖB}) B)
    (hfin : ∀ k, Finite (B ⧸ ((maximalIdeal B) ^ k).map (algebraMap B B))) (hne : algebraMap B B ϖB ≠ 0)
    (c : L.IwahoriTorusMonoid → B) (hsplit : ∀ γ : L.IwahoriTorusMonoid, ∀ p, PhiModuleTheory.O.twW L s Finset.univ B lam i γ.1 p =
      PhiModuleTheory.O.twW L s Finset.univ B i i γ.1 p * c γ)
    (K K' : L.IwahoriTorusMonoid → CosetMonomialIndex L s Finset.univ × Unit → CosetMonomialIndex L s Finset.univ × Unit → B)
    (hKn : ∀ γ j, IsNull (Ideal.span {algebraMap B B ϖB}) (K γ j))
    (hK'n : ∀ γ j, IsNull (Ideal.span {algebraMap B B ϖB}) (K' γ j))
    (hK : ∀ γ : L.IwahoriTorusMonoid, Repr (algebraMap B B ϖB) (cosetMonomialValue L s Finset.univ B) (ptAct γ.1)
      (fun p _ _ => PhiModuleTheory.O.twW L s Finset.univ B lam i γ.1 p) (K γ))
    (hK' : ∀ γ : L.IwahoriTorusMonoid, Repr (algebraMap B B ϖB) (cosetMonomialValue L s Finset.univ B) (ptAct γ.1)
      (fun p _ _ => PhiModuleTheory.O.twW L s Finset.univ B i i γ.1 p) (K' γ)) :
    ∀ γ j l, K γ j l = c γ * K' γ j l := by
  let W : L.IntegralMatrix₂ → Pt L s Finset.univ → Matrix Unit Unit B := fun γ p _ _ => PhiModuleTheory.O.twW L s Finset.univ B lam i γ p
  have h1 : ∀ p, W 1 p = 1 := fun p => by
    funext a b
    cases a; cases b
    simp only [W, twistedWeight_one lam i hh p, Matrix.one_apply_eq]
  have hmul : ∀ γ ∈ L.IwahoriTorusMonoid, ∀ γ' ∈ L.IwahoriTorusMonoid, ∀ p, W (γ * γ') p = W γ' p * W γ (ptAct γ' p) :=
    fun γ hγ γ' hγ' p => by
      funext a b
      show PhiModuleTheory.O.twW L s Finset.univ B lam i (γ * γ') p = ∑ x, W γ' p a x * W γ (ptAct γ' p) x b
      rw [Fintype.sum_unique, twistedWeight_mul lam i hh hU hi hγ hγ' p]
  have hiw : ∀ γ ∈ L.IwahoriSet₂, ∀ c : Cos L s, ∃ G : Unit → Unit → MvPowerSeries (PositiveRootVariables L (Finset.univ : Finset L.Emb)) B,
      (∀ b' b l, MvPowerSeries.coeff l (G b' b) ∈
        Ideal.span {algebraMap B B ϖB ^ (weightedDegree (wv L Finset.univ) l + (fun _ : Unit => (0 : ℕ)) b' -
          (fun _ : Unit => (0 : ℕ)) b)}) ∧
      ∀ p : Pt L s Finset.univ, p.1 = c → ∀ b' b, W γ p b' b =
        evF (Ideal.span {algebraMap B B ϖB}) (G b' b) fun v => algebraMap O B (p.2 v.1 v.2) :=
    fun γ hγ c => by
      have := hcpl
      obtain ⟨G, hG, hGe⟩ := exists_weightDivisible_series_kapPow (S := Finset.univ) hh ChangeOfWeight.claimMatHolds hdiv hϖO
        (fun q => i q.1 q.2.rev) hγ c
      refine ⟨fun _ _ => G, fun _ _ l => Ideal.mem_span_singleton.mpr (hG l), fun p hp _ _ => ?_⟩
      show PhiModuleTheory.O.twW L s Finset.univ B lam i γ p = _
      rw [twistedWeight_of_mem_iwahori lam i hh hγ p, hGe p hp]
  have htor : ∀ g ∈ L.TpS, ∀ c : Cos L s, ∃ W₀ : Matrix Unit Unit B,
      (∀ b' b, W₀ b' b ∈ Ideal.span {algebraMap B B ϖB ^ ((fun _ : Unit => (0 : ℕ)) b' -
        (fun _ : Unit => (0 : ℕ)) b)}) ∧ ∀ p : Pt L s Finset.univ, p.1 = c → W g p = W₀ :=
    fun g hg c => ⟨W g ⟨c, fun _ _ => 0⟩, fun _ _ => by simp, fun p _ => by
      funext a b
      exact twistedWeight_eq_of_mem_torus lam i hh hg p _⟩
  have ht0 : ∀ c : Cos L s, ∃ W₀ : Matrix Unit Unit B,
      (∀ b' b, W₀ b' b ∈ Ideal.span {algebraMap B B ϖB ^ (fun _ : Unit => (0 : ℕ)) b'} ∧
        ((fun _ : Unit => (0 : ℕ)) b < (fun _ : Unit => (0 : ℕ)) b' → W₀ b' b = 0)) ∧
      ∀ p : Pt L s Finset.univ, p.1 = c → W L.t0 p = W₀ := fun c => by
    have ht : L.t0 ∈ L.TpS := ⟨fun i => L.ϖp ^ (L.m - 1 - (i : ℕ)), L.m - 1, fun i j h =>
      pow_dvd_pow _ (Nat.sub_le_sub_left h _), fun i => pow_dvd_pow _ (Nat.sub_le _ _), rfl⟩
    obtain ⟨W₀, -, hW⟩ := htor L.t0 ht c
    exact ⟨W₀, fun _ _ => ⟨by simp, fun h => absurd h (lt_irrefl 0)⟩, hW⟩
  obtain ⟨Kc, -, -, huniq, -⟩ := conK F O L s Finset.univ B ϖB (maximalIdeal B) B ϖO Unit (fun _ => 0) W hh
    ChangeOfWeight.claimMatHolds hϖO hdiv hmem hcpl hfin hne h1 hmul hiw htor ht0
  intro γ j l
  have e1 : Kc γ = K γ := huniq γ (K γ) (hKn γ) (hK γ)
  have e2 : Kc γ = fun j l => c γ * K' γ j l := huniq γ _ (fun j => (hK'n γ j).mul_left (c γ)) (fun p j b b' => by
    have := (hK' γ p j b b').mul_left (c γ)
    show IsLimSum _ _ (PhiModuleTheory.O.twW L s Finset.univ B lam i γ.1 p * _)
    rw [hsplit γ p]
    convert this using 1
    · funext x; ring
    · ring)
  rw [← e1, e2]

end PhiModuleTheory.TwistedCocycleKernel
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D PhiModuleTheory.D.WeightDivisibleSeries PhiModuleTheory.O.TwistedExponentWeight PhiModuleTheory.O.PositiveRootIwahoriAnalytic

theorem badEx : BadEx := by
  intro F _ O _ L s A _ ϖ 𝔪 B _ _ _ _ lam i ϖO hh hCM hϖO hdiv hmem hcpl hfin hne _ hU hi
  let W : L.IntegralMatrix₂ → Pt L s Finset.univ → Matrix Unit Unit B := fun γ p _ _ => twW L s Finset.univ B lam i γ p
  have h1 : ∀ p, W 1 p = 1 := fun p => by
    funext a b
    cases a; cases b
    simp only [W, twistedWeight_one lam i hh p, Matrix.one_apply_eq]
  have hmul : ∀ γ ∈ L.IwahoriTorusMonoid, ∀ γ' ∈ L.IwahoriTorusMonoid, ∀ p, W (γ * γ') p = W γ' p * W γ (ptAct γ' p) :=
    fun γ hγ γ' hγ' p => by
      funext a b
      show twW L s Finset.univ B lam i (γ * γ') p = ∑ x, W γ' p a x * W γ (ptAct γ' p) x b
      rw [Fintype.sum_unique, twistedWeight_mul lam i hh hU hi hγ hγ' p]
  have hiw : ∀ γ ∈ L.IwahoriSet₂, ∀ c : Cos L s, ∃ G : Unit → Unit → MvPowerSeries (PositiveRootVariables L (Finset.univ : Finset L.Emb)) B,
      (∀ b' b l, MvPowerSeries.coeff l (G b' b) ∈
        Ideal.span {algebraMap A B ϖ ^ (weightedDegree (wv L Finset.univ) l + (fun _ : Unit => (0 : ℕ)) b' -
          (fun _ : Unit => (0 : ℕ)) b)}) ∧
      ∀ p : Pt L s Finset.univ, p.1 = c → ∀ b' b, W γ p b' b =
        evF (Ideal.span {algebraMap A B ϖ}) (G b' b) fun v => algebraMap O B (p.2 v.1 v.2) :=
    fun γ hγ c => by
      have := hcpl
      obtain ⟨G, hG, hGe⟩ := exists_weightDivisible_series_kapPow (S := Finset.univ) hh hCM hdiv hϖO
        (fun q => i q.1 q.2.rev) hγ c
      refine ⟨fun _ _ => G, fun _ _ l => Ideal.mem_span_singleton.mpr (hG l), fun p hp _ _ => ?_⟩
      show twW L s Finset.univ B lam i γ p = _
      rw [twistedWeight_of_mem_iwahori lam i hh hγ p, hGe p hp]
  have htor : ∀ g ∈ L.TpS, ∀ c : Cos L s, ∃ W₀ : Matrix Unit Unit B,
      (∀ b' b, W₀ b' b ∈ Ideal.span {algebraMap A B ϖ ^ ((fun _ : Unit => (0 : ℕ)) b' -
        (fun _ : Unit => (0 : ℕ)) b)}) ∧ ∀ p : Pt L s Finset.univ, p.1 = c → W g p = W₀ :=
    fun g hg c => ⟨W g ⟨c, fun _ _ => 0⟩, fun _ _ => by simp, fun p _ => by
      funext a b
      exact twistedWeight_eq_of_mem_torus lam i hh hg p _⟩
  have ht0 : ∀ c : Cos L s, ∃ W₀ : Matrix Unit Unit B,
      (∀ b' b, W₀ b' b ∈ Ideal.span {algebraMap A B ϖ ^ (fun _ : Unit => (0 : ℕ)) b'} ∧
        ((fun _ : Unit => (0 : ℕ)) b < (fun _ : Unit => (0 : ℕ)) b' → W₀ b' b = 0)) ∧
      ∀ p : Pt L s Finset.univ, p.1 = c → W L.t0 p = W₀ := fun c => by
    have ht : L.t0 ∈ L.TpS := ⟨fun i => L.ϖp ^ (L.m - 1 - (i : ℕ)), L.m - 1, fun i j h =>
      pow_dvd_pow _ (Nat.sub_le_sub_left h _), fun i => pow_dvd_pow _ (Nat.sub_le _ _), rfl⟩
    obtain ⟨W₀, -, hW⟩ := htor L.t0 ht c
    exact ⟨W₀, fun _ _ => ⟨by simp, fun h => absurd h (lt_irrefl 0)⟩, hW⟩
  obtain ⟨K, hK, hRep, -, -⟩ := conK F O L s Finset.univ A ϖ 𝔪 B ϖO Unit (fun _ => 0) W hh hCM hϖO hdiv
    hmem hcpl hfin hne h1 hmul hiw htor ht0
  obtain ⟨M, ε, hM⟩ := exists_distributionModule A L.IwahoriTorusMonoid ϖ 𝔪 B _ (fun jb => monomialWeightedDegree₂ L s Finset.univ jb.1) K hK
  exact ⟨M, K, ε, hK, hM, hRep⟩

end PhiModuleTheory.O
end
end
