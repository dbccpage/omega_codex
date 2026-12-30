import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.Signs
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineBox.ModuleForm
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp coE CP Hecke chC rhoB)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.CrystallineBox.CharacterTwistIntoBox
open _root_.Crystallinity _root_.Crystallinity.CrystallineWeightTwist _root_.Crystallinity.WeightCharacterTwist
open PadicHodge (localPullbackRep)
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ}

theorem exists_character_hodgeTate_numbers (hMU : CharactersUnramifiedAtPlaces) (hEX : ExistsHeckeCharacter) (ι : Ql p ≃+* ℂ) (unr : UnitaryLift.Unr k) {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hw : w ∈ ovP k p)
    (t : CP k → ℤ) (e : ℕ) : ∃ (κ : G → (Ol p)ˣ) (an : (k →+* ℂ) → ℤ), IsRep (Gal k) (r1 κ) ∧ PadicHodge.cris 1 p k v.P (r1 κ) ∧
      PadicHodge.deRhamWithHodgeTateWeights 1 p k v.P (r1 κ) (fun j => {bt t (ι.toRingHom.comp (j.comp (algebraMap k Qb))) 0 +
        (e : ℤ) * an (ι.toRingHom.comp (j.comp (algebraMap k Qb)))}) ∧
      (∀ i, an (coE i) = 0) ∧ ∀ i, an (ComplexEmbedding.conjugate (coE i)) = 1 := by
  obtain ⟨μ, R, hμ, hR, dj⟩ := hMU k unr {w, cP w}
  have wR : w ∉ R := fun h => Finset.disjoint_left.1 dj h (by simp)
  obtain ⟨ν, aν, hν, alν, a0, a1⟩ := ex_nu' ι hμ
  obtain ⟨P₁, P₂, -, cP₁, -, s1, -, sT⟩ := hEX k unr {w, cP w} (bt t) (bt_conjugate_eq_neg t)
  have e1 := eq_cusp_char P₁
  have wχ : (ch P₁).cusp.Wt (bt t) := e1 ▸ cP₁.2.2
  have hpv : (p : Zb) ∈ v.P := by
    have : (p : 𝓞 k) ∈ w.asIdeal := hw
    rw [v.ov, Ideal.mem_comap] at this
    simpa using this
  have s1w : (P₁.loc w).Sph := (sT w (by simp)).1
  have alη := LocalCoefficients.Det.alg_mul (LocalCoefficients.alg_of_wt wχ) (alg_pow alν (e : ℤ))
  obtain ⟨κ, hκ⟩ := LocalCoefficients.rChar _ _ alη ι
  have urw : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar ((ch P₁).loc w) := (AttachedGaloisRepresentation.sph_iff _ w).1 (e1 ▸ s1w)
  have urη : LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (((ch P₁).mul ((AttachedGaloisRepresentation.kap μ).pow (e : ℤ))).loc w) := fun x hx => by
    rw [LocalCoefficients.Lift.mul_loc, LocalCoefficients.Lift.pow_loc, urw x hx, AttachedGaloisRepresentation.kap_unr (hR w wR) x hx, one_zpow, one_mul]
  exact ⟨κ, aν, TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => hκ.ch, cris_r1_of_isRChar_of_Ur hκ v hpv urη, (LocalCoefficients.rChar_at_l hκ v.P v.max hpv).1, a0, a1⟩

theorem box_tw {N : ℕ} {P : Ideal Zb} {ρ : Rep N (Ol p)} {κ : G → (Ol p)ˣ} {M : (Qb →+* Ql p) → Multiset ℤ}
    {c : (Qb →+* Ql p) → ℤ} {lo hi : ℤ} (hρ : IsRep (Gal k) ρ) (hκ : IsRep (Gal k) (r1 κ)) (cρ : PadicHodge.cris N p k P ρ)
    (dρ : PadicHodge.deRhamWithHodgeTateWeights N p k P ρ M) (cκ : PadicHodge.cris 1 p k P (r1 κ)) (dκ : PadicHodge.deRhamWithHodgeTateWeights 1 p k P (r1 κ) fun j => {c j})
    (hb : ∀ j, PadicHodge.Ind j P → ∀ x ∈ M j, lo ≤ x + c j ∧ x + c j ≤ hi) : AutomorphyLifting.X.IsCrystallineWeightsIn N lo hi k P (TensorProductLifting.tw ρ κ) := by
  have hL := PadicHodge.local_admissibility_laws p
  have locr : PadicHodge.Loc p k P (TensorProductLifting.tw ρ κ) := UnitarySimilitudeShimura.Cr.loc_of cρ.1 (CrystallineTwistLimits.rep_tw hρ hκ)
  have tq : ∀ j, ∀ g ∈ PadicHodge.localGaloisComap j k P, (localPullbackRep j (TensorProductLifting.tw ρ κ) g).val = (localPullbackRep j (r1 κ) g).val 0 0 • (localPullbackRep j ρ g).val :=
    fun j g hg => pull_tw (CrystallineTwistLimits.val_tw ρ κ _)
  have cr : ∀ j, PadicHodge.Ind j P → PadicHodge.Crys (PadicHodge.localGaloisComap j k P) (localPullbackRep j (TensorProductLifting.tw ρ κ)) := fun j hj =>
    tw_crys hL (tq j) (cρ.2 j hj) (cκ.2 j hj)
  have cw : ∀ j, PadicHodge.Ind j P → PerfectRingCohomology.IsCrystallineWithWeights (PadicHodge.localGaloisComap j k P) (localPullbackRep j (TensorProductLifting.tw ρ κ)) (Set.Icc lo hi) := fun j hj => by
    have Hρ := hL.hodgeTateOfDeRham _ _ _ (dρ.2 j hj).1
    have Hq := hL.hodgeTateOfDeRham _ _ _ (dκ.2 j hj).1
    have T := hL.tens N 1 _ _ _ _ (up_tens (tq j))
    refine ⟨cr j hj, ?_⟩
    refine (UnitarySimilitudeShimura.Cr.CW_reindex (e1 N) (τ := up (localPullbackRep j (TensorProductLifting.tw ρ κ))) (S := Set.Icc lo hi) (fun g _ => up_val _ g)
      ⟨T.1 (cρ.2 j hj) (cκ.2 j hj), fun γ i hi' => ?_⟩).2
    have t := (T.2.2 Hρ Hq).2 γ _ _ (PadicHodge.deRhamWithHodgeTateWeights.ht dρ hj γ) (PadicHodge.deRhamWithHodgeTateWeights.ht dκ hj γ)
    rw [← t i, Multiset.count_ne_zero] at hi'
    obtain ⟨x, hx, hy⟩ := Multiset.mem_bind.1 hi'
    have hy' : i = x + c ((γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j) := by simpa using hy
    rw [hy']
    exact hb _ (LarsenPink.Ind.gal hj γ) x hx
  obtain ⟨Q, hQ⟩ := PadicHodge.exists_deRham_weights hL (k := k) (P := P) (ρ := TensorProductLifting.tw ρ κ) ⟨locr.1, locr.2.1, locr.2.2.1⟩ (fun j hj => hL.cris_dR _ _ _ (cr j hj))
  refine ⟨⟨locr, cr⟩, Q, hQ, fun j hj x hx => ?_⟩
  have := (cw j hj).2 1 x (by
    rw [← (hQ.2 j hj).2 x, Multiset.count_ne_zero]
    exact hx)
  exact this

theorem eval_tw {D : Set G} (κ : G → (Ol p)ˣ) (f : D → Ol p) (Q : MvPolynomial D (Ol p)) :
    MvPolynomial.eval (fun g : D => ((κ g : (Ol p)ˣ) : Ol p) * f g) Q =
      MvPolynomial.eval f (MvPolynomial.bind₁ (fun g : D => MvPolynomial.C ((κ g : (Ol p)ˣ) : Ol p) * MvPolynomial.X g) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add a b ha hb => simp [ha, hb]
  | mul_X a g h => simp [h]
end FramedDeformation.CrystallineBox.CharacterTwistIntoBox
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp coE CP Hecke chC rhoB)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.CrystallineBox.TwistedLimitFamily
open _root_.Crystallinity _root_.Crystallinity.CrystallineWeightTwist _root_.Crystallinity.WeightCharacterTwist FramedDeformation.CrystallineBox.CharacterTwistIntoBox
open PadicHodge (localPullbackRep)
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ}

def Fam (ι : Ql p ≃+* ℂ) {n : ℕ} (a : (k →+* ℂ) → Fin (n + 1) → ℤ) (P : Ideal Zb) (r : Rep (n + 1) (Ol p)) : Prop :=
  ∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (ρ : J → Rep (n + 1) (Ol p)) (D : Set G), D ⊆ Gal k ∧ (Gal k : Set G) ⊆ closure D ∧
    (∀ j, IsRep (Gal k) (ρ j) ∧ _root_.Crystallinity.IsCrystallineInWeightRange ι a P (ρ j)) ∧ ∀ Q : MvPolynomial D (Ol p),
      (∀ j, MvPolynomial.eval (fun g : D => (ρ j g).val.trace) Q = 0) →
      (p : Ol p) ^ m ∣ MvPolynomial.eval (fun g : D => (r g).val.trace) Q

theorem side (hMU : CharactersUnramifiedAtPlaces) (hEX : ExistsHeckeCharacter) (hLim : CrystallineSemisimpleLimit) {n M : ℕ} {a : (k →+* ℂ) → Fin (n + 1) → ℤ} {r : Rep (n + 1) (Ol p)}
    {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (unr : UnitaryLift.Unr k) (hw : w ∈ ovP k p) (nM : n ≤ M)
    (cj : ∀ τ i, a (ComplexEmbedding.conjugate τ) i = -a τ i.rev) (hr : IsRep (Gal k) r) (hs : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r))
    (hm : Fam ι a v.P r) (t : CP k → ℤ) (ht : ∀ i, 0 ≤ a (coE i) (Fin.last n) + t i ∧ a (coE i) 0 + t i + n ≤ M) :
    PadicHodge.cris (n + 1) p k v.P r ∧ ∀ M', PadicHodge.deRhamWithHodgeTateWeights (n + 1) p k v.P r M' → ∀ j, PadicHodge.Ind j v.P → ∀ h ∈ M' j, ∀ i,
      (ι.toRingHom.comp (j.comp (algebraMap k Qb)) = coE i → 0 ≤ h + t i ∧ h + t i ≤ M) ∧
      (ι.toRingHom.comp (j.comp (algebraMap k Qb)) = ComplexEmbedding.conjugate (coE i) →
        0 ≤ h - t i + ((M : ℤ) - n) ∧ h - t i + ((M : ℤ) - n) ≤ M) := by
  have hpv : (p : Zb) ∈ v.P := by
    have : (p : 𝓞 k) ∈ w.asIdeal := hw
    rw [v.ov, Ideal.mem_comap] at this
    simpa using this
  obtain ⟨κ, an, rκ, cκ, dκ, a0, a1⟩ := exists_character_hodgeTate_numbers hMU hEX ι unr v hw t (M - n)
  have tw := TowerInductionStep.tw_isTw r (Gal k) κ
  have B : AutomorphyLifting.X.IsCrystallineWeightsIn (n + 1) 0 M k v.P (TensorProductLifting.tw r κ) := hLim p (n + 1) 0 M k v.P (TensorProductLifting.tw r κ) (by positivity) v.max hpv
    (CrystallineTwistLimits.rep_tw hr rκ) (TowerInductionStep.semi_tw tw hs) (fun m => by
      obtain ⟨J, fJ, ρ, D, hD, hcl, hρ, hQ⟩ := hm m
      refine ⟨J, fJ, fun j => TensorProductLifting.tw (ρ j) κ, D, hD, hcl, fun j => ⟨CrystallineTwistLimits.rep_tw (hρ j).1 rκ, ?_⟩, fun Q hQ' => ?_⟩
      · obtain ⟨cρ, M₀, dρ, hb⟩ := (hρ j).2
        refine box_tw (hρ j).1 rκ cρ dρ cκ dκ fun x hx h hh => ?_
        have hb' := hb x hx h hh
        obtain ⟨i, e | e⟩ := TwistInfinitesimalCharacter.emb_cases' (ι.toRingHom.comp (x.comp (algebraMap k Qb)))
        · have := ht i
          rw [e] at hb' ⊢
          rw [bt_coE_zero, a0, mul_zero, add_zero]
          constructor <;> omega
        · have := ht i
          rw [e] at hb' ⊢
          rw [bt_conjugate_coE_zero_eq_neg, a1, mul_one, Nat.cast_sub nM]
          rw [cj (coE i) (Fin.last n), cj (coE i) 0, Fin.rev_last, Fin.rev_zero] at hb'
          constructor <;> omega
      · have e : ∀ (s : Rep (n + 1) (Ol p)), (fun g : D => (TensorProductLifting.tw s κ g).val.trace) =
            fun g : D => ((κ g : (Ol p)ˣ) : Ol p) * (s g).val.trace := fun s => funext fun g => CrystallineTwistLimits.tr_tw s κ g
        simp only [e, eval_tw] at hQ' ⊢
        exact hQ _ hQ')
  have U := crystalline_of_twist (c := fun j => bt t (ι.toRingHom.comp (j.comp (algebraMap k Qb))) 0 +
    ((M - n : ℕ) : ℤ) * an (ι.toRingHom.comp (j.comp (algebraMap k Qb)))) hr cκ dκ tw B
  refine ⟨U.1, fun M' hM j hj h hh i => ⟨fun e => ?_, fun e => ?_⟩⟩
  · have := U.2 M' hM j hj h hh
    simp only [e, bt_coE_zero, a0, mul_zero, add_zero] at this
    exact this
  · have := U.2 M' hM j hj h hh
    simp only [e, bt_conjugate_coE_zero_eq_neg, a1, mul_one] at this
    rw [Nat.cast_sub nM] at this
    constructor <;> [have := this.1; have := this.2] <;> omega
end FramedDeformation.CrystallineBox.TwistedLimitFamily
namespace FramedDeformation.CrystallineBox
open TwistedLimitFamily
open PadicHodge (localPullbackRep)
theorem crystallineWeightLimitOf_holds : CrystallineWeightLimitOf := by
  intro hMU hEX hLim k _ _ p _ ι n a r w v unr hw anti cj hr hs hm
  let M : ℕ := n + ∑ τ, (a τ 0 - a τ (Fin.last n)).toNat
  have nM : n ≤ M := Nat.le_add_right _ _
  have hb : ∀ τ, a τ 0 - a τ (Fin.last n) + n ≤ M := fun τ => by
    have h1 : (a τ 0 - a τ (Fin.last n)).toNat ≤ ∑ τ, (a τ 0 - a τ (Fin.last n)).toNat :=
      Finset.single_le_sum (f := fun τ => (a τ 0 - a τ (Fin.last n)).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ τ)
    have h2 := Int.self_le_toNat (a τ 0 - a τ (Fin.last n))
    show _ ≤ ((n + ∑ τ, (a τ 0 - a τ (Fin.last n)).toNat : ℕ) : ℤ)
    omega
  have s1 := side hMU hEX hLim v unr hw nM cj hr hs hm (fun i => -a (coE i) (Fin.last n))
    (fun i => by
      have := hb (coE i)
      constructor <;> omega)
  have s2 := side hMU hEX hLim v unr hw nM cj hr hs hm (fun i => (M : ℤ) - n - a (coE i) 0)
    (fun i => by
      have := hb (coE i)
      constructor <;> omega)
  have hL := PadicHodge.local_admissibility_laws p
  have ex : ∀ j, ∃ Q, PadicHodge.Ind j v.P → PadicHodge.HasHT (PadicHodge.localGaloisComap j k v.P) (localPullbackRep j r) 1 Q := fun j => by
    by_cases hj : PadicHodge.Ind j v.P
    · obtain ⟨Q, -, hQ⟩ := (hL.hodgeTateOfDeRham _ _ _ (hL.cris_dR _ _ _ (s1.1.2 j hj))).2 1
      exact ⟨Q, fun _ => hQ⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose Q hQ using ex
  have dR : PadicHodge.deRhamWithHodgeTateWeights (n + 1) p k v.P r Q := ⟨s1.1.1, fun j hj => ⟨hL.cris_dR _ _ _ (s1.1.2 j hj), hQ j hj⟩⟩
  refine ⟨s1.1, Q, dR, fun j hj h hh => ?_⟩
  obtain ⟨i, e | e⟩ := TwistInfinitesimalCharacter.emb_cases' (ι.toRingHom.comp (j.comp (algebraMap k Qb)))
  · have A := (s1.2 Q dR j hj h hh i).1 e
    have B := (s2.2 Q dR j hj h hh i).1 e
    rw [e]
    constructor <;> omega
  · have A := (s1.2 Q dR j hj h hh i).2 e
    have B := (s2.2 Q dR j hj h hh i).2 e
    rw [e, cj (coE i) (Fin.last n), cj (coE i) 0, Fin.rev_last, Fin.rev_zero]
    constructor <;> omega
end FramedDeformation.CrystallineBox
end
end
