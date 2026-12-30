import Gln.Reciprocity.RegularWeight.Families.LimitPoints.FrameAndPoint
import Gln.Reciprocity.RegularWeight.Families.MonomialModules.PointExistenceStatements
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CompletionEndomorphism
theorem norm_le_one_iff_valued_le_one₆ {L : Type} [Field L] [NumberField L] {w : Pl L} (x : Fv L w) : ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 :=
  Valued.toNormedField.norm_le_one_iff
theorem exPi {L : Type} [Field L] [NumberField L] (w : Pl L) :
    ∃ π : L, π ≠ 0 ∧ ‖(algebraMap L (Fv L w) π)‖ < 1 := by
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  refine ⟨algebraMap (𝓞 L) L r, by simpa using hr0, ?_⟩
  rw [Valued.toNormedField.norm_lt_one_iff]
  have h1 := (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) w r).2 hr
  have h2 := IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' (K := L) w (algebraMap (𝓞 L) L r)
  exact h2 ▸ h1
theorem completion_ringHom_eq_id {L : Type} [Field L] [NumberField L] {w : Pl L} (σ : Fv L w →+* Fv L w)
    (hL : ∀ x : L, σ (algebraMap L _ x) = algebraMap L _ x) (hv : ∀ x, Valued.v x ≤ 1 → Valued.v (σ x) ≤ 1) :
    ∀ x, σ x = x := by
  obtain ⟨π, hπ0, hπ1⟩ := exPi w
  set p : Fv L w := algebraMap L _ π with hp
  have hp0 : p ≠ 0 := by simpa [hp] using hπ0
  have hpn : 0 < ‖p‖ := norm_pos_iff.2 hp0
  have key : ∀ (n : ℕ) (x : Fv L w), ‖x‖ ≤ ‖p‖ ^ n → ‖σ x‖ ≤ ‖p‖ ^ n := by
    intro n x hx
    have hy : ‖x / p ^ n‖ ≤ 1 := by
      rw [norm_div, norm_pow, div_le_one (pow_pos hpn n)]; exact hx
    have h1 := (norm_le_one_iff_valued_le_one₆ _).2 (hv _ ((norm_le_one_iff_valued_le_one₆ _).1 hy))
    have e1 : x = p ^ n * (x / p ^ n) := by field_simp
    rw [e1, map_mul, map_pow, hp, hL, ← hp, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) n) h1
  have hc : Continuous σ := by
    refine continuous_of_continuousAt_zero σ ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hπ1
    refine ⟨‖p‖ ^ n, pow_pos hpn n, fun x hx => ?_⟩
    rw [dist_zero_right] at hx
    rw [map_zero, dist_zero_right]
    exact lt_of_le_of_lt (key n x hx.le) hn
  intro x
  exact congrFun ((IsDedekindDomain.HeightOneSpectrum.denseRange_algebraMap L w).equalizer hc continuous_id (funext hL)) x
section cmp
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
open UnitaryLift (cP)
theorem fixF {m : ℕ} {w w' : Pl L} (h : w = w') (ψ : Fv L w →+* Fv L w')
    (hL : ∀ x : L, ψ (algebraMap L _ x) = algebraMap L _ x) (hv : ∀ x, Valued.v x ≤ 1 → Valued.v (ψ x) ≤ 1)
    (g : ArithmeticGroupCohomology.GLa L m) (a b : Fin m) : ψ ((ArithmeticGroupCohomology.localComponentGL w g).val a b) = (ArithmeticGroupCohomology.localComponentGL w' g).val a b := by
  subst h; rw [completion_ringHom_eq_id ψ hL hv]
theorem completionHom_eq_conjugation {w w' : Pl L} (hc : cP w = w') (ψ : Fv L w →+* Fv L w')
    (hL : ∀ x : L, ψ (algebraMap L _ x) = algebraMap L _ (star x)) (hv : ∀ x, Valued.v x ≤ 1 → Valued.v (ψ x) ≤ 1)
    (y : Fv L w) : ψ y = UnitaryLift.cL hc y := by
  have hc' : cP w' = w := by rw [← hc]; exact UnitaryLift.conjPlace_conjPlace₆ w
  have e := completion_ringHom_eq_id ((UnitaryLift.cL hc').comp ψ) (fun x => by
      rw [RingHom.comp_apply, hL]
      show DefiniteUnitaryGroup.cw _ hc' _ = _
      rw [DefiniteUnitaryGroup.cw_algebraMap_eq_algebraMap_star]; simp)
    (fun x hx => by
      rw [RingHom.comp_apply]
      show Valued.v (DefiniteUnitaryGroup.cw _ hc' _) ≤ 1
      rw [DefiniteUnitaryGroup.valuation_localConj]; exact hv x hx) y
  rw [RingHom.comp_apply] at e
  have e2 := UnitaryLift.cL_cL hc' hc rfl (ψ y)
  rw [e] at e2
  exact e2.symm
theorem conjLocal_component_congr {m : ℕ} {w w₁ w₂ : Pl L} (e : w₁ = w₂) (h₁ : cP w₁ = w) (h₂ : cP w₂ = w) (g : ArithmeticGroupCohomology.GLa L m) (a b : Fin m) :
    UnitaryLift.cL h₁ ((ArithmeticGroupCohomology.localComponentGL w₁ g).val a b) = UnitaryLift.cL h₂ ((ArithmeticGroupCohomology.localComponentGL w₂ g).val a b) := by
  subst e; rfl
end cmp
section jg
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
open UnitaryLift (cP)
theorem doubled_embedding_component {l : ℕ} [Fact l.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[l] E] {m : ℕ}
    (LA Lc : LocalDataAtPrime l O E) (pa : LA.V → Pl L) (κa : ∀ v, LA.K v ≃+* Fv L (pa v))
    (hint : ∀ v x, x ∈ LA.Ov v ↔ Valued.v (κa v x) ≤ 1)
    (j : ArithmeticGroupCohomology.GLa L m →* LA.G m) (hj : ∀ g v a b, κa v ((j g v).val a b) = (ArithmeticGroupCohomology.localComponentGL (pa v) g).val a b)
    (pv : Lc.V → Pl L) (κ : ∀ v, Lc.K v ≃+* Fv L (pv v)) (hint' : ∀ v x, x ∈ Lc.Ov v ↔ Valued.v (κ v x) ≤ 1)
    (I : LocalDataIso LA Lc.dbl) (hpv : ∀ v, pa (I.pv (v, false)) = pv v ∧ pa (I.pv (v, true)) = cP (pv v))
    (hκ : ∀ v (x : L), κ v (I.fk (v, false) ((κa _).symm (algebraMap L _ x))) = algebraMap L _ x ∧
      κ v (I.fk (v, true) ((κa _).symm (algebraMap L _ x))) = algebraMap L _ (star x))
    (jG : ArithmeticGroupCohomology.GLa L m →* Lc.dbl.G m)
    (h1 : ∀ g v a b, (jG g (v, false)).val a b = (κ v).symm ((ArithmeticGroupCohomology.localComponentGL (pv v) g).val a b))
    (h2 : ∀ g v a b, κ v ((jG g (v, true)).val a b) = UnitaryLift.cL (UnitaryLift.conjPlace_conjPlace₆ (pv v)) ((ArithmeticGroupCohomology.localComponentGL (cP (pv v)) g⁻¹).val b.rev a.rev)) :
    ∀ g v a b, (jG g v).val a b = if v.2 = true then I.fk v ((j g (I.pv v))⁻¹.val b.rev a.rev) else I.fk v ((j g (I.pv v)).val a b) := by
  intro g v a b
  obtain ⟨v, c⟩ := v
  have hv : ∀ c : Bool, ∀ x, Valued.v x ≤ 1 → Valued.v ((((κ v).toRingHom.comp (I.fk (v, c)).toRingHom).comp
      (κa (I.pv (v, c))).symm.toRingHom) x) ≤ 1 := by
    intro c x hx
    have h3 : (κa (I.pv (v, c))).symm x ∈ LA.Ov (I.pv (v, c)) := (hint _ _).2 (by simpa using hx)
    have h4 := (I.ov (v, c) _).2 h3
    exact (hint' v _).1 h4
  cases c
  · simp only [Bool.false_eq_true, if_false]
    apply (κ v).injective
    rw [h1, RingEquiv.apply_symm_apply]
    have e := fixF (hpv v).1 (((κ v).toRingHom.comp (I.fk (v, false)).toRingHom).comp (κa (I.pv (v, false))).symm.toRingHom)
      (fun x => by simpa using (hκ v x).1) (hv false) g a b
    rw [← hj] at e
    simpa using e.symm
  · simp only [if_true]
    apply (κ v).injective
    rw [h2]
    have hc : cP (pa (I.pv (v, true))) = pv v := by rw [(hpv v).2]; exact UnitaryLift.conjPlace_conjPlace₆ _
    have e := completionHom_eq_conjugation hc (((κ v).toRingHom.comp (I.fk (v, true)).toRingHom).comp (κa (I.pv (v, true))).symm.toRingHom)
      (fun x => by simpa using (hκ v x).2) (hv true) (κa _ ((j g⁻¹ (I.pv (v, true))).val b.rev a.rev))
    have e' : (j g (I.pv (v, true)))⁻¹ = j g⁻¹ (I.pv (v, true)) := by rw [map_inv]; rfl
    rw [e']
    rw [conjLocal_component_congr (hpv v).2.symm (UnitaryLift.conjPlace_conjPlace₆ (pv v)) hc]
    rw [← hj, ← e]
    exact congrArg (fun y => κ v (I.fk (v, true) y)) ((κa _).symm_apply_apply _)
end jg
end CompletionEndomorphism
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace StandardPatchingPackage
theorem eqvStd (O : Type) [CommRing O] (q m : ℕ) : Eqv (cStd O q m) := by
  intro n w z a
  have hz : (w • z).1 = z.1 := rfl
  simp only [cStd, hz]
  split_ifs with h
  · rw [AddMonoidAlgebra.mapDomain_single]
    congr 1
    funext y
    simp only [Pi.single_apply, inv_smul_eq_iff]
  · simp

theorem tameFree {F : Type} [Field F] [NumberField F] {l q m : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {ℋ Z : Type}
    [Group ℋ] [MulAction ℋ Z] (𝒬 : GlobalLevelData Λ m ℋ) (hf : ∀ (a b : ℋ) (z : Z), a • z = b • z → a = b) : 𝒬.Tame Z := by
  intro n z k hk x hx e
  have h1 := hf _ _ _ e
  have hp : (𝒬.D n).p x = 1 := Subgroup.mem_bot.1 hx.2
  have : k = 1 := by rw [← (𝒬.D n).pj k, h1, hp]
  subst this
  refine ⟨1, Nat.coprime_one_left _, fun i a b => ?_⟩
  simp

theorem adelicGLBiSet_smul_free (L : Fld) [NumberField L] (m : ℕ) : ∀ (a b : GLa L m) (z : AdelicGLBiSet L m), a • z = b • z → a = b :=
  fun a b z e => inv_injective (mul_left_cancel (a := (show GLa L m from z)) e)

theorem adelicGLBiSet_smulCommClass (L : Fld) [NumberField L] (m : ℕ) : SMulCommClass (GLq L m) (GLa L m) (AdelicGLBiSet L m) :=
  ⟨fun γ h z => (mul_assoc (ArithmeticGroupCohomology.rationalToAdelicGL₅ L m γ) (show GLa L m from z) h⁻¹).symm⟩

theorem maxLe {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] (g : A →+* B) (hg : Function.Surjective g) :
    maximalIdeal A ≤ (maximalIdeal B).comap g := by
  have := IsLocalHom.of_surjective g hg
  intro x hx
  exact map_nonunit g x hx

section tor
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
theorem dict_map_t0_eq_tor_natCast {O' : Subring E} {LB : LocalDataAtP O'} {LC : LocalDataAtPrime p O E} (D : PhiModuleTheory.D.LocalDataDictionary O' LB LC) :
    (D.φ ⟨LB.t0, LB.t0_mem⟩ : LC.G LB.m) = LC.tor fun _ i => ((LB.m - 1 - i.val : ℕ) : ℤ) := by
  funext v
  apply Units.ext
  ext i j
  rw [D.φ_eq]
  show ((D.op (Matrix.diagonal (fun i : Fin LB.m => LB.ϖp ^ (LB.m - 1 - (i : ℕ))) i j) v : LC.Ov v) : LC.K v) = Matrix.diagonal _ i j
  by_cases h : i = j
  · subst h
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, map_pow, Pi.pow_apply, zpow_natCast, Units.val_pow_eq_pow_val, ← D.op_ϖ]
    simp
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h, map_zero]; rfl
theorem dict_map_t0_eq_tor_int {O' : Subring E} {LB : LocalDataAtP O'} {LC : LocalDataAtPrime p O E} (D : PhiModuleTheory.D.LocalDataDictionary O' LB LC) :
    (D.φ ⟨LB.t0, LB.t0_mem⟩ : LC.G LB.m) = LC.tor fun _ k => (LB.m : ℤ) - 1 - k.val := by
  rw [dict_map_t0_eq_tor_natCast]
  congr 1
  funext v k
  have := k.2
  omega
theorem exists_eq_torus_of_antitone {O' : Subring E} {LB : LocalDataAtP O'} {LC : LocalDataAtPrime p O E} (D : PhiModuleTheory.D.LocalDataDictionary O' LB LC) (x : LC.V → Fin LB.m → ℤ)
    (hx : ∀ v, Antitone (x v) ∧ 0 ≤ x v) : ∃ δ : LB.IwahoriTorusMonoid, (D.φ δ : LC.G LB.m) = LC.tor x := by
  let d : Fin LB.m → LB.Op := fun i => D.op.symm fun v => D.op LB.ϖp v ^ (x v i).toNat
  let k : ℕ := Finset.univ.sup fun y : LC.V × Fin LB.m => (x y.1 y.2).toNat
  have hm : Matrix.diagonal d ∈ LB.IwahoriTorusMonoid := by
    refine Submonoid.subset_closure (Or.inr ⟨d, k, fun i j h => ?_, fun i => ?_, rfl⟩)
    · refine map_dvd D.op.symm (pi_dvd_iff.2 fun v => pow_dvd_pow _ ?_)
      exact Int.toNat_le_toNat ((hx v).1 h)
    · have e : LB.ϖp ^ k = D.op.symm fun v => D.op LB.ϖp v ^ k := by
        apply D.op.injective
        rw [RingEquiv.apply_symm_apply, map_pow]; rfl
      rw [e]
      refine map_dvd D.op.symm (pi_dvd_iff.2 fun v => pow_dvd_pow _ ?_)
      exact Finset.le_sup (f := fun y : LC.V × Fin LB.m => (x y.1 y.2).toNat) (Finset.mem_univ (v, i))
  refine ⟨⟨_, hm⟩, ?_⟩
  funext v
  apply Units.ext
  ext i j
  rw [D.φ_eq]
  show ((D.op (Matrix.diagonal d i j) v : LC.Ov v) : LC.K v) = Matrix.diagonal _ i j
  by_cases h : i = j
  · subst h
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    have e : x v i = ((x v i).toNat : ℤ) := (Int.toNat_of_nonneg ((hx v).2 i)).symm
    rw [e, zpow_natCast, Units.val_pow_eq_pow_val, ← D.op_ϖ]
    simp only [d, RingEquiv.apply_symm_apply]
    simp
  · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h, map_zero]; rfl
end tor
theorem partialSum_nonneg_of_domLe {m : ℕ} {b a : Fin m → ℤ} (h : PhiModuleTheory.O.DomLe b a) (k : ℕ) :
    0 ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin m => x.val < k), (b x.rev - a x.rev) := by
  have e1 : ∑ x ∈ Finset.univ.filter (fun x : Fin m => x.val < k), (b x.rev - a x.rev) =
      ∑ y ∈ Finset.univ.filter (fun y : Fin m => y.rev.val < k), (b y - a y) := by
    refine Finset.sum_equiv Fin.revPerm (fun x => ?_) fun x _ => rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply, Fin.rev_rev]
  have e2 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin m => y.rev.val < k) fun y => b y - a y
  have e3 : ∑ y, (b y - a y) = 0 := by rw [Finset.sum_sub_distrib, h.1, sub_self]
  have e4 : ∑ y ∈ Finset.univ.filter (fun y : Fin m => ¬ y.rev.val < k), (b y - a y) ≤ 0 := by
    by_cases hk : k < m
    · have e5 : Finset.univ.filter (fun y : Fin m => ¬ y.rev.val < k) =
          Finset.univ.filter (· ≤ (⟨m - 1 - k, by omega⟩ : Fin m)) := by
        ext y
        have := y.2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_rev, Fin.le_def]
        omega
      rw [e5, Finset.sum_sub_distrib]
      exact sub_nonpos.2 (h.2 _)
    · rw [Finset.filter_eq_empty_iff.2 fun y _ hy => hy (by have := y.rev.2; omega)]
      simp
  rw [e1]
  omega
theorem prodCmp {F K ι V : Type} [Field F] [Field K] [Fintype ι] (c : F →+* K) {m : ℕ} (pl : ι → V) (t : ι → F) (lam i : ι → Fin m → ℤ)
    (w : V) (k : ℕ) (h : ∀ e, PhiModuleTheory.O.DomLe (i e) (lam e)) :
    c (∏ e, t e ^ (∑ x : Fin m, (i e x.rev - lam e x.rev) * (if pl e = w ∧ x.val < k then (1 : ℤ) else 0)).toNat) =
      ∏ e ∈ Finset.univ.filter (fun e => pl e = w), c (t e) ^
        (∑ a ∈ Finset.univ.filter (fun a : Fin m => a.val < k), (i e a.rev - lam e a.rev)) := by
  rw [map_prod, Finset.prod_filter]
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases he : pl e = w
  · have e1 : ∑ x : Fin m, (i e x.rev - lam e x.rev) * (if pl e = w ∧ x.val < k then (1 : ℤ) else 0) =
        ∑ a ∈ Finset.univ.filter (fun a : Fin m => a.val < k), (i e a.rev - lam e a.rev) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x.val < k <;> simp [he, hx]
    rw [if_pos he, e1, map_pow, ← zpow_natCast, Int.toNat_of_nonneg (partialSum_nonneg_of_domLe (h e) k)]
  · simp [he]
theorem isCoeffBaseChange_comp₂ {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ} {ℋ : Type} [Group ℋ]
    (𝒬 : GlobalLevelData Λ m ℋ) {A A' A'' : Type} [CommRing A] [CommRing A'] [CommRing A''] {J : Ideal A} {J' : Ideal A'} {J'' : Ideal A''}
    {f : A →+* A'} {g : A' →+* A''} {h : A →+* A''} {ρ ρ'} (h1 : 𝒬.IsCoeffBaseChange J J' f ρ) (h2 : 𝒬.IsCoeffBaseChange J' J'' g ρ') (e : ∀ a, g (f a) = h a) :
    𝒬.IsCoeffBaseChange J J'' h fun n => (ρ' n).comp (ρ n) := by
  intro n
  obtain ⟨r, a1, a2, a3, a4⟩ := h1 n
  obtain ⟨r', b1, b2, b3, b4⟩ := h2 n
  refine ⟨r'.comp r, fun x => ?_, fun a => ?_, fun i => ?_, fun z => ⟨?_, ?_⟩⟩
  · rw [RingHom.comp_apply, RingHom.comp_apply, b1, a1]
  · rw [RingHom.comp_apply, a2, b2, e]
  · rw [RingHom.comp_apply, a3, b3]
  · rw [RingHom.comp_apply, (a4 z).1, (b4 z).1]
  · rw [RingHom.comp_apply, (a4 z).2, (b4 z).2]
section mp
variable {σ K : Type} [CommRing K] {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] {ρ : ∀ n, R n →+* R' n}
  {ζ : (∀ n, MvPolynomial σ (R n)) →+* K} {ζ' : (∀ n, MvPolynomial σ (R' n)) →+* K}
theorem mpX (h : ζ'.comp (piMvPolynomialMap σ ρ) = ζ) (t : σ) : ζ' (fun _ => MvPolynomial.X t) = ζ fun _ => MvPolynomial.X t := by
  rw [← h, RingHom.comp_apply]
  exact congrArg ζ' (funext fun n => (MvPolynomial.map_X (ρ n) t).symm)
theorem mpC (h : ζ'.comp (piMvPolynomialMap σ ρ) = ζ) (r : ∀ n, R n) : ζ' (cR σ fun n => ρ n (r n)) = ζ (cR σ r) := by
  rw [← h, RingHom.comp_apply]
  exact congrArg ζ' (funext fun n => (MvPolynomial.map_C (ρ n) (r n)).symm)
end mp
theorem goodB_constantCoeff_C {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] {ϖ : OE E} (hO : CoefficientRingConditions l (OE E) E ϖ) :
    CompleteLocalCoefficient (OE E) (PowerSeries.constantCoeff (PowerSeries.C ϖ)) := by
  rw [PowerSeries.constantCoeff_C]
  exact ⟨inferInstance, hO.cpl, hO.fin, hO.irr.not_isUnit, mem_nonZeroDivisors_of_ne_zero hO.irr.ne_zero⟩
theorem pkI {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ} {ℋ : Type} [Group ℋ]
    {𝒬 : GlobalLevelData Λ m ℋ} {O A Γ Z : Type} [CommRing O] [CommRing A] [Algebra O A] [Group Γ] [MulAction ℋ Z]
    [MulAction Γ Z] {J : Ideal A} {h : ℕ} {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} (Pk : CochainPackage 𝒬 J Γ Z η c) :
    Pk.𝒟.I = J := by rw [Pk.hD.I, Pk.hE.I, Pk.hC.I]
end StandardPatchingPackage
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace IwahoriEntryCriterion
section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
def Ent (L : LocalDataAtPrime p O E) {N : ℕ} (v : L.V) (g : GL (Fin N) (L.K v)) : Prop :=
  ∀ i j, g.val i j ∈ L.Ov v ∧ (j < i → g.val i j * ((L.ϖ v)⁻¹ : (L.K v)ˣ) ∈ L.Ov v)
def IwahoriEntryCharacterisation (L : LocalDataAtPrime p O E) (N : ℕ) : Prop := ∀ g, g ∈ L.SemilocalIwahoriSubgroup N ↔ ∀ v i j, (g v).val i j ∈ L.Ov v ∧ (g v)⁻¹.val i j ∈ L.Ov v ∧
    (j < i → (g v).val i j * ((L.ϖ v)⁻¹ : (L.K v)ˣ) ∈ L.Ov v)
theorem mem_iwahori_iff_entries {L : LocalDataAtPrime p O E} {N : ℕ} (h : IwahoriEntryCharacterisation L N) (g : L.G N) : g ∈ L.SemilocalIwahoriSubgroup N ↔ ∀ v, Ent L v (g v) ∧ Ent L v (g⁻¹ v) := by
  constructor
  · intro hg v
    have h1 := (h g).1 hg v
    have h2 := (h g⁻¹).1 (inv_mem hg) v
    exact ⟨fun i j => ⟨(h1 i j).1, (h1 i j).2.2⟩, fun i j => ⟨(h2 i j).1, (h2 i j).2.2⟩⟩
  · intro hg
    exact (h g).2 fun v i j => ⟨((hg v).1 i j).1, ((hg v).2 i j).1, ((hg v).1 i j).2⟩
theorem map_mul_inv_uniformizer_mem_iff {L L' : LocalDataAtPrime p O E} (I : LocalDataIso L L') (v : L'.V) (x : L.K (I.pv v)) :
    I.fk v x * ((L'.ϖ v)⁻¹ : (L'.K v)ˣ) ∈ L'.Ov v ↔ x * ((L.ϖ (I.pv v))⁻¹ : (L.K (I.pv v))ˣ) ∈ L.Ov (I.pv v) := by
  rw [← I.ov, map_mul, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, map_inv₀, I.un]
theorem ent_iff_of_entries_eq {L L' : LocalDataAtPrime p O E} (I : LocalDataIso L L') {N : ℕ} (v : L'.V) (g : GL (Fin N) (L.K (I.pv v))) (g' : GL (Fin N) (L'.K v))
    (h : ∀ a b, g'.val a b = I.fk v (g.val a b)) : Ent L' v g' ↔ Ent L (I.pv v) g := by
  unfold Ent
  simp only [h, I.ov, map_mul_inv_uniformizer_mem_iff]
theorem ent_iff_of_entries_eq_antitranspose {L L' : LocalDataAtPrime p O E} (I : LocalDataIso L L') {N : ℕ} (v : L'.V) (g : GL (Fin N) (L.K (I.pv v))) (g' : GL (Fin N) (L'.K v))
    (h : ∀ a b, g'.val a b = I.fk v (g.val b.rev a.rev)) : Ent L' v g' ↔ Ent L (I.pv v) g := by
  unfold Ent
  simp only [h, I.ov, map_mul_inv_uniformizer_mem_iff]
  constructor
  · intro H i j
    have := H j.rev i.rev
    simpa only [Fin.rev_rev, Fin.rev_lt_rev] using this
  · intro H i j
    have := H j.rev i.rev
    simpa only [Fin.rev_lt_rev] using this
theorem mem_iwahori_iff_of_transport {L L' : LocalDataAtPrime p O E} (I : LocalDataIso L L') {N : ℕ} (h : IwahoriEntryCharacterisation L N) (h' : IwahoriEntryCharacterisation L' N) {Γ : Type} [Group Γ] (j : Γ →* L.G N)
    (j' : Γ →* L'.G N) (T : L'.V → Prop) [DecidablePred T]
    (hf : ∀ g v a b, (j' g v).val a b = if T v then I.fk v ((j g (I.pv v))⁻¹.val b.rev a.rev) else I.fk v ((j g (I.pv v)).val a b))
    (g : Γ) : j' g ∈ L'.SemilocalIwahoriSubgroup N ↔ j g ∈ L.SemilocalIwahoriSubgroup N := by
  rw [mem_iwahori_iff_entries h, mem_iwahori_iff_entries h', ← I.pv.forall_congr_right]
  refine forall_congr' fun v => ?_
  rw [← map_inv j']
  by_cases hT : T v
  · rw [ent_iff_of_entries_eq_antitranspose I v ((j g)⁻¹ (I.pv v)) (j' g v) fun a b => by rw [hf, if_pos hT]; rfl,
      ent_iff_of_entries_eq_antitranspose I v (j g (I.pv v)) (j' g⁻¹ v) fun a b => by rw [hf, if_pos hT, map_inv, Pi.inv_apply, inv_inv]]
    exact and_comm
  · rw [ent_iff_of_entries_eq I v (j g (I.pv v)) (j' g v) fun a b => by rw [hf, if_neg hT],
      ent_iff_of_entries_eq I v ((j g)⁻¹ (I.pv v)) (j' g⁻¹ v) fun a b => by rw [hf, if_neg hT, map_inv]]
end
theorem exAnti {V : Type} {m : ℕ} (b : IxG V m) (v : V × Bool) : Antitone (exG b v) := by
  intro i j hij
  have h : i.val ≤ j.val := hij
  rcases b with b | b | b <;> simp only [exG] <;> split_ifs <;> first | omega | (rename_i h1 h2; exact absurd ⟨h1.1, by omega⟩ h2)
theorem exists_doubled_local_embedding (hIw : T.LocalIwahoriFactorisation) (hMk : T.MkP) {l : ℕ} [Fact l.Prime] {E : Cf l} [IsDiscreteValuationRing (OE E)] {ϖ : OE E}
    (hO : CoefficientRingConditions l (OE E) E ϖ) (LA Lc : LocalDataAtPrime l (OE E) E) (I : LocalDataIso LA Lc.dbl) {L : Fld} [NumberField L] [IsCMField L] {m : ℕ}
    {J : LvJ L m} {σ : Type} (j : GLa L m →* LA.G m) (P : HeckeMonoidDatum (GLq L m) (LA.G m) σ) (hat : GeneralLinearAtP l j J P) (hK : P.K = LA.SemilocalIwahoriSubgroup m)
    (jG : GLa L m →* Lc.dbl.G m) (hs : Function.Surjective jG) (hk : ∀ g, jG g = 1 ↔ ∀ w ∈ UnitaryTraceFormula.ovP L l, localComponentGL w g = 1)
    (hf : ∀ g v a b, (jG g v).val a b =
      if v.2 = true then I.fk v ((j g (I.pv v))⁻¹.val b.rev a.rev) else I.fk v ((j g (I.pv v)).val a b)) :
    ∃ PG : HeckeMonoidDatum (GLq L m) (Lc.dbl.G m) (IxG Lc.V m), GeneralLinearAtP l jG J PG ∧ PG.K = Lc.dbl.SemilocalIwahoriSubgroup m ∧ PG.Δ = Lc.dbl.IwahoriDominantMonoid m ∧
      (∀ b, (PG.t b : Lc.dbl.G m) = Lc.dbl.tor (exG b)) ∧ ∀ γ v a b, (PG.ι γ v).val a b =
        if v.2 = true then I.fk v ((P.ι γ (I.pv v))⁻¹.val b.rev a.rev) else I.fk v ((P.ι γ (I.pv v)).val a b) := by
  have h1 : IwahoriEntryCharacterisation LA m := (hIw l (OE E) E ϖ LA hO m).1
  obtain ⟨h2, -, -, ⟨Kp, Km, h3, -⟩, -⟩ := hIw l (OE E) E ϖ Lc.dbl hO m
  obtain ⟨PG, g1, g2, g3, g4⟩ := hMk (GLq L m) (Lc.dbl.G m) (IxG Lc.V m) (jG.comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ L m)) (Lc.dbl.SemilocalIwahoriSubgroup m) Kp Km (Lc.dbl.Tp m)
    (Lc.dbl.IwahoriDominantMonoid m) (fun b => Lc.dbl.tor (exG b)) h3 (fun b => Submonoid.subset_closure ⟨_, exAnti b, rfl⟩)
    (fun k hk => (le_sup_left : (Lc.dbl.SemilocalIwahoriSubgroup m).toSubmonoid ≤ _) hk) le_sup_right
  refine ⟨PG, ⟨hs, hk, g1, fun g => ?_⟩, g2, g3, g4, fun γ v a b => ?_⟩
  · rw [hat.lev, hK, g2, mem_iwahori_iff_of_transport I h1 h2 j jG (fun v => v.2 = true) hf]
  · rw [g1, hat.iot]
    exact hf _ v a b
end IwahoriEntryCriterion
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CochainPackagePointSteps
open PointExistenceSteps StandardPatchingPackage
theorem st2 (hTw : TwMono) (hFib : FibPt) (hIw : T.LocalIwahoriFactorisation) (hPI : T.PtsId) (hMo : T.MonomialModuleProperties) {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld}
    [NumberField L] [IsCMField L] {m q : ℕ} {U : Ultrafilter ℕ} [IsDiscreteValuationRing (OE E)] {Λ : AuxiliaryLocalData L l q U}
    {𝒬 : GlobalLevelData Λ m (GLa L m)} {ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool} {J : LvJ L m} {S : Finset (AdelicSymplecticBasics.Pl L)} {hB : ℕ}
    [IsLocalRing (PS E hB)] {ϖ : OE E} (fd : FiniteDimensional ℚ_[l] E) (hO : CoefficientRingConditions l (OE E) E ϖ) (hm : 0 < m) (generalLinearData : GeneralLinearGlobalData 𝒬 J ix)
    (gj : IsHyperspecialOutsideLevel l J S) (LA : LocalDataAtPrime l (OE E) E) {N : ℕ} {σ : Type} (P : HeckeMonoidDatum (GLq L m) (LA.G N) σ) (j : GLa L m →* LA.G N)
    (hat : GeneralLinearAtP l j J P) (φ : P.Δ →* LA.IwahoriDominantMonoid N) (χ : P.Δ →* OE E) {C : ℕ} {β β' : LA.Emb → Fin N → ℤ}
    (𝔞 : MonoidActionMatrices (PowerSeries (OE E)) (LA.IwahoriDominantMonoid N) (LA.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C) (hp : LocalDataAtPrime.Pts β β' 𝔞) (a : σ)
    (ha : (φ (P.t a) : LA.G N) = LA.tor fun _ k => (N : ℤ) - 1 - k.val) (η : Fin q → PS E hB) (hη : ∀ x, η x ∈ maximalIdeal _)
    {c : ℕ → PlaceRankIndex q m → Fin q → LaurentRingAtQ (OE E) q m} (g : PS E hB →ₐ[OE E] OE E)
    (PkB : CochainPackage 𝒬 (maximalIdeal (PS E hB)) (GLq L m) (AdelicGLBiSet L m) η c) (Pk : CochainPackage 𝒬 (Ideal.span {ϖ}) (GLq L m) (AdelicGLBiSet L m) (g ∘ η) c)
    (f₀ : PowerSeries (OE E) →+* PS E hB) (hf₀ : f₀ = MvPowerSeries.C.comp PowerSeries.constantCoeff)
    (M₀ : ProfiniteCoefficientModule (PS E hB) (LA.IwahoriDominantMonoid N)) (hM : IsMono 𝔞 f₀ Set.univ M₀) (h : ℕ) (v : (PS E hB)ˣ) (u : PS E hB)
    (hu : u = (MvPowerSeries.C ϖ : PS E hB) ^ h * (v : PS E hB))
    (ζ : (∀ n, MvPolynomial σ (𝒬.WeylInvariantLevelRing (maximalIdeal (PS E hB)) n)) →+* Ql l) (hζ : ∀ b, ζ (PkB.𝒟.al σ b) = g b)
    (hz : HeckeConeNonzeroAt (GLLines L m) PkB.𝒟 P (twP (((f₀.comp PowerSeries.C).toMonoidHom).comp χ) (resP φ M₀)) a u ζ) :
    ∃ (ρ : _) (ζ₀ : (∀ n, MvPolynomial σ (𝒬.WeylInvariantLevelRing (Ideal.span {ϖ}) n)) →+* Ql l) (M₁ : ProfiniteCoefficientModule (OE E) (LA.IwahoriDominantMonoid N)),
      𝒬.IsCoeffBaseChange (maximalIdeal (PS E hB)) (Ideal.span {ϖ}) (g : PS E hB →+* OE E) ρ ∧ ζ₀.comp (piMvPolynomialMap σ ρ) = ζ ∧
      (∀ o, ζ₀ (Pk.𝒟.al σ o) = o) ∧ IsMono 𝔞 PowerSeries.constantCoeff Set.univ M₁ ∧
      HeckeConeNonzeroAt (GLLines L m) Pk.𝒟 P (twP χ (resP φ M₁)) a (ϖ ^ h * g (v : PS E hB)) ζ₀ := by
  subst hf₀ hu
  obtain ⟨𝔠, c1, c2⟩ := hTw (OE E) (LA.IwahoriDominantMonoid N) P.Δ (LA.MonomialExponent N) ϖ LocalDataAtPrime.deg C 𝔞 φ χ
  obtain ⟨⟨M₁, hM₁⟩, -⟩ := hMo _ (OE E) _ _ _ _ _ 𝔞 PowerSeries.constantCoeff (goodB_constantCoeff_C hO)
  have hd := (hIw l (OE E) E ϖ LA hO N).2.2.2.2 C β β' 𝔞 hp hPI (fun _ k => (N : ℤ) - 1 - k.val) (ha ▸ (φ (P.t a)).2)
    (fun _ x y hxy => by have : x.val < y.val := hxy; show (N : ℤ) - 1 - y.val < (N : ℤ) - 1 - x.val; omega)
  have e : (⟨_, ha ▸ (φ (P.t a)).2⟩ : LA.IwahoriDominantMonoid N) = φ (P.t a) := Subtype.ext ha.symm
  rw [e] at hd
  have e2 : (((PowerSeries.constantCoeff : PowerSeries (OE E) →+* OE E).comp PowerSeries.C).toMonoidHom).comp χ = χ :=
    MonoidHom.ext fun δ => PowerSeries.constantCoeff_C (χ δ)
  have m1 := c2 (OE E) PowerSeries.constantCoeff M₁ hM₁
  rw [e2] at m1
  obtain ⟨ρ, ζ₀, r1, r2, r3, r4⟩ := hFib l E L m q U Λ 𝒬 ix J S hB ϖ (LA.G N) σ (LA.MonomialExponent N) P j LocalDataAtPrime.deg C 𝔠 a η c g PkB Pk _ _ h v ζ
    fd hO hm generalLinearData gj hat hη (fun x y hxy => by rw [c1, hd.1 x y hxy, mul_zero]) (fun x => by rw [c1]; exact Dvd.dvd.mul_left (hd.2 x) _)
    (c2 _ _ M₀ hM) m1 hζ hz
  exact ⟨ρ, ζ₀, M₁, r1, r2, r3, hM₁, r4⟩
theorem st3 [Rank] (hRe : ReTw) (hGl : T.GlobEx) (hBnd : T.GeneralLinearCohomologyBounds) (hMk : T.MkP) (hIw : T.LocalIwahoriFactorisation) {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld}
    [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ} [IsDiscreteValuationRing (OE E)] {Λ : AuxiliaryLocalData L l q U}
    {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {ix : ∀ n, 𝒬.I n → AdelicSymplecticBasics.Pl L × ℕ × Bool} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)}
    {ϖ : OE E} (fd : FiniteDimensional ℚ_[l] E) (hO : CoefficientRingConditions l (OE E) E ϖ) (hm : 0 < Rank.r) (generalLinearData : GeneralLinearGlobalData 𝒬 J ix)
    (gj : IsHyperspecialOutsideLevel l J S) (LA : LocalDataAtPrime l (OE E) E) {N : ℕ} (hN : N = Rank.r) (pa : LA.V → AdelicSymplecticBasics.Pl L) (κa : ∀ v, LA.K v ≃+* Fv L (pa v))
    (hint : ∀ v x, x ∈ LA.Ov v ↔ Valued.v (κa v x) ≤ 1) {σ : Type} (P : HeckeMonoidDatum (GLq L Rank.r) (LA.G N) σ) (j : GLa L Rank.r →* LA.G N)
    (hj : ∀ g v a b, κa v ((j g v).val a b) = (localComponentGL (pa v) g).val (a.cast hN) (b.cast hN))
    (hat : GeneralLinearAtP l j J P) (hK : P.K = LA.SemilocalIwahoriSubgroup N) (F : FramePointStatements.Frm l E L LA) (loc : IsLoc F.Lc F.pv F.κ)
    (hpv : ∀ v, pa (F.I.pv (v, false)) = F.pv v ∧ pa (F.I.pv (v, true)) = cP (F.pv v))
    (hκ : ∀ v (x : L), F.κ v (F.I.fk (v, false) ((κa _).symm (algebraMap L _ x))) = algebraMap L _ x ∧
      F.κ v (F.I.fk (v, true) ((κa _).symm (algebraMap L _ x))) = algebraMap L _ (star x))
    (i : LA.Emb → Fin N → ℤ) (hβ : ∀ e (k : Fin Rank.r), F.β (e, false) k = i (F.I.em (e, false)) (k.cast hN.symm).rev ∧
      F.β (e, true) k = -i (F.I.em (e, true)) (k.cast hN.symm))
    {η : Fin q → OE E} (hη : ∀ a, ϖ ∣ η a) {c : ℕ → PlaceRankIndex q Rank.r → Fin q → LaurentRingAtQ (OE E) q Rank.r}
    (Pk : CochainPackage 𝒬 (Ideal.span {ϖ}) (GLq L Rank.r) (AdelicGLBiSet L Rank.r) η c) (φ : P.Δ →* LA.IwahoriDominantMonoid N) (χ : P.Δ →* OE E) {C : ℕ}
    (𝔞 : MonoidActionMatrices (PowerSeries (OE E)) (LA.IwahoriDominantMonoid N) (LA.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C) (M₀ : ProfiniteCoefficientModule (OE E) (LA.IwahoriDominantMonoid N)) (a : σ) (u : OE E)
    (ζ₀ : (∀ n, MvPolynomial σ (𝒬.WeylInvariantLevelRing (Ideal.span {ϖ}) n)) →+* Ql l) (hφ : ∀ δ, (φ δ : LA.G N) = δ)
    (ht : ∀ t, ∃ x : LA.V → Fin N → ℤ, (∀ v, Antitone (x v) ∧ 0 ≤ x v) ∧ (P.t t : LA.G N) = LA.tor x)
    (ha : (P.t a : LA.G N) = LA.tor fun _ k => (N : ℤ) - 1 - k.val) (h1 : ∀ δ : P.Δ, (δ : LA.G N) ∈ P.K → χ δ = 1)
    (h0 : ∀ t, χ (P.t t) ≠ 0) (hp : LocalDataAtPrime.Pts (fun e k => i e k.rev) (fun _ _ => 0) 𝔞)
    (hM : IsMono 𝔞 PowerSeries.constantCoeff Set.univ M₀) (hc : ∀ o, ζ₀ (Pk.𝒟.al σ o) = o) (hu : u ≠ 0)
    (hz : HeckeConeNonzeroAt (GLLines L Rank.r) Pk.𝒟 P (twP χ (resP φ M₀)) a u ζ₀) :
    ∃ (PG : HeckeMonoidDatum (GLq L Rank.r) (F.Lc.dbl.G Rank.r) (IxG F.Lc.V Rank.r))
      (ζ : (∀ n, MvPolynomial (IxG F.Lc.V Rank.r) (𝒬.WeylInvariantLevelRing (Ideal.span {ϖ}) n)) →+* Ql l) (h : ℕ) (u₀ : (OE E)ˣ),
      GeneralLinearAtP l F.Gl.jG J PG ∧ (PG.K = F.Lc.dbl.SemilocalIwahoriSubgroup Rank.r ∧ PG.Δ = F.Lc.dbl.IwahoriDominantMonoid Rank.r) ∧
      (∀ a, (PG.t a : F.Lc.dbl.G Rank.r) = F.Lc.dbl.tor (exG a)) ∧
      (∃ (C : ℕ) (η₀ : F.Lc.dbl.Emb → Fin Rank.r → ℤ)
        (𝔟 : MonoidActionMatrices (PowerSeries (OE E)) PG.Δ (F.Lc.dbl.MonomialExponent Rank.r) (PowerSeries.C ϖ) LocalDataAtPrime.deg C) (M₀ : ProfiniteCoefficientModule (OE E) PG.Δ),
        LocalDataAtPrime.Pts F.β η₀ 𝔟 ∧ IsMono 𝔟 PowerSeries.constantCoeff Set.univ M₀ ∧
          HeckeConeNonzeroAt (GLLines L Rank.r) Pk.𝒟 PG M₀ (.inl ()) (ϖ ^ h * u₀) ζ) ∧
      (∀ r, ζ (cR _ r) = ζ₀ (cR _ r)) ∧
      (∀ t v (k : Fin (Rank.r + 1)), (P.t t : LA.G N) = LA.tor (fun v' x => if v' = F.I.pv (v, false) ∧ x.val < k.val then 1 else 0) →
        ζ₀ (fun _ => MvPolynomial.X t) = (χ (P.t t) : Ql l) * ζ fun _ => MvPolynomial.X (.inr (.inl ((v, false), k)))) ∧
      ((∀ t, ζ₀ (fun _ => MvPolynomial.X t) ≠ 0) → (∀ x : LA.V → Fin N → ℤ, (∀ v, Antitone (x v) ∧ 0 ≤ x v) →
        ∃ t, (P.t t : LA.G N) = LA.tor x) → ∀ b, ζ (fun _ => MvPolynomial.X b) ≠ 0) := by
  subst hN
  obtain ⟨-, ⟨g1, g2⟩, -, -, -, -, -, -, g3, g4⟩ := (hGl L l (OE E) E F.Lc F.pv F.κ loc).2 F.Gl
  have hf := CompletionEndomorphism.doubled_embedding_component LA F.Lc pa κa hint j hj F.pv F.κ loc.int F.I hpv hκ F.Gl.jG g3 g4
  obtain ⟨PG, p1, p2, p3, p4, p5⟩ := IwahoriEntryCriterion.exists_doubled_local_embedding hIw hMk hO LA F.Lc F.I j P hat hK F.Gl.jG g1 g2 hf
  have hl : ((l : ℕ) : OE E) ∈ Ideal.span {ϖ} := by rw [← hO.irr.maximalIdeal_eq]; exact hO.pm
  have hF := (hBnd L Rank.r l q q U Λ 𝒬 J S ix (OE E) (OE E) _ _ _ η c Pk PG F.Gl.jG hm generalLinearData gj p1
    (fun a => Ideal.mem_span_singleton.2 (hη a)) hl).1
  obtain ⟨ζ, h, u₀, C', η₀, 𝔟, M₁, r1, r2, r3, r4, r5, r6⟩ := hRe l E ϖ Rank.r (GLq L Rank.r) σ (GLLines L Rank.r) U _ Pk.𝒟 LA F.Lc F.I P PG φ χ
    C _ (fun e k => i e k.rev) 𝔞 M₀ a u ζ₀ fd hO hm (pkI Pk) hF hK hφ ht ha h1 h0 p2 p3 p4 p5 hp hM hc hu hz
  have e : (dualWeightOn {v : F.Lc.dbl.V | v.2 = true} fun e (k : Fin Rank.r) => i (F.I.em e) k.rev) = F.β := by
    funext e k
    obtain ⟨e, b⟩ := e
    cases b
    · rw [(hβ e k).1]; exact if_neg Bool.false_ne_true
    · rw [(hβ e k).2]; exact (if_pos rfl).trans (congrArg (fun x => -i (F.I.em (e, true)) x) (Fin.rev_rev k))
  exact ⟨PG, ζ, h, u₀, p1, ⟨p2, p3⟩, p4, ⟨C', η₀, 𝔟, M₁, e ▸ r1, r2, r3⟩, r4, r5, r6⟩
end CochainPackagePointSteps
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open AdelicSymplecticBasics (Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq localComponentGL)
open IwahoriModel (Rank)
open NormFunctor (LvJ IsHyperspecialOutsideLevel)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace PatchedPointExistence
open PointExistenceSteps StandardPatchingPackage
theorem map_eq_uniformizer_pow_mul_unit {O A B : Type} [CommRing O] [CommRing A] [CommRing B] [Algebra O A] [Algebra O B] (g : A →ₐ[O] B) (ϖ : O) (x : A) (y : B)
    (hx : x = algebraMap O A ϖ) (hy : y = algebraMap O B ϖ) (h : ℕ) (v : Aˣ) (u : A) (hu : u = x ^ h * (v : A)) :
    g u = y ^ h * ((Units.map (g : A →* B) v : Bˣ) : B) := by
  rw [hu, hx, hy, map_mul, map_pow, AlgHom.commutes]; rfl
theorem irreducible_dvd_map_of_mem_maximalIdeal {O A : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing A] [IsLocalRing A] [Algebra O A] (f : A →ₐ[O] O)
    {ϖ : O} (hϖ : Irreducible ϖ) {x : A} (hx : x ∈ maximalIdeal A) : ϖ ∣ f x := by
  have := maxLe (f : A →+* O) (fun o => ⟨algebraMap O A o, f.commutes o⟩) hx
  rw [Ideal.mem_comap, hϖ.maximalIdeal_eq] at this
  exact Ideal.mem_span_singleton.1 this
theorem neU {O B : Type} [CommRing O] [IsDomain O] [CommRing B] [Algebra O B] (g : B →ₐ[O] O) {ϖ : O} (hϖ : Irreducible ϖ) (h : ℕ) (v : Bˣ) :
    ϖ ^ h * g (v : B) ≠ 0 := mul_ne_zero (pow_ne_zero _ hϖ.ne_zero) (v.isUnit.map g).ne_zero
theorem ne_zero_of_algebraMap_eq_prod_pow {O E ι : Type} [CommRing O] [Field E] [Algebra O E] [Fintype ι] {O' : Subring E} {x : O} (t : ι → O') (n : ι → ℕ)
    (ht : ∀ e, t e ≠ 0) (h : algebraMap O E x = ∏ e, (t e : E) ^ n e) : x ≠ 0 := by
  rintro rfl
  rw [map_zero] at h
  exact Finset.prod_ne_zero_iff.2 (fun e _ => pow_ne_zero _ fun h => ht e (Subtype.ext h)) h.symm
theorem chiV {l : ℕ} [Fact l.Prime] {E : Cf l} {O' : Subring E} {ι V : Type} [Fintype ι] {m : ℕ} (pl : ι → V) (t : ι → O')
    (lam i : ι → Fin m → ℤ) (w : V) (k : ℕ) (h : ∀ e, PhiModuleTheory.O.DomLe (i e) (lam e)) (x : OE E)
    (hx : algebraMap (OE E) E x =
      ∏ e, (t e : E) ^ (∑ y : Fin m, (i e y.rev - lam e y.rev) * (if pl e = w ∧ y.val < k then (1 : ℤ) else 0)).toNat) :
    (x : Ql l) = ∏ e ∈ Finset.univ.filter (fun e => pl e = w), ((t e : E) : Ql l) ^
        (∑ a ∈ Finset.univ.filter (fun a : Fin m => a.val < k), (i e a.rev - lam e a.rev)) := by
  have e := prodCmp (algebraMap E (Ql l)) pl (fun e => (t e : E)) lam i w k h
  rw [← hx] at e
  exact e
theorem chiW {l : ℕ} [Fact l.Prime] {E : Cf l} {O' : Subring E} {LB : LocalDataAtP O'} {LA : LocalDataAtPrime l (OE E) E} (D : PhiModuleTheory.D.LocalDataDictionary O' LB LA)
    (χ : LB.IwahoriTorusMonoid →* OE E) (lam i : LB.Emb → Fin LB.m → ℤ)
    (ht : ∀ (δ : LB.IwahoriTorusMonoid) (a : LA.V → Fin LB.m → ℤ), (D.φ δ : LA.G LB.m) = LA.tor a → algebraMap (OE E) E (χ δ) =
      ∏ e, ((LB.τ e LB.ϖp : O') : E) ^ (∑ k : Fin LB.m, (i e k.rev - lam e k.rev) * a (LA.pl (D.em e)) k).toNat)
    (h : ∀ e, PhiModuleTheory.O.DomLe (i e) (lam e)) (w : LA.V) (k : ℕ) (δ : LB.IwahoriTorusMonoid)
    (hδ : (D.φ δ : LA.G LB.m) = LA.tor (fun v' a => if v' = w ∧ a.val < k then 1 else 0)) :
    (χ δ : Ql l) = ∏ e ∈ Finset.univ.filter (fun e => LA.pl (D.em e) = w), (((LB.τ e LB.ϖp : O') : E) : Ql l) ^
      (∑ a ∈ Finset.univ.filter (fun a : Fin LB.m => a.val < k), (i e a.rev - lam e a.rev)) := by
  have e := ht δ _ hδ
  exact chiV (fun e => LA.pl (D.em e)) (fun e => LB.τ e LB.ϖp) lam i w k h (χ δ) e
section
variable {A Δ Tp K : Type} [CommRing A] [Monoid Δ] [One Tp] [CommRing K] {U : Ultrafilter ℕ} (𝔇 : PatchedFunctor A Δ Tp U) (p : ℕ) (z : 𝔇.Tr p →+* K)
  {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] (φ : ∀ n, MvPolynomial Tp (R n) ≃+* 𝔇.H n)
theorem utX (hφ : ∀ n t, 𝔇.ut n t = φ n (MvPolynomial.X t)) (ρ : ∀ n, R n →+* R' n) (ζ : (∀ n, MvPolynomial Tp (R' n)) →+* K)
    (h : ζ.comp (piMvPolynomialMap Tp ρ) = z.comp ((algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p)).comp (RingEquiv.piCongrRight φ).toRingHom)) (t : Tp) :
    ζ (fun _ => MvPolynomial.X t) = z (𝔇.utT p t) :=
  (mpX h t).trans (congrArg (fun x => z (algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p) x)) (funext fun n => (hφ n t).symm))
theorem utC (ρ : ∀ n, R n →+* R' n) (ζ : (∀ n, MvPolynomial Tp (R' n)) →+* K)
    (h : ζ.comp (piMvPolynomialMap Tp ρ) = z.comp ((algebraMap (∀ n, 𝔇.H n) (𝔇.Tr p)).comp (RingEquiv.piCongrRight φ).toRingHom)) (r : ∀ n, R n) :
    ζ (cR Tp fun n => ρ n (r n)) = z (algebraMap _ (𝔇.Tr p) fun n => φ n (MvPolynomial.C (r n))) := mpC h r
end
theorem main (hTw : TwMono) (hRad : RadPt) (hFib : FibPt) (hRe : ReTw) (hGl : T.GlobEx)
    (hBnd : T.GeneralLinearCohomologyBounds) (hMk : T.MkP) (hIw : T.LocalIwahoriFactorisation) (hPI : T.PtsId) (hMo : T.MonomialModuleProperties) : FramePointStatements.T.PtEx := by
  intro _ l _ E L _ _ q U _ Λ 𝒬 ix J S hA hB _ O' _ LB 𝔇 W ϖ s _ _ _ lam i M u 𝒦 z f w₀ _ hy F hF
  haveI : IsLocalRing (PS E hB) := inferInstance
  obtain ⟨χ, C, 𝔞, M₀, PkB, ρ, g, ζ, hLR, hBc, hg, hζρ, hζal, hNz⟩ :=
    hRad l E L q U Λ 𝒬 ix J S hA hB O' LB 𝔇 W ϖ s lam i M u 𝒦 z f w₀ hy
  have hgf : ∀ x, g (IsScalarTower.toAlgHom (OE E) (PS E hA) (PS E hB) x) = f x := fun x => DFunLike.congr_fun hg x
  have eη : (fun a => f (W.η a)) = g ∘ (IsScalarTower.toAlgHom (OE E) (PS E hA) (PS E hB) ∘ W.η) := funext fun a => (hgf _).symm
  have hη : ∀ a, ϖ ∣ (g ∘ (IsScalarTower.toAlgHom (OE E) (PS E hA) (PS E hB) ∘ W.η)) a := by
    rw [← eη]; exact fun a => irreducible_dvd_map_of_mem_maximalIdeal f hy.coefficientConditions.irr (hy.eta_mem_maximalIdeal a)
  rw [eη]
  haveI := adelicGLBiSet_smulCommClass L Rank.r
  obtain ⟨Pk⟩ := (hy.pk (OE E) (Ideal.span {ϖ}) _ (fun a => Ideal.mem_span_singleton.2 (hη a)) (Ideal.mem_span_singleton_self ϖ)).2
    Rank.r (GLa L Rank.r) (GLq L Rank.r) (AdelicGLBiSet L Rank.r) 𝒬 (cStd (OE E) q Rank.r) hy.rk (tameFree 𝒬 (adelicGLBiSet_smul_free L Rank.r)) (eqvStd _ _ _)
  obtain ⟨h, v, hu⟩ := hy.slopeData
  have hta : (W.P.t LB.t0c : W.LA.G LB.m) = W.LA.tor fun _ k => (LB.m : ℤ) - 1 - k.val := W.tcl _ _ (dict_map_t0_eq_tor_int W.D)
  have hφ : ∀ δ, ((W.D.φ.comp W.e.toMonoidHom) δ : W.LA.G LB.m) = δ := W.he
  obtain ⟨ρ', ζ₀, M₁, b1, b2, b3, b4, b5⟩ := CochainPackagePointSteps.st2 hTw hFib hIw hPI hMo hy.fd hy.coefficientConditions hy.rk hy.generalLinearData hy.gj W.LA W.P W.j W.generalLinearAtP₂
    (W.D.φ.comp W.e.toMonoidHom) (χ.comp W.e.toMonoidHom) 𝔞 hLR.pts LB.t0c ((hφ _).trans hta) _
    (fun x => maxLe (algebraMap (PS E hA) (PS E hB)) hy.sur (hy.eta_mem_maximalIdeal x)) g PkB Pk _ rfl M₀ hLR.mono h _ _
    (map_eq_uniformizer_pow_mul_unit (IsScalarTower.toAlgHom (OE E) (PS E hA) (PS E hB)) ϖ _ _ rfl rfl h v u hu) ζ hζal hNz
  have h0 : ∀ t, (χ.comp W.e.toMonoidHom) (W.P.t t) ≠ 0 := fun t => by
    obtain ⟨x, -, hx⟩ := W.tor t
    exact ne_zero_of_algebraMap_eq_prod_pow _ _ hy.hyp.hτ (hLR.tor (W.e (W.P.t t)) x ((W.he _).trans hx))
  obtain ⟨PG, ζ₁, h₁, u₀, r1, r2, r3, r4, r5, r6, r7⟩ := CochainPackagePointSteps.st3 hRe hGl hBnd hMk hIw hy.fd hy.coefficientConditions hy.rk hy.generalLinearData hy.gj W.LA W.rk W.pa W.κa
    W.loc.int W.P W.j W.hj W.generalLinearAtP₂ W.kk F hF.loc hF.hpv hF.hκ (fun e => i (W.D.em.symm e)) hF.hβ hη Pk
    (W.D.φ.comp W.e.toMonoidHom) (χ.comp W.e.toMonoidHom) 𝔞 M₁ LB.t0c _ ζ₀ hφ W.tor hta
    (fun δ hδ => hLR.iw (W.e δ) (by rw [W.he, ← W.kk]; exact hδ)) h0 hLR.pts b4 b3 (neU g hy.coefficientConditions.irr h _) b5
  have hX : ∀ t, ζ₀ (fun _ => MvPolynomial.X t) = z (𝔇.utT l t) := fun t =>
    (mpX b2 t).trans (utX 𝔇 l z W.φ W.pat.ut ρ ζ hζρ t)
  refine ⟨⟨PG, Pk, ζ₁, h₁, u₀⟩, r1, r2, r3, hη, fun o => (r5 fun n => Pk.𝒟.s n o).trans (b3 o), r4,
    ⟨_, isCoeffBaseChange_comp₂ 𝒬 hBc b1 hgf, fun r => ?_⟩, fun w k δ hδ => ?_, fun hz => r7 (fun t => (hX t).symm ▸ hz t) fun x hx => ?_⟩
  · exact (r5 _).trans ((mpC b2 fun n => ρ n (r n)).trans (utC 𝔇 l z W.φ ρ ζ hζρ r))
  · have e1 := W.tcl δ _ hδ
    have e2 := chiW W.D χ lam i hLR.tor (fun e => (hy.dom e).2) (F.I.pv (w, false)) k.val (W.e (W.P.t (LB.cls δ))) ((W.he _).trans e1)
    exact ((hX _).symm.trans (r6 _ w k e1)).trans ((mul_comm _ _).trans (congrArg (fun y => _ * y) e2))
  · obtain ⟨δ, hδ⟩ := exists_eq_torus_of_antitone W.D x hx
    exact ⟨_, W.tcl δ x hδ⟩
end PatchedPointExistence
end Classicality
end
end
section

namespace Classicality
namespace PointExistenceSteps
theorem ptExOf_holds : PtExOf := fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ => PatchedPointExistence.main h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
end PointExistenceSteps
end Classicality
end
