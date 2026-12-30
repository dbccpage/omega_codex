import Gln.Results.Clauses.LFunctions.GrandRiemannHypothesis.Statement
import Gln.Results.Clauses.LFunctions.SerreFactors.Conductor
import Gln.Results.Clauses.LFunctions.RankinSelberg.RiemannHypothesis
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.FormParameters
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.InfinitesimalCharacter
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra

set_option autoImplicit false

open NumberField Filter Complex Matrix
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace MainClauses.ArithmeticGeometry.Grand
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry.Factor
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob dualI)

variable {k : Fld} [NumberField k] {A B : Isob k} {x : ℝ}

theorem dual_par (A : Isob k) : (∀ v, finiteParameter (ptV k v) (dualI A) = dualP (finiteParameter (ptV k v) A)) ∧ (∀ w, realParameter (dualI A) w = dualP (l := locR) (realParameter A w)) ∧
    ∀ w, complexParameter (dualI A) w = (complexParameter A w).map fun a => (-a.1, -a.2) :=
  ⟨fun v => (Multiset.bind_map ..).trans (.trans (Multiset.bind_congr fun π _ => (LocalCoefficients.Det.parOps compatibilityPrerequisites_holds.supercuspidalCorrespondence₅ _ (ptV k v) π.f).1) (Multiset.map_bind ..).symm),
    fun w => (Multiset.bind_map ..).trans (.trans (Multiset.bind_congr fun π _ => ((LocalCoefficients.locInf k _ π.f).1 w).2.1) (Multiset.map_bind ..).symm),
    fun w => (Multiset.bind_map ..).trans (.trans (Multiset.bind_congr fun π _ => ((LocalCoefficients.locInf k _ π.f).2 w).2.1) (Multiset.map_bind ..).symm)⟩

theorem dim (A : Isob k) (v) : parameterDim (finiteParameter (ptV k v) A) = AutomorphicTensorProduct.rank A := by
  rw [parameterDim, finiteParameter, Multiset.map_bind, Multiset.sum_bind]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun π _ => (LocalCoefficients.Det.parOps compatibilityPrerequisites_holds.supercuspidalCorrespondence₅ _ (ptV k v) π.f).2.2.2.2.1)

def Shift (A B : Isob k) (x : ℝ) : Prop := (∀ v, finiteParameter (ptV k v) B = shift x (finiteParameter (ptV k v) A)) ∧ (∀ w, realParameter B w = (realParameter A w).map fun a => (a.1, a.2 + x)) ∧
  ∀ w, complexParameter B w = (complexParameter A w).map fun a => (a.1, a.2 + (x : ℂ))

theorem shift_zero (A : Isob k) : Shift A A 0 := by
  refine ⟨fun v => ?_, fun w => by simp, fun w => by simp⟩
  refine (Multiset.map_id' _).symm.trans (Multiset.map_congr rfl fun a _ => ?_)
  exact Prod.ext rfl (add_zero _).symm

theorem shift_twist (A : Isob k) (x : ℝ) : Shift A (A.map (normTwist x)) x := by
  refine ⟨fun v => (Multiset.bind_map ..).trans (.trans (Multiset.bind_congr fun π _ => ReciprocityAllWeights.LocalGlobalCompatibility.par_twAbs (P := π.f) compatibilityPrerequisites_holds.supercuspidalCorrespondence₅ π.2 x v) (Multiset.map_bind ..).symm),
    fun u => (Multiset.bind_map ..).trans (.trans (Multiset.bind_congr fun π _ => ?_) (Multiset.map_bind ..).symm),
    fun w => (Multiset.bind_map ..).trans (.trans (Multiset.bind_congr fun π _ => ?_) (Multiset.map_bind ..).symm)⟩
  · show (π.f.twAbs x).parR u = _
    obtain ⟨χ, hχ⟩ := (LocalCoefficients.habs k).1 (x : ℂ)
    rw [show π.f.twAbs x = π.f.tw χ by simp only [Cusp.twAbs, Cusp.tw, hχ]]
    have hR (z : ℝˣ) : (χ.χ (adelicDet (jR u (GeneralLinearGroup.scalar (Fin 1) z))) : ℂ) = chR false.toNat (x + (0 : ℝ) * Complex.I) z := by
      rw [hχ, show abI (adelicDet (jR u (GeneralLinearGroup.scalar (Fin 1) z))) = |(z : ℝ)| by
        open AutomorphicRepresentationsGL.GaloisRepresentationBasics in simp [ideleNorm_eq_prod, adelicDet, jR, finiteIdelicNorm_one, Pi.mulSingle_apply, apply_ite]]
      simp [chR]
    rw [((LocalCoefficients.locInf k _ π.f).1 u).2.2.2.1 χ false 0 x hR]
    refine .trans (Multiset.bind_congr fun a _ => ?_) (Multiset.bind_singleton _ _)
    rcases a with ⟨⟨b, t⟩ | c, y⟩ <;> simp [WeilDeligneTheory.locR, SymmetricPowerDeduction.RI.realWeilTensorDecomposition]
  · exact (AutomorphicRepresentationsGL.GaloisRepresentationBasics.embeddingParam_complex (π.f.twAbs x) w).symm.trans ((ReciprocityAllWeights.GaloisAwayFromEll.archimedeanParameter_twist_abs π.f x _).trans (congrArg (Multiset.map _) (AutomorphicRepresentationsGL.GaloisRepresentationBasics.embeddingParam_complex π.f w)))

theorem Shift.dual (h : Shift A B x) : Shift (dualI A) (dualI B) (-x) := by
  refine ⟨fun v => ?_, fun w => ?_, fun w => ?_⟩
  · rw [(dual_par A).1, (dual_par B).1, h.1]
    refine (Multiset.map_map ..).trans (.trans (Multiset.map_congr rfl fun a _ => ?_) (Multiset.map_map ..).symm)
    exact Prod.ext rfl (neg_add _ _)
  · rw [(dual_par A).2.1, (dual_par B).2.1, h.2.1]
    refine (Multiset.map_map ..).trans (.trans (Multiset.map_congr rfl fun a _ => ?_) (Multiset.map_map ..).symm)
    exact Prod.ext rfl (neg_add _ _)
  · rw [(dual_par A).2.2, (dual_par B).2.2, h.2.2]
    refine (Multiset.map_map ..).trans (.trans (Multiset.map_congr rfl fun a _ => ?_) (Multiset.map_map ..).symm)
    exact Prod.ext rfl (by simp [add_comm])

theorem Shift.factors (h : Shift A B x) (s : ℂ) : (∀ v, localLFactorInv B v s = localLFactorInv A v (s + x)) ∧ (∀ v, localEpsilonFactor B v s = localEpsilonFactor A v (s + x)) ∧
    inverseArchimedeanLFactor B s = inverseArchimedeanLFactor A (s + x) ∧ epsInf B = epsInf A := by
  have e (y : ℝ) : s + ((y + x : ℝ) : ℂ) = s + x + y := by push_cast; ring
  refine ⟨fun v => ?_, fun v => ?_, congrArg₂ (· * ·) (Finset.prod_congr rfl fun w _ => ?_) (Finset.prod_congr rfl fun w _ => ?_),
    congrArg₂ (· * ·) (Finset.prod_congr rfl fun w _ => ?_) (Finset.prod_congr rfl fun w _ => ?_)⟩
  · rw [localLFactorInv, h.1]
    exact congrArg Multiset.prod ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun a _ => congrArg ((locOf _).Linv a.1) (e _)))
  · rw [localEpsilonFactor, h.1]
    exact congrArg Multiset.prod ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun a _ => congrArg (indecomposableEpsilon _ _ a.1) (e _)))
  · rw [h.2.1]
    exact congrArg Multiset.prod ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun a _ => congrArg (locR.Linv a.1) (e _)))
  · rw [h.2.2]
    exact congrArg Multiset.prod ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun a _ =>
      congrArg (fun z => (Gammaℂ (z + (a.1.natAbs : ℂ) / 2))⁻¹) (show s + (a.2 + x) = s + x + a.2 by ring)))
  · rw [h.2.1]
    exact congrArg Multiset.prod (Multiset.map_map ..)
  · rw [h.2.2]
    exact congrArg Multiset.prod (Multiset.map_map ..)

theorem artin (art : TotallyRealModularity.EllipticConductor.EpsilonExponentArtinConductor) {C : ℝ} (unr : ∀ᶠ v in cofinite, localEpsilonFactor A v = 1) (ne : epsilon A 0 ≠ 0) (step : epsilon A (-1) = epsilon A 0 * C) :
    IsConductor A C := by
  have P := WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1
  have eq (v) (V : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ (AutomorphicTensorProduct.rank A)) (h : V.par = finiteParameter (ptV k v) A) :
      localLFactorInv A v = V.InverseLFactor₂ ∧ localEpsilonFactor A v = V.eps (ptV k v) (psi (ptV k v)) :=
    ⟨funext fun s => (congrArg (fun φ => ParameterLFactorInv φ s) h.symm).trans (P.L (ptV k v) _ V s), funext fun s => (congrArg (fun φ => epsPsi _ _ φ s) h.symm).trans
      ((WeilDeligneTheory.localFacts_localShape_weilDeligne _root_.ClassFieldsTheory.reciprocity_main_statements).2.2.2.2.2.2.2.2.2.1 (ptV k v) _ V _ s (WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.2.2.2.2.1.std _).2)⟩
  have wd (v) : ∃ V : WeilDeligneRep₂ (ptV k v).k (ptV k v).P ℂ (AutomorphicTensorProduct.rank A), V.IsFrobeniusSemisimple ∧ V.par = finiteParameter (ptV k v) A := by
    rw [← dim A v]
    exact P.surj _ _
  have ex (v) : ∃ a : ℕ, HasExponent (ptV k v).q (localEpsilonFactor A v) (a + AutomorphicTensorProduct.rank A * TotallyRealModularity.nP v) := by
    obtain ⟨V, -, h⟩ := wd v
    obtain ⟨N, l⟩ := exists_isLevel (x := ptV k v) V
    rw [(eq v V h).2]
    exact (exponent_at _ art l).imp fun _ => And.right
  choose a ha using ex
  have lt (v) : 1 < (ptV k v).q := (WeilDeligneTheory.weil.phi _).2.2.1
  have norm (v) : (ptV k v).q = Ideal.absNorm v.asIdeal := (WeilDeligneTheory.weil.phi _).2.2.2
  obtain ⟨S, hS⟩ : ∃ S : Finset (AutomorphicTensorProduct.Pl k), ∀ v ∉ S, localEpsilonFactor A v = 1 ∧ TotallyRealModularity.nP v = 0 := by
    have fin := (eventually_cofinite.1 unr).union (TotallyRealModularity.ConductorDiscriminantProduct.finite_nP_ne_zero k)
    exact ⟨fin.toFinset, fun v no => ⟨by_contra fun j => no (fin.mem_toFinset.2 (.inl j)), by_contra fun j => no (fin.mem_toFinset.2 (.inr j))⟩⟩
  have zero (v) (no : v ∉ S) : a v = 0 := by
    have := (ha v).unique (n := 0) (lt v) (by rw [(hS v no).1]; exact ⟨one_ne_zero, by simp⟩)
    rw [(hS v no).2] at this
    omega
  refine ⟨a, S.finite_toSet.subset fun v j => by_contra fun no => j (zero v no), fun v => ⟨wd v, fun V h =>
    ⟨isArtinExponent _ art ((eq v V h).2 ▸ ha v), eq v V h⟩⟩, ?_⟩
  have e (s) : epsilon A s = epsInf A * ∏ v ∈ S, localEpsilonFactor A v s := congrArg (epsInf A * ·)
    (finprod_eq_prod_of_mulSupport_subset _ fun v j => by_contra fun no => j (congrFun (hS v no).1 s))
  rw [e (-1), Finset.prod_congr rfl fun v _ => (ha v).2, Finset.prod_mul_distrib, ← mul_assoc, ← e 0] at step
  have key := (mul_left_cancel₀ ne step).symm
  have real : C = ∏ v ∈ S, ((ptV k v).q : ℝ) ^ (a v + AutomorphicTensorProduct.rank A * TotallyRealModularity.nP v : ℤ) := ofReal_injective (by
    rw [ofReal_prod]
    simp only [ofReal_zpow, ofReal_natCast]
    exact key)
  have disc := TotallyRealModularity.ConductorDiscriminantProduct.disc_psi k
  rw [finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v j => by_contra fun no => j (by simp [(hS v no).2])] at disc
  rw [finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v j => by_contra fun no => j (by simp [zero v no]), real, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_natAbs, Int.cast_abs, ← disc, Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  have q0 : ((ptV k v).q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := lt v; omega)
  rw [Real.rpow_intCast, zpow_add₀ q0, zpow_natCast, mul_comm (AutomorphicTensorProduct.rank A : ℤ), _root_.zpow_mul, zpow_natCast, ← norm, Nat.cast_pow, mul_comm]

variable {μ : Multiset ℂ} {T : Multiset ℝ} {C : ℝ} {η : ℂ} {Λ : ℂ → ℂ}

theorem completes_dual (G : LanglandsGroup) (u : AutomorphicTensorProduct.Unit A) (c : Completes (localLFactorInv A) μ T C η Λ) :
    Completes (localLFactorInv (dualI A)) (μ.map conj) (T.map Neg.neg) C (conj η) fun s => conj (Λ (conj s)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := c
  refine ⟨fun y m => ?_, a2, by rwa [norm_conj], Two.differentiable_conj_comp_conj a4, fun s => ?_, fun s hs => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 m
    exact a1 z hz
  · show conj (Λ (conj s)) = conj η * conj (conj (Λ (conj (1 - conj s))))
    rw [a5 (conj s), map_mul, map_sub, map_one]
  · have := (a6 (conj s) hs).map (starRingEnd ℂ) continuous_conj
    convert this using 1
    · funext v
      show (localLFactorInv (dualI A) v s)⁻¹ = conj (localLFactorInv A v (conj s))⁻¹
      rw [localLFactorInv, (dual_par A).1, Pairs.parameterLFactorInv_dual (Pairs.bounded G u v), map_inv₀]
      rfl
    · simp only [map_div₀, map_mul, map_multiset_prod, Multiset.map_map, Function.comp_def, map_inv₀, Two.conj_gammaReal, Two.pow_conj a2, map_add, map_sub, conj_conj,
        map_ofNat, map_one, conj_ofReal, conj_I, ofReal_neg, mul_neg, neg_mul]

theorem isXi (E : St_euler) (O : St_order) (G : LanglandsGroup) (H : GrandRiemannWithPoles) (u : AutomorphicTensorProduct.Unit A) (h : Shift A B x)
    (c : Completes (localLFactorInv A) (shifts A) (poles A) C η Λ) : IsEntireCompletedLFunction B x (poles A) fun s => Λ (s + x) / (C : ℂ) ^ ((s + x) / 2) := by
  have c0 : (C : ℂ) ≠ 0 := ofReal_ne_zero.2 c.2.1.ne'
  have g (s) : Two.G (shifts A) s = inverseArchimedeanLFactor A s := ((ofInterface G).2.rootNumber k A u).2.1 s
  refine ⟨(c.2.2.2.1.comp (differentiable_id.add_const _)).div (Differentiable.const_cpow (by fun_prop) (.inl c0)) fun s => cpow_ne_zero_iff.2 (.inl c0), ?_, fun s hs => ?_⟩
  · obtain ⟨f, df, poly, -, hf⟩ := (H k A u).2.2
    obtain ⟨M, hM⟩ := E H k A fun v => ⟨dim A v, Pairs.bounded G u v⟩
    have split (s) : Two.R (poles A) s = ((poles A).map fun τ : ℝ => s - τ * I).prod * ((poles A).map fun τ : ℝ => s - 1 - τ * I).prod := Multiset.prod_map_mul
    have Q0 (s : ℂ) (hs : 1 < s.re) : ((poles A).map fun τ : ℝ => s - 1 - τ * I).prod ≠ 0 := right_ne_zero_of_mul (split s ▸ Two.R_ne _ hs)
    have dQ : Differentiable ℂ fun s => ((poles A).map fun τ : ℝ => s - τ * I).prod := Two.differentiable_multiset_prod₂ _ (fun (τ : ℝ) s => s - τ * I) fun _ _ => by fun_prop
    have all := Two.half (F := fun s => Λ s * Two.G (shifts A) s) (G := fun s => f s * (C : ℂ) ^ (s / 2) * ((poles A).map fun τ : ℝ => s - τ * I).prod)
      (c.2.2.2.1.mul (Two.G_diff _)) ((df.mul (Differentiable.const_cpow (by fun_prop) (.inl c0))).mul dQ) 1 fun s hs => by
        have e : Λ s * Two.G (shifts A) s / ((C : ℂ) ^ (s / 2) * Two.R (poles A) s) = _ := (c.2.2.2.2.2 s hs).unique (hf s hs)
        rw [div_eq_iff (mul_ne_zero (cpow_ne_zero_iff.2 (.inl c0)) (Two.R_ne _ hs)), split] at e
        refine e.trans ?_
        rw [show ∀ a b c d : ℂ, a / b * (c * (d * b)) = a * c * d * (b / b) from fun a b c d => by ring, div_self (Q0 s hs), mul_one]
    refine O _ (poles A) C M η Λ f c.1 c.2.1 c.2.2.1 c.2.2.2.2.1 poly (fun s hs => ?_) (fun s hs => ?_) x
    · have := hM s _ hs (hf s (by linarith))
      rwa [norm_div, div_le_iff₀ (norm_pos_iff.2 (Q0 s (by linarith)))] at this
    · have e : Λ s * Two.G (shifts A) s = _ := congrFun all s
      have n : ((shifts A).map fun y => Gammaℝ (s + y)).prod ≠ 0 := Multiset.prod_ne_zero fun m => by
        obtain ⟨y, hy, z⟩ := Multiset.mem_map.1 m
        have := c.1 y hy
        exact Gammaℝ_ne_zero_of_re_pos (s := s + y) (by rw [add_re]; linarith) z
      rw [Two.G, Multiset.prod_map_inv] at e
      exact (mul_inv_eq_iff_eq_mul₀ n).1 e
  · have h1 : 1 < (s + x).re := by rw [add_re, ofReal_re]; linarith
    obtain ⟨f1, -, f3, -⟩ := h.factors s
    rw [f3, ← g]
    refine ⟨Two.G_ne c.1 h1, ?_⟩
    simp only [f1]
    convert c.2.2.2.2.2 _ h1 using 1
    show _ = Λ (s + x) * Two.G (shifts A) (s + x) / ((C : ℂ) ^ ((s + x) / 2) * polar (poles A) (s + x))
    ring

theorem isobaric (E : St_euler) (O : St_order) (art : TotallyRealModularity.EllipticConductor.EpsilonExponentArtinConductor) (G : LanglandsGroup) (H : GrandRiemannWithPoles) : GrandRiemannIsobaric := fun k _ A u => by
  obtain ⟨C, η, Λ, c, z⟩ := (H k A u).1
  have root := (ofInterface G).2.rootNumber k
  have u' : AutomorphicTensorProduct.Unit (dualI A) := BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricDual u
  have c' := completes_dual G u c
  have c0 : (C : ℂ) ≠ 0 := ofReal_ne_zero.2 c.2.1.ne'
  have p : (poles A).map Neg.neg = poles (dualI A) := (H k _ u').2.1 _ _ _ _ _ c' fun s e h => by
    have := z _ ((map_eq_zero _).1 e)
    rw [conj_re, h] at this
    norm_num at this
  rw [((root _ u').2.2 _ _ _ _ _ c').1, p] at c'
  have key (B) (x : ℝ) (h : Shift A B x) : Riemann B x (poles A) := by
    have eps (s) : epsilon B s = η * (C : ℂ) ^ (1 / 2 - (s + x)) := by
      rw [((root A u).2.2 _ _ _ _ _ c).2, epsilon, (h.factors s).2.2.2, funext (h.factors s).2.1]
    have unr : ∀ᶠ v in cofinite, localEpsilonFactor B v = 1 := (root A u).1.mono fun v e => funext fun s => ((h.factors s).2.1 v).trans (congrFun e _)
    refine ⟨⟨_, _, isXi E O G H u h c, p ▸ isXi E O G H u' h.dual c', fun s => ?_, fun s e => ?_⟩, unr, ⟨C, η, artin art unr ?_ ?_, c.2.2.1, eps⟩, dual_par B⟩
    · show Λ (s + x) / (C : ℂ) ^ ((s + x) / 2) = epsilon B s * (conj (Λ (conj (1 - s + (-x : ℝ)))) / (C : ℂ) ^ ((1 - s + (-x : ℝ)) / 2))
      rw [eps, c.2.2.2.2.1 (s + x), show 1 - s + (-x : ℝ) = 1 - (s + x) by push_cast; ring, map_sub, map_one,
        show (1 / 2 - (s + x) : ℂ) = (1 - (s + x)) / 2 - (s + x) / 2 by ring, cpow_sub _ _ c0]
      have n : (C : ℂ) ^ ((1 - (s + x)) / 2) ≠ 0 := cpow_ne_zero_iff.2 (.inl c0)
      generalize (C : ℂ) ^ ((1 - (s + x)) / 2) = y at n
      generalize (C : ℂ) ^ ((s + x) / 2) = y'
      rw [show ∀ b : ℂ, η * (y / y') * (b / y) = η * b / y' * (y / y) from fun b => by ring, div_self n, mul_one]
    · have := z _ ((div_eq_zero_iff.1 e).resolve_right (cpow_ne_zero_iff.2 (.inl c0)))
      rw [add_re, ofReal_re] at this
      linarith
    · rw [eps]
      exact mul_ne_zero (norm_ne_zero_iff.1 (c.2.2.1.trans_ne one_ne_zero)) (cpow_ne_zero_iff.2 (.inl c0))
    · rw [eps, eps, show (1 / 2 - (-1 + x) : ℂ) = 1 / 2 - (0 + x) + 1 by ring, cpow_add _ _ c0, cpow_one, mul_assoc]
  exact ⟨key A 0 (shift_zero A), u', p.symm, fun x => key _ x (shift_twist A x)⟩

theorem cuspidal (J : GrandRiemannIsobaric) : GrandRiemannCuspidal := fun k _ π => by
  obtain ⟨π₀, x, u, e⟩ := ReciprocityAllWeights.GaloisAwayFromEll.exists_unitary π.2 π.f
  have e' : π = normTwist x (AutomorphicTensorProduct.cf π₀ π.2) := congrArg (AutomorphicTensorProduct.cf · π.2) e
  refine ⟨x, AutomorphicTensorProduct.cf π₀ π.2, u, e', ?_⟩
  have := (J k {AutomorphicTensorProduct.cf π₀ π.2} (Pairs.unit u)).2.2.2 x
  rwa [Multiset.map_singleton, ← e'] at this

theorem pairs (J : GrandRiemannIsobaric) (H : GrandRiemannWithPoles) (P : Pairs) : GrandRiemannPairs := fun k _ A B uA uB => by
  obtain ⟨Y, u, r, hF, hR, hC, -⟩ := P.1 k A B uA uB
  obtain ⟨Y', -, -, hF', hR', hC', one⟩ := P.1 k _ _ (J k A uA).2.1 (J k B uB).2.1
  obtain rfl : dualI Y = Y' := one _ (J k Y u).2.1 (.of_forall fun v => by
    rw [(dual_par Y).1, hF, tensorParameterFinite, tensorParameterFinite, (dual_par A).1, (dual_par B).1]
    exact (LocalCoefficients.wlf.laws _).dual_tensorParameter _ _)
  obtain ⟨T, C, η, Λ, c, z, n⟩ := (P.2.2.2.1 k A B uA uB).2.2.riemann
  rw [show (fun v => ParameterLFactorInv (tensorParameterFinite A B v)) = localLFactorInv Y from funext fun v => by rw [← hF]; rfl] at c
  obtain rfl := (H k Y u).2.1 _ _ _ _ _ c fun s e h => by
    have := z s e
    rw [h] at this
    norm_num at this
  exact ⟨Y, u, r, fun v => ⟨hF v, hF' v⟩, fun w => ⟨hR w, hR' w⟩, fun w => ⟨hC w, hC' w⟩, n, (J k Y u).1⟩

theorem lifts (J : GrandRiemannIsobaric) (L : Lift.GrandRiemann) : GrandRiemannLifts := fun k _ s E _ f h => by
  refine ⟨(L.2 k s E f h).1, (L.2 k s E f h).2.1, fun m r cont => ?_⟩
  obtain ⟨F, Y, -, -, -, -, a, -, -, -, -, -, -, u, b, c, d, e, -⟩ := (L.2 k s E f h).2.2 m r cont
  exact ⟨F, Y, a, u, b, c, d, e, (J k Y u).1⟩

theorem glue (E : St_euler) (O : St_order) (art : TotallyRealModularity.EllipticConductor.EpsilonExponentArtinConductor) (G : LanglandsGroup) (H : GrandRiemannWithPoles) (P : Pairs) (L : Lift.GrandRiemann)
    (N : NormPowers) (D : LocalConstantsAreDeligne) : Grand :=
  have J := isobaric E O art G H
  ⟨L.1, N, D, J, cuspidal J, pairs J H P, lifts J L⟩

end MainClauses.ArithmeticGeometry.Grand
