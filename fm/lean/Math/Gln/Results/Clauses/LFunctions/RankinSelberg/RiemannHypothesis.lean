import Gln.Results.Clauses.LFunctions.RankinSelberg.Statement
import Gln.Results.Clauses.LFunctions.RankinSelberg.ArchimedeanParameters
import Gln.Reciprocity.LocalLanglands.Compatibility.LocalGlobal
import Gln.Reciprocity.LocalLanglands.GodementJacquet.Tensor
import Gln.Reciprocity.LocalLanglands.GodementJacquet.ParameterFactors

set_option autoImplicit false

open NumberField Filter Complex
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace MainClauses.ArithmeticGeometry.Pairs
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob)

theorem base {D : Datum} (h : D.IsLanglands) : Base D :=
  ⟨compatibilityPrerequisites_holds, h, s_weil D, fun k => s_reps D k _, s_reps, fun k _ => lawsTranslation_holds compatibilityPrerequisites_holds D (s_weil D) k (h k _), s_circle, s_seg, s_bridge, s_chars, s_wt, s_factor⟩

variable {k : Fld} [NumberField k]

theorem bounded (G : LanglandsGroup) {A : Isob k} (u : AutomorphicTensorProduct.Unit A) (v : AutomorphicTensorProduct.Pl k) : ∀ a ∈ finiteParameter (ptV k v) A, a.2 = 0 :=
  G.elim fun D h => (Small.at_pt (ptV k v) A).2.2 (((localGlobal.2 D h).2.1 k).1 A u).choose_spec.2.temperedFin

theorem product (G : LanglandsGroup) : FunctorialProduct := fun k _ A B uA uB => by
  obtain ⟨D, hD⟩ := id G
  have b := base hD
  have cp := (localGlobal.2 D hD).1 k
  obtain ⟨ρ, hρ⟩ := (b.lawsA k).par A uA
  obtain ⟨ρ', hρ'⟩ := (b.lawsA k).par B uB
  obtain ⟨r, hr, e⟩ := (b.reps k).mul _ _ (fun g => (ρ g).trace) (fun g => (ρ' g).trace) ⟨ρ, hρ.2.1, fun _ _ => rfl⟩ ⟨ρ', hρ'.2.1, fun _ _ => rfl⟩
  obtain ⟨Y, hY⟩ := (b.lawsA k).aut _ r hr
  have cA := cp A _ ρ hρ
  have cB := cp B _ ρ' hρ'
  have cY := cp Y _ r hY
  have hC (τ) (u) : characterOnComplexUnits Y τ u = characterOnComplexUnits A τ u * characterOnComplexUnits B τ u := by
    obtain ⟨x, rfl⟩ := b.weil.embAll k (inc k) τ
    rw [← cY.complex, ← cA.complex, ← cB.complex]
    exact e _ (Inf.H_i D _ x u)
  have hP (P) (hP : P.IsMaximal) (σ) (hσ : σ ∈ WW k P) (c) : finiteParameterCharacter Y P σ c = finiteParameterCharacter A P σ c * finiteParameterCharacter B P σ c := by
    obtain ⟨p, x, rfl⟩ := b.weil.onto P hP
    rw [← cY.fin p x c σ hσ, ← cA.fin p x c σ hσ, ← cB.fin p x c σ hσ]
    exact e _ (Ind.loc_gal b hσ c).2
  have hF (v) : finiteParameter (ptV k v) Y = tensorParameterFinite A B v := by
    have at' (X : Isob k) : finiteParameterCharacter X (ptV k v).P = boundedParameterCharacter (ptV k v) (finiteParameter (ptV k v) X) := (Small.at_pt (ptV k v) X).2.1
    refine j_tensor (ptV k v) _ _ _ (bounded G uA v) (bounded G uB v) (bounded G hY.1 v) fun σ hσ c => ?_
    exact (congrFun₂ (at' Y) σ c).symm.trans ((hP _ (ptV k v).max σ hσ c).trans (congrArg₂ (· * ·) (congrFun₂ (at' A) σ c) (congrFun₂ (at' B) σ c)))
  refine ⟨Y, hY.1, ((b.lawsA k).dim _ r Y hY).symm, hF, fun w => ?_, fun w => ?_, fun Y' u h => ?_⟩
  · refine Arch.parR_ext _ _ (Arch.complex_parameter_eq_of_character_eq _ _ fun u => ?_) fun s => ?_
    · have := hC w.1.embedding u
      rw [characterOnComplexUnits, characterOnComplexUnits, characterOnComplexUnits, Inf.pE_real_eq_resRC_recR₂, Inf.pE_real_eq_resRC_recR₂, Inf.pE_real_eq_resRC_recR₂] at this
      exact this.trans (Arch.tC_resRC_tensor_eq _ _ u).symm
    · obtain ⟨x, hx⟩ := b.weil.embAll k (inc k) w.1.embedding
      have h := Inf.real_X b hx
      obtain ⟨f, -, hf, -⟩ := Inf.ray 1
      rw [tensorParameterReal, Arch.tR_tensor_eq, ← Inf.characterOnNontrivialCoset_eq _ w _ s (hf s), ← Inf.characterOnNontrivialCoset_eq _ w _ s (hf s), ← Inf.characterOnNontrivialCoset_eq _ w _ s (hf s), ← hx,
        ← cY.real x _ h, ← cA.real x _ h, ← cB.real x _ h]
      exact e _ (Inf.H_j D _ x _ h)
  · refine Arch.complex_parameter_eq_of_character_eq _ _ fun u => ?_
    have := hC w.1.embedding u
    rw [characterOnComplexUnits, characterOnComplexUnits, characterOnComplexUnits, Inf.pE_complex_eq_recC₂, Inf.pE_complex_eq_recC₂, Inf.pE_complex_eq_recC₂] at this
    exact this.trans (Arch.tC_bind_add_eq_mul _ _ u).symm
  · refine compatibilityPrerequisites_holds.inn.smo k Y' Y u hY.1 ?_
    filter_upwards [h, Loc.sph_ae compatibilityPrerequisites_holds Y', Loc.sph_ae compatibilityPrerequisites_holds Y] with v h s' s
    rw [← (Loc.unr compatibilityPrerequisites_holds u s').2, ← (Loc.unr compatibilityPrerequisites_holds hY.1 s).2, h, hF]

theorem factors : RankinSelbergFactors := fun k _ π π' v => by
  refine ⟨(LocalCoefficients.wlf.psi.std _).2, fun ψ psi => ?_⟩
  have sha (σ : CF k) := _root_.RankinSelbergTheory.Main.sha k σ.rk σ.f v ψ σ.2 psi.1 psi.2
  refine ⟨LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds (ptV k v) _ _ (π.f.loc v) (π'.f.loc v) ψ π.2 π'.2 (sha π).1 (sha π').1 psi (sha π).2 (sha π').2, fun P Pd ε le s => ?_⟩
  rw [tensorParameterFinite, Loc.recF_one, Loc.recF_one]
  exact (localGlobal.1.1 (ptV k v)).pair _ _ _ _ ψ P Pd ε π.2 π'.2 (sha π).1 (sha π').1 psi (sha π).2 (sha π').2 le s

theorem parameterLFactorInv_dual {x : Pt} {φ : Par x} (h0 : ∀ a ∈ φ, a.2 = 0) (s : ℂ) : ParameterLFactorInv (dualP φ) s = conj (ParameterLFactorInv φ (conj s)) := by
  rw [ParameterLFactorInv, ParameterLFactorInv, dualP, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
  have d := E.unr_dual a.1
  show (if IsUnramifiedIrreducible ((locOf x).dual a.1).1 then 1 - ((locOf x).dual a.1).1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-(s + (-a.2 : ℝ) + (a.1.2 : ℂ) / 2)) else 1) =
    conj (if IsUnramifiedIrreducible a.1.1 then 1 - a.1.1.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-(conj s + (a.2 : ℝ) + (a.1.2 : ℂ) / 2)) else 1)
  by_cases u : IsUnramifiedIrreducible a.1.1
  · rw [if_pos (d.1.2 u), if_pos u, d.2 u, h0 a ha, inv_eq_conj (u.norm weil x)]
    have : (x.q : ℂ) ^ (-(s + (a.1.2 : ℂ) / 2)) = conj ((x.q : ℂ) ^ (-(conj s + (a.1.2 : ℂ) / 2))) := by
      have := cpow_conj (x.q : ℂ) (-(conj s + (a.1.2 : ℂ) / 2)) (by rw [natCast_arg]; exact Real.pi_pos.ne)
      simpa only [map_neg, map_add, map_div₀, conj_conj, map_natCast, map_ofNat] using this
    simp only [map_sub, map_mul, map_one, neg_zero, ofReal_zero, add_zero, this]
  · rw [if_neg fun h => u (d.1.1 h), if_neg u, map_one]

theorem pair_dual (G : LanglandsGroup) {A B : Isob k} (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (v) (s) :
    ParameterLFactorInv (dualP (tensorParameterFinite A B v)) s = conj (ParameterLFactorInv (tensorParameterFinite A B v) (conj s)) := parameterLFactorInv_dual (snd_eq_zero_of_mem_tenP (bounded G uA v) (bounded G uB v)) s

theorem riemann (G : LanglandsGroup) {A B : Isob k} (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) :
    ∃ n, PairRiemann A B (fun v => ParameterLFactorInv (tensorParameterFinite A B v)) (fun v => epsPsi (ptV k v) (AutomorphicTensorProduct.ψv v) (tensorParameterFinite A B v)) n := by
  obtain ⟨Y, u, -, hF, hR, hC, -⟩ := product G k A B uA uB
  have c := (ofInterface G).2
  have e1 : (fun v => ParameterLFactorInv (tensorParameterFinite A B v)) = localLFactorInv Y := funext fun v => by rw [← hF]; rfl
  have e2 : (fun v => epsPsi (ptV k v) (AutomorphicTensorProduct.ψv v) (tensorParameterFinite A B v)) = localEpsilonFactor Y := funext fun v => by rw [← hF]; rfl
  have e3 : pairShifts A B = shifts Y := by simp only [pairShifts, ← hR, ← hC]; rfl
  have e4 (s) : pairArchimedeanLFactorInv A B s = inverseArchimedeanLFactor Y s := by simp only [pairArchimedeanLFactorInv, ← hR, ← hC]; rfl
  have e5 : pairEpsInf A B = epsInf Y := by
    simp only [pairEpsInf, ← hR, ← hC]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun w _ => congrArg Multiset.prod (Multiset.map_congr rfl fun a _ => ?_)) rfl
    rcases a with ⟨a | a, x⟩ <;> rfl
  obtain ⟨T, C, η, Λ, h, z⟩ := c.grandRiemann k Y u
  obtain ⟨r1, r2, r3⟩ := c.rootNumber k Y u
  rw [e1, e2]
  refine ⟨fun t => T.count t, ⟨T, C, η, Λ, e3 ▸ h, z, fun _ => rfl⟩, fun s => ?_, r1, ?_⟩
  · rw [e3, e4, r2]
  · rw [e3, e5]
    exact r3

section poles
variable {K : Type} [Field K] [NumberField K] {L L' : RamanujanSelberg.Pl K → ℂ → ℂ} {μ μ' : Multiset ℂ} {T T' : Multiset ℝ} {C C' : ℝ} {η η' : ℂ} {Λ Λ' : ℂ → ℂ}

theorem completes_mul (h : Completes L μ T C η Λ) (h' : Completes L' μ' T' C' η' Λ') :
    Completes (fun v s => L v s * L' v s) (μ + μ') (T + T') (C * C') (η * η') (Λ * Λ') := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h'
  refine ⟨fun x m => (Multiset.mem_add.1 m).elim (a1 x) (b1 x), mul_pos a2 b2, by rw [norm_mul, a3, b3, one_mul], a4.mul b4, fun s => ?_, fun s hs => ?_⟩
  · rw [Pi.mul_apply, Pi.mul_apply, a5 s, b5 s, map_mul]
    ring
  · simp only [mul_inv]
    convert (a6 s hs).mul (b6 s hs) using 1
    simp only [Multiset.map_add, Multiset.prod_add, Pi.mul_apply, ofReal_mul, mul_cpow_ofReal_nonneg a2.le b2.le]
    ring

theorem cross (h : Completes L μ T C η Λ) {f Q : ℂ → ℂ} (df : Differentiable ℂ f) (dQ : Differentiable ℂ Q)
    (hf : ∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re → ∃ a, HasProd (fun v => (L v s)⁻¹) a ∧ f s = Q s * a) (s : ℂ) :
    Λ s * Two.G μ s * Q s = f s * ((C : ℂ) ^ (s / 2) * Two.R T s) := by
  obtain ⟨x, hf⟩ := hf
  have c0 : (C : ℂ) ≠ 0 := ofReal_ne_zero.2 h.2.1.ne'
  refine congrFun (Two.half (F := fun s => Λ s * Two.G μ s * Q s) (G := fun s => f s * ((C : ℂ) ^ (s / 2) * Two.R T s))
    ((h.2.2.2.1.mul (Two.G_diff μ)).mul dQ) (df.mul ((Differentiable.const_cpow (by fun_prop) (.inl c0)).mul (Two.R_diff T))) (max 1 x) fun s hs => ?_) s
  have h1 := (le_max_left _ _).trans_lt hs
  obtain ⟨a, p, e⟩ := hf s ((le_max_right _ _).trans_lt hs)
  have e' : Λ s * Two.G μ s / ((C : ℂ) ^ (s / 2) * Two.R T s) = a := (h.2.2.2.2.2 s h1).unique p
  have n : (C : ℂ) ^ (s / 2) * Two.R T s ≠ 0 := mul_ne_zero (cpow_ne_zero_iff.2 (.inl c0)) (Two.R_ne T h1)
  rw [div_eq_iff n] at e'
  show Λ s * Two.G μ s * Q s = f s * ((C : ℂ) ^ (s / 2) * Two.R T s)
  rw [e', e]
  ring

theorem R_zero (t : ℝ) : Two.R T (1 + t * I) = 0 ↔ t ∈ T := by
  rw [Two.R, Multiset.prod_eq_zero_iff, Multiset.mem_map]
  refine ⟨fun ⟨τ, m, e⟩ => ?_, fun m => ⟨t, m, by ring⟩⟩
  rcases mul_eq_zero.1 e with e | e
  · simpa using congrArg re e
  · have : t - τ = 0 := by simpa using congrArg im e
    rwa [sub_eq_zero.1 this]

theorem empty (hμ : ∀ x ∈ μ, 0 ≤ x.re) (z : ∀ s, Λ s = 0 → s.re = 1 / 2) {g : ℂ → ℂ} (e : ∀ s, Λ s * Two.G μ s = g s * Two.R T s) : T = 0 := by
  refine Multiset.eq_zero_of_forall_notMem fun t m => ?_
  have h := e (1 + t * I)
  rw [(R_zero t).2 m, mul_zero] at h
  rcases mul_eq_zero.1 h with h | h
  · have := z _ h
    norm_num at this
  · obtain ⟨x, hx, e⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
    have := hμ x hx
    exact Gammaℝ_ne_zero_of_re_pos (s := 1 + t * I + x) (by simp; linarith) (inv_eq_zero.1 e)

theorem simple (h : Completes L μ T C η Λ) (z : ∀ s, Λ s = 0 → s.re = 1 / 2) {f : ℂ → ℂ} (df : Differentiable ℂ f) {t : ℝ} (f0 : f (1 + t * I) ≠ 0)
    (hf : ∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re → ∃ a, HasProd (fun v => (L v s)⁻¹) a ∧ f s = (s - 1 - t * I) * a) : T = {t} := by
  have e := cross (Q := fun s => s - 1 - t * I) h df (by fun_prop) hf
  have c0 : (C : ℂ) ≠ 0 := ofReal_ne_zero.2 h.2.1.ne'
  have m : t ∈ T := by
    have := e (1 + t * I)
    rw [show (1 + t * I - 1 - t * I : ℂ) = 0 by ring, mul_zero] at this
    exact (R_zero t).1 ((mul_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left f0)).resolve_left (cpow_ne_zero_iff.2 (.inl c0)))
  obtain ⟨U, rfl⟩ := Multiset.exists_cons_of_mem m
  have : U = 0 := empty (g := fun s => f s * (C : ℂ) ^ (s / 2) * (s - t * I)) h.1 z (congrFun (Two.half (h.2.2.2.1.mul (Two.G_diff μ))
    (((df.mul (Differentiable.const_cpow (by fun_prop) (.inl c0))).mul (by fun_prop)).mul (Two.R_diff U)) 1 fun s hs => by
      have n : s - 1 - t * I ≠ 0 := fun e => by
        have := congrArg re e
        simp at this
        linarith
      refine mul_right_cancel₀ n ((e s).trans ?_)
      simp only [Two.R, Multiset.map_cons, Multiset.prod_cons, Pi.mul_apply]
      ring))
  rw [this]
  rfl
end poles

theorem unit {π : CF k} (u : π.f.Unitary) : AutomorphicTensorProduct.Unit {π} := fun _ m => Multiset.mem_singleton.1 m ▸ u

theorem family (π π' : CF k) : ∃ (P Pd : AutomorphicTensorProduct.Pl k → Polynomial ℂ) (ε : AutomorphicTensorProduct.Pl k → ℂ → ℂ), ∀ v, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.f.loc v) (π'.f.loc v) (AutomorphicTensorProduct.ψv v) (P v) (Pd v) (ε v) := by
  choose P Pd ε h using fun v => ((factors k π π' v).2 _ (factors k π π' v).1).1
  exact ⟨P, Pd, ε, h⟩

theorem cuspidal (G : LanglandsGroup) : RankinSelbergRiemann := fun k _ π π' u u' => by
  refine ⟨family π π', fun P Pd ε J => ?_⟩
  have F (v) := ((factors k π π' v).2 _ (factors k π π' v).1).2 _ _ _ (J v)
  obtain ⟨n, h⟩ := riemann G (unit u) (unit u')
  have e1 : (fun v => ParameterLFactorInv (tensorParameterFinite {π} {π'} v)) = fun v s => (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) := funext₂ fun v s => (F v s).1.symm
  have e2 : (fun v => epsPsi (ptV k v) (AutomorphicTensorProduct.ψv v) (tensorParameterFinite {π} {π'} v)) = ε := funext₂ fun v s => (F v s).2.2.symm
  rw [e1, e2] at h
  refine ⟨fun v => LocalHarmonicAnalysis.WhittakerTypeLFactors.poly_ext (v := v) fun s => ?_, ?_, h.gamma, h.unramified, h.rootNumber⟩
  · have q : (SymplecticTransfer.qv v : ℂ) ^ (-s) = conj ((SymplecticTransfer.qv v : ℂ) ^ (-conj s)) := by rw [Two.pow_conj (SymplecticTransfer.residueCard_pos₃ v), map_neg, conj_conj]
    refine (F v s).2.1.trans ((pair_dual G (unit u) (unit u') v s).trans ?_)
    rw [← (F v _).1]
    show _ = ((P v).map (starRingEnd ℂ)).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s))
    rw [q, Polynomial.eval_map, Polynomial.eval₂_hom]
  obtain ⟨T, C, η, Λ, c, z, -⟩ := h.riemann
  obtain ⟨E0, E1⟩ := _root_.RankinSelbergTheory.Main.ent k _ _ π.f π'.f P Pd ε π.2 π'.2 u u' J
  have one (t) (d : RankinSelbergTheory.Du π.f π'.f t) : T = {t} := let ⟨_, df, _, f0, hf⟩ := E1 t d; simple c z df f0 hf
  refine ⟨T, C, η, Λ, c, z, fun t => ?_⟩
  split_ifs with d
  · rw [one t d, Multiset.count_singleton_self]
  · by_cases a : ∃ t, RankinSelbergTheory.Du π.f π'.f t
    · obtain ⟨t', d'⟩ := a
      rw [one t' d', Multiset.count_eq_zero, Multiset.mem_singleton]
      rintro rfl
      exact d d'
    · obtain ⟨f, df, -, hf⟩ := E0 fun t d => a ⟨t, d⟩
      rw [empty (T := T) (g := fun s => f s * (C : ℂ) ^ (s / 2)) c.1 z fun s => by
        simpa only [Pi.one_apply, mul_one, mul_assoc] using cross (Q := 1) c df (differentiable_const 1) hf s, Multiset.count_zero]

theorem tensorParameterFinite_eq_bind (A B : Isob k) (v) : tensorParameterFinite A B v = (A ×ˢ B).bind fun p => tensorParameterFinite {p.1} {p.2} v := by
  show _ = (A.bind fun a => B.map (Prod.mk a)).bind _
  simp only [tensorParameterFinite, finiteParameter, tenP, Multiset.bind_assoc, Multiset.bind_map, Multiset.singleton_bind]
  exact Multiset.bind_congr fun π _ => Multiset.bind_bind _ _

theorem isobaric (G : LanglandsGroup) : IsobaricRankinSelbergRiemann := fun k _ A B uA uB => by
  obtain ⟨n, h⟩ := riemann G uA uB
  have key (M : Multiset (CF k × CF k)) (hM : ∀ p ∈ M, p.1.f.Unitary ∧ p.2.f.Unitary) : ∃ μ T C η Λ,
      Completes (fun v : AutomorphicTensorProduct.Pl k => ParameterLFactorInv (M.bind fun p => tensorParameterFinite {p.1} {p.2} v : Par (ptV k v))) μ T C η Λ ∧ (∀ s, Λ s = 0 → s.re = 1 / 2) ∧
      ∀ t, T.count t = M.countP fun p => RankinSelbergTheory.Du p.1.f p.2.f t := by
    induction M using Multiset.induction_on with
    | empty =>
      refine ⟨0, 0, 1, 1, 1, ⟨by simp, one_pos, norm_one, differentiable_const 1, by simp, fun s _ => ?_⟩, by simp, by simp⟩
      simpa [ParameterLFactorInv] using hasProd_one
    | cons p M ih =>
      obtain ⟨μ, T, C, η, Λ, c, z, m⟩ := ih fun q hq => hM q (Multiset.mem_cons_of_mem hq)
      obtain ⟨u, u'⟩ := hM p (Multiset.mem_cons_self _ _)
      obtain ⟨P, Pd, ε, J⟩ := family p.1 p.2
      obtain ⟨T', C', η', Λ', c', z', m'⟩ := ((cuspidal G k p.1 p.2 u u').2 P Pd ε J).2.riemann
      refine ⟨_, _, _, _, _, (congrArg (fun L => Completes L _ _ _ _ _) (funext₂ fun v s => ?_)).mp (completes_mul c c'),
        fun s e => (mul_eq_zero.1 e).elim (z s) (z' s), fun t => ?_⟩
      · rw [(((factors k p.1 p.2 v).2 _ (factors k p.1 p.2 v).1).2 _ _ _ (J v) s).1]
        simp only [ParameterLFactorInv, Multiset.cons_bind, Multiset.map_add, Multiset.prod_add]
        exact mul_comm _ _
      · rw [Multiset.count_add, m, m', Multiset.countP_cons]
  obtain ⟨μ, T, C, η, Λ, c, z, m⟩ := key (A ×ˢ B) fun p hp => ⟨uA _ (Multiset.mem_product.1 hp).1, uB _ (Multiset.mem_product.1 hp).2⟩
  simp only [← tensorParameterFinite_eq_bind] at c
  obtain rfl := (h.rootNumber _ _ _ _ _ c).1
  exact ⟨tensorParameterFinite_eq_bind A B, pair_dual G uA uB, ⟨T, C, η, Λ, c, z, m⟩, h.gamma, h.unramified, h.rootNumber⟩

theorem gamma (G : LanglandsGroup) : ArchimedeanGamma := fun k _ π π' u u' => by
  refine ⟨(_root_.RankinSelbergTheory.Main.fe k _ _ π.f π'.f π.2 π'.2 u u').imp fun a => .imp fun b h => h _ _ u u' (Cmp.same_self _) (Cmp.same_self _), fun a b ⟨_, db, _, b0, H⟩ => ?_⟩
  obtain ⟨P, Pd, ε, J⟩ := family π π'
  have F (v) := ((factors k π π' v).2 _ (factors k π π' v).1).2 _ _ _ (J v)
  obtain ⟨f, g, Q, df, dg, dQ, Q0, ⟨x, hx⟩, ⟨y, hy⟩, fe⟩ := H P Pd ε J
  obtain ⟨n, h⟩ := riemann G (unit u) (unit u')
  obtain ⟨T, C, η, Λ, c, z, -⟩ := h.riemann
  have Λ0 : Λ ≠ 0 := fun e => by
    have := z 0 (by rw [e]; rfl)
    norm_num at this
  have t := (s_two k _ _ T C η Λ c Λ0).2 (fun v => ParameterLFactorInv (tensorParameterFinite {π} {π'} v)) (fun v => ParameterLFactorInv (dualP (tensorParameterFinite {π} {π'} v))) f g Q
    (fun s => a s / b s * ∏ᶠ v, ε v s) (max x y) ∅ (fun v => ⟨Loc.L_diff _, Loc.L_diff _, Loc.L_diff _, Loc.L_ne _, Loc.L_ne _, Loc.L_ne _⟩) df dg dQ Q0
    (fun s hs => by
      obtain ⟨c, c1, c2⟩ := hx s ((le_max_left _ _).trans_lt hs)
      obtain ⟨d, d1, d2⟩ := hy s ((le_max_right _ _).trans_lt hs)
      exact ⟨c, d, (congrArg (fun F => HasProd F c) (funext fun v : AutomorphicTensorProduct.Pl k => congrArg (·⁻¹) (F v s).1)).mp c1, c2,
        (congrArg (fun F => HasProd F d) (funext fun v : AutomorphicTensorProduct.Pl k => congrArg (·⁻¹) (F v s).2.1)).mp d1, d2⟩)
    ((Two.ne db b0).mono fun s n => mul_right_cancel₀ n (by
      show f s * b s = a s / b s * (∏ᶠ v, ε v s) * g (1 - s) * b s
      rw [fe s]
      field_simp))
    fun v _ => ⟨rfl, funext (pair_dual G (unit u) (unit u') v)⟩
  refine t.mono fun s e => ?_
  have r : η * (C : ℂ) ^ (1 / 2 - s) = pairEpsInf {π} {π'} * ∏ᶠ v, ε v s :=
    ((h.rootNumber _ _ _ _ _ c).2 s).trans (congrArg _ (finprod_congr fun v => (F v s).2.2.symm))
  have n : ∏ᶠ v, ε v s ≠ 0 := right_ne_zero_of_mul (r ▸ mul_ne_zero (norm_ne_zero_iff.1 (by rw [c.2.2.1]; exact one_ne_zero))
    (cpow_ne_zero_iff.2 (.inl (ofReal_ne_zero.2 c.2.1.ne'))))
  simp only [Finset.prod_empty, mul_one] at e
  rw [r] at e
  show a s / b s = pairEpsInf {π} {π'} * GammaRealQuotient (pairShifts {π} {π'}) s
  refine mul_right_cancel₀ n (e.symm.trans ?_)
  ring

end MainClauses.ArithmeticGeometry.Pairs

theorem MainClauses.ArithmeticGeometry.pairs_of (G : LocalLanglandsTheory.LanglandsGroup) : MainClauses.ArithmeticGeometry.Pairs :=
  ⟨Pairs.product G, Pairs.factors, Pairs.cuspidal G, Pairs.isobaric G, Pairs.gamma G⟩
