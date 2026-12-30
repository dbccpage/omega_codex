import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.Steps
import Gln.Results.Clauses.LFunctions.Varieties.SignAndGrowth
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.SatakeParametersWeights
import Gln.Results.Clauses.LFunctions.RankinSelberg.RiemannHypothesis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField IsDedekindDomain Matrix Filter Complex Polynomial SymmetricPowerDeduction.Loc
open scoped ComplexConjugate

namespace MainClauses.ArithmeticGeometry.DualFunctionalEquation

theorem roots_inv {E : Type} [Field E] [IsAlgClosed E] {n : ℕ} {M N : Matrix (Fin n) (Fin n) E} (h : N * M = 1) :
    N.charpoly.roots = M.charpoly.roots.map (·⁻¹) := by
  have det : M.det = M.charpoly.roots.prod := det_eq_prod_roots_charpoly M
  have ne : M.det ≠ 0 := right_ne_zero_of_mul_eq_one (a := N.det) (by rw [← det_mul, h, det_one])
  have card : M.charpoly.roots.card = n := by rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin]
  have split : (M.charpoly.roots.map fun a => X - C a).prod = M.charpoly :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq (charpoly_monic M) IsAlgClosed.card_roots_eq_natDegree
  rw [← roots_multiset_prod_X_sub_C (M.charpoly.roots.map (·⁻¹))]
  refine congrArg _ (eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (0 : E)).infinite_compl.mono fun x (hx : x ≠ 0) => mul_right_cancel₀ ne ?_))
  have key : (scalar (Fin n) x - N) * M = (-x) • (scalar (Fin n) x⁻¹ - M) := by
    rw [sub_mul, h, scalar_apply, scalar_apply, ← smul_one_eq_diagonal, ← smul_one_eq_diagonal, smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hx,
      smul_mul_assoc, one_mul, neg_smul, neg_smul, one_smul]
    abel
  rw [eval_charpoly, ← det_mul, key, det_smul, ← eval_charpoly, Fintype.card_fin, det]
  rw [det] at ne
  generalize M.charpoly.roots = s at card split ne
  rw [← split, ← card, eval_multiset_prod, eval_multiset_prod]
  simp only [Multiset.map_map, Function.comp_def, eval_sub, eval_X, eval_C]
  conv_rhs => rw [← Multiset.map_id' s, Multiset.map_map]
  rw [← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul, ← Multiset.prod_map_mul]
  refine congrArg _ (Multiset.map_congr rfl fun a mem => ?_)
  have : a ≠ 0 := fun k => ne (Multiset.prod_eq_zero (k ▸ mem))
  simp only [Function.comp_def]
  field_simp
  ring

private theorem dual_comp {G H E : Type} [Group G] [Group H] [Field E] {n : ℕ} (τ : G →* GL (Fin n) E) (f : H →* G) :
    (dual τ).comp f = dual (τ.comp f) := rfl

theorem roots_dual {G E E' : Type} [Group G] [Field E] [Field E'] [IsAlgClosed E'] (f : E →+* E') {n : ℕ} (τ : G →* GL (Fin n) E) (g : G) :
    ((dual τ g).val.charpoly.map f).roots = ((τ g).val.charpoly.map f).roots.map (·⁻¹) := by
  rw [show (dual τ g).val = ((τ g)⁻¹).valᵀ from rfl, charpoly_transpose, ← charpoly_map, ← charpoly_map]
  exact roots_inv (by rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ f.map_zero f.map_one])

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)}
  {A : AutomorphicTensorProduct.Isob F} {w : ℤ} {D D' : LocalFactors F} {m : ℕ} {C : ℝ} {η : ℂ} {Λ : ℂ → ℂ}

theorem isPure (h : IsPure σ R w) : IsPure σ (dual R) (-w) := h.mono fun 𝔭 k 𝔓 a b g c α root => by
  have := roots_dual (RingHom.id _) R g⁻¹
  rw [Polynomial.map_id, Polynomial.map_id] at this
  obtain ⟨β, mem, rfl⟩ := Multiset.mem_map.1 (this ▸ (mem_roots (charpoly_monic _).ne_zero).2 root)
  rw [map_inv₀, norm_inv, inv_pow, k 𝔓 a b g c β (isRoot_of_mem_roots mem), _root_.zpow_neg]

theorem matches_dual (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} (h : Matches σ ρ A) :
    Matches σ (dual ρ) (AutomorphicTensorProduct.dualI A) := h.mono fun v ⟨un, e⟩ => by
  have key (π) (mem : π ∈ A) : (∃ β, AutomorphicRepresentationsGL.HeckeM (π.f.dual.loc v) β) ∧ AutomorphicTensorProduct.sat (π.f.dual.loc v) = (AutomorphicTensorProduct.sat (π.f.loc v)).map (·⁻¹) := by
    obtain ⟨α, a⟩ := un π mem
    have u : Unr (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV F v) π.f) := (AutomorphicRepresentationsGL.Lt.hecke_sat LocalCoefficients.wlf (LocalCoefficients.Det.locP S) (x := WeilDeligneTheory.ptV F v) (LocalCoefficients.locF_holds _ _ π.f v).1.1 a).1
    have d := (LocalCoefficients.Det.parOps S π.rk (WeilDeligneTheory.ptV F v) π.f).1
    obtain ⟨_, -, p, q⟩ := PureGeometricRepresentations.hecke_of_unr S u
    obtain ⟨β, b, p', q'⟩ := PureGeometricRepresentations.hecke_of_unr (π := AutomorphicTensorProduct.cf π.f.dual π.2) (v := v) S
      (fun x hx => (LocalCoefficients.wlf.laws _).unramified_dualParameter u x (Multiset.mem_of_le d.le hx))
    exact ⟨⟨β, b⟩, p'.trans (q'.symm.trans ((congrArg sat d).trans (((LocalCoefficients.wlf.laws _).sat_dual u).trans (congrArg _ (q.trans p.symm)))))⟩
  refine ⟨Multiset.forall_mem_map_iff.2 fun π mem => (key π mem).1, fun 𝔓 a b g c => ?_⟩
  rw [roots_dual, e 𝔓 a b g c]
  rw [AutomorphicTensorProduct.satI, AutomorphicTensorProduct.satI, AutomorphicTensorProduct.dualI, Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun π mem => (key π mem).2.symm

theorem linv_twist_dual_eq_conj (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (h : IsExact σ R A fun _ => w) (v) (z : ℂ) :
    LocalLanglandsTheory.localLFactorInv (Factor.twist (AutomorphicTensorProduct.dualI A) (-w)) v z = conj (LocalLanglandsTheory.localLFactorInv (Factor.twist A w) v (conj z)) := by
  have d : LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV F v) (AutomorphicTensorProduct.dualI A) = dualP (l := WeilDeligneTheory.locOf (WeilDeligneTheory.ptV F v)) (LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV F v) A) :=
    (Multiset.bind_map ..).trans (.trans (Multiset.bind_congr fun π _ => (LocalCoefficients.Det.parOps S π.rk (WeilDeligneTheory.ptV F v) π.f).1) (Multiset.map_bind ..).symm)
  have e : LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV F v) (Factor.twist (AutomorphicTensorProduct.dualI A) (-w)) = dualP (l := WeilDeligneTheory.locOf (WeilDeligneTheory.ptV F v)) (LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV F v) (Factor.twist A w)) := by
    rw [Factor.recF_twist S, Factor.recF_twist S, d, Int.cast_neg, neg_div]
    exact (dualParameter_shift ..).symm
  refine (congrArg (ParameterLFactorInv · z) e).trans (Pairs.parameterLFactorInv_dual (fun a mem => ?_) z)
  rw [Factor.recF_twist S] at mem
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 mem
  obtain ⟨π, hπ, k⟩ := Multiset.mem_bind.1 hb
  have := PureGeometricRepresentations.exponent_eq S h hπ v b k
  show b.2 + (w : ℝ) / 2 = 0
  linarith

theorem differentiable_conj {f : ℂ → ℂ} (h : Differentiable ℂ f) : Differentiable ℂ fun z => conj (f (conj z)) := fun z => by
  have := (h (conj z)).conj_conj
  rwa [conj_conj] at this

theorem completes_conj {L : HeightOneSpectrum (𝓞 F) → ℂ → ℂ} {μ : Multiset ℂ} (h : LocalLanglandsTheory.Completes L μ (Multiset.replicate m 0) C η Λ) :
    LocalLanglandsTheory.Completes (fun v z => conj (L v (conj z))) (μ.map conj) (Multiset.replicate m 0) C (conj η) fun z => conj (Λ (conj z)) := by
  obtain ⟨re, pos, one, diff, eq, prod⟩ := h
  refine ⟨Multiset.forall_mem_map_iff.2 re, pos, (norm_conj η).trans one, differentiable_conj diff, fun s => ?_, fun s k => ?_⟩
  · beta_reduce
    rw [eq, map_mul, map_sub, map_one]
  · have := (prod (conj s) k).map (starRingEnd ℂ) continuous_conj
    simp only [Multiset.map_replicate, Multiset.prod_replicate, ofReal_zero, zero_mul, sub_zero] at this ⊢
    simpa only [Function.comp_def, map_inv₀, map_div₀, map_mul, map_multiset_prod, Multiset.map_map, Variety.conj_Gammaℝ, map_add, conj_conj,
      ← Variety.cpow_conj_of_pos pos.le, map_pow, map_sub, map_one, map_ofNat] using this

theorem isLambda {μ : Multiset ℂ} (gamma : ∀ z, (μ.map fun x => Gammaℝ (z + x)).prod = D.gamma w (z + w / 2))
    (h : LocalLanglandsTheory.Completes (fun v z => D.linv v (z + w / 2)) μ (Multiset.replicate m 0) C η Λ) (zeros : ∀ z, Λ z = 0 → z.re = 1 / 2) :
    IsLambda D w m fun s => Λ (s - w / 2) / (C : ℂ) ^ ((s - w / 2) / 2) := by
  obtain ⟨-, pos, -, diff, -, prod⟩ := h
  have re (s : ℂ) : (s - w / 2).re = s.re - w / 2 := by rw [← Factor.half, sub_re, ofReal_re]
  have c0 (z : ℂ) : (C : ℂ) ^ z ≠ 0 := fun k => pos.ne' (ofReal_eq_zero.1 ((cpow_eq_zero_iff _ _).1 k).1)
  refine ⟨(diff.comp (differentiable_id.sub_const _)).div (((differentiable_id.sub_const _).div_const _).const_cpow (.inl (ofReal_ne_zero.2 pos.ne')))
    fun _ => c0 _, fun s k => ?_, fun s k => ?_⟩
  · have := prod (s - w / 2) (by rw [re]; linarith)
    simp only [Multiset.prod_map_inv, gamma, Multiset.map_replicate, Multiset.prod_replicate, ofReal_zero, zero_mul, sub_zero, sub_add_cancel] at this
    convert this using 1
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · have := zeros _ ((div_eq_zero_iff.1 k).resolve_right (c0 _))
    rw [re] at this
    linarith

theorem equation (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (root : LocalLanglandsTheory.RootNumber) (aut : SerreFactorsAreAutomorphic) (art : ArtinConductor) (h : IsExact σ R A fun _ => w)
    (h' : IsExact σ (dual R) (AutomorphicTensorProduct.dualI A) fun _ => -w) (k : HasSerreLFunctionWithPoles σ R w m) (k' : HasSerreLFunction σ (dual R) (-w)) :
    ∃ D D' Λ Λ', IsFunctionalEquation σ R w m D D' Λ Λ' := by
  obtain ⟨⟨D, a⟩, done⟩ := k
  obtain ⟨⟨D', a'⟩, done'⟩ := k'
  obtain ⟨C, η, Λ, all⟩ := done D a.1
  have cond := art F ℓ σ r R D w _ C η Λ a.1 all
  obtain ⟨⟨μ, gamma, c⟩, zeros, eps⟩ := all
  obtain ⟨T', C', η', Λ', ⟨μ', gamma', c'⟩, -⟩ := done' D' a'.1
  have e : (fun v z => D.linv v (z + w / 2)) = LocalLanglandsTheory.localLFactorInv (Factor.twist A w) := by
    funext v z; rw [(aut F ℓ σ r R A w h D a.1).1, Factor.linv_twist_eq_shift S]
  have e' : (fun v z => D'.linv v (z + (-w : ℤ) / 2)) = LocalLanglandsTheory.localLFactorInv (Factor.twist (AutomorphicTensorProduct.dualI A) (-w)) := by
    funext v z; rw [(aut F ℓ σ r _ _ _ h' D' a'.1).1, Factor.linv_twist_eq_shift S]
  have cc := completes_conj c
  have e'' : (fun v z => conj (D.linv v (conj z + w / 2))) = LocalLanglandsTheory.localLFactorInv (Factor.twist (AutomorphicTensorProduct.dualI A) (-w)) := by
    funext v z; rw [linv_twist_dual_eq_conj S h, ← e]
  rw [e''] at cc
  have same : μ.map conj = μ' := ((root F _ (Factor.unit h')).2.2 _ _ _ _ _ cc).1.trans ((root F _ (Factor.unit h')).2.2 _ _ _ _ _ (e' ▸ c')).1.symm
  rw [same, ← e'] at cc
  replace zeros (z : ℂ) (k : Λ (z + w / 2) = 0) : z.re = 1 / 2 := by
    have := zeros _ k
    rw [← Factor.half, add_re, ofReal_re] at this
    linarith
  refine ⟨D, D', _, _, a, a', isLambda gamma c zeros, isLambda gamma' cc fun z k => zeros (conj z) ((map_eq_zero _).1 k),
    ⟨eps.1, C, η, c.2.1, cond, c.2.2.1, fun s => (eps.2 s).symm⟩, fun s => ?_⟩
  have ne : (C : ℂ) ≠ 0 := ofReal_ne_zero.2 c.2.1.ne'
  have fe := c.2.2.2.2.1 (s - w / 2)
  beta_reduce at fe ⊢
  rw [fe, LocalFactors.epsilon, ← eps.2, show 1 - s - ((-w : ℤ) : ℂ) / 2 = 1 - (s - w / 2) by push_cast; ring, map_sub _ 1, map_one,
    show (w + 1 : ℂ) / 2 - s = (1 - (s - w / 2)) / 2 - (s - w / 2) / 2 by ring, cpow_sub _ _ ne]
  have c0 (z : ℂ) : (C : ℂ) ^ z ≠ 0 := fun k => ne ((cpow_eq_zero_iff _ _).1 k).1
  generalize (1 - (s - (w : ℂ) / 2)) / 2 = x
  generalize (s - (w : ℂ) / 2) / 2 = y
  have := c0 x
  have := c0 y
  field_simp

theorem pure (geo : St_geometric) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (root : LocalLanglandsTheory.RootNumber) (aut : SerreFactorsAreAutomorphic) (art : ArtinConductor) (poles : SerrePolesOfExact)
    (main : PureRepresentations) : PureFunctionalEquation := fun F _ c ℓ _ σ r R w g p => by
  have g' : IsGeometric ((dual R).comp c.autCongr.symm.toMonoidHom) := by
    rw [dual_comp]; exact geo F ℓ r _ g
  have a' := main F c ℓ σ r _ _ g' (isPure p)
  obtain ⟨A, alg, k, ex, -⟩ := (main F c ℓ σ r R w g p).form
  obtain ⟨A', -, k', ex', one⟩ := a'.form
  obtain rfl := one (AutomorphicTensorProduct.dualI A) (.inl (by rw [dual_comp]; exact matches_dual S k))
  obtain ⟨m, tate, has⟩ := poles F ℓ σ r R _ A w ex g.continuous alg k
  obtain ⟨D, D', Λ, Λ', fe⟩ := equation S root aut art ex ex' has a'.serre
  exact ⟨g', isPure p, a', ⟨A, ex, ex', k, k'⟩, m, D, D', Λ, Λ', tate, fe⟩

end MainClauses.ArithmeticGeometry.DualFunctionalEquation
