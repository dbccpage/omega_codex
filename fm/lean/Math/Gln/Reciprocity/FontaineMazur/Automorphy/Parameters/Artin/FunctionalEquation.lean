import Gln.Reciprocity.FontaineMazur.Automorphy.Parameters.EpsilonExponent
import Gln.Reciprocity.FontaineMazur.Local.Parameters.Product
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.DeligneTheorems
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas

noncomputable section

open NumberField IsDedekindDomain Filter Topology FontaineMazurTheory.Local.Parameters SymmetricPowerDeduction.Loc
open scoped ComplexConjugate

namespace FontaineMazurTheory.Automorphy.Parameters.Artin

theorem hasEquation_of_quotients {R : Parameter chosen} {f g P Q : ℂ → ℂ} {N : ℕ} {c : ℂ} (df : Differentiable ℂ f) (dg : Differentiable ℂ g)
    (dP : Differentiable ℂ P) (dQ : Differentiable ℂ Q) (P0 : P ≠ 0) (Q0 : Q ≠ 0) (hf : ∀ᶠ s in Order.right, f s = P s * R.completed s)
    (hg : ∀ᶠ s in Order.right, g s = Q s * conj (R.completed (conj s))) (pos : 0 < N)
    (eq : ∀ s, f s * Q (1 - s) = c * (N : ℂ) ^ (-s) * P s * g (1 - s)) : R.HasEquation N := by
  have flip {F : ℂ → ℂ} (d : Differentiable ℂ F) : Differentiable ℂ fun s => conj (F (conj s)) := fun s => by
    simpa [Function.comp_def] using (d (conj s)).conj_conj
  have ne {F : ℂ → ℂ} (d : Differentiable ℂ F) (z) (h : F z ≠ 0) : ∀ᶠ s in codiscrete ℂ, F s ≠ 0 :=
    AnalyticOnNhd.preimage_zero_mem_codiscrete (fun z _ => d.analyticAt z) h
  obtain ⟨a, ha⟩ := Function.ne_iff.1 P0
  obtain ⟨b, hb⟩ := Function.ne_iff.1 Q0
  obtain ⟨x, hx⟩ := Order.eventually_right.1 hf
  have same : ∀ s, g s * conj (P (conj s)) = Q s * conj (f (conj s)) := by
    obtain ⟨z, hz⟩ := (Order.eventually_near (hg.and (Order.eventually_gt x))).exists
    refine congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => (dg.fun_mul (flip dP)).analyticAt z)
      (fun z _ => (dQ.fun_mul (flip df)).analyticAt z) (hz.mono fun s h => ?_))
    simp only [h.1, hx (conj s) h.2, map_mul]; ring
  refine ⟨pos, fun s => if P s = 0 then R.completed s else f s / P s, c * (N : ℂ) ^ (-(1 / 2) : ℂ),
    fun z => ((df.analyticAt z).meromorphicAt.div (dP.analyticAt z).meromorphicAt).congr
      ((Order.of_codiscrete (ne dP a ha) z).mono fun s h => (if_neg h).symm),
    ⟨x, fun s hs => ite_eq_left_iff.2 fun h => by rw [hx s hs, mul_div_cancel_left₀ _ h]⟩, ?_⟩
  filter_upwards [ne dP a ha, ne (dQ.comp (differentiable_id.const_sub 1)) (1 - b) (by simpa using hb),
    ne ((flip dP).comp (differentiable_id.const_sub 1)) (1 - conj a) (by simpa using ha)] with s h₁ h₂ h₃
  have same := same (1 - s)
  simp only [Function.comp_apply, id, map_sub, map_one] at h₂ h₃ same
  rw [if_neg h₁, if_neg ((map_ne_zero _).1 h₃), mul_assoc c, ← Complex.cpow_add _ _ (mod_cast pos.ne'),
    show -(1 / 2) + (1 / 2 - s) = -s by ring, map_div₀, ← mul_div_assoc, div_eq_div_iff h₁ h₃]
  refine mul_left_cancel₀ h₂ ?_
  linear_combination conj (P (1 - conj s)) * eq s + c * (N : ℂ) ^ (-s) * P s * same

theorem invLFactor_dual_eq_conj {x : WeilDeligneTheory.Pt} (a : WeilDeligneTheory.IrrF x) (s : ℂ) :
    (WeilDeligneTheory.locOf x).Linv ((WeilDeligneTheory.locOf x).dual a) s = conj ((WeilDeligneTheory.locOf x).Linv a (conj s)) := by
  have laws := LocalCoefficients.wlf.laws x
  by_cases unr : WeilDeligneTheory.IsUnramifiedIrreducible a.1
  · obtain ⟨⟨-, unr'⟩, inv⟩ := laws.unr_dual (a.1, 0) ⟨rfl, unr⟩
    refine (if_pos unr').trans (Eq.trans ?_ (congrArg conj (if_pos unr).symm))
    rw [map_sub, map_one, map_mul]
    refine congrArg (1 - ·) (congrArg₂ _ (inv.trans (Complex.inv_eq_conj (laws.unr_dim (a.1, 0) ⟨rfl, unr⟩).2)) ?_)
    change (x.q : ℂ) ^ (-(s + (a.2 : ℂ) / 2)) = _
    simpa [map_ofNat] using Complex.cpow_conj x.q (-(conj s + (a.2 : ℂ) / 2)) (by simp [Real.pi_ne_zero.symm])
  · refine (if_neg fun k => unr ?_).trans ((map_one conj).symm.trans (congrArg conj (if_neg unr).symm))
    exact ((congrArg (WeilDeligneTheory.locOf x).unr (laws.dual_dual (a.1, 0))).mp (laws.unr_dual ((WeilDeligneTheory.locOf x).dual (a.1, 0)) ⟨rfl, k⟩).1).2

theorem parameterLFactorInv_dual₄ {l : SymmetricPowerDeduction.Loc} {φ : l.Par} (temp : IsTemperedParameter₂ φ) (h : ∀ a ∈ φ, ∀ s, l.Linv (l.dual a.1) s = conj (l.Linv a.1 (conj s))) (s : ℂ) :
    ParameterLFactorInv (dualP φ) s = conj (ParameterLFactorInv φ (conj s)) := by
  simp only [ParameterLFactorInv, dualP, map_multiset_prod, Multiset.map_map]
  exact congrArg _ (Multiset.map_congr rfl fun a mem => by simp [temp a mem, h a mem])

abbrev base : SymmetricPowerDeduction.TotallyRealSubfield := ⟨rationals, by have := finrank_rationals; exact Module.finite_of_finrank_eq_succ this, inferInstance⟩

def noForms : WeilDeligneTheory.Rest :=
  ⟨fun _ => Unit, fun _ => 0, fun _ _ => 0, fun _ => (), id, fun _ => id, fun _ _ _ _ => ∅, fun _ _ _ => ⟨0, 1⟩, fun _ => True, fun _ _ => 0,
    fun _ => True, fun _ => ()⟩

def family (θ : CharactersWithLocalConditions.G → ℂ) : TotallyRealAndCMFunctoriality.Fam rationals := ⟨fun v => WeilDeligneTheory.artinLocalParameters base θ (.inl v), fun w => WeilDeligneTheory.artinLocalParameters base θ (.inr w.1), 0⟩

def completed (θ : CharactersWithLocalConditions.G → ℂ) (s : ℂ) : ℂ :=
  (ParameterLFactorInv (l := WeilDeligneTheory.locR) ((family θ).re realPlace) s)⁻¹ * ∏' v, (ParameterLFactorInv ((family θ).fin v) s)⁻¹

section

variable {n : ℕ} {θ : CharactersWithLocalConditions.G → ℂ} {R : Parameter chosen} (art : ClassFieldsTheory.G.IsArtinCharacter rationals n θ)
include art

theorem tempered_family_fin (v) : IsTemperedParameter₂ ((family θ).fin v) :=
  (congrArg IsTemperedParameter₂ (ClassFieldsTheory.G.parC_eq (art.isB (x := WeilDeligneTheory.ptV rationals v)))).mpr (Multiset.forall_mem_map_iff.2 fun _ _ => rfl)

theorem exists_re : ∃ a b, a + b = n ∧ (family θ).re realPlace = .replicate a (.inl (false, 0), 0) + .replicate b (.inl (true, 0), 0) :=
  let ⟨a, b, sum, _, eq⟩ := art.ab (K := base) realPlace.1
  ⟨a, b, sum, eq⟩

theorem forall_re {A : SymmetricPowerDeduction.RI × ℝ → Prop} (h : ∀ e, A (.inl (e, 0), 0)) : ∀ a ∈ (family θ).re realPlace, A a := by
  obtain ⟨a, b, -, eq⟩ := exists_re art
  simp only [eq, Multiset.mem_add, Multiset.mem_replicate]
  rintro _ (⟨-, rfl⟩ | ⟨-, rfl⟩) <;> exact h _

theorem completed_inv (s : ℂ) : completed (fun g => θ g⁻¹) s = conj (completed θ (conj s)) := by
  have dual (v) := (congrFun (ClassFieldsTheory.G.dual_fam (K := base) noForms art) v).symm
  have fin (v) : ParameterLFactorInv ((family fun g => θ g⁻¹).fin v) s = conj (ParameterLFactorInv ((family θ).fin v) (conj s)) :=
    (congrArg (ParameterLFactorInv · s) (dual (.inl v))).trans (parameterLFactorInv_dual₄ (tempered_family_fin art v) (fun a _ => invLFactor_dual_eq_conj a.1) s)
  have re : ParameterLFactorInv (l := WeilDeligneTheory.locR) ((family fun g => θ g⁻¹).re realPlace) s = conj (ParameterLFactorInv (l := WeilDeligneTheory.locR) ((family θ).re realPlace) (conj s)) := by
    refine (congrArg (ParameterLFactorInv · s) (dual (.inr _))).trans
      (parameterLFactorInv_dual₄ (l := WeilDeligneTheory.locR) (φ := (family θ).re realPlace) (forall_re art fun _ => rfl) (forall_re art fun e s => ?_) s)
    have gamma (z) : conj (Complex.Gammaℝ z) = Complex.Gammaℝ (conj z) := by
      simp [Complex.Gammaℝ, ← Complex.Gamma_conj, Complex.cpow_def, ← Complex.exp_conj, ← Complex.ofReal_log Real.pi_pos.le, map_ofNat]
    change SymmetricPowerDeduction.RI.RealWeilLFactorInv (.inl (e, -0)) s = conj (SymmetricPowerDeduction.RI.RealWeilLFactorInv (.inl (e, 0)) (conj s))
    simp [SymmetricPowerDeduction.RI.RealWeilLFactorInv, gamma]
  simp only [completed, fin, re, map_mul, ← map_inv₀]
  exact congrArg _ (IsClosedEmbedding.map_tprod _ (g := starRingEnd ℂ) Complex.isometry_conj.isClosedEmbedding).symm

theorem eventually_of_isLam {P f : ℂ → ℂ} (h : SymmetricPowerDeduction.AutomorphicData.IsLam (W := WeilDeligneTheory.world noForms) (WeilDeligneTheory.artinLocalParameters base θ) P f) :
    ∀ᶠ s in Order.right, f s = P s * completed θ s := by
  have big : Tendsto (fun S : Finset (SymmetricPowerDeduction.TotallyRealFieldFinitePlace base) => S.disjSum {realPlace.1}) atTop atTop :=
    tendsto_atTop_finset_of_monotone (fun _ _ le => Finset.disjSum_mono le subset_rfl) <| Sum.forall.2 ⟨fun v => ⟨{v}, by simp⟩,
      fun w => ⟨∅, by simpa using congrArg Subtype.val (eq_realPlace ⟨w, IsTotallyReal.isReal w⟩)⟩⟩
  obtain ⟨S₀, unr⟩ := art.unr
  obtain ⟨S, h, le⟩ := ((big.eventually h).and (eventually_ge_atTop S₀)).exists
  filter_upwards [Order.eventually_right.2 h, Order.eventually_gt 1] with s ⟨z, ⟨y, sum, hz⟩, eq⟩ hs
  choose a log inv using fun v => ClassFieldsTheory.G.loc_log (art.isB (x := WeilDeligneTheory.ptV rationals v)) hs
  replace inv (v) : ParameterLFactorInv ((family θ).fin v) s = (Complex.exp (a v))⁻¹ := eq_inv_of_mul_eq_one_right (inv v)
  have outside := sum.prod_fiberwise (g := fun v => a v.1) fun v => (log v.1).congr_fun fun k =>
    congrArg₂ (fun (t : ℂ) (q : ℕ) => t * (q : ℂ) ^ (-((k + 1 : ℂ) * s)) / (k + 1))
      ((ClassFieldsTheory.G.trace_pow_satake_eq_unramifiedPowerSum (art.isB (x := WeilDeligneTheory.ptV rationals v.1)) (unr _ fun m => v.2 (Finset.inl_mem_disjSum.2 (le m)))).2 _)
      (LocalCoefficients.wlf.weil.phi (WeilDeligneTheory.ptV rationals v.1)).2.2.2.symm
  have all : HasSum a (y + ∑ v ∈ S, a v) := S.hasSum_compl_iff.1
    ((Equiv.subtypeEquivRight fun _ => (Finset.inl_mem_disjSum (t := {realPlace.1})).not).hasSum_iff.1 outside)
  have ne : ParameterLFactorInv (l := WeilDeligneTheory.locR) ((family θ).re realPlace) s ≠ 0 := Multiset.prod_ne_zero fun m =>
    let ⟨b, mem, zero⟩ := Multiset.mem_map.1 m
    forall_re art (A := fun b => SymmetricPowerDeduction.RI.RealWeilLFactorInv b.1 (s + b.2) ≠ 0)
      (fun e => inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; positivity))) b mem zero
  replace eq : f s * ((∏ v ∈ S, ParameterLFactorInv ((family θ).fin v) s) * ParameterLFactorInv (l := WeilDeligneTheory.locR) ((family θ).re realPlace) s) = P s * z := by
    rw [← eq, Finset.prod_disjSum, Finset.prod_singleton]; rfl
  simp only [completed, inv, inv_inv, Finset.prod_inv_distrib, ← Complex.exp_sum] at eq ⊢
  rw [show ∏' v, Complex.exp (a v) = _ from all.cexp.tprod_eq, Complex.exp_add, ← hz]
  field_simp at eq ⊢
  linear_combination eq

variable (h : Writes R (family θ))
include h

theorem trace_eq {p j g} (deg : HasDegree j g) : R.trace p j g = θ g.val := by
  obtain ⟨ρ, smooth, -, eq⟩ := art.isB (x := pointAt p)
  have sum : WeilDeligneTheory.chP (pointAt p) ((family θ).fin (placeAt p)) = WeilDeligneTheory.restrictConjCharacter (pointAt p).W 1 θ := by
    refine Eq.trans (congrArg Multiset.sum ((Multiset.map_map ..).trans (Multiset.map_congr rfl fun a _ => ?_)))
      (LocalCoefficients.wlf.dec.ex (pointAt p) n _ ⟨ρ, smooth, eq⟩)
    change a.1.1 * WeilDeligneTheory.seg (pointAt p) 0 a.2 = _
    simp [WeilDeligneTheory.seg]
  rw [h.trace_eq deg, sum]
  simp [WeilDeligneTheory.restrictConjCharacter, WeilDeligneTheory.subgroupExtendByZero₃, (hasDegree_iff_deg.1 deg).1]

theorem isBounded : R.IsBounded (1 / 2) := by
  obtain ⟨S, unr⟩ := art.unr
  refine h.isBounded (tempered_family_fin art) (forall_re art fun _ => rfl) (placeAt_bijective.2.forall.2 fun p => ?_)
    (S.eventually_cofinite_notMem.mono fun v out => (ClassFieldsTheory.G.trace_pow_satake_eq_unramifiedPowerSum (art.isB (x := WeilDeligneTheory.ptV rationals v)) (unr v out)).1)
  have one : θ 1 = n := by
    obtain ⟨ρ, -, -, -, rfl⟩ := id art
    exact (dif_pos (one_mem _)).trans ((congrArg Matrix.trace (map_one ρ)).trans (by simp))
  obtain ⟨a, b, sum, eq⟩ := exists_re art
  rw [← h.sum_rank, Nat.cast_injective ((R.trace_one_eq_sum p).symm.trans ((trace_eq art h hasDegree_one).trans one)), ← sum]
  change _ = (((family θ).re realPlace).map fun a => SymmetricPowerDeduction.RI.dim a.1).sum
  simp [eq, SymmetricPowerDeduction.RI.dim]

theorem exists_hasEquation : ∃ N, R.HasEquation N := by
  obtain ⟨f, g, e, P, Q, df, dg, dP, dQ, P0, Q0, hf, hg, eps, eq⟩ : SymmetricPowerDeduction.AutomorphicData.HasMeromorphicFunctionalEq (W := WeilDeligneTheory.world noForms) (WeilDeligneTheory.artinLocalParameters base θ) := by
    obtain ⟨ρ, L, finite, one, rfl⟩ := art
    exact ClassFieldsTheory.deligne511 noForms base n ρ L finite one
  have same (s) : R.completed s = completed θ s := by
    rw [Parameter.Factors.completed_eq, h.gamma_eq, completed, ← (Equiv.ofBijective _ placeAt_bijective).tprod_eq]
    simp only [h.factor_eq]; rfl
  have each : ∀ v, ∃ B, Exponent.ConductorLE B (parameterEpsilon (WeilDeligneTheory.artinLocalParameters base θ v)) := by
    refine Sum.forall.2 ⟨placeAt_bijective.2.forall.2 fun p => ?_, fun w => ⟨1, 1, one_pos, le_rfl, parameterEpsilon (WeilDeligneTheory.artinLocalParameters base θ (.inr w)) 0, fun s => ?_⟩⟩
    · obtain ⟨U, hU, one⟩ := R.exists_nhds {p}
      obtain ⟨C, le⟩ := Exponent.exists_conductorLE p hU
      exact ⟨_, le _ _ (h.finite p) fun b mem g _ => one p (Finset.mem_singleton_self p) b mem g⟩
    · rw [Nat.cast_one, Complex.one_cpow, mul_one]
      exact congrArg Multiset.prod (Multiset.map_congr rfl (by rintro ⟨a | a, x⟩ _ <;> rfl))
  choose B each using each
  obtain ⟨S, eps⟩ := eps.exists
  obtain ⟨N, pos, -, c, shape⟩ := Exponent.ConductorLE.prod S fun v _ => each v
  refine ⟨N, hasEquation_of_quotients (c := c) df dg dP dQ P0 Q0 ?_ ?_ pos fun s => by rw [eq, (eps s).trans (shape s)]⟩
  · simpa only [same] using eventually_of_isLam art hf
  · simpa only [same, completed_inv art] using eventually_of_isLam art.dual (ClassFieldsTheory.G.dual_fam (K := base) noForms art ▸ hg)

end

theorem exists_parameter {ι : Type} [Fintype ι] [DecidableEq ι] (A : CharactersWithLocalConditions.G →* Matrix ι ι ℂ) (smooth : ∀ᶠ g in 𝓝 1, A g = 1) :
    ∃ R : Parameter chosen, R.IsBounded (1 / 2) ∧ (∃ N, R.HasEquation N) ∧ ∀ {p j g}, HasDegree j g → R.trace p j g = (A g.val).trace := by
  obtain ⟨L, finite, one⟩ := (krullTopology_mem_nhds_one_iff ℚ CharactersWithLocalConditions.Qb _).1 smooth
  let e := Matrix.reindexAlgEquiv ℂ ℂ (Fintype.equivFin ι)
  have art : ClassFieldsTheory.G.IsArtinCharacter rationals (Fintype.card ι) fun g => (A g).trace := ⟨(e.toMonoidHom.comp A).comp (Subgroup.subtype _), L, finite,
    fun g mem => (congrArg e (one mem)).trans (map_one e),
    funext fun g => Eq.symm ((dif_pos (mem_gal g)).trans ((Fintype.equivFin ι).symm.sum_comp fun i => A g i i))⟩
  obtain ⟨R, h⟩ := exists_writes (family fun g => (A g).trace)
  exact ⟨R, isBounded art h, exists_hasEquation art h, trace_eq art h⟩

end FontaineMazurTheory.Automorphy.Parameters.Artin
