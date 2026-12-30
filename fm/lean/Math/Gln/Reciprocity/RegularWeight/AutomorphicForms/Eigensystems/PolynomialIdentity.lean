import Gln.Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FunctionComparison
section
open scoped Matrix Classical
open AutomorphyLiftingStatement (Ol Ql)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace PolynomialIdentityPadicTransport

theorem hom_eval {R S σ : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : σ → R) (Q : MvPolynomial σ R) :
    f (MvPolynomial.eval x Q) = MvPolynomial.eval (f ∘ x) (MvPolynomial.map f Q) := by
  rw [MvPolynomial.eval_map]
  simp only [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, RingHom.comp_id]

theorem read_poly {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {n d N : ℕ} (ξ : GL (Fin n) ℂ →* WeilDeligneTheory.Mat d ℂ)
    (P : Fin d → Fin d → MvPolynomial (Fin n × Fin n) ℂ)
    (hP : ∀ g i j, ξ g i j * g.val.det ^ N = MvPolynomial.eval (fun q => g.val q.1 q.2) (P i j))
    (A : GL (Fin n) (Ql p)) (i j : Fin d) :
    ι.symm (ξ (Matrix.GeneralLinearGroup.map ι.toRingHom A) i j) * A.val.det ^ N =
      MvPolynomial.eval (fun q => A.val q.1 q.2) (MvPolynomial.map ι.symm.toRingHom (P i j)) := by
  have h := congrArg ι.symm.toRingHom (hP (Matrix.GeneralLinearGroup.map ι.toRingHom A) i j)
  rw [hom_eval] at h
  have hdet : ι.symm.toRingHom ((Matrix.GeneralLinearGroup.map ι.toRingHom A).val.det) = A.val.det := by
    rw [RingHom.map_det]
    congr 1
    ext a b
    simp
  have hfun : (ι.symm.toRingHom ∘ fun q : Fin n × Fin n =>
      (Matrix.GeneralLinearGroup.map ι.toRingHom A).val q.1 q.2) = fun q => A.val q.1 q.2 := by
    funext q; simp
  rw [map_mul, map_pow, hdet, hfun] at h
  exact h

theorem span_pow_iff {p : ℕ} [Fact p.Prime] (m : ℕ) (x : Ol p) :
    x ∈ Ideal.span {(p : Ol p) ^ m} ↔ ∃ t : Ol p, (x : Ql p) = (t : Ql p) * (p : Ql p) ^ m := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨t, by push_cast; rfl⟩
  · rintro ⟨t, ht⟩; exact ⟨t, Subtype.ext (by push_cast; exact ht.symm)⟩

theorem inv_mem {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) (D : Ql p) (e : Ol p)
    (hD : D - 1 = (e : Ql p) * (p : Ql p) ^ k) : D⁻¹ ∈ Ol p ∧ D ≠ 0 := by
  have hp1 : (1 : ℝ) / p < 1 := by
    have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    rw [div_lt_one (by linarith)]; exact this
  have hE : ‖(e : Ql p) * (p : Ql p) ^ k‖ < 1 := by
    rw [norm_mul, norm_pow, ClearingPadicDenominators.norm_p]
    have he : ‖(e : Ql p)‖ ≤ 1 := (ClearingPadicDenominators.mem_padicIntegers_iff_norm_le _).mp e.2
    have hpk : ((1 : ℝ) / p) ^ k < 1 := pow_lt_one₀ (by positivity) hp1 (by omega)
    calc ‖(e : Ql p)‖ * (1 / (p : ℝ)) ^ k ≤ 1 * (1 / (p : ℝ)) ^ k := by gcongr
      _ < 1 := by rw [one_mul]; exact hpk
  have hDe : D = 1 + (e : Ql p) * (p : Ql p) ^ k := by rw [← hD]; ring
  have hn : ‖D‖ = 1 := by
    rw [hDe, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hE.ne'),
      norm_one]
    exact max_eq_left hE.le
  have h0 : D ≠ 0 := by intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn
  refine ⟨(ClearingPadicDenominators.mem_padicIntegers_iff_norm_le _).mpr ?_, h0⟩
  rw [norm_inv, hn, inv_one]

end PolynomialIdentityPadicTransport
end AutomorphicCohomology

end
end
section
open scoped Matrix Classical
open AutomorphyLiftingStatement (Ol Ql)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology

theorem polynomialIdentity_holds : LocalPolynomialWeightStatements.PolyP := by
  intro p _ ι n d a ξ hHW
  obtain ⟨⟨N, P, hP⟩, -, -⟩ := hHW
  obtain ⟨c0, Q, hQ⟩ := ClearingPadicDenominators.clear_fam
    (fun ij : Fin d × Fin d => MvPolynomial.map ι.symm.toRingHom (P ij.1 ij.2))
  refine ⟨c0 + 1, fun k hk A hA a' b' => ?_⟩
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' hk
  choose Aint hAint hcong using hA
  set r : Ql p := (p : Ql p) with hr
  set D : Ql p := A.val.det with hDdef
  set δ : Ql p := (1 : Matrix (Fin d) (Fin d) (Ql p)) a' b' with hδ
  set Y : Ql p := ι.symm (ξ (Matrix.GeneralLinearGroup.map ι.toRingHom A) a' b') with hYdef
  have hxA : ((Ol p).subtype ∘ fun q : Fin n × Fin n => Aint q.1 q.2) = fun q => A.val q.1 q.2 := by
    funext q; exact hAint q.1 q.2
  have hx1 : ((Ol p).subtype ∘ fun q : Fin n × Fin n => (1 : Matrix (Fin n) (Fin n) (Ol p)) q.1 q.2) =
      fun q => (1 : GL (Fin n) (Ql p)).val q.1 q.2 := by
    funext q; by_cases h : q.1 = q.2 <;> simp [Matrix.one_apply, h]
  have hQA := PolynomialIdentityPadicTransport.hom_eval (Ol p).subtype (fun q => Aint q.1 q.2) (Q (a', b'))
  rw [hxA, hQ, MvPolynomial.eval_mul, MvPolynomial.eval_C, ← PolynomialIdentityPadicTransport.read_poly ι ξ P hP] at hQA
  have hQ1 := PolynomialIdentityPadicTransport.hom_eval (Ol p).subtype (fun q => (1 : Matrix (Fin n) (Fin n) (Ol p)) q.1 q.2) (Q (a', b'))
  rw [hx1, hQ, MvPolynomial.eval_mul, MvPolynomial.eval_C, ← PolynomialIdentityPadicTransport.read_poly ι ξ P hP] at hQ1
  have hone : ι.symm (ξ (Matrix.GeneralLinearGroup.map ι.toRingHom 1) a' b') = δ := by
    rw [map_one, map_one]; by_cases h : a' = b' <;> simp [hδ, Matrix.one_apply, h]
  rw [hone] at hQ1
  simp only [Units.val_one, Matrix.det_one, one_pow, mul_one] at hQ1
  obtain ⟨w, hw⟩ := (PolynomialIdentityPadicTransport.span_pow_iff _ _).mp
    (ClearingPadicDenominators.eval_sub_mem _ (Q (a', b')) _ _ (fun q => hcong q.1 q.2))
  obtain ⟨e, he⟩ := (PolynomialIdentityPadicTransport.span_pow_iff _ _).mp
    (ClearingPadicDenominators.det_sub_mem _ (Matrix.of Aint) 1 (fun i j => hcong i j))
  have hdet : (((Matrix.of Aint).det : Ol p) : Ql p) = D := by
    have h1 := RingHom.map_det (Ol p).subtype (Matrix.of Aint)
    have h2 : ((Ol p).subtype.mapMatrix (Matrix.of Aint)) = A.val := by
      ext i j; exact hAint i j
    rw [h2] at h1; exact h1
  have he' : D - 1 = (e : Ql p) * r ^ (K + (c0 + 1)) := by
    rw [← hdet, ← he]; simp
  have hw' : r ^ c0 * (Y * D ^ N) - r ^ c0 * δ = (w : Ql p) * r ^ (K + (c0 + 1)) := by
    rw [← hw, ← hQA, ← hQ1]; simp
  have hK : K + (c0 + 1) - (c0 + 1) = K := by omega
  rw [hK]
  have hr0 : r ^ c0 ≠ 0 := pow_ne_zero _ (by rw [hr]; exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have E1 : Y * D ^ N = δ + (w : Ql p) * r * r ^ K := by
    apply mul_left_cancel₀ hr0
    linear_combination hw'
  obtain ⟨hu, hD0⟩ := PolynomialIdentityPadicTransport.inv_mem (K + (c0 + 1)) (by omega) D e he'
  obtain ⟨g, hg⟩ := sub_dvd_pow_sub_pow ((Matrix.of Aint).det) (1 : Ol p) N
  have hDN : D ^ N = 1 + (e : Ql p) * (g : Ql p) * r ^ (K + (c0 + 1)) := by
    have h3 := congrArg (fun x : Ol p => (x : Ql p)) hg
    push_cast [hdet] at h3
    rw [he'] at h3
    linear_combination h3
  have hδ' : (((1 : Matrix (Fin d) (Fin d) (Ol p)) a' b' : Ol p) : Ql p) = δ := by
    by_cases h : a' = b' <;> simp [hδ, Matrix.one_apply, h]
  have hp' : ((p : Ol p) : Ql p) = r := by simp [hr]
  have hu' : (((⟨D⁻¹, hu⟩ : Ol p)) : Ql p) = D⁻¹ := rfl
  refine ⟨(1 : Matrix (Fin d) (Fin d) (Ol p)) a' b' + ((⟨D⁻¹, hu⟩ : Ol p) ^ N *
      (w * (p : Ol p) - (1 : Matrix (Fin d) (Fin d) (Ol p)) a' b' * e * g * (p : Ol p) ^ (c0 + 1))) *
      (p : Ol p) ^ K, ?_, ?_⟩
  · have hUN : (D⁻¹) ^ N * (1 + (e : Ql p) * g * r ^ (K + (c0 + 1))) = 1 := by
      rw [← hDN, ← mul_pow, inv_mul_cancel₀ hD0, one_pow]
    have hYe : Y = (δ + (w : Ql p) * r * r ^ K) * (D⁻¹) ^ N := by
      rw [← E1, mul_assoc, ← mul_pow, mul_inv_cancel₀ hD0, one_pow, mul_one]
    push_cast [hδ', hp', hu']
    rw [hYe]
    linear_combination (-δ) * hUN
  · rw [add_sub_cancel_left]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

end AutomorphicCohomology

end

end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL dbl IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
open ArithmeticGroupCohomology (localComponentGL)
namespace NeatCongruenceLevel
open LocalEigenvalueStatements WeightedShifting.LocalHeckeOperators CongruenceLevelIdempotent
variable {F : Fld} [NumberField F] [IsCMField F] {n : ℕ}
def levK (J : ∀ w : Pl F, Subgroup (GL (Fin n) (Fv F w))) (S : Finset (Pl F)) (m : Pl F → ℕ) (w : Pl F) :
    Subgroup (GL (Fin n) (Fv F w)) := if w ∈ S then UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n (m w) else J w
theorem isLev {J : ∀ w : Pl F, Subgroup (GL (Fin n) (Fv F w))} (hJ : IsLev J) (S : Finset (Pl F)) (m : Pl F → ℕ) :
    IsLev (levK J S m) := by
  refine ⟨fun w => ?_, (S.finite_toSet.union hJ.2).subset fun w hw => ?_⟩
  · unfold levK
    split_ifs
    · exact ⟨((UnitaryTraceFormula.os0 F w n).2.2.2.2.2.1 _).1, fun g hg => ((((UnitaryTraceFormula.os0 F w n).2.2.2.2.2.1 _).2.2.1 g).1 hg).1⟩
    · exact hJ.1 w
  · by_cases h : w ∈ S
    · exact Or.inl (Finset.mem_coe.2 h)
    · right
      show J w ≠ _
      intro e
      apply hw
      show levK J S m w = _
      rw [levK, if_neg h, e]
theorem isGLLevel_prod_shrunkLevel {J : ∀ w : Pl F, Subgroup (GL (Fin n) (Fv F w))} (hJ : IsLev J) (S : Finset (Pl F)) (m : Pl F → ℕ) :
    IntegralDuality.IsGeneralLinearLevel (prodGL (levK J S m)) :=
  ⟨fun g hg => mem_prod.2 fun w => ((isLev hJ S m).1 w).2 (mem_prod.1 hg w), _, isLev hJ S m, le_rfl⟩
theorem off_S {J : ∀ w : Pl F, Subgroup (GL (Fin n) (Fv F w))} (hJ : IsLev J) (S : Finset (Pl F)) (m : Pl F → ℕ) :
    ∀ w ∉ S ∪ hJ.2.toFinset, levK J S m w = SymplecticTransfer.IntegralGLSubgroup w (Fin n) := fun w hw => by
  rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset] at hw
  rw [levK, if_neg hw.1]
  by_contra h
  exact hw.2 h
theorem isLevel_trivial_prod_shrunkLevel {J : ∀ w : Pl F, Subgroup (GL (Fin n) (Fv F w))} (hJ : IsLev J) (S : Finset (Pl F)) (m : Pl F → ℕ) :
    IsProductLevelGL (Level.triv ℂ (prodGL (levK J S m))) (S ∪ hJ.2.toFinset) :=
  ⟨⟨_, isLev hJ S m, rfl, off_S hJ S m⟩, ⟨_, isLev hJ S m, off_S hJ S m, fun _ _ => rfl⟩⟩
theorem neat_congruence_level_subgroup {J : ∀ w : Pl F, Subgroup (GL (Fin n) (Fv F w))} (hC : IntegralDuality.CongruenceTorsionFree) {p : ℕ} (hp : p.Prime) {S : Finset (Pl F)} {m : Pl F → ℕ} (hS : UnitaryTraceFormula.ovP F p ⊆ S)
    (hm : ∀ w ∈ UnitaryTraceFormula.ovP F p, 2 * Module.finrank ℚ F ≤ m w) : ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicGL₅ F n) (prodGL (levK J S m)) := by
  intro g γ h hf
  obtain ⟨w, hw⟩ := exists_place_over_prime₂ (F := F) hp
  have h1 := mem_prod.1 h w
  rw [levK, if_pos (show w ∈ S from hS hw)] at h1
  have h2 := ((((UnitaryTraceFormula.os0 F w n).2.2.2.2.2.1 _).2.2.1 _).1 h1).2
  have q1 : 1 ≤ SymplecticTransfer.qv w := by unfold SymplecticTransfer.qv; exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm w).le
  have h3 := hC F (Fin n) w p _ hp hw (fun i j => Valued.toNormedField.norm_le_iff.1 ((h2 i j).trans (by
    rw [norm_pow]
    refine le_trans (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ q1) (hm w hw)) ?_
    rw [mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (norm_p w hp hw) 2)))
    ((localComponentGL w).isOfFinOrder (by
      have := (MulAut.conj g⁻¹).toMonoidHom.isOfFinOrder ((rationalToAdelicGL₅ F n).isOfFinOrder hf)
      simpa using this))
  have h4 : localComponentGL w (rationalToAdelicGL₅ F n γ) = 1 := by
    rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_one] at h3
    exact mul_eq_right.1 h3.symm
  refine Units.ext (Matrix.ext fun i j => (algebraMap F (Fv F w)).injective ?_)
  have := congrArg (fun x : GL (Fin n) (Fv F w) => x.val i j) h4
  refine Eq.trans ?_ (this.trans ?_)
  · rfl
  · simp [Matrix.one_apply]
theorem spart {S : Finset (Pl F)} (J : ∀ w : Pl F, Subgroup (GL (Fin n) (Fv F w))) (m : Pl F → ℕ) (Λ : Type) [CommRing Λ] {e : GLa F n →* GLa F n}
    (he : ∀ g w, localComponentGL w (e g) = if w ∈ S then localComponentGL w g else 1) (hidem : ∀ g, e (e g) = e g)
    (hcomm : ∀ g h, e h = 1 → e g * h = h * e g) :
    IntegralDuality.SPartProjection (rationalToAdelicGL₅ F n) (prodGL (levK J S m)) (levelTopAtPlaces Λ n S J).K (WeightedShifting.cong n S m) e := by
  refine ⟨hidem, hcomm, ?_, ?_, ?_⟩
  · intro k hk
    refine mem_prod.2 fun w => ?_
    rw [he]; split_ifs
    · exact mem_prod.1 hk w
    · exact one_mem _
  · intro g
    show g ∈ prodGL _ ↔ _
    rw [mem_prod, mem_prod]
    refine forall_congr' fun w => ?_
    rw [map_mul, map_inv, he, levK]
    split_ifs with hw
    · simp
    · simp
  · intro γ
    rw [mem_prod]
    simp only [WeightedShifting.cong, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.comp_apply]
    constructor
    · intro hγ w
      rw [he]; split_ifs with hw
      · rw [levK, if_pos hw]; exact hγ w hw
      · exact one_mem _
    · intro hγ w hw
      have := hγ w
      rwa [he, if_pos hw, levK, if_pos hw] at this
end NeatCongruenceLevel
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL dbl IsLev)
open WeightedShifting (cong)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
open ArithmeticGroupCohomology (localComponentGL)
namespace LocalOperatorEigenvalues
open LocalEigenvalueStatements WeightedShifting.LocalHeckeOperators NeatCongruenceLevel MvPolynomial
theorem ev_gen {Λ T H V σ : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] (f : Λ →+* ℂ) [AddCommGroup H] [Module T H]
    [AddCommGroup V] [Module (MvPolynomial T ℂ) V] (β : H →+ V)
    (act : ∀ (t : T) y, β (t • y) = (X t : MvPolynomial T ℂ) • β y)
    (sca : ∀ (c : Λ) y, β (algebraMap Λ T c • y) = (C (f c) : MvPolynomial T ℂ) • β y)
    (span : Submodule.span (MvPolynomial T ℂ) (Set.range β) = ⊤) (s : σ → T) (θ : σ → ℂ) (x : V) (hx : x ≠ 0)
    (h : ∀ i, (X (s i) : MvPolynomial T ℂ) • x = (C (θ i) : MvPolynomial T ℂ) • x)
    (Q : MvPolynomial σ Λ) (hQ : ∀ y : H, aeval s Q • y = 0) : eval₂ f θ Q = 0 := by
  have key : ∀ r r' : MvPolynomial T ℂ, (∀ y, r • β y = r' • β y) → r • x = r' • x := fun r r' hr => by
    have : x ∈ Submodule.span (MvPolynomial T ℂ) (Set.range β) := span ▸ Submodule.mem_top
    clear hx h
    induction this using Submodule.span_induction with
    | mem x hx => obtain ⟨y, rfl⟩ := hx; exact hr y
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add, smul_add, hx, hy]
    | smul a x _ hx => rw [smul_comm r, smul_comm r', hx]
  have all : ∀ q : MvPolynomial σ Λ, (X (aeval s q) : MvPolynomial T ℂ) • x =
      (C (eval₂ f θ q) : MvPolynomial T ℂ) • x := fun q => by
    induction q using MvPolynomial.induction_on with
    | C c => rw [eval₂_C, aeval_C]; exact key _ _ fun y => by rw [← act, sca]
    | add a b ha hb =>
      rw [eval₂_add, C_add, add_smul, ← ha, ← hb, ← add_smul]
      exact key _ _ fun y => by rw [← act, map_add, add_smul, map_add, act, act, add_smul]
    | mul_X a i ha =>
      rw [eval₂_mul, eval₂_X, C_mul, mul_smul, ← h, smul_comm, ← ha, ← mul_smul]
      refine key _ _ fun y => ?_
      rw [← act, map_mul, aeval_X, mul_smul, act, act, mul_smul]
      exact smul_comm _ _ _
  have h0 := all Q
  rw [key (X (aeval s Q)) 0 fun y => by rw [← act, hQ, map_zero, zero_smul], zero_smul] at h0
  by_contra hn
  apply hx
  have := congrArg ((C (eval₂ f θ Q)⁻¹ : MvPolynomial T ℂ) • ·) h0
  simp only [smul_zero, ← mul_smul, ← C_mul, inv_mul_cancel₀ hn, C_1, one_smul] at this
  exact this.symm
theorem map_mapDomain_intCast {Λ H G : Type} [CommRing Λ] [Algebra Λ ℂ] [Group H] [Group G] (j : H →* G) (u : MonoidAlgebra ℤ H) :
    MonoidAlgebra.mapRingHom G (algebraMap Λ ℂ) (MonoidAlgebra.mapDomain j (MonoidAlgebra.mapRingHom H (Int.castRingHom Λ) u)) =
      MonoidAlgebra.mapDomain j (MonoidAlgebra.mapRingHom H (Int.castRingHom ℂ) u) := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp [MonoidAlgebra.mapDomain_zero]
  | add a b ha hb => rw [map_add, MonoidAlgebra.mapDomain_add, map_add, ha, hb, map_add, MonoidAlgebra.mapDomain_add]
  | single g c => simp [MonoidAlgebra.mapRingHom_single, MonoidAlgebra.mapDomain_single]
end LocalOperatorEigenvalues
end AutomorphicCohomology
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL dbl IsLev)
open WeightedShifting (cong)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
open ArithmeticGroupCohomology (localComponentGL)
namespace LocalEigenvalueOccurrenceProof
open LocalEigenvalueStatements WeightedShifting.LocalHeckeOperators NeatCongruenceLevel LocalOperatorEigenvalues MvPolynomial
theorem localEigenvalueOccurrenceOfInputs_holds : LocalEigenvalueOccurrenceOfInputs := by
  intro hB hA hF hP hG hS hC F _ _ p n P l S J m y Λ T _ _ _ _ a W hp hn hw hJ hov hm hy0 hyS hyJ hfl hcoh hW
  obtain ⟨e, he, hidem, hcomm, hwa⟩ := hP F n S
  obtain ⟨Wl, -, hWl⟩ := TensorEntries.first l
  have sp := NeatCongruenceLevel.spart (n := n) J m Λ he hidem hcomm
  have g0 := hG F n _ hn (isGLLevel_prod_shrunkLevel hJ S m) (neat_congruence_level_subgroup hC hp hov hm)
  have g1 := hS (GLq F n) (GLa F n) (IntegralDuality.RepresentationLines (IntegralDuality.stdRep F (Fin n))) (IntegralDuality.RepresentationLines (IntegralDuality.stdRep F (Fin n))) (rationalToAdelicGL₅ F n) _ _
    (cong n S m) e _ (((IntegralDuality.InvariantSubspaceFamily.prop (IntegralDuality.stdRep F (Fin n))).spanDownwardFamily).comap (cong n S m).subtype id fun _ _ => rfl) _ id
    sp Function.bijective_id (fun _ _ => rfl) (fun _ => Iff.rfl) g0
  let L : Level ℂ (GLa F n) := Level.triv ℂ (prodGL (levK J S m))
  obtain ⟨a', h1, h2⟩ := hB Λ T (GLq F n) (GLa F n) (l.δ → Λ) _ Unit (fun _ => l.δ → ℂ) (rationalToAdelicGL₅ F n) _ _
    (cong n S m) e _ _ a (matRep W) (fun _ => L) (fun _ => matRep Wl)
    (LinearMap.pi fun _ : Unit => (Algebra.linearMap Λ ℂ).compLeft l.δ) sp (hwa _ (isGLLevel_prod_shrunkLevel hJ S m)) g1 hfl (EigensystemOccurrenceProof.bc Λ l.δ)
    inferInstance inferInstance (fun _ => rfl) (fun _ _ _ => rfl) (fun _ γ h v => by
      funext i
      show algebraMap Λ ℂ ((W γ *ᵥ v) i) = (((1 : ℂˣ)⁻¹ : ℂˣ) • (Wl γ.1 *ᵥ fun j => algebraMap Λ ℂ (v j))) i
      rw [inv_one, one_smul, hWl]
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hW, Matrix.of_apply])
  obtain ⟨k, x, -, hk, hx, hev⟩ := hA F n l.a _ (matRep Wl) L (S ∪ hJ.2.toFinset) _ (a' ()) hn (SphericalHeckeSystem.isWt_of l Wl hWl)
    (isLevel_trivial_prod_shrunkLevel hJ S m) P y hw fun w => ⟨hy0 w, fun z h => by
      have h' := mem_prod.1 h w
      rw [cmp_loc, levK] at h'
      show _ = (1 : ℂ) • _
      rw [one_smul]
      split_ifs at h' with hw
      · exact hyS w hw z h'
      · exact hyJ w hw z h'⟩
  have hker : (levelTopAtPlaces Λ n S J).χ = 1 := rfl
  obtain ⟨β, hβ⟩ := h2 k
  refine ⟨k, EigensystemOccurrenceProof.deg_le F n k hk, ((hF Λ _ _ _ _ _ _ a (matRep W) _ _ _ g1 hker k).2.2 hcoh inferInstance inferInstance).1,
    fun σ s pl z θ hz Q hQ => ev_gen (algebraMap Λ ℂ) (β ()) (hβ.act ()) (hβ.sca ()) (hβ.span ()) s θ x hx (fun i => ?_) Q hQ⟩
  obtain ⟨i1, i2, i3⟩ := hz i
  have h3 := h1 () (s i) _ i2 fun g hg => by
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (by simpa [MonoidAlgebra.mapDomain] using hg))
    exact CongruenceLevelIdempotent.e_loc he i1 u
  rw [map_mapDomain_intCast] at h3
  have := hev (X (s i)) (pl i) _ (θ i) h3 i3
  rw [this, MvPolynomial.algebraMap_eq]
end LocalEigenvalueOccurrenceProof
end AutomorphicCohomology
end
end
