import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.UnlinkedPrincipalSeries
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.IwahoriEigenvectors
open Module LinearMap
noncomputable section
namespace NonPolarizableAndCovers.CommutingJointCharacters
section lin
variable {Λ : Type}
theorem exists_jointCharacter_multiset (N : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (θ : Λ → End ℂ V),
    (∀ a b, Commute (θ a) (θ b)) → finrank ℂ V = N → ∃ M : Multiset (Λ → ℂ), M.card = N ∧
    (∀ a, trace ℂ V (θ a) = (M.map (· a)).sum) ∧ (∀ χ ∈ M, ∃ l : V →ₗ[ℂ] ℂ, l ≠ 0 ∧ ∀ a y, l (θ a y) = χ a * l y) ∧
    ∀ (χ : Λ → ℂ) (y : V), y ≠ 0 → (∀ a, θ a y = χ a • y) → χ ∈ M := by
  induction N with
  | zero =>
    intro V _ _ _ θ _ e
    have := finrank_zero_iff.1 e
    exact ⟨0, rfl, fun a => by simp [Subsingleton.elim (θ a) 0], by simp,
      fun χ y y0 _ => absurd (Subsingleton.elim y 0) y0⟩
  | succ N ih =>
    intro V _ _ _ θ h e
    have := nontrivial_of_finrank_eq_succ e
    obtain ⟨χ, l, l0, hl⟩ := SimpleTraceFormula.Iw.eig (V := Dual ℂ V) (fun a => (θ a).dualMap) fun a b => by
      show (θ a).dualMap ∘ₗ (θ b).dualMap = (θ b).dualMap ∘ₗ (θ a).dualMap
      rw [dualMap_comp_dualMap, dualMap_comp_dualMap]; exact congrArg _ (h b a).eq
    replace hl : ∀ a y, l (θ a y) = χ a * l y := fun a y => LinearMap.congr_fun (hl a) y
    have k : ∀ a, ∀ x ∈ ker l, θ a x ∈ ker l := fun a x hx => by simp_all
    have k' : ∀ a x, (θ a - χ a • 1) x ∈ ker l := fun a x => by simp [hl]
    have d : finrank ℂ (ker l) = N := by have := Dual.finrank_ker_add_one_of_ne_zero l0; omega
    obtain ⟨M, m1, m2, m3, m4⟩ := ih (ker l) (fun a => (θ a).restrict (k a)) (fun a b =>
      LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (h a b).eq x.1)) d
    refine ⟨χ ::ₘ M, by simp [m1], fun a => ?_, fun ψ hψ => ?_, fun ψ y y0 hy => ?_⟩
    · have := SimpleTraceFormula.Iw.tr_res _ _ (k' a)
      rw [show (θ a - χ a • 1).restrict (fun x _ => k' a x) = (θ a).restrict (k a) - χ a • 1 from rfl] at this
      simp only [map_sub, map_smul, trace_one, e, d, m2, smul_eq_mul] at this
      rw [Multiset.map_cons, Multiset.sum_cons]; push_cast at this; linear_combination this
    · by_cases c : ψ = χ
      · exact ⟨l, l0, c ▸ hl⟩
      obtain ⟨l', a1, a2⟩ := m3 ψ ((Multiset.mem_cons.1 hψ).resolve_left c)
      obtain ⟨a, c⟩ := Function.ne_iff.1 c
      refine ⟨l' ∘ₗ codRestrict _ _ (k' a), fun z => a1 (LinearMap.ext fun x => ?_), fun b y => ?_⟩
      · have : l' ((θ a).restrict (k a) x - χ a • x) = 0 := LinearMap.congr_fun z x.1
        rw [map_sub, a2, map_smul, smul_eq_mul, ← sub_mul] at this
        exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 c)
      · refine Eq.trans (congrArg l' (Subtype.ext ?_)) (a2 b _)
        have := LinearMap.congr_fun (h a b).eq y
        simp_all
    · by_cases c : l y = 0
      · exact Multiset.mem_cons_of_mem (m4 ψ ⟨y, c⟩ (fun e => y0 (congrArg Subtype.val e))
          fun a => Subtype.ext (hy a))
      · have : ψ = χ := funext fun a => mul_right_cancel₀ c (by rw [← hl, hy a, map_smul, smul_eq_mul])
        rw [this]; exact Multiset.mem_cons_self _ _
theorem eig_sub {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (θ : Λ → End ℂ V)
    (h : ∀ a b, Commute (θ a) (θ b)) (W : Submodule ℂ V) (hW : ∀ a, ∀ x ∈ W, θ a x ∈ W) (y : V) (yW : y ∈ W)
    (y0 : y ≠ 0) : ∃ (χ : Λ → ℂ) (x : V), x ∈ W ∧ x ≠ 0 ∧ ∀ a, θ a x = χ a • x := by
  have : Nontrivial W := ⟨⟨⟨y, yW⟩, 0, fun e => y0 (congrArg Subtype.val e)⟩⟩
  obtain ⟨χ, x, x0, hx⟩ := SimpleTraceFormula.Iw.eig (V := W) (fun a => (θ a).restrict (hW a)) fun a b =>
    LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (h a b).eq x.1)
  exact ⟨χ, x.1, x.2, fun e => x0 (Subtype.ext e), fun a => congrArg Subtype.val (hx a)⟩
end lin
section ch
open SymplecticTransfer SymplecticTransfer.LB LocalHarmonicAnalysis.Jac AutomorphicRepresentationsGL SimpleTraceFormula.Iw
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ}
theorem prod_pow (f : Fin n → ℂ) : (qv v : ℂ) ^ (∑ i, f i) = ∏ i, (qv v : ℂ) ^ f i := by
  simp only [Complex.cpow_def_of_ne_zero q0, Finset.mul_sum, Complex.exp_sum]
theorem cpow_eq_cpow_rho_mul_cpow_rho (a : Fin n → ℤ) : (qv v : ℂ) ^ SS' 0 (mu n) (mu n) a =
    (qv v : ℂ) ^ (∑ i, rhoB n i * a i) * (qv v : ℂ) ^ (∑ i, rhoB n i * a i) := by
  rw [← Complex.cpow_intCast, show (SS' 0 (mu n) (mu n) a : ℂ) = _ from exponentSum_eq_sum_rho (w := 1) a, ← Complex.cpow_add _ _ q0,
    ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  simp only [Equiv.Perm.one_apply]; ring
theorem prod_zpow_sub_rho (w : Fin n → ℂ) (a : Fin n → ℤ) : ∏ i, al v (fun i => w i - rhoB n i) i ^ a i =
    (qv v : ℂ) ^ (∑ i, rhoB n i * a i) * ∏ i, ((qv v : ℂ) ^ (-w i)) ^ a i := by
  simp only [prod_pow, ← Finset.prod_mul_distrib, ← Complex.cpow_int_mul, ← Complex.cpow_add _ _ q0]
  exact Finset.prod_congr rfl fun i _ => congrArg _ (by ring)
theorem exists_refinement_of_character (χ : {a : Fin n → ℤ // Antitone a} → ℂ) (h0 : ∀ a, χ a ≠ 0)
    (h : ∀ a b, χ ⟨a.1 + b.1, a.2.add b.2⟩ = χ a * χ b) : ∃ α : Fin n → ℂ, (∀ i, α i ≠ 0) ∧
    ∀ a, (qv v : ℂ) ^ SS' 0 (mu n) (mu n) a.1 * χ a = NonPolarizableAndCovers.refinementEigenvalue v α a.1 := by
  obtain ⟨w, hw⟩ := ex_w (v := v) χ h0 h
  exact ⟨al v fun i => w i - rhoB n i, fun i => al0 i, fun a => by rw [cpow_eq_cpow_rho_mul_cpow_rho, NonPolarizableAndCovers.refinementEigenvalue, prod_zpow_sub_rho, hw, mul_assoc]⟩
end ch
end NonPolarizableAndCovers.CommutingJointCharacters
