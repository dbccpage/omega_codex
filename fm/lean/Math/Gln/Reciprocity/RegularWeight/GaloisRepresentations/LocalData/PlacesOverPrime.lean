import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.PadicGroups.SupercuspidalCongruences.FourierInversion
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
section

open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace EichlerShimuraIwahori.PlacesOverPrimeRepresentatives

theorem max_over {q : ℕ} (hp : q.Prime) : ∃ P : Ideal Zb, P.IsMaximal ∧ (q : Zb) ∈ P := by
  have hm : (Ideal.span {(q : ℤ)}).IsMaximal :=
    (PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp).irreducible)
  obtain ⟨P, hP, e⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) (Ideal.span {(q : ℤ)})
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective ℤ Zb)]; exact bot_le)
  refine ⟨P, hP, ?_⟩
  have : (q : ℤ) ∈ P.comap (algebraMap ℤ Zb) := e ▸ Ideal.mem_span_singleton_self _
  simpa using this

theorem places {q : ℕ} (hp : q.Prime) (K : Fld) (fd : FiniteDimensional ℚ K) :
    ∃ T : Finset (Ideal Zb), (∀ P ∈ T, P.IsMaximal ∧ (q : Zb) ∈ P) ∧
      (∀ P ∈ T, ∀ P' ∈ T, Same K P P' → P = P') ∧
      ∀ P' : Ideal Zb, P'.IsMaximal → (q : Zb) ∈ P' → ∃ P ∈ T, Same K P P' := by
  obtain ⟨T, h1, h2, h3⟩ := reps fd (fun P => P.IsMaximal ∧ (q : Zb) ∈ P) {q}
    (fun P hP => ⟨hP.1, fun h => h q (Finset.mem_singleton_self q) hp hP.2⟩)
  exact ⟨T, h1, h2, fun P' a b => h3 P' ⟨a, b⟩⟩

theorem uniq {K : Fld} {T : Finset (Ideal Zb)} (h2 : ∀ P ∈ T, ∀ P' ∈ T, Same K P P' → P = P')
    {P' : Ideal Zb} (h : ∃ P ∈ T, Same K P P') :
    ∃! w : T, Same K (w : Ideal Zb) P' := by
  obtain ⟨P, hP, e⟩ := h
  refine ⟨⟨P, hP⟩, e, fun w hw => Subtype.ext ?_⟩
  exact h2 _ w.2 _ hP (hw.trans e.symm)

end EichlerShimuraIwahori.PlacesOverPrimeRepresentatives
end
end
section
open scoped Matrix Classical
open AutomorphyLiftingStatement UnitarySimilitudeShimura.Cl
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace EichlerShimuraIwahori.StableCommutingOperators
section alg
variable {Z : Type} [AddCommGroup Z] [Module ℂ Z] {I : Type} (T : I → Module.End ℂ Z) (V : Submodule ℂ Z)
def IsStableCommutingOn : Prop := (∀ i, ∀ v ∈ V, T i v ∈ V) ∧ ∀ i i', ∀ v ∈ V, T i (T i' v) = T i' (T i v)
variable {T V}
def restrictToStable (h : IsStableCommutingOn T V) (i : I) : Module.End ℂ V := (T i).restrict (h.1 i)
theorem restrictToStable_apply (h : IsStableCommutingOn T V) (i : I) (v : V) : (restrictToStable h i v : Z) = T i v := rfl
theorem restrictToStable_comm (h : IsStableCommutingOn T V) : ∀ a ∈ Set.range (restrictToStable h), ∀ b ∈ Set.range (restrictToStable h), a * b = b * a := by
  rintro _ ⟨i, rfl⟩ _ ⟨i', rfl⟩
  ext v
  exact h.2 i i' v v.2
def opVal (h : IsStableCommutingOn T V) (Q : MvPolynomial I ℂ) : Module.End ℂ V :=
  letI : CommSemiring (Algebra.adjoin ℂ (Set.range (restrictToStable h))) := Algebra.adjoinCommSemiringOfComm ℂ (fun a ha b hb _ => restrictToStable_comm h a ha b hb)
  (MvPolynomial.aeval (R := ℂ) (fun i =>
    (⟨restrictToStable h i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin ℂ (Set.range (restrictToStable h)))) Q).1
theorem opVal_C (h : IsStableCommutingOn T V) (c : ℂ) : opVal h (MvPolynomial.C c) = algebraMap ℂ _ c := by
  simp [opVal]
theorem opVal_X (h : IsStableCommutingOn T V) (i : I) : opVal h (MvPolynomial.X i) = restrictToStable h i := by
  simp [opVal]
theorem opVal_add (h : IsStableCommutingOn T V) (P Q : MvPolynomial I ℂ) : opVal h (P + Q) = opVal h P + opVal h Q := by
  simp [opVal]
theorem opVal_mul (h : IsStableCommutingOn T V) (P Q : MvPolynomial I ℂ) : opVal h (P * Q) = opVal h P * opVal h Q := by
  simp [opVal]
theorem opVal_pow (h : IsStableCommutingOn T V) (P : MvPolynomial I ℂ) (d : ℕ) : opVal h (P ^ d) = opVal h P ^ d := by
  induction d with
  | zero => simpa using opVal_C h 1
  | succ d ih => rw [pow_succ, opVal_mul, ih, pow_succ]
theorem opVal_eig (h : IsStableCommutingOn T V) (v : V) (s : I → ℂ) (hv : ∀ i, restrictToStable h i v = s i • v) (P : MvPolynomial I ℂ) :
    opVal h P v = MvPolynomial.eval s P • v := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [opVal_C]
  | add p q hp hq => rw [opVal_add, LinearMap.add_apply, hp, hq, map_add, add_smul]
  | mul_X p i hp => rw [opVal_mul, opVal_X, Module.End.mul_apply, hv, map_smul, hp, smul_smul, map_mul,
      MvPolynomial.eval_X, mul_comm]
theorem isStableCommutingOn_map {Z' : Type} [AddCommGroup Z'] [Module ℂ Z'] {T' : I → Module.End ℂ Z'} (φ : Z →ₗ[ℂ] Z')
    (hφ : ∀ i v, T' i (φ v) = φ (T i v)) (h : IsStableCommutingOn T V) : IsStableCommutingOn T' (V.map φ) := by
  refine ⟨fun i v hv => ?_, fun i i' v hv => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := hv
    rw [hφ]; exact Submodule.mem_map_of_mem (h.1 i u hu)
  · obtain ⟨u, hu, rfl⟩ := hv
    rw [hφ, hφ, hφ, hφ, h.2 i i' u hu]
theorem opVal_map {Z' : Type} [AddCommGroup Z'] [Module ℂ Z'] {T' : I → Module.End ℂ Z'} (φ : Z →ₗ[ℂ] Z')
    (hφ : ∀ i v, T' i (φ v) = φ (T i v)) (h : IsStableCommutingOn T V) (P : MvPolynomial I ℂ) (v : Z) (hv : v ∈ V) :
    (opVal (isStableCommutingOn_map φ hφ h) P ⟨φ v, Submodule.mem_map_of_mem hv⟩ : Z') = φ (opVal h P ⟨v, hv⟩) := by
  induction P using MvPolynomial.induction_on generalizing v with
  | C c => simp [opVal_C]
  | add p q hp hq =>
    simp only [opVal_add, LinearMap.add_apply, Submodule.coe_add, map_add]
    rw [hp v hv, hq v hv]
  | mul_X p i hp =>
    simp only [opVal_mul, opVal_X, Module.End.mul_apply]
    have e1 : restrictToStable (isStableCommutingOn_map φ hφ h) i ⟨φ v, Submodule.mem_map_of_mem hv⟩ = ⟨φ (T i v), Submodule.mem_map_of_mem (h.1 i v hv)⟩ :=
      Subtype.ext (hφ i v)
    have e2 : restrictToStable h i ⟨v, hv⟩ = ⟨T i v, h.1 i v hv⟩ := rfl
    rw [e1, e2, hp]
theorem gen_sub {R Mv : Type} [AddCommGroup R] [Module ℂ R] [AddCommGroup Mv] [Module ℂ Mv] {Tρ : I → Module.End ℂ R}
    {Fx : Submodule ℂ R} (hρ : IsStableCommutingOn Tρ Fx) (T : I → Module.End ℂ Mv) (ev : Module.End ℂ R →ₗ[ℂ] Mv)
    (VFix : Submodule ℂ (Module.End ℂ R)) (hVF : ∀ A, A ∈ VFix ↔ ∀ u, A u ∈ Fx)
    (opS : ∀ A ∈ VFix, ∀ i, T i (ev A) = ev (Tρ i * A)) :
    ∃ h : IsStableCommutingOn T (VFix.map ev), ∀ (P : MvPolynomial I ℂ) (A : Module.End ℂ R) (hA : A ∈ VFix),
      (opVal h P ⟨ev A, Submodule.mem_map_of_mem hA⟩ : Mv) =
        ev (Fx.subtype ∘ₗ (opVal hρ P ∘ₗ A.codRestrict Fx ((hVF A).1 hA))) := by
  have trV : ∀ A ∈ VFix, ∀ i, Tρ i * A ∈ VFix := fun A hA i => (hVF _).2 fun u => hρ.1 i _ ((hVF A).1 hA u)
  have h : IsStableCommutingOn T (VFix.map ev) := by
    refine ⟨fun i v hv => ?_, fun i i' v hv => ?_⟩
    · obtain ⟨A, hA, rfl⟩ := hv
      rw [opS A hA i]; exact Submodule.mem_map_of_mem (trV A hA i)
    · obtain ⟨A, hA, rfl⟩ := hv
      have e : Tρ i * (Tρ i' * A) = Tρ i' * (Tρ i * A) :=
        LinearMap.ext fun u => hρ.2 i i' _ ((hVF A).1 hA u)
      rw [opS A hA i', opS _ (trV A hA i') i, opS A hA i, opS _ (trV A hA i) i', e]
  refine ⟨h, fun P => ?_⟩
  induction P using MvPolynomial.induction_on with
  | C c =>
    intro A hA
    have e : Fx.subtype ∘ₗ (opVal hρ (MvPolynomial.C c) ∘ₗ A.codRestrict Fx ((hVF A).1 hA)) = c • A :=
      LinearMap.ext fun u => by simp [opVal_C]
    rw [e, opVal_C, map_smul]
    simp
  | add p p' hp hp' =>
    intro A hA
    rw [opVal_add, LinearMap.add_apply, Submodule.coe_add, hp A hA, hp' A hA, opVal_add, LinearMap.add_comp,
      LinearMap.comp_add, map_add]
  | mul_X p i hp =>
    intro A hA
    have e1 : restrictToStable h i ⟨ev A, Submodule.mem_map_of_mem hA⟩ = ⟨ev (Tρ i * A), Submodule.mem_map_of_mem (trV A hA i)⟩ :=
      Subtype.ext (opS A hA i)
    rw [opVal_mul, opVal_X, Module.End.mul_apply, e1, hp _ (trV A hA i), opVal_mul, opVal_X]
    rfl
end alg
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ}
variable (ι) in
def complexCoeffPolynomial {I : Type} (Q : MvPolynomial I (Ol l)) : MvPolynomial I ℂ :=
  MvPolynomial.map (ι.toRingHom.comp (algebraMap (Ol l) (Ql l))) Q
theorem evQc {I : Type} (Q : MvPolynomial I (Ol l)) (t : I → Ol l) :
    MvPolynomial.eval (fun i => ι (t i)) (complexCoeffPolynomial ι Q) = ι (MvPolynomial.eval t Q : Ol l) := by
  rw [complexCoeffPolynomial, MvPolynomial.eval_map]
  have := MvPolynomial.eval₂_comp_left (ι.toRingHom.comp (algebraMap (Ol l) (Ql l))) (RingHom.id _) t Q
  exact this.symm
theorem exists_polynomial_operator_restrict {X Y I : Type} (T : I → Module.End ℂ (X → Y → ℂ)) (hT : ∀ i, HasOperatorNormLe₂ ι 1 (T i)) (Q : MvPolynomial I (Ol l)) :
    ∃ D : Module.End ℂ (X → Y → ℂ), HasOperatorNormLe₂ ι 1 D ∧ (∀ (f : X → Y → ℂ) (t : I → Ol l),
      (∀ i, T i f = ι (t i) • f) → D f = ι (MvPolynomial.eval t Q : Ol l) • f) ∧
      (∀ L : Module.End ℂ (X → Y → ℂ), (∀ i, L * T i = T i * L) → L * D = D * L) ∧
      ∀ (V : Submodule ℂ (X → Y → ℂ)) (h : IsStableCommutingOn T V) (v : X → Y → ℂ) (hv : v ∈ V), D v = (opVal h (complexCoeffPolynomial ι Q) ⟨v, hv⟩ : _) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨algebraMap ℂ _ (ι a), (HasOperatorNormLe₂.scal _).mono ?_, fun f t _ => by simp, fun L _ => ?_, fun V h v hv => ?_⟩
    · rw [ι.symm_apply_apply]; exact mem_Ol.1 a.2
    · ext f; simp
    · simp [complexCoeffPolynomial, opVal_C]
  | add p q hp hq =>
    obtain ⟨D, h1, h2, h3, h4⟩ := hp
    obtain ⟨D', h1', h2', h3', h4'⟩ := hq
    refine ⟨D + D', h1.add h1', fun f t h => by simp [h2 f t h, h2' f t h, add_smul], fun L hL => ?_, fun V h v hv => ?_⟩
    · rw [mul_add, add_mul, h3 L hL, h3' L hL]
    · simp [complexCoeffPolynomial, opVal_add] at h4 h4' ⊢
      rw [h4 V h v hv, h4' V h v hv]
  | mul_X p i hp =>
    obtain ⟨D, h1, h2, h3, h4⟩ := hp
    refine ⟨D * T i, by simpa using h1.mul (hT i), fun f t h => ?_, fun L hL => ?_, fun V h v hv => ?_⟩
    · simp [h i, h2 f t h, smul_smul, mul_comm]
    · rw [← mul_assoc, h3 L hL, mul_assoc, hL i, mul_assoc]
    · have e := h4 V h (T i v) (h.1 i v hv)
      rw [Module.End.mul_apply, e]
      simp only [complexCoeffPolynomial, map_mul, MvPolynomial.map_X, opVal_mul, opVal_X, Module.End.mul_apply]
      rfl
end EichlerShimuraIwahori.StableCommutingOperators
end
end
section
open scoped Matrix Classical Topology
open AutomorphyLiftingStatement UnitarySimilitudeShimura.Cl UnitaryTraceFormula.SmallMatrixCongruences EichlerShimuraIwahori.StableCommutingOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace EichlerShimuraIwahori.GeneralizedEigenspaceCore
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {G Γ κ κ' : Type} [Group G] [Group Γ] [Fintype κ] [DecidableEq κ]
  [Fintype κ'] [DecidableEq κ'] [TopologicalSpace G] [IsTopologicalGroup G] {j : Γ →* G}
variable (ι) in
def GeneralizedEigenvectorsOnSystems (j : Γ →* G) (τ' : G →* Matrix κ' κ' ℂ) {I β : Type} (JJ : I → Finset G) (P : β → (I → ℂ) → Prop) (d : ℕ) :
    Set (G → κ' → ℂ) :=
  {Ψ | ∃ (V : Submodule ℂ (G → κ' → ℂ)) (h : IsStableCommutingOn (fun i => TT (JJ i)) V) (hΨ : Ψ ∈ V) (Sys : Finset (β × (I → ℂ))),
    (∀ x ∈ Sys, P x.1 x.2 ∧ ∀ i, ∃ Φ : G → κ' → ℂ, IsEquivariantSmoothForm j (τ'.comp j) Φ ∧ Φ ≠ 0 ∧ TT (JJ i) Φ = x.2 i • Φ) ∧
    ∀ Q : MvPolynomial I (Ol l), (∀ x ∈ Sys, MvPolynomial.eval x.2 (complexCoeffPolynomial ι Q) = 0) → ((opVal h (complexCoeffPolynomial ι Q)) ^ d) ⟨Ψ, hΨ⟩ = 0}
theorem coreG [Nonempty κ'] (hc : ∃ Q : Set G, IsCompact Q ∧ ∀ g, ∃ γ, ∃ q ∈ Q, g = j γ * q)
    {τ : G →* Matrix κ κ ℂ} {τ' : G →* Matrix κ' κ' ℂ} (hτ : ∀ a b, Continuous fun g => ι.symm (τ g a b))
    (hτ' : ∀ a b, Continuous fun g => ι.symm (τ' g a b)) {F} (hl : ∀ γ g, F (j γ * g) = τ (j γ) *ᵥ F g) (F0 : F ≠ 0)
    (W₀ : Subgroup G) (oW : IsOpen (W₀ : Set G)) (hW : ∀ u ∈ W₀, ∀ g, F (g * u) = F g)
    (U₀ : Set G) (hU : ∀ g ∈ U₀, g ∈ W₀ ∧ τ g = 1 ∧ τ' g = 1) {I : Type} (JJ : I → Finset G)
    (hJ : ∀ i, ∀ g ∈ JJ i, τ g = 1 ∧ τ' g = 1) (t : I → ℂ) (ht : ∀ i, TT (JJ i) F = t i • F) {β : Type} (P : β → (I → ℂ) → Prop)
    (d : ℕ) (d0 : 0 < d)
    (lev : ∀ W : Subgroup G, IsOpen (W : Set G) → U₀ ⊆ W → ∀ k₀, ∃ (U : Subgroup G) (k : ℕ) (χ : G → ZMod (l ^ k)), U ≤ W ∧
      k₀ ≤ k ∧ (∀ γ g, g⁻¹ * j γ * g ∈ U → γ = 1) ∧ (∀ u ∈ U, ∀ v ∈ U, χ (u * v) = χ u + χ v) ∧
      ∀ ψ : AddChar (ZMod (l ^ k)) ℂ, ψ ≠ 1 → ∀ Φ : G → κ' → ℂ, (∀ γ g, Φ (j γ * g) = τ' (j γ) *ᵥ Φ g) →
        (∀ u ∈ U, ∀ g, Φ (g * u) = ψ (χ u) • Φ g) → Φ ∈ Submodule.span ℂ (GeneralizedEigenvectorsOnSystems ι j τ' JJ P d)) :
    ∃ α : I → Ol l, (∀ i, ι (α i) = t i) ∧ ∀ m : ℕ, ∃ (J : Type) (_ : Fintype J) (y : J → β) (b : J → I → Ol l),
      (∀ x, P (y x) fun i => ι (b x i)) ∧
      ∀ Q, (∀ x, MvPolynomial.eval (b x) Q = 0) → (l : Ol l) ^ m ∣ MvPolynomial.eval α Q := by
  obtain ⟨r, r0, hr⟩ := tw_bd (ι := ι) hc hτ (F := F) ⟨hl, W₀, oW, hW⟩
  have TF : ∀ i, TT (JJ i) (tw τ F) = t i • tw τ F := fun i => by rw [tw_TT fun a h => (hJ i a h).1, ht, map_smul]
  let α : I → Ol l := fun i => ⟨ι.symm (t i), int_eig (ctr_one_TT _) hr (tw_ne F0) (TF i)⟩
  have hα : ∀ i, ι (α i) = t i := fun i => ι.apply_symm_apply _
  refine ⟨α, hα, fun m₁ => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = m₁ * d := ⟨_, rfl⟩
  obtain ⟨x₀, hx⟩ := Function.ne_iff.1 (tw_ne (τ := τ) F0)
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hx
  have p0 : 0 < ‖ι.symm (tw τ F x₀ a)‖ := norm_pos_iff.2 (by simpa using ha)
  have l0 : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have l1 : ‖(l : Ql l)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[l] (Ql l)), norm_algebraMap']; exact Padic.norm_p_lt_one
  set ε := ‖(l : Ql l) ^ m‖ * ‖ι.symm (tw τ F x₀ a)‖ / r with hε
  have ε0 : 0 < ε := div_pos (mul_pos (norm_pos_iff.2 (pow_ne_zero _ l0)) p0) r0
  have ε1 : ε ≤ 1 := (div_le_one r0).2 ((mul_le_of_le_one_left p0.le (by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) l1.le)).trans (hr _ _))
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one ε0 l1
  obtain ⟨U, k, χ, UW, kk, fr, χm, up⟩ := lev (W₀ ⊓ NearIdentitySubgroup ι τ ε ε0.le ε1 ⊓ NearIdentitySubgroup ι τ' ε ε0.le ε1)
    ((oW.inter (isOpen_We hτ ε0 ε1)).inter (isOpen_We hτ' ε0 ε1))
    (fun g hg => ⟨⟨(hU g hg).1, mem_We_of_eq_one (hU g hg).2.1⟩, mem_We_of_eq_one (hU g hg).2.2⟩) k₀
  have : NeZero (l ^ k) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  obtain ⟨s, sU, hs⟩ := sec j U fr
  let h : G → ℂ := fun g => tw τ F g a
  let f : G → κ' → ℂ := fun g _ => h g
  let H : G → κ' → ℂ := fun g => h (g * (s g)⁻¹) • τ' (s g)⁻¹ *ᵥ fun _ => 1
  let Φ : AddChar (ZMod (l ^ k)) ℂ → G → κ' → ℂ := fun ψ g => ψ (χ (s g)) • h (g * (s g)⁻¹) • τ' (g * (s g)⁻¹) *ᵥ fun _ => 1
  let Hz : ZMod (l ^ k) → G → κ' → ℂ := fun z g => if χ (s g) = z then H g else 0
  have e1 : ∀ ψ, tw τ' (Φ ψ) = ∑ z, ψ z • Hz z := fun ψ => funext fun g => by
    simp only [tw_apply, Φ, Hz, H, Finset.sum_apply, Pi.smul_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← map_mul,
      inv_mul_cancel_left, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have e2 : ∑ z, Hz z = H := funext fun g => by simp [Hz, Finset.sum_apply]
  have b1 : Bd ι (f - H) (ε * r) := fun g y => by
    have w := UW (sU g)
    have q1 : tw τ F g = τ (s g)⁻¹ *ᵥ tw τ F (g * (s g)⁻¹) := by
      conv_lhs => rw [← inv_mul_cancel_right g (s g), twist_apply_mul_right, hW _ w.1.1]
      rfl
    have q : (f - H) g y = ((τ (s g)⁻¹ - 1) *ᵥ tw τ F (g * (s g)⁻¹)) a +
        (-h (g * (s g)⁻¹)) * ((τ' (s g)⁻¹ - 1) *ᵥ fun _ => 1) y := by
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec, ← q1, Pi.sub_apply, f, H, h, Pi.smul_apply, smul_eq_mul]
      ring
    rw [q]
    refine nm_add (padicNorm_mulVec_le w.1.2.2 (hr _) a) ((padicNorm_mul_le (c := r) (d := ε * 1) ?_ (padicNorm_mulVec_le w.2.2 (by simp) y)).trans (by linarith))
    simpa using hr _ a
  have b2 : Bd ι (Hz 0) r := fun g y => by
    by_cases e : χ (s g) = 0
    · have := ((show Bd ι f r from fun g _ => hr g a).add ((b1.smul (-1)).mono (s := r) fun _ => by
        simpa using mul_le_of_le_one_left r0.le ε1)) g y
      simpa [Hz, e] using this
    · simpa [Hz, e] using r0.le
  have sp : ∀ ψ : {ψ : AddChar (ZMod (l ^ k)) ℂ // ψ ≠ 1}, _ := fun ψ => Submodule.mem_span_set'.1 (up ψ.1 ψ.2 (Φ ψ.1)
    (fun γ g => by
      have := hs γ g 1 (one_mem _)
      rw [mul_one, mul_one] at this
      simp only [Φ, h, this, mul_assoc, tw_left hl, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← map_mul])
    fun u hu g => by
      have := hs 1 g u hu
      rw [map_one, one_mul] at this
      simp only [Φ, this, χm _ (sU g) u hu, AddChar.map_add_eq_mul, mul_inv_rev, mul_assoc, mul_inv_cancel_left, smul_smul]
      congr 1; ring)
  choose n cf y hy using sp
  choose V hV hΨ Sys hP hN using fun ψ x => (y ψ x).2
  have cI : ∀ ψ x, ∀ z ∈ Sys ψ x, ∀ i, ι.symm (z.2 i) ∈ Ol l := fun ψ x z hz i => by
    obtain ⟨Φ, f1, f2, f3⟩ := (hP ψ x z hz).2 i
    obtain ⟨r, -, hr⟩ := tw_bd (ι := ι) hc hτ' f1
    exact int_eig (ctr_one_TT _) hr (tw_ne f2) (by rw [tw_TT (fun a h => (hJ i a h).2), f3, map_smul])
  let c : (Σ ψ, Σ x : Fin (n ψ), Sys ψ x) → I → Ol l := fun z i => ⟨ι.symm (z.2.2.1.2 i), cI _ _ _ z.2.2.2 i⟩
  have hc' : ∀ z i, ι (c z i) = z.2.2.1.2 i := fun z i => ι.apply_symm_apply _
  refine ⟨Σ ψ, Σ x : Fin (n ψ), Sys ψ x, inferInstance, fun z => z.2.2.1.1, c,
    fun z => by simpa only [hc'] using (hP z.1 z.2.1 _ z.2.2.2).1, fun Q hQ => ?_⟩
  obtain ⟨D, d1, d2, d3, d4⟩ := exists_polynomial_operator_restrict (ι := ι) (fun i => TT (κ := κ') (JJ i)) (fun i => ctr_one_TT _) (Q ^ d)
  have tc : tw τ' * D = D * tw τ' := d3 _ fun i => LinearMap.ext fun F => (tw_TT (fun a h => (hJ i a h).2) F).symm
  have tD : ∀ v, D (tw τ' v) = tw τ' (D v) := fun v => (LinearMap.congr_fun tc v).symm
  have f1 : D H = ((l ^ k : ℕ) : ℂ) • D (Hz 0) := by
    rw [← e2, map_sum]
    refine four (fun z => D (Hz z)) fun ψ h1 => ?_
    simp only [← map_smul, ← map_sum, ← e1]
    rw [← hy ⟨ψ, h1⟩, map_sum, map_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [map_smul, map_smul, tD, d4 _ (hV _ x) _ (hΨ _ x), show complexCoeffPolynomial ι (Q ^ d) = complexCoeffPolynomial ι Q ^ d from map_pow _ _ _, opVal_pow,
      hN _ x Q fun z hz => by
        have e := evQc (ι := ι) Q (c ⟨⟨ψ, h1⟩, x, ⟨z, hz⟩⟩)
        have e2 : (fun i => ι (c ⟨⟨ψ, h1⟩, x, ⟨z, hz⟩⟩ i : Ql l)) = z.2 := funext fun i => hc' _ i
        rw [e2, hQ] at e
        simpa using e]
    simp
  have f2 : D f = ι (MvPolynomial.eval α (Q ^ d) : Ol l) • f := d2 f α fun i => funext fun g => funext fun z => by
    have := congrFun (congrFun (TF i) g) a
    simpa [TT, f, h, hα] using this
  have f3 : Bd ι (D f) (ε * r) := by
    rw [← sub_add_cancel f H, map_add, f1]
    refine ((d1 _ _ b1).mono fun _ => by linarith).add (((d1 _ _ b2).smul _).mono fun _ => ?_)
    rw [map_natCast, Nat.cast_pow, norm_pow, one_mul]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_of_le_one (norm_nonneg _) l1.le kk).trans hk₀.le) r0.le
  have := f3 x₀ (Classical.arbitrary _)
  rw [f2, hε, div_mul_cancel₀ _ r0.ne'] at this
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, norm_mul, RingEquiv.symm_apply_apply, f, h] at this
  have h3 := le_of_mul_le_mul_right this p0
  have h4 : ‖(MvPolynomial.eval α Q : Ql l)‖ ≤ ‖(l : Ql l) ^ m₁‖ := by
    rw [map_pow] at h3
    push_cast at h3
    rw [norm_pow, hm, pow_mul, norm_pow] at h3
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) d0.ne').1 h3
  refine ⟨⟨(MvPolynomial.eval α Q : Ol l) / (l : Ql l) ^ m₁, mem_Ol.2 ?_⟩, Subtype.ext ?_⟩
  · rw [norm_div]; exact div_le_one_of_le₀ h4 (norm_nonneg _)
  · push_cast; field_simp
end EichlerShimuraIwahori.GeneralizedEigenspaceCore
end
end
section
noncomputable section
namespace EichlerShimuraIwahori.CommonEigenvectorNilpotency
open Module
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {ι : Type} (f : ι → End ℂ V)

theorem exists_common_eigenvector_of_commute₂ (hc : ∀ i j, Commute (f i) (f j)) (T : Finset ι) :
    ∀ W : Submodule ℂ V, W ≠ ⊥ → (∀ i, ∀ w ∈ W, f i w ∈ W) → ∃ v ∈ W, v ≠ 0 ∧ ∀ i ∈ T, ∃ c : ℂ, f i v = c • v := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro W hW _
    obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    exact ⟨v, hv, v0, by simp⟩
  | insert j T hj ih =>
    intro W hW st
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW
    obtain ⟨c, hc'⟩ := End.exists_eigenvalue ((f j).restrict (st j))
    obtain ⟨⟨u, uW⟩, hu, u0⟩ := hc'.exists_hasEigenvector
    let W' : Submodule ℂ V := W ⊓ End.eigenspace (f j) c
    have uW' : u ∈ W' := ⟨uW, End.mem_eigenspace_iff.2 (by
      have e := congrArg Subtype.val (End.mem_eigenspace_iff.1 hu)
      simpa using e)⟩
    have W0 : W' ≠ ⊥ := fun e => u0 (Subtype.ext (by simpa using (Submodule.eq_bot_iff _).1 e u uW'))
    obtain ⟨v, ⟨vW, vk⟩, v0, hv⟩ := ih W' W0 fun i w ⟨wW, wk⟩ => ⟨st i w wW, End.mem_eigenspace_iff.2 (by
      rw [← End.mul_apply, (hc j i).eq, End.mul_apply, End.mem_eigenspace_iff.1 wk, map_smul])⟩
    refine ⟨v, vW, v0, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact ⟨c, End.mem_eigenspace_iff.1 vk⟩
    · exact hv i hi

theorem nil_of_eig [Finite ι] (hc : ∀ i j, Commute (f i) (f j)) (A : End ℂ V) (hA : ∀ i, Commute A (f i))
    (hz : ∀ v, v ≠ 0 → (∀ i, ∃ c : ℂ, f i v = c • v) → A v = 0) : A ^ finrank ℂ V = 0 := by
  classical
  have := Fintype.ofFinite ι
  suffices IsNilpotent A by
    have h2 := ((LinearMap.charpoly_nilpotent_tfae A).out 1 2).1 this
    have := A.aeval_self_charpoly
    rwa [h2, map_pow, Polynomial.aeval_X] at this
  by_contra hn
  have ex : ∃ μ : ℂ, μ ≠ 0 ∧ End.eigenspace A μ ≠ ⊥ := by
    by_contra! h
    refine hn (((LinearMap.charpoly_nilpotent_tfae A).out 1 3).2 fun m => ?_)
    have hb : ∀ μ : ℂ, μ ≠ 0 → A.maxGenEigenspace μ = ⊥ := fun μ h0 => by
      by_contra e
      exact (End.hasUnifEigenvalue_iff_hasUnifEigenvalue_one (k := ⊤) (by simp)).1 e (h μ h0)
    have le : (⨆ μ, A.maxGenEigenspace μ) ≤ A.maxGenEigenspace 0 := iSup_le fun μ => by
      by_cases e : μ = 0
      · rw [e]
      · rw [hb μ e]; exact bot_le
    have hm := le ((End.iSup_maxGenEigenspace_eq_top A).ge (Submodule.mem_top (x := m)))
    obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace _ _ _).1 hm
    exact ⟨k, by simpa using hk⟩
  obtain ⟨μ, h0, hE⟩ := ex
  obtain ⟨v, vE, v0, hv⟩ := exists_common_eigenvector_of_commute₂ f hc Finset.univ _ hE fun i w hw => End.mem_eigenspace_iff.2 (by
    rw [← End.mul_apply, (hA i).eq, End.mul_apply, End.mem_eigenspace_iff.1 hw, map_smul])
  have e1 := hz v v0 fun i => hv i (Finset.mem_univ i)
  rw [End.mem_eigenspace_iff.1 vE] at e1
  exact v0 ((smul_eq_zero.1 e1).resolve_left h0)
end EichlerShimuraIwahori.CommonEigenvectorNilpotency
end
end
section
open scoped Classical
open Polynomial
noncomputable section
namespace EichlerShimuraIwahori
namespace IntegralHeckeEigenvalues

theorem int_of_eig {ι : Type} [Fintype ι] (M : Matrix ι ι ℤ) (v : ι → ℂ) (v0 : v ≠ 0) (lam : ℂ)
    (h : (M.map (algebraMap ℤ ℂ)).mulVec v = lam • v) : IsIntegral ℤ lam := by
  refine ⟨M.charpoly, M.charpoly_monic, ?_⟩
  rw [← Polynomial.eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, v0, ?_⟩
  rw [Matrix.sub_mulVec, h]
  ext i
  simp [Matrix.scalar_apply]

theorem int_eig {Γ : Type} [Group Γ] {Δ K : Subgroup Γ} {X : Finset Γ}
    (hX : ∀ x, ∃ γ ∈ Δ, ∃ a ∈ X, ∃ b ∈ K, x = γ * a * b) {f : Γ → ℂ} (hΔ : ∀ γ ∈ Δ, ∀ x, f (γ * x) = f x)
    (hK : ∀ b ∈ K, ∀ x, f (x * b) = f x) (f0 : f ≠ 0) {κ : Type} (T : Finset κ) (g : κ → Γ) (n : κ → ℤ)
    (lam : ℂ) (he : ∀ x, ∑ i ∈ T, (n i : ℂ) * f (x * g i) = lam * f x) : IsIntegral ℤ lam := by
  have hrep : ∀ x, ∃ a ∈ X, f x = f a := fun x => by
    obtain ⟨γ, hγ, a, ha, b, hb, rfl⟩ := hX x
    exact ⟨a, ha, by rw [mul_assoc, hΔ γ hγ, hK b hb]⟩
  choose rp hrp hfr using hrep
  let M : Matrix X X ℤ := Matrix.of fun a a' => ∑ i ∈ T, if rp ((a : Γ) * g i) = a' then n i else 0
  let v : X → ℂ := fun a => f a
  have v0 : v ≠ 0 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 f0
    refine Function.ne_iff.2 ⟨⟨rp x, hrp x⟩, ?_⟩
    simp only [v, Pi.zero_apply]
    rw [← hfr x]; exact hx
  refine int_of_eig M v v0 lam (funext fun a => ?_)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, M, v, Pi.smul_apply, smul_eq_mul]
  rw [← he]
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hfr]
  rw [Finset.sum_eq_single ⟨rp ((a : Γ) * g i), hrp _⟩]
  · simp
  · intro b _ hb
    rw [if_neg (fun e => hb (Subtype.ext e.symm))]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

end IntegralHeckeEigenvalues
end EichlerShimuraIwahori
end
end
