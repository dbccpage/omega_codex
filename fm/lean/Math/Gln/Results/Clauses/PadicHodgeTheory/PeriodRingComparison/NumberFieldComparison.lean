import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.NumberFieldStatement
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.Statement
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.AdmissibilityInvariants
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.FiltrationComponents
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.DeRham
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.LabelledHodgeTateWeights

set_option autoImplicit false

noncomputable section

open TensorProduct Matrix Filter Topology FontaineMazurTheory.Checks.DeRhamExamples

namespace MainClauses.ArithmeticGeometry.Ring

namespace RingField

open Admissible ReciprocityAllWeights.LocalGlobalCompatibility

theorem exists_transfer {R A Q B k : Type} [CommRing R] [CommRing A] [Field Q] [CommRing B] [Field k] [Algebra Q B] [Algebra Q k] [Algebra R Q]
    [IsFractionRing R Q] [Algebra R k] [IsScalarTower R Q k] [Algebra R A] (f : A ≃+* B)
    (linear : ∀ c : R, f (algebraMap R A c) = algebraMap Q B (algebraMap R Q c)) (r : ℕ) :
    ∃ Θ : B ⊗[Q] (Fin r → k) ≃+ (Fin r → k ⊗[R] A), ∀ x v, Θ (f x ⊗ₜ v) = fun l => v l ⊗ₜ x := by
  obtain ⟨θ, hθ⟩ : ∃ θ : k ⊗[R] A ≃+* B ⊗[Q] k, ∀ x y, θ (x ⊗ₜ y) = f y ⊗ₜ x := by
    let _ : Algebra R B := ((algebraMap Q B).comp (algebraMap R Q)).toAlgebra
    have : IsScalarTower R Q B := .of_algebraMap_eq' rfl
    exact ⟨(Algebra.TensorProduct.congr (AlgEquiv.refl (R := R)) (AlgEquiv.ofRingEquiv (f := f) linear)).toRingEquiv.trans
      ((IsLocalization.algebraTensorEquiv (nonZeroDivisors R) Q k B).symm.toRingEquiv.trans (Algebra.TensorProduct.comm Q k B).toRingEquiv), fun _ _ => rfl⟩
  exact ⟨(TensorProduct.piRight Q B B fun _ : Fin r => k).toAddEquiv.trans (.piCongrRight fun _ => θ.symm.toAddEquiv),
    fun x v => funext fun l => θ.symm_apply_eq.2 (hθ ..).symm⟩

variable {ℓ r : ℕ} [Fact ℓ.Prime]

local notation "𝕜" => PadicAlgCl ℓ
local notation "𝔹" => FontaineMazurTheory.DeRhamPeriods ℓ

theorem le_Fil (b : Base ℓ) {K : PadicHodge.PadicCoeffField ℓ} (fin : FiniteDimensional ℚ_[ℓ] K) {ρ : PadicHodge.Γ ℓ → GL (Fin r) 𝕜}
    (h : Submodule.span (𝕜 ⊗[ℤ_[ℓ]] PadicHodge.BdR ℓ) (FontaineDdR K ρ ⊓ DeRhamFiltrationTensor ℓ _ r 0).carrier = ⊤) : FontaineDdR K ρ ≤ DeRhamFiltrationTensor ℓ _ r 0 := fun d hd => by
  obtain ⟨_, ⟨Y, rfl⟩, hY⟩ := exists_isUnit_matrix_of_span_deRham b _ h
  rw [expand Y d]
  refine sum_mem fun j _ => mem_Fil_iff.2 fun δ k => ?_
  have : (Y⁻¹.val *ᵥ d) j ∈ (deRhamFiltration ℓ 0).baseChange 𝕜 := FiltrationComponents.inv_induction b.const fin (P := (· ∈ (deRhamFiltration ℓ 0).baseChange 𝕜)) (zero_mem _)
    (fun c a _ => Submodule.tmul_mem_baseChange_of_mem c (FiltrationComponents.f_mem a)) (fun _ _ => add_mem) (coord_fixed Y (fun j => (hY j).1) hd j)
  rw [Pi.smul_apply, smul_eq_mul, map_mul]
  exact FiltrationComponents.zero_mul_mem (mem_baseChange_iff.1 this δ) (mem_Fil_iff.1 (hY j).2 δ k)

section

variable {f : PadicHodge.BdR ℓ ≃+* FontaineMazurTheory.DeRhamPeriods ℓ}
  {Θ : FontaineMazurTheory.DeRhamPeriods ℓ ⊗[ℚ_[ℓ]] (Fin r → PadicAlgCl ℓ) ≃+ (Fin r → PadicAlgCl ℓ ⊗[ℤ_[ℓ]] PadicHodge.BdR ℓ)}
  (hΘ : ∀ x v, Θ (f x ⊗ₜ v) = fun l => v l ⊗ₜ x)
include hΘ

theorem transfer_act {φ : 𝔹 →ₐ[ℚ_[ℓ]] 𝔹} {s : PadicHodge.BdR ℓ →ₐ[ℤ_[ℓ]] PadicHodge.BdR ℓ} (moves : ∀ x, f (s x) = φ (f x)) (M : Matrix (Fin r) (Fin r) 𝕜) (d) :
    Θ (TensorProduct.map φ.toLinearMap (M.mulVecLin.restrictScalars ℚ_[ℓ]) d) = M.map (algebraMap _ _) *ᵥ fun l => PadicHodge.coeffTensorMap 𝕜 s (Θ d l) := by
  induction d using TensorProduct.induction_on with
  | zero => simp only [map_zero, Pi.zero_apply]; exact (mulVec_zero _).symm
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, ← mulVec_add, map_add]
    exact congrArg _ (funext fun l => (map_add ..).symm)
  | tmul x v =>
    obtain ⟨x, rfl⟩ := f.surjective x
    rw [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, ← moves, hΘ, hΘ]
    funext l
    change (∑ m, M l m * v m) ⊗ₜ s x = ∑ m, M l m ⊗ₜ[ℤ_[ℓ]] 1 * v m ⊗ₜ s x
    simp only [sum_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

theorem transfer_smul (x d) : Θ (f x • d) = ((1 : 𝕜) ⊗ₜ[ℤ_[ℓ]] x) • Θ d := by
  induction d using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | tmul y v =>
    obtain ⟨y, rfl⟩ := f.surjective y
    rw [smul_tmul', smul_eq_mul, ← map_mul, hΘ, hΘ]
    funext l
    rw [Pi.smul_apply, smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

theorem transfer_span {s t} (maps : ∀ d ∈ s, Θ d ∈ t) (h : Submodule.span 𝔹 s = ⊤) : Submodule.span (𝕜 ⊗[ℤ_[ℓ]] PadicHodge.BdR ℓ) t = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun y => ?_
  obtain ⟨d, rfl⟩ := Θ.surjective y
  have mem : d ∈ Submodule.span 𝔹 s := h.ge Submodule.mem_top
  induction mem using Submodule.span_induction with
  | mem d m => exact Submodule.subset_span (maps d m)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx =>
    obtain ⟨c, rfl⟩ := f.surjective c
    rw [transfer_smul hΘ]
    exact Submodule.smul_mem _ _ hx

theorem transfer_plus (plus : f '' Set.range (algebraMap (PadicHodge.BdRPlus ℓ) (PadicHodge.BdR ℓ)) = Set.range (PeriodRingTheory.toB ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]))) (d) :
    (∃ (n : ℕ) (a : Fin n → PeriodRingTheory.DeRhamPeriodRingPlus₂ ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ])) (v : Fin n → Fin r → 𝕜), d = ∑ i, PeriodRingTheory.toB ℓ _ (a i) ⊗ₜ v i) ↔
      Θ d ∈ DeRhamFiltrationTensor ℓ 𝕜 r 0 := by
  constructor
  · rintro ⟨n, a, v, rfl⟩
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    obtain ⟨_, ⟨y, rfl⟩, e⟩ := plus.ge ⟨a i, rfl⟩
    rw [← e, hΘ]
    exact fun l _ => Submodule.tmul_mem_baseChange_of_mem _ (FiltrationComponents.d_mem y)
  intro h
  let P : AddSubmonoid (𝔹 ⊗[ℚ_[ℓ]] (Fin r → 𝕜)) :=
    { carrier := {d | ∃ (n : ℕ) (a : Fin n → PeriodRingTheory.DeRhamPeriodRingPlus₂ ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ])) (v : Fin n → Fin r → 𝕜), d = ∑ i, PeriodRingTheory.toB ℓ _ (a i) ⊗ₜ v i}
      zero_mem' := ⟨0, 0, 0, rfl⟩
      add_mem' := by
        rintro _ _ ⟨n, a, v, rfl⟩ ⟨m, c, w, rfl⟩
        exact ⟨n + m, Fin.append a c, Fin.append v w, by simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]⟩ }
  change d ∈ P
  rw [← Θ.symm_apply_apply d, ← Finset.univ_sum_single (Θ d), map_sum]
  refine sum_mem fun l _ => FiltrationComponents.mem_baseChange_induction (P := fun z => Θ.symm (Pi.single l z) ∈ P) ?_
    (fun x y hx hy => by rw [Pi.single_add, map_add]; exact add_mem hx hy) (h l trivial)
  rintro a _ ⟨y, rfl⟩
  obtain ⟨c, e⟩ := plus.le ⟨_, ⟨y, rfl⟩, rfl⟩
  refine ⟨1, fun _ => c, fun _ => Pi.single l a, Θ.symm_apply_eq.2 ?_⟩
  rw [Fin.sum_univ_one, e, hΘ, zpow_zero, Units.val_one, one_mul]
  exact funext fun m => (Pi.apply_single (fun _ (u : 𝕜) => u ⊗ₜ[ℤ_[ℓ]] algebraMap (PadicHodge.BdRPlus ℓ) (PadicHodge.BdR ℓ) y) (fun _ => zero_tmul ..) l a m).symm

end

variable {F : Type} [Field F] {R : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} {e : AlgebraicClosure F →+* PadicAlgCl ℓ}

theorem tate_iff {h : Multiset ℕ} : FontaineMazurTheory.HasTateWeights R e h ↔ FontaineMazurTheory.HasSignedWeights R e (h.map (Nat.cast : ℕ → ℤ)) := by
  constructor
  · rintro ⟨x, a, rfl, near⟩
    exact ⟨x, fun j => a j, (Multiset.map_map ..).symm, by simpa only [zpow_natCast] using near⟩
  · rintro ⟨x, a, eq, near⟩
    choose c _ hc using fun j => Multiset.mem_map.1 (eq ▸ Multiset.mem_map_of_mem a (Finset.mem_univ_val j))
    obtain rfl := funext hc
    exact ⟨x, c, Multiset.map_injective Nat.cast_injective ((Multiset.map_map ..).trans eq), by simpa only [zpow_natCast] using near⟩

variable [NumberField F] {ρ : PadicHodge.Γ ℓ → GL (Fin r) (PadicAlgCl ℓ)}
  (hρ : ∀ (g : PadicHodge.Γ ℓ) (s : Gal(AlgebraicClosure F/F)), (∀ x, e (s x) = g (e x)) → ρ g = R s)
include hρ

theorem isRep (cont : Continuous R) : IsRep (localField e) ρ := by
  have hL (g : (localField e).fixingSubgroup) : ρ g = R (restrict e g) := hρ _ _ (restrict_spec e g)
  let φ : (localField e).fixingSubgroup →* Gal(AlgebraicClosure F/F) := .mk' (restrict e) fun a b =>
    AlgEquiv.ext fun x => e.injective (by rw [AlgEquiv.mul_apply, restrict_spec, restrict_spec, restrict_spec]; rfl)
  refine ⟨inferInstance, fun a ha b hb => ?_, continuousOn_iff_continuous_restrict.2 ?_⟩
  · exact (hL (⟨a, ha⟩ * ⟨b, hb⟩)).trans (((R.comp φ).map_mul ..).trans (congrArg₂ _ (hL ⟨a, ha⟩).symm (hL ⟨b, hb⟩).symm))
  · exact (Units.continuous_val.comp (cont.comp (DeRham.continuous_restriction e φ (restrict_spec e)))).congr fun g =>
      congrArg Units.val (hL g).symm

theorem signed_iff {h : Multiset ℤ} : FontaineMazurTheory.HasSignedWeights R e h ↔ ∃ a, Finset.univ.val.map a = h ∧ PadicHodge.W.HasWeightEigenbasis₂ ρ 1 a := by
  constructor
  · rintro ⟨x, a, eq, near⟩
    obtain ⟨U, sub⟩ := FontaineMazurTheory.Automorphy.Serre.Tate.nonarchimedean_gal.is_nonarchimedean _ near
    obtain ⟨A, hA⟩ : IsUnit (Matrix.of fun i j => x j i) := linearIndependent_cols_iff_isUnit.1 x.linearIndependent
    refine ⟨a, eq, U.toSubgroup, A, U.isOpen, fun g hg => ?_⟩
    obtain ⟨s, hs, eigen⟩ := sub hg
    rw [eigen_iff (PadicHodge.G.cyclotomicCharacter_padicComplex_ne_zero g), hρ g s hs, hA, ← algebraMap_cyclotomicCharacter_eq]
    exact eigen
  · rintro ⟨a, eq, U, A, isOpen, eigen⟩
    let x := basisOfLinearIndependentOfCardEqFinrank' _ (linearIndependent_cols_iff_isUnit.2 A.isUnit) (by simp)
    have hx (j) : x j = fun i => A.val i j := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) j
    refine ⟨x, a, eq, ?_⟩
    filter_upwards [isOpen.mem_nhds U.one_mem, (localField e).fixingSubgroup_isOpen.mem_nhds (one_mem _)] with g hg mem
    obtain ⟨s, hs⟩ := (exists_restriction_iff e g).2 mem
    refine ⟨s, hs, fun j => ?_⟩
    have := (eigen_iff (PadicHodge.G.cyclotomicCharacter_padicComplex_ne_zero g)).1 (eigen g hg) j
    rw [hρ g s hs] at this
    rw [algebraMap_cyclotomicCharacter_eq, hx]
    exact this

end RingField

open RingField ReciprocityAllWeights.LocalGlobalCompatibility in
theorem everyField (B : ∀ (p : ℕ) [Fact p.Prime], Base p) (_S : ∀ (p : ℕ) [Fact p.Prime], St_basis p) (_T : PeriodRingsComparison) (Fn : Functors) :
    EveryField := fun F _ _ ℓ _ r R cont => by
  classical
  have b := B ℓ
  have ex (e) : ∃ K ρ, IsLocal R e K ρ :=
    ⟨_, fun g => if h : g ∈ (localField e).fixingSubgroup then R (restrict e ⟨g, h⟩) else 1, rfl, fun g s h => by
      obtain ⟨k, rfl⟩ := exists_eq_restrict e h
      exact dif_pos k⟩
  have rep (e K ρ) (h : IsLocal R e K ρ) : IsRep K ρ := by
    obtain rfl : K = localField e := h.1
    exact isRep h.2 cont
  have key (e K ρ) (h : IsLocal R e K ρ) : DeRhamAt e R ↔ IsDeRham K ρ := by
    obtain rfl : K = localField e := h.1
    exact (DeRham.deRhamAt_iff cont fun g => h.2 _ _ (restrict_spec e g)).trans (Fn ℓ r _ ρ (rep _ _ _ h)).1.deRham.2.symm
  have dR : FontaineMazurTheory.IsDeRham R ↔ ∀ e K ρ, IsLocal R e K ρ → IsDeRham K ρ := (isDeRham_iff R).trans (forall_congr' fun e =>
    ⟨fun d K ρ h => (key e K ρ h).1 d, fun d => let ⟨K, ρ, h⟩ := ex e; (key e K ρ h).2 (d K ρ h)⟩)
  refine ⟨nonempty_embedding (F := F) _ _, ex, rep, dR, ?_, fun e K ρ h d => ?_⟩
  · obtain ⟨f, linear, moves, plus⟩ := DeRham.exists_equiv ℓ
    obtain ⟨Θ, hΘ⟩ := exists_transfer (Q := ℚ_[ℓ]) (k := PadicAlgCl ℓ) f linear r
    have inv (e K ρ) (h : IsLocal R e K ρ) (d) (k : ∀ (g : PadicHodge.Γ ℓ) (s : Gal(AlgebraicClosure F/F))
        (φ : FontaineMazurTheory.DeRhamPeriods ℓ →ₐ[ℚ_[ℓ]] FontaineMazurTheory.DeRhamPeriods ℓ), (∀ x, e (s x) = g (e x)) →
        PeriodRingTheory.IsLift ℓ (PeriodRingTheory.AlgClosureIntegers ℤ_[ℓ] ℚ_[ℓ]) (MulSemiringAction.toRingHom _ _ g) φ.toRingHom →
        TensorProduct.map φ.toLinearMap ((R s).val.mulVecLin.restrictScalars ℚ_[ℓ]) d = d) : Θ d ∈ FontaineDdR K ρ := by
      obtain rfl : K = localField e := h.1
      refine Admissible.mem_D.2 fun g hg => ?_
      obtain ⟨s, hs⟩ := (exists_restriction_iff e g).2 hg
      rw [h.2 g s hs, ← transfer_act hΘ (moves g), k g s _ hs ((isLift_iff g _).2 rfl)]
    refine ⟨fun H e K ρ h => ⟨dR.1 (fun e => top_unique ((H e).ge.trans (Submodule.span_mono fun _ m => m.2))) e K ρ h, ?_⟩, fun H e => ?_⟩
    · exact le_Fil b (rep e K ρ h).finite (transfer_span hΘ (fun d m => ⟨inv e K ρ h d m.2, (transfer_plus hΘ plus d).1 m.1⟩) (H e))
    · obtain ⟨K, ρ, h⟩ := ex e
      exact top_unique ((dR.2 (fun e K ρ h => (H e K ρ h).1) e).ge.trans
        (Submodule.span_mono fun d m => ⟨(transfer_plus hΘ plus d).2 ((H e K ρ h).2 (inv e K ρ h d m)), m⟩))
  · have k := rep e K ρ h
    have := k.finite
    obtain ⟨h', card, -, count, iff⟩ := ((Fn ℓ r K ρ k).2.2.2.1 d).weights 1
    have signed (w) : FontaineMazurTheory.HasSignedWeights R e w ↔ ∀ a, gradedPieceDim (deRhamEmbeddingPart K ρ 1) a = w.count a := by
      rw [signed_iff h.2]
      refine ⟨fun ⟨a, eq, basis⟩ => ?_, fun c => ?_⟩
      · rwa [← eq, (iff _).1 (basis.has ((b.words.rep ..).2 k))]
      · obtain rfl : w = h' := Multiset.ext.2 fun i => (c i).symm.trans (count i)
        exact PadicHodge.W.exists_hodgeTateBasis_of_card_eq K.fixingSubgroup_isOpen ((iff _).2 rfl) card
    exact ⟨signed, fun w => tate_iff.trans (signed _)⟩

end MainClauses.ArithmeticGeometry.Ring
