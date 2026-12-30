import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.TorsionCoefficients
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.FormalProperties
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.Defs
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.UniversalCoefficients
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.LevelChangeMap
section
open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace CochainKillingCriterion
section gen
variable {Γ V W : Type} [Group Γ] [AddCommGroup V] [AddCommGroup W]
def inhomogeneousDifferential (r : Γ → V →+ V) (n : ℕ) (f : (Fin n → Γ) → V) : (Fin (n + 1) → Γ) → V :=
  fun g => r (g 0) (f fun i => g i.succ) +
    ∑ j : Fin (n + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) • f (Fin.contractNth j (· * ·) g)
def KillsCohomologyOnCochains (r : Γ → V →+ V) (E : V → V) : ℕ → Prop
  | 0 => ∀ z : (Fin 0 → Γ) → V, inhomogeneousDifferential r 0 z = 0 → ∀ g, E (z g) = 0
  | n + 1 => ∀ z : (Fin (n + 1) → Γ) → V, inhomogeneousDifferential r (n + 1) z = 0 → ∃ w, inhomogeneousDifferential r n w = fun g => E (z g)
theorem comp_inhomogeneousDifferential (r : Γ → V →+ V) (r' : Γ → W →+ W) (φ : V →+ W) (h : ∀ γ v, φ (r γ v) = r' γ (φ v)) (n : ℕ)
    (f : (Fin n → Γ) → V) : (fun g => φ (inhomogeneousDifferential r n f g)) = inhomogeneousDifferential r' n (fun g => φ (f g)) := by
  funext g; simp [inhomogeneousDifferential, map_add, map_sum, map_zsmul, h]
theorem inhomogeneousDifferential_add (r : Γ → V →+ V) (n : ℕ) (f f' : (Fin n → Γ) → V) :
    inhomogeneousDifferential r n (fun g => f g + f' g) = fun g => inhomogeneousDifferential r n f g + inhomogeneousDifferential r n f' g := by
  funext g; simp only [inhomogeneousDifferential, map_add, smul_add, Finset.sum_add_distrib]; abel
theorem inhomogeneousDifferential_sub (r : Γ → V →+ V) (n : ℕ) (f f' : (Fin n → Γ) → V) :
    inhomogeneousDifferential r n (fun g => f g - f' g) = fun g => inhomogeneousDifferential r n f g - inhomogeneousDifferential r n f' g := by
  funext g; simp only [inhomogeneousDifferential, map_sub, smul_sub, Finset.sum_sub_distrib]; abel
theorem killsCohomologyOnCochains_of_bijective (r : Γ → V →+ V) (r' : Γ → W →+ W) (E : V → V) (E' : W → W) (φ : V →+ W)
    (hφ : Function.Bijective φ) (h : ∀ γ v, φ (r γ v) = r' γ (φ v)) (hE : ∀ v, φ (E v) = E' (φ v)) :
    ∀ n, KillsCohomologyOnCochains r' E' n → KillsCohomologyOnCochains r E n := by
  intro n
  cases n with
  | zero =>
    intro H z hz g
    have h0 : inhomogeneousDifferential r' 0 (fun g => φ (z g)) = 0 := by
      rw [← comp_inhomogeneousDifferential r r' φ h, hz]; funext g; simp
    have := H _ h0 g
    rw [← hE] at this
    exact (injective_iff_map_eq_zero φ).1 hφ.1 _ this
  | succ n =>
    intro H z hz
    have h0 : inhomogeneousDifferential r' (n + 1) (fun g => φ (z g)) = 0 := by
      rw [← comp_inhomogeneousDifferential r r' φ h, hz]; funext g; simp
    obtain ⟨w, hw⟩ := H _ h0
    refine ⟨fun g => Function.surjInv hφ.2 (w g), funext fun g => hφ.1 ?_⟩
    have e1 := congrFun (comp_inhomogeneousDifferential r r' φ h n fun g => Function.surjInv hφ.2 (w g)) g
    simp only [Function.surjInv_eq hφ.2] at e1
    rw [e1, hw, hE]
theorem killsCohomologyOnCochains_pi {J : Type} (Vj : J → Type) [∀ j, AddCommGroup (Vj j)] (r : ∀ j, Γ → Vj j →+ Vj j)
    (E : ∀ j, Vj j → Vj j) (rP : Γ → (∀ j, Vj j) →+ (∀ j, Vj j)) (EP : (∀ j, Vj j) → ∀ j, Vj j)
    (hr : ∀ γ w j, rP γ w j = r j γ (w j)) (hE : ∀ w j, EP w j = E j (w j)) :
    ∀ n, (∀ j, KillsCohomologyOnCochains (r j) (E j) n) → KillsCohomologyOnCochains rP EP n := by
  have key : ∀ n (z : (Fin n → Γ) → ∀ j, Vj j) g j, inhomogeneousDifferential rP n z g j = inhomogeneousDifferential (r j) n (fun g => z g j) g := by
    intro n z g j; simp [inhomogeneousDifferential, Finset.sum_apply, hr]
  intro n H
  cases n with
  | zero =>
    intro z hz g; funext j
    rw [hE]
    exact H j (fun g => z g j) (funext fun g => by rw [← key, hz]; rfl) g
  | succ n =>
    intro z hz
    have := fun j => H j (fun g => z g j) (funext fun g => by rw [← key, hz]; rfl)
    choose w hw using this
    exact ⟨fun g j => w j g, funext fun g => funext fun j => by rw [key, hw, hE]⟩
end gen
section cosRep
variable {R Γ V : Type} [CommRing R] [Group Γ] [AddCommGroup V] [Module R V]
abbrev repAddMonoidHom (ρ : Representation R Γ V) : Γ → V →+ V := fun γ => (ρ γ).toAddMonoidHom
theorem inhomogeneousCochains_d_eq_inhomogeneousDifferential (M : Rep.{0} R Γ) (n : ℕ) (f : (Fin n → Γ) → M.V) :
    (inhomogeneousCochains.d M n).hom f = inhomogeneousDifferential (repAddMonoidHom M.ρ) n f := by
  funext g
  rw [inhomogeneousCochains.d_hom_apply]
  simp only [inhomogeneousDifferential]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Int.cast_smul_eq_zsmul R]
  push_cast
  rfl
theorem inhomogeneousDifferential_comp_self (ρ : Representation R Γ V) (n : ℕ) (f : (Fin n → Γ) → V) :
    inhomogeneousDifferential (repAddMonoidHom ρ) (n + 1) (inhomogeneousDifferential (repAddMonoidHom ρ) n f) = 0 := by
  have h := congr(($(groupCohomology.inhomogeneousCochains.d_comp_d n (Rep.of ρ))).hom f)
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, inhomogeneousCochains_d_eq_inhomogeneousDifferential, inhomogeneousCochains_d_eq_inhomogeneousDifferential] at h
  exact h
theorem inhomogeneousDifferential_smul (ρ : Representation R Γ V) (n : ℕ) (t : R) (f : (Fin n → Γ) → V) :
    inhomogeneousDifferential (repAddMonoidHom ρ) n (fun g => t • f g) = fun g => t • inhomogeneousDifferential (repAddMonoidHom ρ) n f g := by
  funext g; simp [inhomogeneousDifferential, Finset.smul_sum, smul_comm t]
end cosRep
end CochainKillingCriterion
end IntegralDuality
namespace IntegralDuality
namespace CochainKillingCriterion
variable {R Γ V W U : Type} [CommRing R] [Group Γ] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup U] [Module R U]
theorem kills_iff (M : Rep.{0} R Γ) (n : ℕ) (s : R) :
    (∀ x : groupCohomology M n, s • x = 0) ↔ KillsCohomologyOnCochains (repAddMonoidHom M.ρ) (fun v => s • v) n := by
  let K := groupCohomology.inhomogeneousCochains M
  have hd : ∀ m (f : (Fin m → Γ) → M.V), (K.d m (m + 1)).hom f = inhomogeneousDifferential (repAddMonoidHom M.ρ) m f := fun m f => by
    rw [groupCohomology.inhomogeneousCochains.d_def]; exact inhomogeneousCochains_d_eq_inhomogeneousDifferential M m f
  change (∀ x : K.homology n, s • x = 0) ↔ _
  cases n with
  | zero =>
    constructor
    · intro H z hz g
      obtain ⟨c, hc⟩ := (CocycleClassesInCohomology.cyc_iff K 0 z).1 (by rw [hd]; exact hz)
      have h1 := H ((K.homologyπ 0).hom c)
      rw [← map_smul, CocycleClassesInCohomology.pi_zero_zero, map_smul, hc] at h1
      exact congrFun h1 g
    · intro H x
      obtain ⟨c, rfl⟩ := CocycleClassesInCohomology.pi_onto K 0 x
      rw [← map_smul, CocycleClassesInCohomology.pi_zero_zero, map_smul]
      have hz := (CocycleClassesInCohomology.cyc_iff K 0 _).2 ⟨c, rfl⟩
      rw [hd] at hz
      exact funext (H _ hz)
  | succ n =>
    constructor
    · intro H z hz
      obtain ⟨c, hc⟩ := (CocycleClassesInCohomology.cyc_iff K (n + 1) z).1 (by rw [hd]; exact hz)
      have h1 := H ((K.homologyπ (n + 1)).hom c)
      rw [← map_smul, CocycleClassesInCohomology.pi_zero_succ, map_smul, hc] at h1
      obtain ⟨y, hy⟩ := h1
      exact ⟨y, by rw [← hd]; exact hy⟩
    · intro H x
      obtain ⟨c, rfl⟩ := CocycleClassesInCohomology.pi_onto K (n + 1) x
      rw [← map_smul, CocycleClassesInCohomology.pi_zero_succ, map_smul]
      have hz := (CocycleClassesInCohomology.cyc_iff K (n + 1) _).2 ⟨c, rfl⟩
      rw [hd] at hz
      obtain ⟨w, hw⟩ := H _ hz
      exact ⟨w, by rw [hd]; exact hw⟩

end CochainKillingCriterion
end IntegralDuality
namespace IntegralDuality
namespace CochainKillingCriterion
section br
variable {R Γ : Type} [CommRing R] [Group Γ]
theorem map_eq_zero_of_killsCohomologyOnCochains (M : Rep.{0} R Γ) (u : M ⟶ M) (n : ℕ) (h : KillsCohomologyOnCochains (repAddMonoidHom M.ρ) u.hom n) :
    groupCohomology.map (MonoidHom.id Γ) u n = 0 := by
  let K := groupCohomology.inhomogeneousCochains M
  have hd : ∀ m (f : (Fin m → Γ) → M.V), (K.d m (m + 1)).hom f = inhomogeneousDifferential (repAddMonoidHom M.ρ) m f := fun m f => by
    rw [groupCohomology.inhomogeneousCochains.d_def]; exact inhomogeneousCochains_d_eq_inhomogeneousDifferential M m f
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  change (HomologicalComplex.homologyMap (groupCohomology.cochainsMap (MonoidHom.id Γ) u) n).hom x = 0
  obtain ⟨c, rfl⟩ := CocycleClassesInCohomology.pi_onto K n x
  rw [← (CocycleClassesInCohomology.map_cls K (groupCohomology.cochainsMap (MonoidHom.id Γ) u) n c).2]
  have hz : (K.iCycles n).hom ((HomologicalComplex.cyclesMap (groupCohomology.cochainsMap (MonoidHom.id Γ) u) n).hom c)
      = fun g => u.hom ((K.iCycles n).hom c g) := by
    rw [(CocycleClassesInCohomology.map_cls K (groupCohomology.cochainsMap (MonoidHom.id Γ) u) n c).1, groupCohomology.cochainsMap_id_f_hom_eq_compLeft]; rfl
  have hc : inhomogeneousDifferential (repAddMonoidHom M.ρ) n ((K.iCycles n).hom c) = 0 := by
    rw [← hd]; exact (CocycleClassesInCohomology.cyc_iff K n _).2 ⟨c, rfl⟩
  cases n with
  | zero =>
    rw [CocycleClassesInCohomology.pi_zero_zero, hz]
    funext g; exact h _ hc g
  | succ n =>
    rw [CocycleClassesInCohomology.pi_zero_succ]
    obtain ⟨w, hw⟩ := h _ hc
    exact ⟨w, by rw [hd, hw, hz]⟩
end br
section tr
variable {S 𝒢 N : Type} [CommRing S] [Group 𝒢] [AddCommGroup N] [Module S N]
theorem transl_eq (x : MonoidAlgebra S 𝒢) (f : 𝒢 → N) (g : 𝒢) :
    ArithmeticGroupCohomology.transl N x f g = x.coeff.sum fun h c => c • f (g * h) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht =>
    rw [map_add, LinearMap.add_apply, Pi.add_apply, hs, ht, MonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (by intros; simp) (by intros; simp [add_smul])]
  | single h c => rw [ArithmeticGroupCohomology.transl_single, MonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
theorem transl_eq' (x : MonoidAlgebra S 𝒢) (f : 𝒢 → N) (g : 𝒢) :
    ArithmeticGroupCohomology.transl N x f g = ∑ h ∈ x.coeff.support, x.coeff h • f (g * h) := transl_eq x f g
variable (K : Subgroup 𝒢)
theorem cosetCoef_mul_right (x : MonoidAlgebra S 𝒢) (y k : 𝒢) (hk : k ∈ K) :
    ArithmeticGroupCohomology.cosetCoef K x (y * k) = ArithmeticGroupCohomology.cosetCoef K x y := by
  unfold ArithmeticGroupCohomology.cosetCoef
  refine Finset.sum_congr (Finset.filter_congr fun h _ => ?_) fun _ _ => rfl
  rw [mul_inv_rev, mul_assoc]
  exact Subgroup.mul_mem_cancel_left K (K.inv_mem hk)
theorem transl_ind (x : MonoidAlgebra S 𝒢) (g : 𝒢) :
    ArithmeticGroupCohomology.transl S x (fun g => if g ∈ K then (1 : S) else 0) g = ArithmeticGroupCohomology.cosetCoef K x g⁻¹ := by
  rw [transl_eq', ArithmeticGroupCohomology.cosetCoef, Finset.sum_filter]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [inv_inv, smul_eq_mul, mul_ite, mul_one, mul_zero]
theorem cosetCoef_mul_left (x : MonoidAlgebra S 𝒢) (hx : x ∈ (ArithmeticGroupCohomology.Level.triv S K).hecke) (k y : 𝒢) (hk : k ∈ K) :
    ArithmeticGroupCohomology.cosetCoef K x (k * y) = ArithmeticGroupCohomology.cosetCoef K x y := by
  have hf : (fun g => if g ∈ K then (1 : S) else 0) ∈ (ArithmeticGroupCohomology.Level.triv S K).sub S := by
    intro k' g
    have hk' : (k'.1 : 𝒢) ∈ K := k'.2
    refine Eq.trans ?_ (one_smul S _).symm
    show (if g * k'.1 ∈ K then (1 : S) else 0) = (if g ∈ K then (1 : S) else 0)
    simp only [Subgroup.mul_mem_cancel_right K hk']
  have := (ArithmeticGroupCohomology.Level.triv S K).transl_mem hx hf ⟨k⁻¹, K.inv_mem hk⟩ y⁻¹
  rw [← inv_inv (k * y), ← transl_ind, ← inv_inv y, ← transl_ind, mul_inv_rev, inv_inv]
  exact this.trans (one_smul S _)
theorem transl_fin (x : MonoidAlgebra S 𝒢) (f : 𝒢 → N) (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g) (g : 𝒢) :
    ArithmeticGroupCohomology.transl N x f g = ∑ᶠ τ : 𝒢 ⧸ K, ArithmeticGroupCohomology.cosetCoef K x (g⁻¹ * Quotient.out τ) • f (Quotient.out τ) := by
  have key : ∀ (τ : 𝒢 ⧸ K) (h : 𝒢), (QuotientGroup.mk (g * h) : 𝒢 ⧸ K) = τ ↔ (g⁻¹ * Quotient.out τ)⁻¹ * h ∈ K := by
    intro τ h
    conv_lhs => rw [← QuotientGroup.out_eq' τ]
    rw [eq_comm, QuotientGroup.eq, mul_inv_rev, inv_inv, mul_assoc]
  have hfo : ∀ (τ : 𝒢 ⧸ K) (h : 𝒢), (QuotientGroup.mk (g * h) : 𝒢 ⧸ K) = τ → f (Quotient.out τ) = f (g * h) := by
    intro τ h e
    have e' : (QuotientGroup.mk (g * h) : 𝒢 ⧸ K) = QuotientGroup.mk (Quotient.out τ) := by
      rw [e]; exact (QuotientGroup.out_eq' τ).symm
    rw [QuotientGroup.eq] at e'
    rw [show Quotient.out τ = g * h * ((g * h)⁻¹ * Quotient.out τ) by group, hf _ _ e']
  let s := x.coeff.support.image fun h => (QuotientGroup.mk (g * h) : 𝒢 ⧸ K)
  rw [finsum_eq_sum_of_support_subset (s := s)]
  · rw [transl_eq', ← Finset.sum_fiberwise_of_maps_to (g := fun h => (QuotientGroup.mk (g * h) : 𝒢 ⧸ K)) (t := s)
      (fun h hh => Finset.mem_image_of_mem _ hh)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [ArithmeticGroupCohomology.cosetCoef, Finset.sum_smul]
    refine Finset.sum_congr (Finset.filter_congr fun h _ => key τ h) fun h hh => ?_
    rw [hfo τ h ((key τ h).2 (Finset.mem_filter.1 hh).2)]
  · intro τ hτ
    have h1 : ArithmeticGroupCohomology.cosetCoef K x (g⁻¹ * Quotient.out τ) ≠ 0 := fun e => hτ (by simp only [e, zero_smul])
    obtain ⟨h, hh, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    rw [Finset.mem_filter] at hh
    exact Finset.mem_image.2 ⟨h, hh.1, (key τ h).2 hh.2⟩
end tr
end CochainKillingCriterion
end IntegralDuality
end
end
section
open CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace CoefficientEquivalenceCochains
section gen
variable {Γ Y T Λ : Type} [Group Γ] [MulAction Γ Y] [CommRing T] [CommRing Λ] {𝒜 ℬ : InvariantDownwardFamily Γ Y}
  {M : Rep.{0} T Γ} {M' : Rep.{0} Λ Γ}
structure CoefEqv (M : Rep.{0} T Γ) (M' : Rep.{0} Λ Γ) where
  toEq : M.V ≃+ M'.V
  comm : ∀ γ v, toEq (M.ρ γ v) = M'.ρ γ (toEq v)
def CoefEqv.symm (E : CoefEqv M M') : CoefEqv M' M :=
  ⟨E.toEq.symm, fun γ v => E.toEq.injective (by rw [AddEquiv.apply_symm_apply, E.comm, AddEquiv.apply_symm_apply])⟩
variable (𝒜 ℬ) in
def cochainTransport (E : CoefEqv M M') (n : ℕ) : coch 𝒜 ℬ M n →+ coch 𝒜 ℬ M' n where
  toFun f := ⟨fun y => E.toEq (f.1 y), fun γ y => by
      show E.toEq (f.1 (γ • y)) = M'.ρ γ (E.toEq (f.1 y)); rw [f.2.1, E.comm],
    fun y h => by show E.toEq (f.1 y) = 0; rw [f.2.2 y h, map_zero]⟩
  map_zero' := Subtype.ext (funext fun y => map_zero E.toEq)
  map_add' f g := Subtype.ext (funext fun y => map_add E.toEq _ _)
theorem cochainTransport_val (E : CoefEqv M M') (n : ℕ) (f : coch 𝒜 ℬ M n) (y) : (cochainTransport 𝒜 ℬ E n f).1 y = E.toEq (f.1 y) := rfl
theorem cochainTransport_symm_apply (E : CoefEqv M M') (n : ℕ) (f : coch 𝒜 ℬ M n) : cochainTransport 𝒜 ℬ E.symm n (cochainTransport 𝒜 ℬ E n f) = f :=
  Subtype.ext (funext fun y => E.toEq.symm_apply_apply _)
theorem cochainTransport_dCo (E : CoefEqv M M') (n : ℕ) (f : coch 𝒜 ℬ M n) : cochainTransport 𝒜 ℬ E (n + 1) (dCo 𝒜 ℬ M n f) = dCo 𝒜 ℬ M' n (cochainTransport 𝒜 ℬ E n f) :=
  Subtype.ext (funext fun y => by
    rw [cochainTransport_val, dCo_val, dCo_val]
    split_ifs
    · simp only [alternatingFaceSum, map_sum, map_zsmul]; rfl
    · exact map_zero _)
theorem cochainTransport_injective (E : CoefEqv M M') (n : ℕ) {f f' : coch 𝒜 ℬ M n} (h : cochainTransport 𝒜 ℬ E n f = cochainTransport 𝒜 ℬ E n f') : f = f' := by
  rw [← cochainTransport_symm_apply E n f, h, cochainTransport_symm_apply]
theorem mem_bdy_of_cochT_mem_bdy (E : CoefEqv M M') (n : ℕ) (f : coch 𝒜 ℬ M n) (h : cochainTransport 𝒜 ℬ E n f ∈ boundary₂ 𝒜 ℬ M' n) : f ∈ boundary₂ 𝒜 ℬ M n := by
  cases n with
  | zero =>
    have h0 : cochainTransport 𝒜 ℬ E 0 f = cochainTransport 𝒜 ℬ E 0 0 := by rw [map_zero]; exact h
    rw [cochainTransport_injective E 0 h0]; exact (boundary₂ 𝒜 ℬ M 0).zero_mem
  | succ n =>
    obtain ⟨g, hg⟩ := h
    refine ⟨cochainTransport 𝒜 ℬ E.symm n g, ?_⟩
    rw [← cochainTransport_symm_apply E (n + 1) f, ← hg, cochainTransport_dCo]
def RelCl (E : CoefEqv M M') {n : ℕ} (x : Hy 𝒜 ℬ M n) (y : Hy 𝒜 ℬ M' n) : Prop :=
  ∃ f, IsCls f x ∧ IsCls (cochainTransport 𝒜 ℬ E n f) y
theorem exists_relCl (E : CoefEqv M M') {n : ℕ} (x : Hy 𝒜 ℬ M n) : ∃ y, RelCl E x y := by
  obtain ⟨f, hf⟩ := CocycleClassesInCohomology.exists_cls x
  have h0 : dCo 𝒜 ℬ M n f = 0 := (CocycleClassesInCohomology.cyc_cls f).2 ⟨x, hf⟩
  have h1 : dCo 𝒜 ℬ M' n (cochainTransport 𝒜 ℬ E n f) = 0 := by rw [← cochainTransport_dCo, h0, map_zero]
  obtain ⟨y, hy⟩ := (CocycleClassesInCohomology.cyc_cls _).1 h1
  exact ⟨y, f, hf, hy⟩
theorem eq_zero_of_relCl_zero (E : CoefEqv M M') {n : ℕ} {x : Hy 𝒜 ℬ M n} (h : RelCl E x 0) : x = 0 := by
  obtain ⟨f, hf, hy⟩ := h
  have h1 := ((CocycleClassesInCohomology.cls_eq_iff hy CocycleClassesInCohomology.cls_zero).1 rfl)
  rw [sub_zero] at h1
  have h2 := mem_bdy_of_cochT_mem_bdy E n f h1
  exact (CocycleClassesInCohomology.cls_eq_iff hf CocycleClassesInCohomology.cls_zero).2 (by rw [sub_zero]; exact h2)
theorem relCl_smul_map {𝒜 ℬ : InvariantDownwardFamily Γ Y} {M : Rep.{0} T Γ} {M' : Rep.{0} Λ Γ} (E : CoefEqv M M') {n : ℕ} (t : T) (G : M' ⟶ M')
    (hG : ∀ v, E.toEq (t • v) = G.hom (E.toEq v)) {x : Hrel 𝒜 ℬ M n} {y : Hrel 𝒜 ℬ M' n}
    (h : RelCl (𝒜 := 𝒜.fr) (ℬ := ℬ.fr) E x y) :
    RelCl (𝒜 := 𝒜.fr) (ℬ := ℬ.fr) E (t • x)
      ((Mor.ofLe (𝒜 := 𝒜) (ℬ := ℬ) (𝒜' := 𝒜) (ℬ' := ℬ) (fun _ h => h) fun _ _ h => h).fr.map G n y) := by
  obtain ⟨f, hf, hy⟩ := h
  have hp := CocycleClassesInCohomology.pull_cls (M := M') (M' := M')
    (Mor.ofLe (𝒜 := 𝒜) (ℬ := ℬ) (𝒜' := 𝒜) (ℬ' := ℬ) (fun _ h => h) fun _ _ h => h).fr G hy
  refine ⟨t • f, CocycleClassesInCohomology.cls_smul t hf, CocycleClassesInCohomology.cls_congr hp ?_⟩
  apply Subtype.ext; funext z
  by_cases hz : 𝒜.fr.mem (Set.range z)
  · exact (if_pos hz).trans (hG _).symm
  · refine (if_neg hz).trans ?_
    show 0 = E.toEq (t • f.1 z)
    rw [f.2.2 z (Or.inl hz), smul_zero, map_zero]
end gen
end CoefficientEquivalenceCochains
end IntegralDuality
open CategoryTheory
open ArithmeticGroupCohomology (funRep funRho)
open ArithmeticGroupCohomology.Top (Cos)
open scoped Classical
namespace IntegralDuality
namespace CosetRepresentativeEquiv
section cos
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] {K : Subgroup 𝒢} (ι : Γ →* 𝒢)
def cosOut (σ : Cos ι K) : 𝒢 := Quotient.out (s := QuotientGroup.leftRel K) σ
theorem cosMk_cosOut (σ : Cos ι K) : cosMk ι K (cosOut ι σ) = σ := QuotientGroup.out_eq' σ
theorem exists_cosOut_cosMk_eq_mul (g : 𝒢) : ∃ k ∈ K, cosOut ι (cosMk ι K g) = g * k := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K g
  exact ⟨k, k.2, hk⟩
theorem smul_mk (γ : Γ) (g : 𝒢) : γ • cosMk ι K g = cosMk ι K (ι γ * g) := rfl
theorem mk_eq_iff (g g' : 𝒢) : cosMk ι K g = cosMk ι K g' ↔ g⁻¹ * g' ∈ K := QuotientGroup.eq
end cos
section fn
variable {Λ T Γ 𝒢 N : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup N] [Module Λ N]
  {K : Subgroup 𝒢} (a : (ArithmeticGroupCohomology.Level.triv Λ K).Act T) (ρ : Representation Λ Γ N) (ι : Γ →* 𝒢)
theorem fn_inv (F : ArithmeticGroupCohomology.Fn a N) (g k : 𝒢) (hk : k ∈ K) : F.val (g * k) = F.val g :=
  (F.2 ⟨k, hk⟩ g).trans (one_smul Λ _)
theorem fn_val_cosOut_cosMk (F : ArithmeticGroupCohomology.Fn a N) (g : 𝒢) : F.val (cosOut ι (cosMk ι K g)) = F.val g := by
  obtain ⟨k, hk, e⟩ := exists_cosOut_cosMk_eq_mul ι (K := K) g
  rw [e, fn_inv a F g k hk]
def coefEquivCosetFunctions : CoefficientEquivalenceCochains.CoefEqv (AutomorphicCohomology.coefficientModule a ρ ι) (funRep (Cos ι K) (Rep.of ρ)) where
  toEq :=
    { toFun := fun F σ => ArithmeticGroupCohomology.Fn.val (a := a) F (cosOut ι σ)
      invFun := fun w => (⟨fun g => w (cosMk ι K g), fun k g => by
          show w (cosMk ι K (g * k.1)) = ((ArithmeticGroupCohomology.Level.triv Λ K).χ k).val • w (cosMk ι K g)
          refine Eq.trans ?_ (one_smul Λ _).symm
          exact congrArg w ((mk_eq_iff ι (g * k.1) g).2 (by
            rw [mul_inv_rev, inv_mul_cancel_right]; exact K.inv_mem (show (k.1 : 𝒢) ∈ K from k.2)))⟩ : ArithmeticGroupCohomology.Fn a N)
      left_inv := fun F => ArithmeticGroupCohomology.Fn.ext fun g => fn_val_cosOut_cosMk a ι F g
      right_inv := fun w => funext fun σ => congrArg w (cosMk_cosOut ι σ)
      map_add' := fun _ _ => rfl }
  comm γ F := funext fun σ => by
    show ρ γ (ArithmeticGroupCohomology.Fn.val (a := a) F ((ι γ)⁻¹ * cosOut ι σ)) = ρ γ (ArithmeticGroupCohomology.Fn.val (a := a) F (cosOut ι (γ⁻¹ • σ)))
    congr 1
    have e1 : γ⁻¹ • σ = cosMk ι K ((ι γ)⁻¹ * cosOut ι σ) := by rw [← map_inv, ← smul_mk, cosMk_cosOut]
    rw [e1, fn_val_cosOut_cosMk a ι]
theorem coefEquivCosetFunctions_apply (F : ArithmeticGroupCohomology.Fn a N) (σ : Cos ι K) : (coefEquivCosetFunctions a ρ ι).toEq F σ = F.val (cosOut ι σ) := rfl
theorem coefEquivCosetFunctions_smul (t : T) (F : ArithmeticGroupCohomology.Fn a N) (σ : Cos ι K) : (coefEquivCosetFunctions a ρ ι).toEq (t • F) σ =
    ∑ᶠ τ : Cos ι K, ArithmeticGroupCohomology.cosetCoef K (a.op t) ((cosOut ι σ)⁻¹ * cosOut ι τ) • (coefEquivCosetFunctions a ρ ι).toEq F τ := by
  rw [coefEquivCosetFunctions_apply, ArithmeticGroupCohomology.Fn.smul_val]
  exact CochainKillingCriterion.transl_fin K (a.op t) F.val (fun g k hk => fn_inv a F g k hk) (cosOut ι σ)
end fn
end CosetRepresentativeEquiv
end IntegralDuality
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (funRep funRho)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace KernelMapFinsum
variable {S Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [Group Γ] [MulAction Γ S]
  (ρ : Representation Λ Γ N) {φ : S → S → Module.End Λ N} (hφ : Top.IsKer ρ φ)
include hφ
theorem row_sub (σ : S) (f : S → N) : Function.support (fun τ => φ σ τ (f τ)) ⊆ (hφ.row σ).toFinset := by
  intro τ h
  rw [Set.Finite.coe_toFinset]
  intro e; apply h; show φ σ τ (f τ) = 0; rw [e]; rfl
theorem kernel_finsum_eq_sum_row (σ : S) (f : S → N) : ∑ᶠ τ, φ σ τ (f τ) = ∑ τ ∈ (hφ.row σ).toFinset, φ σ τ (f τ) :=
  finsum_eq_sum_of_support_subset _ (row_sub ρ hφ σ f)
theorem inv_apply (γ : Γ) (σ τ : S) (v : N) : φ (γ • σ) (γ • τ) (ρ γ v) = ρ γ (φ σ τ v) :=
  LinearMap.congr_fun (hφ.inv γ σ τ) v
def kerMapG : funRep S (Rep.of ρ) ⟶ funRep S (Rep.of ρ) := Rep.ofHom
  { toLinearMap :=
      { toFun := fun f σ => ∑ᶠ τ, φ σ τ (f τ)
        map_add' := fun f g => funext fun σ => by
          show ∑ᶠ τ, φ σ τ (f τ + g τ) = ∑ᶠ τ, φ σ τ (f τ) + ∑ᶠ τ, φ σ τ (g τ)
          rw [kernel_finsum_eq_sum_row ρ hφ σ f, kernel_finsum_eq_sum_row ρ hφ σ g, ← Finset.sum_add_distrib]
          refine (finsum_eq_sum_of_support_subset _ (row_sub ρ hφ σ (f + g))).trans ?_
          exact Finset.sum_congr rfl fun τ _ => map_add _ _ _
        map_smul' := fun c f => funext fun σ => by
          show ∑ᶠ τ, φ σ τ (c • f τ) = c • ∑ᶠ τ, φ σ τ (f τ)
          rw [kernel_finsum_eq_sum_row ρ hφ σ f, Finset.smul_sum]
          refine (finsum_eq_sum_of_support_subset _ (row_sub ρ hφ σ (c • f))).trans ?_
          exact Finset.sum_congr rfl fun τ _ => map_smul _ _ _ }
    isIntertwining' := fun γ => by
      ext f σ
      show ∑ᶠ τ, φ σ τ (ρ γ (f (γ⁻¹ • τ))) = ρ γ (∑ᶠ τ, φ (γ⁻¹ • σ) τ (f τ))
      rw [kernel_finsum_eq_sum_row ρ hφ (γ⁻¹ • σ) f, map_sum, ← finsum_comp_equiv (MulAction.toPerm γ)]
      have e1 : ∀ τ, φ σ ((MulAction.toPerm γ : Equiv.Perm S) τ) (ρ γ (f (γ⁻¹ • (MulAction.toPerm γ : Equiv.Perm S) τ)))
          = ρ γ (φ (γ⁻¹ • σ) τ (f τ)) := fun τ => by
        show φ σ (γ • τ) (ρ γ (f (γ⁻¹ • γ • τ))) = _
        rw [inv_smul_smul, ← inv_apply ρ hφ γ, smul_inv_smul]
      simp only [e1]
      refine finsum_eq_sum_of_support_subset _ fun τ h => ?_
      rw [Set.Finite.coe_toFinset]
      intro e; apply h; show ρ γ (φ (γ⁻¹ • σ) τ (f τ)) = 0; rw [e]; simp }
theorem kerMapG_ker : Top.IsFunctionKernelMap φ (kerMapG ρ hφ) := fun f σ => rfl
def colMap (τ : S) : N →ₗ[Λ] (S →₀ N) where
  toFun v := Finsupp.ofSupportFinite (fun σ => φ σ τ v) ((hφ.col τ).subset fun σ h e => h (by show φ σ τ v = 0; rw [e]; rfl))
  map_add' v w := by ext σ; simp [Finsupp.ofSupportFinite_coe]
  map_smul' c v := by ext σ; simp [Finsupp.ofSupportFinite_coe]
theorem colMap_apply (τ : S) (v : N) (σ : S) : colMap ρ hφ τ v σ = φ σ τ v := by
  simp [colMap, Finsupp.ofSupportFinite_coe]
def kerMapF : Rep.of (Top.finRho S ρ) ⟶ Rep.of (Top.finRho S ρ) := Rep.ofHom
  { toLinearMap := Finsupp.lsum ℕ (colMap ρ hφ)
    isIntertwining' := fun γ => by
      refine Finsupp.lhom_ext fun τ v => ?_
      ext σ
      show Finsupp.lsum ℕ (colMap ρ hφ) (Top.finRho S ρ γ (Finsupp.single τ v)) σ =
        Top.finRho S ρ γ (Finsupp.lsum ℕ (colMap ρ hφ) (Finsupp.single τ v)) σ
      simp only [Top.finRho, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_comp, Function.comp_apply,
        Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, Finsupp.lsum_single]
      rw [colMap_apply, ← smul_inv_smul γ σ, Finsupp.mapDomain_apply_of_injective (MulAction.injective γ),
        Finsupp.mapRange_apply, colMap_apply, inv_apply ρ hφ] }
theorem kerMapF_ker : Top.IsFinsuppKernelMap φ (kerMapF ρ hφ) := fun τ v σ => by
  show Finsupp.lsum ℕ (colMap ρ hφ) (Finsupp.single τ v) σ = φ σ τ v
  rw [Finsupp.lsum_single, colMap_apply]
end KernelMapFinsum
end IntegralDuality
open CategoryTheory
open ArithmeticGroupCohomology (funRep funRho)
open ArithmeticGroupCohomology.Top (Cos)
open scoped Classical
namespace IntegralDuality
namespace BoundedKernelZsmul
open CosetRepresentativeEquiv (cosOut cosMk_cosOut exists_cosOut_cosMk_eq_mul smul_mk mk_eq_iff)
variable {Λ Γ 𝒢 N : Type} [CommRing Λ] [Group Γ] [Group 𝒢] [AddCommGroup N] [Module Λ N] {K : Subgroup 𝒢}
  (ρ : Representation Λ Γ N) (ι : Γ →* 𝒢) {m : ℕ} (c : 𝒢 → ℤ)
theorem zsmulCongr (hN : ∀ v : N, m • v = 0) {u w : ℤ} (h : (u : ZMod m) = w) (v : N) : u • v = w • v := by
  obtain ⟨d, hd⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub u w m).1 h
  have : (w - u) • v = 0 := by rw [hd, mul_comm, mul_zsmul, natCast_zsmul, hN, zsmul_zero]
  rw [sub_zsmul] at this
  exact (sub_eq_zero.1 (by simpa [sub_eq_add_neg] using this)).symm
theorem cc_ne {R : Type} [CommRing R] (xa : MonoidAlgebra R 𝒢) (g g' : 𝒢) (h : ArithmeticGroupCohomology.cosetCoef K xa (g⁻¹ * g') ≠ 0) :
    ∃ h ∈ xa.coeff.support, cosMk ι K (g * h) = cosMk ι K g' := by
  obtain ⟨h, hh, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.mem_filter] at hh
  refine ⟨h, hh.1, (mk_eq_iff ι _ _).2 ?_⟩
  have := K.inv_mem hh.2
  convert this using 1; group
theorem exists_cosOut_smul_eq (γ : Γ) (σ : Cos ι K) : ∃ k ∈ K, cosOut ι (γ • σ) = ι γ * cosOut ι σ * k := by
  have := exists_cosOut_cosMk_eq_mul ι (K := K) (ι γ * cosOut ι σ)
  rwa [← smul_mk, cosMk_cosOut] at this
variable (K) in
def cosetZsmulKernel : Cos ι K → Cos ι K → Module.End Λ N := fun σ τ => c ((cosOut ι σ)⁻¹ * cosOut ι τ) • LinearMap.id
theorem cosetZsmulKernel_apply (σ τ : Cos ι K) (v : N) : cosetZsmulKernel (Λ := Λ) K ι c σ τ v = c ((cosOut ι σ)⁻¹ * cosOut ι τ) • v := rfl
theorem row_of (xa : MonoidAlgebra Λ 𝒢) (hA : ∀ x, ArithmeticGroupCohomology.cosetCoef K xa x = (c x : Λ)) (σ τ : Cos ι K)
    (h : cosetZsmulKernel (N := N) (Λ := Λ) K ι c σ τ ≠ 0) : ∃ g ∈ xa.coeff.support, cosMk ι K (cosOut ι σ * g) = τ := by
  have h1 : ArithmeticGroupCohomology.cosetCoef K xa ((cosOut ι σ)⁻¹ * cosOut ι τ) ≠ 0 := by
    rw [hA]; intro e; apply h; ext v
    rw [cosetZsmulKernel_apply, ← Int.cast_smul_eq_zsmul Λ, e, zero_smul]; rfl
  obtain ⟨g, hg, e⟩ := cc_ne ι xa _ _ h1
  exact ⟨g, hg, e.trans (cosMk_cosOut ι τ)⟩
theorem col_of (hN : ∀ v : N, m • v = 0) (xa' : MonoidAlgebra (ZMod m) 𝒢)
    (hA' : ∀ x, ArithmeticGroupCohomology.cosetCoef K xa' x = (c x⁻¹ : ZMod m)) (σ τ : Cos ι K)
    (h : cosetZsmulKernel (N := N) (Λ := Λ) K ι c σ τ ≠ 0) : ∃ g ∈ xa'.coeff.support, cosMk ι K (cosOut ι τ * g) = σ := by
  have h1 : ArithmeticGroupCohomology.cosetCoef K xa' ((cosOut ι τ)⁻¹ * cosOut ι σ) ≠ 0 := by
    rw [hA', show ((cosOut ι τ)⁻¹ * cosOut ι σ)⁻¹ = (cosOut ι σ)⁻¹ * cosOut ι τ by group]
    intro e; apply h; ext v
    rw [cosetZsmulKernel_apply, zsmulCongr hN (w := 0) (by rw [e]; simp), zero_smul]; rfl
  obtain ⟨g, hg, e⟩ := cc_ne ι xa' _ _ h1
  exact ⟨g, hg, e.trans (cosMk_cosOut ι σ)⟩
theorem isKer (hN : ∀ v : N, m • v = 0)
    (hc : ∀ x k, k ∈ K → (c (k * x) : ZMod m) = c x ∧ (c (x * k) : ZMod m) = c x)
    (xa : MonoidAlgebra Λ 𝒢) (hA : ∀ x, ArithmeticGroupCohomology.cosetCoef K xa x = (c x : Λ)) (xa' : MonoidAlgebra (ZMod m) 𝒢)
    (hA' : ∀ x, ArithmeticGroupCohomology.cosetCoef K xa' x = (c x⁻¹ : ZMod m)) : Top.IsKer ρ (cosetZsmulKernel K ι c) where
  inv γ σ τ := by
    ext v
    show c ((cosOut ι (γ • σ))⁻¹ * cosOut ι (γ • τ)) • ρ γ v = ρ γ (c ((cosOut ι σ)⁻¹ * cosOut ι τ) • v)
    rw [map_zsmul]
    apply zsmulCongr hN
    obtain ⟨k1, hk1, e1⟩ := exists_cosOut_smul_eq ι γ σ
    obtain ⟨k2, hk2, e2⟩ := exists_cosOut_smul_eq ι γ τ
    rw [e1, e2, show (ι γ * cosOut ι σ * k1)⁻¹ * (ι γ * cosOut ι τ * k2) = k1⁻¹ * ((cosOut ι σ)⁻¹ * cosOut ι τ) * k2 by group,
      (hc _ k2 hk2).2, (hc _ k1⁻¹ (K.inv_mem hk1)).1]
  row σ := ((xa.coeff.support.image fun g => cosMk ι K (cosOut ι σ * g)).finite_toSet).subset fun τ h => by
    obtain ⟨g, hg, e⟩ := row_of ι c xa hA σ τ h
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨g, hg, e⟩)
  col τ := ((xa'.coeff.support.image fun g => cosMk ι K (cosOut ι τ * g)).finite_toSet).subset fun σ h => by
    obtain ⟨g, hg, e⟩ := col_of ι c hN xa' hA' σ τ h
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨g, hg, e⟩)
theorem bdKer {Y : Type} [MulAction Γ Y] {𝒮 : InvariantDownwardFamily Γ Y} {n : ℕ} (X : HoroballGeometricDatum (Cos ι K) 𝒮 n)
    (hX : ∀ h : 𝒢, ∃ c : ℝ, 0 < c ∧ ∀ ℓ g x, X.ht ℓ (cosMk ι K (g * h)) x ≤ c * X.ht ℓ (cosMk ι K g) x)
    (xa : MonoidAlgebra Λ 𝒢) (hA : ∀ x, ArithmeticGroupCohomology.cosetCoef K xa x = (c x : Λ)) : X.Bd (cosetZsmulKernel (N := N) (Λ := Λ) K ι c) := by
  choose C hC0 hC using hX
  refine ⟨1 + ∑ g ∈ xa.coeff.support, C g, ?_, fun σ τ h ℓ x => ?_⟩
  · have := Finset.sum_nonneg fun g (_ : g ∈ xa.coeff.support) => (hC0 g).le
    linarith
  · obtain ⟨g, hg, e⟩ := row_of ι c xa hA σ τ h
    have h1 := hC g ℓ (cosOut ι σ) x
    rw [e, cosMk_cosOut] at h1
    have h2 : C g ≤ 1 + ∑ g ∈ xa.coeff.support, C g := by
      have := Finset.single_le_sum (fun g (_ : g ∈ xa.coeff.support) => (hC0 g).le) hg
      linarith
    have h3 := X.pos ℓ σ x
    nlinarith
end BoundedKernelZsmul
end IntegralDuality
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (funRep funRho)
open ArithmeticGroupCohomology.Top (Cos)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace DualTorsionRepresentation
open CosetRepresentativeEquiv (cosOut cosMk_cosOut exists_cosOut_cosMk_eq_mul smul_mk mk_eq_iff fn_val_cosOut_cosMk)
variable {Λ Γ 𝒢 N : Type} [CommRing Λ] [Group Γ] [Group 𝒢] [AddCommGroup N] [Module Λ N] {K : Subgroup 𝒢}
  (ρ : Representation Λ Γ N) (ι : Γ →* 𝒢) {m : ℕ} [Module (ZMod m) (CharacterModule N)]
theorem dual_tors (hN : ∀ v : N, m • v = 0) (ψ : CharacterModule N) : m • ψ = 0 := by
  ext v; show m • ψ v = 0; rw [← map_nsmul, hN, map_zero]
def characterContragredientRep : Representation (ZMod m) Γ (CharacterModule N) where
  toFun γ := AddMonoidHom.toZModLinearMap m (CharacterModule.dual (ρ γ⁻¹)).toAddMonoidHom
  map_one' := by ext ψ v; show ψ (ρ 1⁻¹ v) = ψ v; rw [inv_one, map_one]; rfl
  map_mul' γ δ := by
    ext ψ v; show ψ (ρ (γ * δ)⁻¹ v) = ψ (ρ δ⁻¹ (ρ γ⁻¹ v)); rw [mul_inv_rev, map_mul]; rfl
theorem characterContragredientRep_apply (γ : Γ) (ψ : CharacterModule N) (v : N) : characterContragredientRep (m := m) ρ γ ψ v = ψ (ρ γ⁻¹ v) := rfl
theorem finRho_single (γ : Γ) (σ : Cos ι K) (v : N) :
    Top.finRho (Cos ι K) ρ γ (Finsupp.single σ v) = Finsupp.single (γ • σ) (ρ γ v) := by
  simp [Top.finRho]
variable {T' : Type} [CommRing T'] [Algebra (ZMod m) T'] (a' : (ArithmeticGroupCohomology.Level.triv (ZMod m) K).Act T')
def toAdd (ψ : CharacterModule N) : N →+ AddCircle (1 : ℚ) := ψ
def finsuppCharacterToFunction (ψ : ContragredientCharacterModule.chRep (Rep.of (Top.finRho (Cos ι K) ρ))) : ArithmeticGroupCohomology.Fn a' (CharacterModule N) :=
  ⟨fun g => (ψ : (Cos ι K →₀ N) →+ AddCircle (1 : ℚ)).comp (Finsupp.singleAddHom (cosMk ι K g)), fun k g => by
    refine Eq.trans ?_ (one_smul (ZMod m) _).symm
    have e : cosMk ι K (g * k.1) = cosMk ι K g :=
      (mk_eq_iff ι _ _).2 (by rw [mul_inv_rev, inv_mul_cancel_right]; exact K.inv_mem (show (k.1 : 𝒢) ∈ K from k.2))
    show (ψ : (Cos ι K →₀ N) →+ AddCircle (1 : ℚ)).comp (Finsupp.singleAddHom (cosMk ι K (g * k.1))) = _
    rw [e]⟩
theorem finsuppCharacterToFunction_apply (ψ : ContragredientCharacterModule.chRep (Rep.of (Top.finRho (Cos ι K) ρ))) (g : 𝒢) (v : N) :
    (finsuppCharacterToFunction ρ ι a' ψ).val g v = ψ (Finsupp.single (cosMk ι K g) v) := rfl
def finsuppCharacterToCoef : ContragredientCharacterModule.chRep (Rep.of (Top.finRho (Cos ι K) ρ)) →+ AutomorphicCohomology.coefficientModule a' (characterContragredientRep ρ) ι where
  toFun ψ := finsuppCharacterToFunction ρ ι a' ψ
  map_zero' := ArithmeticGroupCohomology.Fn.ext fun g => rfl
  map_add' _ _ := ArithmeticGroupCohomology.Fn.ext fun g => rfl
theorem finsuppCharacterToCoef_bijective : Function.Bijective (finsuppCharacterToCoef ρ ι a') := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun ψ h => ?_
    have h1 : ∀ σ v, ψ (Finsupp.single σ v) = 0 := fun σ v => by
      have e1 : ArithmeticGroupCohomology.Fn.val (a := a') (N := CharacterModule N) (finsuppCharacterToCoef ρ ι a' ψ) (cosOut ι σ) = 0 := by rw [h]; rfl
      have e2 := DFunLike.congr_fun e1 v
      rw [← cosMk_cosOut ι σ]; exact e2
    exact (Finsupp.addHom_ext (f := (ψ : (Cos ι K →₀ N) →+ AddCircle (1 : ℚ))) (g := 0) fun σ v => h1 σ v)
  · intro Φ
    refine ⟨(Finsupp.liftAddHom fun σ => toAdd (ArithmeticGroupCohomology.Fn.val (a := a') (N := CharacterModule N) Φ (cosOut ι σ)) : (Cos ι K →₀ N) →+ AddCircle (1 : ℚ)), ArithmeticGroupCohomology.Fn.ext (a := a') (N := CharacterModule N) fun g => ?_⟩
    ext v
    show Finsupp.liftAddHom (fun σ => toAdd (ArithmeticGroupCohomology.Fn.val (a := a') (N := CharacterModule N) Φ (cosOut ι σ))) (Finsupp.single (cosMk ι K g) v) = _
    rw [Finsupp.liftAddHom_apply_single, fn_val_cosOut_cosMk a' ι]
    rfl
theorem finsuppCharacterToCoef_equivariant (γ : Γ) (ψ : ContragredientCharacterModule.chRep (Rep.of (Top.finRho (Cos ι K) ρ))) :
    finsuppCharacterToCoef ρ ι a' ((ContragredientCharacterModule.chRep (Rep.of (Top.finRho (Cos ι K) ρ))).ρ γ ψ) = (AutomorphicCohomology.coefficientModule a' (characterContragredientRep (m := m) ρ) ι).ρ γ (finsuppCharacterToCoef ρ ι a' ψ) := by
  refine ArithmeticGroupCohomology.Fn.ext (a := a') (N := CharacterModule N) fun g => ?_
  ext v
  show ψ (Top.finRho (Cos ι K) ρ γ⁻¹ (Finsupp.single (cosMk ι K g) v)) =
    ψ (Finsupp.single (cosMk ι K ((ι γ)⁻¹ * g)) (ρ γ⁻¹ v))
  rw [finRho_single, smul_mk, map_inv]
end DualTorsionRepresentation
end IntegralDuality
open CategoryTheory
open ArithmeticGroupCohomology (funRep funRho)
open ArithmeticGroupCohomology.Top (Cos)
open scoped Classical
namespace IntegralDuality
namespace TorsionEvaluationKernel
open CosetRepresentativeEquiv (cosOut cosMk_cosOut exists_cosOut_cosMk_eq_mul smul_mk mk_eq_iff fn_val_cosOut_cosMk fn_inv)
open DualTorsionRepresentation (finsuppCharacterToCoef finsuppCharacterToFunction finsuppCharacterToFunction_apply characterContragredientRep)
variable {Λ Γ 𝒢 N : Type} [CommRing Λ] [Group Γ] [Group 𝒢] [AddCommGroup N] [Module Λ N] {K : Subgroup 𝒢}
  (ρ : Representation Λ Γ N) (ι : Γ →* 𝒢) {m : ℕ} [Module (ZMod m) (CharacterModule N)]
  {T' : Type} [CommRing T'] [Algebra (ZMod m) T'] (a' : (ArithmeticGroupCohomology.Level.triv (ZMod m) K).Act T') (c : 𝒢 → ℤ)
theorem zsmulTors {G : Type} [AddCommGroup G] {w : G} (hw : m • w = 0) {u u' : ℤ} (h : (u : ZMod m) = u') :
    u • w = u' • w := by
  obtain ⟨d, hd⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub u u' m).1 h
  have : (u' - u) • w = 0 := by rw [hd, mul_comm, mul_zsmul, natCast_zsmul, hw, zsmul_zero]
  rw [sub_zsmul] at this
  exact (sub_eq_zero.1 (by simpa [sub_eq_add_neg] using this)).symm
def characterEvalAt (v : N) : CharacterModule N →+ AddCircle (1 : ℚ) where
  toFun ψ := ψ v
  map_zero' := rfl
  map_add' _ _ := rfl
theorem torsSingle (hN : ∀ v : N, m • v = 0) (ψ : ContragredientCharacterModule.chRep (Rep.of (Top.finRho (Cos ι K) ρ)))
    (σ : Cos ι K) (v : N) : m • ψ (Finsupp.single σ v) = 0 := by
  rw [← map_nsmul, Finsupp.smul_single, hN, Finsupp.single_zero, map_zero]
theorem zsmulSingle (ψ : ContragredientCharacterModule.chRep (Rep.of (Top.finRho (Cos ι K) ρ))) (σ : Cos ι K) (v : N) (n : ℤ) :
    ψ (Finsupp.single σ (n • v)) = n • ψ (Finsupp.single σ v) := by
  rw [← Finsupp.smul_single, map_zsmul]
theorem finsuppCharacterToCoef_kerMap (hN : ∀ v : N, m • v = 0)
    (hc : ∀ x k, k ∈ K → (c (k * x) : ZMod m) = c x ∧ (c (x * k) : ZMod m) = c x)
    (hker : Top.IsKer ρ (BoundedKernelZsmul.cosetZsmulKernel K ι c)) (t' : T') (hA' : ∀ x, ArithmeticGroupCohomology.cosetCoef K (a'.op t') x = (c x⁻¹ : ZMod m))
    (ψ : ContragredientCharacterModule.chRep (Rep.of (Top.finRho (Cos ι K) ρ))) :
    finsuppCharacterToCoef ρ ι a' ((ContragredientCharacterModule.chMap (KernelMapFinsum.kerMapF ρ hker)).hom ψ) = t' • finsuppCharacterToCoef ρ ι a' ψ := by
  refine ArithmeticGroupCohomology.Fn.ext (a := a') (N := CharacterModule N) fun g => ?_
  rw [ArithmeticGroupCohomology.Fn.smul_val, CochainKillingCriterion.transl_fin K (a'.op t') _ (fun g k hk => fn_inv a' _ g k hk) g]
  refine AddMonoidHom.ext fun v => ?_
  change ψ (Finsupp.lsum ℕ (KernelMapFinsum.colMap ρ hker) (Finsupp.single (cosMk ι K g) v)) = characterEvalAt v (∑ᶠ τ : 𝒢 ⧸ K, _)
  rw [Finsupp.lsum_single]
  set f := KernelMapFinsum.colMap ρ hker (cosMk ι K g) v
  have hL : ψ f = ∑ᶠ τ : 𝒢 ⧸ K, ψ (Finsupp.single τ (f τ)) := by
    conv_lhs => rw [← Finsupp.sum_single f]
    rw [map_finsuppSum, Finsupp.sum]
    refine (finsum_eq_sum_of_support_subset _ fun τ h => ?_).symm
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro e; apply h; show ψ (Finsupp.single τ (f τ)) = 0; rw [e, Finsupp.single_zero, map_zero]
  have hR : characterEvalAt v (∑ᶠ τ : 𝒢 ⧸ K, ArithmeticGroupCohomology.cosetCoef K (a'.op t') (g⁻¹ * Quotient.out τ) •
      ArithmeticGroupCohomology.Fn.val (a := a') (N := CharacterModule N) (finsuppCharacterToCoef ρ ι a' ψ) (Quotient.out τ)) =
      ∑ᶠ τ : 𝒢 ⧸ K, characterEvalAt v (ArithmeticGroupCohomology.cosetCoef K (a'.op t') (g⁻¹ * Quotient.out τ) •
        ArithmeticGroupCohomology.Fn.val (a := a') (N := CharacterModule N) (finsuppCharacterToCoef ρ ι a' ψ) (Quotient.out τ)) := by
    let s := (a'.op t').coeff.support.image fun h => (QuotientGroup.mk (g * h) : 𝒢 ⧸ K)
    have hs : ∀ τ : 𝒢 ⧸ K, ArithmeticGroupCohomology.cosetCoef K (a'.op t') (g⁻¹ * Quotient.out τ) ≠ 0 → τ ∈ s := fun τ h => by
      obtain ⟨h', hh', e⟩ := BoundedKernelZsmul.cc_ne ι (a'.op t') g (cosOut ι τ) h
      exact Finset.mem_image.2 ⟨h', hh', e.trans (cosMk_cosOut ι τ)⟩
    rw [finsum_eq_sum_of_support_subset (s := s), finsum_eq_sum_of_support_subset (s := s), map_sum]
    · intro τ h; refine hs τ fun e => h ?_; simp only [e, zero_smul, map_zero]
    · intro τ h; refine hs τ fun e => h ?_; simp only [e, zero_smul]
  rw [hL, hR]
  refine finsum_congr fun τ => ?_
  have hw := torsSingle ρ ι hN ψ τ v
  obtain ⟨k, hk, ek⟩ := exists_cosOut_cosMk_eq_mul ι (K := K) g
  show ψ (Finsupp.single (τ : Cos ι K) (c ((cosOut ι τ)⁻¹ * cosOut ι (cosMk ι K g)) • v)) = _
  rw [hA']
  have e1 : ψ (Finsupp.single (τ : Cos ι K) (c ((cosOut ι τ)⁻¹ * cosOut ι (cosMk ι K g)) • v)) =
      c ((cosOut ι τ)⁻¹ * cosOut ι (cosMk ι K g)) • ψ (Finsupp.single (τ : Cos ι K) v) := by
    exact zsmulSingle ρ ι ψ τ v _
  have e2 : characterEvalAt v (((c (g⁻¹ * Quotient.out τ)⁻¹ : ℤ) : ZMod m) •
      ArithmeticGroupCohomology.Fn.val (a := a') (N := CharacterModule N) (finsuppCharacterToCoef ρ ι a' ψ) (Quotient.out τ)) =
      c (g⁻¹ * Quotient.out τ)⁻¹ • ψ (Finsupp.single (τ : Cos ι K) v) := by
    rw [Int.cast_smul_eq_zsmul (ZMod m), map_zsmul]
    congr 1
    exact congrArg (fun σ : Cos ι K => ψ (Finsupp.single σ v)) (cosMk_cosOut ι τ)
  rw [e1, e2]
  refine zsmulTors hw ?_
  rw [ek, show (g⁻¹ * Quotient.out τ)⁻¹ = (cosOut ι τ)⁻¹ * g by rw [mul_inv_rev, inv_inv]; rfl, ← mul_assoc,
    (hc _ k hk).2]
end TorsionEvaluationKernel
end IntegralDuality
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (funRep funRho)
open ArithmeticGroupCohomology.Top (Cos)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace MultiplicativelyClosedKillers
variable {Λ T Γ 𝒢 N Y : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup N]
  [Module Λ N] [MulAction Γ Y] {K : Subgroup 𝒢} (a : (ArithmeticGroupCohomology.Level.triv Λ K).Act T) (ρ : Representation Λ Γ N)
  (ι : Γ →* 𝒢) (𝒮 : InvariantDownwardFamily Γ Y) {m : ℕ} [Module (ZMod m) (CharacterModule N)] {T' : Type} [CommRing T']
  [Algebra (ZMod m) T'] (a' : (ArithmeticGroupCohomology.Level.triv (ZMod m) K).Act T') (r j : ℕ)
  (e : groupHomology (Rep.of (Top.finRho (Cos ι K) ρ)) r ≃ₗ[Λ] Hcs 𝒮 (funRep (Cos ι K) (Rep.of ρ)) j)
def Good (t : T) (F : Rep.of (Top.finRho (Cos ι K) ρ) ⟶ Rep.of (Top.finRho (Cos ι K) ρ)) (t' : T') : Prop :=
  (∀ (x : Hcs 𝒮 (AutomorphicCohomology.coefficientModule a ρ ι) j) h, CoefficientEquivalenceCochains.RelCl (𝒜 := InvariantDownwardFamily.all.fr) (ℬ := 𝒮.fr) (CosetRepresentativeEquiv.coefEquivCosetFunctions a ρ ι) x (e h) →
    CoefficientEquivalenceCochains.RelCl (𝒜 := InvariantDownwardFamily.all.fr) (ℬ := 𝒮.fr) (CosetRepresentativeEquiv.coefEquivCosetFunctions a ρ ι) (t • x)
      (e (groupHomology.map (MonoidHom.id Γ) F r h))) ∧
  ∀ ψ, DualTorsionRepresentation.finsuppCharacterToCoef ρ ι a' ((ContragredientCharacterModule.chMap F).hom ψ) = t' • DualTorsionRepresentation.finsuppCharacterToCoef ρ ι a' ψ
theorem good_one : Good a ρ ι 𝒮 a' r j e 1 (𝟙 _) 1 := by
  refine ⟨fun x h hx => ?_, fun ψ => ?_⟩
  · rw [one_smul, groupHomology.map_id]; exact hx
  · rw [one_smul]; rfl
theorem good_mul {t₁ t₂ : T} {F₁ F₂} {t₁' t₂' : T'} (h₁ : Good a ρ ι 𝒮 a' r j e t₁ F₁ t₁')
    (h₂ : Good a ρ ι 𝒮 a' r j e t₂ F₂ t₂') : Good a ρ ι 𝒮 a' r j e (t₁ * t₂) (F₂ ≫ F₁) (t₁' * t₂') := by
  refine ⟨fun x h hx => ?_, fun ψ => ?_⟩
  · rw [mul_smul, groupHomology.map_id_comp]
    exact h₁.1 _ _ (h₂.1 x h hx)
  · have e1 : (ContragredientCharacterModule.chMap (F₂ ≫ F₁)).hom ψ = (ContragredientCharacterModule.chMap F₂).hom ((ContragredientCharacterModule.chMap F₁).hom ψ) := rfl
    rw [e1, h₂.2, h₁.2, ← mul_smul, mul_comm]
theorem good_gen (hN : ∀ v : N, m • v = 0) {n : ℕ} (X : HoroballGeometricDatum (Cos ι K) 𝒮 n)
    (hX : ∀ h : 𝒢, ∃ c : ℝ, 0 < c ∧ ∀ ℓ g x, X.ht ℓ (cosMk ι K (g * h)) x ≤ c * X.ht ℓ (cosMk ι K g) x)
    (he : ∀ φ F G, Top.IsKer ρ φ → X.Bd φ → Top.IsFinsuppKernelMap φ F → Top.IsFunctionKernelMap φ G → ∀ x,
      e (groupHomology.map (MonoidHom.id Γ) F r x) = (Mor.ofLe (fun _ h => h) fun _ _ h => h).fr.map G j (e x))
    (t : T) (t' : T') (c : 𝒢 → ℤ) (hA : ∀ g, ArithmeticGroupCohomology.cosetCoef K (a.op t) g = (c g : Λ))
    (hA' : ∀ g, ArithmeticGroupCohomology.cosetCoef K (a'.op t') g = (c g⁻¹ : ZMod m)) : ∃ F, Good a ρ ι 𝒮 a' r j e t F t' := by
  have hc : ∀ x k, k ∈ K → (c (k * x) : ZMod m) = c x ∧ (c (x * k) : ZMod m) = c x := by
    intro x k hk
    constructor
    · have h1 := hA' (k * x)⁻¹
      rw [inv_inv] at h1
      rw [← h1, mul_inv_rev, CochainKillingCriterion.cosetCoef_mul_right K _ _ _ (K.inv_mem hk), hA', inv_inv]
    · have h1 := hA' (x * k)⁻¹
      rw [inv_inv] at h1
      rw [← h1, mul_inv_rev, CochainKillingCriterion.cosetCoef_mul_left K _ (a'.mem t') _ _ (K.inv_mem hk), hA', inv_inv]
  have hker := BoundedKernelZsmul.isKer ρ ι c hN hc (a.op t) hA (a'.op t') hA'
  refine ⟨KernelMapFinsum.kerMapF ρ hker, fun x h hx => ?_, fun ψ => TorsionEvaluationKernel.finsuppCharacterToCoef_kerMap ρ ι a' c hN hc hker t' hA' ψ⟩
  rw [he _ _ _ hker (BoundedKernelZsmul.bdKer ι c X hX (a.op t) hA) (KernelMapFinsum.kerMapF_ker ρ hker) (KernelMapFinsum.kerMapG_ker ρ hker)]
  refine CoefficientEquivalenceCochains.relCl_smul_map _ t (KernelMapFinsum.kerMapG ρ hker) (fun v => funext fun σ => ?_) hx
  show _ = ∑ᶠ τ, BoundedKernelZsmul.cosetZsmulKernel K ι c σ τ ((CosetRepresentativeEquiv.coefEquivCosetFunctions a ρ ι).toEq v τ)
  rw [CosetRepresentativeEquiv.coefEquivCosetFunctions_smul]
  refine finsum_congr fun τ => ?_
  rw [hA, BoundedKernelZsmul.cosetZsmulKernel_apply, Int.cast_smul_eq_zsmul]
end MultiplicativelyClosedKillers
end IntegralDuality
open CategoryTheory
open ArithmeticGroupCohomology (funRep funRho)
open ArithmeticGroupCohomology.Top (Cos)
open scoped Classical
namespace IntegralDuality
namespace KillsCompactSupport
open MultiplicativelyClosedKillers (Good good_one good_mul)
variable {Λ T Γ 𝒢 N Y : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup N]
  [Module Λ N] [MulAction Γ Y] {K : Subgroup 𝒢} (a : (ArithmeticGroupCohomology.Level.triv Λ K).Act T) (ρ : Representation Λ Γ N)
  (ι : Γ →* 𝒢) (𝒮 : InvariantDownwardFamily Γ Y) {m : ℕ} [Module (ZMod m) (CharacterModule N)] {T' : Type} [CommRing T']
  [Algebra (ZMod m) T'] (a' : (ArithmeticGroupCohomology.Level.triv (ZMod m) K).Act T') (r j : ℕ)
  (e : groupHomology (Rep.of (Top.finRho (Cos ι K) ρ)) r ≃ₗ[Λ] Hcs 𝒮 (funRep (Cos ι K) (Rep.of ρ)) j)
theorem kills_cs (G : Set T) (G' : Set T') (q : ℕ) (hr : r ≤ q)
    (hgen : ∀ t ∈ G, ∃ F, ∃ t' ∈ G', Good a ρ ι 𝒮 a' r j e t F t') (hK : UniversalCoefficientKilling)
    (hkill : Kills (Ideal.span G' ^ (r + 1)) (AutomorphicCohomology.coefficientCohomology a' (DualTorsionRepresentation.characterContragredientRep (m := m) ρ) ι r)) :
    Kills (Ideal.span G ^ (q + 1)) (Hcs 𝒮 (AutomorphicCohomology.coefficientModule a ρ ι) j) := by
  let P : ℕ → Set T := fun i => {t | ∃ F, ∃ t' ∈ Ideal.span G' ^ i, Good a ρ ι 𝒮 a' r j e t F t'}
  have hP : ∀ i, Ideal.span G ^ i ≤ Ideal.span (P i) := by
    intro i
    induction i with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
      exact Ideal.subset_span ⟨𝟙 _, 1, by rw [pow_zero, Ideal.one_eq_top]; trivial, good_one a ρ ι 𝒮 a' r j e⟩
    | succ i ih =>
      rw [pow_succ']
      refine (Ideal.mul_mono_right ih).trans ?_
      rw [Ideal.span_mul_span']
      refine Ideal.span_mono ?_
      rintro _ ⟨g, hg, t, ⟨F₂, t₂', ht₂', h₂⟩, rfl⟩
      obtain ⟨F₁, t₁', ht₁', h₁⟩ := hgen g hg
      exact ⟨F₂ ≫ F₁, t₁' * t₂', by rw [pow_succ']; exact Ideal.mul_mem_mul (Ideal.subset_span ht₁') ht₂',
        good_mul a ρ ι 𝒮 a' r j e h₁ h₂⟩
  have hkillP : ∀ p ∈ P (q + 1), ∀ x : Hcs 𝒮 (AutomorphicCohomology.coefficientModule a ρ ι) j, p • x = 0 := by
    rintro p ⟨F, t', ht', hg⟩ x
    have h1 : t' ∈ Ideal.span G' ^ (r + 1) := Ideal.pow_le_pow_right (by omega) ht'
    have h2 := (CochainKillingCriterion.kills_iff _ r t').1 (hkill t' h1)
    have h3 := CochainKillingCriterion.killsCohomologyOnCochains_of_bijective (CochainKillingCriterion.repAddMonoidHom (ContragredientCharacterModule.chRep (Rep.of (Top.finRho (Cos ι K) ρ))).ρ)
      (CochainKillingCriterion.repAddMonoidHom (AutomorphicCohomology.coefficientModule a' (DualTorsionRepresentation.characterContragredientRep (m := m) ρ) ι).ρ) (ContragredientCharacterModule.chMap F).hom (fun v => t' • v)
      (DualTorsionRepresentation.finsuppCharacterToCoef ρ ι a') (DualTorsionRepresentation.finsuppCharacterToCoef_bijective ρ ι a') (fun γ v => DualTorsionRepresentation.finsuppCharacterToCoef_equivariant ρ ι a' γ v) hg.2 r h2
    have h4 := CochainKillingCriterion.map_eq_zero_of_killsCohomologyOnCochains _ (ContragredientCharacterModule.chMap F) r h3
    have h5 := ((hK Λ Γ (Rep.of (Top.finRho (Cos ι K) ρ)) F r).1).2 h4
    obtain ⟨y, hy⟩ := CoefficientEquivalenceCochains.exists_relCl (CosetRepresentativeEquiv.coefEquivCosetFunctions a ρ ι) x
    have hy' : CoefficientEquivalenceCochains.RelCl (𝒜 := InvariantDownwardFamily.all.fr) (ℬ := 𝒮.fr) (CosetRepresentativeEquiv.coefEquivCosetFunctions a ρ ι) x (e (e.symm y)) := by
      rw [LinearEquiv.apply_symm_apply]; exact hy
    have h6 := hg.1 x _ hy'
    have h7 : groupHomology.map (A := Rep.of (Top.finRho (Cos ι K) ρ)) (B := Rep.of (Top.finRho (Cos ι K) ρ))
        (MonoidHom.id Γ) F r (e.symm y) = 0 := by rw [h5]; rfl
    rw [h7, map_zero] at h6
    exact CoefficientEquivalenceCochains.eq_zero_of_relCl_zero _ h6
  intro t ht x
  exact Submodule.span_induction (p := fun t _ => t • x = 0) (fun p hp => hkillP p hp x) (zero_smul _ _)
    (fun u w _ _ hu hw => by rw [add_smul, hu, hw, add_zero])
    (fun c w _ hw => by rw [smul_eq_mul, mul_smul, hw, smul_zero]) (hP (q + 1) ht)
end KillsCompactSupport
end IntegralDuality
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology.Top (Cos)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
theorem vanC_of_duality_of_universalCoefficientKilling (hD : Top.Dual) (hU : UniversalCoefficientDuality) (hK : UniversalCoefficientKilling) (hV : TorsionCoefficientVanishing₂) : CompactSupportVanishingAboveMiddle := by
  intro Λ T Γ 𝒢 N Y _ _ _ _ _ _ _ _ K a ρ ι 𝒮 n p k q Γ'' T' _ _ a' G I' hG hΓn hΓf hρ hp hN hS hI j hj
  obtain ⟨X, hX⟩ := hG
  let _ : Module (ZMod (p ^ k)) (CharacterModule N) := AddCommGroup.zmodModule (n := p ^ k)
    (fun ψ : CharacterModule N => by ext v; show (p ^ k) • ψ v = 0; rw [← map_nsmul, hN, map_zero])
  let G' : Set T' := {t' | t' ∈ I' ∧ ∃ c : 𝒢 → ℤ, ∀ g, ArithmeticGroupCohomology.cosetCoef K (a'.op t') g = ((c g : ℤ) : ZMod (p ^ k))}
  have hVk := hV (ZMod (p ^ k)) T' Γ 𝒢 (CharacterModule N) K a' (DualTorsionRepresentation.characterContragredientRep ρ) ι p k q Γ'' T' a' G' I' hΓn hΓf
    (fun γ hγ v => by
      ext w
      show v (ρ γ⁻¹ w) = v w
      rw [hρ _ (Γ''.inv_mem hγ)]) hp
    (DualTorsionRepresentation.dual_tors hN)
    (fun t' ht' => by
      obtain ⟨hI', c, hc⟩ := ht'
      exact ⟨t', hI', c, fun g => ⟨hc g, by simp only [Bool.false_eq_true, if_false]; exact hc g⟩⟩) hI
  by_cases hjn : j ≤ n
  · have hDj := (hD Γ Y (Cos ι K) Λ N 𝒮 n X ρ (n - j)).2 (by omega)
    rw [show n - (n - j) = j by omega] at hDj
    obtain ⟨e, he⟩ := hDj
    refine KillsCompactSupport.kills_cs a ρ ι 𝒮 a' (n - j) j e G G' q (by omega) (fun t ht => ?_) hK (hVk (n - j) (by omega))
    obtain ⟨t', ht', c, hc⟩ := hS t ht
    have hA' : ∀ g, ArithmeticGroupCohomology.cosetCoef K (a'.op t') g = ((c g⁻¹ : ℤ) : ZMod (p ^ k)) := fun g => by
      simpa only [if_true] using (hc g).2
    obtain ⟨F, hF⟩ := MultiplicativelyClosedKillers.good_gen a ρ ι 𝒮 a' (n - j) j e hN X hX he t t' c (fun g => (hc g).1) hA'
    exact ⟨F, t', ⟨ht', fun g => c g⁻¹, hA'⟩, hF⟩
  · have hsub := ((hD Γ Y (Cos ι K) Λ N 𝒮 n X ρ j).1 (by omega)).2
    intro t _ x
    obtain ⟨y, hy⟩ := CoefficientEquivalenceCochains.exists_relCl (CosetRepresentativeEquiv.coefEquivCosetFunctions a ρ ι) x
    rw [Subsingleton.elim y 0] at hy
    rw [CoefficientEquivalenceCochains.eq_zero_of_relCl_zero _ hy, smul_zero]
end IntegralDuality
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (funRep funRho)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace EvaluationBidualCardinality
theorem card_hom_le (A : Type) [AddCommGroup A] [Finite A] (m : ℕ) [NeZero m] :
    Nat.card (A →+ ZMod m) ≤ Nat.card A := by
  have := Fintype.ofFinite A
  have hf : Function.Injective fun φ : A →+ ZMod m => (ZMod.stdAddChar (N := m)).compAddMonoidHom φ := by
    intro φ ψ h; ext a
    exact ZMod.injective_stdAddChar (DFunLike.congr_fun h a)
  calc Nat.card (A →+ ZMod m) ≤ Nat.card (AddChar A ℂ) := Nat.card_le_card_of_injective _ hf
    _ = Nat.card A := by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AddChar.card_eq]
section dd
variable {N N' : Type} [AddCommGroup N] [AddCommGroup N'] {m : ℕ} [NeZero m] (B : N →+ N' →+ ZMod m)
theorem ev_inj (hN : ∀ v : N, m • v = 0) (hB : Function.Surjective fun w : N' => B.flip w) :
    Function.Injective B := by
  let _ : Module (ZMod m) N := AddCommGroup.zmodModule hN
  refine (injective_iff_map_eq_zero _).2 fun v hv => by_contra fun h => ?_
  obtain ⟨χ, hχ⟩ := DualEmbeddingDimensionShift.exists_dual_zmod_apply_ne_zero m v h
  obtain ⟨w, hw⟩ := hB χ.toAddMonoidHom
  apply hχ
  have := DFunLike.congr_fun hw v
  rw [← LinearMap.toAddMonoidHom_coe, ← this]
  show B v w = 0
  rw [hv]; rfl
theorem ev_bij [Finite N] (hN : ∀ v : N, m • v = 0) (hB : Function.Bijective fun w : N' => B.flip w) :
    Function.Bijective B := by
  have : Finite (N →+ ZMod m) := Finite.of_injective _ DFunLike.coe_injective
  have : Finite N' := Finite.of_injective _ hB.1
  have : Finite (N' →+ ZMod m) := Finite.of_injective _ DFunLike.coe_injective
  have h1 := ev_inj B hN hB.2
  have c1 : Nat.card N' = Nat.card (N →+ ZMod m) := Nat.card_eq_of_bijective _ hB
  have c2 := card_hom_le N m
  have c3 := card_hom_le N' m
  have c4 : Nat.card N ≤ Nat.card (N' →+ ZMod m) := Nat.card_le_card_of_injective _ h1
  exact h1.bijective_of_nat_card_le (by omega)
end dd
section eq
variable {Λ Γ N N' S : Type} [CommRing Λ] [Group Γ] [MulAction Γ S] [AddCommGroup N] [Module Λ N] [AddCommGroup N']
  {m : ℕ} [NeZero m] [Module (ZMod m) N'] (B : N →+ N' →+ ZMod m) (ρ : Representation Λ Γ N)
  (ρ' : Representation (ZMod m) Γ N')
def pairingToZModDual : N →+ Module.Dual (ZMod m) N' where
  toFun v := (B v).toZModLinearMap m
  map_zero' := by ext w; simp
  map_add' v v' := by ext w; simp
theorem pairingToZModDual_apply (v : N) (w : N') : pairingToZModDual B v w = B v w := rfl
theorem pairingToZModDual_bijective [Finite N] (hN : ∀ v : N, m • v = 0) (hB : Function.Bijective fun w : N' => B.flip w) :
    Function.Bijective (pairingToZModDual B) := by
  have h := ev_bij B hN hB
  constructor
  · intro v v' e; apply h.1; ext w; exact LinearMap.congr_fun e w
  · intro φ
    obtain ⟨v, hv⟩ := h.2 φ.toAddMonoidHom
    exact ⟨v, by ext w; exact DFunLike.congr_fun hv w⟩
theorem pairingToZModDual_equivariant (hB : ∀ γ v w, B (ρ γ v) (ρ' γ w) = B v w) (γ : Γ) (v : N) :
    pairingToZModDual B (ρ γ v) = (dualRep (Rep.of ρ')).ρ γ (pairingToZModDual B v) := by
  ext w
  show B (ρ γ v) w = (Representation.dual ρ' γ (pairingToZModDual B v)) w
  rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply, pairingToZModDual_apply,
    ← hB γ v (ρ' γ⁻¹ w), ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
def funRepDualEquiv [Finite N] (hN : ∀ v : N, m • v = 0) (hbij : Function.Bijective fun w : N' => B.flip w)
    (hB : ∀ γ v w, B (ρ γ v) (ρ' γ w) = B v w) :
    CoefficientEquivalenceCochains.CoefEqv (funRep S (Rep.of ρ)) (funRep S (dualRep (Rep.of ρ'))) where
  toEq := AddEquiv.piCongrRight fun _ => AddEquiv.ofBijective (pairingToZModDual B) (pairingToZModDual_bijective B hN hbij)
  comm γ f := funext fun σ => pairingToZModDual_equivariant B ρ ρ' hB γ _
theorem funRepDualEquiv_apply [Finite N] (hN : ∀ v : N, m • v = 0) (hbij : Function.Bijective fun w : N' => B.flip w)
    (hB : ∀ γ v w, B (ρ γ v) (ρ' γ w) = B v w) (f : S → N) (σ : S) (w : N') :
    (funRepDualEquiv (S := S) B ρ ρ' hN hbij hB).toEq f σ w = B (f σ) w := rfl
end eq
def cTrans {Γ T Λ Λ' : Type} [Group Γ] [CommRing T] [CommRing Λ] [CommRing Λ'] {M : Rep.{0} T Γ} {M' : Rep.{0} Λ Γ}
    {M'' : Rep.{0} Λ' Γ} (E : CoefficientEquivalenceCochains.CoefEqv M M') (E' : CoefficientEquivalenceCochains.CoefEqv M' M'') : CoefficientEquivalenceCochains.CoefEqv M M'' :=
  ⟨E.toEq.trans E'.toEq, fun γ v => by simp only [AddEquiv.trans_apply]; rw [E.comm, E'.comm]⟩
end EvaluationBidualCardinality
end IntegralDuality
namespace IntegralDuality
namespace EvaluationBidualCardinality
section gen
variable {Γ Y T : Type} [Group Γ] [MulAction Γ Y] [CommRing T] {𝒜 ℬ : InvariantDownwardFamily Γ Y} {M : Rep.{0} T Γ}
def cochainCastDegree {a b : ℕ} (e : a = b) (f : coch 𝒜 ℬ M a) : coch 𝒜 ℬ M b := by subst e; exact f
theorem cochainCastDegree_val {a b : ℕ} (e : a = b) (f : coch 𝒜 ℬ M a) (y : Fin (b + 1) → Y) :
    (cochainCastDegree e f).1 y = f.1 (fun i => y (Fin.cast (by omega) i)) := by subst e; rfl
theorem d_cls {a : ℕ} (K : coch 𝒜 ℬ M a) : IsCls (dCo 𝒜 ℬ M a K) 0 := by
  obtain ⟨x, hx⟩ := (CocycleClassesInCohomology.cyc_cls _).1 (dCo_dCo 𝒜 ℬ M a K)
  have := (CocycleClassesInCohomology.cls_eq_iff hx CocycleClassesInCohomology.cls_zero).2 (by rw [sub_zero]; exact ⟨K, rfl⟩)
  rwa [this] at hx
theorem isCls_cochainCastDegree_dCo_zero {a b : ℕ} (e : a + 1 = b) (K : coch 𝒜 ℬ M a) : IsCls (cochainCastDegree e (dCo 𝒜 ℬ M a K)) 0 := by
  subst e; exact d_cls K
theorem eq_zero_or_exists_dCo_of_mem_bdy {d : ℕ} {f : coch 𝒜 ℬ M d} (h : f ∈ boundary₂ 𝒜 ℬ M d) :
    f = 0 ∨ ∃ (b : ℕ) (e : b + 1 = d) (w : coch 𝒜 ℬ M b),
      ∀ y, f.1 y = (dCo 𝒜 ℬ M b w).1 (fun i => y (Fin.cast (by omega) i)) := by
  cases d with
  | zero => exact Or.inl ((Submodule.mem_bot T).1 h)
  | succ b =>
    obtain ⟨w, hw⟩ := h
    exact Or.inr ⟨b, rfl, w, fun y => by rw [← hw]; rfl⟩
theorem cocyc {n : ℕ} {f : coch 𝒜 ℬ M n} {x : Hy 𝒜 ℬ M n} (h : IsCls f x) : dCo 𝒜 ℬ M n f = 0 :=
  (CocycleClassesInCohomology.cyc_cls f).2 ⟨x, h⟩
theorem altS_cast {Z V : Type} [AddCommGroup V] {a b : ℕ} (e : a = b) (Φ : (Fin a → Z) → V) (u : Fin (b + 1) → Z) :
    alternatingFaceSum b (fun y => Φ (fun i => y (Fin.cast e i))) u = alternatingFaceSum a Φ (fun i => u (Fin.cast (by omega) i)) := by
  subst e; rfl
end gen
section wide
variable {Γ Y T Λ : Type} [Group Γ] [MulAction Γ Y] [CommRing T] [CommRing Λ] {ℬ : InvariantDownwardFamily Γ Y} {M : Rep.{0} T Γ}
def widen {n : ℕ} (f : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr ℬ.fr M n) : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y).fr M n :=
  ⟨f.1, f.2.1, fun y h => h.elim (fun h' => (h' trivial).elim) fun h' => h'.elim⟩
theorem widen_val {n : ℕ} (f : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr ℬ.fr M n) : (widen f).1 = f.1 := rfl
theorem widen_cls {n : ℕ} {f : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr ℬ.fr M n} {x : Hcs ℬ M n} (h : IsCls f x) :
    IsCls (widen f) (relMap (𝒜 := InvariantDownwardFamily.all) (ℬ := ℬ) (𝒜' := InvariantDownwardFamily.all) (ℬ' := InvariantDownwardFamily.emp) (fun _ a => a)
      (fun _ _ a => False.elim a) M n x) := by
  refine CocycleClassesInCohomology.cls_congr (CocycleClassesInCohomology.pull_cls _ _ h) (Subtype.ext (funext fun y => ?_))
  exact (if_pos trivial).trans rfl
theorem cochT_mem_bdy {𝒜 ℬ : InvariantDownwardFamily Γ Y} {M' : Rep.{0} Λ Γ} (E : CoefficientEquivalenceCochains.CoefEqv M M') (n : ℕ) (f : coch 𝒜 ℬ M n)
    (h : f ∈ boundary₂ 𝒜 ℬ M n) : CoefficientEquivalenceCochains.cochainTransport 𝒜 ℬ E n f ∈ boundary₂ 𝒜 ℬ M' n :=
  CoefficientEquivalenceCochains.mem_bdy_of_cochT_mem_bdy E.symm n _ (by rw [CoefficientEquivalenceCochains.cochainTransport_symm_apply]; exact h)
end wide
section lift
variable {Γ Y S T : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S] [CommRing T] {𝒜 ℬ : InvariantDownwardFamily Γ Y} {A : Rep.{0} T Γ}
def cochainLiftSnd {n : ℕ} (f : coch 𝒜 ℬ (funRep S A) n) : coch 𝒜 ℬ (funRep (S × S) A) n :=
  ⟨fun y p => f.1 y p.2, fun γ y => funext fun p => by
      show f.1 (γ • y) p.2 = A.ρ γ (f.1 y (γ⁻¹ • p).2)
      rw [f.2.1]; rfl,
   fun y h => funext fun p => by show f.1 y p.2 = 0; rw [f.2.2 y h]; rfl⟩
def cochainLiftFst {n : ℕ} (f : coch 𝒜 ℬ (funRep S A) n) : coch 𝒜 ℬ (funRep (S × S) A) n :=
  ⟨fun y p => f.1 y p.1, fun γ y => funext fun p => by
      show f.1 (γ • y) p.1 = A.ρ γ (f.1 y (γ⁻¹ • p).1)
      rw [f.2.1]; rfl,
   fun y h => funext fun p => by show f.1 y p.1 = 0; rw [f.2.2 y h]; rfl⟩
theorem dCo_cochainLiftSnd_eq_zero {n : ℕ} (f : coch 𝒜 ℬ (funRep S A) n) (h : dCo 𝒜 ℬ _ n f = 0) : dCo 𝒜 ℬ _ n (cochainLiftSnd f) = 0 :=
  Subtype.ext (funext fun y => funext fun p => by
    have := congrFun (congrArg Subtype.val h) y
    rw [dCo_val] at this ⊢
    split_ifs with hy
    · rw [if_pos hy] at this
      have h2 := congrFun this p.2
      simp only [alternatingFaceSum, Finset.sum_apply, Pi.smul_apply] at h2 ⊢
      exact h2
    · rfl)
theorem dCo_cochainLiftFst_eq_zero {n : ℕ} (f : coch 𝒜 ℬ (funRep S A) n) (h : dCo 𝒜 ℬ _ n f = 0) : dCo 𝒜 ℬ _ n (cochainLiftFst f) = 0 :=
  Subtype.ext (funext fun y => funext fun p => by
    have := congrFun (congrArg Subtype.val h) y
    rw [dCo_val] at this ⊢
    split_ifs with hy
    · rw [if_pos hy] at this
      have h2 := congrFun this p.1
      simp only [alternatingFaceSum, Finset.sum_apply, Pi.smul_apply] at h2 ⊢
      exact h2
    · rfl)
end lift
section ev
variable {Γ : Type} [Group Γ] {p k : ℕ} (A : Rep.{0} (ZMod (p ^ k)) Γ)
def dualEvaluationPairing : (dualRep A).V →ₗ[ZMod (p ^ k)] A.V →ₗ[ZMod (p ^ k)] (trivialZModPowRep Γ p k).V := LinearMap.id
theorem dualEvaluationPairing_apply (φ : (dualRep A).V) (v : A.V) : dualEvaluationPairing A φ v = φ v := rfl
theorem dualEvaluationPairing_invariant (γ : Γ) (φ : (dualRep A).V) (v : A.V) :
    dualEvaluationPairing A ((dualRep A).ρ γ φ) (A.ρ γ v) = (trivialZModPowRep Γ p k).ρ γ (dualEvaluationPairing A φ v) := by
  show (Representation.dual A.ρ γ φ) (A.ρ γ v) = φ v
  rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul,
    inv_mul_cancel, map_one, Module.End.one_apply]
end ev
end EvaluationBidualCardinality
end IntegralDuality
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (funRep funRho)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace CupProductPairingVanishing
open EvaluationBidualCardinality
section leib
variable {Γ Y S : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S] {p k : ℕ} (A : Rep.{0} (ZMod (p ^ k)) Γ)
theorem cupF_leibniz_of_right_cocycle (hC : CupLaw) {a b : ℕ} {ℬ ℬ' : InvariantDownwardFamily Γ Y} (f : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr ℬ.fr (funRep S (dualRep A)) a)
    (g : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr ℬ'.fr (funRep S A) b) (hg : dCo _ _ _ b g = 0) (y : Fin (a + b + 2) → Γ × Y) (σ : S) :
    tupleCupProduct (S := S) (fun u v => dualEvaluationPairing A u v) (a := a + 1) (dCo _ _ _ a f).1 g.1 (fun i => y (Fin.cast (by omega) i)) σ =
      alternatingFaceSum (a + b + 1) (tupleCupProduct (fun u v => dualEvaluationPairing A u v) f.1 g.1) y σ := by
  rw [((hC Γ Y S (ZMod (p ^ k)) (dualRep A) A (trivialZModPowRep Γ p k) (dualEvaluationPairing A) ℬ ℬ' ℬ a b (dualEvaluationPairing_invariant A) (Or.inl fun _ h => h)) f g).2 y σ, hg]
  simp [tupleCupProduct]
theorem cupF_leibniz_of_left_cocycle (hC : CupLaw) {a b : ℕ} {ℬ ℬ' : InvariantDownwardFamily Γ Y} (f : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr ℬ.fr (funRep S (dualRep A)) a)
    (g : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr ℬ'.fr (funRep S A) b) (hf : dCo _ _ _ a f = 0) (y : Fin (a + b + 2) → Γ × Y) (σ : S) :
    tupleCupProduct (S := S) (fun u v => dualEvaluationPairing A u v) (b := b + 1) f.1 (dCo _ _ _ b g).1 (fun i => y (Fin.cast (by omega) i)) σ =
      (-1 : ZMod (p ^ k)) ^ a • alternatingFaceSum (a + b + 1) (tupleCupProduct (fun u v => dualEvaluationPairing A u v) f.1 g.1) y σ := by
  rw [((hC Γ Y S (ZMod (p ^ k)) (dualRep A) A (trivialZModPowRep Γ p k) (dualEvaluationPairing A) ℬ ℬ' ℬ a b (dualEvaluationPairing_invariant A) (Or.inl fun _ h => h)) f g).2 y σ, hf]
  simp only [tupleCupProduct, Submodule.coe_zero, Pi.zero_apply, map_zero, LinearMap.zero_apply, zero_add, smul_smul, ← pow_add,
    ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
theorem leibniz_altS_cupF_eq_zero_of_cocycles (hC : CupLaw) {a b : ℕ} {ℬ ℬ' : InvariantDownwardFamily Γ Y} (f : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr ℬ.fr (funRep S (dualRep A)) a)
    (g : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr ℬ'.fr (funRep S A) b) (hf : dCo _ _ _ a f = 0) (hg : dCo _ _ _ b g = 0)
    (y : Fin (a + b + 2) → Γ × Y) (σ : S) : alternatingFaceSum (a + b + 1) (tupleCupProduct (fun u v => dualEvaluationPairing A u v) f.1 g.1) y σ = 0 := by
  rw [((hC Γ Y S (ZMod (p ^ k)) (dualRep A) A (trivialZModPowRep Γ p k) (dualEvaluationPairing A) ℬ ℬ' ℬ a b (dualEvaluationPairing_invariant A) (Or.inl fun _ h => h)) f g).2 y σ, hf, hg]
  simp [tupleCupProduct]
theorem cup_mem (hC : CupLaw) {a b : ℕ} {ℬ ℬ' ℬ'' : InvariantDownwardFamily Γ Y} (hB : (∀ B, ℬ''.mem B → ℬ.mem B) ∨ (∀ B, ℬ''.mem B → ℬ'.mem B))
    (f : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr ℬ.fr (funRep S (dualRep A)) a) (g : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr ℬ'.fr (funRep S A) b) :
    tupleCupProduct (fun u v => dualEvaluationPairing A u v) f.1 g.1 ∈ coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr ℬ''.fr (funRep S (trivialZModPowRep Γ p k)) (a + b) :=
  ((hC Γ Y S (ZMod (p ^ k)) (dualRep A) A (trivialZModPowRep Γ p k) (dualEvaluationPairing A) ℬ ℬ' ℬ'' a b (dualEvaluationPairing_invariant A) hB) f g).1
end leib
section chase
variable {Γ Y S : Type} [Group Γ] [MulAction Γ Y] [MulAction Γ S] {p k : ℕ} (A : Rep.{0} (ZMod (p ^ k)) Γ)
theorem dCo_all {T : Type} [CommRing T] {ℬ : InvariantDownwardFamily Γ Y} {M : Rep.{0} T Γ} {a : ℕ} (f : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr ℬ.fr M a) (y) :
    (dCo _ _ M a f).1 y = alternatingFaceSum (a + 1) f.1 y := if_pos trivial
theorem cup_inv {a b : ℕ} {ℬ ℬ' : InvariantDownwardFamily Γ Y} (f : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr ℬ.fr (funRep S (dualRep A)) a)
    (g : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr ℬ'.fr (funRep S A) b) (γ : Γ) (y : Fin (a + b + 1) → Γ × Y) (s : S) :
    tupleCupProduct (fun u v => dualEvaluationPairing A u v) f.1 g.1 (γ • y) (γ • s) = tupleCupProduct (fun u v => dualEvaluationPairing A u v) f.1 g.1 y s := by
  show dualEvaluationPairing A (f.1 (γ • fun (i : Fin (a + 1)) => y ⟨i, by omega⟩) (γ • s))
      (g.1 (γ • fun (i : Fin (b + 1)) => y ⟨a + i, by omega⟩) (γ • s)) =
    dualEvaluationPairing A (f.1 (fun (i : Fin (a + 1)) => y ⟨i, by omega⟩) s) (g.1 (fun (i : Fin (b + 1)) => y ⟨a + i, by omega⟩) s)
  rw [f.2.1, g.2.1]
  show dualEvaluationPairing A ((dualRep A).ρ γ (f.1 _ (γ⁻¹ • γ • s))) (A.ρ γ (g.1 _ (γ⁻¹ • γ • s))) = _
  rw [inv_smul_smul, dualEvaluationPairing_invariant]; rfl
theorem cup_van {a b : ℕ} {ℬ ℬ' : InvariantDownwardFamily Γ Y} (f : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr ℬ.fr (funRep S (dualRep A)) a)
    (g : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr ℬ'.fr (funRep S A) b) (y : Fin (a + b + 1) → Γ × Y) (h : ℬ.fr.mem (Set.range y)) (s : S) :
    tupleCupProduct (fun u v => dualEvaluationPairing A u v) f.1 g.1 y s = 0 := by
  show dualEvaluationPairing A (f.1 (fun (i : Fin (a + 1)) => y ⟨i, by omega⟩) s) _ = 0
  rw [f.2.2 _ (Or.inr (ℬ.fr.face y (fun i : Fin (a + 1) => (⟨i, by omega⟩ : Fin (a + b + 1))) h))]
  show dualEvaluationPairing A 0 _ = 0
  rw [map_zero, LinearMap.zero_apply]
variable {𝒮 : InvariantDownwardFamily Γ Y} {n : ℕ}
theorem aux_f (hC : CupLaw) {q : ℕ} (e1 : q + (n - q) = n) (f : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y).fr (funRep S (dualRep A)) q)
    (tF : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr 𝒮.fr (funRep S (dualRep A)) q) (g : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr 𝒮.fr (funRep S A) (n - q))
    (hg0 : dCo _ _ _ _ g = 0) (hb : f - widen tF ∈ boundary₂ _ _ _ q) (h : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr 𝒮.fr (funRep S (trivialZModPowRep Γ p k)) n)
    {x : Hcs 𝒮 (funRep S (trivialZModPowRep Γ p k)) n} (hh : IsCls h x)
    (cupProductCompat : ∀ u σ, h.1 u σ = tupleCupProduct (S := S) (fun (φ : Module.Dual (ZMod (p ^ k)) A.V) v => φ v) f.1 g.1
      (fun i => u (Fin.cast (by omega) i)) σ) :
    IsCls (cochainCastDegree e1 ⟨_, cup_mem A hC (Or.inr fun _ h => h) tF g⟩) x := by
  rcases eq_zero_or_exists_dCo_of_mem_bdy hb with h0 | ⟨q', eq', E, hE⟩
  · have hf : f = widen tF := sub_eq_zero.1 h0
    refine CocycleClassesInCohomology.cls_congr hh (Subtype.ext (funext fun u => funext fun σ => ?_))
    rw [cupProductCompat, cochainCastDegree_val, hf]; rfl
  · subst eq'
    have key : ∀ y, f.1 y = tF.1 y + (dCo _ _ _ q' E).1 (fun i => y (Fin.cast (by omega) i)) := fun y => by
      rw [← hE y, Submodule.coe_sub, Pi.sub_apply, widen_val, add_sub_cancel]
    have e2 : q' + (n - (q' + 1)) + 1 = n := by omega
    let K : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr 𝒮.fr (funRep S (trivialZModPowRep Γ p k)) (q' + (n - (q' + 1))) :=
      ⟨_, cup_mem A hC (Or.inr fun _ h => h) E g⟩
    refine CocycleClassesInCohomology.cls_congr (x := x) (by simpa using CocycleClassesInCohomology.cls_sub hh (isCls_cochainCastDegree_dCo_zero e2 K))
      (Subtype.ext (funext fun u => funext fun σ => ?_))
    rw [Submodule.coe_sub, Pi.sub_apply, Pi.sub_apply, cupProductCompat, cochainCastDegree_val, cochainCastDegree_val, dCo_all]
    rw [← cupF_leibniz_of_right_cocycle A hC E g hg0, sub_eq_iff_eq_add]
    simp only [tupleCupProduct]
    rw [key, Pi.add_apply, LinearMap.add_apply]
    rfl
theorem pair_zero (hC : CupLaw) (X : HoroballGeometricDatum S 𝒮 n) (tr : Hcs 𝒮 (funRep S (trivialZModPowRep Γ p k)) n →ₗ[ZMod (p ^ k)] ZMod (p ^ k))
    (c : S → S → ℤ) (hT : TrTwo X p k tr c) {q : ℕ} (hq : q ≤ n)
    (F₀ tF₀ : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr 𝒮.fr (funRep S (dualRep A)) q) (hF₀ : dCo _ _ _ q F₀ = 0)
    (htF : ∀ u σ w, tF₀.1 u σ w = ∑ᶠ τ, c σ τ • F₀.1 u τ w)
    (ht' : ∀ g : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr 𝒮.fr (funRep S A) (n - q), dCo _ _ _ _ g = 0 →
      ∃ g' : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr 𝒮.fr (funRep S A) (n - q), widen g' ∈ boundary₂ _ _ _ (n - q) ∧
        ∀ u u' σ, F₀.1 u' σ (g'.1 u σ) = ∑ᶠ τ, c τ σ • F₀.1 u' σ (g.1 u τ))
    (w : Hrel (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y) (InvariantDownwardFamily.emp : InvariantDownwardFamily Γ Y) (funRep S (dualRep A)) q) (hw : IsCls (widen tF₀) w) :
    ∀ y x, Pairs hq A w y x → tr x = 0 := by
  rintro y x ⟨f, g, h, hf, hg, hh, cupProductCompat⟩
  have hg0 : dCo _ _ _ _ g = 0 := cocyc hg
  obtain ⟨g', hg'b, hg'⟩ := ht' g hg0
  have e1 : q + (n - q) = n := by omega
  have hvx := aux_f A hC e1 f tF₀ g hg0 ((CocycleClassesInCohomology.cls_eq_iff hf hw).1 rfl) h hh cupProductCompat
  have hv' : ∃ v' : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr 𝒮.fr (funRep S (trivialZModPowRep Γ p k)) n, IsCls v' 0 ∧
      ∀ u σ, v'.1 u σ = tupleCupProduct (fun u v => dualEvaluationPairing A u v) F₀.1 g'.1 (fun i => u (Fin.cast (by omega) i)) σ := by
    rcases eq_zero_or_exists_dCo_of_mem_bdy hg'b with h0 | ⟨b, eb, W, hW⟩
    · refine ⟨0, CocycleClassesInCohomology.cls_zero, fun u σ => ?_⟩
      have e0 : g'.1 = 0 := congrArg Subtype.val h0
      show (0 : ZMod (p ^ k)) = dualEvaluationPairing A _ (g'.1 _ σ)
      rw [e0]; show (0 : ZMod (p ^ k)) = dualEvaluationPairing A _ 0; rw [map_zero]
    · have e3 : q + b + 1 = n := by omega
      have hW' : ∀ y, g'.1 y = (dCo _ _ _ b W).1 (fun i => y (Fin.cast (by omega) i)) := fun y => hW y
      let K : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr 𝒮.fr (funRep S (trivialZModPowRep Γ p k)) (q + b) := ⟨_, cup_mem A hC (Or.inl fun _ h => h) F₀ W⟩
      refine ⟨(-1 : ZMod (p ^ k)) ^ q • cochainCastDegree e3 (dCo _ _ _ _ K), by
        simpa using CocycleClassesInCohomology.cls_smul ((-1 : ZMod (p ^ k)) ^ q) (isCls_cochainCastDegree_dCo_zero e3 K), fun u σ => ?_⟩
      have k3 : tupleCupProduct (fun u v => dualEvaluationPairing A u v) F₀.1 g'.1 (fun i => u (Fin.cast (by omega) i)) σ =
          (-1 : ZMod (p ^ k)) ^ q • alternatingFaceSum (q + b + 1) (tupleCupProduct (fun u v => dualEvaluationPairing A u v) F₀.1 W.1)
            (fun i => u (Fin.cast (by omega) i)) σ := by
        rw [← cupF_leibniz_of_left_cocycle A hC F₀ W hF₀]
        simp only [tupleCupProduct]
        rw [hW']
        rfl
      rw [Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply, cochainCastDegree_val, dCo_all, k3]
  obtain ⟨v', hv'c, hv'v⟩ := hv'
  refine (hT (fun u σ τ => tupleCupProduct (S := S × S) (fun u v => dualEvaluationPairing A u v) (cochainLiftSnd F₀).1 (cochainLiftFst g).1
    (fun i => u (Fin.cast (by omega) i)) (σ, τ)) ?_ ?_ ?_ _ v' x 0 ?_ ?_ hvx hv'c).trans (map_zero tr)
  · intro γ u σ τ; exact cup_inv A (cochainLiftSnd F₀) (cochainLiftFst g) γ _ (σ, τ)
  · intro u hu; funext σ τ; exact cup_van A (cochainLiftSnd F₀) (cochainLiftFst g) _ (𝒮.fr.face u _ hu) (σ, τ)
  · intro u' σ τ
    refine (altS_cast (by omega) (fun z => tupleCupProduct (S := S × S) (fun u v => dualEvaluationPairing A u v) (cochainLiftSnd F₀).1 (cochainLiftFst g).1 z (σ, τ)) u').trans ?_
    refine Eq.trans ?_ (leibniz_altS_cupF_eq_zero_of_cocycles (S := S × S) A hC (cochainLiftSnd F₀) (cochainLiftFst g) (dCo_cochainLiftSnd_eq_zero F₀ hF₀) (dCo_cochainLiftFst_eq_zero g hg0)
      (fun i => u' (Fin.cast (by omega) i)) (σ, τ))
    simp only [alternatingFaceSum, Finset.sum_apply, Pi.smul_apply]
  · intro u σ; rw [cochainCastDegree_val]; exact htF (fun i => u ⟨i, by omega⟩) σ (g.1 (fun i => u ⟨q + i, by omega⟩) σ)
  · intro u σ; rw [hv'v]; exact hg' (fun i => u ⟨q + i, by omega⟩) (fun i => u ⟨i, by omega⟩) σ
end chase
end CupProductPairingVanishing
end IntegralDuality
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology.Top (Cos)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace BoundedIntegralKernels
open CosetRepresentativeEquiv (cosOut cosMk_cosOut exists_cosOut_cosMk_eq_mul smul_mk mk_eq_iff)
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] {K : Subgroup 𝒢} (N : Type) [AddCommGroup N] (ι : Γ →* 𝒢) (m : ℕ) [NeZero m]
  (c : 𝒢 → ℤ)
def IntAnnihilates (z : ℤ) : Prop := ∀ v : N, z • v = 0
def cosetRepresentativeQuotient (σ τ : Cos ι K) : 𝒢 := (cosOut ι σ)⁻¹ * cosOut ι τ
def integralCosetKernel (σ τ : Cos ι K) : ℤ := if IntAnnihilates N (c (cosetRepresentativeQuotient ι σ τ)) then 0 else ((c (cosetRepresentativeQuotient ι σ τ) : ZMod m).val : ℤ)
variable {N ι m c}
theorem intAnnihilates_congr (hN : ∀ v : N, m • v = 0) {z z' : ℤ} (h : (z : ZMod m) = z') : IntAnnihilates N z ↔ IntAnnihilates N z' := by
  unfold IntAnnihilates
  constructor
  · intro hz v; rw [← BoundedKernelZsmul.zsmulCongr hN h]; exact hz v
  · intro hz v; rw [BoundedKernelZsmul.zsmulCongr hN h]; exact hz v
theorem cast_val (z : ℤ) : (((z : ZMod m).val : ℤ) : ZMod m) = z := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]
theorem integralCosetKernel_smul (hN : ∀ v : N, m • v = 0) (σ τ : Cos ι K) (v : N) : integralCosetKernel N ι m c σ τ • v = c (cosetRepresentativeQuotient ι σ τ) • v := by
  unfold integralCosetKernel
  split_ifs with h
  · rw [zero_smul, h v]
  · exact BoundedKernelZsmul.zsmulCongr hN (cast_val _) v
theorem integralCosetKernel_eq_zero_or_cast_eq (σ τ : Cos ι K) :
    (integralCosetKernel N ι m c σ τ = 0 ∧ IntAnnihilates N (c (cosetRepresentativeQuotient ι σ τ))) ∨ ((integralCosetKernel N ι m c σ τ : ZMod m) = c (cosetRepresentativeQuotient ι σ τ)) := by
  unfold integralCosetKernel
  split_ifs with h
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr (cast_val _)
theorem not_intAnnihilates_of_integralCosetKernel_ne_zero {σ τ : Cos ι K} (h : integralCosetKernel N ι m c σ τ ≠ 0) : ¬ IntAnnihilates N (c (cosetRepresentativeQuotient ι σ τ)) := by
  intro h'; apply h; unfold integralCosetKernel; rw [if_pos h']
theorem cast_cosetRepresentativeQuotient_smul (hc : ∀ x k, k ∈ K → (c (k * x) : ZMod m) = c x ∧ (c (x * k) : ZMod m) = c x) (γ : Γ) (σ τ : Cos ι K) :
    (c (cosetRepresentativeQuotient ι (γ • σ) (γ • τ)) : ZMod m) = c (cosetRepresentativeQuotient ι σ τ) := by
  obtain ⟨k1, hk1, e1⟩ := BoundedKernelZsmul.exists_cosOut_smul_eq ι γ σ
  obtain ⟨k2, hk2, e2⟩ := BoundedKernelZsmul.exists_cosOut_smul_eq ι γ τ
  unfold cosetRepresentativeQuotient
  rw [e1, e2, show (ι γ * cosOut ι σ * k1)⁻¹ * (ι γ * cosOut ι τ * k2) = k1⁻¹ * ((cosOut ι σ)⁻¹ * cosOut ι τ) * k2 by group,
    (hc _ k2 hk2).2, (hc _ k1⁻¹ (K.inv_mem hk1)).1]
theorem ct_inv (hN : ∀ v : N, m • v = 0) (hc : ∀ x k, k ∈ K → (c (k * x) : ZMod m) = c x ∧ (c (x * k) : ZMod m) = c x)
    (γ : Γ) (σ τ : Cos ι K) : integralCosetKernel N ι m c (γ • σ) (γ • τ) = integralCosetKernel N ι m c σ τ := by
  have h := cast_cosetRepresentativeQuotient_smul hc γ σ τ
  unfold integralCosetKernel
  rw [h, if_congr (intAnnihilates_congr hN h) rfl rfl]
variable {Λ : Type} [CommRing Λ] [Module Λ N]
theorem cosetZsmulKernel_ne_of_integralCosetKernel_ne_zero (σ τ : Cos ι K) (h : integralCosetKernel N ι m c σ τ ≠ 0) : BoundedKernelZsmul.cosetZsmulKernel (Λ := Λ) (N := N) K ι c σ τ ≠ 0 := by
  intro e; apply not_intAnnihilates_of_integralCosetKernel_ne_zero h; intro v
  have := LinearMap.congr_fun e v
  rw [BoundedKernelZsmul.cosetZsmulKernel_apply] at this
  exact this
theorem integralCosetKernel_row_finite (ρ : Representation Λ Γ N) (hk : Top.IsKer ρ (BoundedKernelZsmul.cosetZsmulKernel K ι c)) (σ : Cos ι K) :
    {τ | integralCosetKernel N ι m c σ τ ≠ 0}.Finite := (hk.row σ).subset fun τ h => cosetZsmulKernel_ne_of_integralCosetKernel_ne_zero σ τ h
theorem integralCosetKernel_col_finite (ρ : Representation Λ Γ N) (hk : Top.IsKer ρ (BoundedKernelZsmul.cosetZsmulKernel K ι c)) (τ : Cos ι K) :
    {σ | integralCosetKernel N ι m c σ τ ≠ 0}.Finite := (hk.col τ).subset fun σ h => cosetZsmulKernel_ne_of_integralCosetKernel_ne_zero σ τ h
theorem bd_mono {S Y : Type} [MulAction Γ S] [MulAction Γ Y] {𝒮 : InvariantDownwardFamily Γ Y} {n : ℕ} (X : HoroballGeometricDatum S 𝒮 n) {A B : Type}
    [Zero A] [Zero B] {φ : S → S → A} {ψ : S → S → B} (h : X.Bd φ) (hψ : ∀ σ τ, ψ σ τ ≠ 0 → φ σ τ ≠ 0) : X.Bd ψ := by
  obtain ⟨C, hC1, hC⟩ := h
  exact ⟨C, hC1, fun σ τ h' => hC σ τ (hψ σ τ h')⟩
theorem bd_of_fin {Y : Type} [MulAction Γ Y] {𝒮 : InvariantDownwardFamily Γ Y} {n : ℕ} (X : HoroballGeometricDatum (Cos ι K) 𝒮 n)
    (hX : ∀ h : 𝒢, ∃ c : ℝ, 0 < c ∧ ∀ ℓ g x, X.ht ℓ (cosMk ι K (g * h)) x ≤ c * X.ht ℓ (cosMk ι K g) x)
    {A : Type} [Zero A] (φ : Cos ι K → Cos ι K → A) (F : Finset 𝒢)
    (hF : ∀ σ τ, φ σ τ ≠ 0 → ∃ g ∈ F, cosMk ι K (cosOut ι σ * g) = τ) : X.Bd φ := by
  choose C hC0 hC using hX
  refine ⟨1 + ∑ g ∈ F, C g, ?_, fun σ τ h ℓ x => ?_⟩
  · have := Finset.sum_nonneg fun g (_ : g ∈ F) => (hC0 g).le
    linarith
  · obtain ⟨g, hg, e⟩ := hF σ τ h
    have h1 := hC g ℓ (cosOut ι σ) x
    rw [e, cosMk_cosOut] at h1
    have h2 : C g ≤ 1 + ∑ g ∈ F, C g := by
      have := Finset.single_le_sum (fun g (_ : g ∈ F) => (hC0 g).le) hg
      linarith
    have h3 := X.pos ℓ σ x
    nlinarith
theorem aux_boundedness {Y : Type} [MulAction Γ Y] {𝒮 : InvariantDownwardFamily Γ Y} {n : ℕ} (X : HoroballGeometricDatum (Cos ι K) 𝒮 n)
    (hX : ∀ h : 𝒢, ∃ c : ℝ, 0 < c ∧ ∀ ℓ g x, X.ht ℓ (cosMk ι K (g * h)) x ≤ c * X.ht ℓ (cosMk ι K g) x)
    (xa : MonoidAlgebra Λ 𝒢) (hA : ∀ x, ArithmeticGroupCohomology.cosetCoef K xa x = (c x : Λ)) : X.Bd (integralCosetKernel N ι m c) :=
  bd_mono X (BoundedKernelZsmul.bdKer (Λ := Λ) (N := N) ι c X hX xa hA) fun σ τ h => cosetZsmulKernel_ne_of_integralCosetKernel_ne_zero σ τ h
theorem bounded_integralCosetKernel_transpose (hN : ∀ v : N, m • v = 0) {Y : Type} [MulAction Γ Y] {𝒮 : InvariantDownwardFamily Γ Y} {n : ℕ} (X : HoroballGeometricDatum (Cos ι K) 𝒮 n)
    (hX : ∀ h : 𝒢, ∃ c : ℝ, 0 < c ∧ ∀ ℓ g x, X.ht ℓ (cosMk ι K (g * h)) x ≤ c * X.ht ℓ (cosMk ι K g) x)
    (xa' : MonoidAlgebra (ZMod m) 𝒢) (hA' : ∀ x, ArithmeticGroupCohomology.cosetCoef K xa' x = (c x⁻¹ : ZMod m)) :
    X.Bd (fun σ τ => integralCosetKernel N ι m c τ σ) := by
  refine bd_of_fin X hX _ xa'.coeff.support fun σ τ h => ?_
  have h1 := not_intAnnihilates_of_integralCosetKernel_ne_zero h
  have h2 : ArithmeticGroupCohomology.cosetCoef K xa' ((cosOut ι σ)⁻¹ * cosOut ι τ) ≠ 0 := by
    rw [hA', show ((cosOut ι σ)⁻¹ * cosOut ι τ)⁻¹ = cosetRepresentativeQuotient ι τ σ by unfold cosetRepresentativeQuotient; group]
    intro e; apply h1; intro v
    rw [BoundedKernelZsmul.zsmulCongr hN (w := 0) (by rw [e]; simp), zero_smul]
  obtain ⟨g, hg, e⟩ := BoundedKernelZsmul.cc_ne ι xa' _ _ h2
  exact ⟨g, hg, e.trans (cosMk_cosOut ι τ)⟩
end BoundedIntegralKernels
end IntegralDuality
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (funRep)
open ArithmeticGroupCohomology.Top (Cos)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace RowColumnSumKilling
open CosetRepresentativeEquiv (cosOut cosMk_cosOut)
open BoundedIntegralKernels (IntAnnihilates cosetRepresentativeQuotient integralCosetKernel integralCosetKernel_eq_zero_or_cast_eq)
variable {Γ 𝒢 : Type} [Group Γ] [Group 𝒢] {K : Subgroup 𝒢} {N N' : Type} [AddCommGroup N] [AddCommGroup N'] (ι : Γ →* 𝒢)
  {m : ℕ} [NeZero m] [Module (ZMod m) N'] (B : N →+ N' →+ ZMod m) (c : 𝒢 → ℤ)
theorem sum_row (σ : Cos ι K) (hfin : {τ | ¬ IntAnnihilates N (c (cosetRepresentativeQuotient ι σ τ))}.Finite) (F : Cos ι K → N) (w : N') :
    B (∑ᶠ τ, c (cosetRepresentativeQuotient ι σ τ) • F τ) w = ∑ᶠ τ, integralCosetKernel N ι m c σ τ • B (F τ) w := by
  have hs : (Function.support fun τ => c (cosetRepresentativeQuotient ι σ τ) • F τ).Finite :=
    hfin.subset fun τ h hk => h (hk (F τ))
  show B.flip w (∑ᶠ τ, c (cosetRepresentativeQuotient ι σ τ) • F τ) = _
  rw [AddMonoidHom.map_finsum _ hs]
  refine finsum_congr fun τ => ?_
  rw [AddMonoidHom.flip_apply]
  rcases integralCosetKernel_eq_zero_or_cast_eq (N := N) (m := m) (c := c) σ τ with ⟨h0, hk⟩ | hcast
  · rw [hk (F τ), map_zero, AddMonoidHom.zero_apply, h0, zero_smul]
  · rw [map_zsmul, AddMonoidHom.smul_apply, zsmul_eq_mul, zsmul_eq_mul, hcast]
theorem sum_col (σ : Cos ι K) (hfin : {τ | (c (cosetRepresentativeQuotient ι τ σ) : ZMod m) ≠ 0}.Finite) (v : N) (g : Cos ι K → N') :
    B v (∑ᶠ τ, (c (cosetRepresentativeQuotient ι τ σ) : ZMod m) • g τ) = ∑ᶠ τ, integralCosetKernel N ι m c τ σ • B v (g τ) := by
  have hs : (Function.support fun τ => (c (cosetRepresentativeQuotient ι τ σ) : ZMod m) • g τ).Finite :=
    hfin.subset fun τ h hk => h (by show (c (cosetRepresentativeQuotient ι τ σ) : ZMod m) • g τ = 0; rw [hk, zero_smul])
  rw [AddMonoidHom.map_finsum _ hs]
  refine finsum_congr fun τ => ?_
  have e1 : B v ((c (cosetRepresentativeQuotient ι τ σ) : ZMod m) • g τ) = (c (cosetRepresentativeQuotient ι τ σ) : ZMod m) • B v (g τ) :=
    ((B v).toZModLinearMap m).map_smul _ _
  rw [e1]
  rcases integralCosetKernel_eq_zero_or_cast_eq (N := N) (m := m) (c := c) τ σ with ⟨h0, hk⟩ | hcast
  · rw [h0, zero_smul, Int.cast_smul_eq_zsmul, ← AddMonoidHom.smul_apply, ← map_zsmul, hk v, map_zero,
      AddMonoidHom.zero_apply]
  · rw [← hcast, Int.cast_smul_eq_zsmul]
theorem col_fin (xa' : MonoidAlgebra (ZMod m) 𝒢) (hA' : ∀ x, ArithmeticGroupCohomology.cosetCoef K xa' x = (c x⁻¹ : ZMod m)) (σ : Cos ι K) :
    {τ | (c (cosetRepresentativeQuotient ι τ σ) : ZMod m) ≠ 0}.Finite := by
  refine ((xa'.coeff.support.image fun g => cosMk ι K (cosOut ι σ * g)).finite_toSet).subset fun τ h => ?_
  have h1 : ArithmeticGroupCohomology.cosetCoef K xa' ((cosOut ι σ)⁻¹ * cosOut ι τ) ≠ 0 := by
    rw [hA', show ((cosOut ι σ)⁻¹ * cosOut ι τ)⁻¹ = cosetRepresentativeQuotient ι τ σ by unfold cosetRepresentativeQuotient; group]; exact h
  obtain ⟨g, hg, e⟩ := BoundedKernelZsmul.cc_ne ι xa' _ _ h1
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨g, hg, e.trans (cosMk_cosOut ι τ)⟩)
end RowColumnSumKilling
end IntegralDuality
namespace IntegralDuality
namespace RowColumnSumKilling
open CosetRepresentativeEquiv (cosOut)
open BoundedIntegralKernels (integralCosetKernel cosetRepresentativeQuotient IntAnnihilates)
open EvaluationBidualCardinality (widen widen_val widen_cls cochT_mem_bdy cocyc)
variable {Λ T Γ 𝒢 N N' Y : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group Γ] [Group 𝒢] [AddCommGroup N]
  [Module Λ N] [AddCommGroup N'] [MulAction Γ Y] {K : Subgroup 𝒢} (a : (ArithmeticGroupCohomology.Level.triv Λ K).Act T)
  (ρ : Representation Λ Γ N) (ι : Γ →* 𝒢) (𝒮 : InvariantDownwardFamily Γ Y) {n p k : ℕ} [NeZero (p ^ k)] [Module (ZMod (p ^ k)) N']
  (ρ' : Representation (ZMod (p ^ k)) Γ N') {T' : Type} [CommRing T'] [Algebra (ZMod (p ^ k)) T']
  (a' : (ArithmeticGroupCohomology.Level.triv (ZMod (p ^ k)) K).Act T') (B : N →+ N' →+ ZMod (p ^ k))
theorem gen_kill (hC : CupLaw) (hTr : TrEx) (hP : PsiBij) (hp : 0 < p) [Finite N]
    (hN : ∀ v : N, (p ^ k : ℕ) • v = 0) (hB : ∀ γ v w, B (ρ γ v) (ρ' γ w) = B v w)
    (hbij : Function.Bijective fun w : N' => B.flip w) (X : HoroballGeometricDatum (Cos ι K) 𝒮 n)
    (hX : ∀ h : 𝒢, ∃ c : ℝ, 0 < c ∧ ∀ ℓ g x, X.ht ℓ (cosMk ι K (g * h)) x ≤ c * X.ht ℓ (cosMk ι K g) x)
    (t : T) (t' : T') (c : 𝒢 → ℤ) (hA : ∀ g, ArithmeticGroupCohomology.cosetCoef K (a.op t) g = (c g : Λ))
    (hA' : ∀ g, ArithmeticGroupCohomology.cosetCoef K (a'.op t') g = (c g⁻¹ : ZMod (p ^ k))) {q : ℕ} (hq : q ≤ n)
    (i' : Hcs 𝒮 (AutomorphicCohomology.coefficientModule a' ρ' ι) (n - q) →ₗ[T'] groupCohomology (AutomorphicCohomology.coefficientModule a' ρ' ι) (n - q))
    (hi'1 : ∀ x, toBd 𝒮 _ (n - q) (i' x) = 0)
    (hi'2 : ∀ x, toBd InvariantDownwardFamily.all (AutomorphicCohomology.coefficientModule a' ρ' ι) (n - q) (i' x) = relMap (𝒜 := InvariantDownwardFamily.all) (ℬ := 𝒮) (𝒜' := InvariantDownwardFamily.all)
      (ℬ' := InvariantDownwardFamily.emp) (fun _ a => a) (fun _ _ a => False.elim a) _ (n - q) x)
    (hkill : ∀ z ∈ InteriorCohomology 𝒮 (AutomorphicCohomology.coefficientModule a' ρ' ι) (n - q), t' • z = 0) (x : Hcs 𝒮 (AutomorphicCohomology.coefficientModule a ρ ι) q) :
    relMap (𝒜 := InvariantDownwardFamily.all) (ℬ := 𝒮) (𝒜' := InvariantDownwardFamily.all) (ℬ' := InvariantDownwardFamily.emp) (fun _ a => a) (fun _ _ a => False.elim a) _ q
      (t • x) = 0 := by
  have hc : ∀ x κ, κ ∈ K → (c (κ * x) : ZMod (p ^ k)) = c x ∧ (c (x * κ) : ZMod (p ^ k)) = c x := by
    intro x κ hκ
    constructor
    · have h1 := hA' (κ * x)⁻¹
      rw [inv_inv] at h1
      rw [← h1, mul_inv_rev, CochainKillingCriterion.cosetCoef_mul_right K _ _ _ (K.inv_mem hκ), hA', inv_inv]
    · have h1 := hA' (x * κ)⁻¹
      rw [inv_inv] at h1
      rw [← h1, mul_inv_rev, CochainKillingCriterion.cosetCoef_mul_left K _ (a'.mem t') _ _ (K.inv_mem hκ), hA', inv_inv]
  have hk := BoundedKernelZsmul.isKer ρ ι c hN hc (a.op t) hA (a'.op t') hA'
  obtain ⟨tr, hT1, hT2⟩ := hTr Γ Y (Cos ι K) 𝒮 n X p k hp (integralCosetKernel N ι (p ^ k) c) (BoundedIntegralKernels.ct_inv hN hc)
    (BoundedIntegralKernels.integralCosetKernel_row_finite ρ hk) (BoundedIntegralKernels.integralCosetKernel_col_finite ρ hk) (BoundedIntegralKernels.aux_boundedness X hX (a.op t) hA) (BoundedIntegralKernels.bounded_integralCosetKernel_transpose hN X hX (a'.op t') hA')
  let E := EvaluationBidualCardinality.cTrans (CosetRepresentativeEquiv.coefEquivCosetFunctions a ρ ι) (EvaluationBidualCardinality.funRepDualEquiv (S := Cos ι K) B ρ ρ' hN hbij hB)
  obtain ⟨F₀', hF₀'⟩ := CocycleClassesInCohomology.exists_cls x
  let F₀ := CoefficientEquivalenceCochains.cochainTransport _ _ E q F₀'
  let tF₀ := CoefficientEquivalenceCochains.cochainTransport _ _ E q (t • F₀')
  have hF₀ : dCo _ _ _ q F₀ = 0 := by rw [← CoefficientEquivalenceCochains.cochainTransport_dCo, cocyc hF₀', map_zero]
  have hw0 : dCo _ _ _ q (widen tF₀) = 0 := by
    have e : widen tF₀ = CoefficientEquivalenceCochains.cochainTransport _ _ E q (widen (t • F₀')) := rfl
    rw [e, ← CoefficientEquivalenceCochains.cochainTransport_dCo, cocyc (widen_cls (CocycleClassesInCohomology.cls_smul t hF₀')), map_zero]
  obtain ⟨w, hw⟩ := (CocycleClassesInCohomology.cyc_cls _).1 hw0
  have rowfin : ∀ σ, {τ | ¬ IntAnnihilates N (c (cosetRepresentativeQuotient ι σ τ))}.Finite := fun σ =>
    (hk.row σ).subset fun τ h e => h (fun v => by
      have := LinearMap.congr_fun e v
      rwa [BoundedKernelZsmul.cosetZsmulKernel_apply] at this)
  have htF : ∀ u σ w', tF₀.1 u σ w' = ∑ᶠ τ, integralCosetKernel N ι (p ^ k) c σ τ • F₀.1 u τ w' := by
    intro u σ w'
    show B ((CosetRepresentativeEquiv.coefEquivCosetFunctions a ρ ι).toEq ((t • F₀').1 u) σ) w' =
      ∑ᶠ τ, integralCosetKernel N ι (p ^ k) c σ τ • B ((CosetRepresentativeEquiv.coefEquivCosetFunctions a ρ ι).toEq (F₀'.1 u) τ) w'
    rw [Submodule.coe_smul, Pi.smul_apply, CosetRepresentativeEquiv.coefEquivCosetFunctions_smul]
    have e : ∀ τ, ArithmeticGroupCohomology.cosetCoef K (a.op t) ((cosOut ι σ)⁻¹ * cosOut ι τ) • (CosetRepresentativeEquiv.coefEquivCosetFunctions a ρ ι).toEq (F₀'.1 u) τ =
        c (cosetRepresentativeQuotient ι σ τ) • (CosetRepresentativeEquiv.coefEquivCosetFunctions a ρ ι).toEq (F₀'.1 u) τ := fun τ => by
      rw [hA, Int.cast_smul_eq_zsmul]; rfl
    rw [finsum_congr e]
    exact sum_row ι B c σ (rowfin σ) _ w'
  have ht' : ∀ g : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr 𝒮.fr (funRep (Cos ι K) (Rep.of ρ')) (n - q), dCo _ _ _ _ g = 0 →
      ∃ g' : coch (InvariantDownwardFamily.all : InvariantDownwardFamily Γ Y).fr 𝒮.fr (funRep (Cos ι K) (Rep.of ρ')) (n - q), widen g' ∈ boundary₂ _ _ _ (n - q) ∧
        ∀ u u' σ, F₀.1 u' σ (g'.1 u σ) = ∑ᶠ τ, integralCosetKernel N ι (p ^ k) c τ σ • F₀.1 u' σ (g.1 u τ) := by
    intro g hg0
    let E' := CosetRepresentativeEquiv.coefEquivCosetFunctions a' ρ' ι
    let G := CoefficientEquivalenceCochains.cochainTransport _ _ E'.symm (n - q) g
    have hG : dCo _ _ _ _ G = 0 := by rw [← CoefficientEquivalenceCochains.cochainTransport_dCo, hg0, map_zero]
    obtain ⟨y, hy⟩ := (CocycleClassesInCohomology.cyc_cls _).1 hG
    refine ⟨CoefficientEquivalenceCochains.cochainTransport _ _ E' (n - q) (t' • G), ?_, fun u u' σ => ?_⟩
    · have h1 : t' • i' y = 0 := hkill _ (LinearMap.mem_ker.2 (hi'1 y))
      have h2 : relMap (𝒜 := InvariantDownwardFamily.all) (ℬ := 𝒮) (𝒜' := InvariantDownwardFamily.all) (ℬ' := InvariantDownwardFamily.emp) (fun _ a => a)
          (fun _ _ a => False.elim a) _ (n - q) (t' • y) = 0 := by
        rw [← hi'2, map_smul, h1, map_zero]
      have h3 := widen_cls (CocycleClassesInCohomology.cls_smul t' hy)
      rw [h2] at h3
      have h4 : widen (t' • G) ∈ boundary₂ _ _ _ (n - q) := by
        have := (CocycleClassesInCohomology.cls_eq_iff h3 CocycleClassesInCohomology.cls_zero).1 rfl
        rwa [sub_zero] at this
      exact cochT_mem_bdy E' _ _ h4
    · show B ((CosetRepresentativeEquiv.coefEquivCosetFunctions a ρ ι).toEq (F₀'.1 u') σ) (E'.toEq ((t' • G).1 u) σ) =
        ∑ᶠ τ, integralCosetKernel N ι (p ^ k) c τ σ • B ((CosetRepresentativeEquiv.coefEquivCosetFunctions a ρ ι).toEq (F₀'.1 u') σ) (g.1 u τ)
      rw [Submodule.coe_smul, Pi.smul_apply, CosetRepresentativeEquiv.coefEquivCosetFunctions_smul]
      have e : ∀ τ, ArithmeticGroupCohomology.cosetCoef K (a'.op t') ((cosOut ι σ)⁻¹ * cosOut ι τ) • E'.toEq (G.1 u) τ =
          (c (cosetRepresentativeQuotient ι τ σ) : ZMod (p ^ k)) • g.1 u τ := fun τ => by
        rw [hA', show ((cosOut ι σ)⁻¹ * cosOut ι τ)⁻¹ = cosetRepresentativeQuotient ι τ σ by unfold BoundedIntegralKernels.cosetRepresentativeQuotient; group]
        congr 1
        exact congrFun (E'.toEq.apply_symm_apply (g.1 u)) τ
      rw [finsum_congr e]
      exact sum_col ι B c σ (col_fin ι c (a'.op t') hA' σ) _ _
  have hpz := CupProductPairingVanishing.pair_zero (Rep.of ρ') hC X tr (integralCosetKernel N ι (p ^ k) c) hT2 hq F₀ tF₀ hF₀ htF ht' w hw
  have hw00 : w = 0 := hP Γ Y (Cos ι K) 𝒮 n X p k tr hp hT1 (Rep.of ρ') q hq w hpz
  have hb : widen tF₀ ∈ boundary₂ _ _ _ q := by
    have := (CocycleClassesInCohomology.cls_eq_iff hw CocycleClassesInCohomology.cls_zero).1 hw00
    convert this using 1
    exact (sub_zero (widen tF₀)).symm
  have hb2 : widen (t • F₀') ∈ boundary₂ _ _ _ q := by
    have := cochT_mem_bdy E.symm q _ hb
    convert this using 1
    exact Subtype.ext (funext fun y => (E.toEq.symm_apply_apply _).symm)
  exact (CocycleClassesInCohomology.cls_eq_iff (widen_cls (CocycleClassesInCohomology.cls_smul t hF₀')) CocycleClassesInCohomology.cls_zero).2 (by rwa [sub_zero])
end RowColumnSumKilling
end IntegralDuality
end
end
section
open CategoryTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
theorem intDual_of (hC : CupLaw) (hT : TrEx) (hP : PsiBij) : IntDual := by
  intro Λ T Γ 𝒢 N N' Y _ _ _ _ _ _ _ _ _ K a ρ ι 𝒮 n p k _ ρ' T' _ _ a' B G I' hgeo hp hfin hN hB hbij hsame q hq hkill
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne'⟩
  obtain ⟨X, hX⟩ := hgeo
  have hY : Nonempty Y := X.ne
  obtain ⟨i, δ, hi⟩ := (relativeLongExactSequence_holds Γ Y T 𝒮 InvariantDownwardFamily.emp (AutomorphicCohomology.coefficientModule a ρ ι)).2 hY
  obtain ⟨i', δ', hi'⟩ := (relativeLongExactSequence_holds Γ Y T' 𝒮 InvariantDownwardFamily.emp (AutomorphicCohomology.coefficientModule a' ρ' ι)).2 hY
  have hcmp := cmp Γ Y T 𝒮 InvariantDownwardFamily.emp (AutomorphicCohomology.coefficientModule a ρ ι) hY q
  have hgen : ∀ t ∈ G, ∀ z ∈ InteriorCohomology 𝒮 (AutomorphicCohomology.coefficientModule a ρ ι) q, t • z = 0 := by
    intro t ht z hz
    obtain ⟨t', ht', c, hcc⟩ := hsame t ht
    obtain ⟨x, rfl⟩ := ((hi q).1 z).1 (LinearMap.mem_ker.1 hz)
    have h1 := RowColumnSumKilling.gen_kill a ρ ι 𝒮 ρ' a' B hC hT hP hp hN hB hbij X hX t t' c (fun g => (hcc g).1)
      (fun g => by simpa using (hcc g).2) hq (i' (n - q)) (fun x => (hi' (n - q)).1.apply_apply_eq_zero x)
      (fun x => (hi' (n - q)).2.2.2 x) (fun z hz => congrArg Subtype.val (hkill t' ht' ⟨z, hz⟩)) x
    rw [← map_smul]
    apply hcmp.1
    rw [(hi q).2.2.2 (t • x), h1, map_zero]
  rintro t ht ⟨z, hz⟩
  apply Subtype.ext
  show t • z = 0
  induction ht using Submodule.span_induction with
  | mem s hs => exact hgen s hs z hz
  | zero => exact zero_smul _ _
  | add u w _ _ hu hw => rw [add_smul, hu, hw, add_zero]
  | smul r u _ hu => rw [smul_eq_mul, mul_smul, hu, smul_zero]
end IntegralDuality
end
end
