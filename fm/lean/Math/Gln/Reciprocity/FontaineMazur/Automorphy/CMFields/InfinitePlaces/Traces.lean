import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Defs

set_option synthInstance.maxHeartbeats 200000

open Filter Topology Matrix PeriodRingTheory

namespace FontaineMazurTheory.Automorphy.CMFields

open Character Character.Euler Traces.Galois Local.Parameters Serre.Tate
open DeRham.Kummer (action decomposition decomposition_apply admissible mem_admissible)
open Local.Periods (deRhamAlgClosure)

attribute [local instance] nonarchimedean_gal

theorem hasTraceWeights_mul {G C : Type} [Group G] [TopologicalSpace G] [Field C] [MulSemiringAction G C] {χ : G →* C} {τ τ' : G → C} {h} {m : ℤ}
    (a : HasTraceWeights χ τ h) (a' : HasTraceWeights χ τ' {m}) : HasTraceWeights χ (fun g => τ g * τ' g) (h.map (· + m)) := by
  obtain ⟨ι, _, n, b, c, near, total⟩ := a
  obtain ⟨κ, _, n', b', c', near', total'⟩ := a'
  refine ⟨ι × κ, inferInstance, fun i => n i.1 + n' i.2, fun i => b i.1 * b' i.2, fun i => c i.1 * c' i.2, ?_, fun f => ?_⟩
  · filter_upwards [near, near'] with g e e'
    rw [← e, ← e', Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [zpow_add₀ ((Group.isUnit g).map χ).ne_zero, smul_mul']
    ring
  · rw [Multiset.map_map, ← total, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := total' fun k => f (n i + k)
    rw [Multiset.map_singleton, Multiset.sum_singleton] at this
    rw [Function.comp_apply, ← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem span_of_entries {k L B G : Type} [Field k] [Field L] [Algebra k L] [Field B] [Algebra k B] [Group G] {α : G →* B ≃ₐ[k] B} {r : ℕ} {H : Subgroup G}
    (ρ : H →* Matrix (Fin r) (Fin r) L) (E : IntermediateField k L) [FiniteDimensional k E] (mem : ∀ g i j, ρ g i j ∈ E)
    (h : ∀ (φ : Module.Dual k (Fin r → L)) v, ∃ F ∈ admissible α ⊤, ∀ g, algebraMap k B (φ (ρ g *ᵥ v)) = F g) :
    Submodule.span B (Local.Hodge.fixedPeriods (α.comp H.subtype) ρ) = ⊤ := by
  let f : (Fin r → Fin r → E) →ₗ[k] Matrix (Fin r) (Fin r) L := E.val.toLinearMap.mapMatrix
  have := LinearMap.finiteDimensional_range f
  refine span_fixedPeriods ρ (LinearMap.range f) (fun g => ⟨fun i j => ⟨_, mem g i j⟩, rfl⟩) fun φ => ?_
  have entry (i j) : (fun g => algebraMap k B (φ (single i j (ρ g i j)))) ∈ admissible (α.comp H.subtype) ⊤ := by
    obtain ⟨F, mem, eq⟩ := h (φ ∘ₗ singleLinearMap k i j ∘ₗ .proj i) (Pi.single j 1)
    obtain ⟨n, a, b, top, sum⟩ := mem_admissible.1 mem
    exact mem_admissible.2 ⟨n, a, b, top, fun g => .trans (by simp) ((eq g).trans (sum g))⟩
  simpa only [Finset.sum_fn, ← map_sum, ← matrix_eq_sum_single] using
    Subalgebra.sum_mem _ (t := .univ) fun i _ => Subalgebra.sum_mem _ (t := .univ) fun j _ => entry i j

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [Algebra F Ω] {ℓ r w : ℕ} [Fact ℓ.Prime]
  {ρ : Gal(Ω/F) →* GL (Fin r) (PadicAlgCl ℓ)} {τ τ' : Gal(Ω/ℚ) → PadicAlgCl ℓ}

local notation "𝕜" => PadicAlgCl ℓ

theorem hasWeightsAt_mul {e h} {m : ℤ} (a : HasWeightsAt τ e h) (a' : HasWeightsAt τ' e {m}) : HasWeightsAt (τ * τ') e (h.map (· + m)) :=
  (hasTraceWeights_mul a a').congr (.of_forall fun _ => (map_mul ..).symm)

variable (τ) in
def HasDeRhamTranslates : Prop := ∀ a b, (fun g => τ (a * g * b)) ∈ deRhamAlgClosure ℓ Ω

theorem hasDeRhamTranslates (h : HasDeRhamCoefficients ρ) : HasDeRhamTranslates (extendedTrace ρ) := extendedTrace_mem h

theorem mul_mem_of_finite (h : τ ∈ deRhamAlgClosure ℓ Ω) (h' : τ' ∈ deRhamAlgClosure ℓ Ω) (V : Submodule ℚ_[ℓ] 𝕜) [FiniteDimensional ℚ_[ℓ] V] (mem : ∀ g, τ' g ∈ V) :
    τ * τ' ∈ deRhamAlgClosure ℓ Ω := by
  let b := Module.finBasis ℚ_[ℓ] V
  choose l eq using fun i => (b.coord i).exists_extend
  convert Submodule.sum_mem _ (t := .univ) fun i _ => Submodule.smul_mem _ (b i : 𝕜) (Local.Periods.mul_mem_deRhamAlgClosure (h' (l i)) h) using 1
  ext g
  have coord (i) : l i (τ' g) = b.repr ⟨_, mem g⟩ i := LinearMap.congr_fun (eq i) ⟨_, mem g⟩
  refine (congrArg (fun x : V => τ g * x) (b.sum_repr ⟨_, mem g⟩)).symm.trans ?_
  simp only [Submodule.coe_sum, Finset.mul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coord, Submodule.coe_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]; ring

theorem HasDeRhamTranslates.mul (h : HasDeRhamTranslates τ) (cont : Continuous ρ) (deRham : HasDeRhamCoefficients ρ) :
    HasDeRhamTranslates (τ * extendedTrace ρ) := fun a b => by
  have : IsGalois F Ω := .tower_top_of_isGalois ℚ F Ω
  obtain ⟨E, finite, mem⟩ := LatticeLemmas.LatticeOfBounded.exists_finite_field ρ (Units.continuous_val.comp cont)
  have : FiniteDimensional ℚ_[ℓ] E.toSubalgebra.toSubmodule := finite
  refine mul_mem_of_finite (h a b) (extendedTrace_mem deRham a b) E.toSubalgebra.toSubmodule fun g => ?_
  rcases em (a * g * b ∈ (inclusion Ω F).range) with ⟨s, eq⟩ | no
  · rw [← eq, extendedTrace_inclusion]
    exact sum_mem fun i _ => mem s i i
  · rw [extendedTrace_of_notMem ρ _ no]
    exact zero_mem _

variable [IsAlgClosed Ω]

theorem exists_tateWeights (cont : Continuous ρ) (deRham : HasDeRhamCoefficients ρ) (e : Ω →+* 𝕜) :
    ∃ h, HasWeightsAt (extendedTrace ρ) e h ∧ ((∀ a ∈ h, 0 ≤ a) → HasTateWeights ρ e (h.map Int.toNat)) := by
  have : IsGalois F Ω := .tower_top_of_isGalois ℚ F Ω
  let H := (inclusion Ω F).range.comap (decomposition e)
  have near : ∀ᶠ g in 𝓝 1, g ∈ H := (eventually_fixes ℚ_[ℓ] (e.comp (algebraMap F Ω))).mono fun g fixes =>
    mem_range_inclusion fun x => e.injective ((decomposition_apply e g _).trans (fixes x))
  choose! s eq using show ∀ g ∈ H, ∃ s, inclusion Ω F s = decomposition e g from fun _ => id
  have restricts (g) (mem : g ∈ H) (y) : e (s g y) = g (e y) := (congrArg e (DFunLike.congr_fun (eq g mem) y)).trans (decomposition_apply e g _)
  let S : H →* Gal(Ω/F) := .mk' (s ·) fun a b => (isOpenEmbedding_inclusion Ω F).injective <| by
    rw [map_mul, eq _ (a * b).2, eq _ a.2, eq _ b.2]; exact map_mul ..
  obtain ⟨E, _, mem⟩ := LatticeLemmas.LatticeOfBounded.exists_finite_field ρ (Units.continuous_val.comp cont)
  have span := span_of_entries (α := action ℓ) (((Units.coeHom _).comp ρ).comp S) E (fun g => mem (S g)) fun φ v =>
    (deRham e φ v).imp fun _ h => ⟨h.1, fun g => h.2 g _ (restricts g g.2)⟩
  obtain ⟨t, -, rings⟩ := exists_hasSection e
  obtain ⟨a, splits⟩ := rings.exists_splits (ρ := fun g => (ρ (s g)).val) span fun d mem => near.mono fun g k => mem ⟨g, k⟩
  refine ⟨_, splits.hasTraceWeights.congr (near.mono fun g k => ?_), fun nonneg =>
    splits.hasTateWeights (near.mono restricts) fun j => nonneg _ (Multiset.mem_map_of_mem a (Finset.mem_univ_val j))⟩
  rw [← eq g k, extendedTrace_inclusion]
  exact (AddMonoidHom.map_trace (toC ℤ_[ℓ] ℚ_[ℓ]) _).symm

theorem angles_eq_sum [Inputs.EllipticCurves] {bad} {𝔔 : ∀ p, PrimeAbove Ω p} {𝒮 : Set (Parameter 𝔔)} {P} {σ : 𝕜 →+* ℂ}
    (sys : ∀ σ : 𝕜 →+* ℂ, IsComplete σ 𝒮) (ar : IsArithmetic bad (inclusion Ω F).range w τ) (deRham : HasDeRhamTranslates τ)
    (belongs : Belongs σ 𝒮 w (ind (inclusion Ω F).range τ) P) {ι : Type} [Fintype ι] {e : ι → Ω →+* 𝕜}
    (each : Function.Bijective fun i => (e i).comp (algebraMap F Ω)) {k : ι → Multiset ℤ} (weights : ∀ i, HasWeightsAt τ (e i) (k i)) :
    P.angles = ∑ i, (k i).map fun a : ℤ => w - 2 * a := by
  have j : Ω →+* 𝕜 := (IsAlgClosed.lift : Ω →ₐ[ℚ] 𝕜).toRingHom
  choose x eq using fun i => DeRham.Kummer.exists_eq_comp j (e i)
  have cosets (i) (g : Gal(Ω/ℚ)) : (x i)⁻¹ * g ∈ (inclusion Ω F).range ↔ (e i).comp (algebraMap F Ω) = (j.comp g.toRingHom).comp (algebraMap F Ω) := by
    rw [mem_range_inclusion_iff, eq_comm, RingHom.ext_iff, eq]
    exact forall_congr' fun a => (x i).symm_apply_eq.trans j.injective.eq_iff.symm
  have induced : ∀ g, ind (inclusion Ω F).range τ g = ∑ i, τ ((x i)⁻¹ * g * x i) :=
    IsTransversal.ind_eq (x := x) ⟨le_top, fun _ => trivial, fun g _ => by simpa only [cosets] using each.existsUnique _⟩ ar.isTrace.conj
  obtain ⟨h, all, angles⟩ := exists_weights sys j ar.induce (fun γ => by
    simpa only [induced, Finset.sum_fn, mul_assoc] using Submodule.sum_mem _ (t := .univ) fun i _ => deRham ((x i)⁻¹ * γ) (x i)) belongs
  have total : h.map Nat.cast = ∑ i, k i := all.unique <| by
    rw [funext induced]
    simpa only [Finset.sum_fn] using HasWeightsAt.sum fun i => hasWeightsAt_comp.1 (eq i ▸ weights i)
  have symm : P.angles.map Neg.neg = P.angles := by
    rw [Parameter.angles, Multiset.map_bind]
    refine Multiset.bind_congr ?_
    rintro ⟨_ | _, _⟩ -
    exacts [rfl, .trans (by simp [RealType.angles]) (Multiset.pair_comm ..)]
  refine .trans ?_ ((congrArg _ total).trans (map_sum (Multiset.mapAddMonoidHom fun a : ℤ => w - 2 * a) _ _))
  rw [← symm, angles]
  simp

end FontaineMazurTheory.Automorphy.CMFields
