import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.Induction
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.FinitePlaces.Mackey
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.FinitePlaces.InertiaConjugates
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.FinitePlaces.Independence

open NumberField Filter Topology
open scoped Pointwise

namespace FontaineMazurTheory.Automorphy.CMFields

open Character Character.Euler Traces.Galois Completion Parameters Local.Parameters

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ w : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {τ : CharactersWithLocalConditions.G → PadicAlgCl ℓ} {π : AutomorphicRepresentationsGL.UC F} [Correspondence]

omit [Correspondence] in
theorem exists_near_character_ne (isOpen : IsOpen (galois F : Set CharactersWithLocalConditions.G)) {p : Nat.Primes} {j : ℕ} {x y : CharactersWithLocalConditions.G} {v : Place F} (carries : Carries p x v)
    (ne : x⁻¹ * y ∉ galois F) {φ : (chosen p).group} (deg : HasDegree j φ) (mem : x⁻¹ * φ * x ∈ galois F) {V : Set CharactersWithLocalConditions.G} (hV : V ∈ 𝓝 φ.val) :
    ∃ ψ : (chosen p).group, HasDegree j ψ ∧ ψ.val ∈ V ∧ ∃ χ : CharactersWithLocalConditions.G → ℂ, IsFiniteCharacter (galois F) χ ∧ χ (x⁻¹ * ψ * x) ≠ χ (y⁻¹ * ψ * y) := by
  have := (WeilDeligneTheory.ptV F v).max
  have near := isOpen.eventually_mem (galois F).one_mem
  have t₁ : Tendsto (fun ι : CharactersWithLocalConditions.G => (x⁻¹ * y)⁻¹ * ι * (x⁻¹ * y)) (𝓝 1) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by group)
  have t₂ : Tendsto (fun ι : CharactersWithLocalConditions.G => φ.val * (x * ι * x⁻¹)) (𝓝 1) (𝓝 φ.val) := Continuous.tendsto' (by fun_prop) _ _ (by group)
  obtain ⟨χ, hχ, ι, ⟨m₁, m₂, m₃⟩, inert, differ⟩ := exists_character_ne F (WeilDeligneTheory.ptV F v).P (galois_eq F ▸ ne)
    (near.and ((t₁.eventually near).and (t₂.eventually_mem hV)))
  rw [← galois_eq] at hχ
  obtain same | other := eq_or_ne (χ (x⁻¹ * φ * x)) (χ (y⁻¹ * φ * y))
  swap
  · exact ⟨φ, deg, mem_of_mem_nhds hV, χ, hχ, other⟩
  have moved : x * ι * x⁻¹ ∈ (chosen p).ideal.inertia CharactersWithLocalConditions.G := fun z => by
    change _ ∈ (chosen p).ideal
    rw [carries, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    simpa [smul_sub, mul_smul] using inert (x⁻¹ • z)
  refine ⟨φ * ⟨_, Ideal.inertia_le_stabilizer _ moved⟩, deg.mul (j := 0) fun z => by rw [pow_zero, pow_one]; exact inv_mem moved z, m₃, χ, hχ, ?_⟩
  change χ (x⁻¹ * (φ.val * (x * ι * x⁻¹)) * x) ≠ χ (y⁻¹ * (φ.val * (x * ι * x⁻¹)) * y)
  rw [show x⁻¹ * (φ.val * (x * ι * x⁻¹)) * x = x⁻¹ * φ * x * ι by group, Independence.mul_right hχ _ m₁,
    show y⁻¹ * (φ.val * (x * ι * x⁻¹)) * y = y⁻¹ * φ * y * ((x⁻¹ * y)⁻¹ * ι * (x⁻¹ * y)) by group, Independence.mul_right hχ _ m₂, ← same]
  exact fun e => differ (mul_left_cancel₀ ((Independence.ne_zero_iff hχ).2 mem) e).symm

theorem IsAttached.parameterTrace_eq_of_twists_cm (h : IsAttached σ.toRingHom w τ π) (hF : IsTotallyReal F ∨ IsCMField F) {p : Nat.Primes} {j : ℕ}
    {t : CharactersWithLocalConditions.G ⧸ galois F → (chosen p).group → PadicAlgCl ℓ} (cont : ∀ y, ContinuousOn (t y) {φ | HasDegree j φ})
    (twists : ∀ χ, IsFiniteCharacter (galois F) χ → (∃ bad, IsArithmetic bad (galois F) w (χ * τ)) →
      ∀ P, Belongs σ.toRingHom cuspidal w (ind (galois F) (χ * τ)) P → ∀ φ, HasDegree j φ →
      P.trace p j φ = σ (∑ᶠ y : CharactersWithLocalConditions.G ⧸ galois F, χ (y.out⁻¹ * φ * y.out) * t y φ) / (√(p : ℕ) : ℝ) ^ (j * w))
    {x : CharactersWithLocalConditions.G} {v : Place F} (carries : Carries p x v) {φ : (chosen p).group} (deg : HasDegree j φ) (mem : x⁻¹ * φ * x ∈ galois F) :
    WeilDeligneTheory.chP _ ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) (x⁻¹ * φ * x) = σ (t x φ) / (√(p : ℕ) : ℝ) ^ (j * w) := by
  obtain ⟨bad, ar⟩ := h.choose_spec.1.1
  have := ar.finiteIndex
  let _ := Fintype.ofFinite (CharactersWithLocalConditions.G ⧸ galois F)
  have lift (y : CharactersWithLocalConditions.G ⧸ galois F) : ∃ (s : CharactersWithLocalConditions.G) (u : Place F), s = y ∧ Carries p s u ∧ (x = y → s = x ∧ u = v) := by
    by_cases e : x = y
    · exact ⟨x, v, e, carries, fun _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨s, u, k, c⟩ := exists_carries p y
      exact ⟨s, u, k, c, fun k => (e k).elim⟩
  choose s u lifts moves own using lift
  have scale : ((√(p : ℕ) : ℝ) : ℂ) ^ (j * w) ≠ 0 := by simp [p.2.ne_zero]
  have key := Independence.mul_eq_zero_of_separates (X := {φ : (chosen p).group // HasDegree j φ}) (z := (x : CharactersWithLocalConditions.G ⧸ galois F))
    (C := (fun (χ : CharactersWithLocalConditions.G → PadicAlgCl ℓ) y φ => χ ((s y)⁻¹ * φ.1 * s y)) '' {χ | IsFiniteCharacter (galois F) χ})
    (δ := fun y φ => σ.symm (WeilDeligneTheory.chP _ ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin (u y)) ((s y)⁻¹ * φ.1 * s y) * (√(p : ℕ) : ℝ) ^ (j * w)) - t y φ.1)
    ?_ ?_ ?_ ?_ ?_ _ ⟨_, Independence.trivial ar.isOpen, rfl⟩ ⟨φ, deg⟩
  · dsimp only at key
    rw [(own x rfl).1, (own x rfl).2, Set.indicator_of_mem mem, Pi.one_apply, one_mul, sub_eq_zero, σ.symm_apply_eq] at key
    exact eq_div_of_mul_eq scale key
  · rintro _ ⟨χ, hχ, rfl⟩ _ ⟨χ', hχ', rfl⟩
    exact ⟨_, Independence.product hχ hχ', rfl⟩
  · rintro _ ⟨χ, hχ, rfl⟩ y
    exact (Independence.isLocallyConstant hχ).continuous.comp (by fun_prop)
  · rintro y ne _ ⟨χ, hχ, rfl⟩ ψ nonzero
    rw [nhds_induced Subtype.val ψ, nhds_induced Subtype.val ψ.1, comap_comap, frequently_comap, frequently_iff]
    intro V hV
    obtain ⟨ψ', deg, near, χ, hχ, differ⟩ := exists_near_character_ne ar.isOpen (y := s y) (moves x)
      (by rw [← QuotientGroup.eq, lifts, lifts]; exact ne.symm) ψ.2 ((Independence.ne_zero_iff hχ).1 nonzero) hV
    exact ⟨_, near, ⟨ψ', deg⟩, rfl, _, ⟨_, Independence.map hχ σ.symm.toRingHom, rfl⟩, σ.symm.injective.ne differ⟩
  · refine ((IsLocallyConstant.iff_eventually_eq _).2 fun ψ => ?_).continuous.sub (cont x).restrict
    exact (continuousAt_subtype_val.eventually ((moves x).eventually_parameterTrace_eq ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin (u x)) ψ.2)).mono fun ψ' e => by rw [e ψ'.2]
  rintro _ ⟨χ, hχ, rfl⟩ ψ
  obtain ⟨π', h', twist⟩ := h.exists_twist hχ
  obtain ⟨family, P, induced, writes, belongs⟩ := h'.exists_induction hF
  have e := twists χ hχ h'.choose_spec.1.1 P belongs ψ.1 ψ.2
  rw [writes.trace_eq ψ.2, induced.1, parameterTrace_induced_eq_finsum_mackey _ lifts moves ψ.2, eq_div_iff scale, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Finset.sum_mul, map_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at e
  refine σ.injective ((map_sum ..).trans (.trans (Finset.sum_congr rfl fun y _ => ?_) (e.trans σ.map_zero.symm)))
  rw [twist.finite, Independence.conj_eq hχ (y.out_eq.trans (lifts y).symm), map_mul, map_sub, σ.apply_symm_apply, map_mul, Pi.mul_apply,
    Function.comp_apply]
  ring

end FontaineMazurTheory.Automorphy.CMFields
