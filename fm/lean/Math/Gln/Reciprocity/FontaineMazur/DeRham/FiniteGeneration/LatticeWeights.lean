import Gln.Reciprocity.FontaineMazur.DeRham.FiniteGeneration.LatticeQuotient
import Gln.Reciprocity.FontaineMazur.DeRham.FiniteGeneration.GaloisPlaces
import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.DeRhamLattice
import Gln.Reciprocity.FontaineMazur.DeRham.MovingFamily.Family.Level

noncomputable section

open Function FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Galois

namespace FontaineMazurTheory.DeRham.Generation

open Kummer

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {ℓ r first w : ℕ} [Fact ℓ.Prime]

theorem comp_mem_weights {K : Type} [Group K] (c : Gal(Ω/ℚ) →* K) (isOpen : IsOpen (c.ker : Set Gal(Ω/ℚ)))
    (f : K → ℚ_[ℓ]) : (fun g => f (c g)) ∈ weights ℓ Ω 0 := by
  obtain ⟨F, _, _, _, _, ker⟩ := exists_field c.ker isOpen
  have mem (f : K → ℚ_[ℓ]) : (fun g => f (c g)) ∈ deRham Ω (positive ℓ) := mem_deRham.2 fun e => by
    obtain ⟨x, mem, finite, stab⟩ := exists_generator F e
    rw [mem_admissibleAlong]
    refine mem_admissible_of_cosets (α := action ℓ) (f := fun g => f (c (decomposition e g))) mem finite fun γ =>
      ⟨algebraMap ℚ_[ℓ] _ (f (c (decomposition e γ))), Subalgebra.algebraMap_mem .., fun g fix => ?_⟩
    obtain ⟨σ, hσ⟩ := stab g fix
    have one : decomposition e g ∈ c.ker := by
      rw [← ker, ← hσ]
      exact AlgEquiv.ext fun a => (algebraMap F Ω).injective
        ((AlgEquiv.restrictNormal_commutes ..).trans (σ.commutes a))
    rw [map_mul (decomposition e), map_mul c, MonoidHom.mem_ker.1 one, one_mul]
    rfl
  exact mem_weights.2 ⟨mem f, by simpa using mem fun k => f k⁻¹⟩

variable [IsAlgClosed Ω] {ρ : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) ℤ_[ℓ]} (C : ℕ) (U : UPlus) (hρ : Continuous ρ)
  (unramified : UnramifiedFrom first ρ.ker) (rank : ¬ℓ ∣ r)

local notation "𝐑" => Moving.largeRep C U hρ unramified rank

theorem isOpen_ker_copy : IsOpen ((Rep.copy 𝐑).ker : Set Gal(Ω/ℚ)) :=
  Subgroup.isOpen_mono (fun _ => (Rep.copy_eq_one 𝐑).2) (isOpen_ker_matrixMod _ hρ)

theorem exists_sampleLattice_eq (i j) : ∃ (f : Rep.Copy 𝐑 → ℚ_[ℓ]) (A : Matrix (Fin r) (Fin r) ℤ_[ℓ]),
    (fun g => (Rep.sampleLattice 𝐑 g i j : ℚ_[ℓ])) =
      (fun g => f (Rep.copy 𝐑 g)) * fun g => (((A * ρ g).trace : ℤ_[ℓ]) : ℚ_[ℓ]) := by
  obtain ⟨k, A, eq⟩ := Rep.isEntry_order_coord 𝐑 ((Rep.order 𝐑).basis j.2) i.2
  refine ⟨fun c => if i.1 = c * j.1 then ((ℓ : ℚ_[ℓ]) ^ k)⁻¹ else 0, A, funext fun g => ?_⟩
  rw [Pi.mul_apply, ← eq g, Rep.sampleLattice_apply]
  dsimp only
  split_ifs <;> simp [(Fact.out : ℓ.Prime).ne_zero]

theorem weightsIn_sampleLattice (h : WeightsIn w ρ) : WeightsIn w (Rep.sampleLattice 𝐑) := fun i j => by
  obtain ⟨f, A, eq⟩ := exists_sampleLattice_eq C U hρ unramified rank i j
  rw [eq, ← zero_add w]
  exact mul_mem_weights (comp_mem_weights _ (isOpen_ker_copy C U hρ unramified rank) f) (trace_mem h A)

theorem continuous_sampleLattice : Continuous (Rep.sampleLattice 𝐑) := continuous_matrix fun i j => by
  obtain ⟨f, A, eq⟩ := exists_sampleLattice_eq C U hρ unramified rank i j
  refine continuous_induced_rng.2 (Continuous.congr ?_ (congrFun eq.symm))
  refine .mul (IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).2 fun g => ?_))
    (continuous_subtype_val.comp (continuous_const.mul hρ).matrix_trace)
  exact ⟨_, (isOpen_ker_copy C U hρ unramified rank).preimage (continuous_const_mul g⁻¹), by simp,
    fun g' mem => congrArg f (Eq.symm (by simpa [inv_mul_eq_one] using mem))⟩

theorem unramifiedFrom_sampleLattice : UnramifiedFrom first (Rep.sampleLattice 𝐑).ker :=
  unramified.mono le_rfl (Rep.ker_le_ker_sampleLattice 𝐑)

theorem isFieldOf_restrict {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] [Algebra F Ω] {n : ℕ}
    (le : (restrict Ω F).ker ≤ (matrixMod ρ n).ker) (small : ∀ p ∈ Primes.ramified F, p ≤ first + ℓ) :
    Rep.IsFieldOf 𝐑 n (restrict Ω F) := by
  have good {p} (h : FrobGroup.Good (Rep.toFrobGroup 𝐑) p) : p ∉ Primes.ramified F := fun bad => by
    have : first + U.choose + ℓ + 1 ≤ p := h.2
    have := small p bad
    omega
  refine ⟨restrict_surjective Ω F, le, good, fun {p g} h pos => ?_⟩
  obtain ⟨τ, eq⟩ := (Primes.isFrobenius_frob Ω h.1).exists_conj_eq (g := g) (good h) pos
  exact ⟨_, eq, isConj_iff.2 ⟨τ, rfl⟩⟩

end FontaineMazurTheory.DeRham.Generation
