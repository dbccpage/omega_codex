import Gln.Reciprocity.FontaineMazur.DeRham.Kummer.Weights
import Gln.Reciprocity.FontaineMazur.DeRham.StatementNonnegativeWeights
import Gln.Reciprocity.FontaineMazur.Traces.Galois.MatrixCoefficients
import Gln.ForMathlib.Lattices.LatticeLemmas

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

open PeriodRingTheory NumberField Matrix FontaineMazurTheory.Traces.Galois

namespace FontaineMazurTheory.DeRham.Kummer

variable {ℓ r : ℕ} [Fact ℓ.Prime] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
  {A : Subalgebra ℚ_[ℓ] (DeRhamPeriods ℓ)}

variable (A) in
def CoefficientsIn (ρ : Gal(Ω/K) →* GL (Fin r) (PadicAlgCl ℓ)) : Prop :=
  ∀ (e : Ω →+* PadicAlgCl ℓ) (φ : Module.Dual ℚ_[ℓ] (Fin r → PadicAlgCl ℓ)) v, ∃ F ∈ admissible (action ℓ) A,
    ∀ (g : GalK ℚ_[ℓ]) (σ : Gal(Ω/K)), (∀ x, e (σ x) = g (e x)) →
      algebraMap ℚ_[ℓ] (DeRhamPeriods ℓ) (φ ((ρ σ).val *ᵥ v)) = F g

theorem isLift_action (g : GalK ℚ_[ℓ]) :
    IsLift ℓ (PadicAlgClosureIntegers₄ ℓ) (MulSemiringAction.toRingHom _ _ g) (action ℓ g).toAlgHom.toRingHom :=
  (isLift_iff (CompletedAlgebraicClosure ℤ_[ℓ] ℚ_[ℓ]) g _).2 rfl

theorem _root_.FontaineMazurTheory.IsDeRham.coefficientsIn {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin r) (PadicAlgCl ℓ)}
    (h : IsDeRham ρ) : CoefficientsIn (ℓ := ℓ) ⊤ ρ := fun e φ v => by
  obtain ⟨F, mem, eq⟩ := exists_admissible (α := action ℓ) (A := ⊤) (h e) φ (fun _ _ => trivial) v
  exact ⟨F, mem, fun g σ comm => eq g ((ρ σ).val.mulVecLin.restrictScalars ℚ_[ℓ]) fun d hd =>
    hd g σ (action ℓ g).toAlgHom comm (isLift_action g)⟩

theorem _root_.FontaineMazurTheory.HasNonnegativeWeights.coefficientsIn {ρ : Gal(AlgebraicClosure K/K) →* GL (Fin r) (PadicAlgCl ℓ)}
    (h : HasNonnegativeWeights ρ) : CoefficientsIn (positive ℓ) ρ := fun e φ v => by
  obtain ⟨F, mem, eq⟩ := exists_admissible (α := action ℓ) (A := positive ℓ) (h e) φ (by
    rintro _ ⟨⟨n, a, v, rfl⟩, -⟩
    exact baseChange_sum_mem (A := positive ℓ) φ (a := fun i => toB ℓ _ (a i)) (fun i => ⟨a i, rfl⟩) v) v
  exact ⟨F, mem, fun g σ comm => eq g ((ρ σ).val.mulVecLin.restrictScalars ℚ_[ℓ]) fun d hd =>
    hd.2 g σ (action ℓ g).toAlgHom comm (isLift_action g)⟩

variable [NumberField K] [CharZero Ω] [IsGalois ℚ Ω] {ρ : Gal(Ω/K) →* GL (Fin r) (PadicAlgCl ℓ)}

variable (K) in
theorem exists_generator (e : Ω →+* PadicAlgCl ℓ) : ∃ x ∈ positive ℓ, (Set.range fun g => action ℓ g x).Finite ∧
    ∀ g, action ℓ g x = x → decomposition e g ∈ (inclusion Ω K).range := by
  obtain ⟨i, mem, act⟩ : ∃ i : PadicAlgCl ℓ →+* DeRhamPeriods ℓ, (∀ y, i y ∈ positive ℓ) ∧
      ∀ g y, action ℓ g (i y) = i (g y) :=
    ⟨(toB ℓ _).comp (emb ℓ ℤ_[ℓ] ℚ_[ℓ]), fun y => ⟨emb ℓ ℤ_[ℓ] ℚ_[ℓ] y, rfl⟩, fun g y => by
      simp only [RingHom.comp_apply, action_toB, deRhamPlusAction_embedding]⟩
  let b := Field.powerBasisOfFiniteOfSeparable ℚ K
  refine ⟨_, mem (e (algebraMap K Ω b.gen)), ?_, fun g fix => mem_range_inclusion fun x => ?_⟩
  · simp only [act]
    exact (Set.finite_range fun f : K →+* PadicAlgCl ℓ => i (f b.gen)).subset
      (Set.range_subset_iff.2 fun g => ⟨g.toRingHom.comp (e.comp (algebraMap K Ω)), rfl⟩)
  · rw [act, ← decomposition_apply] at fix
    exact DFunLike.congr_fun (b.algHom_ext (f := (decomposition e g).toAlgHom.comp (algebraMap K Ω).toRatAlgHom)
      (g := (algebraMap K Ω).toRatAlgHom) (e.injective (i.injective fix))) x

theorem CoefficientsIn.extend_mem (h : CoefficientsIn A ρ) (le : positive ℓ ≤ A)
    (φ : Module.Dual ℚ_[ℓ] (Fin r → PadicAlgCl ℓ)) (v : Fin r → PadicAlgCl ℓ) {f : Gal(Ω/ℚ) → ℚ_[ℓ]}
    (inside : ∀ σ, f (inclusion Ω K σ) = φ ((ρ σ).val *ᵥ v)) (outside : ∀ x ∉ (inclusion Ω K).range, f x = 0)
    (b : Gal(Ω/ℚ)) : (fun g => f (g * b)) ∈ deRham Ω A := mem_deRham.2 fun e => by
  obtain ⟨x, mem, finite, stab⟩ := exists_generator K e
  rw [mem_admissibleAlong]
  refine mem_admissible_of_cosets (α := action ℓ) (f := fun g => f (decomposition e g * b)) (le mem) finite fun γ => ?_
  simp only [map_mul (decomposition e), mul_assoc]
  by_cases hγ : decomposition e γ * b ∈ (inclusion Ω K).range
  · obtain ⟨τ, hτ⟩ := hγ
    obtain ⟨F, hF, eq⟩ := h e φ ((ρ τ).val *ᵥ v)
    refine ⟨F, hF, fun g fix => ?_⟩
    obtain ⟨σ, hσ⟩ := stab g fix
    rw [← hσ, ← hτ, ← map_mul (inclusion Ω K), inside, map_mul ρ, Units.val_mul, ← mulVec_mulVec]
    exact eq g σ fun x => by rw [← decomposition_apply, ← hσ]; rfl
  · refine ⟨0, Subalgebra.zero_mem _, fun g fix => ?_⟩
    rw [outside _ (mt (Subgroup.mul_mem_cancel_left _ (stab g fix)).1 hγ)]
    exact RingHom.map_zero _

theorem exists_matrix_mem {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {N : Subgroup G} {V : Submodule ℚ_[ℓ] (G → ℚ_[ℓ])} (h : IsCoefficients N V) (D : Submodule ℚ_[ℓ] (G → ℚ_[ℓ]))
    (conj : ∀ f ∈ D, ∀ b, (fun g => f (b⁻¹ * g * b)) ∈ D) :
    ∃ (n : ℕ) (M : G →* Matrix (Fin n) (Fin n) ℤ_[ℓ]), Continuous M ∧ N ≤ M.ker ∧
      (∀ i j, (fun g => (M g i j : ℚ_[ℓ])) ∈ D) ∧ ∀ f ∈ V, (∀ b, (fun g => f (g * b)) ∈ D) →
        ∃ c : Fin n × Fin n → ℚ_[ℓ], ∀ g, f g = ∑ a, c a * M g a.1 a.2 := by
  have := h.finite
  let W := V ⊓ ⨅ b : G, D.comap (LinearMap.funLeft ℚ_[ℓ] ℚ_[ℓ] (· * b))
  have hW (f) : f ∈ W ↔ f ∈ V ∧ ∀ b, (fun g => f (g * b)) ∈ D := and_congr_right' (Submodule.mem_iInf _)
  have translate {f} (hf : f ∈ W) (b) : (fun g => f (g * b)) ∈ W :=
    (hW _).2 ⟨h.translate_mem f hf.1 b, fun c => by simpa only [mul_assoc] using ((hW f).1 hf).2 (c * b)⟩
  obtain ⟨n, x, e, mem, le, delta, expand⟩ := exists_interpolating_basis W fun f hf => h.continuous f hf.1
  obtain ⟨M, hM⟩ : ∃ M : G → Matrix (Fin n) (Fin n) ℤ_[ℓ], ∀ g i j, (M g i j : ℚ_[ℓ]) = e j (x i * g) :=
    ⟨fun g i j => ⟨_, le j (x i * g)⟩, fun _ _ _ => rfl⟩
  have one (g) (hg : g ∈ N) : M g = 1 := Matrix.ext fun i j => PadicInt.ext (by
    rw [hM, h.invariant _ (mem j).1 _ _ hg, delta, Matrix.one_apply]; split_ifs <;> rfl)
  refine ⟨n, ⟨⟨M, one 1 N.one_mem⟩, fun g g' => Matrix.ext fun i j => PadicInt.ext ?_⟩,
    continuous_matrix fun i j => continuous_induced_rng.2 ?_, one, fun i j => ?_,
    fun f hf hD => ⟨fun a => e a.1 1 * f (x a.2), fun g => ?_⟩⟩
  · simpa [Matrix.mul_apply, PadicInt.coe_sum, hM, mul_assoc] using expand _ (translate (mem j) g') (x i * g)
  · exact ((h.continuous _ (mem j).1).comp (continuous_const_mul (x i))).congr fun g => (hM g i j).symm
  · simpa [hM] using conj _ (((hW _).1 (mem j)).2 (x i)) (x i)⁻¹
  · have hf := (hW f).2 ⟨hf, hD⟩
    have := expand _ (translate hf g) 1
    rw [one_mul] at this
    rw [this, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [expand f hf, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp [hM]; ring

theorem CoefficientsIn.exists_lattice (h : CoefficientsIn A ρ) (le : positive ℓ ≤ A) (hρ : Continuous ρ)
    (ramified : {𝔭 : Ideal (𝓞 K) | ∃ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
      ∃ σ ∈ 𝔓.inertia Gal(Ω/K), ρ σ ≠ 1}.Finite) :
    ∃ (n : ℕ) (M : Gal(Ω/ℚ) →* Matrix (Fin n) (Fin n) ℤ_[ℓ]), Continuous M ∧ (∃ first, UnramifiedFrom first M.ker) ∧
      HasPeriodsIn A M ∧ IsCoefficient M fun σ => (ρ σ).val.trace := by
  have : IsGalois K Ω := .tower_top_of_isGalois ℚ K Ω
  obtain ⟨first, unramified⟩ := exists_unramifiedFrom_inducedKernel ρ ramified
  have continuous := Units.continuous_val.comp hρ
  obtain ⟨E, _, mem⟩ := LatticeLemmas.LatticeOfBounded.exists_finite_field ρ continuous
  obtain ⟨W, hW, all⟩ := exists_isCoefficients_ker ((Units.coeHom _).comp ρ) continuous
    (LinearMap.range (E.val.toLinearMap.mapMatrix (m := Fin r) (n := Fin r)))
    fun σ => ⟨.of fun i j => ⟨_, mem σ i j⟩, rfl⟩
  rw [ρ.ker_comp_of_injective (Units.coeHom _) Units.val_injective] at hW
  obtain ⟨V, hV, extend⟩ := hW.exists_induced (N := inducedKernel ρ) (isOpenEmbedding_inclusion Ω K)
    (Subgroup.normalCore_le _)
  obtain ⟨n, M, cont, ker, periods, coeff⟩ := exists_matrix_mem hV (deRham Ω A).toSubmodule fun _ => conj_mem_deRham
  refine ⟨n, M, cont, ⟨first, unramified.mono le_rfl ker⟩, periods, ?_⟩
  let b := Module.finBasis ℚ_[ℓ] E
  choose φ hφ using fun k => LinearMap.dualMap_surjective_of_injective (f := E.val.toLinearMap) E.val.injective (b.coord k)
  have entry (i k) : ∃ c : Fin n × Fin n → ℚ_[ℓ], ∀ σ, φ k (ρ σ i i) = ∑ a, c a * M (inclusion Ω K σ) a.1 a.2 := by
    obtain ⟨f, hf, inside, outside⟩ := extend _ (all (φ k ∘ₗ entryLinearMap ℚ_[ℓ] _ i i))
    obtain ⟨c, hc⟩ := coeff f hf (h.extend_mem le (φ k ∘ₗ .proj i) (Pi.single i 1) 
      (fun σ => (inside σ).trans (by simp)) outside)
    exact ⟨c, fun σ => (inside σ).symm.trans (hc _)⟩
  choose c hc using entry
  have expand (x : E) : (x : PadicAlgCl ℓ) = ∑ k, φ k x • (b k : PadicAlgCl ℓ) := by
    have := congrArg E.val (b.sum_repr x).symm
    simp only [map_sum, map_smul, ← Module.Basis.coord_apply, ← hφ] at this
    exact this
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun a => ∑ i, ∑ k, c i k a • (b k : PadicAlgCl ℓ), funext fun σ => ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Eq.trans ?_ (expand ⟨_, mem σ i i⟩).symm)
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [hc, Finset.sum_smul]
  exact Finset.sum_congr rfl fun a _ => by simp only [Algebra.smul_def, map_mul]; ring

end FontaineMazurTheory.DeRham.Kummer
