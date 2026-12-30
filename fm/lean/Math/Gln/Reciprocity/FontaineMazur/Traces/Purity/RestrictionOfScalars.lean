import Gln.Reciprocity.FontaineMazur.Traces.Purity.Lattice
import Gln.Reciprocity.FontaineMazur.DeRham.Purity.Constituent
import Gln.ForMathlib.Lattices.LatticeLemmas

noncomputable section

open Finset Matrix FontaineMazurTheory.Character FontaineMazurTheory.DeRham.Purity

namespace FontaineMazurTheory.Traces.Purity

variable {G n : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Fintype n] [DecidableEq n]
  {ℓ : ℕ} [Fact ℓ.Prime] {N H : Subgroup G}

theorem exists_descent {A B : Type} [CommRing A] [CommRing B] [TopologicalSpace A] [TopologicalSpace B]
    (f : A →+* B) (embedding : Topology.IsEmbedding f) (ρ : G →* Matrix n n B) (continuous : Continuous ρ)
    (mem : ∀ g i j, ρ g i j ∈ Set.range f) :
    ∃ σ : G →* Matrix n n A, Continuous σ ∧ ρ.ker ≤ σ.ker ∧ ∀ g, (ρ g).trace = f (σ g).trace := by
  choose σ hσ using mem
  have eq (g) : f.mapMatrix (of (σ g)) = ρ g := Matrix.ext (hσ g)
  have injective : Function.Injective (f.mapMatrix (m := n)) := Matrix.map_injective embedding.injective
  refine ⟨⟨⟨fun g => of (σ g), injective (by simp only [eq, map_one])⟩, fun _ _ => injective (by simp only [eq, map_mul])⟩,
    continuous_matrix fun i j => embedding.continuous_iff.2 ((continuous.matrix_elem i j).congr fun g => (hσ g i j).symm),
    fun g h => injective ((eq g).trans (Eq.trans h (map_one _).symm)), fun g => ?_⟩
  rw [← eq, AddMonoidHom.map_trace]; rfl

theorem exists_induced [H.FiniteIndex] [hN : N.Normal] (isOpen : IsOpen (H : Set G)) {τ : G → PadicAlgCl ℓ}
    (ρ : H →* Matrix n n (PadicAlgCl ℓ)) (continuous : Continuous ρ) (le : N ≤ ρ.ker.map H.subtype)
    (zero : ∀ g ∉ H, τ g = 0) (eq : ∀ h : H, τ h = (ρ h).trace) :
    ∃ (m : ℕ) (M : G →* Matrix (Fin m × n) (Fin m × n) (PadicAlgCl ℓ)), Continuous M ∧ N ≤ M.ker ∧
      IsCoefficientOn H τ M ∧ ∀ g, (M g).trace = ind H τ g := by
  obtain ⟨m, x, hx⟩ := exists_isTransversal (le_top (a := H))
  have conj := (Linear.isTrace ρ zero eq).conj
  obtain rfl := Linear.eq_trace_extend ρ zero eq
  let M := (Linear.inducedMatrix ρ hx).comp Subgroup.topEquiv.symm.toMonoidHom
  have entry (g a b) : M g a b = Linear.extend ρ ((x a.1)⁻¹ * g * x b.1) a.2 b.2 := rfl
  have extended : Continuous (Linear.extend ρ) := by
    rw [← continuousOn_univ, ← Set.union_compl_self (H : Set G)]
    refine .union_of_isOpen ?_ (continuousOn_const.congr fun g h => Linear.extend_of_notMem ρ h) isOpen
      (H.isClosed_of_isOpen isOpen).isOpen_compl
    exact continuousOn_iff_continuous_restrict.2 (continuous.congr fun h => (Linear.extend_coe ρ h).symm)
  obtain ⟨i, mem, -⟩ := hx.existsUnique 1 trivial
  refine ⟨m, M, continuous_matrix fun a b => ?_, fun g hg => ?_,
    ⟨∑ a, entryLinearMap _ _ (i, a) (i, a), fun g _ => ?_⟩,
    fun g => (Linear.trace_inducedMatrix ρ hx _).trans
      (hx.ind_eq (τ := fun g => (Linear.extend ρ g).trace) conj g).symm⟩
  · simp only [entry]
    exact (extended.comp (by fun_prop)).matrix_elem _ _
  · rw [MonoidHom.mem_ker, ← M.map_one]
    ext a b : 1
    obtain ⟨h, one, same : (h : G) = _⟩ := le (hN.conj_mem' g hg (x b.1))
    rw [entry, entry, show (x a.1)⁻¹ * g * x b.1 = (x a.1)⁻¹ * 1 * x b.1 * h by rw [same]; group,
      Linear.extend_mul ρ (.inr h.2), Linear.extend_coe, MonoidHom.mem_ker.1 one, mul_one]
  · rw [LinearMap.sum_apply]
    exact (conj (x i) (by simpa using mem) g).symm

variable [CompactSpace G]

theorem isLattice_of_padic (ρ : G →* Matrix n n ℚ_[ℓ]) (continuous : Continuous ρ) (le : N ≤ ρ.ker) :
    IsLattice N fun g => algebraMap _ (PadicAlgCl ℓ) (ρ g).trace := by
  let P (x : n → G × n) : Matrix n n ℚ_[ℓ] := of fun i j => ρ (x j).1 i (x j).2
  obtain ⟨x, largest⟩ : ∃ x, ∀ y, ‖(P y).det‖ ≤ ‖(P x).det‖ := by
    let _ : TopologicalSpace n := ⊥
    have : DiscreteTopology n := ⟨rfl⟩
    have column (i : n) : Continuous fun a : G × n => ρ a.1 i a.2 :=
      continuous_prod_of_discrete_right.2 fun j => continuous.matrix_elem i j
    have : Continuous P := continuous_matrix fun i j => (column i).comp (continuous_apply j)
    obtain ⟨x, -, h⟩ := isCompact_univ.exists_isMaxOn ⟨fun j => (1, j), trivial⟩ this.matrix_det.norm.continuousOn
    exact ⟨x, isMaxOn_univ_iff.1 h⟩
  have pos : 0 < ‖(P x).det‖ := lt_of_lt_of_le (by rw [show P (1, ·) = ρ 1 from rfl]; simp) (largest (1, ·))
  have unit := (norm_pos_iff.1 pos).isUnit
  let f : Matrix n n ℚ_[ℓ] →* Matrix n n ℚ_[ℓ] :=
    ⟨⟨fun A => (P x)⁻¹ * (A * P x), by simp [nonsing_inv_mul _ unit]⟩,
      fun A B => by simp only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ unit]⟩
  obtain ⟨σ, hσ, ker, trace⟩ := exists_descent PadicInt.Coe.ringHom .subtypeVal (f.comp ρ)
    (continuous_const.matrix_mul (continuous.matrix_mul continuous_const)) fun g i j => by
      refine ⟨⟨_, le_of_mul_le_mul_left ?_ pos⟩, rfl⟩
      rw [mul_one, ← norm_mul]
      refine le_of_eq_of_le (congrArg _ ?_) (largest (Function.update x i (g * (x j).1, (x j).2)))
      refine (congrFun (det_smul_inv_mulVec_eq_cramer (P x) (fun k => (ρ g * P x) k j) unit) i).trans ?_
      rw [cramer_apply]
      congr 1
      ext a b : 1
      obtain rfl | ne := eq_or_ne b i <;> simp [P, mul_apply, *]
  refine isLattice_of σ hσ ((le_ker_comp le f).trans ker) fun g => ?_
  have : (f.comp ρ g).trace = (ρ g).trace :=
    (trace_mul_comm _ _).trans (by rw [mul_nonsing_inv_cancel_right _ _ unit])
  rw [← this, trace]; rfl

theorem exists_restriction [T2Space G] (ρ : G →* Matrix n n (PadicAlgCl ℓ)) (continuous : Continuous ρ)
    (le : N ≤ ρ.ker) : ∃ (J : Type) (_ : Fintype J) (s : J → PadicAlgCl ℓ →+* PadicAlgCl ℓ),
      (∃ j, ∀ g, s j (ρ g).trace = (ρ g).trace) ∧ IsLattice N (∑ j, fun g => s j (ρ g).trace) := by
  let e := Fintype.equivFin n
  obtain ⟨L, _, mem⟩ := LatticeLemmas.LatticeOfBounded.exists_finite_field
    ((reindexRingEquiv (PadicAlgCl ℓ) e).toMonoidHom.comp ρ).toHomUnits (continuous.matrix_submatrix _ _)
  obtain ⟨σ, hσ, ker, trace⟩ := exists_descent (algebraMap L (PadicAlgCl ℓ)) .subtypeVal ρ continuous
    fun g i j => ⟨⟨ρ g i j, by simpa using mem g (e i) (e j)⟩, rfl⟩
  let b := Module.finBasis ℚ_[ℓ] L
  have lifted (s : L →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ) (g) :
      (s.liftNormal (PadicAlgCl ℓ)).toRingHom (ρ g).trace = s (σ g).trace :=
    trace g ▸ s.liftNormal_commutes _ _
  refine ⟨L →ₐ[ℚ_[ℓ]] PadicAlgCl ℓ, inferInstance, fun s => (s.liftNormal _).toRingHom,
    ⟨L.val, fun g => (lifted _ g).trans (trace g).symm⟩, ?_⟩
  have linear : Continuous (Algebra.leftMulMatrix b) :=
    (Algebra.leftMulMatrix b).toLinearMap.continuous_of_finiteDimensional
  convert isLattice_of_padic (((compRingEquiv n _ ℚ_[ℓ]).toMonoidHom.comp
      (Algebra.leftMulMatrix b).toRingHom.mapMatrix.toMonoidHom).comp σ)
    (continuous_matrix fun i j => (linear.comp (hσ.matrix_elem i.1 j.1)).matrix_elem i.2 j.2)
    (le_ker_comp (le.trans ker) _) using 1
  funext g
  simp only [Finset.sum_apply, lifted]
  rw [← trace_eq_sum_embeddings, Matrix.trace, Matrix.trace, map_sum, Fintype.sum_prod_type]
  simp only [Algebra.trace_eq_matrix_trace b]; rfl

end FontaineMazurTheory.Traces.Purity
