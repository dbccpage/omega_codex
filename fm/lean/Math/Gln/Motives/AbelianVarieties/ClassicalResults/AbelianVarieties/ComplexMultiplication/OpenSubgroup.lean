import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.Properties.Basic

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.ComplexMultiplication
open Matrix Polynomial Filter Topology ShtukaTheory.Abelian
open VersalFamily (E)

variable {ℓ : ℕ} [Fact ℓ.Prime] {g p : ℕ} {X : Family ℓ g} {x : Fin X.m → Qbar} {P : ℤ[X]} {j : ℝ[X]}

namespace FOpenAux

theorem continuous_gal (B : Basic' X) (hx : X.IsPointOfBase x) : Continuous fun σ => X.gal σ x := by
  have one : Tendsto (fun σ => X.gal σ x) (𝓝 1) (𝓝 1) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨j, hj⟩ := ((tendsto_inv_pow (ℓ := ℓ)).eventually_lt_const hε).exists
    set a : HomologyBasisIndex g → ℚ_[ℓ] := fun l => (Pi.single (M := fun _ => ℤ) k 1 l : ℤ) / ℓ ^ j
    filter_upwards [eventually_fixed x, eventually_fixed (X.torsion x a)] with σ e f
    have := (B.gal_torsion σ a hx).symm
    rw [e, f, B.same_torsion hx] at this
    rw [dist_eq_norm]
    exact (norm_sub_le_of_torsion i k (by rwa [ShtukaTheory.Abelian.coe_one, one_mulVec])).trans_lt hj
  refine continuous_iff_continuousAt.2 fun σ => ?_
  rw [ContinuousAt, ← map_mul_left_nhds_one σ, tendsto_map'_iff]
  refine (mul_one (X.gal σ x) ▸ one.const_mul (X.gal σ x)).congr' ?_
  filter_upwards [eventually_fixed x] with τ e
  simp [B.gal_mul hx, e]

theorem exists_mem_nhds_of_cover {Y ι : Type} [TopologicalSpace Y] [BaireSpace Y] [Countable ι] {U : Set Y} {y : Y}
    (hU : U ∈ 𝓝 y) {T : ι → Set Y} (c : ∀ i, IsClosed (T i)) (h : ∀ z ∈ U, ∃ i, z ∈ T i) : ∃ z ∈ U, ∃ i, T i ∈ 𝓝 z := by
  have d := dense_iUnion_interior_of_closed (f := fun o : Option ι => o.elim (interior U)ᶜ T)
    (fun o => by cases o; exacts [isOpen_interior.isClosed_compl, c _])
    (Set.eq_univ_of_forall fun z => Set.mem_iUnion.2 <| by
      by_cases m : z ∈ interior U
      · obtain ⟨i, k⟩ := h z (interior_subset m)
        exact ⟨some i, k⟩
      · exact ⟨none, m⟩)
  obtain ⟨z, m, k⟩ := d.inter_open_nonempty _ isOpen_interior ⟨y, mem_interior_iff_mem_nhds.2 hU⟩
  obtain ⟨o, k⟩ := Set.mem_iUnion.1 k
  cases o with
  | none => exact (interior_subset k m).elim
  | some i => exact ⟨z, interior_subset m, i, mem_interior_iff_mem_nhds.1 k⟩

theorem intMat_one (R : Type) [Ring R] : intMat R (1 : Mx g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem exists_induces_of_commute {D : DeligneModule g p P j} {e : Qbar →+* ℂ} {f f' c : Mx g ℤ}
    (h : X.IsSimilar D x e 1 (intMat ℝ f)) (l : f' * f = 1) (r : f * f' = 1) (k : c * D.F = D.F * c) :
    ∃ L, Induces X (e ∘ x) (e ∘ x) (f * c * f') L := by
  let π := X.period (e ∘ x)
  let A : E g →ₗ[ℝ] E g := π.toLinearMap ∘ₗ mulVecLin (intMat ℝ (f * c * f')) ∘ₗ π.symm.toLinearMap
  have hA (a) : A (π a) = π (intMat ℝ (f * c * f') *ᵥ a) := by simp [A]
  have hf (a) : A (π (intMat ℝ f *ᵥ a)) = π (intMat ℝ f *ᵥ intMat ℝ c *ᵥ a) := by
    rw [hA, mulVec_mulVec, mulVec_mulVec, ← intMat_mul, ← intMat_mul, mul_assoc, l, mul_one]
  have cm : Commute (intMat ℝ c) (aeval (intMat ℝ D.F) j) :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℝ _)
      (by rw [Commute, SemiconjBy, ← intMat_mul, ← intMat_mul, k])
  have hI (w) : A (Complex.I • w) = Complex.I • A w := by
    obtain ⟨a, rfl⟩ : ∃ a, w = π (intMat ℝ f *ᵥ a) := ⟨intMat ℝ f' *ᵥ π.symm w, by
      rw [mulVec_mulVec, ← intMat_mul, r, intMat_one, one_mulVec, LinearEquiv.apply_symm_apply]⟩
    rw [← h.complex, hf, hf, ← h.complex, mulVec_mulVec a, mulVec_mulVec a (aeval _ _), cm.eq]
  have split (z : ℂ) (w : E g) : z • w = z.re • w + z.im • Complex.I • w := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  refine ⟨⟨A.toAddHom, fun z w => ?_⟩, hA⟩
  change A (z • w) = z • A w
  rw [split z w, split z (A w), map_add, map_smul, map_smul, hI]

theorem eventually_roots (h : Sep P) : ∀ᶠ ρ : GalQ in 𝓝 1, ∀ a : Qbar, aeval a P = 0 → ρ a = a := by
  filter_upwards [eventually_fixed ((↑) : (P.map (Int.castRingHom ℚ)).rootSet Qbar → Qbar)] with ρ k a ha
  refine congrFun k ⟨a, mem_rootSet.2 ⟨h.ne_zero, ?_⟩⟩
  rw [← algebraMap_int_eq, aeval_map_algebraMap]
  exact ha

end FOpenAux
open FOpenAux

variable (ℓ) in
theorem fOpen (centre : ACentre) : OpenSubgroupActsThroughFrobeniusLift ℓ := by
  intro g p X P j D e x f B tr sep h
  obtain ⟨r, c, hc, cen⟩ := centre g D.F P sep D.root
  obtain ⟨f', r₁⟩ := h.unit.exists_right_inv
  have l₁ := mul_eq_one_comm.1 r₁
  obtain ⟨b', r₂⟩ := (B.isUnit_betti h.on e).exists_right_inv
  have r₃ : intMat ℤ_[ℓ] f * intMat ℤ_[ℓ] f' = 1 := by rw [← intMat_mul, r₁, intMat_one]
  have l₃ := mul_eq_one_comm.1 r₃
  have r₄ : X.betti x e * intMat ℤ_[ℓ] f * (intMat ℤ_[ℓ] f' * b') = 1 := by
    rw [mul_assoc, ← mul_assoc (intMat ℤ_[ℓ] f), r₃, one_mul, r₂]
  let n (ρ : GalQ) : Mx g ℤ_[ℓ] := intMat ℤ_[ℓ] f' * b' * X.gal ρ x * (X.betti x e * intMat ℤ_[ℓ] f)
  have cont : Continuous n := (continuous_const.matrix_mul (continuous_gal B h.on)).matrix_mul continuous_const
  have unit (ρ) : IsUnit (n ρ) :=
    ((IsUnit.of_mul_eq_one_right _ r₄).mul (B.isUnit_gal h.on ρ)).mul (IsUnit.of_mul_eq_one _ r₄)
  have back (ρ) : X.betti x e * intMat ℤ_[ℓ] f * n ρ = X.gal ρ x * (X.betti x e * intMat ℤ_[ℓ] f) := by
    simp only [n]
    rw [mul_assoc (_ * b'), ← mul_assoc, r₄, one_mul]
  have mul (σ ρ : GalQ) (k : ρ ∘ x = x) : n (σ * ρ) = n σ * n ρ := by
    change _ * X.gal (σ * ρ) x * _ = _ * X.gal σ x * _ * n ρ
    rw [B.gal_mul h.on, k, mul_assoc _ _ (n ρ), back]
    simp only [mul_assoc]
  have : Countable (Mx g ℤ) := inferInstanceAs (Countable (HomologyBasisIndex g → HomologyBasisIndex g → ℤ))
  obtain ⟨σ, -, c', near⟩ := exists_mem_nhds_of_cover (eventually_fixed x)
    (T := fun c' : Fin r → Mx g ℤ => {ρ | ∀ i, n ρ * intMat ℤ_[ℓ] (c i) = intMat ℤ_[ℓ] (c' i) * n ρ})
    (fun c' => by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_eq (cont.matrix_mul continuous_const) (continuous_const.matrix_mul cont))
    fun ρ (k : ρ ∘ x = x) => by
      obtain ⟨G, τ, -, -, t⟩ := tr x e ρ (b' * X.gal ρ x * X.betti x e) 1 h.on
        (by rw [IsMove, k, mul_assoc b', ← mul_assoc _ b', r₂, one_mul]) one_pos
      have key (i) : ∃ d, n ρ * intMat ℤ_[ℓ] (c i) = intMat ℤ_[ℓ] d * n ρ := by
        obtain ⟨L, hL⟩ := exists_induces_of_commute h.similar l₁ r₁ (hc i)
        obtain ⟨d, -, -, q, -⟩ := t _ L hL
        have e₁ : n ρ = intMat ℤ_[ℓ] f' * (b' * X.gal ρ x * X.betti x e) * intMat ℤ_[ℓ] f := by simp only [n, mul_assoc]
        refine ⟨f' * d * f, ?_⟩
        rw [e₁]
        generalize b' * X.gal ρ x * X.betti x e = S at q ⊢
        simp only [intMat_mul] at q ⊢
        calc _ = intMat ℤ_[ℓ] f' * (S * (intMat ℤ_[ℓ] f * intMat ℤ_[ℓ] (c i) * intMat ℤ_[ℓ] f')) * intMat ℤ_[ℓ] f := by
              simp only [mul_assoc, l₃, mul_one]
          _ = intMat ℤ_[ℓ] f' * intMat ℤ_[ℓ] d * (intMat ℤ_[ℓ] f * intMat ℤ_[ℓ] f') * S * intMat ℤ_[ℓ] f := by
              rw [q, r₃]; simp only [mul_assoc, one_mul]
          _ = _ := by simp only [mul_assoc]
      choose c' hc' using key
      exact ⟨c', hc'⟩
  clear_value n
  have self := mem_of_mem_nhds near
  rw [← map_mul_left_nhds_one σ, mem_map] at near
  obtain ⟨K, _, le⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1
    (inter_mem (eventually_fixed x) (inter_mem (eventually_roots sep) near))
  refine ⟨K.fixingSubgroup, K.fixingSubgroup_isOpen, fun ρ m => ?_⟩
  obtain ⟨k, roots, q⟩ := le m
  have k : ρ ∘ x = x := k
  have cast (d : Mx g ℤ) : (intMat ℤ_[ℓ] d).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) = intMat ℚ_[ℓ] d := by
    ext a b; exact PadicInt.coe_intCast _
  have mem := cen ℚ_[ℓ] ((n ρ).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ])) fun i => by
    have q : n (σ * ρ) * intMat ℤ_[ℓ] (c i) = intMat ℤ_[ℓ] (c' i) * n (σ * ρ) := q i
    have s : n σ * intMat ℤ_[ℓ] (c i) = intMat ℤ_[ℓ] (c' i) * n σ := self i
    rw [mul σ ρ k, ← mul_assoc, ← s, mul_assoc, mul_assoc, (unit σ).mul_right_inj] at q
    rw [← cast, ← ShtukaTheory.Abelian.coe_mul, ← ShtukaTheory.Abelian.coe_mul, q]
  rw [Algebra.adjoin_singleton_eq_range_aeval] at mem
  obtain ⟨s, hs⟩ := mem
  refine ⟨k, roots, s, ?_⟩
  have hs : aeval (intMat ℚ_[ℓ] D.F) s = (n ρ).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) := hs
  rw [hs, ← ShtukaTheory.Abelian.coe_mul, back, mul_assoc]

end AbelianMotives.ClassicalResults₂.ComplexMultiplication
