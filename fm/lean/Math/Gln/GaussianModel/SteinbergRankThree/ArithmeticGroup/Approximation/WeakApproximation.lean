import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Approximation.SL3AlmostSimple
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.SimpleAlgebra
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.LevelsAndLattice
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Splitting
import Mathlib.Topology.Algebra.IsOpenUnits

namespace SteinbergRankThree

open Filter Topology
open scoped MatrixGroups commutatorElement

theorem isOpenUnits_of_adjugate {K A : Type*} [NormedField K] [Ring A] [Algebra K A] [TopologicalSpace A] [ContinuousSMul K A] {d : A → K} {adj : A → A}
    (cd : Continuous d) (ca : Continuous adj) (u : ∀ x, IsUnit x ↔ d x ≠ 0) (e : ∀ x, x * adj x = d x • 1) : IsOpenUnits A := by
  refine ⟨Units.isEmbedding_val_mk' (f := fun x => (d x)⁻¹ • adj x) ((cd.continuousOn.inv₀ fun x => (u x).1).smul ca.continuousOn) fun x => ?_, ?_⟩
  · exact Units.eq_inv_of_mul_eq_one_left (by rw [mul_smul_comm, e, inv_smul_smul₀ ((u _).1 x.isUnit)])
  · convert isOpen_ne_fun cd (continuous_const (y := 0)) using 1; exact Set.ext u

theorem isOpenUnits_pi {ι : Type*} [Finite ι] (A : ι → Type*) [∀ i, Monoid (A i)] [∀ i, TopologicalSpace (A i)] [∀ i, IsOpenUnits (A i)] :
    IsOpenUnits (∀ i, A i) :=
  ⟨(IsOpenEmbedding.piMap fun i => IsOpenUnits.isOpenEmbedding_unitsVal (M := A i)).comp ContinuousMulEquiv.piUnits.toHomeomorph.isOpenEmbedding⟩

instance {K : Type*} [NormedField K] : IsOpenUnits (M3 K) :=
  isOpenUnits_of_adjugate continuous_id.matrix_det continuous_id.matrix_adjugate (by simp [Matrix.isUnit_iff_isUnit_det]) Matrix.mul_adjugate

variable [Datum]

instance {K : Type} [NormedField K] [Algebra E K] : IsOpenUnits (Alg K) :=
  isOpenUnits_of_adjugate (adj := fun x => x ^ 2 - trd x • x + reducedMiddleCoeff x • 1) continuous_reducedNorm₂ (by fun_prop) (by simp [← isUnit_reducedNorm]) fun x => by
    rw [mul_add, mul_sub, ← pow_succ', Alg.cube, mul_smul_comm, mul_smul_comm, mul_one, sq, Algebra.algebraMap_eq_smul_one]; abel

theorem Γ.mem_closure {A : Type*} [Ring A] [TopologicalSpace A] [IsTopologicalRing A] [IsOpenUnits A] {φ : D →+* A} (d : DenseRange φ) {x : Aˣ}
    (h : x ∈ commutator Aˣ) : x.1 ∈ closure (Set.range fun γ : Γ => φ γ.1) := by
  obtain s | n := subsingleton_or_nontrivial A
  · exact subset_closure ⟨1, Subsingleton.elim ..⟩
  let f := Units.map φ.toMonoidHom
  have d : DenseRange f := (d.preimage IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap).mono <| by
    exact fun u ⟨a, e⟩ => ⟨.mk0 a fun z => u.ne_zero (by rw [← e, z, map_zero]), Units.ext e⟩
  have : commutator Aˣ ≤ (Γ.map f).topologicalClosure := Subgroup.commutator_le.2 fun a _ b _ =>
    d.induction_on₂ (p := fun a b => ⁅a, b⁆ ∈ (Γ.map f).topologicalClosure)
      (isClosed_closure.preimage (f := fun p : Aˣ × Aˣ => p.1 * p.2 * p.1⁻¹ * p.2⁻¹) (by fun_prop))
      (fun a b => subset_closure ⟨⁅a, b⁆, Abelianization.commutator_subset_ker _ (Subgroup.commutator_mem_commutator trivial trivial),
        map_commutatorElement ..⟩) a b
  exact map_mem_closure Units.continuous_val (this h) (by rintro _ ⟨γ, m, rfl⟩; exact ⟨⟨γ, m⟩, rfl⟩)

theorem Γ.denseRange_of_mat {K : Type*} [NormedField K] {φ : D →+* M3 K} (d : DenseRange φ) {f : Γ → SL(3, K)} (e : ∀ γ, (f γ).1 = φ γ.1) :
    DenseRange f := by
  refine Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.dense_iff.2 fun g : SL(3, K) => ?_
  have := Subgroup.mem_map_of_mem Matrix.SpecialLinearGroup.toGL (SL3.commutator_eq_top.ge (Subgroup.mem_top g))
  rw [commutator, Subgroup.map_commutator] at this
  exact closure_mono (Set.range_subset_iff.2 fun γ => by exact ⟨_, ⟨γ, rfl⟩, e γ⟩) (mem_closure d (Subgroup.commutator_mono le_top le_top this))

theorem Split.denseRange_slAt {K : Type} [NormedField K] (s : Split K) : DenseRange fun γ => s.slAt (Γ.toG γ) :=
  Γ.denseRange_of_mat (φ := s.mat.comp addr) ((Function.LeftInverse.surjective s.mat_single).denseRange.comp denseRange_addr s.continuous_mat) fun _ => rfl

theorem Γ.mem_closure_pi {ι : Type*} [Finite ι] {K : ι → Type} [∀ i, NormedField (K i)] [∀ i, Algebra E (K i)]
    (d : DenseRange fun a i => Alg.of (K i) a) {x : ∀ i, Alg (K i)} (h : ∀ i, reducedNorm₂ (x i) = 1) :
    x ∈ closure (Set.range fun (γ : Γ) i => Alg.of (K i) γ.1) := by
  have := isOpenUnits_pi fun i => Alg (K i)
  have u (i) : IsUnit (x i) := isUnit_reducedNorm.1 (h i ▸ isUnit_one)
  have := Subgroup.mem_map_of_mem MulEquiv.piUnits.symm.toMonoidHom <|
    (Subgroup.commutator_pi_pi_of_finite (fun i => (⊤ : Subgroup (Alg (K i))ˣ)) fun _ => ⊤).ge (x := fun i => (u i).unit) fun i _ => Alg.mem_commutator (h i)
  rw [Subgroup.map_commutator] at this
  exact mem_closure (φ := RingHom.pi fun i => Alg.of (K i)) d (Subgroup.commutator_mono le_top le_top this)

theorem Γ.exists_near_pi {ι : Type*} [Finite ι] {K : ι → Type} [∀ i, NormedField (K i)] [∀ i, Algebra E (K i)] (φ : ∀ i, Scal →ₐ[E] K i)
    (c : ∀ i, Continuous (φ i)) (s : ∀ a : ∀ i, Alg (K i), ∃ x, ∀ i, Alg.map (φ i) x = a i) (x : G) {ε : ι → ℝ} (pos : ∀ i, 0 < ε i) :
    ∃ γ : Γ, ∀ i, ‖Alg.coords (Alg.map (φ i) (addr γ.1 - x.1.1))‖ < ε i := by
  have s : Function.Surjective fun x i => Alg.map (φ i) x := fun a => (s a).imp fun _ => funext
  have d := s.denseRange.comp denseRange_addr (continuous_pi fun i => Alg.continuous_map (c i))
  simp only [Function.comp_def, Alg.map_of] at d
  have e : ∀ᶠ y in 𝓝 fun i => Alg.map (φ i) x.1.1, ∀ i, ‖Alg.coords (y i - Alg.map (φ i) x.1.1)‖ < ε i := eventually_all.2 fun i =>
    ContinuousAt.eventually_lt (Continuous.continuousAt (.norm (Alg.coords.continuous.comp' (by fun_prop)))) continuousAt_const (by simpa using pos i)
  obtain ⟨_, a, γ, rfl⟩ := mem_closure_iff_nhds.1 (mem_closure_pi d (by simp)) _ e
  exact ⟨γ, fun i => by rw [map_sub, Alg.map_of]; exact a i⟩

end SteinbergRankThree
