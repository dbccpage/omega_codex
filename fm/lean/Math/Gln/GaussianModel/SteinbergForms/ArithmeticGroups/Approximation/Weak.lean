import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Approximation.WeakApproximation
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.DivisionAlgebra.CyclicAlgebra
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LocalCommutators
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.SpecialLinear
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.SimpleAlgebra
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.LatticeLevels
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.SplitPlace
import Mathlib.Topology.Algebra.IsOpenUnits

namespace SteinbergForms

open Filter Topology GaussianFoundations.Ideles Function
open SteinbergRankThree (isOpenUnits_of_adjugate isOpenUnits_pi)
open scoped MatrixGroups commutatorElement

instance [Base] {K : Type*} [NormedField K] : IsOpenUnits (Mat K) :=
  isOpenUnits_of_adjugate continuous_id.matrix_det continuous_id.matrix_adjugate (by simp [Matrix.isUnit_iff_isUnit_det]) Matrix.mul_adjugate

set_option linter.unusedSectionVars false

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {S : Finset (Place F)}

theorem denseRange_comp_of {A : Type*} [Ring A] [TopologicalSpace A] (φ : Alg B (Away S) →+* A) (c : Continuous φ) (s : Surjective φ) (v)
    (z : ∀ x, φ (Scal.single S v 1 • x) = 0) : DenseRange fun a => φ (Alg.of _ a) := by
  let ψ (x : Alg B (Away {v})) := φ (Alg.coords.symm fun i => Away.proj S (Away.adele (Alg.coords x i)))
  have e (x : Alg B (Adele F)) : ψ (Alg.map (Away.projₐ {v}) x) = φ (Alg.map (Away.projₐ S) x) := by
    rw [← sub_zero (φ (Alg.map _ x)), ← z (Alg.map (Away.projₐ S) x), ← map_sub]
    exact congrArg φ (Alg.ext_coord fun i => by simp [Alg.coord_map, Away.adele_proj, Away.adele_one, Away.idem, sub_mul, Scal.single])
  have o : Surjective ψ := (s.comp (Alg.map_surjective (φ := Away.projₐ S) Away.proj_surjective)).forall.2 fun x => ⟨_, e x⟩
  convert o.denseRange.comp (Alg.denseRange_of (by simp)) (c.comp (by fun_prop)) using 2 with a
  simpa using (e (Alg.of _ a)).symm

theorem Γ.mem_closure {A : Type*} [Ring A] [TopologicalSpace A] [IsTopologicalRing A] [IsOpenUnits A] {φ : B →+* A} (d : DenseRange φ) {x : Aˣ}
    (h : x ∈ commutator Aˣ) : x.1 ∈ closure (Set.range fun γ : Gamma B => φ γ.1) := by
  obtain s | n := subsingleton_or_nontrivial A
  · exact subset_closure ⟨1, Subsingleton.elim ..⟩
  let f := Units.map φ.toMonoidHom
  have d : DenseRange f := (d.preimage IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap).mono <| by
    exact fun u ⟨a, e⟩ => ⟨.mk0 a fun z => u.ne_zero (by rw [← e, z, map_zero]), Units.ext e⟩
  have : commutator Aˣ ≤ ((Gamma B).map f).topologicalClosure := Subgroup.commutator_le.2 fun a _ b _ =>
    d.induction_on₂ (p := fun a b => ⁅a, b⁆ ∈ ((Gamma B).map f).topologicalClosure)
      (isClosed_closure.preimage (f := fun p : Aˣ × Aˣ => p.1 * p.2 * p.1⁻¹ * p.2⁻¹) (by fun_prop))
      (fun a b => subset_closure ⟨⁅a, b⁆, Abelianization.commutator_subset_ker _ (Subgroup.commutator_mem_commutator trivial trivial),
        map_commutatorElement ..⟩) a b
  exact map_mem_closure Units.continuous_val (this h) (by rintro _ ⟨γ, m, rfl⟩; exact ⟨⟨γ, m⟩, rfl⟩)

theorem Γ.denseRange_of_mat {K : Type*} [NormedField K] {φ : B →+* Mat K} (d : DenseRange φ) {f : Gamma B → SL(n, K)} (e : ∀ γ, (f γ).1 = φ γ.1) :
    DenseRange f := by
  refine Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.dense_iff.2 fun g : SL(n, K) => ?_
  have := Subgroup.mem_map_of_mem Matrix.SpecialLinearGroup.toGL (SLn.commutator_eq_top.ge (Subgroup.mem_top g))
  rw [commutator, Subgroup.map_commutator] at this
  exact closure_mono (Set.range_subset_iff.2 fun γ => by exact ⟨_, ⟨γ, rfl⟩, e γ⟩) (mem_closure d (Subgroup.commutator_mono le_top le_top this))

theorem Split.denseRange_slAt {K : Type} [NormedField K] (s : Split B (Away S) K) : DenseRange fun γ => s.slAt (NormOneGroup.of _ γ) :=
  Γ.denseRange_of_mat (φ := s.mat.comp (Alg.of _)) (e := fun _ => rfl) <| by
    obtain ⟨v, z⟩ : ∃ v, s.val (Scal.single S v 1) = 0 := by
      by_contra! h
      refine mul_ne_zero (h (lam 0)) (h (lam 1)) ?_
      rw [← map_mul, ← map_zero s.val]
      refine congrArg _ (Scal.ext (by simp) fun v k => ?_)
      obtain p | p := (lam_injective.ne zero_ne_one).ne_or_ne v <;> simp [Scal.fin_single_ne k p.symm]
    exact denseRange_comp_of s.mat s.continuous_mat (LeftInverse.surjective s.mat_single) v (by simp [z])

theorem Γ.mem_closure_places {ι : Type*} [Finite ι] {K : ι → Type} [∀ i, NormedField (K i)] [∀ i, Algebra F (K i)]
    (d : DenseRange fun (a : B) i => Alg.of (K i) a) (h' : ∀ i (x : (Alg B (K i))ˣ), reducedNorm₂ x.1 = 1 → x ∈ closure (commutator (Alg B (K i))ˣ : Set _))
    {x : ∀ i, Alg B (K i)} (h : ∀ i, reducedNorm₂ (x i) = 1) :
    x ∈ closure (Set.range fun (γ : Gamma B) i => Alg.of (K i) γ.1.1) := by
  have := isOpenUnits_pi fun i => Alg B (K i)
  have u (i) : IsUnit (x i) := isUnit_reducedNorm₂.1 (h i ▸ isUnit_one)
  have k : (fun i => (u i).unit) ∈ closure (Set.univ.pi fun i => (commutator (Alg B (K i))ˣ : Set _)) := mem_closure_pi.2 fun i _ => h' i _ (h i)
  refine closure_closure.subset (map_mem_closure (f := fun (y : ∀ i, (Alg B (K i))ˣ) i => (y i).1) (by fun_prop) k fun y m => ?_)
  have := Subgroup.mem_map_of_mem MulEquiv.piUnits.symm.toMonoidHom <|
    (Subgroup.commutator_pi_pi_of_finite (fun i => (⊤ : Subgroup (Alg B (K i))ˣ)) fun _ => ⊤).ge (x := y) m
  rw [Subgroup.map_commutator] at this
  exact mem_closure (φ := RingHom.pi fun i => Alg.of (K i)) d (Subgroup.commutator_mono le_top le_top this)

theorem Γ.exists_near {T : Set (Place F)} (fin : T.Finite) (x : NormOneGroup B (Away S)) {ε : Place F → ℝ} (pos : ∀ v, 0 < ε v) :
    ∃ γ : Gamma B, ∀ v ∈ T, ∀ h, ‖Alg.coords (Addr.fin v h (Alg.of _ γ.1.1 - x.1.1))‖ < ε v := by
  classical
  have := (fin.sdiff (t := S)).fintype
  have := SteinbergRankThree.Example.infinite_places F
  obtain ⟨w, o⟩ := fin.exists_notMem
  let φ := RingHom.pi fun v : ↥(T \ S) => Addr.fin (B := B) (S := S) v.1 v.2.2
  have q (x) (v : ↥(T \ S)) : φ x v = Addr.fin (S := S) v.1 v.2.2 x := rfl
  have d := denseRange_comp_of φ (continuous_pi fun v => Addr.continuous_fin _) (fun a => ⟨∑ v, Addr.single (S := S) v.1 v.2.2 (a v), funext fun v => by
      rw [q, map_sum, Fintype.sum_eq_single v fun w n => Addr.fin_single_ne (S := S) v.2.2 w.2.2 (Subtype.val_injective.ne n.symm) (a w)]
      exact Addr.fin_single _ (a v)⟩) w fun x => funext fun v => by
    rw [q, Addr.fin_smul, Scal.fin_single_ne _ (ne_of_mem_of_not_mem v.2.1 o), zero_smul]; rfl
  have e : ∀ᶠ y in 𝓝 (φ x.1.1), ∀ i, ‖Alg.coords (y i - φ x.1.1 i)‖ < ε i := eventually_all.2 fun i =>
    ContinuousAt.eventually_lt (Continuous.continuousAt (.norm (Alg.coords.continuous.comp' (by fun_prop)))) continuousAt_const (by simpa using pos i)
  rw [show (fun a => φ (Alg.of _ a)) = fun a v => Alg.of _ a from funext₂ fun a v => Addr.fin_addr (S := S) v.2.2 a] at d
  obtain ⟨_, a, γ, rfl⟩ := mem_closure_iff_nhds.1 (mem_closure_places (K := fun v : ↥(T \ S) => v.1.adicCompletion F) (x := φ x.1.1) d
    (fun _ _ => Alg.mem_closure_commutator) fun v => by rw [q, Addr.reducedNorm_finiteComponent, G.reducedNorm₂, map_one]) _ e
  exact ⟨γ, fun v m h => by rw [map_sub, Addr.fin_addr]; exact a ⟨v, m, h⟩⟩

end SteinbergForms
