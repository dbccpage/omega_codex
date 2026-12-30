import Gln.Results.AllFields.SplitGroups.Statement
import Gln.Results.AllFields.SplitGroups.AdelicQuotientTopology
import Gln.Results.AllFields.SplitGroups.OrbitMeasure
import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.Existence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SectionsAndComplements.Close.SplitReductiveGroups
open ArthurParameters NumberField IsDedekindDomain MeasureTheory Matrix
open scoped AdeleRing

theorem exists_measure_of_fibres {A S T X Y : Type} [Group A] [Group S] [CommGroup T] [MulAction A X] [MulAction S Y] [MulAction.IsPretransitive S Y]
    [TopologicalSpace T] [IsTopologicalGroup T] [LocallyCompactSpace T] [SecondCountableTopology T]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [ContinuousConstSMul A X]
    [TopologicalSpace Y] [SigmaCompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [MeasurableConstSMul S Y] [MeasurableSpace S] [MeasurableMul S]
    (σ : Measure S) [SFinite σ] [NeZero σ] [σ.IsMulRightInvariant] (μ : Measure Y) [IsProbabilityMeasure μ] [SMulInvariantMeasure S Y μ]
    {φ : S →* A} {τ : T →* A} {j : Y → X} (meas : Measurable fun p : X × S => φ p.2 • p.1) (cont : Continuous fun p : T × X => τ p.1 • p.2)
    (cj : Continuous j) (equi : ∀ s y, j (s • y) = φ s • j y) (normal : φ.range.Normal) (factors : ∀ a, ∃ t s, τ t * φ s = a)
    (cover : ∀ x, ∃ t y, τ t • j y = x) : ∃ m : Measure X, m ≠ 0 ∧ SigmaFinite m ∧ SMulInvariantMeasure A X m := by
  have mj := cj.measurable
  have ma (a : A) : Measurable fun x : X => a • x := measurable_const_smul a
  have inv (s : S) : (μ.map j).map (fun x : X => φ s • x) = μ.map j := by
    rw [Measure.map_map (ma _) mj, show (fun x : X => φ s • x) ∘ j = j ∘ fun y : Y => s • y from funext fun y => (equi s y).symm,
      ← Measure.map_map mj (measurable_const_smul s), (measurePreserving_smul s μ).map_eq]
  have mO : MeasurableSet (Set.range j) := by
    rw [← Set.image_univ, ← iUnion_compactCovering, Set.image_iUnion]
    exact .iUnion fun i => ((isCompact_compactCovering _ i).image cj).isClosed.measurableSet
  have ae : ∀ᵐ x ∂μ.map j, x ∈ Set.range j := (ae_map_iff mj.aemeasurable mO).2 (.of_forall fun y => ⟨y, rfl⟩)
  have move (y y' : Y) : ∃ s, φ s • j y = j y' := (MulAction.exists_smul_eq S y y').imp fun s e => by rw [← e, equi]
  have fix (a : A) (y y' : Y) (e : a • j y = j y') : (μ.map j).map (fun x : X => a • x) = μ.map j := by
    refine eq_of_orbit σ meas (O := Set.range j) ?_ ?_ ae (fun s => ?_) inv
    · rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩
      exact move x x'
    · refine (ae_map_iff (ma a).aemeasurable mO).2 (ae.mono ?_)
      rintro _ ⟨x, rfl⟩
      obtain ⟨s, f⟩ := move y x
      obtain ⟨r, h⟩ := normal.conj_mem _ ⟨s, rfl⟩ a
      exact ⟨r • y', by rw [equi, h, ← e, ← f, mul_smul, mul_smul, inv_smul_smul]⟩
    · obtain ⟨r, h⟩ := normal.conj_mem' _ ⟨s, rfl⟩ a
      have c : (fun x : X => φ s • x) ∘ (fun x : X => a • x) = (fun x : X => a • x) ∘ fun x : X => φ r • x :=
        funext fun x => by simp only [Function.comp_apply, h, mul_smul, smul_inv_smul]
      rw [Measure.map_map (ma _) (ma _), c, ← Measure.map_map (ma _) (ma _), inv]
  refine exists_measure_of_orbit cont cj cover φ.range (fun a => ?_) (μ.map j) ae ?_ fun t => fix _
  · obtain ⟨t, s, e⟩ := factors a
    exact ⟨t, _, ⟨s, rfl⟩, e⟩
  · rintro _ ⟨s, rfl⟩
    exact inv s

variable {ι κ n m E : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Field E] [NumberField E] {C : Cartan ι} {D : Datum C κ} (G : Split D n) (F : Chevalley C m)

theorem normal_range {R : Type} [CommRing R] : (G.proj F (R := R)).range.Normal := ⟨by
  rintro _ ⟨s, rfl⟩ a
  obtain ⟨z, r, rfl⟩ := G.exists_factors F a
  obtain ⟨s', e⟩ := G.exists_conj F z⁻¹ (r * s * r⁻¹)
  refine ⟨s', ?_⟩
  rw [map_inv (G.tor), eq_inv_mul_iff_mul_eq] at e
  rw [← e]
  simp [mul_assoc]⟩

theorem continuous_orbitMap : Continuous (G.orbitMap F (E := E)) := (G.continuous_proj F).quotient_map' _

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
include F in
theorem exists_measure : ∃ μ : Measure (G.Space E), μ ≠ 0 ∧ SigmaFinite μ ∧ SMulInvariantMeasure (G.points 𝔸[E]) _ μ := by
  have := secondCountable_units 𝔸[E]
  have p : Continuous fun p : (κ → 𝔸[E]ˣ) × G.Space E => G.tor (R := 𝔸[E]) p.1 • p.2 :=
    ((G.continuous_tor (E := E)).comp continuous_fst).smul continuous_snd
  have q : Continuous fun p : G.Space E × (G.cover F).points 𝔸[E] => G.proj F (R := 𝔸[E]) p.2 • p.1 :=
    ((G.continuous_proj F (E := E)).comp continuous_snd).smul continuous_fst
  have cover (x : G.Space E) : ∃ (t : κ → 𝔸[E]ˣ) (y : (G.cover F).Space E), G.tor (R := 𝔸[E]) t • G.orbitMap F (E := E) y = x := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨z, s, rfl⟩ := G.exists_factors F x
    exact ⟨z, QuotientGroup.mk s, rfl⟩
  exact exists_measure_of_fibres (A := G.points 𝔸[E]) (S := (G.cover F).points 𝔸[E]) (X := G.Space E) (Y := (G.cover F).Space E)
    .haar ((G.cover F).measure E) q.measurable p (continuous_orbitMap G F) (G.orbitMap_smul F) (normal_range G F) (G.exists_factors F) cover

theorem measures : Measures := fun _ _ _ _ _ _ _ _ C _ G _ _ _ => by
  classical
  exact exists_measure G C.standard

end SectionsAndComplements.Close.SplitReductiveGroups
