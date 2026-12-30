import Gln.GaussianModel.SteinbergForms.Crossing.LevelPairs
import Gln.GaussianModel.SteinbergForms.Crossing.Eigenform.MeanProduct
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
import Mathlib.Topology.Metrizable.Urysohn

noncomputable section
namespace SteinbergForms.Canonical
open Filter Topology MeasureTheory IsLattice
variable [Datum]

def Position := NormOneGroup D FullAdeleRing ⧸ (NormOneGroup.of (B := D) FullAdeleRing).range
deriving TopologicalSpace, SecondCountableTopology, Nonempty

namespace Position
variable {g h : NormOneGroup D FullAdeleRing}

def of (g : NormOneGroup D FullAdeleRing) : Position := QuotientGroup.mk g⁻¹

theorem isOpenQuotientMap : IsOpenQuotientMap of := QuotientGroup.isOpenQuotientMap_mk.comp (Homeomorph.inv _).isOpenQuotientMap

@[fun_prop] theorem continuous_of : Continuous of := isOpenQuotientMap.continuous

theorem of_eq : of g = of h ↔ ∃ γ, NormOneGroup.of FullAdeleRing γ * h = g := QuotientGroup.eq.trans (by simp [eq_mul_inv_iff_mul_eq])

@[simp] theorem of_mul (γ g) : of (NormOneGroup.of FullAdeleRing γ * g) = of g := of_eq.2 ⟨_, rfl⟩

instance instT2Space : T2Space Position :=
  have : IsClosed ((NormOneGroup.of (B := D) FullAdeleRing).range : Set (NormOneGroup D FullAdeleRing)) := CompactlyGeneratedSpace.isClosed fun _ c => by
    rw [MonoidHom.coe_range, ← Set.image_preimage_eq_range_inter]; exact ((IsLattice.finite c).image _).isClosed
  inferInstanceAs (T2Space (_ ⧸ _))

instance : CompactSpace Position :=
  let ⟨_, c, h⟩ := IsLattice.cocompact (d := NormOneGroup.of (B := D) FullAdeleRing)
  ⟨(c.image continuous_of).of_isClosed_subset isClosed_univ (isOpenQuotientMap.surjective.forall.2 fun g _ => ⟨_, (h g).choose_spec, of_mul ..⟩)⟩

instance instMeasurableSpace : MeasurableSpace Position := borel _
instance instBorelSpace : BorelSpace Position := ⟨rfl⟩

def haar : Measure Position := (prob (NormOneGroup.of (B := D) FullAdeleRing)).map of

instance : IsProbabilityMeasure haar := by unfold haar; infer_instance

theorem integral_haar (f : C(Position, ℝ)) : ∫ q, f q ∂haar = ∫ g, f (of g) ∂prob (NormOneGroup.of FullAdeleRing) :=
  integral_map continuous_of.aemeasurable f.continuous.aestronglyMeasurable

theorem conj_of (δ : Dˣ) (γ) : G.conj (Alg.unitOf FullAdeleRing δ) (NormOneGroup.of FullAdeleRing γ) = NormOneGroup.of FullAdeleRing (MulAut.conjNormal δ γ) := Subtype.ext (by simp)

theorem exists_shift (δ : Dˣ) (x : NormOneGroup D FullAdeleRing) : ∃ f : C(Position, Position), (∀ g, f (of g) = of (G.conj (Alg.unitOf FullAdeleRing δ) g * x)) ∧
    ∀ φ : C(Position, ℝ), ∫ q, φ (f q) ∂haar = ∫ q, φ q ∂haar := by
  let d := NormOneGroup.of (B := D) FullAdeleRing
  let c := G.conj (Alg.unitOf FullAdeleRing δ)
  obtain ⟨f, e⟩ := (Function.factorsThrough_iff (f := of) fun g => of (c g * x)).1 fun _ _ e => by obtain ⟨γ, rfl⟩ := of_eq.1 e; simp [c, conj_of, mul_assoc]
  have cont : Continuous c := G.continuous_conj continuous_const continuous_id
  let f : C(Position, Position) := ⟨f, isOpenQuotientMap.continuous_comp_iff.1 (e ▸ by fun_prop)⟩
  replace e (g) : f (of g) = of (c g * x) := (congrFun e g).symm
  refine ⟨f, e, fun φ => (integral_haar (φ.comp f)).trans ?_⟩
  rw [integral_haar, ← Periodic.integral_mul_right (f := (φ <| of ·)) (fun _ _ => by simp) x]
  have pres : MeasurePreserving c := G.measurePreserving_conj _
  have dom := isFundamentalDomain_of d (pres.measurable (exists_domain d).choose_spec.1) fun x =>
    ((MulAut.conjNormal δ).toEquiv.existsUnique_congr fun γ => by simp [c, d, conj_of]).2 ((exists_domain d).choose_spec.2.2 (c x))
  simp only [prob, integral_smul_measure, ContinuousMap.comp_apply, e]; congr 1
  rw [← pres.setIntegral_preimage_emb (equivOfBijective c.toMonoidHom cont c.bijective).toHomeomorph.measurableEmbedding fun g => φ (of (g * x))]
  exact (isFundamentalDomain d).setIntegral_eq dom (by rintro ⟨_, γ, rfl⟩ x; simp [c, d, Subgroup.smul_def, mul_assoc, conj_of])

theorem exists_homeomorph (δ : Dˣ) (x : NormOneGroup D FullAdeleRing) : ∃ f : Position ≃ₜ Position, (∀ g, f (of g) = of (G.conj (Alg.unitOf FullAdeleRing δ) g * x)) ∧ MeasurePreserving f haar haar := by
  obtain ⟨f, a, law⟩ := exists_shift δ x
  obtain ⟨g, b, -⟩ := exists_shift δ⁻¹ (G.conj (Alg.unitOf FullAdeleRing δ⁻¹) x⁻¹)
  refine ⟨⟨⟨f, g, ?_, ?_⟩, f.2, g.2⟩, a, f.2.measurable, ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ =>
    (integral_map f.2.aemeasurable φ.continuous.aestronglyMeasurable).trans (law φ.1)⟩
  all_goals exact isOpenQuotientMap.surjective.forall.2 fun _ => by simp only [a, b]; congr 1; exact Subtype.ext (by simp [mul_assoc])

end Position
end SteinbergForms.Canonical
