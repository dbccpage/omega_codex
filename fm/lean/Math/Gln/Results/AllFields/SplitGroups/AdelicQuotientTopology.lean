import Gln.GaussianModel.ArthurParameters.Spectrum.Reductive.CoverOrbits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SectionsAndComplements.Close.SplitReductiveGroups
open ArthurParameters ArthurParameters.Arithmetic NumberField IsDedekindDomain MeasureTheory Matrix GaussianFoundations.Ideles Topology
open scoped AdeleRing
variable {ι κ n E : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype n] [DecidableEq n]
  [Field E] [NumberField E] {C : Cartan ι} {D : Datum C κ} (G : Split D n) (v : HeightOneSpectrum (𝓞 E))

theorem secondCountable_units (M : Type) [Monoid M] [TopologicalSpace M] [SecondCountableTopology M] : SecondCountableTopology Mˣ :=
  have := (MulOpposite.opHomeomorph (M := M)).symm.secondCountableTopology
  Units.isEmbedding_embedProduct.secondCountableTopology

instance secondCountable_points {R : Type} [CommRing R] [TopologicalSpace R] [SecondCountableTopology R] : SecondCountableTopology (G.points R) :=
  have : SecondCountableTopology (Matrix n n R) := inferInstanceAs (SecondCountableTopology (n → n → R))
  have := secondCountable_units (Matrix n n R)
  Topology.IsEmbedding.subtypeVal.secondCountableTopology

instance secondCountable_space : SecondCountableTopology (G.Space E) := QuotientGroup.instSecondCountableTopology _

instance discrete_rational : DiscreteTopology (G.rational E) := by
  have c : Continuous fun g : G.rational E => g.1.1.1 := Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)
  have (a b : n) : ∀ᶠ g : G.rational E in 𝓝 1, g.1.1.1 a b - (1 : Matrix n n _) a b ∈ cube E 2⁻¹ :=
    ((c.matrix_elem a b).sub continuous_const).tendsto' (1 : G.rational E) 0 (sub_self _) (cube_mem_nhds (by simp))
  have rat (g : G.rational E) (a b) : g.1.1.1 a b ∈ (algebraMap E 𝔸[E]).range := let ⟨_, _, e⟩ := g.2; ⟨_, congr($e a b)⟩
  refine discreteTopology_of_isOpen_singleton_one (isOpen_iff_mem_nhds.2 ?_)
  rintro _ rfl
  filter_upwards [Filter.eventually_all.2 fun a => Filter.eventually_all.2 (this a)] with g h
  refine Subtype.ext (Subtype.ext (Units.ext (Matrix.ext fun a b => sub_eq_zero.1 ?_)))
  obtain ⟨x, e⟩ := sub_mem (rat g a b) (rat 1 a b)
  exact e.symm.trans (by rw [eq_zero_of_mem_cube (Set.mem_of_eq_of_mem e (h a b)) two_inv_lt_one, map_zero])

instance isClosed_rational : IsClosed (G.rational E : Set (G.points 𝔸[E])) := Subgroup.isClosed_of_discreteTopology

instance t2_space : T2Space (G.Space E) := inferInstance

theorem coe_place (x) : (G.place v x).1 = matrixAt v x := rfl

theorem continuous_place : Continuous (G.place v) := .subtype_mk (.comp
  (.units_map _ (continuous_const.add ((continuous_id.sub continuous_const).matrix_map continuous_adeleAt))) continuous_subtype_val) _

theorem place_smul_eq (x) (ω : G.Space E) (e : G.place v x • ω = ω) : x = 1 := by
  induction ω using QuotientGroup.induction_on with | _ g
  obtain ⟨γ, -, e⟩ := QuotientGroup.eq.1 e.symm
  obtain rfl : γ = 1 := Chevalley.map_injective' (f := arch.comp (algebraMap E 𝔸[E])) (RingHom.injective _) <|
    (congrArg (GeneralLinearGroup.map arch) e).trans (by simp [coe_place])
  have : g⁻¹ * (G.place v x * g) = 1 := Subtype.ext (e.symm.trans (map_one _))
  rw [inv_mul_eq_one, right_eq_mul] at this
  exact Subtype.ext ((ev_matrixAt x.1).symm.trans ((congrArg (GeneralLinearGroup.map (ev v) ·.1) this).trans (map_one _)))

end SectionsAndComplements.Close.SplitReductiveGroups
