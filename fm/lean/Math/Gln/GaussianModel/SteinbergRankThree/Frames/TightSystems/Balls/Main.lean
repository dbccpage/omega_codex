import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.Balls.RealRepresentation
import Gln.GaussianModel.SteinbergRankThree.Frames.HaarMeasure
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.LocalPlaces

namespace SteinbergRankThree
open Maass Filter Topology
open scoped Matrix.Norms.Operator

variable [Datum]

theorem Addr.exists_clopen {V : Set Addr} (v : V ∈ 𝓝 1) : ∃ O, IsClopen O ∧ 1 ∈ O ∧ ∀ᶠ x in comap realMat (𝓝 1), x ∈ O → x ∈ V := by
  obtain ⟨F, f, R, r, s⟩ := mem_nhds_prod_iff.1
    (Continuous.tendsto' (f := fun p : Addr × _ => 1 + p.1 + realAddr (p.2 - 1)) (by fun_prop) (0, 1) 1 (by simp) v)
  obtain ⟨N, n, l⟩ := hasBasis_small.mem_iff.1 f
  have o := isOpen_multiples n
  let φ (x : Addr) := x - 1 - realAddr (realMat x - 1)
  refine ⟨φ ⁻¹' multiples N, .preimage ⟨AddSubgroup.isClosed_of_isOpen _ o, o⟩ (by fun_prop), by simp [φ], R, r, fun x a b => ?_⟩
  have m : φ x ∈ small N 0 := lattice_eq_small.le ⟨realMat_eq_zero.1 (by simp [φ]), b⟩
  have : 1 + φ x + realAddr (realMat x - 1) ∈ V := s (a := (φ x, realMat x)) ⟨l fun i => ⟨(m i).1.trans (by simp), (m i).2⟩, a⟩
  convert this using 1; simp only [φ]; abel

theorem hasBalls : HasBalls 𝔾 := by
  let ι : Gt →* Addr := (Units.coeHom _).comp Gt.subtype
  let ρ := realMat.toMonoidHom.comp ι
  have c : Continuous ι := Units.continuous_val.comp continuous_subtype_val
  refine Balls.IsRealPart.hasBalls (G := 𝔾) (ρ := ρ) (fun W w => ?_) (continuous_realMat.comp c)
  obtain ⟨⟨V, V'⟩, ⟨v, v'⟩, s⟩ := ((Units.isInducing_embedProduct.comp (.subtypeVal (t := (Gt : Set Addrˣ)))).basis_nhds
    ((𝓝 _).basis_sets.prod_nhds (𝓝 _).basis_sets)).mem_iff.1 w
  obtain ⟨O, o, one, e⟩ := Addr.exists_clopen (inter_mem v (MulOpposite.continuous_op.tendsto 1 v'))
  have t : Tendsto (fun g => ρ g⁻¹) (comap ρ (𝓝 1)) (𝓝 1) := by
    have := (NormedRing.inverse_continuousAt 1).tendsto.comp (tendsto_comap (f := ρ))
    rw [Ring.inverse_unit] at this
    exact this.congr fun g => Ring.inverse_unit (ρ.toHomUnits g)
  refine ⟨_, (o.preimage c).inter (o.preimage (c.comp continuous_inv)), ⟨one, one⟩, ?_⟩
  filter_upwards [((tendsto_comap_iff (f := ι) (g := realMat)).2 (tendsto_comap (f := ρ))).eventually e,
    ((tendsto_comap_iff (f := fun g => ι g⁻¹) (g := realMat)).2 t).eventually e] with g a b m
  exact s ⟨(a m.1).1, (b m.2).2⟩

end SteinbergRankThree
