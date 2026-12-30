import Gln.Results.AllFields.Rationality.Steps
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.ArchimedeanPlaces
import Gln.Reciprocity.AllWeights.AutomorphicForms.GaloisConjugates.Main
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.InfinitesimalCharacter

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter MeasureTheory Topology

noncomputable section
namespace SectionsAndComplements.Close.RationalityOfParameters
open LocalLanglandsTheory MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Param MainClauses.ArithmeticGeometry.Joint
open AutomorphicTensorProduct (Isob satI SphI)

namespace Zero

theorem mean_zero {K : Type} [Field K] [NumberField K] {a : RamanujanSelberg.Pl K → ℂ} {m : ℂ} (z : ∀ᶠ v in cofinite, a v = 0) (h : HasLogarithmicMean a m) : m = 0 := by
  have fin : {v | ¬a v = 0}.Finite := z
  obtain ⟨B, hB⟩ := (fin.image RamanujanSelberg.q).bddAbove
  have l : Tendsto (fun x : ℝ => ((Real.log x : ℝ) : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp Real.tendsto_log_atTop.inv_tendsto_atTop
  have : ContinuousMul ℂ := NonUnitalSeminormedRing.toContinuousMul
  have t := (tendsto_const_nhds (x := ∑ᶠ v ∈ (Set.univ : Set (RamanujanSelberg.Pl K)), a v * Real.log (RamanujanSelberg.q v) / RamanujanSelberg.q v)).mul l
  rw [mul_zero] at t
  refine tendsto_nhds_unique h (t.congr' ?_)
  filter_upwards [eventually_ge_atTop B] with x hx
  rw [div_eq_mul_inv _ ((Real.log x : ℝ) : ℂ)]
  refine congrArg (· * _) (finsum_mem_inter_support_eq' _ _ _ fun v hv => iff_of_true trivial ?_)
  exact (hB ⟨v, fun e => hv (by simp only [e, zero_mul, zero_div]), rfl⟩).trans hx

variable {D : Datum} {k : CharactersWithLocalConditions.Fld} [NumberField k] {n : ℕ} {A : Isob k} {ρ : Rep D k n}

theorem trace_mem (S : Joint.Sums D k) (par : IsParameter A ρ) {T : Set ℂ} (cl : IsClosed T) (ne : T.Nonempty)
    (h : ∀ᶠ v : AutomorphicTensorProduct.Pl k in cofinite, (satI A v).sum ∈ T) (g) : (ρ g).val.trace ∈ T := by
  choose z hz using S.frobenius
  have d := (S.single n ρ).1 z hz
  have := d.compact
  borelize ↥(image ρ)
  have : IsProbabilityMeasure (Measure.haarMeasure (G := image ρ) ⊤) := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  have : ContinuousAdd ℂ := SeminormedAddCommGroup.toIsTopologicalAddGroup.toContinuousAdd
  have c : Continuous fun x : image ρ => Metric.infDist x.val.val.trace T :=
    (Metric.continuous_infDist_pt T).comp (continuous_subtype_val.comp continuous_subtype_val).matrix_trace
  have m := mean_zero ?_ (d.logarithmic (Measure.haarMeasure ⊤) (fun x => (Metric.infDist x.val.val.trace T : ℝ)) (Complex.continuous_ofReal.comp c) fun x y => ?_)
  · rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at m
    refine (cl.mem_iff_infDist_zero ne).2 (by_contra fun e => ?_)
    exact (c.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _) (fun _ => Metric.infDist_nonneg) (x := toImage ρ g) e).ne' m
  · filter_upwards [h, (S.satake n A ρ par).1] with v hv s
    rw [← (S.satake n A ρ par).2 v _ s (hz v)] at hv
    exact Complex.ofReal_eq_zero.2 (Metric.infDist_zero_of_mem ((Matrix.trace_eq_sum_roots_charpoly (ρ (z v)).val).symm ▸ hv))
  · have e : (x⁻¹).val.val * x.val.val = 1 := congrArg (fun y : image ρ => y.val.val) (inv_mul_cancel x)
    have : (x.val.val * y.val.val * (x⁻¹).val.val).trace = y.val.val.trace := by rw [Matrix.trace_mul_cycle, e, one_mul]
    exact congrArg (fun t => ((Metric.infDist t T : ℝ) : ℂ)) this

theorem artinType (P : Param.OverField D k) (par : IsParameter A ρ) {T : Set ℂ} (co : T.Countable) (h : ∀ g, (ρ g).val.trace ∈ T) : Artin.IsArtinType A := fun π mem τ => by
  obtain ⟨x, rfl⟩ := P.localMaps.2.2.1 τ
  have : ContinuousAdd ℂ := SeminormedAddCommGroup.toIsTopologicalAddGroup.toContinuousAdd
  have c : Continuous fun u : ℂˣ => (ρ ⟨x⁻¹ * D.ι u * x, mem_ι x u⟩).val.trace :=
    (continuous_subtype_val.comp (ρ.continuous.comp (((continuous_const.mul D.ι_cont).mul continuous_const).subtype_mk _))).matrix_trace
  have s := co.isTotallyDisconnected _ (Set.range_subset_iff.2 fun u => h _) (isPreconnected_range c)
  have one : (ρ ⟨x⁻¹ * D.ι 1 * x, mem_ι x 1⟩).val.trace = n := by
    rw [show (⟨x⁻¹ * D.ι 1 * x, mem_ι x 1⟩ : Transfer.Grp D k) = 1 from Subtype.ext (by simp), map_one]
    simp
  have e : BaseChangeAndInduction.pE A (D.emb (inc k) x) = Multiset.replicate n (0, 0) := Arch.complex_parameter_eq_of_character_eq _ _ fun u => by
    refine ((((P.bijection n).characters A ρ).1.1 par).2.complex x u).symm.trans ?_
    refine (congrArg Matrix.trace (mat_coe ρ ⟨_, mem_ι x u⟩)).trans ((s ⟨u, rfl⟩ ⟨1, rfl⟩).trans (one.trans ?_))
    simp [AutomorphicRepresentationsGL.chC]
  have : π.f.parameterAtEmbedding (D.emb (inc k) x) = Multiset.replicate π.rk (0, 0) := Multiset.eq_replicate.2 ⟨ReciprocityAllWeights.GaloisAwayFromEll.card_archimedeanParameter π.f _, fun b hb =>
    Multiset.eq_of_mem_replicate (n := n) (by rw [← e]; exact Multiset.mem_bind.2 ⟨π, mem, hb⟩)⟩
  rw [ReciprocityAllWeights.GaloisAwayFromEll.infinitesimalCharacter_eq_of_archimedeanParameter, this]
  simp [AutomorphicRepresentationsGL.pz]

theorem roots {M : ℕ} (pos : 0 < M) : ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧ ∀ s : Multiset ℂ, (∀ z ∈ s, z ^ M = 1) →
    s.sum ∈ E ∧ IsIntegral ℤ s.sum ∧ ∀ γ : ℂ ≃+* ℂ, ‖γ s.sum‖ ≤ s.card := by
  have i (z : ℂ) (h : z ^ M = 1) : IsIntegral ℤ z := .of_pow pos (h ▸ isIntegral_one)
  have : Finite {z : ℂ | z ^ M = 1} := (Polynomial.nthRoots M (1 : ℂ)).finite_toSet.subset fun z h => (Polynomial.mem_nthRoots pos).2 h
  refine ⟨.adjoin ℚ {z | z ^ M = 1}, IntermediateField.finiteDimensional_adjoin fun z h => (i z h).tower_top, fun s h =>
    ⟨IntermediateField.multiset_sum_mem _ _ fun z m => IntermediateField.subset_adjoin _ _ (h z m), .multiset_sum fun z m => i z (h z m), fun γ => ?_⟩⟩
  rw [map_multiset_sum]
  refine (norm_multiset_sum_le _).trans_eq ?_
  have e (z) (m : z ∈ s) : ‖γ z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, h z m, map_one]) pos.ne'
  rw [Multiset.map_map, Function.comp_def, Multiset.map_congr rfl e]
  simp

theorem finite (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] (C : ℝ) : {x | x ∈ E ∧ IsIntegral ℤ x ∧ ∀ γ : ℂ ≃+* ℂ, ‖γ x‖ ≤ C}.Finite := by
  have : NumberField E := {}
  have : Countable E := (Module.finBasis ℚ E).equivFun.injective.countable
  refine ((NumberField.Embeddings.finite_of_norm_le E ℂ C).image Subtype.val).subset fun x ⟨m, i, b⟩ => ⟨⟨x, m⟩, ⟨?_, fun φ => ?_⟩, rfl⟩
  · exact (isIntegral_algHom_iff (algebraMap E ℂ).toIntAlgHom Subtype.val_injective).1 i
  · obtain ⟨γ, e⟩ := ReciprocityAllWeights.GaloisConjugates.extension E (algebraMap E ℂ) φ
    rw [← e]
    exact b γ

end Zero

theorem converseZero (J : MainClauses.ArithmeticGeometry.Joint.Result) (R : MainClauses.ArithmeticGeometry.Artin.Correspondence) : ConverseZero := fun F _ A u => by
  refine ⟨fun t π m e z hz => ⟨0, by rw [t π m e] at hz; exact (Multiset.eq_of_mem_replicate hz).trans Int.cast_zero.symm⟩, ?_⟩
  obtain ⟨D, hD⟩ := J.1.2.1
  have P := J.1.2.2 D hD F
  have S := (J.2.2.2.2 D hD F).sums
  obtain ⟨b, hb⟩ := (P.bijection (AutomorphicTensorProduct.rank A)).sums
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep (b ⟨A, u, rfl⟩)
  have par : IsParameter A ρ := (hb _ ρ).1 hρ.symm
  tfae_have 1 → 2 := fun t => by
    obtain ⟨M, pos, h⟩ := R.2.2.2.2.2.2.1 F A u t
    obtain ⟨E, fd, hE⟩ := Zero.roots pos
    refine ⟨E, AutomorphicTensorProduct.rank A, fd, (S.satake _ A ρ par).1.mono fun v s => (hE _ ((h v).1 s)).imp_right fun j => j.imp_right fun j γ => (j γ).trans (Nat.cast_le.2 ?_)⟩
    obtain ⟨z, hz⟩ := S.frobenius v
    rw [← (S.satake _ A ρ par).2 v z s hz]
    exact (Polynomial.card_roots' _).trans_eq ((Matrix.charpoly_natDegree_eq_dim _).trans (Fintype.card_fin _))
  tfae_have 2 → 3 := fun ⟨E, C, _, h⟩ => ⟨_, Zero.finite E C, h⟩
  tfae_have 3 → 4 := fun ⟨T, f, h⟩ => ⟨T, f.isClosed, f.countable, h⟩
  tfae_have 4 → 1 := fun ⟨T, cl, co, h⟩ => Zero.artinType P par (co.insert 0)
    (Zero.trace_mem S par (isClosed_singleton.union cl) (T.insert_nonempty 0) (h.mono fun _ => Set.mem_insert_of_mem 0))
  tfae_finish

end SectionsAndComplements.Close.RationalityOfParameters
