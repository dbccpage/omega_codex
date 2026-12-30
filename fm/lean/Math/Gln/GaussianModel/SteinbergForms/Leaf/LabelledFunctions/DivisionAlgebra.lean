import Gln.GaussianModel.SteinbergForms.Leaf.LabelledFunctions.Data
import Gln.GaussianModel.SteinbergForms.ConstantLabels.AdelicActions
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Approximations
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Volume

noncomputable section
namespace SteinbergForms.SplitPrime
open GaussianFoundations Maass RankTwoForms Filter MeasureTheory Leaf
open SteinbergRankThree (AdicField)
open scoped Pointwise MatrixGroups

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B]

variable (B) in
@[ext] structure Motion where
  shift : B
  turn : Gamma B

namespace Motion

instance instMul : Mul (Motion B) := ⟨fun a b => ⟨a.shift + b.shift * a.turn.1.1⁻¹, a.turn * b.turn⟩⟩
instance instOne : _root_.One (Motion B) := ⟨0, 1⟩
instance instInv : Inv (Motion B) := ⟨fun a => ⟨-a.shift * a.turn.1.1, a.turn⁻¹⟩⟩

theorem mul_def (a b : Motion B) : a * b = ⟨a.shift + b.shift * a.turn.1.1⁻¹, a.turn * b.turn⟩ := rfl
theorem one_def : (1 : Motion B) = ⟨0, 1⟩ := rfl
theorem inv_def (a : Motion B) : a⁻¹ = ⟨-a.shift * a.turn.1.1, a.turn⁻¹⟩ := rfl

instance instGroup : Group (Motion B) := .ofLeftAxioms (by simp [mul_def, add_mul, mul_assoc, add_assoc]) (by simp [mul_def, one_def]) (by simp [mul_def, one_def, inv_def])

instance : Countable (Motion B) :=
  have := Cyclic.countable B; Function.Surjective.countable (f := fun p : B × Gamma B => ⟨p.1, p.2⟩) fun a => ⟨(a.1, a.2), rfl⟩

variable {S : Finset (Ideles.Place F)}

instance : SMul (Motion B) (NormOneGroup B (Away S) × Alg B (Away S)) := ⟨fun a x => (NormOneGroup.of _ a.turn * x.1, Alg.of _ a.shift + x.2 * Alg.of _ a.turn.1.1⁻¹)⟩

theorem smul_def (a : Motion B) (x : NormOneGroup B (Away S) × Alg B (Away S)) : a • x = (NormOneGroup.of _ a.turn * x.1, Alg.of _ a.shift + x.2 * Alg.of _ a.turn.1.1⁻¹) := rfl

instance : MulAction (Motion B) (NormOneGroup B (Away S) × Alg B (Away S)) where
  one_smul := by simp [smul_def, one_def]
  mul_smul := by simp [smul_def, mul_def, add_mul, mul_assoc, add_assoc]

instance : RamanujanBound.IsAdelic (Motion B) (NormOneGroup B (Away S) × Alg B (Away S)) :=
  isAdelic_affine fun a => ⟨a.turn, 1, a.turn.1.1⁻¹, 0, 0, a.shift, by simp [smul_def, add_comm]⟩

theorem measurePreserving (a : Motion B) : MeasurePreserving fun x : NormOneGroup B (Away S) × Alg B (Away S) => a • x := by
  refine (measurePreserving_mul_left volume _).prod ((measurePreserving_add_left volume (Alg.of (Away S) a.shift)).comp
    (f := (· * Alg.of _ a.turn.1.1⁻¹)) ⟨by fun_prop, Measure.ext fun s m => ?_⟩)
  have := Addr.volume_mul_right (NormOneGroup.of (Away S) a.turn).1 s
  rw [Measure.map_apply (by fun_prop) m, ← Set.image_eq_preimage_of_inverse (f := (· * Alg.of _ a.turn.1.1)) (fun _ => by simp [mul_assoc, ← map_mul])
    fun _ => by simp [mul_assoc, ← map_mul]]
  exact this.trans (by rw [show ∀ g : NormOneGroup B (Away S), modulus g.1 = 1 from fun g => by simp]; simp)

instance : MeasurableConstSMul (Motion B) (NormOneGroup B (Away S) × Alg B (Away S)) := ⟨fun a => a.measurePreserving.measurable⟩
instance : SMulInvariantMeasure (Motion B) (NormOneGroup B (Away S) × Alg B (Away S)) volume := ⟨fun a _ m => a.measurePreserving.measure_preimage m.nullMeasurableSet⟩

end Motion

section
variable {p : ℕ} [Fact p.Prime] (P : SplitPrime B p)

private theorem finite_shifts {C D} (c : IsCompact C) (d : IsCompact D) : {a | P.addr a ∈ C ∧ P.mat a ∈ D}.Finite :=
  (P.removed.finite c (isCompact_univ_pi fun _ => d)).subset fun _ h => ⟨h.1, fun _ _ => h.2⟩

private theorem exists_addresses (Λ : AddSubgroup (Mat ℚ_[p])) (c : IsCompact Λ.carrier) (o : IsOpen Λ.carrier) :
    ∃ A : Set P.Addr, MeasurableSet A ∧ IsCompact (closure A) ∧ volume A ≠ 0 ∧ ∀ W : Set P.G, ∀ x : P.G × P.Addr, x.1 ∈ W →
      ∃! a : Motion B, (a.turn = 1 ∧ P.mat a.shift ∈ Λ) ∧ a • x ∈ W ×ˢ A := by
  let E := Λ.comap P.mat.toAddMonoidHom
  let d := (P.addr.toAddMonoidHom.comp E.subtype).toMultiplicative
  let _ : MeasureSpace (Multiplicative P.Addr) := (inferInstance : MeasureSpace P.Addr)
  have : BorelSpace (Multiplicative P.Addr) := (inferInstance : BorelSpace P.Addr)
  have : T2Space (Multiplicative P.Addr) := (inferInstance : T2Space P.Addr)
  have : SecondCountableTopology (Multiplicative P.Addr) := (inferInstance : SecondCountableTopology P.Addr)
  have := Cyclic.countable B
  have : Countable (Multiplicative E) := (inferInstance : Countable E)
  have : IsLattice d := ⟨P.addr.injective.comp Subtype.val_injective,
    fun h => ((P.finite_shifts h c).preimage (Subtype.val_injective (p := (· ∈ E))).injOn).subset fun a m => ⟨m, a.2⟩,
    (P.removed.exists_compact_addr ((o.preimage (continuous_apply ())).mem_nhds Λ.zero_mem)).imp fun _ => .imp_right fun h x =>
      (h x 0).elim fun a h => ⟨⟨a, by simpa [E, removed] using h.2⟩, h.1⟩⟩
  obtain ⟨A, m, k, h⟩ : ∃ A : Set P.Addr, MeasurableSet A ∧ IsCompact (closure A) ∧ ∀ x, ∃! a : E, P.addr a + x ∈ A := IsLattice.exists_domain d
  refine ⟨A, m, k, fun z => NeZero.ne (volume (.univ : Set P.Addr)) (measure_mono_null (t := ⋃ a : E, (P.addr a + ·) ⁻¹' A)
    (fun x _ => Set.mem_iUnion.2 (h x).exists) (measure_iUnion_null fun _ => by rwa [measure_preimage_add])), fun W x w => ?_⟩
  obtain ⟨a, i, u⟩ := h x.2
  refine ⟨⟨a, 1⟩, ⟨⟨rfl, a.2⟩, by simpa [Motion.smul_def, w]⟩, ?_⟩
  rintro ⟨b, γ⟩ ⟨⟨rfl : γ = 1, m⟩, j⟩; rw [← u ⟨b, m⟩ (by simpa [Motion.smul_def] using j.2)]

end

variable [𝔭 : SteinbergRankThree.Datum] (P : SplitPrime B 𝔭.ℓ) {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K] [HasLabels K]

theorem exists_setting {W : Set P.G} (o : IsOpen W) (e : W.Nonempty) (c : IsCompact (closure W)) :
    ∃ L : Setting K n (Gamma B) P.G, L.toG = P.toG ∧ L.toSL = P.toSL ∧ L.window = W ∧ L.level = 0 := by
  let I := IsUltrametricDist.closedBall_openAddSubgroup ℚ_[𝔭.ℓ] one_pos
  obtain ⟨A, m, k, z, u⟩ := P.exists_addresses I.1.matrix (isCompact_closedBall ..).matrix I.isOpen.matrix
  have t : volume A ≠ ⊤ := measure_ne_top_of_subset subset_closure k.measure_ne_top
  have v (Z : Set P.G) : volume (Z ×ˢ A) = volume Z * volume A := Measure.prod_prod ..
  obtain ⟨𝓛⟩ := HasLabels.out (K := K) (Motion B) (o.measurableSet.prod m) (v W ▸ mul_ne_zero (o.measure_ne_zero _ e) z)
    (v W ▸ ENNReal.mul_ne_top (measure_ne_top_of_subset subset_closure c.measure_ne_top) t)
  obtain ⟨R, d, r⟩ := SteinbergRankThree.exists_chart_one (K := K) (ι := fun i : σ => Fin (σ.N i ^ (2 * n - 1))) (by simpa using Scale.Poly.N.pow (2 * n - 1))
    ((σ.tendsto_N.eventually_gt_atTop 0).mono fun _ h => ⟨0, pow_pos h _⟩) 𝓛.countable
  exact ⟨{
    toG := P.toG, toSL := P.toSL, window := W, isOpen_window := o, nonempty_window := e, isCompact_window := c
    injective _ _ e := Subtype.ext (Units.ext (P.addr.injective congr(($e).1.1)))
    proper := P.finite
    cocompact := fun o ⟨a, m⟩ => by
      obtain ⟨δ, m⟩ := P.denseRange_toG.exists_mem_open o ⟨a, m⟩
      obtain ⟨C, c, h⟩ := P.exists_compact_SL ((o.preimage (continuous_const_mul (P.toG δ))).mem_nhds (by simpa))
      exact ⟨_, c.image (continuous_const_mul (P.toSL δ)), fun g b => (h g b).elim fun γ h => ⟨δ * γ, by simpa [mul_assoc] using h.1, _, h.2, by simp [mul_assoc]⟩⟩
    Idx := _, card_idx _ := Fintype.card_fin _, chart := R, chart_one := SteinbergRankThree.ordOp_eq_one.2 r, level := 0
    Aff := Motion B, proj := .mk' Motion.turn fun _ _ => rfl, surjective γ := ⟨⟨0, γ⟩, rfl⟩, expo a := P.mat a.shift
    exponentMatrixMul a b := show P.mat (_ + _) = _ + _ * P.mat a.turn⁻¹.1.1 by simp
    dense := ((Function.surjective_eval ()).denseRange.comp P.removed.denseRange_mat (continuous_apply ())).mono (Set.range_subset_iff.2 fun a => ⟨⟨a, 1⟩, rfl, rfl⟩)
    Space := P.G × P.Addr, leaf := Prod.fst, measurable_leaf := measurable_fst, leaf_smul _ _ := rfl
    exists_domain Λ c o := (P.exists_addresses Λ c o).elim fun A h => ⟨Set.univ ×ˢ A, .prod .univ h.1, fun x => h.2.2.2 .univ x trivial⟩
    base := I.1.matrix, base_le _ h i j := (mem_closedBall_zero_iff.1 (h i j)).trans (pow_zero _).ge, isOpen_base := I.isOpen.matrix
    domain := W ×ˢ A, measurable_domain := o.measurableSet.prod m, leaf_mem _ h := h.1, unique := u W
    volume_leaf {Z} h := by
      rw [ProbabilityTheory.cond_apply' h, ProbabilityTheory.cond_apply' (measurable_fst h), show W ×ˢ A ∩ Prod.fst ⁻¹' Z = (W ∩ Z) ×ˢ A by grind]
      simp only [← ENNReal.div_eq_inv_mul, v, ENNReal.mul_div_mul_right _ _ z t]
    finite γ _ c := ((P.finite_shifts ((k.prod k).image (f := fun x => x.1 - x.2 * P.addr γ.1.1⁻¹) (by fun_prop)) c).image (Motion.mk · γ)).subset <| by
      rintro a ⟨rfl, m, x, i, j⟩; exact ⟨a.shift, ⟨⟨(_, _), ⟨subset_closure j.2, subset_closure i.2⟩, add_sub_cancel_right ..⟩, m⟩, rfl⟩
    label := 𝓛, disjoint := d }, rfl, rfl, rfl, rfl⟩

end SteinbergForms.SplitPrime
