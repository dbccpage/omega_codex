import Gln.GaussianModel.SteinbergForms.Lamination.CanonicalBundles
import Gln.GaussianModel.SteinbergForms.ConstantLabels.Defs
import Gln.GaussianModel.SteinbergForms.ConstantLabels.AdelicActions
import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.Labels
import Gln.GaussianModel.SteinbergRankThree.Labels.TameFamilies.Basic

noncomputable section

namespace SteinbergForms
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half MeasureTheory Set
open SteinbergRankThree (AdicField Labelling LeafAction Bop ordOp jetPull ordinary_jetPull ordOp_mul)
open scoped Pointwise

variable {σ : Scale} {K : Lin} [Tensor K] [ValuedField K]

namespace ConstLabel
variable [SteinbergRankThree.Datum] {Γ H H' : Type} [Group Γ] [MulAction Γ H] [MeasureSpace H] [MulAction Γ H'] [MeasureSpace H'] {Z₀ : Set H}

def push {f : H' → H} (m : MeasurePreserving f) (e : ∀ (γ : Γ) x, f (γ • x) = γ • f x) (z : MeasurableSet Z₀) (L : ConstLabel K Γ (f ⁻¹' Z₀)) :
    ConstLabel K Γ Z₀ :=
  haveI e (γ : Γ) (Z : Set H) : f ⁻¹' (γ • Z) = γ • f ⁻¹' Z := by ext; simp [mem_smul_set_iff_inv_smul_mem, e]
  { L with
    cut Z := L.cut (f ⁻¹' Z)
    isCut := ⟨L.isCut.univ, fun a b => L.isCut.inter (m.1 a) (m.1 b), fun a b d => L.isCut.union (m.1 a) (m.1 b) (d.preimage f), fun a => by
      simp only [L.isCut.rank_eq (m.1 a), Measure.real, ProbabilityTheory.cond_apply z, ProbabilityTheory.cond_apply (m.1 z), ← preimage_inter,
        m.measure_preimage z.nullMeasurableSet, m.measure_preimage (z.inter a).nullMeasurableSet]⟩
    on_cut _ := L.on_cut _
    norm_cut _ := L.norm_cut _
    move_cut γ Z a := e γ Z ▸ L.move_cut γ (m.1 a)
    move_mul γ δ := e δ⁻¹ Z₀ ▸ L.move_mul γ δ }

theorem nonempty_labelling [AdicField σ K] (P : Type) [Leaf P] [MulAction Γ P] [LeafAction P Γ] (L : ConstLabel K Γ Z₀) :
    Nonempty (Labelling P K Γ Z₀) := by
  obtain ⟨R, d, one⟩ := SteinbergRankThree.exists_chart_one (K := K) (ι := fun i => SteinbergRankThree.Jet P (σ.N i)) SteinbergRankThree.poly_card_jet
    (.of_forall fun i => SteinbergRankThree.nonempty_jet (σ.N_pos i)) L.countable
  have one := SteinbergRankThree.ordOp_eq_one.2 one
  have a := LeafAction.isFn (P := P) (Γ := Γ)
  let J (γ : Γ) (z : P) := ordOp K R fun i => jetPull (σ.N i) (γ • ·) z
  have o (γ z) : (J γ z).On R.sites := SteinbergRankThree.on_ordOp ..
  have unit (z) : J 1 z = 1 := by simpa [J, SteinbergRankThree.jetPull_id] using one
  have mul (γ δ z) : J δ z * J γ (δ • z) = J (γ * δ) z := by
    simp only [J, ← ordOp_mul _ (ordinary_jetPull (a _) _) (ordinary_jetPull (a _) _), mul_smul, SteinbergRankThree.jetPull_comp (a δ) (a γ)]
  refine ⟨⟨L.sites, L.countable, R, one, d, L.cut, L.isCut, L.on_cut, L.norm_cut, fun γ z => J γ⁻¹ (γ • z) * L.move γ, by simp [unit, L.move_one],
    fun γ z Z m => ?_, fun γ δ z => ?_, fun γ => ?_⟩⟩
  · rw [mul_assoc, L.move_cut γ m, ((L.on_cut _).commute (o ..) d).left_comm]
  · rw [((L.on_move γ).commute (o ..) d).mul_mul_mul_comm, L.move_mul, mul_inv_rev, ← mul, mul_smul, inv_smul_smul, mul_assoc _ (L.move _)]
  · convert SteinbergRankThree.IsTame.const (P := P) d (L.on_move γ) (L.norm_move γ) using 2 with z
    exact (mul_assoc ..).symm.trans (by rw [mul, inv_mul_cancel, unit, one_mul] : J γ z * J γ⁻¹ (γ • z) * L.move γ = _)

end ConstLabel

variable (K) in
theorem Lam.exists_label [Datum] [AdicField σ K] [HasLabels K] {Z : Set LeafGroup} (o : IsOpen Z) (b : IsCompact (closure Z)) (n : Z.Nonempty) :
    ∃ L : SteinbergRankThree.Lam.Label K Hs₂ Γ LeafGroup, L.window = Z := by
  let : MulAction Γ G := .compHom _ Γ.toG
  have : SMulInvariantMeasure Γ G volume := ⟨fun γ _ _ => measure_preimage_mul _ (Γ.toG γ) _⟩
  have e := G.measurePreserving_toGc.measure_preimage o.nullMeasurableSet
  obtain ⟨L⟩ := HasLabels.out (K := K) Γ (G.measurePreserving_toGc.1 o.measurableSet) (e ▸ o.measure_ne_zero _ n)
    (e ▸ measure_ne_top_of_subset subset_closure b.measure_ne_top)
  obtain ⟨L⟩ := (L.push G.measurePreserving_toGc (fun _ _ => map_mul ..) o.measurableSet).nonempty_labelling Hs₂
  exact ⟨.of L o b n, rfl⟩

end SteinbergForms
