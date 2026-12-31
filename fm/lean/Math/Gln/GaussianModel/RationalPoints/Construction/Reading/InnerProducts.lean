import Gln.GaussianModel.RationalPoints.Construction.Reading.LabelledDegrees
import Gln.GaussianModel.RationalPoints.Construction.Reading.OppositeSign

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub MeasureTheory Galois Topology
open Filter hiding mem_bot mem_top mem_map mem_comap mem_sup map comap pi ker
open Zeros (Spectrum)
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] [Ground k] {ι κ σ τ E U X : Type} [Finite ι] [Finite κ] [Fintype σ] [Fintype τ] [Variety k X]
  [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]
  [Uncountable k] [Complete K] [FiniteDimensional ℝ E] [S.Growth]

namespace FlatSheafReading
open Set ComplexConjugate
open scoped ComplexOrder
variable {W : FlatSheaf k (Fin 2 → E) K} (y : FlatSheafReading σ W) {u : E}

theorem exists_labelled [DecidableEq σ] (flat : W.IsFlat) (base : ∀ j G, y.Peaks 1 (Pi.single j 1) u G → Split y.Invariant G) : ∃ g, y.Labelled u g := by
  choose G p using fun H a => y.exists_peaks flat H a u
  have s a := (p 1 a).scale flat
  have add {a b} (h : Split y.Invariant (G 1 a)) (h' : Split y.Invariant (G 1 b)) : Split y.Invariant (G 1 (a + b)) :=
    (s _).split_add (s (a - b)) (s a) (s b) y.closed_invariant h h' fun _ h => h.parallelogram
  have unit (c : GaussianInt) (o : c.norm = 1) a : G 1 (c • a) = G 1 a := by
    simpa using ((s (c • a)).smul one_pos fun _ h => by rw [h.eta_smul, o, Int.cast_one]).unique (s a)
  let A : AddSubgroup (σ → GaussianInt) := ⟨⟨⟨{a | Split y.Invariant (G 1 a)}, add⟩,
    (s 0).split_of_zero (by simpa using (Invariant.top (y := y)).eta_smul (a := 0) 0)⟩, fun {a} h => by simpa [← unit (-1) rfl a] using h⟩
  have split a : a ∈ A := Finset.univ_sum_single a ▸ sum_mem fun j _ => by
    have b : Pi.single j 1 ∈ A := base j _ (p ..)
    have c : (⟨0, 1⟩ : GaussianInt) • Pi.single j 1 ∈ A := base j _ (by rw [unit ⟨0, 1⟩ rfl]; exact p ..)
    convert add_mem (zsmul_mem b (a j).re) (zsmul_mem c (a j).im)
    ext l : 1; by_cases e : l = j <;> simp [e, Zsqrtd.ext_iff]
  choose η inv e using fun a => (s a).exists_label y.closed_invariant (split a)
  obtain ⟨w, j⟩ := Label.exists_pi η fun a b => (s b).commute (inv b) (e b) (inv a)
  have all := w.induction₂ w Label.pi_generate (fun a _ => y.Invariant a) (y.closed_invariant.preimage continuous_fst) .bot .top .sup .inf <| by
    rintro _ ⟨a, V, m, rfl⟩; simpa only [← j, w.map_apply m, w.map_apply m.compl, preimage_compl] using And.intro (inv a V) (inv a Vᶜ)
  simp only [← j] at e
  have int a := eta_eq_integral all (measurable_pi_apply a) (by simpa [← funext (e a)] using s a)
  have ae : ∀ᵐ ω ∂w.law, ∀ a : σ → GaussianInt, ∑ j, ∑ l, conj (a j : ℂ) * (a l : ℂ) * polar ω j l = ω a := ae_all_iff.2 fun a => by
    have i j l := (integral_polar (f := fun ω => ω) (fun a => (int a).2.1) j l).1
    refine Integrable.ae_eq_of_forall_setIntegral_eq (μ := w.law) (fun ω => ∑ j, ∑ l, conj (a j : ℂ) * (a l : ℂ) * polar ω j l) (fun ω => (ω a : ℂ))
      (by fun_prop) (int a).2.1.ofReal fun B b _ => ?_
    obtain ⟨d, e⟩ := (all B).exists_hom 1 u
    simp only [integral_form fun j l => (i j l).restrict, (integral_polar (f := fun ω => ω) (fun a => (int a).2.1.restrict) _ _).2, integral_complex_ofReal,
      ← (int _).2.2 B b, e, hom_polar]
  have row a : (w.map polar).map (rowHeight a) = w.map (· a) := by
    rw [Label.map_map]; exact Label.map_eq_of_ae (ae.mono fun _ h => congrArg Complex.re (h a))
  refine ⟨w.map polar, fun B => ?_, ?_, fun H i a t => ?_⟩
  · by_cases m : MeasurableSet B
    exacts [w.map_apply m ▸ all _, (w.map polar).junk m ▸ .bot]
  · refine (ae_all_iff.2 fun a => (ae_map_iff measurable_polar.aemeasurable (measurableSet_le measurable_const (measurable_form _))).2 ?_).mono fun _ => posSemidef_of_rows
    filter_upwards [ae, (int a).1] with ω h p; rw [h]; exact Complex.zero_le_real.2 p
  · convert (p H a).isStep flat i t
    rw [← ((s a).smul (by positivity) fun _ h => h.eta_one H).unique ((p H a).scale flat)]
    dsimp only; rw [← e, ← row, Label.map_apply _ measurableSet_Iic]; rfl

theorem exists_labelled_of_zero (y : FlatSheafReading Unit W) (flat : W.IsFlat) (z : y.eta 1 1 ⊤ u = 0) : ∃ g, y.Labelled u g :=
  y.exists_labelled flat fun _ _ p => (p.scale flat).split_of_zero (z.trans (by simp))

end FlatSheafReading
end GaussianFoundations.Points.Construction
