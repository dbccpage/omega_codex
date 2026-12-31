import Gln.GaussianModel.RationalPoints.Construction.Family.Probe.Degree
import Gln.GaussianModel.RationalPoints.Construction.Restriction.Quadratic

namespace GaussianFoundations.Points.Construction.Vars
open Filter Fam
variable {k : Type} [Field k] [Ground k] [Uncountable k] {X : Type} [Variety k X] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  {ι : Type} [Finite ι] {Y : (Fam X L).Sub ι} [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.C.toClass.HasScalars k] [c.Spectral]
  [c.spectrum.Growth] {V : Vars c} {E : Type*} [AddCommGroup E] [Module ℝ E] [ShiftRightModule c.spectrum E] [FiniteDimensional ℝ E]
  {π : ShiftEquivariantMap E (Axis c → c.spectrum.N)} {s : Set E}

theorem fin_general (h : V.SubsheafClass.fam X Y) (l : Y ≤ const X (V.amb.pow ι)) (gen : Probe.span s = ⊤) (fin : ∀ x ∈ s, (V.Fin (π x)).fam X Y) :
    ∀ᶠ p in general X, ∀ x, V.Fin (π x) (Y.fibre p) := by
  obtain ⟨t, i, e, n⟩ := exists_linearIndependent ℝ s
  filter_upwards [h, le_iff.1 l, fibre_const X (V.amb.pow ι), n.setFinite.eventually_all.2 fun x m => fin x (i m)] with p h l a f x
  refine (quadratic π h (a ▸ l) (top_unique (gen.ge.trans (Probe.span_le (fun x m => ?_) fun z _ => Probe.shift_mem_span z))) f x).1
  exact Submodule.span_le.2 Probe.subset_span (e.ge (Submodule.subset_span m))

theorem famFin_of_span (h : V.SubsheafClass.fam X Y) (l : Y ≤ const X (V.amb.pow ι)) (gen : Probe.span s = ⊤) (fin : ∀ x ∈ s, (V.Fin (π x)).fam X Y) (x) :
    V.FamFin (π x) Y := famFin_iff.2 ⟨(fin_general h l gen fin).mono fun _ h => h x, l⟩

theorem exists_famForm (h : ∀ x, V.FamFin (π x) Y) : ∃ g : Form E, (∀ x, V.famDeg (π x) Y = g x) ∧
    ∀ᶠ p in general X, V.form π (Y.fibre p) = g ∧ ∀ x, V.Fin (π x) (Y.fibre p) ∧ V.deg (π x) (Y.fibre p) = g x := by
  let b := (Module.finBasis ℝ E).equivFun
  let := NormedAddCommGroup.induced E _ b b.injective
  let := NormedSpace.induced ℝ E _ b
  obtain ⟨t, n, d⟩ := TopologicalSpace.exists_countable_dense E
  have f : ∀ᶠ p in general X, ∀ x, V.Fin (π x) (Y.fibre p) ∧ V.deg (π x) (Y.fibre p) = V.form π (Y.fibre p) x := by
    filter_upwards [h 0, fin_general (s := .univ) (Eventually.mono (h 0) fun _ a => a.1.1) (h 0).le (top_unique Probe.subset_span) fun x _ => (h x).fin]
      with p a f x using ⟨f x, (form_apply f a.2 x).symm⟩
  have e := f.and ((eventually_countable_ball n).2 fun x _ => deg_general (h x).fin)
  obtain ⟨q, fq, eq⟩ := e.exists
  have same : ∀ᶠ p in general X, V.form π (Y.fibre p) = V.form π (Y.fibre q) := e.mono fun p ⟨fp, ep⟩ => DFunLike.coe_injective <|
    Continuous.ext_on d (Form.continuous _) (Form.continuous _) fun x m => by rw [← (fp x).2, ← (fq x).2, ep x m, eq x m]
  exact ⟨_, fun x => common_eq ((f.and same).mono fun p ⟨f, e⟩ => (f x).2.trans (congrArg (· x) e)), (f.and same).mono fun p ⟨f, e⟩ => ⟨e, e ▸ f⟩⟩

theorem famDeg_mem_forms (h : ∀ x, V.FamFin (π x) Y) : (fun x => V.famDeg (π x) Y) ∈ forms E :=
  let ⟨g, e, _⟩ := exists_famForm h; funext e ▸ g.mem

end GaussianFoundations.Points.Construction.Vars
