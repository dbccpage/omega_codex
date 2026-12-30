import Gln.Reciprocity.FontaineMazur.Cover.Sheet.OneSheet
import Gln.Reciprocity.FontaineMazur.Fibres.Main

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

open Cover

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ}

namespace Trivial

theorem exists_base {D : Pt OneSheet → ℝ} (h : Cover.IsTest D) : ∃ c, D = base c ∧ Weil.IsTest c := by
  obtain ⟨f, smooth, eq⟩ := h.smooth
  refine ⟨fun u => D ⟨u, 1⟩, rfl, ?_, .intro (h.2.isCompact.image Pt.continuous_u) fun u out =>
    not_not.1 fun ne => out ⟨⟨u, 1⟩, subset_tsupport D ne, rfl⟩⟩
  simp only [eq, Pt.coord]
  exact smooth.comp (contDiff_id.prodMk contDiff_const)

theorem integral_pairing (c c' : ℝ → ℝ) : ∫ x : Pt OneSheet, Weil.pairing c x.u * c' x.u = Weil.form c c' :=
  deg_base fun u => Weil.pairing c u * c' u

def form : Form OneSheet where
  toFun D x := Weil.pairing (fun u => D ⟨u, 1⟩) x.u
  map_add h h' x := by
    obtain ⟨c, rfl, hc⟩ := exists_base h
    obtain ⟨c', rfl, hc'⟩ := exists_base h'
    exact Weil.pairing_add hc.isSmooth hc'.isSmooth x.u
  map_smul {D} _ a x := Weil.pairing_smul a (fun u => D ⟨u, 1⟩) x.u
  continuous h := by
    obtain ⟨c, rfl, hc⟩ := exists_base h
    exact hc.isSmooth.continuous_pairing.comp Pt.continuous_u
  map_left h g x := by
    obtain ⟨c, rfl, -⟩ := exists_base h
    rw [left_base]
    exact (Weil.pairing_translate g.u c (g.u + x.u)).trans (by rw [add_sub_cancel_left]; rfl)
  map_right h k x := by
    obtain ⟨c, rfl, -⟩ := exists_base h
    rw [right_base]
    change Weil.pairing (exp k.u • translate (-k.u) c) x.u = Weil.pairing c (x.u + k.u)
    rw [Weil.pairing_smul, Weil.pairing_translate, sub_neg_eq_add, exp_neg, mul_inv_cancel_left₀ (exp_ne_zero _)]
  symm h h' := by
    obtain ⟨c, rfl, hc⟩ := exists_base h
    obtain ⟨c', rfl, hc'⟩ := exists_base h'
    exact (integral_pairing c c').trans ((Weil.form_comm hc.regular hc'.regular).trans (integral_pairing c' c).symm)
  map_base _ _ := rfl

theorem isCurve {S : (Pt OneSheet → ℝ) → G.Sub} (h : IsPrecurve P.line 1 S) : IsCurve P.line form 1 S := by
  have curve := h.isBaseCurve
  simp only [log_one, Pt.central_zero, right_one] at curve
  have small {c : ℝ → ℝ} (hc : Weil.IsTest c) (adm : Admissible (K := OneSheet) 1 (base c)) : Weil.deg c < G.dim := by
    obtain ⟨c', int, le, lt⟩ := adm
    exact (integral_mono hc.integrable int fun u => le ⟨u, 1⟩).trans_lt (G.dim_eq ▸ lt)
  refine ⟨h, fun hD adm => ?_, fun hL hD adm le => ?_⟩
  · obtain ⟨c, rfl, hc⟩ := exists_base hD.1
    rw [curve.deg_eq_form hc (fun u => hD.nonneg ⟨u, 1⟩) (small hc adm), wt_base, G.dim_eq,
      show form.prod (base c) (base c) = _ from integral_pairing c c]
    ring
  · obtain ⟨l, rfl, hl⟩ := exists_base hL.1
    obtain ⟨c, rfl, hc⟩ := exists_base hD.1
    refine curve.slopesLE hl (fun u => hL.nonneg ⟨u, 1⟩) hc (fun u => hD.nonneg ⟨u, 1⟩) (small (hl.add hc) adm)
      fun t ht u pos => ?_
    rw [BaseCurve.fibreSlope, Weil.pairing_add hl.isSmooth (hc.isSmooth.smul t), Weil.pairing_smul, G.dim_eq]
    exact le t ht ⟨u, 1⟩ pos

theorem hasConductor : Fibres.HasConductor form 1 3 := by
  intro f A _ mem _ hA lip
  have := Weil.le_pairing (u := 0) (D := f) (K := A) (M := 1) (fun u => (mem u).1) (by linarith) (mem 0).2 fun v => by
    linarith [(abs_le.1 (lip v 0)).1]
  rw [show Fibres.sheetIndicator₂ (1 : OneSheet) f = base f from funext fun _ => if_pos rfl]
  exact le_trans (by rw [exp_zero]; linarith) this

end Trivial

variable (P) in
def unitPlaces : PlaceDepths P (K := Unit) ∅ fun _ _ => 1 where
  toFun p _ := P p
  nonneg p _ := P.nonneg p
  size_eq hp _ _ := by rw [P.size_eq hp, mul_one]
  sum_eq _ := by simp
  eq_zero h := by simp at h
  disjoint _ _ _ h := (h rfl).elim

@[simp] theorem unitPlaces_apply (p : ℕ) (g : Unit) : unitPlaces P p g = P p := rfl

theorem exists_hasFibres_unit (base : G.HasBaseCurve P) :
    ∃ C γ, 2 ≤ γ ∧ Fibres.HasFibres (unitPlaces P) G.toBundle C γ := by
  obtain ⟨C, fibres⟩ := Fibres.hasFibres_of_hasCurve 1
  obtain ⟨S, hS⟩ := base.exists_line one_pos
  let _ : Fintype OneSheet := PUnit.fintype
  refine ⟨C, 3, by norm_num, fibres (K := OneSheet) (V := unitPlaces P) ⟨S, Trivial.isCurve hS.1⟩ (fun p g => ?_)
    Trivial.hasConductor (by norm_num) (by simp)⟩
  rw [Places.above, show ({g} : Set OneSheet) = univ from eq_univ_of_forall fun _ => rfl, indicator_univ]
  by_cases hp : p.Prime
  · exact (P.line.chart_one ⟨hp, Finset.notMem_empty p⟩).symm
  · rw [P.line.chart_of_not_good fun h => hp h.1]
    exact P.eq_zero hp

end FontaineMazurTheory.Monodromy
