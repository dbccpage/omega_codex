import Gln.Reciprocity.FontaineMazur.Cover.Sheet.MarkProducts
import Gln.Reciprocity.FontaineMazur.Cover.Defect.Basic

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Sheet

open Bundle

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ}

variable {X : Scales ℕ} [X.IsFar] [law.Along X] [IsSpace W] {r ε d b b' η η' : ℝ} {N : Net K r} {t : Tensor E W T}
  {S : (Pt OneSheet → ℝ) → E.Sub} {a : K → (X.farBundle W).Sub} {Y Y' : (X.farBundle W).Lat} {D D' : Pt K → ℝ} {U U' : T.Sub}

variable (V N a Y D) in
def Contains : Prop := ∀ κ ∈ N.points, (a κ).cut (-X.farDepth V (right ⟨0, κ⟩ D) +ᵥ (X.farBundle W).o) Y ≤ Y

theorem Contains.mono (h : Contains V N a Y D) (le : Y ≤ Y') : Contains V N a Y' D := fun κ hκ =>
  (Sub.cut_le_iff.1 ((h κ hκ).trans le)).2

theorem Contains.inf (h : Contains V N a Y D) (h' : Contains V N a Y' D') (hD : IsDivisor D) (hD' : IsDivisor D') :
    Contains V N a (Y ⊓ Y') (D ⊔ D') := fun κ hκ => by
  rw [right_sup, X.farDepth_sup V (hD.right _).2 (hD'.right _).2]
  exact le_inf ((Sub.cut_mono le_rfl (Lat.vadd_le_vadd (neg_le_neg le_sup_left) le_rfl) inf_le_left).trans (h κ hκ))
    ((Sub.cut_mono le_rfl (Lat.vadd_le_vadd (neg_le_neg le_sup_right) le_rfl) inf_le_right).trans (h' κ hκ))

theorem Contains.sup (h : Contains V N a Y D) (h' : Contains V N a Y' D') (hD : IsDivisor D) (hD' : IsDivisor D') :
    Contains V N a (Y ⊔ Y') (D ⊓ D') := fun κ hκ => by
  rw [right_inf, X.farDepth_inf V (hD.right _).2 (hD'.right _).2, neg_inf, cut_sup_vadd]
  exact sup_le (h.mono le_sup_left κ hκ) (h'.mono le_sup_right κ hκ)

variable (N ε d a) in
def IsNegligible : Prop := ∃ e h, IsGrading N e a ∧ (∀ κ ∈ N.points, (a κ).DegGE (-h)) ∧ 2 * e * d + N.points.card * h ≤ ε

theorem Contains.neg_val_le (h : Contains V N a Y D) (fine : IsNegligible ε d N a) (hD : IsDivisor D) (le : deg D ≤ d)
    {c : ℝ → ℝ} (defect : X.HasDefect P.line d S t c U Y η) : -val Y ≤ deg D + ε := by
  obtain ⟨e, k, g, low, small⟩ := fine
  have hc := isDivisor_base (K := OneSheet) defect.jets.nonneg defect.jets.integrable
  have span := (spansMod_of_degGE g low (X.farDepth_nonneg P.line hc)).relVal_o_le defect.lat_ge
  have one : ∀ κ ∈ N.points, relVal ((a κ).red (X.farDepth P.line (base c))) Y ≤ val (a κ) * deg D := fun κ hκ => by
    have := val_mono (h κ hκ)
    rw [Sub.relVal_red_lat defect.lat_ge defect.lat_le]
    simp only [Sub.val_cut, Lat.vadd_vol, Lat.o_vol, size_neg, X.size_farDepth V (hD.right _).2, deg_right, Pt.frequency_mk,
      exp_zero] at this
    linarith [Lat.vol_mono (inf_le_right (a := -X.farDepth V (right ⟨0, κ⟩ D) +ᵥ (X.farBundle W).o) (b := Y)) (a κ)]
  have sum := Finset.sum_le_sum one
  rw [← Finset.sum_mul] at sum
  rw [relVal_of_ge defect.lat_le, val_o, X.size_farDepth _ hc.2, deg_base] at span
  have := abs_le.1 (abs_sum_val_sub_one_le g)
  have e0 : 0 ≤ e := by linarith
  nlinarith [hD.deg_nonneg, defect.jets.lt]

variable (V d N t S a) in
def Represents (b : ℝ) (U : T.Sub) (D : Pt K → ℝ) (η : ℝ) : Prop :=
  ∃ c Y, Weil.deg c ≤ b ∧ X.HasDefect P.line d S t c U Y η ∧ Contains V N a Y D ∧ val Y ≤ η - deg D

theorem represents_base {c : ℝ → ℝ} (jets : HasJets P.line d S c) :
    Represents V d N t S a (Weil.deg c) (t.left (S (base c))) (base c) 0 := by
  have hc := isDivisor_base (K := OneSheet) jets.nonneg jets.integrable
  refine ⟨c, _, le_rfl, jets.hasDefect_sections X t hc le_rfl, fun κ _ => ?_, by
    simp [X.size_farDepth _ hc.2, IsSpace.dim_eq]⟩
  rw [farDepth_line V X jets.integrable, show right ⟨0, κ⟩ (base c) = base c by ext; simp, Sub.cut_self]

namespace Represents

variable (h : Represents V d N t S a b U D η) (h' : Represents V d N t S a b' U' D' η')
include h

theorem nonneg : 0 ≤ η := let ⟨_, _, _, h, _⟩ := h; h.nonneg

theorem mono (le : b ≤ b') (le' : η ≤ η') : Represents V d N t S a b' U D η' :=
  let ⟨c, Y, h₁, h₂, h₃, h₄⟩ := h
  ⟨c, Y, h₁.trans le, h₂.mono le', h₃, by linarith⟩

variable (fine : IsNegligible ε d N a) (hD : IsDivisor D) (le : deg D ≤ d)
include fine hD le

theorem abs_val_le (hε : 0 ≤ ε) : |d * (1 - val U) - deg D| ≤ 2 * η + ε := by
  obtain ⟨c, Y, -, defect, con, up⟩ := h
  have := abs_le.1 defect.abs_val_le
  have low := con.neg_val_le fine hD le defect
  exact abs_le.2 ⟨by linarith, by linarith⟩

include h' in
theorem inf (hD' : IsDivisor D') (hε : 0 ≤ ε) (lt : b + b' < d) :
    Represents V d N t S a (b + b') (U ⊓ U') (D ⊔ D') (η + η' + ε) := by
  obtain ⟨c, Y, hc, defect, con, up⟩ := h
  obtain ⟨c', Y', hc', defect', con', up'⟩ := h'
  have sum : Weil.deg (c + c') ≤ b + b' :=
    (integral_add defect.jets.integrable defect'.jets.integrable).trans_le (add_le_add hc hc')
  have jets : HasJets P.line d S (c + c') := ⟨defect.jets.curve, add_nonneg defect.jets.nonneg defect'.jets.nonneg,
    defect.jets.integrable.add defect'.jets.integrable, sum.trans_lt lt⟩
  have h₁ := defect.of_jets_le jets (le_add_of_nonneg_right defect'.jets.nonneg)
  have h₂ := defect'.of_jets_le jets (le_add_of_nonneg_left defect.jets.nonneg)
  refine ⟨_, _, sum, (h₁.inf h₂).mono (by linarith), con.inf con' hD hD', ?_⟩
  linarith [(con.sup con' hD hD').neg_val_le fine (hD.inf hD') (((hD.inf hD').deg_mono hD inf_le_left).trans le) (h₁.sup h₂),
    val_sup_add_val_inf Y Y', deg_sup_add_deg_inf hD.2 hD'.2]

theorem dist_le (h' : Represents V d N t S a b' U' D η') (hε : 0 ≤ ε) (lt : b + b' < d) :
    d * dist U U' ≤ 6 * (η + η') + 8 * ε := by
  have both := h.inf h' fine hD le hD hε lt
  rw [sup_idem] at both
  rw [dist_eq_val_add_sub]
  linarith [abs_le.1 (both.abs_val_le fine hD le hε), abs_le.1 (h.abs_val_le fine hD le hε),
    abs_le.1 (h'.abs_val_le fine hD le hε)]

end Represents

variable (V d N t S a b) in
theorem exists_best (pos : 0 < ε) (D : Pt K → ℝ) :
    ∃ Z, ∀ U η, Represents V d N t S a b U D η → Represents V d N t S a b Z D (η + ε) := by
  by_cases ne : {η | ∃ U, Represents V d N t S a b U D η}.Nonempty
  · obtain ⟨η₀, ⟨Z, hZ⟩, lt⟩ := Real.lt_sInf_add_pos ne pos
    exact ⟨Z, fun U η h => hZ.mono le_rfl (lt.le.trans (add_le_add_left 
      (csInf_le (s := {η | ∃ U, Represents V d N t S a b U D η}) ⟨0, fun _ ⟨_, h⟩ => h.nonneg⟩ ⟨U, h⟩) _))⟩
  · exact ⟨⊥, fun U η h => (ne ⟨η, U, h⟩).elim⟩

end FontaineMazurTheory.Cover.Sheet
