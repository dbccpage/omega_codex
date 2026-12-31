import Gln.Reciprocity.FontaineMazur.Cover.Sheet.Defs
import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.Chart
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Basic

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Sheet

open Bundle

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ}

theorem cut_sup_vadd (U : E.Sub) (δ η : Λ) (B Z : E.Lat) :
    U.cut ((δ ⊔ η) +ᵥ B) Z = U.cut (δ +ᵥ B) Z ⊔ U.cut (η +ᵥ B) Z := by
  obtain ⟨Δ, h₁, h₂, h₃, h₄⟩ := Lat.exists_boundedBy₄ ((δ ⊔ η) +ᵥ B) (δ +ᵥ B) (η +ᵥ B) Z
  rw [U.cut_eq_window h₁ h₄, U.cut_eq_window h₂ h₄, U.cut_eq_window h₃ h₄, Lat.inf_sup_vadd, sup_sup_distrib_right]

theorem relVal_sup_le_add (Y Y' Z : E.Lat) : relVal (Y ⊔ Y') Z ≤ relVal Y Z + relVal Y' Z := by
  have := relVal_inf_add_relVal_sup_le Y Z Y' Z
  rw [sup_idem] at this
  linarith [relVal_nonneg (Y ⊓ Y') (Z ⊓ Z)]

variable {X : Scales ℕ} {W' : Bundle (X.farDepths Λ)} {ι : Type*} {B Y : W'.Lat} {s : Finset ι} {e : ι → W'.Sub}
  {F F' H R : ι → Pt K → ℝ} {g : ℝ}

variable (V B s e F) in
def diag : W'.Lat := s.fold (· ⊔ ·) B fun j => (e j).cut (X.farDepth V (F j) +ᵥ B) B

variable (s e F) in
def diagMass : ℝ := ∑ j ∈ s, val (e j) * deg (F j)

theorem diag_le_iff : diag V B s e F ≤ Y ↔ B ≤ Y ∧ ∀ j ∈ s, (e j).cut (X.farDepth V (F j) +ᵥ B) B ≤ Y :=
  Finset.fold_op_rel_iff_and (r := fun a b => b ≤ a) sup_le_iff

theorem le_diag : B ≤ diag V B s e F := (diag_le_iff.1 le_rfl).1

theorem cut_le_diag {j : ι} (hj : j ∈ s) : (e j).cut (X.farDepth V (F j) +ᵥ B) B ≤ diag V B s e F :=
  (diag_le_iff.1 le_rfl).2 j hj

theorem relVal_diag_le_sum (le : B ≤ Y) :
    relVal (diag V B s e F) Y ≤ ∑ j ∈ s, relVal ((e j).cut (X.farDepth V (F j) +ᵥ B) B) Y := by
  induction s using Finset.cons_induction with
  | empty => simpa [diag] using relVal_nonpos_iff.2 le
  | cons j s hj ih =>
    rw [diag, Finset.fold_cons, Finset.sum_cons]
    exact (relVal_sup_le_add ..).trans (add_le_add le_rfl ih)

theorem diagMass_nonneg (hF : ∀ j, IsDivisor (F j)) : 0 ≤ diagMass s e F :=
  Finset.sum_nonneg fun j _ => mul_nonneg (CompleteMetricLattice.val_nonneg _) (hF j).deg_nonneg

theorem diagMass_eq_mul {a : ℝ} (h : ∀ j, deg (F j) = a * deg (R j)) : diagMass s e F = a * diagMass s e R := by
  simp only [diagMass, h, Finset.mul_sum, mul_left_comm]

variable [law.Along X]

theorem diag_le_diag {κ : Type*} {s' : Finset κ} {e' : κ → W'.Sub} {F' : κ → Pt K → ℝ} (hF : ∀ j, IsDivisor (F j))
    (hF' : ∀ j, IsDivisor (F' j)) (le : ∀ j ∈ s, ∃ k ∈ s', e j ≤ e' k ∧ F j ≤ F' k) :
    diag V B s e F ≤ diag V B s' e' F' := by
  refine diag_le_iff.2 ⟨le_diag, fun j hj => ?_⟩
  obtain ⟨k, hk, h, h'⟩ := le j hj
  exact (Sub.cut_mono h (Lat.vadd_le_vadd (X.farDepth_mono V (hF j).2 (hF' k).2 h') le_rfl) le_rfl).trans (cut_le_diag hk)

theorem diag_mono (hF : ∀ j, IsDivisor (F j)) (hF' : ∀ j, IsDivisor (F' j)) (le : F ≤ F') :
    diag V B s e F ≤ diag V B s e F' := diag_le_diag hF hF' fun j hj => ⟨j, hj, le_rfl, le j⟩

theorem diag_sup (hF : ∀ j, IsDivisor (F j)) (hF' : ∀ j, IsDivisor (F' j)) :
    diag V B s e (F ⊔ F') = diag V B s e F ⊔ diag V B s e F' := by
  refine eq_of_forall_ge_iff fun Y => ?_
  simp only [sup_le_iff, diag_le_iff, Pi.sup_apply, X.farDepth_sup V (hF _).2 (hF' _).2, cut_sup_vadd]
  grind

theorem val_cut_farDepth {D : Pt K → ℝ} (hD : IsDivisor D) (U : W'.Sub) :
    val (U.cut (X.farDepth V D +ᵥ B) B) = val B + val U * deg D := by
  rw [U.val_cut_vadd (X.farDepth_nonneg V hD), X.size_farDepth V hD.2, mul_comm]

theorem val_diag_le (hF : ∀ j, IsDivisor (F j)) : val (diag V B s e F) ≤ val B + diagMass s e F := by
  have := relVal_diag_le_sum (V := V) (s := s) (e := e) (F := F) (le_refl B)
  simp only [relVal_of_ge le_diag, relVal_of_ge (Sub.le_cut ..), val_cut_farDepth (hF _), add_sub_cancel_left] at this
  exact sub_le_iff_le_add'.1 this

theorem relVal_diag_le (hF : ∀ j, IsDivisor (F j)) (hF' : ∀ j, IsDivisor (F' j)) (hH : ∀ j, IsDivisor (H j))
    (le : ∀ j ∈ s, F j ≤ F' j + H j) : relVal (diag V B s e F) (diag V B s e F') ≤ diagMass s e H := by
  refine (relVal_diag_le_sum le_diag).trans (Finset.sum_le_sum fun j hj => ?_)
  have sum := (hF' j).add (hH j)
  have mono : ∀ {D}, IsDivisor D → D ≤ F' j + H j →
      (e j).cut (X.farDepth V D +ᵥ B) B ≤ (e j).cut (X.farDepth V (F' j + H j) +ᵥ B) B := fun hD le =>
    Sub.cut_mono le_rfl (Lat.vadd_le_vadd (X.farDepth_mono V hD.2 sum.2 le) le_rfl) le_rfl
  refine (relVal_mono (mono (hF j) (le j hj)) (cut_le_diag hj)).trans ?_
  rw [relVal_of_ge (mono (hF' j) (le_add_of_nonneg_right (hH j).1)), val_cut_farDepth sum, val_cut_farDepth (hF' j),
    (hF' j).deg_add (hH j)]
  linarith

theorem diag_le_o {c : Pt K → ℝ} (hc : IsDivisor c) (hF : ∀ j, IsDivisor (F j)) (le : ∀ j ∈ s, F j ≤ c) :
    diag V (-X.farDepth V c +ᵥ W'.o) s e F ≤ W'.o := by
  have low := Lat.neg_vadd_le (X.farDepth_nonneg V hc) W'.o
  refine diag_le_iff.2 ⟨low, fun j hj => (Sub.cut_le_sup ..).trans (sup_le ?_ low)⟩
  exact (Lat.vadd_le_vadd (X.farDepth_mono V (hF j).2 hc.2 (le j hj)) le_rfl).trans (vadd_neg_vadd ..).le

variable (V B s e R g) in
structure IsFrame : Prop where
  isDivisor : ∀ j, IsDivisor (R j)
  le : val B + diagMass s e R ≤ val (diag V B s e R) + g

namespace IsFrame

variable (h : IsFrame V B s e R g)
include h

theorem le_val (hF : ∀ j, IsDivisor (F j)) (le : F ≤ R) : val B + diagMass s e F ≤ val (diag V B s e F) + g := by
  have := relVal_diag_le (V := V) (B := B) (s := s) (e := e) (H := R - F) h.1 hF (fun j => (h.1 j).sub (hF j) (le j))
    fun j _ => by simp
  have mass : diagMass s e (R - F) = diagMass s e R - diagMass s e F := by
    simp only [diagMass, Pi.sub_apply, (h.1 _).deg_sub (hF _), mul_sub, Finset.sum_sub_distrib]
  rw [relVal_of_ge (diag_mono hF h.1 le), mass] at this
  linarith [h.le]

theorem dist_le (hF : ∀ j, IsDivisor (F j)) (le : F ≤ R) (Y : W'.Lat) :
    dist Y (diag V B s e F) ≤ 2 * relVal (diag V B s e F) Y + (val Y - val B - diagMass s e F) + g := by
  linarith [h.le_val hF le, dist_eq_relVal_add_relVal Y (diag V B s e F), val_sub_val Y (diag V B s e F)]

theorem dist_inf_le (hF : ∀ j, IsDivisor (F j)) (hF' : ∀ j, IsDivisor (F' j)) (le : F ≤ R) (le' : F' ≤ R) :
    dist (diag V B s e F ⊓ diag V B s e F') (diag V B s e (F ⊓ F')) ≤ 2 * g := by
  have low : ∀ j, IsDivisor ((F ⊓ F') j) := fun j => (hF j).inf (hF' j)
  have high := h.le_val (F := F ⊔ F') (fun j => (hF j).sup (hF' j)) (sup_le le le')
  have mass : diagMass s e (F ⊔ F') + diagMass s e (F ⊓ F') = diagMass s e F + diagMass s e F' := by
    simp only [diagMass, ← Finset.sum_add_distrib, ← mul_add, Pi.sup_apply, Pi.inf_apply,
      deg_sup_add_deg_inf (hF _).2 (hF' _).2]
  rw [diag_sup hF hF'] at high
  rw [dist_comm, dist_of_le (le_inf (diag_mono low hF inf_le_left) (diag_mono low hF' inf_le_right))]
  linarith [h.le_val low (inf_le_left.trans le), val_sup_add_val_inf (diag V B s e F) (diag V B s e F'),
    val_diag_le (V := V) (B := B) (s := s) (e := e) hF, val_diag_le (V := V) (B := B) (s := s) (e := e) hF']

theorem dist_patch_le {κ : Type*} {C : Finset κ} (ne : C.Nonempty) (label : ι → Pt K → κ) (mem : ∀ j y, label j y ∈ C)
    (meas : ∀ j γ, MeasurableSet {y | label j y = γ}) {A Z : κ → W'.Lat} {G : κ → ι → Pt K → ℝ} {η ω : ℝ}
    (hω : 0 ≤ ω) (hG : ∀ γ j, IsDivisor (G γ j)) (le : ∀ γ, G γ ≤ R) (hF : ∀ j, IsDivisor (F j))
    (hA : ∀ γ, dist (A γ) (diag V B s e fun j => {y | label j y = γ}.indicator (R j)) ≤ η)
    (hZ : ∀ γ, dist (Z γ) (diag V B s e (G γ)) ≤ η) (hY : dist Y (diag V B s e F) ≤ η)
    (near : ∀ j ∈ s, ∀ y, |G (label j y) j y - F j y| ≤ ω * R j y) :
    dist (C.sup' ne fun γ => A γ ⊓ Z γ) Y ≤ C.card * (2 * η + 2 * g) + η + 2 * ω * diagMass s e R := by
  set I : κ → ι → Pt K → ℝ := fun γ j => {y | label j y = γ}.indicator (R j)
  have hI : ∀ γ j, IsDivisor (I γ j) := fun γ j => (h.1 j).indicator (meas j γ)
  have one : ∀ γ, dist (A γ ⊓ Z γ) (diag V B s e (I γ ⊓ G γ)) ≤ 2 * η + 2 * g := fun γ => by
    linarith [hA γ, hZ γ, dist_inf_inf_le_add (A γ) (diag V B s e (I γ)) (Z γ) (diag V B s e (G γ)),
      h.dist_inf_le (hI γ) (hG γ) (fun j => indicator_le_self' fun y _ => (h.1 j).1 y) (le γ),
      dist_triangle (A γ ⊓ Z γ) (diag V B s e (I γ) ⊓ diag V B s e (G γ)) (diag V B s e (I γ ⊓ G γ))]
  have all : (∀ j, IsDivisor ((C.sup' ne fun γ => I γ ⊓ G γ) j)) ∧
      dist (C.sup' ne fun γ => A γ ⊓ Z γ) (diag V B s e (C.sup' ne fun γ => I γ ⊓ G γ)) ≤ C.card * (2 * η + 2 * g) := by
    clear mem
    induction ne using Finset.Nonempty.cons_induction with
    | singleton γ => exact ⟨fun j => (hI γ j).inf (hG γ j), by simpa using one γ⟩
    | cons γ C hγ ne ih =>
      have div : ∀ j, IsDivisor ((I γ ⊓ G γ) j) := fun j => (hI γ j).inf (hG γ j)
      rw [Finset.sup'_cons ne, Finset.sup'_cons ne, diag_sup div ih.1, Finset.card_cons]
      exact ⟨fun j => (div j).sup (ih.1 j), (dist_sup_sup_le_add ..).trans (by push_cast; linarith [one γ, ih.2])⟩
  set H := C.sup' ne fun γ => I γ ⊓ G γ with hH
  have eq : ∀ j y, H j y = G (label j y) j y := fun j y => by
    simp only [hH, Finset.sup'_apply, Pi.inf_apply]
    refine le_antisymm (Finset.sup'_le _ _ fun γ _ => ?_) (Finset.le_sup'_of_le _ (mem j y) (by simpa [I] using le _ j y))
    by_cases e : label j y = γ
    · simp [e]
    · exact inf_le_left.trans (by simpa [I, e] using (hG (label j y) j).1 y)
  have mass : diagMass s e (ω • R) = ω * diagMass s e R := diagMass_eq_mul fun j => deg_smul ..
  have div : ∀ j, IsDivisor ((ω • R) j) := fun j => (h.1 j).smul hω
  have h₁ := relVal_diag_le (V := V) (B := B) (s := s) (e := e) all.1 hF div fun j hj y => by
    simp only [eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [(abs_le.1 (near j hj y)).2]
  have h₂ := relVal_diag_le (V := V) (B := B) (s := s) (e := e) hF all.1 div fun j hj y => by
    simp only [eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [(abs_le.1 (near j hj y)).1]
  rw [dist_comm] at hY
  linarith [all.2, dist_eq_relVal_add_relVal (diag V B s e H) (diag V B s e F),
    dist_triangle4 (C.sup' ne fun γ => A γ ⊓ Z γ) (diag V B s e H) (diag V B s e F) Y]

end IsFrame

end FontaineMazurTheory.Cover.Sheet
