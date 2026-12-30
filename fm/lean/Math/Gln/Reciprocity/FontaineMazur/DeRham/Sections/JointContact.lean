import Gln.Reciprocity.FontaineMazur.DeRham.Sections.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Degree

noncomputable section

open Finset MetricLattice

namespace FontaineMazurTheory.DeRham

open Bundle

variable {Λ : DepthSpace} {B : Bundle Λ} {ι : Type*} {δ η : Λ}

theorem relVal_inf'_le_sum (Y : B.Lat) {s : Finset ι} (hs : s.Nonempty) (f : ι → B.Lat) :
    relVal Y (s.inf' hs f) ≤ ∑ i ∈ s, relVal Y (f i) := by
  induction hs using Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
    rw [inf'_cons hs, sum_cons]
    exact (relVal_inf_le ..).trans (by linarith)

theorem red_inf_le_inf' (δ : Λ) {s : Finset ι} (hs : s.Nonempty) (U : ι → B.Sub) :
    (s.inf U).red δ ≤ s.inf' hs fun i => (U i).red δ :=
  le_inf' _ _ fun _ hi => Sub.red_mono (inf_le hi) δ

theorem finDeg_finsetInf {s : Finset ι} {U : ι → B.Sub} (fin : ∀ i ∈ s, (U i).FinDeg) : (s.inf U).FinDeg :=
  inf_induction (by simp) (fun _ h _ h' => h.inf h') fin

section Independent

def IndependentIn (N : B.Sub) (U : ι → B.Sub) : Prop :=
  ∀ i (s : Finset ι), i ∉ s → N ⊓ U i ⊔ N ⊓ s.inf U = N

variable {N : B.Sub} {U : ι → B.Sub}

theorem IndependentIn.val_inf (h : IndependentIn N U) (s : Finset ι) :
    val (N ⊓ s.inf U) = val N + ∑ i ∈ s, (val (N ⊓ U i) - val N) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    have := val_sup_add_val_inf (N ⊓ U i) (N ⊓ s.inf U)
    rw [h i s hi, ← inf_inf_distrib_left] at this
    rw [inf_cons, sum_cons]
    linarith

theorem IndependentIn.degGE_inf (h : IndependentIn N U) (fin : N.FinDeg) {c : ι → ℝ}
    (hU : ∀ i, (N ⊓ U i).DegGE (N.deg - c i)) (s : Finset ι) :
    (N ⊓ s.inf U).DegGE (N.deg - ∑ i ∈ s, c i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using ⟨fin, le_rfl⟩
  | cons i s hi ih =>
    have := liouville (hU i).1 ih.1 (le_refl (0 : Λ))
    rw [h i s hi, contact_zero] at this
    rw [inf_cons, sum_cons, inf_inf_distrib_left]
    exact ⟨(hU i).1.inf ih.1, by linarith [(hU i).2, ih.2]⟩

end Independent

variable [Fintype ι] [Nonempty ι] (U : ι → B.Sub)

theorem jointContact_eq_relVal (δ : Λ) : jointContact δ U =
    relVal (univ.inf' univ_nonempty fun i => (U i).red δ) ((univ.inf U).red δ) :=
  (relVal_of_ge (red_inf_le_inf' ..)).symm

theorem jointContact_nonneg (δ : Λ) : 0 ≤ jointContact δ U :=
  jointContact_eq_relVal U δ ▸ relVal_nonneg ..

@[simp] theorem jointContact_zero : jointContact 0 U = 0 := by simp [jointContact]

theorem relVal_red_le_jointContact (δ : Λ) (Y : B.Lat) :
    relVal Y ((univ.inf U).red δ) ≤ ∑ i, relVal Y ((U i).red δ) + jointContact δ U := by
  rw [jointContact_eq_relVal]
  exact (relVal_triangle ..).trans (add_le_add (relVal_inf'_le_sum ..) le_rfl)

theorem lengthMod_le_jointContact (δ : Λ) (X : B.Sub) :
    lengthMod δ X (univ.inf U) ≤ ∑ i, lengthMod δ X (U i) + jointContact δ U :=
  relVal_red_le_jointContact ..

theorem le_red_of_jointContact {U : ι → B.Sub} (zero : jointContact δ U = 0) {Y : B.Lat}
    (le : ∀ i, Y ≤ (U i).red δ) : Y ≤ (univ.inf U).red δ :=
  (le_inf' _ _ fun i _ => le i).trans (relVal_eq_zero_iff.1 ((jointContact_eq_relVal U δ).symm.trans zero))

theorem jointContact_mono (hδ : 0 ≤ δ) (le : δ ≤ η) : jointContact δ U ≤ jointContact η U := by
  obtain ⟨ε, hε, rfl⟩ : ∃ ε, 0 ≤ ε ∧ η = ε + δ := ⟨η - δ, sub_nonneg.2 le, by simp⟩
  set M := univ.inf' univ_nonempty fun i => (U i).red δ
  have low (i) : -ε +ᵥ M ≤ (U i).red (ε + δ) ⊓ (-ε +ᵥ B.o) := by
    rw [Sub.red_add_inf_vadd hε hδ]
    gcongr
    exact inf'_le _ (mem_univ i)
  rw [jointContact_eq_relVal, jointContact_eq_relVal]
  calc relVal M _ = relVal (-ε +ᵥ M) (-ε +ᵥ (univ.inf U).red δ) := by simp
    _ = relVal (-ε +ᵥ M) ((univ.inf U).red (ε + δ)) := by
      rw [← Sub.red_add_inf_vadd hε hδ, relVal_inf_eq_of_le ((low (Classical.arbitrary ι)).trans inf_le_right)]
    _ ≤ _ := relVal_mono (le_inf' _ _ fun i _ => (low i).trans inf_le_left) le_rfl

theorem jointContact_add (apart : δ ⊓ η = 0) :
    jointContact (δ + η) U = jointContact δ U + jointContact η U := by
  have hδ : 0 ≤ δ := apart ▸ inf_le_left
  have hη : 0 ≤ η := apart ▸ inf_le_right
  have sum : δ + η = δ ⊔ η := by rw [← inf_add_sup, apart, zero_add]
  have key {Y Z : B.Lat} (hY : (univ.inf U).red δ ≤ Y) (hY' : Y ≤ B.o) (hZ : (univ.inf U).red η ≤ Z)
      (hZ' : Z ≤ B.o) : val (Y ⊓ Z) = val Y + val Z := by
    have ge := sup_le_sup hY hZ
    rw [← Sub.red_depth_inf, apart, Sub.red_zero] at ge
    simpa [le_antisymm (sup_le hY' hZ') ge] using val_sup_add_val_inf Y Z
  have le_o {δ : Λ} (h : 0 ≤ δ) : (univ.inf' univ_nonempty fun i => (U i).red δ) ≤ B.o :=
    (inf'_le _ (mem_univ (Classical.arbitrary ι))).trans (Sub.red_le_o h _)
  have split : (univ.inf' univ_nonempty fun i => (U i).red δ ⊓ (U i).red η) =
      (univ.inf' univ_nonempty fun i => (U i).red δ) ⊓ univ.inf' univ_nonempty fun i => (U i).red η :=
    eq_of_forall_le_iff fun _ => by simp [forall_and]
  simp only [jointContact, sum, Sub.red_depth_sup]
  rw [split, key (red_inf_le_inf' ..) (le_o hδ) (red_inf_le_inf' ..) (le_o hη),
    key le_rfl (Sub.red_le_o hδ _) le_rfl (Sub.red_le_o hη _)]
  ring

theorem jointContact_map {B' : Bundle Λ} (e : Embedding B B') (δ : Λ) :
    jointContact δ (fun i => e.sub (U i)) = jointContact δ U := by
  rw [jointContact, jointContact, ← e.val_lat, ← e.val_lat, ← e.red_sub, map_finset_inf, map_finset_inf']
  simp only [Function.comp_def, e.red_sub]

theorem sum_deg_add_jointContact_le [B.IsNeutral] {U : ι → B.Sub} (hδ : 0 ≤ δ) (fin : ∀ i, (U i).FinDeg) :
    ∑ i, (U i).deg + jointContact δ U ≤ (univ.inf U).deg := by
  suffices ∀ {s : Finset ι} (hs : s.Nonempty), ∑ i ∈ s, (U i).deg +
      (val (s.inf' hs fun i => (U i).red δ) - val ((s.inf U).red δ)) ≤ (s.inf U).deg from this _
  intro s hs
  induction hs using Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
    have fs : (s.inf U).FinDeg := finDeg_finsetInf fun i _ => fin i
    have := liouville (fin i) fs hδ
    rw [contact_eq_inf hδ] at this
    rw [inf'_cons hs, inf_cons, sum_cons]
    linarith [IsNeutral.deg_nonpos ((fin i).sup fs), val_sup_add_val_inf ((U i).red δ) ((s.inf U).red δ),
      val_sup_add_val_inf ((U i).red δ) (s.inf' hs fun i => (U i).red δ),
      val_mono (sup_le_sup_left (red_inf_le_inf' δ hs U) ((U i).red δ))]

end FontaineMazurTheory.DeRham
