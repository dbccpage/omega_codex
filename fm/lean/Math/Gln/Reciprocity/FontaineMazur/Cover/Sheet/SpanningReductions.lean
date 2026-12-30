import Gln.Reciprocity.FontaineMazur.Cover.Sheet.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Product.LatticesInProducts

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Sheet

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ}

variable {ι κ : Type*} {s : Finset ι} {δ δ' : Λ} {η η' : ℝ} {U : ι → E.Sub} {Y : E.Lat}

open Bundle

theorem exists_sup_above {L : Type*} [Lattice L] [ValuedLattice L] (b : L) (s : Finset ι) (f : ι → L) :
    ∃ Z, b ≤ Z ∧ (∀ i ∈ s, f i ≤ Z) ∧ (∀ Y, b ≤ Y → relVal Z Y ≤ ∑ i ∈ s, relVal (f i) Y) ∧
      ∀ p : L → Prop, p b → (∀ i ∈ s, p (f i)) → (∀ x y, p x → p y → p (x ⊔ y)) → p Z := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨b, le_rfl, by simp, fun Y h => by simpa [relVal_nonpos_iff], fun _ h _ _ => h⟩
  | cons a s ha ih =>
    obtain ⟨Z, hb, hf, rel, ind⟩ := ih
    simp only [Finset.forall_mem_cons, Finset.sum_cons]
    refine ⟨f a ⊔ Z, le_sup_of_le_right hb, ⟨le_sup_left, fun i hi => le_sup_of_le_right (hf i hi)⟩, fun Y h => ?_,
      fun p pb pf ps => ps _ _ pf.1 (ind p pb pf.2 ps)⟩
    have := relVal_inf_add_relVal_sup_le (f a) Y Z Y
    rw [sup_idem] at this
    linarith [relVal_nonneg (f a ⊓ Z) (Y ⊓ Y), rel Y h]

theorem SpansMod.of_depth_le {U : ι → E.Sub} (h : SpansMod δ s U η) (nonneg : 0 ≤ δ') (le : δ' ≤ δ) :
    SpansMod δ' s U η := fun Y ge hY =>
  h Y (le_trans (by simpa using Sub.red_anti le (⊥ : E.Sub)) ge) fun i hi => (Sub.red_anti le _).trans (hY i hi)

theorem SpansMod.of_le {U : ι → E.Sub} {s' : Finset κ} {U' : κ → E.Sub} (h : SpansMod δ s U η)
    (le : ∀ i ∈ s, ∃ j ∈ s', U i ≤ U' j) (le' : η ≤ η') : SpansMod δ s' U' η' := fun Y ge hY =>
  (h Y ge fun i hi => let ⟨j, hj, l⟩ := le i hi; (Sub.red_mono l δ).trans (hY j hj)).trans le'

theorem SpansMod.mono (h : SpansMod δ s U η) (le : η ≤ η') : SpansMod δ s U η' := fun Y a b => (h Y a b).trans le

theorem SpansMod.relVal_o_le (h : SpansMod δ s U η) (ge : -δ +ᵥ E.o ≤ Y) :
    relVal E.o Y ≤ η + ∑ i ∈ s, relVal ((U i).red δ) Y := by
  obtain ⟨Z, hb, hf, rel, -⟩ := exists_sup_above (-δ +ᵥ E.o) s fun i => (U i).red δ
  linarith [relVal_triangle E.o Z Y, h Z hb hf, rel Y ge]

theorem SpansMod.map_sub (h : SpansMod δ s U η) (e : Embedding E T) : SpansMod δ s (fun i => e.sub (U i)) η := by
  intro Y ge hY
  obtain ⟨Z, hb, hf, -, ind⟩ := exists_sup_above (-δ +ᵥ E.o) s fun i => (U i).red δ
  have : e.lat Z ≤ Y := ind (e.lat · ≤ Y) (by simpa) (by simpa only [e.red_sub] using hY) fun x y a b => by simp [a, b]
  refine (relVal_mono le_rfl this).trans ?_
  rw [← e.lat_o, e.relVal_lat]
  exact h Z hb hf

theorem SpansMod.tensor [IsSpace E] [IsSpace W] (t : Tensor E W T) {U : ι → E.Sub} {s' : Finset κ} {U' : κ → W.Sub}
    (h : SpansMod δ s U η) (h' : SpansMod δ s' U' η') (nonneg : 0 ≤ δ) :
    SpansMod δ (s ×ˢ s') (fun i => t.left (U i.1) ⊓ t.right (U' i.2)) (η + η') := by
  intro Y ge hY
  obtain ⟨Z, hb, hf, -, ind⟩ := exists_sup_above (-δ +ᵥ E.o) s fun i => (U i).red δ
  obtain ⟨Z', hb', hf', -, ind'⟩ := exists_sup_above (-δ +ᵥ W.o) s' fun i => (U' i).red δ
  have le' : Z' ≤ W.o := ind' (· ≤ W.o) (by simpa using Sub.red_le_o nonneg (⊥ : W.Sub))
    (fun _ _ => Sub.red_le_o nonneg _) fun _ _ => sup_le
  have le : t.lat Z Z' ≤ Y := by
    refine ind (t.lat · Z' ≤ Y) ?_ (fun i hi => ?_) fun x y a b => by simpa only [t.sup_lat] using sup_le a b
    · exact le_trans (b := t.lat (-δ +ᵥ E.o) W.o) (by gcongr) (by simpa)
    have hi' := Sub.red_le_o nonneg (U i)
    refine ind' (t.lat _ · ≤ Y) ?_ (fun j hj => ?_) fun x y a b => by simpa only [t.lat_sup] using sup_le a b
    · exact le_trans (b := t.lat E.o (-δ +ᵥ W.o)) (by gcongr) (by simpa)
    have hj' := Sub.red_le_o nonneg (U' j)
    refine le_trans ?_ (hY (i, j) (Finset.mk_mem_product hi hj))
    simp only [t.red_inf nonneg, t.red_left, t.red_right]
    exact le_inf (by gcongr) (by gcongr)
  have := t.relVal_lat_le E.o Z W.o Z'
  rw [t.lat_o, IsSpace.dim_eq, IsSpace.dim_eq] at this
  linarith [relVal_mono (le_refl T.o) le, h Z hb hf, h' Z' hb' hf']

section Marks

variable {r ε h : ℝ} {n p : ℕ} {N : Net K r} {I : Set ℝ} {M : ℝ → K → W.Sub}

theorem _root_.FontaineMazurTheory.Cover.IsMarks.spansMod_prime (hM : IsMarks V I N ε n h M) (good : law.Good p) (le : p ≤ n) {u δ : ℝ}
    (hu : u ∈ I) (pos : 0 < δ) : SpansMod (δ • P p) N.points (M u) (ε * (δ * log p)) :=
  fun Y _ => hM.separated p good le u hu δ pos Y

theorem _root_.FontaineMazurTheory.Cover.IsMarks.map_sub (hM : IsMarks V I N ε n h M) (e : Embedding W T) :
    IsMarks V I N ε n h fun u κ => e.sub (M u κ) := by
  have sup (s : Finset K) (u) : (s.sup fun κ => e.sub (M u κ)) = e.sub (s.sup (M u)) := (map_finset_sup ..).symm
  exact ⟨hM.one_le, by simpa only [e.val_sub] using hM.val_le, by simpa only [sup, e.val_sub] using hM.span,
    fun u hu κ hκ => e.degGE_sub (hM.degGE u hu κ hκ), by simpa only [e.dist_sub] using hM.dist_le,
    by simpa only [sup, e.lengthMod_sub] using hM.frobenius, fun p good le u hu δ pos Y hY =>
    (hM.spansMod_prime good le hu pos).map_sub e Y ((Sub.le_red ..).trans (hY _ (N.round_mem 1))) hY⟩

end Marks

theorem SpansMod.relVal_red_finsetSup_le (h : SpansMod δ s U η) (nonneg : 0 ≤ δ) {R : E.Sub} {A : ι → E.Sub}
    (dims : ∑ i ∈ s, (val (U i) - val R) ≤ E.dim - val R + η') (hR : ∀ i ∈ s, R ≤ A i) (hA : ∀ i ∈ s, A i ≤ U i)
    (ge : R.red δ ≤ Y) :
    relVal ((R ⊔ s.sup A).red δ) Y ≤ ∑ i ∈ s, relVal ((A i).red δ) Y + (η + η' * size δ) := by
  obtain ⟨Z, hb, hf, rel, ind⟩ := exists_sup_above (R.red δ) s fun i => (A i).red δ
  have le : Z ≤ (R ⊔ s.sup A).red δ := ind (· ≤ _) (Sub.red_mono le_sup_left _)
    (fun i hi => Sub.red_mono (le_sup_of_le_right (Finset.le_sup hi)) _) fun _ _ => sup_le
  have big := h.relVal_o_le ((Sub.le_red ..).trans hb)
  have terms : ∑ i ∈ s, relVal ((U i).red δ) Z ≤ ∑ i ∈ s, size δ * ((val (U i) - val R) - relVal (A i) R) :=
    Finset.sum_le_sum fun i hi => (relVal_mono le_rfl (hf i hi)).trans
      ((lengthMod_of_ge nonneg (hA i hi)).trans_le (by rw [relVal_of_ge (hR i hi)]; linarith))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at terms
  have small := relVal_finset_sup_le_sum s A R
  rw [relVal_eq_val_sup_sub, sup_comm] at small
  have tri := relVal_triangle ((R ⊔ s.sup A).red δ) Z Y
  rw [relVal_of_ge le, Sub.val_red nonneg] at tri
  rw [relVal_of_ge (le.trans (Sub.red_le_o nonneg _)), val_o] at big
  linarith [rel Y ge, mul_le_mul_of_nonneg_left (add_le_add small dims) (size_nonneg nonneg)]

theorem lengthMod_sup_inf_le {R : E.Sub} {Γ B B' : ι → E.Sub} (nonneg : 0 ≤ δ) (hη : 0 ≤ η) (hΓ : ∀ i ∈ s, R ≤ Γ i)
    (hB : ∀ i ∈ s, R ≤ B i) (hB' : ∀ i ∈ s, R ≤ B' i) (span : SpansMod δ s Γ (η * size δ))
    (dims : ∑ i ∈ s, (val (Γ i) - val R) ≤ E.dim - val R + η)
    (split : ∀ i ∈ s, relVal (B' i) (s.sup fun j => Γ j ⊓ B' i) ≤ η)
    (le : ∀ i ∈ s, lengthMod δ (B i) (B' i) ≤ η * size δ) :
    lengthMod δ (s.sup fun i => Γ i ⊓ B i) (s.sup fun i => Γ i ⊓ B' i) ≤ 20 * s.card * η * size δ := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  have hδ := size_nonneg nonneg
  have apart : ∀ i ∈ s, contact δ (Γ i) (B' i) ≤ 3 * η * size δ := fun i hi => by
    let A := fun j => if j = i then Γ j else Γ j ⊓ B' i
    have ge (j) : Γ j ⊓ B' i ≤ A j := by dsimp only [A]; split_ifs <;> simp
    have h := span.relVal_red_finsetSup_le nonneg dims (A := A) (Y := (Γ i).red δ ⊔ (B' i).red δ)
      (fun j hj => (le_inf (hΓ j hj) (hB' i hi)).trans (ge j)) (fun j _ => by dsimp only [A]; split_ifs <;> simp)
      (le_sup_of_le_left (Sub.red_mono (hΓ i hi) _))
    rw [Finset.sum_eq_zero fun j _ => relVal_eq_zero_iff.2 (by
      dsimp only [A]; split_ifs with e
      exacts [e ▸ le_sup_left, le_sup_of_le_right (Sub.red_mono inf_le_right _)])] at h
    have near : relVal (Γ i ⊔ B' i) (R ⊔ s.sup A) ≤ η := by
      rw [sup_comm (Γ i), relVal_sup_eq_of_le (le_sup_of_le_right (Finset.le_sup_of_le hi (by simp [A])))]
      exact (relVal_mono le_rfl (le_sup_of_le_right (Finset.sup_mono_fun fun j _ => ge j))).trans (split i hi)
    have := (lengthMod_le nonneg _ _).trans (mul_le_mul_of_nonneg_left near hδ)
    rw [← relVal_red_sup nonneg]
    refine (relVal_triangle _ ((R ⊔ s.sup A).red δ) _).trans ?_
    unfold lengthMod at this
    linarith
  have each : ∀ i ∈ s, lengthMod δ (Γ i ⊓ B i) (s.sup fun i => Γ i ⊓ B' i) ≤ 4 * η * size δ := fun i hi => by
    refine (lengthMod_mono le_rfl le_rfl (Finset.le_sup (f := fun i => Γ i ⊓ B' i) hi)).trans
      ((lengthMod_inf_le nonneg _ _ _).trans ?_)
    rw [lengthMod_of_le inf_le_left]
    linarith [apart i hi, le i hi, lengthMod_mono (le_refl δ) (inf_le_right (a := Γ i) (b := B i)) (le_refl (B' i))]
  have h := span.relVal_red_finsetSup_le nonneg dims (A := fun i => Γ i ⊓ B i)
    (Y := (s.sup fun i => Γ i ⊓ B' i).red δ) (fun j hj => le_inf (hΓ j hj) (hB j hj)) (fun _ _ => inf_le_left)
    (Sub.red_mono (Finset.le_sup_of_le hi₀ (le_inf (hΓ _ hi₀) (hB' _ hi₀))) _)
  have sum := Finset.sum_le_card_nsmul _ _ _ each
  have one : (1 : ℝ) ≤ s.card := mod_cast Finset.card_pos.2 ⟨i₀, hi₀⟩
  refine (lengthMod_mono le_rfl le_sup_right le_rfl).trans (h.trans ?_)
  simp only [lengthMod, nsmul_eq_mul] at sum
  nlinarith [mul_nonneg hη hδ]

end FontaineMazurTheory.Cover.Sheet
