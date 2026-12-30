import Gln.Reciprocity.FontaineMazur.Cover.Sheet.RepresentingSubspaces

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Sheet

open Bundle

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ}

variable {X : Scales ℕ} [X.IsFar] [law.Along X] [IsSpace W] {r ra rb ε d η : ℝ} {Na : Net K ra} {Nb : Net K rb} {C : Net K r}
  {t : Tensor E W T} {S : (Pt OneSheet → ℝ) → E.Sub} {w : Window} {q : ℕ} {D : Pt K → ℝ} {Γ : K → T.Sub}

theorem sup_mem_fold {ι : Type*} {p : T.Sub → (X.farBundle W).Lat → Prop} {R B} {s : Finset ι} {U : ι → T.Sub} {Y : ι → _}
    (zero : p R B) (one : ∀ i ∈ s, p (U i ⊔ R) (Y i)) (sup : ∀ U Y U' Y', p U Y → p U' Y' → p (U ⊔ U') (Y ⊔ Y')) :
    p (R ⊔ s.sup U) (s.fold (· ⊔ ·) B Y) := by
  induction s using Finset.cons_induction with
  | empty => simpa
  | cons i s hi ih =>
    rw [Finset.forall_mem_cons] at one
    rw [Finset.fold_cons, Finset.sup_cons, sup_sup_distrib_left, sup_comm R]
    exact sup _ _ _ _ one.1 (ih one.2)

variable (V X t q) in
theorem hasDefect_marked (jets : HasJets P.line d S w.cap) (sheets : Finset K) (M : ℝ → K → W.Sub) (hD : w.Holds D) :
    X.HasDefect P.line d S t w.cap (w.marked q S t sheets M D)
      (diag V (-X.farDepth V (base w.cap) +ᵥ (X.farBundle W).o) (Finset.range q ×ˢ sheets)
        (fun i => X.old (M (w.point q i.1) i.2)) (w.windowRemainderAbove q D)) 0 := by
  refine sup_mem_fold (p := (X.HasDefect P.line d S t w.cap · · 0)) ?_ (fun i hi => ?_) fun _ _ _ _ h h' => by
    simpa using h.sup h'
  · simpa only [farDepth_line V X jets.integrable] using jets.hasDefect_sections X t w.isDivisor_cap.base le_rfl
  · have div := w.isDivisor_notch (Finset.mem_range.1 (Finset.mem_product.1 hi).1) (hD.nonneg ⟨w.point q i.1, i.2⟩)
    have := jets.hasDefect_product X t div.base (base_mono (w.notch_le_cap _ _ (hD.le _))) (M (w.point q i.1) i.2)
    have eq : X.farDepth V (base (w.notch q i.1 (D ⟨w.point q i.1, i.2⟩))) = _ :=
      X.farDepth_sub V w.isDivisor_cap.base.2 (hD.isDivisor_windowRemainderAbove q i).2
    rwa [farDepth_line V X jets.integrable, farDepth_line V X div.2, eq, neg_sub, sub_eq_add_neg, add_vadd] at this

variable (V d Na C t S w q) in
structure Patches (a : K → (X.farBundle W).Sub) (sheets : Finset K) (M : ℝ → K → W.Sub) (Γ : K → T.Sub) (η : ℝ) : Prop where
  dims : d * ∑ γ ∈ C.points, (val (Γ γ) - val (t.left (S (base w.cap)))) ≤
    d * (1 - val (t.left (S (base w.cap)))) + η * (w.order * w.width)
  split : ∀ {D}, w.Holds D → d * relVal (w.marked q S t sheets M D)
    (C.points.sup fun γ => Γ γ ⊓ w.marked q S t sheets M D) ≤ η * (w.order * w.width)
  represents : ∀ {D ω}, w.Holds D → 0 ≤ ω → (∀ x y, dist x y ≤ r → |D x - D y| ≤ ω * w.order) →
    Represents V d Na t S a (w.order * w.width)
      (C.points.sup fun γ => Γ γ ⊓ w.marked q S t sheets M (right ⟨0, γ⁻¹⟩ D)) D ((η + 8 * ω) * (w.order * w.width))

theorem patches {Wa Wb : Bundle Λ} [IsSpace Wa] [IsSpace Wb] (t' : Tensor Wa Wb W) {θ ϑ h k ε' : ℝ}
    {a : K → (X.farBundle Wa).Sub} {b : ℝ → K → Wb.Sub} {b'} (ha : IsGrading Na ε a)
    (low : ∀ κ ∈ Na.points, (a κ).DegGE (-k)) (hk : Na.points.card * k ≤ ε * (w.order * (w.width / q)))
    (hb : IsFarMarks X V Nb ε θ ϑ h b b') (deep : w.order ≤ θ) (hq : 0 < q) (short : w.width / q ≤ ϑ)
    (short' : w.width / q ≤ r) (le : ra ≤ rb) (pos : 0 < rb) (small : ε ≤ 1) (edge : volume.real (C.edge (100 * rb)) ≤ ε)
    (hΓ : ∀ γ ∈ C.points, X.HasDefect P.line d S t w.cap (Γ γ)
      ((relative (X.farTensor t') C Na Nb a b' γ).red (X.farDepth P.line (base w.cap))) (ε' * (w.order * w.width)))
    (hη : C.points.card * (ε' + 200 * ε) ≤ η) :
    Patches V d Na C t S w q (fun κ => (X.farTensor t').left (a κ)) Nb.points (fun u β => t'.right (b u β)) Γ η := by
  have ne : C.points.Nonempty := ⟨_, C.round_mem 1⟩
  have jets := (hΓ _ (C.round_mem 1)).jets
  have cap := w.isDivisor_cap.base (K := K)
  simp only [farDepth_line V X jets.integrable] at hΓ
  have cells : AreCells ε Na Nb w q a fun m β => X.old (b (w.point q m) β) :=
    ⟨hq, small, ha, fun m => ⟨by simpa using (hb.grading _).1, by
      have := (hb.grading (w.point q m)).2
      rwa [← (X.farLimit Wb).val_constLimit, map_finset_sup] at this⟩, ⟨k, low, hk⟩, fun _ _ => (X.farLimit Wb).degGE_zero_copy _⟩
  have n := (mul_pos w.order_pos w.width_pos).le
  have εn := mul_nonneg cells.nonneg n
  have card := mul_le_mul_of_nonneg_right (Nat.one_le_cast (α := ℝ).2 ne.card_pos) εn
  have ηn := mul_le_mul_of_nonneg_right hη n
  have rel := cells.dist_relative_le (V := V) (X.farTensor t') hb.grading_far le pos edge fun m β hβ Ω hΩ Y hY => by
    refine (hb.lengthMod_le (w.point q m) (w.order • w.block q m) ((w.isDivisor_block q m).smul w.order_pos.le)
      (fun v => (mul_le_of_le_one_right w.order_pos.le (w.block_le_one ..)).trans deep)
      (fun v hv => (w.abs_sub_point_le (right_ne_zero_of_mul hv)).trans short) β hβ Ω hΩ Y hY).trans ?_
    have one : (1 : ℝ) ≤ Nb.points.card := Nat.one_le_cast.2 (Finset.card_pos.2 ⟨_, hβ⟩)
    rw [← deg_base (K := K), w.deg_smul_block]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left cells.nonneg (by linarith) (by nlinarith))
      (mul_nonneg w.order_pos.le (w.mesh_nonneg q))
  have mark := fun {D} (hD : w.Holds D) => hasDefect_marked V X t q jets Nb.points (fun u β => t'.right (b u β)) hD
  simp only [X.farSubspace_right] at mark
  have patch := fun {D : K → Pt K → ℝ} (hD : ∀ γ, w.Holds (D γ)) {Y F ω} (hω : (0 : ℝ) ≤ ω) hF =>
    (cells.isFrame V (X.farTensor t')).dist_patch_le (Y := Y) (F := F) ne (fun j y => C.round (j.2.1⁻¹ * (y.sheet⁻¹ * j.2.2)))
      (fun _ _ => C.round_mem _) (fun j γ => Window.measurable_position _ _ (C.measurable_round (measurableSet_singleton γ)))
      (G := fun γ j => w.windowRemainderAbove q (D γ) (j.1, j.2.2)) hω (fun γ _ => (hD γ).isDivisor_windowRemainderAbove q _)
      (fun γ => (hD γ).windowRemainderAbove_le q) hF rel fun γ => cells.dist_markedSections_diagonal_le (X.farTensor t') (hD γ)
  have all := fun {D : K → Pt K → ℝ} (hD : ∀ γ, w.Holds (D γ)) =>
    Scales.HasDefect.finsetSup ne fun γ hγ => (hΓ γ hγ).inf (mark (hD γ))
  simp only [add_zero, Finset.sum_const, nsmul_eq_mul] at all
  refine ⟨?_, fun {D} hD => ?_, fun {D ω} hD hω osc => ?_⟩
  · have whole := (jets.hasDefect_sections X t w.isDivisor_cap.base le_rfl).abs_val_le
    rw [farDepth_line V X jets.integrable, AreCells.val_floor (X.farTensor t'), abs_nonpos_iff] at whole
    have one : ∀ γ ∈ C.points, d * (val (Γ γ) - val (t.left (S (base w.cap)))) ≤
        C.weight γ * (w.order * w.width) + (ε' + 20 * ε) * (w.order * w.width) := fun γ hγ => by
      have := (abs_le.1 (hΓ γ hγ).abs_val_le).1
      rw [Sub.val_red (X.farDepth_nonneg V cap), X.size_farDepth V cap.2, deg_base, w.deg_cap, IsSpace.dim_eq] at this
      linarith [mul_le_mul_of_nonneg_right
        (abs_le.1 (abs_val_relative_sub_le (X.farTensor t') ha hb.grading_far le pos small edge γ)).2 n]
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum one).trans ?_
    simp only [Finset.sum_add_distrib, C.sum_weight_mul, Finset.sum_const, nsmul_eq_mul, integral_const, probReal_univ,
      one_smul]
    linarith
  · have h₁ := patch (fun _ => hD) le_rfl (fun _ => hD.isDivisor_windowRemainderAbove q _) (cells.dist_markedSections_diagonal_le (X.farTensor t') hD)
      (by simp)
    have h₂ := (abs_le.1 ((all fun _ => hD).abs_dist_le (mark hD))).2
    rw [dist_of_le (Finset.sup_le fun _ _ => inf_le_right)] at h₂
    rw [relVal_of_ge (Finset.sup_le fun _ _ => inf_le_right)]
    linarith
  · have h₁ := patch (fun γ => hD.right γ⁻¹) hω (hD.isDivisor_aboveFarOn q) (cells.dist_far_le (X.farTensor t') hD)
      fun j hj y => by
        by_cases zero : w.block q j.1 y.u = 0
        · simp [Window.windowRemainderAbove, Window.aboveFarOn, Window.room, zero]
        simp only [Window.windowRemainderAbove, Window.aboveFarOn, Window.aboveFar, Window.room, base_apply, Pi.smul_apply, Pi.sub_apply,
          w.block_eq_one zero, w.cap_of_block_ne_zero (Finset.mem_range.1 (Finset.mem_product.1 hj).1) zero, smul_eq_mul,
          mul_one, one_mul, right_apply, Pt.frequency_mk, exp_zero, sub_sub_sub_cancel_left]
        refine osc _ _ (max_le (by simpa [Real.dist_eq] using (w.abs_sub_point_le zero).trans short') ?_)
        refine le_of_eq_of_le ?_ (C.dist_le (j.2.1⁻¹ * (y.sheet⁻¹ * j.2.2)))
        generalize C.round _ = γ
        rw [← dist_mul_left (y.sheet * j.2.1) γ, ← dist_mul_right (y.sheet * j.2.1 * γ) _ γ⁻¹]
        simp [mul_assoc]
    have h₂ := all fun γ => hD.right γ⁻¹
    have ωn := mul_le_mul_of_nonneg_left (cells.mass_room_le (X.farTensor t')) hω
    refine ⟨w.cap, _, w.deg_cap.le, (h₂.of_dist_lat (by rw [farDepth_line V X jets.integrable]; exact le_diag)
      (diag_le_o (V := V) (s := Na.points) (e := fun κ => (X.farTensor t').left (a κ)) cap hD.isDivisor_aboveFar
        fun κ _ => hD.aboveFar_le κ)).mono (by linarith), fun κ hκ => ?_, ?_⟩
    · have := (Sub.cut_le_iff.1 (cut_le_diag (V := V) (B := -X.farDepth V (base w.cap) +ᵥ (X.farBundle W).o)
        (e := fun κ => (X.farTensor t').left (a κ)) (F := w.aboveFar D) hκ)).2
      rwa [Window.aboveFar, X.farDepth_sub V cap.2 (hD.right κ).integrable, vadd_vadd, sub_eq_add_neg,
        add_neg_cancel_comm] at this
    · linarith [cells.val_far_le (V := V) (X.farTensor t') hD, h₂.nonneg, mul_nonneg hω n]

end FontaineMazurTheory.Cover.Sheet
