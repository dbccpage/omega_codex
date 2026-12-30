import Gln.GaussianModel.Foundations.Galois.NormalBasis.Frame
import Gln.GaussianModel.Foundations.Galois.NormalBasis.FactorExchange
import Gln.GaussianModel.Foundations.Galois.NormalBasis.Cell

noncomputable section
namespace GaussianFoundations.Galois.Action
open Lin.Sub Filter Topology Set Metric MeasureTheory Galois.Normal
variable {L : Lin} [Tensor L] [Complete L] {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] {ρ : Action G L}
  {ε ε' η : ℝ} {O : Set G} {B P : L.Sub Unit}

theorem exists_piece (r : ρ.fixed.Rich) (m : O ∈ 𝓝 1) (X Y : L.Sub Unit) (p : 0 < η) :
    ∃ B, (ρ.Tame B ∧ B ≤ ρ.span O Y) ∧ rk B ≤ exc Y X + η ∧ exc (Y ⊔ X) (B ⊔ X) ≤ η := by
  obtain ⟨C, -, a, b⟩ := SubField.complement (X := X ⊓ Y) le_top r.1 (ρ.swaps le_rfl r.2) SubField.top_apply (half_pos p)
  obtain ⟨B, t, -, d, l⟩ := ρ.exists_tame_le (on_univ (C ⊓ Y)) (half_pos p) m
  refine ⟨B, ⟨t, l.trans (ρ.span_mono le_rfl inf_le_right)⟩, ?_, ?_⟩
  · rw [show X ⊓ Y ⊓ C = C ⊓ Y ⊓ X by order] at a
    linarith [excess_eq_rank_sub_rank_inf₂ (C ⊓ Y) X, excess_mono₃ (inf_le_right : C ⊓ Y ≤ Y) (le_refl X), (abs_le.1 (abs_rk_sub_le (C ⊓ Y) B)).1]
  · have h := (excess_sup_right_le _ _ X).trans ((excess_inf_right_le _ _ Y).trans b)
    rw [top_inf_eq, sup_inf_assoc_of_le _ inf_le_right, show X ⊓ Y ⊔ C ⊓ Y ⊔ X = C ⊓ Y ⊔ X by order] at h
    linarith [excess_triangle₄ (Y ⊔ X) (C ⊓ Y ⊔ X) (B ⊔ X), excess_sup_right_le (C ⊓ Y) B X, excess_le_dist₂ (C ⊓ Y) B]

theorem exists_pieces {I : Type*} (r : ρ.fixed.Rich) (m : O ∈ 𝓝 1) (Y : I → L.Sub Unit) (s : Finset I) (p : 0 < η) :
    ∃ B : I → L.Sub Unit, (∀ i, ρ.Tame (B i) ∧ B i ≤ ρ.span O (Y i)) ∧ ∑ i ∈ s, rk (B i) ≤ rk (s.sup Y) + η ∧ exc (s.sup Y) (s.sup B) ≤ η := by
  classical
  induction s using Finset.cons_induction generalizing η with
  | empty => exact ⟨fun _ => ⊥, fun _ => ⟨ρ.tame_of_fixed (by simp), bot_le⟩, by simp [p.le]⟩
  | cons i s n ih =>
    obtain ⟨B, t, a, b⟩ := ih (half_pos p)
    obtain ⟨C, u, c, d⟩ := exists_piece r m (s.sup Y) (Y i) (half_pos p)
    have e j (h : j ∈ s) : Function.update B i C j = B j := Function.update_of_ne (ne_of_mem_of_not_mem h n) ..
    refine ⟨Function.update B i C, fun j => by obtain rfl | h := eq_or_ne j i <;> simp [*], ?_, ?_⟩
    · rw [Finset.sum_cons, Finset.sum_congr rfl fun j h => congrArg rk (e j h), Function.update_self, Finset.sup_cons]
      rw [exc] at c; linarith
    · rw [Finset.sup_cons, Finset.sup_cons, Finset.sup_congr rfl e, Function.update_self]
      linarith [excess_triangle₄ (Y i ⊔ s.sup Y) (C ⊔ s.sup Y) (C ⊔ s.sup B), excess_sup_sup C (s.sup Y) C (s.sup B), excess_self₃ C]

variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsProbabilityMeasure μ]

variable (μ) in
theorem Tame.spread (t : ρ.Tame B) (p : 0 < η) :
    ∀ᶠ δ in 𝓝 0, ∀ P, ρ.IsFrame μ δ P → Indep P B → ∀ V, rk (ρ.span V (P ⊓ B)) ≤ rk B * μ.real (cthickening δ V) + η := by
  obtain ⟨O, m, r⟩ := t.exists_nhds (half_pos p)
  set b := rk B + η / 2 with hb
  have b0 : 0 ≤ b := (rk_nonneg _).trans r
  let good U := ∃ e : ℝ → ℝ, Tendsto e (𝓝 0) (𝓝 0) ∧
    ∀ δ P, ρ.IsFrame μ δ P → Indep P B → ∀ V, rk (ρ.span (V ∩ U) (P ⊓ B)) ≤ b * μ.real (cthickening δ V ∩ U) + e δ
  obtain ⟨U, c, l, h⟩ : ∃ U, Cell μ U ∧ univ ⊆ U ∧ ∀ U' ⊆ U, Cell μ U' → good U' := by
    refine isCompact_univ.induction_on ?_ (fun _ _ l h => h.imp fun _ h => ⟨h.1, l.trans h.2.1, h.2.2⟩) ?_ fun g _ => ?_
    · exact ⟨∅, .empty, le_rfl, fun U l _ => ⟨fun _ => 0, tendsto_const_nhds, by simp [subset_empty_iff.1 l]⟩⟩
    · refine fun _ _ ⟨U₁, c₁, l₁, h₁⟩ ⟨U₂, c₂, l₂, h₂⟩ => ⟨_, c₁.union c₂, union_subset_union l₁ l₂, fun U l c => ?_⟩
      obtain ⟨e₁, t₁, h₁⟩ := h₁ _ inter_subset_right (c.inter c₁)
      obtain ⟨e₂, t₂, h₂⟩ := h₂ (U \ U₁) (sdiff_le_iff.2 l) (c.inter c₁.compl)
      refine ⟨fun δ => e₁ δ + e₂ δ, by simpa using t₁.add t₂, fun δ P f i V => ?_⟩
      grw [show V ∩ U = V ∩ (U ∩ U₁) ∪ V ∩ (U \ U₁) by grind, span_union, rk_sup_le, h₁ δ P f i, h₂ δ P f i,
        ← measureReal_inter_add_sdiff (s := cthickening δ V ∩ U) c₁.1, inter_assoc, inter_sdiff_assoc]
      linarith
    obtain ⟨U₁, l₁, mem, o, c₁⟩ := exists_cell μ ((continuous_mul_const g⁻¹).tendsto' _ _ (mul_inv_cancel g) m)
    refine ⟨U₁, mem_nhdsWithin_of_mem_nhds (o.mem_nhds mem), U₁, c₁, le_rfl, fun U l c =>
      ⟨fun δ => b * (μ.real (cthickening δ U) - μ.real U + δ), by simpa using ((c.tendsto.sub_const (μ.real U)).add tendsto_id).const_mul b,
        fun δ P f i V => ?_⟩⟩
    have : μ.real (cthickening δ (V ∩ U)) ≤ μ.real (cthickening δ V ∩ U) + (μ.real (cthickening δ U) - μ.real U) := by
      rw [← measureReal_sdiff (self_subset_cthickening U) c.1]
      have := cthickening_subset_of_subset δ (inter_subset_left : V ∩ U ⊆ V)
      have := cthickening_subset_of_subset δ (inter_subset_right : V ∩ U ⊆ U)
      exact (measureReal_mono (by grind)).trans (measureReal_union_le ..)
    have k : rk (ρ.span (V ∩ U) B) ≤ rk (ρ.span ((· * g⁻¹) ⁻¹' O) B) := rk_mono (ρ.span_mono (fun _ h => l₁ (l h.2)) le_rfl)
    rw [rk_span_mul] at k
    refine (ρ.rk_span_product_le isProduct_inf (by simp) i).trans ((mul_le_mul_of_nonneg_left (k.trans r) (rk_nonneg _)).trans ?_)
    grw [f.small, this]; linarith
  obtain ⟨e, lim, h⟩ := h univ l (by simpa using Cell.empty.compl)
  refine (lim.eventually_le_const (half_pos p)).mono fun δ l P f i V => ?_
  have := h δ P f i V
  rw [inter_univ, inter_univ, hb] at this
  linarith [mul_le_of_le_one_right (half_pos p).le (measureReal_le_one (μ := μ) (s := cthickening δ V))]

variable [IsIsometricSMul G G] [IsIsometricSMul Gᵐᵒᵖ G] [μ.IsMulLeftInvariant]

open Pointwise in
theorem IsFrame.refine (h : ρ.IsFrame μ ε P) (f : ρ.Faithful) (r : ρ.fixed.Rich) (p : 0 < ε') (le : ε' ≤ ε) :
    ∃ P', ρ.IsFrame μ ε' P' ∧ ∀ V, exc (ρ.span V P') (ρ.span (cthickening ε V) P) ≤ 3 * ε := by
  have q : 0 < ε' / 4 := by positivity
  obtain ⟨s, -, big⟩ := ρ.exists_finset_span univ P (p.trans_le le)
  obtain ⟨B, t, sum, ex⟩ := exists_pieces r (closedBall_mem_nhds 1 (p.trans_le le)) (ρ · P) s q
  obtain ⟨C, ⟨u, -⟩, rC, eC⟩ := exists_piece r univ_mem (s.sup (ρ · P)) ⊤ q
  replace rC : rk C ≤ 1 - rk (s.sup (ρ · P)) + ε' / 4 := by simpa [exc] using rC
  have all : exc ⊤ (C ⊔ s.sup B) ≤ ε' / 2 := by
    rw [top_sup_eq] at eC
    linarith [excess_triangle₄ ⊤ (C ⊔ s.sup (ρ · P)) (C ⊔ s.sup B), excess_sup_sup C (s.sup (ρ · P)) C (s.sup B), excess_self₃ C]
  obtain ⟨θ, θ0, small⟩ := exists_pos_mul_lt q s.card
  obtain ⟨δ, δ0, ⟨hB, hC⟩, δ1⟩ := (((s.eventually_all.2 fun g _ => (t g).1.spread μ θ0).and (u.spread μ q)).and (eventually_le_nhds q)).exists_gt
  obtain ⟨S, cS, oB, oC⟩ := Site.exists_large ((s.eventually_all.2 fun g _ => eventually_on (B g)).and (eventually_on C))
  obtain ⟨Q, fr, oQ⟩ : ∃ Q, ρ.IsFrame μ δ Q ∧ On Sᶜ Q :=
    let ⟨Q, h⟩ := f.exists_frame μ r δ0; let ⟨π, o⟩ := exists_on_compl cS Q
    ⟨perm π Q, ⟨by simpa [span_perm] using h.1, by simpa [span_perm] using h.2⟩, o⟩
  have i {X : L.Sub Unit} (o : On S X) : Indep Q X := (On.indep_compl o oQ).symm
  replace hC := hC Q fr (i oC)
  refine ⟨Q ⊓ C ⊔ s.sup fun g => ρ g⁻¹ (Q ⊓ B g), ⟨?_, fun V => ?_⟩, fun V => ?_⟩ <;> simp only [span_sup, span_finsetSup, span_apply, inv_inv]
  · have := ρ.le_rk_span_product (V := univ) isProduct_inf (by simp) (i ((On S).sup oC ((On S).finsetSup oB)))
    rw [(i oC).inf_sup (i ((On S).finsetSup oB)), isProduct_inf.flip.finsetSup fun g m => i (oB g m), span_sup, span_finsetSup] at this
    refine le_trans ?_ this
    replace all : 1 - rk (C ⊔ s.sup B) ≤ ε' / 2 := by simpa [exc] using all
    linarith [fr.large, mul_nonneg (sub_nonneg.2 (rk_le_one (ρ.span univ Q))) (sub_nonneg.2 (rk_le_one (C ⊔ s.sup B)))]
  · have e (g : G) : μ.real (cthickening δ ((g * ·) ⁻¹' V)) = μ.real (cthickening δ V) := by
      rw [Measure.real, Measure.real, ← measure_preimage_mul μ g (cthickening δ V)]; congr 2; ext x
      rw [Set.mem_preimage, mem_cthickening_iff, mem_cthickening_iff, ← infEDist_image (isometry_mul_left g),
        image_preimage_eq _ (mul_left_surjective g)]
    have a := exc_finsetSup_le_sum s (fun g => ρ.span ((g * ·) ⁻¹' V) (Q ⊓ B g)) fun _ => ⊥
    simp only [Finset.sup_bot, excess_bot₂] at a
    grw [rk_sup_le, hC, a, Finset.sum_le_sum fun g m => hB g m Q fr (i (oB g m)) _]
    simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    grw [sum, rC]
    linarith [mul_le_of_le_one_right q.le (measureReal_le_one (μ := μ) (s := cthickening δ V)),
      measureReal_mono (μ := μ) (cthickening_mono (by linarith : δ ≤ ε') V)]
  · have : s.sup (fun g => ρ.span ((g * ·) ⁻¹' V) (Q ⊓ B g)) ≤ ρ.span (cthickening ε V) P := Finset.sup_le fun g _ => ρ.span_le_iff.2 fun v m => by
      refine ((ρ v).mono (inf_le_right.trans (t g).2)).trans ?_
      rw [span_apply, apply_span]
      refine ρ.span_mono (fun x (d : dist (g⁻¹ * (x * v⁻¹)) 1 ≤ ε) => mem_cthickening_of_dist_le _ _ _ _ m ?_) le_rfl
      rw [← dist_mul_left g, ← dist_mul_right _ _ v] at d
      simpa only [mul_inv_cancel_left, inv_mul_cancel_right, mul_one] using d
    grw [excess_sup_le₂, excess_eq_zero₂.2 this, excess_le_rk₂, hC, mul_le_of_le_one_right (rk_nonneg C) measureReal_le_one]
    linarith [h.large]

end GaussianFoundations.Galois.Action
