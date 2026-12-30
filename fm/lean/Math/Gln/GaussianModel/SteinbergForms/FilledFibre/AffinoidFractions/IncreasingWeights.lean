import Gln.GaussianModel.SteinbergForms.FilledFibre.AffinoidFractions.LeafFractions

noncomputable section
namespace SteinbergForms.Filling.Stokes.Make
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small IsProj)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Filling.Stage (Back SectionFractionData Blocks mix)
open Cells (apart above)
open SteinbergForms.Leaf.Potential (lg)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} {Y : Set (Pt (m + 1))}
  {x y : Roots ℂ_[ℓ]} {c : Rim} {t : ℝ}

theorem continuous_leafPower : Continuous Leaf.pw := NNReal.isEmbedding_coe.continuous_iff.2 <| by
  simpa only [Function.comp_def, Cells.power_coe] using continuous_const.rpow continuous_neg fun _ => .inl (NeZero.ne (ℓ : ℝ))

theorem nn_comm (x y : Roots ℂ_[ℓ]) : ‖x - y‖₊ = ‖y - x‖₊ := by rw [← nnnorm_neg, neg_sub]
theorem nn_tri (x y z : Roots ℂ_[ℓ]) : ‖x - z‖₊ ≤ max ‖x - y‖₊ ‖y - z‖₊ := by simpa using IsUltrametricDist.nnnorm_add_le_max (x - y) (y - z)
theorem dist_le_size (c : Rim) (y) : ‖y - c.centre‖₊ ≤ c.size y := le_sup_left
theorem le_size (c : Rim) (y) : -c.depth ≤ lg (c.size y) := Potential.neg_le_log₂ le_sup_right

theorem size_le (h : ‖y - c.centre‖₊ ≤ Leaf.pw t) (l : t ≤ c.depth) : lg (c.size y) ≤ -t := by
  simpa using Potential.log_le_log₂ (size_pos c y) (max_le h (Leaf.negPower_le_negPower.2 l))

theorem exists_slope {μ : ℝ} (p : 0 < μ) (h : A.Holds (2 * μ) c) : ∃ (β : Rim →₀ ℝ) (a : ℝ), (∀ b ≠ c, β b ≠ 0 → A.Misses b) ∧ 0 ≤ β c ∧ ∀ y ∈ A.set 0, baseWeightValuation y β + a ≤ 0 ∧
    (y ∉ A.set μ → baseWeightValuation y β + a ≤ -μ) ∧ (‖y - c.centre‖₊ ≤ Leaf.pw c.depth → (∀ h ∈ A.holes, ‖y - h.1‖₊ = c.size h.1) → 0 ≤ baseWeightValuation y β + a) := by
  let b (h : Roots ℂ_[ℓ] × ℚ) : Rim := ⟨h.1, max h.2 (c.depth + 1), lt_max_of_lt_right (by linarith [c.pos])⟩
  have miss (h) (i : h ∈ A.holes) : A.Misses (b h) := fun y k => le_trans (by simp [b]) (k.2 h i)
  have ne (h) : b h ≠ c := fun e => by have := congr(Rim.depth $e); grind
  refine ⟨.single c 1 + ∑ h ∈ A.holes, (.single c 1 - .single (b h) 1), -c.depth - ∑ h ∈ A.holes, (lg (c.size h.1) + c.depth), fun e n z => ?_,
    by simp [ne]; positivity, fun y i => ?_⟩
  · obtain ⟨h, i, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ h ∈ A.holes, Finsupp.single (b h) (1 : ℝ) e ≠ 0 by simpa [n] using z)
    exact (Finsupp.single_apply_ne_zero.1 z).1 ▸ miss h i
  let T (h : Roots ℂ_[ℓ] × ℚ) := lg (c.size y) + lg (c.size h.1) + c.depth - lg ((b h).size y)
  rw [show baseWeightValuation y _ + _ = -(lg (c.size y) + c.depth) - ∑ h ∈ A.holes, T h by
    simp only [map_add, map_sum, map_sub, flatWeight_single, T, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, one_mul]; ring]
  have eq (h) (k : h ∈ A.holes) : (b h).size y = ‖y - h.1‖₊ := max_eq_left (miss h k y i)
  have pos (h) (k : h ∈ A.holes) : 0 ≤ T h := by
    have := le_size c y; have := le_size c h.1
    obtain l | l := le_max_iff.1 ((eq h k).trans_le (nn_tri y c.centre h.1))
    · have := Potential.log_le_log₂ (size_pos ..) (l.trans (dist_le_size c y)); dsimp [T]; linarith
    · have := Potential.log_le_log₂ (size_pos ..) (l.trans ((nn_comm ..).trans_le (dist_le_size c h.1))); dsimp [T]; linarith
  have s := Finset.sum_nonneg pos; have l := le_size c y
  refine ⟨by linarith, fun n => ?_, fun a e => ?_⟩
  · simp only [Leaf.Annulus.set, mem_ofPred, not_and_or] at n; push Not at n
    obtain n | ⟨g, k, n⟩ := n
    · have := (lt_max_iff.1 (n.trans_le (nn_tri y c.centre _))).resolve_right
        ((nn_comm ..).trans_le ((le_sup_left.trans h.1).trans (Leaf.negPower_le_negPower.2 (by linarith)))).not_gt
      linarith [Potential.neg_le_log₂ (this.le.trans (dist_le_size c y)), Leaf.negPower_le_negPower.1 (le_sup_right.trans h.1)]
    · have x := Potential.log_le_log₂ (size_pos ..) ((eq g k).trans_le n.le); have z := Finset.single_le_sum pos k
      rw [Potential.log_negPower] at x; dsimp only [T] at z ⊢; linarith [Potential.neg_le_log₂ (h.2 g k)]
  · have := size_le a le_rfl
    linarith [Finset.sum_nonpos (s := A.holes) (f := T) fun h k => by simp only [T, eq h k, e h k]; linarith]

variable (A) in
structure IsEdgeSlopeWeight (μ : ℝ) (V : Finset Rim) (β : Rim →₀ ℝ) (a : ℝ) : Prop where
  nonempty : V.Nonempty
  apart : (V : Set Rim).Pairwise Rim.Apart
  holds : ∀ c ∈ V, A.Holds μ c ∧ β c = 1
  misses : ∀ c ∉ V, β c ≠ 0 → A.Misses c
  mem : ∀ y ∈ A.set 0, baseWeightValuation y β + a ∈ Icc (-μ) 0
  inside : ∀ y ∈ A.set μ, baseWeightValuation y β + a = 0
  outside : ∀ ν ∈ Ioc 0 μ, ∀ y ∉ A.set ν, baseWeightValuation y β + a ≤ ν - μ

theorem exists_apart (s : Finset Rim) : ∃ V ⊆ s, (V : Set Rim).Pairwise Rim.Apart ∧ ∀ c ∈ s, ∃ b ∈ V, ¬c.Apart b := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨∅, by simp⟩
  | insert c s _ h =>
    obtain ⟨V, l, p, h⟩ := h
    by_cases k : ∃ b ∈ V, ¬c.Apart b; · exact ⟨V, by grind, p, by grind⟩
    push Not at k
    refine ⟨insert c V, by grind, ?_, by have : ¬c.Apart c := (by simp [Rim.Apart]); grind⟩
    rw [Finset.coe_insert]
    exact p.insert fun b i _ => ⟨k b i, fun e => by rw [nn_comm, e]; exact k b i e.symm⟩

theorem eventually_isEdgeSlopeWeight (A : Leaf.Annulus) : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ μ : ℚ, μ = t → (A.set μ).Nonempty → ∃ V β a, IsEdgeSlopeWeight A μ V β a := by
  classical
  have T (a : ℝ) (f : ℝ → ℝ) (c : Continuous f) (e : f 0 = a) : Tendsto (fun t => Leaf.pw (f t)) (𝓝[>] 0) (𝓝 (Leaf.pw a)) :=
    ((continuous_leafPower.comp c).tendsto' 0 _ (by simp [e])).mono_left nhdsWithin_le_nhds
  have s₁ (h g : Roots ℂ_[ℓ] × ℚ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖h.1 - g.1‖₊ ≤ Leaf.pw (g.2 - t) → ‖h.1 - g.1‖₊ ≤ Leaf.pw g.2 :=
    (eventually_imp_distrib_left.2 (T g.2 (g.2 - ·) (by fun_prop) (by simp)).eventually_lt_const).mono fun _ => le_imp_le_of_lt_imp_lt
  have s₂ (h : Roots ℂ_[ℓ] × ℚ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖A.centre - h.1‖₊ < Leaf.pw A.depth → ‖A.centre - h.1‖₊ ≤ Leaf.pw (A.depth + t) :=
    eventually_imp_distrib_left.2 (T A.depth (A.depth + ·) (by fun_prop) (by simp)).eventually_const_le
  have s₃ (h : Roots ℂ_[ℓ] × ℚ) : ∀ᶠ t : ℝ in 𝓝[>] 0, (A.depth : ℝ) < h.2 → t < (h.2 - A.depth) / 2 :=
    eventually_imp_distrib_left.2 fun l => nhdsWithin_le_nhds (gt_mem_nhds (by linarith))
  filter_upwards [self_mem_nhdsWithin, A.holes.eventually_all.2 fun h _ => A.holes.eventually_all.2 fun g _ => s₁ h g,
    A.holes.eventually_all.2 fun h _ => s₂ h, A.holes.eventually_all.2 fun h _ => s₃ h]
  clear T s₁ s₂ s₃
  rintro _ (p : (0 : ℝ) < _) s₁ s₂ s₃ μ rfl ⟨x, hx⟩
  have q : 0 < μ := mod_cast p
  let o : Rim := ⟨A.centre, A.depth + μ, add_pos A.pos q⟩
  let dn (c : Rim) : Rim := ⟨c.centre, c.depth + μ, add_pos c.pos q⟩
  have fin : {c : Rim | (c.centre, c.depth + μ) ∈ A.holes ∧ A.Holds μ c}.Finite :=
    (A.holes.finite_toSet.preimage (f := fun c : Rim => (c.centre, c.depth + μ)) fun _ _ _ _ => by simp [Rim.ext_iff]).subset fun _ => And.left
  obtain ⟨V, hV, apart, cover⟩ := exists_apart fin.toFinset
  replace hV (c) (i : c ∈ V) := (fin.mem_toFinset.1 (hV i)).out
  have top (c) (i : c ∈ V) := max_le_iff.1 (hV c i).2.1
  have deep (c) (i : c ∈ V) : o.depth ≠ c.depth := fun e => by
    have := s₃ _ (hV c i).1 (by simp [← e, o]; linarith); simp [← e, o] at this; linarith
  have holds : ∀ c ∈ insert o V, A.Holds μ c := Finset.forall_mem_insert .. |>.2 ⟨⟨by simp [Rim.size, o], fun h i => (hx.2 h i).trans
    ((nn_tri x A.centre _).trans (max_le (le_sup_of_le_right (by simpa [o] using hx.1)) ((nn_comm ..).trans_le le_sup_left)))⟩, (hV · · |>.2)⟩
  let T (y) (c : Rim) := lg (c.size y) - lg ((dn c).size y)
  have eq (y) : baseWeightValuation y (.single o 1 + ∑ c ∈ V, (.single c 1 - .single (dn c) 1)) + -o.depth = -(lg (o.size y) + o.depth) - ∑ c ∈ V, T y c := by
    simp only [map_add, map_sum, map_sub, flatWeight_single, T, Finset.sum_sub_distrib, Finset.sum_neg_distrib, one_mul]; ring
  have pos (y c) : 0 ≤ T y c := sub_nonneg.2 (Potential.log_le_log₂ (size_pos ..) (max_le_max le_rfl (by simp [dn, q.le])))
  have zero (y) (c : Rim) (l : Leaf.pw c.depth ≤ ‖y - c.centre‖₊) : T y c = 0 :=
    (pos y c).antisymm' (sub_nonpos.2 (Potential.log_le_log₂ (size_pos ..) ((max_le le_rfl l).trans le_sup_left)))
  have sum (y) := Finset.sum_nonneg (s := V) fun c _ => pos y c
  have ho : (o.depth : ℝ) = A.depth + μ := by simp [o]
  refine ⟨insert o V, .single o 1 + ∑ c ∈ V, (.single c 1 - .single (dn c) 1), -o.depth, by simp, ?_, fun c i => ⟨holds c i, ?_⟩, fun c n z => ?_,
    fun y i => ?_, fun y i => ?_, fun ν ⟨ν0, ν1⟩ y n => ?_⟩
  · rw [Finset.coe_insert]; exact apart.insert fun c i _ => ⟨(deep c i · |>.elim), (deep c i ·.symm |>.elim)⟩
  · have : ∑ b ∈ V, Finsupp.single (dn b) (1 : ℝ) c = 0 := Finset.sum_eq_zero fun b k => Finsupp.single_eq_of_ne fun e => by
      simpa [e, Rim.size, dn, q.not_ge] using (holds c i).2 _ (hV b k).1
    have n : o ∉ V := (deep o · rfl)
    simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.sub_apply, Finset.sum_sub_distrib, this]
    obtain rfl | i := Finset.mem_insert.1 i
    exacts [by simp [Finsupp.single_apply, n], by simp [Finsupp.single_apply, i, (ne_of_mem_of_not_mem i n).symm]]
  · rw [Finset.mem_insert, not_or] at n
    obtain ⟨b, i, rfl⟩ : ∃ b ∈ V, dn b = c := by simpa [Finsupp.single_apply, Ne.symm n.1, n.2] using z
    exact fun y k => by simpa [dn] using k.2 _ (hV b i).1
  · rw [eq]; refine ⟨?_, by linarith [sum y, le_size o y]⟩
    by_cases k : ∃ c ∈ V, ‖y - c.centre‖₊ < Leaf.pw c.depth
    swap
    · push Not at k; rw [Finset.sum_eq_zero fun c i => zero y c (k c i)]; linarith [size_le (c := o) i.1 (by linarith)]
    obtain ⟨c, k, l⟩ := k
    have one {b c} (i : b ∈ V) (j : c ∈ V) (x : ‖y - b.centre‖₊ < Leaf.pw b.depth) (z : ‖y - c.centre‖₊ < Leaf.pw c.depth) (l : b.depth ≤ c.depth) : b = c := by
      have d := (nn_tri b.centre y c.centre).trans_lt (max_lt ((nn_comm ..).trans_lt x) (z.trans_le (by simpa)))
      have := (le_max_iff.1 (show Leaf.pw b.depth ≤ c.size b.centre by simpa using (hV c j).2.2 _ (hV b i).1)).resolve_left d.not_ge
      exact by_contra fun n => (apart i j n (l.antisymm (by simpa using this))).not_gt d
    rw [Finset.sum_eq_single_of_mem c k fun b j n => zero y b (le_of_not_gt fun z => n ((le_total ..).elim (one j k z l) (one k j l z · |>.symm)))]
    have a := size_le (c := o) ((nn_tri y c.centre _).trans (max_le (l.le.trans (top c k).2) ((nn_comm ..).trans_le (top c k).1))) ho.ge
    have b : -(c.depth + μ : ℝ) ≤ lg ((dn c).size y) := by simpa [dn] using le_size (dn c) y
    dsimp only [T]; linarith [size_le l.le le_rfl]
  · rw [eq, Finset.sum_eq_zero fun c k => zero y c (by simpa using i.2 _ (hV c k).1)]; linarith [le_size o y, size_le (c := o) i.1 ho.ge]
  rw [eq]
  obtain l | l := lt_or_ge (Leaf.pw (A.depth + ν)) ‖y - A.centre‖₊
  · linarith [sum y, Potential.neg_le_log₂ (l.le.trans (dist_le_size o y))]
  obtain ⟨h, i, M⟩ := Finset.exists_min_image {h ∈ A.holes | ‖y - h.1‖₊ < Leaf.pw (h.2 - ν)} (·.2) <| Finset.filter_nonempty_iff.2 <| by
    by_contra! h; exact n ⟨l, h⟩
  obtain ⟨i, d⟩ := Finset.mem_filter.1 i
  have far := s₃ h i <| lt_of_not_ge fun k => (hx.2 h i).not_gt <| (nn_tri x y _).trans_lt <| max_lt ((nn_tri x A.centre y).trans_lt
    (max_lt (hx.1.trans_lt (Leaf.powNeg_lt_powNeg_iff.2 (by linarith))) ((nn_comm ..).trans_lt (l.trans_lt (Leaf.powNeg_lt_powNeg_iff.2 (by linarith))))))
    (d.trans_le (Leaf.negPower_le_negPower.2 (by linarith)))
  obtain ⟨c, k, e⟩ := cover ⟨h.1, h.2 - μ, by have := A.pos; rify at this ⊢; linarith⟩ <| fin.mem_toFinset.2 ⟨by simpa,
    max_le (s₂ h i ((nn_tri _ y _).trans_lt (max_lt ((nn_comm ..).trans_lt (l.trans_lt (Leaf.powNeg_lt_powNeg_iff.2 (by linarith))))
      (d.trans_le (Leaf.negPower_le_negPower.2 (by linarith)))))) (by simp; linarith), fun g j => le_of_not_gt fun k => by
      obtain ⟨a, b⟩ := max_lt_iff.1 k
      rw [Leaf.powNeg_lt_powNeg_iff] at b; push_cast at b
      have := M g (Finset.mem_filter.2 ⟨j, (nn_tri y h.1 _).trans_lt (max_lt (d.trans_le (Leaf.negPower_le_negPower.2 (by linarith)))
        ((s₁ h i g j ((nn_comm ..).trans_le a.le)).trans_lt (Leaf.powNeg_lt_powNeg_iff.2 (by linarith))))⟩)
      rify at this; linarith⟩
  simp only [Rim.Apart, Classical.not_imp, not_lt] at e
  have f : (c.depth : ℝ) = h.2 - μ := by simp [← e.1]
  have := size_le (c := dn c) ((nn_tri y h.1 _).trans (max_le d.le ((s₁ h i _ (hV c k).1 (by simpa [f] using e.2)).trans (by simp; linarith)))) (by simp [dn]; linarith)
  have z := Finset.single_le_sum (fun c _ => pos y c) k
  dsimp only [T] at z ⊢; linarith [le_size o y, le_size c y]

end SteinbergForms.Filling.Stokes.Make
