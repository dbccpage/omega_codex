import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Ranks.Defs

noncomputable section

namespace SteinbergRankThree.Lam.Rooted

open GaussianFoundations Maass Half MeasureTheory Function Finset
open scoped Pointwise

variable {ι : Type} (F : Rooted ι) {b : ι}

theorem up_ne (n : b ≠ F.root) : F.up b ≠ b := fun e => (F.depth_lt n).ne (congrArg _ e)

@[elab_as_elim] theorem induction {Q : ι → Prop} (b) (root : Q F.root) (step : ∀ b ≠ F.root, Q (F.up b) → Q b) : Q b :=
  (measure F.depth).wf.induction b fun b h => (eq_or_ne b F.root).elim (· ▸ root) fun n => step b n (h _ (F.depth_lt n))

variable [Fintype ι] [DecidableEq ι]

@[irreducible] def order : List ι := F.edges.toList.mergeSort fun b c => F.depth c ≤ F.depth b

theorem order_perm : F.order.Perm F.edges.toList := by unfold order; exact List.mergeSort_perm ..

@[simp] theorem mem_order : b ∈ F.order ↔ b ≠ F.root := by simp [F.order_perm.mem_iff]

@[to_additive] theorem prod_order {M : Type*} [CommMonoid M] (f : ι → M) : (F.order.map f).prod = ∏ b ∈ F.edges, f b := by
  simp [(F.order_perm.map f).prod_eq]

theorem pairwise_order : F.order.Pairwise fun b c => c ≠ b ∧ F.up c ≠ b := by
  have s : F.order.Pairwise fun b c => decide (F.depth c ≤ F.depth b) := by unfold order; exact List.pairwise_mergeSort (by grind) (by grind) _
  refine (s.and (F.order_perm.nodup_iff.2 (nodup_toList _))).imp_of_mem fun _ m h => ?_
  have := F.depth_lt (F.mem_order.1 m); grind

variable [Datum] {ψ : ι → Gt → ℝ} {Y : Set Gt} {p : ι → ℝ}

theorem preserving_update {c : ι} (n : c ≠ b) : MeasurePreserving fun h : ι → Gt => update h b ((h b)⁻¹ * h c) := by
  have : (volume : Measure Gt).IsInvInvariant := Haar.isInvInvariant _
  have m : Measurable fun h : ι → Gt => update h b ((h b)⁻¹ * h c) := by fun_prop
  refine ⟨m, Measure.ext_of_lintegral _ fun f k => ?_⟩
  rw [lintegral_map k m]
  refine lintegral_eq_of_lmarginal_eq {b} (k.comp m) k (funext fun h => ?_)
  simpa [lmarginal_singleton, n] using ((measurePreserving_mul_right volume (h c)).comp (Measure.measurePreserving_inv _)).lintegral_comp
    (k.comp (measurable_update h (a := b)))

theorem preserving : MeasurePreserving fun (h : ι → Gt) b => if b ∈ F.order then (h b)⁻¹ * h (F.up b) else h b := by
  have r (b) := (F.mem_order (b := b)).1
  have s := F.pairwise_order
  generalize F.order = l at *
  induction s with
  | nil => exact .id _
  | @cons b l k _ i =>
    obtain ⟨n, r⟩ := List.forall_mem_cons.1 r
    convert (i r).comp (preserving_update (F.up_ne n)) using 3 with h c
    by_cases m : c ∈ l
    · simp [m, k c m]
    · by_cases e : c = b <;> simp_all

def thick (ψ : ι → Gt → ℝ) (h : ι → Gt) (b : ι) : ℝ := if b = F.root then 0 else ψ b ((h b)⁻¹ * h (F.up b))

theorem integral_thick (y : MeasurableSet Y) (m : ∀ b ≠ F.root, Measurable (ψ b)) :
    ∫ h : ι → Gt, Y.indicator 1 (h F.root) * ∏ b ∈ F.edges, F.thick ψ h b = volume.real Y * ∏ b ∈ F.edges, ∫ u, ψ b u := by
  let φ := update ψ F.root (Y.indicator 1)
  have k : ∀ b, Measurable (φ b) := (forall_update_iff ψ fun _ => Measurable).2 ⟨measurable_const.indicator y, m⟩
  have := integral_fintype_prod_volume_eq_prod φ
  rw [← F.preserving.map_eq, integral_map F.preserving.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))] at this
  simp only [← mul_prod_erase _ _ (mem_univ F.root)] at this
  convert this using 2
  · ext h; exact congrArg₂ _ (by simp [φ]) (prod_congr rfl (by simp +contextual [thick, φ]))
  · simp [φ, y]
  · exact prod_congr rfl (by simp +contextual [φ])

theorem Bears.exists_charts {F : Rooted ι} (h : F.Bears ψ p) {W : Set (ι → G)} (o : IsOpen W) (w : W.Nonempty) (d : IsDomain Y) :
    ∃ (κ : Type) (_ : Fintype κ) (δ : κ → ι → Dˣ) (Z : κ → Set (ι → G)) (x : κ → ι → ℝ),
      Charts W {g | g F.root ∈ Y ∧ ∀ b ≠ F.root, 0 < F.thick ψ g b} δ Z ∧ (∀ k, ∀ g ∈ Z k, F.thick ψ (onChart (δ k) g) = x k) ∧
        ∑ k, volume.real (Z k) * ∏ b ∈ F.edges, x k b ^ 2 / 2 =
          2 * (haarRatio / 2) ^ Fintype.card ι * vertexVolume * ∏ b ∈ F.edges, ∫ u, ψ b u ^ 2 := by
  let S := {g : ι → Gt | g F.root ∈ Y ∧ ∀ b ≠ F.root, 0 < F.thick ψ g b}
  have m : Measurable (F.thick ψ) := .of_eval fun b => by
    unfold thick; split_ifs with n; exacts [measurable_const, (h b n).1.measurable.comp (by fun_prop)]
  have s : MeasurableSet S := measurableSet_setOfPred.2 ((d.measurable.mem.comp (measurable_pi_apply _)).and
    (.forall fun b => .imp measurable_const (measurable_const.lt m.eval)))
  have c (b) : ∃ C, IsCompact C ∧ ∀ g ∈ S, g b ∈ C := by
    induction b using F.induction with
    | root => exact ⟨_, d.bounded, fun g m => subset_closure m.1⟩
    | step b n i =>
      obtain ⟨C, c, i⟩ := i
      exact ⟨_, c.mul (h b n).1.compact.inv, fun g m => ⟨_, i g m, ((g b)⁻¹ * g (F.up b))⁻¹,
        Set.inv_mem_inv.2 (subset_tsupport _ (by simpa [thick, n] using (m.2 b n).ne')), by simp⟩⟩
  choose C c l using c
  have f (b) : (Set.range (F.thick ψ · b)).Finite := by
    unfold thick; split_ifs with n; exacts [Set.finite_range_const, (h b n).1.finite.subset (Set.range_comp_subset_range ..)]
  obtain ⟨κ, _, δ, Z, x, c, v, i⟩ := Lam.exists_charts o w s ((isCompact_univ_pi c).closure_of_subset fun g m b _ => l b g m)
    (f := F.thick ψ) ((Set.Finite.pi f).subset (Set.image_subset_iff.2 fun _ _ _ _ => ⟨_, rfl⟩)) fun x => m (.singleton x)
  refine ⟨κ, ‹_›, δ, Z, x, c, v, ?_⟩
  rw [i fun x => ∏ b ∈ F.edges, x b ^ 2 / 2, ← integral_indicator s, (integral_congr_ae (.of_forall fun g => ?_)).trans
    (F.integral_thick d.measurable fun b n => ((h b n).1.measurable.pow_const 2).div_const 2)]
  · simp only [d.volume_eq, integral_div, prod_div_distrib, prod_const, ← card_univ, ← card_erase_add_one (mem_univ F.root), div_pow, edges]
    field_simp; ring
  by_cases n : g ∈ S
  · simp only [Set.indicator_of_mem n, Set.indicator_of_mem n.1, Pi.one_apply, one_mul]
    exact prod_congr rfl (by simp +contextual [thick])
  by_cases f : g F.root ∈ Y
  · obtain ⟨b, m, z⟩ : ∃ b ≠ F.root, F.thick ψ g b ≤ 0 := by simpa [S, f] using n
    rw [thick, ite_eq_right m] at z
    exact (Set.indicator_of_notMem n _).trans (mul_eq_zero_of_right _ (prod_eq_zero (i := b) (by simpa)
      (by simp [thick, z.antisymm ((h b m).1.nonneg _)]))).symm
  · simp [n, f]

end SteinbergRankThree.Lam.Rooted
