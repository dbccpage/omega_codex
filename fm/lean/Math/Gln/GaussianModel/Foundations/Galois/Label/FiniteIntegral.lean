import Gln.GaussianModel.Foundations.Galois.Label.Basic

noncomputable section
namespace GaussianFoundations.Galois.Label
open Lin.Sub MeasureTheory Filter Topology Set
variable {L L' : Lin} {ι κ : Type} [Finite ι] [Finite κ] {T β : Type*} [MeasurableSpace T]

theorem integral_comp_simple (μ : Measure T) [IsFiniteMeasure μ] (f : SimpleFunc T β) (r : β → ℝ) :
    ∫ t, r (f t) ∂μ = ∑ b ∈ f.range, r b * μ.real (f ⁻¹' {b}) := by
  classical
  have e t : r (f t) = ∑ b ∈ f.range, (f ⁻¹' {b}).indicator (fun _ => r b) t := by simp [indicator_apply]
  simp_rw [e]
  rw [integral_finsetSum _ fun b _ => (integrable_const _).indicator (f.measurableSet_fiber b)]
  simp [integral_indicator_const _ (f.measurableSet_fiber _), mul_comm]

section
variable [Ranked L] [Ranked L'] (u : Label L T) (f : SimpleFunc T β) {A B : SimpleFunc T (L.Sub ι)} {X : L.Sub ι}

theorem sum_le_iff : u.sum A ≤ X ↔ ∀ t, A t ⊓ (u (A ⁻¹' {A t})).pow ι ≤ X := by simp [sum]

theorem le_sum (t : T) {V : Set T} (h : ∀ s ∈ V, A s = A t) : A t ⊓ (u V).pow ι ≤ u.sum A :=
  (inf_le_inf_left _ (pow_mono (u.mono (A.measurableSet_fiber _) h))).trans (u.sum_le_iff.1 le_rfl t)

theorem inf_preimage (c : u.Inv X) (s : Finset β) : X ⊓ (u (f ⁻¹' s)).pow ι = s.sup fun b => X ⊓ (u (f ⁻¹' {b})).pow ι := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons b s n e =>
    rw [Finset.sup_cons, ← e, Finset.coe_cons, insert_eq, preimage_union]
    exact (c _ (f.measurableSet_fiber b)).inf_union (f.measurableSet_fiber b) (f.measurableSet_preimage _) (.preimage _ (by simpa))

theorem sum_map (B : β → L.Sub ι) (c : ∀ t, u.Inv (B (f t))) : u.sum (f.map B) = f.range.sup fun b => B b ⊓ (u (f ⁻¹' {b})).pow ι := by
  refine le_antisymm (u.sum_le_iff.2 fun t => ?_) (Finset.sup_le (SimpleFunc.forall_mem_range.2 fun t => ?_))
  · rw [SimpleFunc.map_preimage_singleton, SimpleFunc.map_apply, u.inf_preimage f (c t), Finset.sup_le_iff]
    intro b h; simp only [Finset.mem_filter] at h
    exact Finset.le_sup_of_le h.1 (by rw [h.2])
  · exact u.le_sum (A := f.map B) t fun s h => congrArg B h

theorem rk_sup_parts (B : β → L.Sub ι) (s : Finset β) :
    rk (s.sup fun b => B b ⊓ (u (f ⁻¹' {b})).pow ι) = ∑ b ∈ s, rk (B b ⊓ (u (f ⁻¹' {b})).pow ι) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons b s n e =>
    rw [Finset.sup_cons, Finset.sum_cons, ← e, ← rk_sup_add_inf, left_eq_add, rk_eq_zero, ← disjoint_iff]
    exact (u.isCompl_pow (f.measurableSet_fiber b)).disjoint.mono inf_le_right
      (Finset.sup_le fun a h => inf_le_right.trans (pow_mono (u.mono (f.measurableSet_fiber b).compl (by grind))))

theorem sum_sup (a : ∀ t, u.Inv (A t)) (b : ∀ t, u.Inv (B t)) : u.sum (A ⊔ B) = u.sum A ⊔ u.sum B := by
  rw [show u.sum A = _ from u.sum_map (A.pair B) Prod.fst a, show u.sum B = _ from u.sum_map (A.pair B) Prod.snd b,
    show u.sum (A ⊔ B) = _ from u.sum_map (A.pair B) (fun p => p.1 ⊔ p.2) fun t => u.Inv.sup (a t) (b t), ← Finset.sup_sup]
  have h := (A.pair B).measurableSet_fiber
  exact Finset.sup_congr rfl (SimpleFunc.forall_mem_range.2 fun t => (a t _ (h _)).sup_inf (h _) (b t _ (h _)))

theorem sum_inf (a : ∀ t, u.Inv (A t)) (b : ∀ t, u.Inv (B t)) : u.sum (A ⊓ B) = u.sum A ⊓ u.sum B := by
  have c t : u.Inv ((A ⊓ B) t) := u.Inv.inf (a t) (b t)
  refine eq_of_le_of_rk_le (le_inf ?_ ?_) (Eq.le ?_)
  · rw [← sup_eq_right, ← u.sum_sup c a, sup_eq_right.2 inf_le_left]
  · rw [← sup_eq_right, ← u.sum_sup c b, sup_eq_right.2 inf_le_right]
  rw [← add_right_inj (rk (u.sum A ⊔ u.sum B)), rk_sup_add_inf, ← u.sum_sup a b,
    show u.sum A = _ from u.sum_map (A.pair B) Prod.fst a, show u.sum B = _ from u.sum_map (A.pair B) Prod.snd b,
    show u.sum (A ⊔ B) = _ from u.sum_map (A.pair B) (fun p => p.1 ⊔ p.2) fun t => u.Inv.sup (a t) (b t),
    show u.sum (A ⊓ B) = _ from u.sum_map (A.pair B) (fun p => p.1 ⊓ p.2) c]
  simp only [rk_sup_parts, ← Finset.sum_add_distrib]
  have h := (A.pair B).measurableSet_fiber
  refine Finset.sum_congr rfl (SimpleFunc.forall_mem_range.2 fun t => ?_)
  rw [SimpleFunc.pair_apply, (a t _ (h _)).sup_inf (h _) (b t _ (h _)), inf_inf_distrib_right, rk_sup_add_inf]

@[simp] theorem sum_const (X : L.Sub ι) : u.sum (.const T X) = X := by
  have := u.nonempty
  simp [sum, preimage]

theorem sum_piecewise {V : Set T} (h : MeasurableSet V) (X : L.Sub ι) :
    u.sum (.piecewise V h (.const T X) (.const T ⊥)) = X ⊓ (u V).pow ι := by
  refine le_antisymm (u.sum_le_iff.2 fun t => ?_) ?_
  · by_cases e : X = ⊥; · simp [e]
    by_cases k : t ∈ V; swap; · simp [k]
    exact inf_le_inf (by simp [k]) (pow_mono (u.mono h fun s => by by_cases k' : s ∈ V <;> simp [k, k', Ne.symm e]))
  · obtain rfl | ⟨t, k⟩ := V.eq_empty_or_nonempty; · simp
    exact le_trans (by simp [k]) (u.le_sum t (V := V) fun s k' => by simp [k, k'])

theorem In.sum {P : Class L} {u : Label L T} (h : u.In P) (a : ∀ t, P (A t)) : P (u.sum A) :=
  P.finsetSup (SimpleFunc.forall_mem_range.2 fun t => P.inf (a t) (P.pow (h _)))

theorem map_sum (φ : Emb L L') (a : ∀ t, u.Inv (A t)) : φ (u.sum A) = (u.image φ).sum (A.map (φ ·)) := by
  rw [sum_map _ _ _ (by simpa)]; simp [sum]

end

variable [Tensor L] (u : Label L T) {A B : SimpleFunc T (L.Sub ι)}

theorem rk_sum (a : ∀ t V, Indep (A t) (u V)) : rk (u.sum A) = ∫ t, rk (A t) ∂u.law := by
  rw [integral_comp_simple, sum, rk_sup_parts]
  exact Finset.sum_congr rfl (SimpleFunc.forall_mem_range.2 fun t => by rw [rk_inf_pow (a ..), u.rk_eq (A.measurableSet_fiber _)])

theorem dist_sum (a : ∀ t V, Indep (A t) (u V)) (b : ∀ t V, Indep (B t) (u V)) : dist (u.sum A) (u.sum B) = ∫ t, dist (A t) (B t) ∂u.law := by
  have a' t := inv_of_indep (a t); have b' t := inv_of_indep (b t)
  simp_rw [dist_eq_rk]
  rw [← u.sum_sup a' b', ← u.sum_inf a' b', u.rk_sum (A := A ⊔ B) fun t V => (a t V).sup_left (b t V),
    u.rk_sum (A := A ⊓ B) fun t V => (a t V).inf_left (b t V)]
  exact (integral_sub ((A ⊔ B).map rk).integrable_of_isFiniteMeasure ((A ⊓ B).map rk).integrable_of_isFiniteMeasure).symm

theorem sum_mat (a : ∀ t V, Indep (A t) (u V)) (f : Mat ι κ) : u.sum (A.map (Lin.Sub.map f)) = (u.sum A).map f := by
  rw [u.sum_map _ _ fun t => u.Inv.map (inv_of_indep (a t)), sum, Lin.Sub.map_finsetSup]
  exact Finset.sup_congr rfl (SimpleFunc.forall_mem_range.2 fun t => (map_inf_pow (a ..) f).symm)

end GaussianFoundations.Galois.Label
