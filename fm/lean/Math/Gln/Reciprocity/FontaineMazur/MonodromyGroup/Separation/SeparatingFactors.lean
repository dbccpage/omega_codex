import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Separation.LargeDeviations

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace Separation

open Bundle

variable {Λ : DepthSpace} {G : Ground Λ} {δ : Λ} (h : 0 < δ) {ι γ κ : Type*} [Countable ι]

theorem relVal_le_of_one_factor {s : Set ι} {N Q T T' : G.Sub} (hN : G.IsSupportedOnFactors s N) (hQ : G.IsSupportedOnFactors s Q) (hT : G.IsSupportedOnFactors sᶜ T)
    (hT' : G.IsSupportedOnFactors sᶜ T') {Z : G.Red h} (inN : Z ≤ G.reduce h N) (inT : Z ≤ G.reduce h (Q ⊔ T))
    (inT' : Z ≤ G.reduce h (Q ⊔ T')) : relVal Z (G.reduce h Q) ≤ val N * meetDim h T T' := by
  have dist := (G.split s).distributes_reduce h (G.reduce h T) (G.reduce h T') Q
  have rel := (G.split s).relVal_reduce_inf_redRight h (G.reduce h T ⊓ G.reduce h T') ⊥ (le_sup_right : Q ≤ N ⊔ Q)
  rw [InfHomClass.map_inf, BotHomClass.map_bot, sup_bot_eq, relVal_of_ge bot_le, Red.val_bot, sub_zero, (hN.sup hQ).left] at rel
  rw [← Tensor.reduce_right, ← Tensor.reduce_right, hT.right, hT'.right, hQ.left] at dist rel
  rw [reduce_sup h (hQ.contact_eq_zero hT h.le)] at inT
  rw [reduce_sup h (hQ.contact_eq_zero hT' h.le)] at inT'
  have le : Z ≤ G.reduce h (N ⊔ Q) ⊓ (G.reduce h T ⊓ G.reduce h T') ⊔ G.reduce h Q := by
    rw [inf_sup_assoc_of_le _ (reduce_mono h le_sup_right), sup_comm _ (G.reduce h Q), dist.sup_inf]
    exact le_inf (inN.trans (reduce_mono h le_sup_left)) (le_inf inT inT')
  refine (relVal_mono le le_rfl).trans ?_
  rw [relVal_sup_eq_of_le le_rfl, rel]
  exact mul_le_mul_of_nonneg_right (by linarith [CompleteMetricLattice.val_sup_le N Q]) (meetDim_nonneg h T T')

theorem relVal_le_of_row {c : γ → ι} (inj : c.Injective) {T T' : γ → G.Sub} (hT : ∀ j, G.IsSupportedOnFactors {c j} (T j))
    (hT' : ∀ j, G.IsSupportedOnFactors {c j} (T' j)) {Q : G.Sub} (hQ : ∀ j, G.IsSupportedOnFactors {c j}ᶜ Q) {b : ℝ} (J : Finset γ) {Z : G.Red h}
    (inN : ∀ j ∈ J, ∃ N, G.IsSupportedOnFactors {c j}ᶜ N ∧ val N * meetDim h (T j) (T' j) ≤ b ∧ Z ≤ G.reduce h N)
    (inT : ∀ j ∈ J, Z ≤ G.reduce h (Q ⊔ T j)) (inT' : Z ≤ G.reduce h (Q ⊔ J.sup T')) :
    relVal Z (G.reduce h Q) ≤ J.card * b := by
  induction J using Finset.cons_induction generalizing Z with
  | empty => simpa [relVal_nonpos_iff] using inT'
  | cons j J out ih =>
    rw [Finset.forall_mem_cons] at inN inT
    obtain ⟨N, hN, small, le⟩ := inN.1
    have on : G.IsSupportedOnFactors {c j}ᶜ (Q ⊔ J.sup T') := (hQ j).sup (.finsetSup fun k hk => (hT' k).mono
      (singleton_subset_iff.2 fun e => out (inj e ▸ hk)))
    have one := relVal_le_of_one_factor h hN on (T := T j) (T' := T' j) (by simpa using hT j) (by simpa using hT' j) le
      (inT.1.trans (reduce_mono h (sup_le_sup_right le_sup_left _)))
      (by rwa [Finset.sup_cons, sup_comm (T' j), ← sup_assoc] at inT')
    have rest := ih (Z := G.reduce h (Q ⊔ J.sup T') ⊓ Z)
      (fun k hk => (inN.2 k hk).imp fun _ x => ⟨x.1, x.2.1, inf_le_of_right_le x.2.2⟩)
      (fun k hk => inf_le_of_right_le (inT.2 k hk)) inf_le_left
    have := relVal_triangle Z (G.reduce h (Q ⊔ J.sup T') ⊓ Z) (G.reduce h Q)
    rw [relVal_inf_eq_of_le le_rfl] at this
    rw [Finset.card_cons]; push_cast; linarith

theorem val_le_of_rows (c : γ × γ ↪ ι) {T T' : γ → γ → G.Sub} (hT : ∀ i j, G.IsSupportedOnFactors {c (i, j)} (T i j))
    (hT' : ∀ i j, G.IsSupportedOnFactors {c (i, j)} (T' i j)) {b : ℝ} (I J : Finset γ) {Z : G.Red h}
    (inN : ∀ i ∈ I, ∀ j ∈ J, ∃ N, G.IsSupportedOnFactors {c (i, j)}ᶜ N ∧ val N * meetDim h (T i j) (T' i j) ≤ b ∧ Z ≤ G.reduce h N)
    (inT : Z ≤ G.reduce h (I.sup fun i => J.inf (T i))) (inT' : ∀ i ∈ I, Z ≤ G.reduce h (J.sup (T' i))) :
    val Z ≤ I.card * (J.card * b) := by
  induction I using Finset.cons_induction generalizing Z with
  | empty => simpa using val_mono inT
  | cons i I out ih =>
    rw [Finset.forall_mem_cons] at inN inT'
    rw [Finset.sup_cons, sup_comm] at inT
    have one := relVal_le_of_row h (c := fun j => c (i, j)) (fun _ _ e => by simpa using e) (hT i) (hT' i)
      (Q := I.sup fun i => J.inf (T i))
      (fun j => .finsetSup fun k hk => .finsetInf fun l _ => (hT k l).mono
        (singleton_subset_iff.2 fun e => out ((Prod.mk.inj (c.injective e)).1 ▸ hk))) J inN.1
      (fun j hj => inT.trans (reduce_mono h (sup_le_sup_left (Finset.inf_le hj) _)))
      (inT'.1.trans (reduce_mono h le_sup_right))
    have rest := ih (Z := Z ⊓ G.reduce h (I.sup fun i => J.inf (T i)))
      (fun k hk j hj => (inN.2 k hk j hj).imp fun _ x => ⟨x.1, x.2.1, inf_le_of_left_le x.2.2⟩) inf_le_right
      fun k hk => inf_le_of_left_le (inT'.2 k hk)
    rw [relVal] at one
    rw [Finset.card_cons]; push_cast; linarith

theorem val_finsetSup_le_sum {E : Bundle Λ} (s : Finset κ) (S : κ → E.Sub) : val (s.sup S) ≤ ∑ x ∈ s, val (S x) := by
  simpa [relVal_of_ge bot_le] using relVal_finset_sup_le_sum s S ⊥

variable [Fintype ι]

def product (Y : ι → G.Sub) : G.Sub := Finset.univ.inf fun k => (G.copy k).sub (Y k)

theorem val_product (Y : ι → G.Sub) : val (product Y) = ∏ k, val (Y k) := G.val_inf_copy ..

theorem exists_other_factors (Y : ι → G.Sub) (k : ι) : ∃ N, G.IsSupportedOnFactors {k}ᶜ N ∧ product Y = (G.copy k).sub (Y k) ⊓ N ∧
    val (Y k) * val N = val (product Y) := by
  classical
  have on : G.IsSupportedOnFactors {k}ᶜ ((Finset.univ.erase k).inf fun k => (G.copy k).sub (Y k)) :=
    .finsetInf fun j hj => G.on_copy (by simpa using hj) _
  have e : product Y = (G.copy k).sub (Y k) ⊓ (Finset.univ.erase k).inf fun k => (G.copy k).sub (Y k) := by
    rw [← Finset.inf_insert (f := fun k => (G.copy k).sub (Y k)), Finset.insert_erase (Finset.mem_univ k), product]
  exact ⟨_, on, e, by rw [e, (G.on_copy_self _).val_inf on, Embedding.val_sub]⟩

theorem relVal_product_le {Y : ι → G.Sub} {k : ι} {T : G.Sub} {τ : ℝ} (le : relVal (Y k) T ≤ τ * val (Y k)) :
    relVal (product Y) ((G.copy k).sub T) ≤ τ * val (product Y) := by
  obtain ⟨N, on, e, v⟩ := exists_other_factors Y k
  have := (G.on_copy_self (i := k) (Y k)).relVal_inf_sup (G.on_copy_self T) on Ground.on_bot
  rw [sup_bot_eq, ← e, Embedding.relVal_sub, relVal_of_ge bot_le, CompleteMetricLattice.val_bot, sub_zero] at this
  rw [this, ← v, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right le (CompleteMetricLattice.val_nonneg N)

theorem meetDim_sums_le (c : γ × γ ↪ ι) (T T' : γ → γ → G.Sub) (I J : Finset γ) (s s' : Finset κ) (Y Y' : κ → ι → G.Sub)
    {τ : ℝ} (small : ∀ x ∈ s', ∀ i ∈ I, ∀ j ∈ J, meetDim h (T i j) (T' i j) ≤ τ * val (Y' x (c (i, j))))
    (row : ∀ x ∈ s, ∃ i ∈ I, ∀ j ∈ J, relVal (Y x (c (i, j))) (T i j) ≤ τ * val (Y x (c (i, j))))
    (column : ∀ x ∈ s', ∃ j ∈ J, ∀ i ∈ I, relVal (Y' x (c (i, j))) (T' i j) ≤ τ * val (Y' x (c (i, j)))) :
    meetDim h (s.sup fun x => product (Y x)) (s'.sup fun x => product (Y' x)) ≤
      J.card * τ * ∑ x ∈ s, val (product (Y x)) + I.card * (J.card + 1) * τ * ∑ x ∈ s', val (product (Y' x)) := by
  set X := s.sup fun x => product (Y x)
  set X' := s'.sup fun x => product (Y' x)
  set A := I.sup fun i => J.inf fun j => (G.copy (c (i, j))).sub (T i j)
  set B := I.inf fun i => J.sup fun j => (G.copy (c (i, j))).sub (T' i j)
  have first : relVal X A ≤ J.card * τ * ∑ x ∈ s, val (product (Y x)) := by
    rw [Finset.mul_sum]
    refine (relVal_finset_sup_le_sum ..).trans (Finset.sum_le_sum fun x hx => ?_)
    obtain ⟨i, hi, le⟩ := row x hx
    refine (relVal_mono le_rfl (Finset.le_sup hi)).trans ((relVal_finset_inf_le_sum ..).trans ?_)
    exact (Finset.sum_le_sum fun j hj => relVal_product_le (le j hj)).trans_eq (by simp [mul_assoc])
  have second : relVal X' (B ⊓ X') ≤ I.card * τ * ∑ x ∈ s', val (product (Y' x)) := by
    rw [Finset.mul_sum, relVal_inf_eq_of_le le_rfl]
    refine (relVal_finset_sup_le_sum ..).trans (Finset.sum_le_sum fun x hx => ?_)
    obtain ⟨j, hj, le⟩ := column x hx
    refine (relVal_finset_inf_le_sum ..).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => τ * val (product (Y' x))) fun i hi => ?_).trans_eq (by simp [mul_assoc])
    exact (relVal_mono le_rfl (Finset.le_sup (f := fun j => (G.copy (c (i, j))).sub (T' i j)) hj)).trans
      (relVal_product_le (le i hi))
  have main : meetDim h A (B ⊓ X') ≤ I.card * (J.card * (τ * ∑ x ∈ s', val (product (Y' x)))) := by
    refine val_le_of_rows h c (T := fun i j => (G.copy (c (i, j))).sub (T i j)) (T' := fun i j => (G.copy (c (i, j))).sub (T' i j))
      (fun _ _ => G.on_copy_self _) (fun _ _ => G.on_copy_self _) I J (fun i hi j hj => ?_) inf_le_left
      fun i hi => inf_le_of_right_le (reduce_mono h (inf_le_of_left_le (Finset.inf_le hi)))
    choose N on e v using fun x => exists_other_factors (Y' x) (c (i, j))
    refine ⟨s'.sup N, .finsetSup fun x _ => on x, ?_,
      inf_le_of_right_le (reduce_mono h (inf_le_of_right_le (Finset.sup_mono_fun fun x _ => (e x).trans_le inf_le_right)))⟩
    refine (mul_le_mul_of_nonneg_right (val_finsetSup_le_sum ..) (meetDim_nonneg ..)).trans ?_
    rw [meetDim_sub, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [← v, ← mul_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_right (small x hx i hi j hj) (CompleteMetricLattice.val_nonneg _)
  linarith [meetDim_le_add h X X' A (B ⊓ X')]

variable (G ι) in
theorem exists_regroup : ∃ e : Embedding G.toBundle G.toBundle, ∀ (U : G.Sub) (Y : ι → G.Sub),
    e.sub (G.tensor.left U ⊓ G.tensor.right (product Y)) = product fun k : Option ι => k.elim U Y := by
  obtain ⟨f, hf, -⟩ := IndexRelabelling.exists_glue (α := Option ι × ℕ)
    (a := fun x => x.1.elim (2 * x.2) fun k => 2 * IndexRelabelling.factor k x.2 + 1) (b := fun x => IndexRelabelling.factor x.1 x.2)
    (by rintro ⟨_ | i, m⟩ ⟨_ | j, n⟩ e <;> simp at e ⊢ <;> first | exact e | omega)
    (fun _ _ e => Prod.ext_iff.2 (by simpa using e)) (IndexRelabelling.spare (Option ι) true) (by simp)
  refine ⟨G.rename f, fun U Y => ?_⟩
  simp only [product, Finset.inf_univ_eq_iInf, iInf_option, InfHomClass.map_inf, G.left_eq, G.right_eq, Embedding.sub_iInf,
    Ground.copy, G.rename_rename_sub, Option.elim]
  congr 1
  · congr 3; ext n; exact hf (none, n)
  · refine iInf_congr fun k => ?_
    congr 3; ext n; exact hf (some k, n)

end Separation

end FontaineMazurTheory.Monodromy
