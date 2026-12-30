import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Proportion

namespace RankTwoForms.Weight
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls Finset

variable {K K' : Lin} [Ranked K] [Ranked K'] {P Q ι : Type} [Finite ι] (w : Weight P) {N N' J X : K.Sub ι} {A A' : P → K.Sub ι} {Λ Λ' c t ε : ℝ}

theorem hull_le (Λ : ℝ) (N : K.Sub ι) (A : P → K.Sub ι) (J) : w.hull Λ N A ≤ exc N J + Λ * w.share A J := by
  obtain ⟨C, h⟩ : Bdd fun J => exc N J + Λ * w.share A J := by fun_prop
  exact ciInf_le (f := fun J => exc N J + Λ * w.share A J) ⟨-C, Set.forall_mem_range.2 fun J => (_root_.abs_le.1 (h J)).1⟩ J

theorem le_hull (h : ∀ J, c ≤ exc N J + Λ * w.share A J) : c ≤ w.hull Λ N A := le_ciInf h

theorem le_hull_of_le (h : ∀ J ≤ N, c ≤ exc N J + Λ * w.share A J) (l : 0 ≤ Λ := by positivity) : c ≤ w.hull Λ N A :=
  w.le_hull fun J => (h (N ⊓ J) inf_le_left).trans (by rw [excess_self_inf₃]; gcongr; exact inf_le_right)

theorem le_hull_iff (l : 0 ≤ Λ := by positivity) : c ≤ w.hull Λ N A ↔ ∀ J ≤ N, c ≤ exc N J + Λ * w.share A J :=
  ⟨fun h J _ => h.trans (w.hull_le Λ N A J), fun h => w.le_hull_of_le h⟩

theorem exists_lt_of_hull_lt (h : w.hull Λ N A < c) (l : 0 ≤ Λ := by positivity) : ∃ J ≤ N, exc N J + Λ * w.share A J < c := by
  contrapose! h; exact w.le_hull_of_le h

theorem hull_le_hull_add {w' : Weight Q} {B : Q → K.Sub ι} (h : ∀ J ≤ N, Λ * w.share A J ≤ Λ' * w'.share B J + ε) (l : 0 ≤ Λ' := by positivity) :
    w.hull Λ N A ≤ w'.hull Λ' N B + ε := sub_le_iff_le_add.1 <| w'.le_hull_of_le fun J i => by linarith [w.hull_le Λ N A J, h J i]

theorem hull_le_hull {w' : Weight Q} {B : Q → K.Sub ι} (h : ∀ J ≤ N, Λ * w.share A J ≤ Λ' * w'.share B J) (l : 0 ≤ Λ' := by positivity) :
    w.hull Λ N A ≤ w'.hull Λ' N B := by simpa using w.hull_le_hull_add (ε := 0) (by simpa using h) l

@[simp] theorem hull_nonneg (N : K.Sub ι) (A : P → K.Sub ι) (l : 0 ≤ Λ := by positivity) : 0 ≤ w.hull Λ N A :=
  w.le_hull fun _ => add_nonneg (exc_nonneg ..) (mul_nonneg l (w.share_nonneg ..))

theorem hull_le_rk (Λ : ℝ) (N : K.Sub ι) (A : P → K.Sub ι) : w.hull Λ N A ≤ rk N := by simpa using w.hull_le Λ N A ⊥

theorem hull_le_mul (Λ : ℝ) (N : K.Sub ι) (A : P → K.Sub ι) : w.hull Λ N A ≤ Λ * w.share A N := by simpa using w.hull_le Λ N A N

@[simp] theorem deficit_nonneg (Λ : ℝ) (N : K.Sub ι) (A : P → K.Sub ι) : 0 ≤ w.deficit Λ N A := sub_nonneg.2 (w.hull_le_mul ..)

theorem deficit_le_mul (N : K.Sub ι) (A : P → K.Sub ι) (l : 0 ≤ Λ := by positivity) : w.deficit Λ N A ≤ Λ * w.share A N := sub_le_self _ (w.hull_nonneg N A)

@[fun_prop] theorem _root_.RankTwoForms.Bdd.hull {T : Type*} (Λ : ℝ) (N : T → K.Sub ι) (A : T → P → K.Sub ι) : Bdd fun t => w.hull Λ (N t) (A t) := by
  obtain ⟨C, h⟩ : Bdd fun p : T × K.Sub ι => exc (N p.1) p.2 + Λ * w.share (A p.1) p.2 := by fun_prop
  exact .of_mem fun t => ⟨w.le_hull fun J => (_root_.abs_le.1 (h (t, J))).1, (w.hull_le_rk ..).trans (rk_mono le_top)⟩

theorem hull_of_le_one (N : K.Sub ι) (A : P → K.Sub ι) (o : Λ * w.mass ≤ 1) (l : 0 ≤ Λ := by positivity) : w.hull Λ N A = Λ * w.share A N :=
  (w.hull_le_mul ..).antisymm <| w.le_hull fun J => by nlinarith [w.share_le_add_mass_mul_excess A N J, exc_nonneg N J]

@[simp] theorem hull_zero (N : K.Sub ι) (A : P → K.Sub ι) : w.hull 0 N A = 0 := by simpa using w.hull_of_le_one (Λ := 0) N A (by simp)

@[simp] theorem hull_one [w.IsMean] (N : K.Sub ι) (A : P → K.Sub ι) : w.hull 1 N A = w.share A N := by simpa using w.hull_of_le_one (Λ := 1) N A (by simp)

theorem hull_eq_zero (h : w.share A N = 0) (l : 0 ≤ Λ := by positivity) : w.hull Λ N A = 0 := ((w.hull_le_mul ..).trans (by simp [h])).antisymm (w.hull_nonneg N A)

@[simp] theorem hull_bot (A : P → K.Sub ι) (l : 0 ≤ Λ := by positivity) : w.hull Λ ⊥ A = 0 := w.hull_eq_zero (by simp)

@[simp] theorem hull_const (N X : K.Sub ι) (l : 0 ≤ Λ := by positivity) : w.hull Λ N (fun _ => X) = min 1 (Λ * w.mass) * exc N X := by
  refine le_antisymm ?_ (w.le_hull fun J => ?_)
  · rw [min_mul_of_nonneg _ _ (exc_nonneg ..)]
    exact le_min ((w.hull_le _ _ _ X).trans (by simp)) ((w.hull_le_mul ..).trans (by simp [mul_assoc]))
  have := w.mass_nonneg
  grw [excess_triangle₄ N J X, mul_add, share_const, ← mul_assoc]
  exact add_le_add (mul_le_of_le_one_left (exc_nonneg ..) (min_le_left ..)) (mul_le_mul_of_nonneg_right (min_le_right ..) (exc_nonneg ..))

@[gcongr] theorem hull_mono (p : Λ ≤ Λ') (n : N ≤ N') (a : ∀ z, A' z ≤ A z) (l : 0 ≤ Λ' := by positivity) : w.hull Λ N A ≤ w.hull Λ' N' A' :=
  w.le_hull fun J => (w.hull_le _ _ _ J).trans (add_le_add (excess_mono₃ n le_rfl) (mul_le_mul p (w.share_mono a le_rfl) (w.share_nonneg ..) l))

@[gcongr] theorem hull_mono_left (A : P → K.Sub ι) (p : Λ ≤ Λ') (n : N ≤ N') : w.hull Λ N A ≤ w.hull Λ' N' A :=
  w.le_hull fun J => (w.hull_le _ _ _ J).trans (add_le_add (excess_mono₃ n le_rfl) (mul_le_mul_of_nonneg_right p (w.share_nonneg ..)))

@[simp] theorem hull_map (e : P → Q) (Λ : ℝ) (N) (A : Q → K.Sub ι) : (w.map e).hull Λ N A = w.hull Λ N fun z => A (e z) := rfl

theorem hull_spec_le (x : Spec K K') (N : K.Sub ι) (A : P → K.Sub ι) (l : 0 ≤ Λ := by positivity) : w.hull Λ (x N) (fun z => x (A z)) ≤ w.hull Λ N A :=
  w.le_hull fun J => by grw [w.hull_le _ _ _ (x J), x.excess_spec_le, share_spec_le]

@[simp] theorem hull_perm {K : Lin} [Sited K] (g) (Λ : ℝ) (N : K.Sub ι) (A : P → K.Sub ι) : w.hull Λ (perm g N) (fun z => perm g (A z)) = w.hull Λ N A :=
  (Function.Surjective.iInf_congr (fun J => perm g J) (fun J => ⟨perm g⁻¹ J, by simp⟩) (by simp)).symm

theorem sum_mul_hull_le {α : Type*} {s : Finset α} {p L : α → ℝ} (p0 : ∀ a ∈ s, 0 ≤ p a) (p1 : ∑ a ∈ s, p a ≤ 1) (h : ∑ a ∈ s, p a * L a ≤ Λ) :
    ∑ a ∈ s, p a * w.hull (L a) N A ≤ w.hull Λ N A := w.le_hull fun J => by
  refine (sum_le_sum fun a i => mul_le_mul_of_nonneg_left (w.hull_le _ _ _ J) (p0 a i)).trans ?_
  simp only [mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul]
  exact add_le_add (mul_le_of_le_one_left (exc_nonneg ..) p1) (mul_le_mul_of_nonneg_right h (w.share_nonneg ..))

theorem concaveOn_hull (N : K.Sub ι) (A : P → K.Sub ι) : ConcaveOn ℝ Set.univ (w.hull · N A) := ⟨convex_univ, fun x _ y _ a b r s e => by
  simpa using w.sum_mul_hull_le (N := N) (A := A) (s := univ) (p := ![a, b]) (L := ![x, y]) (by simp [r, s]) (by simp [e]) le_rfl⟩

theorem mul_hull_le (Λ : ℝ) (N : K.Sub ι) (A : P → K.Sub ι) (t1 : t ≤ 1) (t0 : 0 ≤ t := by positivity) : t * w.hull Λ N A ≤ w.hull (t * Λ) N A := by
  simpa using w.sum_mul_hull_le (N := N) (A := A) (s := {()}) (L := fun _ => Λ) (fun _ _ => t0) (by simpa) le_rfl

theorem hull_mul_le (Λ : ℝ) (N : K.Sub ι) (A : P → K.Sub ι) (t1 : 1 ≤ t) : w.hull (t * Λ) N A ≤ t * w.hull Λ N A := by
  have p : 0 < t := by linarith
  rw [← inv_mul_le_iff₀ p]
  exact (w.mul_hull_le _ N A (inv_le_one_of_one_le₀ t1)).trans (by rw [inv_mul_cancel_left₀ p.ne'])

theorem price_hull_le_hull_add_of_le (N : K.Sub ι) (A : P → K.Sub ι) (h : Λ ≤ Λ') (l : 0 ≤ Λ := by positivity) :
    w.hull Λ' N A ≤ w.hull Λ N A + (Λ' - Λ) * w.share A N := w.hull_le_hull_add fun J i => by nlinarith [w.share_le_share A i]

theorem price_abs_hull_sub_le_share_mul (Λ Λ' : ℝ) (N : K.Sub ι) (A : P → K.Sub ι) : |w.hull Λ N A - w.hull Λ' N A| ≤ w.share A ⊤ * |Λ - Λ'| := by
  have h (Λ Λ') : w.hull Λ N A - w.hull Λ' N A ≤ w.share A ⊤ * |Λ - Λ'| := sub_le_comm.1 <| w.le_hull fun J => by
    linarith [w.hull_le Λ N A J, mul_le_mul (le_abs_self (Λ - Λ')) (w.share_le_share A (le_top (a := J))) (w.share_nonneg ..) (abs_nonneg _)]
  exact abs_sub_le_iff.2 ⟨h .., abs_sub_comm Λ Λ' ▸ h ..⟩

@[fun_prop] theorem continuous_hull (N : K.Sub ι) (A : P → K.Sub ι) : Continuous (w.hull · N A) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨_, w.share_nonneg A ⊤⟩) (w.price_abs_hull_sub_le_share_mul · · N A)).continuous

theorem hull_le_add_excess (Λ : ℝ) (N X : K.Sub ι) (A : P → K.Sub ι) : w.hull Λ N A ≤ w.hull Λ X A + exc N X :=
  sub_le_iff_le_add.1 <| w.le_hull fun J => by linarith [w.hull_le Λ N A J, excess_triangle₄ N X J]

@[simp] theorem hull_inf_kernel (N : K.Sub ι) (A : P → K.Sub ι) (l : 0 ≤ Λ := by positivity) : w.hull Λ N (fun z => N ⊓ A z) = w.hull Λ N A := by
  apply le_antisymm <;> exact w.hull_le_hull fun J i => by rw [w.share_inf_kernel i]

theorem hull_congr (e : ∀ z, N ⊓ A z = N ⊓ A' z) (l : 0 ≤ Λ := by positivity) : w.hull Λ N A = w.hull Λ N A' := by
  rw [← w.hull_inf_kernel N A, funext e, w.hull_inf_kernel N A']

theorem hull_le_add_kernel (N : K.Sub ι) (A A' : P → K.Sub ι) (l : 0 ≤ Λ := by positivity) :
    w.hull Λ N A ≤ w.hull Λ N A' + Λ * w fun z => exc (A' z) (A z) := w.hull_le_hull_add fun J _ => by grw [w.share_le_add_kernel A A', mul_add]

theorem hull_le_add_inf (N : K.Sub ι) (A A' : P → K.Sub ι) (l : 0 ≤ Λ := by positivity) :
    w.hull Λ N A ≤ w.hull Λ N A' + Λ * w fun z => exc (N ⊓ A' z) (A z) := w.hull_inf_kernel N A' l ▸ w.hull_le_add_kernel N A _

theorem abs_hull_sub_le (N N' : K.Sub ι) (A A' : P → K.Sub ι) (l : 0 ≤ Λ := by positivity) :
    |w.hull Λ N A - w.hull Λ N' A'| ≤ dist N N' + Λ * w fun z => dist (A z) (A' z) := by
  have h (N N' : K.Sub ι) (A A' : P → K.Sub ι) : w.hull Λ N A - w.hull Λ N' A' ≤ dist N N' + Λ * w fun z => dist (A z) (A' z) := by
    nlinarith [w.hull_le_add_excess Λ N N' A, w.hull_le_add_kernel N' A A' l, excess_le_dist₂ N N', w.mono fun z => dist_comm (A z) (A' z) ▸ excess_le_dist₂ (A' z) (A z)]
  exact abs_sub_le_iff.2 ⟨h .., by simpa only [dist_comm] using h N' N A' A⟩

theorem abs_hull_sub_le_inf (N : K.Sub ι) (A A' : P → K.Sub ι) (l : 0 ≤ Λ := by positivity) :
    |w.hull Λ N A - w.hull Λ N A'| ≤ Λ * w fun z => dist (N ⊓ A z) (N ⊓ A' z) := by
  simpa [l] using w.abs_hull_sub_le N N (N ⊓ A ·) (N ⊓ A' ·) l

theorem hull_le_quot_add (N X : K.Sub ι) (A : P → K.Sub ι) (l : 0 ≤ Λ := by positivity) :
    w.hull Λ N A ≤ w.hull Λ N (fun z => A z ⊔ X) + Λ * w.share A X := (w.hull_le_add_kernel N A (A · ⊔ X)).trans 
  (by simp only [share, exc, sup_right_comm _ X, sup_idem, sup_comm X, le_rfl])

@[gcongr] theorem deficit_mono (p : Λ' ≤ Λ) (h : ∀ z, A z ≤ A' z) (l : 0 ≤ Λ' := by positivity) : w.deficit Λ' N A' ≤ w.deficit Λ N A := by
  have e : w.share A N = w.share A' N + w fun z => exc (N ⊓ A' z) (A z) := by simp only [share, ← map_add, ← excess_inf_eq_add₂, inf_eq_right.2 (h _)]
  unfold deficit
  nlinarith [w.hull_le_add_inf N A A' l, w.price_hull_le_hull_add_of_le N A p]

theorem mul_share_quot_le (N X : K.Sub ι) (A : P → K.Sub ι) (l : 0 ≤ Λ := by positivity) :
    Λ * w.share (fun z => A z ⊔ X) N ≤ exc N X + w.deficit Λ N A := by
  grw [← w.deficit_mono (A' := (A · ⊔ X)) le_rfl (fun _ => le_sup_left), deficit, w.hull_le _ _ _ X]; simp

theorem hull_submodular (N N' : K.Sub ι) (A A' : P → K.Sub ι) (l : 0 ≤ Λ := by positivity) :
    w.hull Λ (N ⊔ N') (fun z => A z ⊔ A' z) + w.hull Λ (N ⊓ N') (fun z => A z ⊓ A' z) ≤ w.hull Λ N A + w.hull Λ N' A' :=
  sub_le_iff_le_add.1 <| w.le_hull fun J => sub_le_comm.1 <| w.le_hull fun J' => by
    grw [w.hull_le _ _ _ (J ⊔ J'), w.hull_le _ (N ⊓ N') _ (J ⊓ J')]
    nlinarith [excess_submodular₄ N J N' J', w.share_submodular₂ A A' J J']

theorem hull_sup_le (N N' : K.Sub ι) (A : P → K.Sub ι) (l : 0 ≤ Λ := by positivity) : w.hull Λ (N ⊔ N') A ≤ w.hull Λ N A + w.hull Λ N' A := by
  simpa using (le_add_of_nonneg_right (w.hull_nonneg _ _ l)).trans (w.hull_submodular N N' A A l)

theorem hull_inf_add_quot (N X : K.Sub ι) (A : P → K.Sub ι) (l : 0 ≤ Λ := by positivity) :
    w.hull Λ (N ⊓ X) A + w.hull Λ N (fun z => A z ⊔ X) ≤ w.hull Λ N A := by
  have := w.hull_submodular N X A (fun _ => X) l
  rw [w.hull_const X X, excess_self₃, mul_zero, add_zero, add_comm] at this
  exact le_trans (by gcongr <;> simp) this

theorem hull_add_quot (h : X ≤ N) (A : P → K.Sub ι) (l : 0 ≤ Λ := by positivity) : w.hull Λ X A + w.hull Λ N (fun z => A z ⊔ X) ≤ w.hull Λ N A := by
  simpa only [inf_eq_right.2 h] using w.hull_inf_add_quot N X A l

theorem hull_sup_relations (h : w.share A X = 0) (N : K.Sub ι) (l : 0 ≤ Λ := by positivity) : w.hull Λ (N ⊔ X) A = w.hull Λ N A :=
  ((w.hull_sup_le N X A).trans (by simp [w.hull_eq_zero h l])).antisymm (w.hull_mono_left A le_rfl le_sup_left)

theorem hull_quot_relations (h : w.share A X = 0) (N : K.Sub ι) (l : 0 ≤ Λ := by positivity) : w.hull Λ N (fun z => A z ⊔ X) = w.hull Λ N A :=
  (w.hull_mono le_rfl le_rfl fun _ => le_sup_left).antisymm (by simpa [h] using w.hull_le_quot_add N X A l)

theorem sum_hull_pieces {J : ℕ → K.Sub ι} {m : ℕ} (h : ∀ i < m, J (i + 1) ≤ J i) (A : P → K.Sub ι) (l : 0 ≤ Λ := by positivity) :
    ∑ i ∈ range m, w.hull Λ (J i) (fun z => A z ⊔ J (i + 1)) ≤ w.hull Λ (J 0) A - w.hull Λ (J m) A := by
  rw [← sum_range_sub' fun i => w.hull Λ (J i) A]
  exact sum_le_sum fun i p => le_sub_iff_add_le'.2 (w.hull_add_quot (h i (mem_range.1 p)) A)

end RankTwoForms.Weight
