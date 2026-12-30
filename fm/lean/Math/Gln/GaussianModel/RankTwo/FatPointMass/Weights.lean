import Gln.GaussianModel.Foundations.Slopes.TensorSlopes02
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace RankTwoForms.Mass
open GaussianFoundations Lin.Sub Finset Filter Topology

variable {L : Lin} {ι α : Type} [Finite ι]

def ideal (𝒯 : Finset (Finset α)) (Y : α → L.Sub Unit) : L.Sub Unit := 𝒯.sup (·.inf Y)

theorem sum_excess_tensor_le [Tensor L] {S : Set Site} {H Z : ℕ → L.Sub ι} {R : L.Sub ι} {A : ℕ → L.Sub Unit} {Y} (oH : ∀ m, On Sᶜ (H m)) (oR : On Sᶜ R)
    (oA : ∀ i, On S (A i)) (oY : On S Y) (l : ∀ i, A i ≤ Y) (r : ∀ j, R ≤ Z j) (h : ∀ m i, H m ⊓ (A i).pow ι ≤ Z (m + i)) (N) :
    ∑ j ∈ range N, exc (H j ⊓ Y.pow ι) (Z j) ≤ exc ⊤ R * ∑ i ∈ range N, exc Y (A i) := by
  obtain ⟨F, F0, F1⟩ : ∃ F : ℕ → _, F 0 = R ∧ ∀ m, F (m + 1) = F m ⊔ H m := ⟨Nat.rec R fun m F => F ⊔ H m, rfl, fun _ => rfl⟩
  have oF (m) : On Sᶜ (F m) := by induction m; exacts [F0 ▸ oR, F1 _ ▸ Class.sup _ ‹_› (oH _)]
  have up (m) : F m ≤ F (m + 1) := by simp [F1]
  have ind {X : L.Sub ι} {Q : L.Sub Unit} (x : On Sᶜ X) (q : On S Q) : Indep X Q := by sites
  have key (j k) (hk : k ≤ j + 1) : exc (F k ⊓ Y.pow ι) (Z j) ≤ ∑ m ∈ range k, (rk (F (m + 1)) - rk (F m)) * exc Y (A (j - m)) := by
    induction k with
    | zero => exact (excess_eq_zero₂.2 (inf_le_left.trans (F0 ▸ r j))).le
    | succ k ih =>
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_succ_le_succ hk)
      have p : (A i).pow ι ≤ Y.pow ι := by gcongr; exact l i
      rw [sum_range_succ_comm, Nat.add_sub_cancel_left]
      refine (excess_triangle₄ _ (F k ⊓ Y.pow ι ⊔ F (k + 1) ⊓ (A i).pow ι) _).trans (add_le_add ?_ ((ih (by omega)).trans' ?_))
      · have e := excess_eq_rank_sub_rank_inf₂ (F k ⊓ Y.pow ι) (F (k + 1) ⊓ (A i).pow ι)
        rw [inf_inf_inf_comm, inf_eq_left.2 (up k), inf_eq_right.2 p, exc] at e
        rw [excess_of_ge₂ (sup_le (inf_le_inf_right _ (up k)) (inf_le_inf_left _ p)), excess_of_ge₂ (l i)]
        simp only [rk_inf_pow (ind (oF _) oY), rk_inf_pow (ind (oF _) (oA i))] at e ⊢
        linarith
      · refine sub_le_sub_right (rk_mono (sup_le (sup_le le_sup_left ?_) le_sup_right)) _
        rw [F1, sup_inf_pow (ind (oF _) (oA i)) (ind (oH _) (oA i))]
        exact sup_le_sup (inf_le_inf_left _ p) (h k i)
  have pos (m) := sub_nonneg.2 (rk_mono (up m))
  calc _ ≤ ∑ j ∈ range N, ∑ m ∈ range (j + 1), (rk (F (m + 1)) - rk (F m)) * exc Y (A (j - m)) :=
        sum_le_sum fun j _ => (key j _ le_rfl).trans' (by gcongr; simp [F1])
    _ ≤ (∑ m ∈ range N, (rk (F (m + 1)) - rk (F m))) * ∑ i ∈ range N, exc Y (A i) := by
      rw [sum_range_diag_flip N fun m i => (rk (F (m + 1)) - rk (F m)) * exc Y (A i), sum_mul_sum]
      exact sum_le_sum fun m _ => sum_le_sum_of_subset_of_nonneg (by simp) fun _ _ _ => mul_nonneg (pos m) (exc_nonneg ..)
    _ ≤ _ := by
      rw [sum_range_sub fun m => rk (F m), F0, excess_of_ge₂ le_top]
      gcongr; exacts [sum_nonneg (by simp), le_top]

variable [World L] {h : ℝ}

theorem sum_excess_step_le₃ {Y : L.Sub Unit} (b : Bdl Y) (p : 0 ≤ h) (N) : h * ∑ i ∈ range N, exc Y (step ⊥ Y (-(i * h))) ≤ ht Y + h := by
  have q : IsSubbundlePair ⊥ Y := ⟨Class.bot _, b, bot_le⟩
  refine (le_add_of_nonneg_right (h1_nonneg q ((N - 1) * h))).trans ?_
  induction N with
  | zero => simpa using h1_le q (w := -h) fun X x _ _ => by nlinarith [ht_nonneg x, rk_le_one Y, rk_nonneg X]
  | succ N ih =>
    have a := le_h1 q (bundle_step q (-(N * h))) bot_le (step_le q _) ((N - 1) * h)
    have e := h1_step q (-(N * h))
    rw [neg_neg] at e
    rw [sum_range_succ, excess_of_ge₂ (step_le q _), Nat.cast_succ, add_sub_cancel_right]; linarith

theorem ht_sub_le_sum {Y' Y : L.Sub ι} (q : IsSubbundlePair Y' Y) (N : ℕ) :
    ht Y - ht Y' ≤ h * ∑ i ∈ range N, exc Y (step Y' Y (-(i * h))) + h1 Y' Y (N * h) := by
  induction N with
  | zero => simpa using le_h1 q q.1 le_rfl q.3 0
  | succ N ih =>
    have a := le_h1 q (bundle_step q (-(N * h))) (le_step q _) (step_le q _) ((N + 1) * h)
    have e := h1_step q (-(N * h))
    rw [neg_neg] at e
    rw [sum_range_succ, excess_of_ge₂ (step_le q _), Nat.cast_succ]; linarith

theorem step_inf_step {X Y : L.Sub Unit} (x : Bdl X) (y : Bdl Y) (i : Indep X Y) (a b) : step ⊥ X a ⊓ step ⊥ Y b ≤ step ⊥ (X ⊓ Y) (a + b) := by
  have q {X : L.Sub Unit} (x : Bdl X) : IsSubbundlePair ⊥ X := ⟨Class.bot _, x, bot_le⟩
  have p := adds_sub_sub (bundle_step (q x) a) (bundle_step (q y) b) (Indep.step (by simp) (Indep.step (by simp) i.symm (q y) b).symm (q x) a)
  exact (p.ge (slopesGe_step (q x) a) (slopesGe_step (q y) b)).le_step (q (Bdl.inf x y)) p.isSubbundlePair_tensor bot_le (inf_le_inf (step_le (q x) a) (step_le (q y) b))

theorem ht_ideal [Fintype α] {S : α → Set Site} (d : Pairwise fun a b => Disjoint (S a) (S b)) {Y : α → L.Sub Unit} (o : ∀ a, On (S a) (Y a))
    (b : ∀ a, Bdl (Y a)) {R : L.Sub ι} (r : Bdl R) {c : α → ℝ} (H : ∀ a, ∃ R' ≤ R, On (S a)ᶜ R' ∧ exc ⊤ R' ≤ c a) (𝒯) :
    ht ((ideal 𝒯 Y).pow ι) - ht ((ideal 𝒯 Y).pow ι ⊓ R) ≤ ∑ a, c a * ht (Y a) := by
  classical
  have bt (t : Finset α) : Bdl (t.inf Y) := Class.finsetInf _ fun a _ => b a
  have q {ι} [Finite ι] {X : L.Sub ι} (x : Bdl X) : IsSubbundlePair ⊥ X := ⟨Class.bot _, x, bot_le⟩
  have e : (ideal 𝒯 Y).pow ι = 𝒯.sup fun t => (t.inf Y).pow ι := pow_finsetSup ..
  have bI : Bdl ((ideal 𝒯 Y).pow ι) := Class.pow _ (Class.finsetSup _ fun t _ => bt t)
  generalize (ideal 𝒯 Y).pow ι = I at *
  have Q : IsSubbundlePair (I ⊓ R) I := ⟨Bdl.inf bI r, bI, inf_le_left⟩
  suffices ∀ h > 0, ht I - ht (I ⊓ R) ≤ ∑ a, c a * (ht (Y a) + h) from
    ge_of_tendsto (x := 𝓝[>] 0) (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) (eventually_nhdsWithin_of_forall this)
  intro h p
  let G (𝒯 : Finset (Finset α)) (s s' : Finset α) (j : ℕ) := 𝒯.sup fun t => (step ⊥ ((t ∩ s).inf Y) (-(j * h)) ⊓ (t \ s').inf Y).pow ι
  have key (N s) : h * ∑ j ∈ range N, exc I (G 𝒯 s s j ⊔ R) ≤ ∑ a ∈ s, c a * (ht (Y a) + h) := by
    induction s using Finset.induction with
    | empty =>
      have (j : ℕ) : step ⊥ (⊤ : L.Sub Unit) (-(j * h)) = ⊤ := (step_eq_right (q Bdl.top)).2 ((slopesGe_top _).mono (by simp; positivity))
      simp [G, this, ← e, excess_eq_zero₂.2 (le_sup_left : I ≤ _)]
    | insert a s n ih =>
      obtain ⟨R', l, oR, hc⟩ := H a
      have off {t : Finset α} (n : a ∉ t) : On (S a)ᶜ (t.inf Y) := Class.finsetInf _ fun x m => On.compl (o x) (d fun e => n (e ▸ m))
      have off' (t x) : On (S a)ᶜ ((step ⊥ ((t ∩ s).inf Y) x ⊓ (t \ insert a s).inf Y).pow ι) :=
        Class.pow _ (Class.inf _ (on_step (q (bt _)) (Class.bot _) (off (by simp [n])) _) (off (by simp)))
      have oA (x) := on_step (q (b a)) (Class.bot _) (o a) x
      have m := sum_excess_tensor_le (H := G {t ∈ 𝒯 | a ∈ t} s (insert a s)) (Z := (G 𝒯 (insert a s) (insert a s) · ⊔ R))
        (fun _ => Class.finsetSup _ fun _ _ => off' ..) oR (fun i => oA (-(i * h))) (o a) (fun _ => step_le (q (b a)) _) (fun _ => le_sup_of_le_right l) (fun m i => ?_) N
      · have t (j) : exc I (G 𝒯 (insert a s) (insert a s) j ⊔ R) ≤ exc I (G 𝒯 s s j ⊔ R) +
            exc (G {t ∈ 𝒯 | a ∈ t} s (insert a s) j ⊓ (Y a).pow ι) (G 𝒯 (insert a s) (insert a s) j ⊔ R) := by
          refine (excess_triangle₄ _ _ _).trans (add_le_add le_rfl (sub_le_sub_right (rk_mono (sup_le (sup_le (Finset.sup_le fun t m => ?_) (by grind [le_sup_of_le_right, le_sup_right])) le_sup_right)) _))
          by_cases k : a ∈ t
          · refine le_sup_of_le_left (le_inf (le_sup_of_le (mem_filter.2 ⟨m, k⟩) ?_) ?_) <;> gcongr
            exacts [subset_insert .., inf_le_right.trans (inf_le (by simp [k, n]))]
          · exact le_sup_of_le_right (le_sup_of_le_left (le_sup_of_le m (by rw [inter_insert_of_notMem k, sdiff_insert_of_notMem k])))
        have := sum_excess_step_le₃ (b a) p.le N
        have z := ht_nonneg (b a)
        grw [sum_le_sum fun j _ => t j, sum_add_distrib, m, sum_insert n]
        nlinarith [exc_nonneg ⊤ R']
      · rw [finsetSup_inf_pow fun t _ => (On.indep_compl (oA _) (off' ..)).symm]
        refine le_sup_of_le_left (Finset.sup_le fun t m => le_sup_of_le (mem_filter.1 m).1 ?_)
        rw [← Lin.Sub.pow_inf, inf_right_comm, inter_insert_of_mem (mem_filter.1 m).2, inf_insert, inf_comm (Y a), Nat.cast_add, add_mul, neg_add]
        grw [step_inf_step (bt _) (b a) (On.indep_compl (o a) (off (by simp [n]))).symm]
  have lim := ((tendsto_h1 Q).comp (tendsto_natCast_atTop_atTop.atTop_mul_const p)).const_add (∑ a, c a * (ht (Y a) + h))
  refine (ge_of_tendsto' lim fun N => (ht_sub_le_sum Q N).trans (add_le_add ((key N univ).trans' ?_) le_rfl)).trans (by simp)
  gcongr h * ∑ j ∈ _, ?_ with j
  have l : G 𝒯 univ univ j ≤ step (I ⊓ R) I (-(j * h)) := Finset.sup_le fun t m => by
    grw [inter_univ, inf_le_left (a := step _ _ _), ← step_pow (q (bt t))]
    exact step_mono ⟨Class.pow _ (Class.bot _), Class.pow _ (bt t), by simp⟩ Q (by simp) (e ▸ le_sup (f := fun t : Finset α => (t.inf Y).pow ι) m) _
  rw [excess_eq_rank_sub_rank_inf₂ I (_ ⊔ R), excess_of_ge₂ (step_le Q _), inf_comm I (_ ⊔ R), sup_inf_assoc_of_le _ (l.trans (step_le Q _)), inf_comm R]
  gcongr; exact sup_le l (le_step Q _)

end RankTwoForms.Mass
