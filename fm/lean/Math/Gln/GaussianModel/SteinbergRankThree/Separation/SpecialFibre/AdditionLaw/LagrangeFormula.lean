import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.AdditionLaw.TableReadings

noncomputable section
namespace SteinbergRankThree.Separation.Formula
open GaussianFoundations Maass Finset Real Filter Topology
open scoped BigOperators

variable {L : Lin} [Tensor L] {U V : Type} {m : ℕ} {S : Set Site} {A : U → V → L.Sub Unit} {P : U → L.Sub Unit} {α ε : ℝ}

structure IsProduct (S : Set Site) (A : U → V → L.Sub Unit) (α : ℝ) (m : ℕ) (P : U → L.Sub Unit) : Prop where
  form : ∃ (g : Fin m → Equiv.Perm Site) (v : Fin m → V), Pairwise (fun i j => Disjoint (g i '' S) (g j '' S)) ∧ (∀ i, Disjoint S (g i '' S)) ∧
    ∀ u, P u = univ.inf fun i => perm (g i) (A u (v i))
  off (u) : On Sᶜ (P u)
  rk_eq (u) : rk (P u) = α ^ m
  made : Made (lines A) m (P ·.1)

section
variable (c : S.Countable) (o : ∀ u v, On S (A u v)) (r : ∀ u v, rk (A u v) = α)
include c o r

theorem IsProduct.succ (h : IsProduct S A α m P) (v : V) : ∃ σ, IsProduct S A α (m + 1) fun u => perm σ (P u ⊓ A u v) := by
  obtain ⟨g, w, p, d, e⟩ := h.form
  obtain ⟨σ, k⟩ := Site.exists_disjoint (Set.countable_iUnion fun i => c.image (Fin.cons (α := fun _ => Equiv.Perm Site) 1 g i)) c
  let g' i := σ * Fin.cons (α := fun _ => Equiv.Perm Site) 1 g i
  replace k (i) : Disjoint S (g' i '' S) := by rw [Set.image_iUnion, Set.disjoint_iUnion_right] at k; simpa [g', Set.image_image] using k i
  have q (u) : perm σ (P u ⊓ A u v) = univ.inf fun i => perm (g' i) (A u (Fin.cons (α := fun _ => V) v w i)) :=
    eq_of_forall_le_iff (by simp [e, g', perm_mul, Fin.forall_fin_succ, perm_one, and_comm])
  refine ⟨σ, ⟨g', _, ?_, k, q⟩, fun u => q u ▸ (On _).finsetInf fun i _ => On.compl (On.image (o ..) _) (k i), fun u => ?_,
    (h.made.inf (.base (.inl ⟨v, rfl⟩))).move σ⟩
  · simp only [g', Equiv.Perm.coe_mul, Set.image_comp, Set.disjoint_image_iff σ.injective]
    simpa [Pairwise, Fin.forall_fin_succ, d, (d _).symm] using p
  · rw [Emb.rk_eq, (On.indep_compl (o u v) (h.off u)).symm.rk_inf, h.rk_eq, r, pow_succ]

variable [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]

theorem exists_absorbs (a : 0 < α) (e : 0 < ε) {K m₀ M : ℕ} (h : 4 * K < (M - m₀) * ε) : ∃ m ≥ m₀, m ≤ M ∧ ∃ P, IsProduct S A α m P ∧
    ∑ k ∈ range K, 𝔼 v, (spread (P ⊓ (A · v)) (4 * 2 ^ k) - α * spread P (4 * 2 ^ k)) / 2 ^ k ≤ ε * α ^ (m + 1) := by
  by_contra! n
  have (m) (l : m ≤ M) : ∃ P, IsProduct S A α m P ∧ (m - m₀) * ε * α ^ m ≤ ∑ k ∈ range K, spread P (4 * 2 ^ k) / 2 ^ k := by
    have small {m : ℕ} (l : m ≤ m₀) (P : U → L.Sub Unit) : (m - m₀) * ε * α ^ m ≤ ∑ k ∈ range K, spread P (4 * 2 ^ k) / 2 ^ k :=
      le_trans (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by simpa) e.le) (by positivity))
        (sum_nonneg fun _ _ => div_nonneg (spread_nonneg ..) (by positivity))
    induction m with
    | zero => exact ⟨fun _ => ⊤, ⟨⟨1, Fin.elim0, by simp⟩, by simp, by simp, .const ..⟩, small m₀.zero_le _⟩
    | succ m ih =>
      obtain ⟨P, p, b⟩ := ih (by omega)
      obtain s | s := lt_or_ge m m₀
      · obtain ⟨_, p⟩ := p.succ c o r Classical.ofNonempty; exact ⟨_, p, small s _⟩
      obtain ⟨v, -, k⟩ := exists_lt_of_lt_expect univ_nonempty ((n m s (by omega) P p).trans_eq (expect_sum_comm ..).symm)
      obtain ⟨σ, p⟩ := p.succ c o r v
      have t (n) : spread (fun u => perm σ (P u ⊓ A u v)) n = spread (P ⊓ (A · v)) n := by simp only [spread, join, ← Hom.map_finsetSup, Emb.rk_eq, Pi.inf_apply]
      simp only [sub_div, sum_sub_distrib, mul_div_assoc, ← mul_sum, pow_succ α] at k
      exact ⟨_, p, by simp only [t, pow_succ α]; push_cast; nlinarith⟩
  obtain ⟨P, p, l⟩ := this M le_rfl
  grw [sum_le_card_nsmul _ _ (4 * α ^ M) fun k _ => by grw [spread_le P p.rk_eq]; apply le_of_eq; push_cast; field_simp] at l
  simp only [card_range, nsmul_eq_mul] at l
  nlinarith [pow_pos a M]

theorem exists_made [Complete L] [IsRich L] (a : 0 < α) (e : 0 < ε) (e₁ : ε ≤ 1) {K m₀ M : ℕ} (h : 4 * K < (M - m₀) * ε ^ 2)
    (few : ∀ m ≥ m₀, m ≤ M → ∀ P, IsProduct S A α m P → spread P (2 ^ K) ≤ 2 ^ K * (ε * α ^ m)) :
    ∃ G, Made (lines A) (⌈1 / (ε * α ^ M)⌉₊ * (K * (M + 3 * 2 ^ K))) G ∧ 𝔼 u, 𝔼 v, dist (G (u, v)) (A u v) ≤ 8 * ε := by
  obtain ⟨m, lo, hi, P, p, b⟩ := exists_absorbs c o r a (pow_pos e 2) h
  have a₁ : α ≤ 1 := r Classical.ofNonempty Classical.ofNonempty ▸ rk_le_one _
  have pos := pow_pos a m
  let N := ⌈1 / (ε * α ^ m)⌉₊
  have n₁ : 1 ≤ N * (ε * α ^ m) := (div_le_iff₀ (by positivity)).1 (Nat.le_ceil _)
  have n₂ : N * (ε * α ^ m) ≤ 2 := by
    grw [show (N : ℝ) < _ from Nat.ceil_lt_add_one (by positivity), add_mul, one_div_mul_cancel (by positivity), e₁, a₁]; norm_num
  obtain ⟨F, G, g, -, l⟩ := Reads.sum c o (range N) (fun _ _ => reads_scales c o p.off p.made r K) (fun _ => 1) (by simp)
  refine ⟨G, g.mono (by simp only [card_range, N]; gcongr ⌈1 / (ε * ?_)⌉₊ * (K * (?_ + _)); exact pow_le_pow_of_le_one a.le a₁ hi), ?_⟩
  have d (u v) : dist (G (u, v)) (A u v) ≤ dist (G (u, v)) (F u ⊓ A u v) + (1 - rk (F u)) := by
    grw [dist_triangle _ (F u ⊓ A u v)]; simpa [dist_of_le le_top] using dist_inf_inf (F u) (A u v) ⊤ (A u v)
  have q (x) (h : 0 ≤ x) : exp (N * (x - α ^ m)) ≤ ε + x / α ^ m ∨ α ^ m < x := or_iff_not_imp_right.2 fun l => by
    have u : exp (N * (x - α ^ m)) ≤ 1 := exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos N.cast_nonneg (by linarith))
    have w : exp (N * (x - α ^ m)) * (N * (α ^ m - x)) ≤ 1 := by
      grw [(le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp (N * (α ^ m - x))), ← exp_add]; simp [← mul_add]
    have : exp (N * (x - α ^ m)) * (α ^ m - x) ≤ ε * α ^ m := le_of_mul_le_mul_left (a := (N : ℝ)) (by linarith) (by positivity)
    rw [← sub_le_iff_le_add', le_div_iff₀ pos]; nlinarith
  replace q (u) := (q _ (meanExcess_nonneg P u (2 ^ K - 1))).resolve_right (by simpa [p.rk_eq] using antitone_meanExcess P u (Nat.zero_le _))
  have f : (𝔼 u, meanExcess P u (2 ^ K - 1)) / α ^ m ≤ ε := (div_le_iff₀ pos).2 (by simpa using (le_spread P _).trans (few m lo hi P p))
  simp only [one_mul, sum_const, card_range, nsmul_eq_mul, ← mul_sum, p.rk_eq] at l
  grw [expect_le_expect fun u _ => q u, expect_add_distrib, Fintype.expect_const, ← expect_div, f, b, pow_le_pow_of_le_one a.le a₁ m.le_succ] at l
  grw [expect_le_expect fun u _ => expect_le_expect fun v _ => d u v]
  simp only [expect_add_distrib, Fintype.expect_const]
  nlinarith

end

def HasFewProductValues (S : Set Site) (A : U → V → L.Sub Unit) (α η : ℝ) (m : ℕ) : Prop := ∀ (g : Fin m → Equiv.Perm Site) (v : Fin m → V) (s : Finset U),
  Pairwise (fun i j => Disjoint (g i '' S) (g j '' S)) → rk (s.sup fun u => univ.inf fun i => perm (g i) (A u (v i))) ≤ (exp (η * m) + η * #s) * α ^ m

theorem exists_numbers (e : 0 < ε) : ∃ η > 0, η ≤ ε ∧ ∀ m₀ : ℕ, ∃ K M : ℕ, 4 * K < (M - m₀) * ε ^ 2 ∧ exp (η * M) + η * 2 ^ K ≤ 2 ^ K * (ε / 2) := by
  obtain ⟨c, h⟩ := exists_nat_gt (4 / ε ^ 2)
  rw [div_lt_iff₀ (by positivity)] at h
  obtain ⟨η, p, l, k⟩ := ((eventually_le_nhds (show 0 < ε / 4 by positivity)).and
    (ContinuousAt.eventually_lt (f := fun η => exp (η * c) / 2) (g := fun _ => 1) (by fun_prop) (by fun_prop) (by norm_num))).exists_gt
  refine ⟨η, p, by linarith, fun m₀ => ?_⟩
  obtain ⟨K, a, b⟩ := ((eventually_gt_atTop 0).and (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) k).const_mul (exp (η * m₀))).eventually_le_const
    (u := ε / 4) (by simpa))).exists
  refine ⟨K, m₀ + c * K, by push_cast; nlinarith [(Nat.cast_pos (α := ℝ)).2 a], ?_⟩
  rw [div_pow, ← exp_nat_mul, ← mul_div_assoc, ← exp_add, div_le_iff₀ (by positivity)] at b
  grw [show η * ↑(m₀ + c * K) = η * m₀ + K * (η * c) by push_cast; ring, b, l]; linarith

theorem exists_formula (e : 0 < ε) : ∃ η > 0, ∀ m₀, ∃ n, ∃ δ > 0, ∀ {L : Lin} [Tensor L] [Complete L] [IsRich L] {X Y U V : Type} [Fintype U] [Fintype V]
    [Nonempty U] [Nonempty V] (A : X → Y → L.Sub Unit) (x : U → X) (y : V → Y) {S : Set Site} {α}, S.Countable → (η ≤ α → ∀ m ≥ m₀, HasFewProductValues S A α η m) →
    (∀ u v, α - δ ≤ rk (A (x u) (y v)) ∧ rk (A (x u) (y v)) ≤ α) →
    ∃ G, Expr (.range (fun v (p : X × Y) => A p.1 (y v)) ∪ .range fun u p => A (x u) p.2) n G ∧ 𝔼 u, 𝔼 v, dist (A (x u) (y v)) (G (x u, y v)) ≤ ε := by
  obtain ⟨ε', e', e₁, le⟩ : ∃ ε' > 0, ε' ≤ 1 ∧ 10 * ε' ≤ ε := ⟨min 1 (ε / 10), by positivity, by simp, by linarith [min_le_right 1 (ε / 10)]⟩
  obtain ⟨η, p, l, h⟩ := exists_numbers e'
  refine ⟨η, p, fun m₀ => ?_⟩
  obtain ⟨K, M, h, k⟩ := h m₀
  let n := ⌈1 / (ε' * (1 / 2 * η ^ M))⌉₊ * (K * (M + 3 * 2 ^ K))
  obtain ⟨θ, t₁, t₀, t, t'⟩ := ((eventually_gt_nhds one_pos).and
    ((ContinuousAt.eventually_lt (f := fun _ : ℝ => (1 / 2 : ℝ)) (g := (· ^ M)) (by fun_prop) (by fun_prop) (by norm_num)).and
      (ContinuousAt.eventually_lt (f := fun θ : ℝ => (n + 1) * (1 - θ)) (g := fun _ => ε') (by fun_prop) (by fun_prop) (by simpa)))).exists_lt
  refine ⟨n, (1 - θ) * η, by nlinarith, fun {L} _ _ _ {X Y U V} _ _ _ _ A x y S α c few r => ?_⟩
  obtain s | s := lt_or_ge α η
  · exact ⟨_, .const _ ⊥, expect_le univ_nonempty fun u _ => expect_le univ_nonempty fun v _ => by rw [dist_comm, dist_of_le bot_le, rk_bot]; linarith [r u v]⟩
  have a := p.trans_le s
  choose A' _ _ sub q using fun u v => rich_top.exists_between (N := A (x u) (y v)) (t := θ * α) trivial trivial bot_le (by rw [rk_bot]; positivity) (by nlinarith [r u v])
  have near (u v) : dist (A (x u) (y v)) (A' u v) ≤ 1 - θ := by rw [dist_comm, dist_of_le (sub u v), q]; nlinarith [r u v, rk_le_one (A (x u) (y v))]
  obtain ⟨T, c', o⟩ := exists_on_family fun z : U × V => A' z.1 z.2
  obtain ⟨G, g, d⟩ := exists_made (c.union c') (fun u v => On.inr (o (u, v))) q (by positivity) e' e₁ h fun m lo hi P h => expect_le univ_nonempty fun u _ => by
    classical
    obtain ⟨g, v, d, -, w⟩ := h.form
    refine (rk_mono (Finset.sup_le fun i _ => ?_)).trans ((few s m lo g (fun i => y (v i)) (univ.image fun i => x (u i))
      (d.mono fun _ _ => Disjoint.mono (Set.image_mono Set.subset_union_left) (Set.image_mono Set.subset_union_left))).trans ?_)
    · exact le_sup_of_le (mem_image_of_mem _ (mem_univ i)) (w _ ▸ inf_mono_fun fun _ _ => (perm _).mono (sub ..))
    · grw [card_image_le, (Nat.cast_le (α := ℝ)).2 hi, mul_pow, ← pow_le_pow_of_le_one t₀.le t₁.le hi, ← t]
      simp only [card_fin, Nat.cast_pow, Nat.cast_ofNat]; grw [k]; linarith
  obtain ⟨G', g, d'⟩ := (g.mono (m := n) (by simp only [n, mul_pow]; gcongr)).exists_expr (fun z => (x z.1, y z.2)) (sub_nonneg.2 t₁.le)
    (B' := .range (fun v (p : X × Y) => A p.1 (y v)) ∪ .range fun u p => A (x u) p.2)
    (by rintro _ (⟨v, rfl⟩ | ⟨u, rfl⟩); exacts [⟨_, .inl ⟨v, rfl⟩, fun _ => near ..⟩, ⟨_, .inr ⟨u, rfl⟩, fun _ => near ..⟩]) e'
  have b (u v) : dist (A (x u) (y v)) (G' (x u, y v)) ≤ dist (G (u, v)) (A' u v) + 2 * ε' := by
    grw [dist_triangle4 _ (A' u v) (G (u, v)), near, dist_comm _ (G' _), d' (u, v), dist_comm]; linarith
  refine ⟨G', g, ?_⟩
  grw [expect_le_expect fun u _ => expect_le_expect fun v _ => b u v]
  simp only [expect_add_distrib, Fintype.expect_const]; linarith

end SteinbergRankThree.Separation.Formula
