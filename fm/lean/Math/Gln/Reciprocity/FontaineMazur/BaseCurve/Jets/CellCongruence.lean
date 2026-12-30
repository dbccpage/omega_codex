import Gln.Reciprocity.FontaineMazur.BaseCurve.Jets.StepDivisors

noncomputable section

open Filter Topology Real MeasureTheory MetricLattice CatZeroCone EuclideanCone FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.FirstCurve

variable {p : ℕ} {a b σ σ' τ t r s s' δ u : ℝ} {I : Finset ℤ} {d : ℤ → ℝ} {i i' j : ℤ}

theorem Stairs.congruentMod_cells {Λ : DepthSpace} {W : Bundle Λ} {P : PrimeDepths Λ} (S : Stairs W P) {m : ℝ}
    (hp : p.Prime) (pos : 0 < m) (lt : m < 1 / log p) (ab : a < b) (short : b ≤ a + 1 / 2) (hτ : 0 ≤ τ)
    (hi : τ ≤ exp (a + i * log p)) (hj : τ ≤ exp (a + j * log p)) :
    CongruentMod (τ • P p) (S.stairs m (a + i * log p) (b + i * log p)) (S.stairs m (a + j * log p) (b + j * log p)) := by
  wlog le : i ≤ j generalizing i j
  · exact (this hj hi (not_le.1 le).le).symm
  clear hj
  induction j, le using Int.le_induction with
  | base => rfl
  | succ j le ih =>
    have := S.congruentMod_stairs (a := a + j * log p) (b := b + j * log p) hp pos
      (lt.trans_le (Fits.le ⟨p, hp, le_rfl, le_rfl⟩)) (by linarith) (by linarith)
    simp only [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc]
    exact ih.trans (this.mono (smul_nonneg hτ (P.nonneg p))
      (smul_le_smul_of_nonneg_right (hi.trans (by gcongr)) (P.nonneg p)))

theorem isLowStep_cells (pos : ∀ j ∈ I, 0 ≤ d j) (le : ∑ j ∈ I, d j ≤ 1 / 2) :
    IsLowStep (∑ j ∈ I, d j • cell p a b j) := by
  refine ⟨.sum _ fun j _ => (IsStep.block ..).smul _, Finset.sum_nonneg fun j hj => smul_block_nonneg (pos j hj) _ _,
    fun u => le_trans ?_ le⟩
  rw [Finset.sum_apply]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [cell, smul_block_apply]; split_ifs; exacts [le_rfl, pos j hj]

theorem deg_cells (ab : a ≤ b) : deg (∑ j ∈ I, d j • cell p a b j) = (∑ j ∈ I, d j) * (b - a) := by
  unfold cell
  rw [deg_sum _ fun j _ => ((IsStep.block ..).smul _).regular, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [deg_smul, deg_block (by linarith), add_sub_add_right_eq_sub]

theorem cells_add (hi : i ∈ I) (s : ℝ) : ∑ j ∈ I, d j • cell p a b j + s • cell p a b i =
    ∑ j ∈ I, (d j + if j = i then s else 0) • cell p a b j := by
  simp [add_smul, Finset.sum_add_distrib, hi]

namespace Span

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {S : Stairs G.toBundle P} (T : Span S)
  {F F' : ℕ → Finset ℕ} {N : ℕ → G.Sub} {c : ℕ → ℕ → ℤ}

theorem has_cells (short : b ≤ a + log p) (h : ∀ j ∈ I, ∀ u, a + j * log p < u → u < b + j * log p →
    ∀ r > 0, r < d j → T.Ord N u r) : T.Has N (∑ j ∈ I, d j • cell p a b j) := by
  induction I using Finset.induction_on_max with
  | empty => exact has_zero N
  | insert k I lt ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert fun h => (lt k h).false, ← sup_idem N]
    refine (has_block h.1).add (ih h.2) fun u => ?_
    simp only [Finset.sum_apply, cell, smul_block_apply]
    split_ifs with hu
    · refine .inr (Finset.sum_eq_zero fun j hj => if_neg fun h => ?_)
      have : (j : ℝ) + 1 ≤ k := by exact_mod_cast lt j hj
      nlinarith [log_natCast_nonneg p]
    · exact .inl rfl

def labelled (F : ℕ → Finset ℕ) (p : ℕ) (a b : ℝ) (c : ℕ → ℕ → ℤ) (n : ℕ) : RealFiltration G.Sub :=
  G.copySum (F n) fun i => S.stairs (T.digits p n) (a + c n i * log p) (b + c n i * log p)

theorem contact_labelled {n : ℕ} (h : Disjoint (F n) (F' n)) (hδ : 0 ≤ δ) (c c' : ℕ → ℕ → ℤ) (r t : ℝ) :
    contact (T.κ n • δ • P p) (T.step (T.labelled F p a b c) r n) (T.step (T.labelled F' p a b c') t n) = 0 := by
  refine T.contact_step ?_ hδ r t
  unfold labelled
  rw [(G.filtOn_copySum le_rfl _).pairing_eq (G.filtOn_copySum (Finset.disjoint_coe.2 h).subset_compl_left _) (P.nonneg p),
    S.inner_copySum fun _ _ => S.stairs_mem .., Finset.disjoint_iff_inter_eq_empty.1 h,
    (S.isGaussian_copySum fun _ _ => S.stairs_mem ..).mean_eq]
  simp

variable (hp : p.Prime) (ab : a < b) (short : b ≤ a + 1 / 2)
include hp ab short

theorem top_le_labelled (h : IsShare T.F F σ) (c : ℕ → ℕ → ℤ) (neg : t < 0) :
    T.AsymptoticallyLEInSpan ⊤ (T.step (T.labelled F p a b c) t) :=
  T.top_le_stairs h hp (fun _ _ => by linarith) (fun _ _ => by linarith [two_thirds_lt_log hp]) neg

theorem ord_labelled (h : IsShare T.F F σ) (h' : IsShare T.F F' σ') (sub : F' ≤ F) (eq : ∀ n, ∀ i ∈ F' n, c n i = j)
    (ha : a + j * log p < u) (hb : u < b + j * log p) (pos : 0 < r) (lt : (t + r) * log p < σ') :
    T.Ord (T.step (T.labelled F p a b c) t) u r := by
  have lp := two_thirds_lt_log hp
  obtain ⟨t', h1, h2⟩ := exists_between (lt_sub_iff_add_lt.2 ((lt_div_iff₀ (by linarith)).2 lt))
  refine (T.ord_basic (t := t') h' hp (by linarith) ha hb pos (by linarith)).of_le (T.le_step_add (.of_forall fun n => ?_)
    (T.top_le_labelled hp ab short (T.isShare_sdiff h h' sub) c (sub_neg.2 h1)) (by linarith))
  unfold labelled basic
  rw [← G.copySum_sdiff (sub n), coneAdd_comm]
  exact congrArg _ (G.copySum_congr fun i hi => by rw [eq n i hi])

theorem congruentMod_labelled {c' : ℕ → ℕ → ℤ} (hτ : 0 ≤ τ) (h : ∀ n i, τ ≤ exp (a + c n i * log p))
    (h' : ∀ n i, τ ≤ exp (a + c' n i * log p)) (F : ℕ → Finset ℕ) :
    ∀ᶠ n in atTop, CongruentMod (τ • P p) (T.labelled F p a b c n) (T.labelled F p a b c' n) :=
  (T.digits_pos hp).mono fun n pos => G.congruentMod_copySum (smul_nonneg hτ (P.nonneg p)) fun i _ =>
    S.congruentMod_cells hp pos (T.digits_lt p n) ab short hτ (h n i) (h' n i)

theorem cap_labelled_le (h : IsShare T.F F (s * log p)) (hs : 0 < s) (low : ∀ n i, j ≤ c n i) (ht : 0 < t) (hδ : 0 < δ) :
    T.cap (δ • P p) (T.step (T.labelled F p a b c) t) ≤ s * (b - a) := by
  have lp := two_thirds_lt_log hp
  obtain ⟨r, pos, small⟩ := exists_between (lt_min ht hs)
  rw [lt_min_iff] at small
  have e : s * log p / log p = s := mul_div_cancel_right₀ _ (by linarith)
  refine T.cap_step_le hp (exp_pos (a + j * log p)) (T.congruentMod_labelled hp ab short (c' := fun _ _ => j)
    (exp_pos _).le (fun n i => by gcongr; exact low n i) (fun _ _ => le_rfl) F) small.1 (fun δ hδ => ?_) hδ
  refine (T.cap_two_parts (a := a + j * log p) (b := b + j * log p) hp (by linarith) (by linarith) hδ h pos
    (by linarith)).2.trans ?_
  rw [e]; nlinarith

theorem exists_sections {ε : ℝ} (hε : 0 < ε) (hi : i ∈ I) (pos : ∀ j ∈ I, 0 ≤ d j) (hs' : 0 ≤ s') (lt : s' < s)
    (hδ : 0 < δ) (di : δ ≤ (s - s') * exp (a + i * log p)) (di' : δ ≤ (s - s') * exp (a + i' * log p))
    (room : (∑ j ∈ I, (d j + ε) + (s + ε)) * log p ≤ 1) :
    ∃ Y Z, T.Has Y (∑ j ∈ I, (d j + if j = i then s else 0) • cell p a b j) ∧
      T.Has Z (∑ j ∈ I, (d j + if j = i' then s' else 0) • cell p a b j) ∧
      (∀ᶠ n in atTop, (Z n).red (T.κ n • δ • P p) ≤ (Y n).red (T.κ n • δ • P p)) ∧
      T.cap (δ • P p) Y ≤ (∑ j ∈ I, (d j + ε) + (s + ε)) * (b - a) := by
  have lp := two_thirds_lt_log hp
  have l0 : 0 < log p := by linarith
  have hs := hs'.trans_lt lt
  have sum0 : 0 ≤ ∑ j ∈ I, (d j + ε) := Finset.sum_nonneg fun j hj => by linarith [pos j hj]
  obtain ⟨F, -, h⟩ := T.exists_le_isShare T.isShare_one (by positivity) room
  obtain ⟨F₁, sub, h₁⟩ := T.exists_le_isShare (σ' := (s + ε) * log p) h (by positivity) (by nlinarith)
  have h₀ := T.isShare_sdiff h h₁ sub
  obtain ⟨j₀, low⟩ := I.bddBelow
  obtain ⟨c, hc, parts⟩ := T.exists_labels (w := fun j => (d j + ε) * log p) (fun j hj => low hj)
    (fun j hj => by have := pos j hj; positivity) h₀ (by rw [← Finset.sum_mul]; linarith)
  let x := T.labelled (fun n => F n \ F₁ n) p a b c
  let y := fun k => T.labelled F₁ p a b fun _ _ => k
  let z := fun k => T.labelled F p a b fun n i => if i ∈ F₁ n then k else c n i
  have add : ∀ k n, x n ∔ y k n = z k n := fun k n => by
    refine Eq.trans ?_ (G.copySum_sdiff (sub n) _)
    exact congrArg₂ _ (G.copySum_congr fun i hi => by simp [(Finset.mem_sdiff.1 hi).2])
      (G.copySum_congr fun i hi => by simp [hi])
  have neg : -(ε / 2) < 0 := by linarith
  have tx : T.AsymptoticallyLEInSpan ⊤ (T.step x (-(ε / 2))) := T.top_le_labelled hp ab short h₀ _ neg
  have ty : T.AsymptoticallyLEInSpan ⊤ (T.step (y i) (-(ε / 2))) := T.top_le_labelled hp ab short h₁ _ neg
  have ox : ∀ j ∈ I, ∀ u, a + j * log p < u → u < b + j * log p → ∀ r > 0, r < d j → T.Ord (T.step x ε) u r := by
    intro j hj u ha hb r hr lt
    obtain ⟨F', sub, h', eq⟩ := parts j hj
    exact T.ord_labelled hp ab short h₀ h' sub eq ha hb hr (by nlinarith)
  have oz : ∀ j ∈ I, ∀ u, a + j * log p < u → u < b + j * log p → ∀ r > 0, ∀ t, t + r < d j + s + 2 * ε →
      T.Ord (T.step (z j) t) u r := by
    intro j hj u ha hb r hr t lt
    obtain ⟨F', sub', h', eq⟩ := parts j hj
    refine T.ord_labelled hp ab short h (T.isShare_union h' h₁ fun n => Finset.sdiff_disjoint.mono_left (sub' n))
      (fun n => Finset.union_subset ((sub' n).trans Finset.sdiff_subset) (sub n)) (fun n i hi => ?_) ha hb hr (by nlinarith)
    exact ite_eq_left_iff.2 fun no => eq n i ((Finset.mem_union.1 hi).resolve_right no)
  refine ⟨T.step (z i) (ε / 2),
    (T.step x ε ⊔ T.step (y i') (ε + (s - s'))) ⊓ T.step x (-(ε / 2)) ⊓ T.step (y i) (-(ε / 2)), ?_, ?_, ?_, ?_⟩
  · refine T.has_cells (by linarith) fun j hj u ha hb r hr lt => ?_
    split_ifs at lt with e
    · exact e ▸ oz j hj u ha hb r hr _ (by linarith)
    · exact (ox j hj u ha hb r hr (by linarith)).of_le (T.le_step_add (.of_forall (add i)) ty (by linarith))
  · refine Has.of_le ?_ (((T.le_of_le le_rfl).inf (tx.of_top _)).inf (ty.of_top _))
    refine T.has_cells (by linarith) fun j hj u ha hb r hr lt => ?_
    split_ifs at lt with e
    · subst e
      exact (oz j hj u ha hb r hr (ε + (ε + (s - s'))) (by linarith)).of_le
        (T.le_of_le fun n => T.step_le_sup (add j n) _ _)
    · exact (ox j hj u ha hb r hr (by linarith)).of_le (T.le_of_le le_sup_left)
  · have gap := sub_pos.2 lt
    filter_upwards [T.congruentMod_labelled hp ab short (c := fun _ _ => i') (c' := fun _ _ => i) (div_pos hδ gap).le
      (fun _ _ => (div_le_iff₀' gap).2 di') (fun _ _ => (div_le_iff₀' gap).2 di) F₁] with n cong
    have d0 := T.depth_nonneg (prime_smul_pos P hp hδ) n
    have apart : ∀ k r t, contact (T.κ n • δ • P p) (T.step x r n) (T.step (y k) t n) = 0 := fun k =>
      T.contact_labelled Finset.sdiff_disjoint hδ.le _ _
    have move : (T.step (y i') (ε + (s - s')) n).red (T.κ n • δ • P p) ≤ (T.step (y i) ε n).red (T.κ n • δ • P p) :=
      T.red_step_le cong (div_pos hδ gap).le (by linarith) (by rw [add_sub_cancel_left, mul_div_cancel₀ _ gap.ne'])
    have corner := fun r t (le : ε / 2 ≤ r + t) => ((contact_eq_zero_iff_inf d0).1 (apart i r t)).ge.trans
      (Bundle.Sub.red_mono (T.step_inf_le (add i n) le) _)
    have anti := fun w => Bundle.Sub.red_mono (T.step_anti w (neg.trans hε).le n) (T.κ n • δ • P p)
    refine le_trans ?_ (sup_le (corner ε (-(ε / 2)) (by linarith)) (corner (-(ε / 2)) ε (by linarith)))
    rw [sup_comm (_ ⊓ _), ← sup_inf_assoc_of_le _ (inf_le_of_right_le (anti _)), inf_sup_assoc_of_le _ (anti x)]
    refine le_inf (le_inf (Bundle.Sub.red_mono (inf_le_of_left_le inf_le_right) _) ?_) (Bundle.Sub.red_mono inf_le_right _)
    refine (Bundle.Sub.red_mono (inf_le_of_left_le inf_le_left) _).trans ?_
    exact ((contact_eq_zero_iff_sup d0).1 (apart i' _ _)).le.trans (sup_le le_sup_right (le_sup_of_le_left move))
  · refine T.cap_labelled_le hp ab short (j := j₀) h (by positivity) (fun n k => ?_) (half_pos hε) hδ
    split_ifs; exacts [low hi, hc n k]

theorem tendsto_J_cell (pos : ∀ j ∈ I, 0 ≤ d j) (hs' : 0 ≤ s') (hδ : 0 < δ)
    (di : δ ≤ (s - s') * exp (a + i * log p)) (di' : δ ≤ (s - s') * exp (a + i' * log p))
    (room : ∑ j ∈ I, d j + s ≤ 1 / (3 * log p)) :
    Tendsto (fun n => lengthMod (T.κ n • δ • P p) (T.J (∑ j ∈ I, d j • cell p a b j + s' • cell p a b i') n)
      (T.J (∑ j ∈ I, d j • cell p a b j + s • cell p a b i) n) / (T.κ n * val (T.span n))) (hyperfilter ℕ) (𝓝 0) := by
  wlog mem : i ∈ I ∧ i' ∈ I generalizing I d
  · have := this (I := {i, i'} ∪ I) (d := fun j => if j ∈ I then d j else 0)
      (fun j _ => by split_ifs with h; exacts [pos j h, le_rfl])
    simp only [ite_smul, _root_.zero_smul, Finset.sum_ite_mem, Finset.union_inter_cancel_right] at this
    exact this room (by simp)
  have lp := two_thirds_lt_log hp
  have lt : s' < s := sub_pos.1 (pos_of_mul_pos_left (hδ.trans_le di) (exp_pos _).le)
  have half := room.trans (third_div_log_le hp)
  have total : ∀ k ∈ I, ∀ r, ∑ j ∈ I, (d j + if j = k then r else 0) = ∑ j ∈ I, d j + r := fun k hk r => by
    simp [Finset.sum_add_distrib, hk]
  have low : ∀ k ∈ I, ∀ r, 0 ≤ r → r ≤ s → IsLowStep (∑ j ∈ I, (d j + if j = k then r else 0) • cell p a b j) :=
    fun k hk r h0 le => isLowStep_cells (fun j hj => by have := pos j hj; positivity) (by rw [total k hk]; linarith)
  have l1 := low i mem.1 s (by linarith) le_rfl
  rw [cells_add mem.1, cells_add mem.2]
  refine T.tendsto_lengthMod (prime_smul_pos P hp hδ) (T.J_le_span _) (T.J_le_span _) fun η hη => ?_
  have lim : Tendsto (fun ε => ∑ j ∈ I, (d j + ε) + (s + ε)) (𝓝[>] 0) (𝓝 (∑ j ∈ I, d j + s)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  rw [le_div_iff₀ (by linarith)] at room
  obtain ⟨ε, hε, h1, h2⟩ := (eventually_mem_nhdsWithin.and (((lim.mul_const (log p)).eventually_le_const
    (u := 1) (by linarith)).and ((lim.mul_const (b - a)).eventually_le_const (lt_add_of_pos_right _ hη)))).exists
  obtain ⟨Y, Z, hY, hZ, red, le⟩ := T.exists_sections hp ab short hε mem.1 pos hs' lt hδ di di' h1
  refine ⟨Y, Z, T.J_le l1 hY, T.J_le (low i' mem.2 s' hs' lt.le) hZ, red, le.trans ?_⟩
  rwa [T.dim_J l1, deg_cells ab.le, total i mem.1, min_eq_right (by nlinarith)]

end Span

end FontaineMazurTheory.FirstCurve
