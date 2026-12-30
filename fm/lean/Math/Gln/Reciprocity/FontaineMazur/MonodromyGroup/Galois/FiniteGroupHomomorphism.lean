import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Galois.FrobeniusComparison
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Cover.FunctionLattice

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace Galois

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {𝓠 : Filter ℕ} {Γ : Type} [Group Γ] [Fintype Γ] [SheetGroup Γ]
  {law : Cover.FrobeniusLaw Γ} {W : Cover.Places P law} {p n : ℕ} {ε e h u : ℝ} {δ : Λ}
  {K : Type} [Group K] [CompactGroup K] {V : Frobenius P K} {q : Filter ℕ} {C U : Set K}

variable {f f' : K →* Γ}

variable (G V W) in
def HoldsMarks : Prop := ∀ ε > (0 : ℝ), ∀ n, ∃ (h : ℝ) (M : Γ → ℝ → G.Sub), IsFiniteMarks W univ ε n h M ∧
  ∀ γ, ∃ y : K → ℝ → G.Sub, V.IsCoverFun y ∧ ∀ u, dist (y 1 u) (M γ u) ≤ ε

variable (G V W) in
def PullsBack (f : K →* Γ) (ε : ℝ) (n : ℕ) : Prop := Continuous f ∧ ∃ (h : ℝ) (M : Γ → ℝ → G.Sub), IsFiniteMarks W univ ε n h M ∧
  ∃ y : K → ℝ → G.Sub, V.IsCoverFun y ∧ ∀ k u, dist (y k u) (M (f k) u) ≤ ε

theorem PullsBack.mono (h : PullsBack G W V f e n) (le : e ≤ ε) : PullsBack G W V f ε n :=
  have ⟨cont, h, M, marks, y, hy, near⟩ := h
  ⟨cont, h, M, marks.mono le, y, hy, fun k u => (near k u).trans le⟩

theorem eventually_range (n : ℕ) (h : ℝ) : ∀ᶠ p : ℕ in atTop, p ≤ n ∨ h ≤ p :=
  (tendsto_natCast_atTop_atTop.eventually_ge_atTop h).mono fun _ => .inr

theorem HoldsMarks.exists_pullsBack (holds : HoldsMarks G W V) (base : G.HasBaseCurve P) (cover : V.IsCover G 𝓠) (pos : 0 < ε)
    (n : ℕ) : ∃ f : K →* Γ, PullsBack G W V f ε n := by
  have gen := cover.toGenerates
  obtain ⟨c, hc, small⟩ := exists_pos_mul_lt (lt_min pos (by positivity : 0 < (Fintype.card Γ : ℝ)⁻¹)) 50
  rw [lt_min_iff] at small
  obtain ⟨t, ht, tiny⟩ := exists_pos_mul_lt one_pos (15 * (Fintype.card Γ : ℝ) ^ 2)
  have le : c * t ≤ c := mul_le_of_le_one_right hc.le (by nlinarith [one_le_pow₀ (n := 2) (one_le_card Γ)])
  obtain ⟨h, M, marks, near⟩ := holds (c * t) (by positivity) n
  choose y hy near using near
  have cont (γ) : Continuous fun k => y γ k 0 := (hy γ).continuous.equicontinuous.continuous 0
  let F (φ γ : Γ) (g : K) : ℝ := relVal (y γ g⁻¹ 0) (M (φ⁻¹ * γ) 0)
  have hF (φ γ) : Continuous (F φ γ) := continuous_relVal.comp₂ ((cont γ).comp continuous_inv) continuous_const
  have closed (φ γ) : IsClosed {g | c ≤ F φ γ g} := isClosed_le continuous_const (hF φ γ)
  have few (φ γ) := mul_joint_le (c := c) (φ := φ) (S := ⊥) (S' := ⊥) marks (by positivity) (hy γ).congruent (near γ) (eventually_range n h)
    (closed φ γ) (fun g (hg : c ≤ relVal _ _) η hη θ hθ => (eventually_contact_small P (y γ g⁻¹ 0) (M (φ⁻¹ * γ) 0) hη hθ).mono fun p h d hd => by
      rw [contact_of_le le_rfl, lengthMod_eq, size_smul]
      linarith [h d hd, mul_le_mul_of_nonneg_right hg (mul_nonneg hθ.le (size_nonneg hd.1))])
    fun θ hθ => .of_forall fun p _ => by rw [contact_of_le le_rfl]; positivity
  have hU : IsOpen (⋂ φ, ⋃ γ, {g | c < F φ γ g}) := isOpen_iInter_of_finite fun φ => isOpen_iUnion fun γ => isOpen_lt continuous_const (hF φ γ)
  have two := exists_mul_of_joint_le (W := W) (e := Fintype.card Γ * (5 * t)) base cover hU (by linarith) fun φ =>
    (eventually_all.2 (few φ)).mono fun p few good => by
      rw [mul_assoc, ← nsmul_eq_mul]
      exact (joint_le_sum (s := .univ) hU.measurableSet (fun γ => (closed φ γ).measurableSet)
        (fun k hk => (mem_iUnion.1 (mem_iInter.1 hk φ)).imp fun γ (h : c < _) => ⟨Finset.mem_univ _, h.le⟩) φ).trans
        (Finset.sum_le_card_nsmul _ _ _ fun γ _ => le_of_mul_le_mul_left (by linarith [few γ good]) hc)
  let Near (a : ℝ) (k : K) (φ : Γ) : Prop := ∀ γ, dist (y γ k 0) (y (φ * γ) 1 0) ≤ a
  have shift (γ γ' k k' u) : dist (y γ (k * k') u) (y γ' k u) = dist (y γ k' 0) (y γ' 1 0) := by
    simpa using ((hy γ).mul_right k').dist_eq gen (hy γ') k u
  have mul {a b k k' φ φ'} (h : Near a k φ) (h' : Near b k' φ') : Near (b + a) (k * k') (φ * φ') := fun γ =>
    (dist_triangle _ (y (φ' * γ) k 0) _).trans (add_le_add ((shift ..).trans_le (h' γ)) (mul_assoc φ φ' γ ▸ h _))
  have most (g) (hg : g ∉ ⋂ φ, ⋃ γ, {g | c < F φ γ g}) : ∃ φ, Near (6 * c) g⁻¹ φ := by
    simp only [mem_iInter, mem_iUnion, mem_setOf_eq, not_forall, not_exists, not_lt, F] at hg
    obtain ⟨φ, hg⟩ := hg
    refine ⟨φ⁻¹, fun γ => (dist_triangle_right _ _ (M (φ⁻¹ * γ) 0)).trans ?_⟩
    rw [dist_eq_relVal_add_relVal]
    linarith [hg γ, near (φ⁻¹ * γ) 0, val_sub_val (y γ g⁻¹ 0) (M (φ⁻¹ * γ) 0), (hy γ).val_eq gen g⁻¹ 0,
      (abs_le.1 ((abs_val_sub_val_le ..).trans (near γ 0))).1, (abs_le.1 (marks.abs_val 0 trivial γ)).1,
      (abs_le.1 (marks.abs_val 0 trivial (φ⁻¹ * γ))).2]
  have all (k) : ∃ φ, Near (6 * c + 6 * c) k φ := by
    obtain ⟨a, ha, b, hb, eq⟩ := two k⁻¹
    rw [← inv_inv k, eq, mul_inv_rev]
    exact ⟨_, mul (most b hb).choose_spec (most a ha).choose_spec⟩
  have unique {a b k k' φ φ'} (h : Near a k φ) (h' : Near b k' φ') (bound : a + b + dist (y 1 k 0) (y 1 k' 0) ≤ 40 * c) : φ = φ' := by
    by_contra ne
    have h := h 1
    have h' := h' 1
    rw [mul_one] at h h'
    linarith [marks.le_relVal (u := 0) trivial ne, relVal_le_dist (M φ 0) (M φ' 0), near φ 0, near φ' 0,
      dist_triangle4 (M φ 0) (y φ 1 0) (y φ' 1 0) (M φ' 0), dist_comm (M φ 0) (y φ 1 0),
      dist_triangle4 (y φ 1 0) (y 1 k 0) (y 1 k' 0) (y φ' 1 0), dist_comm (y φ 1 0) (y 1 k 0)]
  choose f hf using all
  refine ⟨.mk' f fun a b => unique (hf _) (mul (hf a) (hf b)) (by rw [dist_self]; linarith),
    ((IsLocallyConstant.iff_eventually_eq f).2 fun k => (Metric.tendsto_nhds.1 ((cont 1).tendsto k) c hc).mono fun k' h =>
      unique (hf k') (hf k) (by linarith)).continuous, h, M, marks.mono (by linarith), y 1, hy 1, fun k u => ?_⟩
  have := (shift 1 _ 1 k u).trans_le (hf k 1)
  rw [one_mul, mul_one] at this
  exact (dist_triangle ..).trans ((add_le_add this (near _ u)).trans (by linarith))

theorem isClopen_comp (cont : Continuous f) (R : Γ → Prop) : IsClopen {k | R (f k)} := (isClopen_discrete {γ | R γ}).preimage cont

variable (V W) in
def Agrees (q : Filter ℕ) (f : K →* Γ) (ε : ℝ) : Prop :=
  ∀ φ, ∀ᶠ p : ℕ in q, law.Good p → joint W V p {k | f k ≠ φ} φ ≤ ε * log p

variable (G V W) in
theorem exists_agrees (pos : 0 < ε) : ∃ e > (0 : ℝ), ∀ {f n q}, PullsBack G W V f e n → q = atTop ∨ q = pure n →
    (∀ y : K → ℝ → G.Sub, V.IsCoverFun y → V.Congruent q y) → Agrees W V q f ε := by
  obtain ⟨c, hc, eq⟩ : ∃ c > 0, (Fintype.card Γ : ℝ)⁻¹ = 2 * c := ⟨(Fintype.card Γ : ℝ)⁻¹ / 2, by positivity, by ring⟩
  obtain ⟨t, ht, few⟩ := exists_pos_mul_lt pos (Fintype.card Γ)
  obtain ⟨e, he, small⟩ := exists_pos_mul_lt (lt_min hc (mul_pos hc ht)) 5
  rw [lt_min_iff] at small
  refine ⟨e, he, fun {f n q} ⟨cont, h, M, marks, y, hy, near⟩ which congruent φ => ?_⟩
  have each (ψ) (ne : ψ ≠ φ) := mul_joint_le (c := c) (φ := φ) (γ := 1) (S := M ψ⁻¹ 0) (S' := M φ⁻¹ 0) marks he (congruent y hy)
    (by simpa using near 1) (by rcases which with rfl | rfl; exacts [eventually_range n h, .inl le_rfl])
    (isClopen_comp cont (· = ψ)).isClosed
    (fun g (hg : f g = ψ) η hη θ hθ => .of_forall fun p d hd => by
      have hδ := smul_nonneg hθ.le hd.1
      have a := (relVal_le_dist' ..).trans (near g⁻¹ 0)
      rw [map_inv, hg] at a
      have b : c + relVal (M ψ⁻¹ 0) (y g⁻¹ 0) ≤ relVal (M ψ⁻¹ 0) (M φ⁻¹ 0) := by
        linarith [marks.le_relVal (u := 0) trivial (inv_injective.ne ne)]
      rw [mul_one, contact, ← size_smul]
      linarith [lengthMod_triangle (θ • d) (M ψ⁻¹ 0) (y g⁻¹ 0) (M φ⁻¹ 0), lengthMod_le hδ (M ψ⁻¹ 0) (y g⁻¹ 0),
        mul_le_mul_of_nonneg_left b (size_nonneg hδ), (by positivity : 0 ≤ η * (θ * log p))])
    fun θ hθ => by
      rcases which with rfl | rfl
      · exact (eventually_contact_small P _ _ he hθ).mono fun p h _ => h _ ⟨P.nonneg p, le_rfl⟩
      · exact fun good => marks.contact_le n good le_rfl 0 trivial θ hθ _ _ (inv_injective.ne ne)
  classical
  filter_upwards [(eventually_all_finset (Finset.univ.erase φ)).2 fun ψ h => each ψ (Finset.ne_of_mem_erase h)] with p each good
  have lp := log_prime_pos good.1
  refine (joint_le_sum (s := Finset.univ.erase φ) (isClopen_comp cont (· ≠ φ)).isOpen.measurableSet
    (fun ψ => (isClopen_comp cont (· = ψ)).isOpen.measurableSet) (fun k hk => ⟨f k, by simpa using hk, rfl⟩) φ).trans
    ((Finset.sum_le_card_nsmul _ _ (t * log p) fun ψ h => le_of_mul_le_mul_left ?_ hc).trans ?_)
  · linarith [each ψ h good, mul_le_mul_of_nonneg_right small.2.le lp.le]
  · grw [nsmul_eq_mul, ← mul_assoc, ← few.le, Finset.card_le_univ]

theorem Agrees.unique (base : G.HasBaseCurve P) (cover : V.IsCover G 𝓠) (h : Agrees W V atTop f ε) (h' : Agrees W V atTop f' ε)
    (cont : Continuous f) (cont' : Continuous f') (small : 6 * Fintype.card Γ * ε < 1) : f = f' := by
  ext k
  have hU := isOpen_ne_fun cont cont'
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_mul_of_joint_le (W := W) (e := 2 * ε) base cover hU (by linarith) (fun φ =>
    ((h φ).and (h' φ)).mono fun p h good => by
      refine (joint_le_sum (s := .univ) (D := fun b : Bool => cond b {k | f k ≠ φ} {k | f' k ≠ φ}) hU.measurableSet
        (Bool.forall_bool.2 ⟨(isClopen_comp cont' (· ≠ φ)).isOpen.measurableSet, (isClopen_comp cont (· ≠ φ)).isOpen.measurableSet⟩)
        (fun k hk => (Ne.ne_or_ne φ hk).elim (⟨true, Finset.mem_univ _, ·⟩) (⟨false, Finset.mem_univ _, ·⟩)) φ).trans ?_
      rw [Fintype.sum_bool]
      exact (add_le_add (h.1 good) (h.2 good)).trans_eq (by ring)) k
  rw [map_mul, map_mul, not_not.1 ha, not_not.1 hb]

theorem HoldsMarks.exists_hom (holds : HoldsMarks G W V) (base : G.HasBaseCurve P) (cover : V.IsCover G 𝓠) :
    ∃ f : K →* Γ, ∀ ε > (0 : ℝ), ∀ n, PullsBack G W V f ε n := by
  obtain ⟨t, ht, small⟩ := exists_pos_mul_lt one_pos (6 * (Fintype.card Γ : ℝ))
  obtain ⟨e, he, agrees⟩ := exists_agrees G W V ht
  obtain ⟨f, h⟩ := holds.exists_pullsBack base cover he 0
  refine ⟨f, fun ε pos n => ?_⟩
  obtain ⟨f', h'⟩ := holds.exists_pullsBack base cover (lt_min he pos) n
  rw [(agrees h (.inl rfl) fun _ h => h.congruent).unique base cover
    (agrees (h'.mono (min_le_left ..)) (.inl rfl) fun _ h => h.congruent) h.1 h'.1 small]
  exact h'.mono (min_le_right ..)

theorem Agrees.norm_le (h : Agrees W V q f ε) (cont : Continuous f) (γ : Γ) :
    ∀ᶠ p : ℕ in q, law.Good p → ‖V.above p (f ⁻¹' {γ}) - W.above p {γ}‖ ≤ Fintype.card Γ * ε * log p := by
  classical
  filter_upwards [eventually_all.2 h] with p h good
  have m (R : Γ → Prop) := (isClopen_comp cont R).isOpen.measurableSet
  have m' : MeasurableSet (f ⁻¹' {γ}) := m (· = γ)
  have a := size_above_le_sum (V := V) (W := W) good m'
  have b : joint W V p (f ⁻¹' {γ}) γ + joint W V p {k | f k ≠ γ} γ = size (W.above p {γ}) := by
    simp only [joint, inf_comm _ (W.above p {γ}), ← size_add]
    exact congrArg size (V.inf_above_add_inf_compl ⟨place_nonneg W p γ, place_le W good γ⟩ m')
  have c : ∑ φ ∈ Finset.univ.erase γ, joint W V p (f ⁻¹' {γ}) φ ≤ ∑ φ ∈ Finset.univ.erase γ, joint W V p {k | f k ≠ φ} φ :=
    Finset.sum_le_sum fun φ hφ => size_mono (inf_le_inf_right _ (V.above_mono p m' (m (· ≠ φ)) fun k (hk : f k = γ) =>
      hk.trans_ne (Finset.ne_of_mem_erase hφ).symm))
  have d := Finset.sum_le_card_nsmul .univ _ _ fun φ _ => h φ good
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ γ)] at a d
  rw [Finset.card_univ, nsmul_eq_mul] at d
  rw [norm_sub_rev, norm_eq_size_abs, ← sup_sub_inf_eq_abs_sub, size_sub]
  linarith [size_sup_add_size_inf (V.above p (f ⁻¹' {γ})) (W.above p {γ}), joint.eq_1 W V p (f ⁻¹' {γ}) γ]

end Galois

end FontaineMazurTheory.Monodromy
