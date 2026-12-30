import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.Families

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open Submodule (span subset_span span_le)
open scoped Pointwise ENNReal

variable {K F₁ F ι σ : Type} [OpField K] [OpField F₁] [OpField F] [Consts K F₁] [Consts K F] [Consts F₁ F] [Fintype ι] {d N : ℕ} [NeZero d] {j : ℕ → ℕ} {t r : ℝ}
  {S S' : Finset ι}

local notation "x" => emb F₁ F

omit [Fintype ι] in
theorem Tower.Rk_le_of_close [Fintype σ] (X : Tower K F late σ d) {s : ι → ℕ → F} {D : ι → σ → ℝ} (p : 0 ≤ r)
    (h : ∀ ε > 0, ∀ᶠ m in late, ∀ᶠ i in late,
      Close K ε (X.κ i * (r + ε)) (⋃ k ∈ S, tens {s k m} (X.pad (approx (D k) m) i)) (⋃ k ∈ S', tens {s k m} (X.pad (approx (D k) m) i))) :
    Rk (⨆ k ∈ S, X.im (.mk late (s k)) (D k)) (⨆ k ∈ S', X.im (.mk late (s k)) (D k)) ≤ .ofReal r := by
  rw [iSup_subtype', iSup_subtype']
  exact (X.Rk_le_iff (s := fun k : S => s k) (s' := fun k : S' => s k) (t := (D ·)) (t' := (D ·)) p).2 (by simpa only [row, iUnion_subtype] using h)

variable (X : Tower K F₁ late Unit d) (y : F₁ →ₒ F) (X₂ : Tower K F late (Fin 2) d)

def Tower.Governs (j : ℕ → ℕ) (D : ι → Fin 2 → ℝ) : Prop := ∀ (z : ι → ℕ → F) (S S' : Finset ι), ∀ r ≥ 0,
  (∀ ε > 0, ∀ᶠ m in late, ∀ᶠ i in late,
    Close K ε ((X.κ (j m) * X.κ i : ℕ) * (r + ε)) (⋃ k ∈ S, tens {z k m} (X.both y (D k) m (j m) i)) (⋃ k ∈ S', tens {z k m} (X.both y (D k) m (j m) i))) →
  Rk (⨆ k ∈ S, X₂.im (.mk late (z k)) (D k)) (⨆ k ∈ S', X₂.im (.mk late (z k)) (D k)) ≤ .ofReal (X₂.v / (X.v * X.v) * r)

def Tower.Bounds (j : ℕ → ℕ) (D : Fin 2 → ℝ) : Prop := ∀ ε > 0, ∀ᶠ m in late, ∀ᶠ i in late,
  Close K ε ((X.κ (j m) * X.κ i : ℕ) * (X.len (const _ (D 0)) * X.len (const _ (D 1)) + ε)) (od '' X.both y D m (j m) i) ∅

variable {X y X₂} (h : IsSquare K y)

theorem Tower.Bounds.split {T : Fin 2 → ℝ} (b : X.Bounds y j T) {z : ι → ℕ → F} {D : ι → Fin 2 → ℝ} (s : ∀ k, X.Sends y j (z k) (D k) T) (S : Finset ι) :
    ∃ r ∈ Icc 0 (X.len (const _ (T 0)) * X.len (const _ (T 1))), ∀ ε > 0, ∀ᶠ m in late, ∀ᶠ i in late,
      Close K ε ((X.κ (j m) * X.κ i : ℕ) * (r + ε)) (⋃ k ∈ S, tens {z k m} (X.both y (D k) m (j m) i)) ∅ ∧
      Close K ε ((X.κ (j m) * X.κ i : ℕ) * (X.len (const _ (T 0)) * X.len (const _ (T 1)) - r + ε)) (od '' X.both y T m (j m) i)
        (⋃ k ∈ S, tens {z k m} (X.both y (D k) m (j m) i)) := by
  have pV := mul_nonneg (X.len_nonneg (const _ (T 0))) (X.len_nonneg (const _ (T 1)))
  rw [Bounds] at b; generalize X.len _ * X.len _ = V at b pV
  let A (q : ℕ × ℕ) := ⋃ k ∈ S, tens {z k q.1} (X.both y (D k) q.1 (j q.1) q.2)
  let κ (q : ℕ × ℕ) := X.κ (j q.1) * X.κ q.2
  have one (ε) (p : 0 < ε) : ∃ r ∈ Icc 0 V, ∀ᶠ q in iteratedPairUltrafilter, Close K ε (κ q * (r + ε)) (A q) ∅ ∧ Close K ε (κ q * (V - r + ε)) (od '' X.both y T q.1 (j q.1) q.2) (A q) := by
    have e : 0 < ε / 4 := by positivity
    obtain ⟨η, pη, small⟩ := exists_pos_mul_lt e S.card
    have : ∀ᶠ q in iteratedPairUltrafilter, ∃ r : Icc 0 V, Close K ε (κ q * (r + ε / 2)) (A q) ∅ ∧ Close K ε (κ q * (V - r + ε / 2)) (od '' X.both y T q.1 (j q.1) q.2) (A q) := by
      refine eventually_pair_iff_eventually_eventually.2 ?_
      filter_upwards [b _ e, eventually_all.2 (s · η pη)] with m b s
      filter_upwards [b, eventually_all.2 s] with i b s
      obtain ⟨z, u, n, l⟩ := (Close.of_excess (Nat.cast_nonneg _) ((excess_biUnion S ..).trans_lt
        ((Finset.sum_le_card_nsmul _ _ η fun k _ => s k).trans_lt (by simpa using small)))).union.trans b
      rw [union_comm, Submodule.span_union, Rk.sup_left, Submodule.span_empty, bot_sup_eq] at l
      obtain ⟨f₁, f₂⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top l)
      replace l := ENNReal.toReal_le_of_le_ofReal z l
      have pos : (0 : ℝ) < κ (m, i) := Nat.cast_pos.2 (mul_pos (X.κ_pos _) (X.κ_pos _))
      rw [ENNReal.toReal_add f₁ f₂, ← mul_add, ← div_le_iff₀' pos, add_div] at l
      have this {a : ℝ≥0∞} (f : a ≠ ∞) : 0 ≤ a.toReal / κ (m, i) ∧ a ≤ .ofReal (κ (m, i) * (a.toReal / κ (m, i))) :=
        ⟨by positivity, by rw [mul_div_cancel₀ _ pos.ne', ENNReal.ofReal_toReal f]⟩
      obtain ⟨p₁, l₁⟩ := this f₁; obtain ⟨p₂, l₂⟩ := this f₂
      generalize (Rk _ (ideal K u)).toReal / _ = a at l p₁ l₁
      refine ⟨⟨min a V, le_min p₁ pV, min_le_right ..⟩, Close.weaken (r := κ (m, i) * a) ⟨by positivity, u, n, by rwa [Submodule.span_empty, bot_sup_eq]⟩ (by linarith) ?_,
        Close.weaken ⟨by positivity, u, n, l₂⟩ (by linarith) ?_⟩ <;> refine mul_le_mul_of_nonneg_left ?_ pos.le
      exacts [sub_le_iff_le_add.1 (le_min (by linarith) (by linarith)), by linarith [min_le_left a V]]
    obtain ⟨r, k⟩ := this.choice
    obtain ⟨c, -, t⟩ := isCompact_univ.ultrafilter_le_nhds (iteratedPairUltrafilter.map r) (by simp)
    refine ⟨c, c.2, (k.and (Metric.tendsto_nhds.1 t _ (half_pos p))).mono fun q ⟨k, l⟩ => ?_⟩
    obtain ⟨a, b⟩ := abs_sub_lt_iff.1 (show |(r q).1 - c.1| < _ from l)
    exact ⟨k.1.weaken le_rfl (by gcongr _ * ?_; linarith), k.2.weaken le_rfl (by gcongr _ * ?_; linarith)⟩
  choose r m k using fun n : ℕ => one _ (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨c, t⟩ := Model.exists_tendsto m
  refine ⟨c, isClosed_Icc.mem_of_tendsto t (.of_forall m), fun ε p => ?_⟩
  obtain ⟨n, a, l⟩ := (((tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop).eventually_le_const (half_pos p)).and
    (Metric.tendsto_nhds.1 t _ (half_pos p))).exists
  obtain ⟨l, l'⟩ := abs_sub_lt_iff.1 l
  exact (eventually_pair_iff_eventually_eventually.1 (k n)).mono fun _ k => k.mono fun _ k =>
    ⟨k.1.weaken (by linarith) (by gcongr _ * ?_; linarith), k.2.weaken (by linarith) (by gcongr _ * ?_; linarith)⟩

include h

theorem IsSquare.bounds (X : Tower K F₁ late Unit d) (D) : ∀ᶠ j in fast, X.Bounds y j D := eventually_fast (fun _ => h.dim X D) fun _ _ _ _ l k => k.mono fun _ k => k.wider l

theorem IsSquare.governs [Serves K F] (up : X₂.Above (h.mixed X)) (D : ι → Fin 2 → ℝ) : ∀ᶠ j in fast, X.Governs y X₂ j D := by
  have v := X.v_pos; have v₂ := X₂.v_pos
  refine (eventually_fast (fun ε p => .of_forall fun m => eventually_pair_iff_eventually_eventually.1 (up.uniform (fun k => approx (D k) m) p)) fun _ _ _ _ l k =>
    k.mono fun _ k => k.mono fun _ k g S S' δ r c => (k g S S' δ r c).weaken (by gcongr) (by gcongr)).mono fun j u z S S' r p l =>
      X₂.Rk_le_of_close (by positivity) fun ε e => ?_
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt e (X₂.v / (X.v * X.v) + 2 * S.card)
  filter_upwards [u η q, l η q] with m u l
  obtain ⟨i, u, l⟩ := (u.and l).exists
  refine u.mono fun _ u => (u (z · m) S S' _ _ l).weaken (by linarith [show 0 ≤ X₂.v / (X.v * X.v) * η by positivity]) (mul_le_mul_of_nonneg_left ?_ (by simp))
  change X₂.v / (X.v * X.v) * _ + _ ≤ _
  linarith [show 0 ≤ S.card * η by positivity]

variable {P : ℕ → F} {a : ℕ → F₁} {D : ι → Fin 2 → ℝ} {P' z : ι → ℕ → F} {ζ : ι → ℕ → F₁}

theorem IsSquare.Rk_le (slice : X.IsSlice y j N t P a) (pos : 0 < N) (gen : ∀ k, X.Spans y j N (D k 0) (P' k))
    (rep : ∀ k, Represents (fun m => X.κ (j m) * N) P a (P' k) (z k) (ζ k)) (p : 0 ≤ r)
    (l : ∀ ε > 0, ∀ᶠ m in late, ∀ᶠ i in late,
      Close K ε ((X.κ (j m) * X.κ i : ℕ) * (r + ε)) (⋃ k ∈ S, tens {z k m} (X.both y (D k) m (j m) i)) (⋃ k ∈ S', tens {z k m} (X.both y (D k) m (j m) i))) :
    Rk (⨆ k ∈ S, X.im (.mk late (ζ k)) (const _ (D k 1))) (⨆ k ∈ S', X.im (.mk late (ζ k)) (const _ (D k 1))) ≤ .ofReal ((N : ℝ)⁻¹ * r) := by
  refine X.Rk_le_of_close (by positivity) fun ε e => ?_
  obtain ⟨η, q, s₁, s₂⟩ : ∃ η > 0, η + (3 * Fintype.card ι + 1) * η < ε ∧ (N : ℝ)⁻¹ * η < ε :=
    (((Continuous.tendsto (by fun_prop) _).eventually_lt_const (by simpa)).and ((Continuous.tendsto (by fun_prop) _).eventually_lt_const (by simpa))).exists_gt
  filter_upwards [l η q, slice.fix, slice.rich η q, eventually_all.2 (gen · η q), eventually_all.2 (rep · η q)] with m l fix rich gen rep
  refine l.mono fun i l => (stage h.x_emb (a := od (a m)) (P := od (P m)) (r := X.κ i * ((N : ℝ)⁻¹ * r + (N : ℝ)⁻¹ * η)) (mul_pos (X.κ_pos _) pos) (fun _ => X.finite ..)
    (by rw [norm_hom]; exact rich.move _) (by rw [map_oddEmbedding, ← map_mul, fix.2]) gen rep (l.weaken le_rfl (le_of_eq (by push_cast; field_simp)))).weaken s₁.le (by gcongr)

theorem IsSquare.exists_len {n : ℕ} {T : ℝ} {D : Fin n → Fin 2 → ℝ} {P' z : Fin n → ℕ → F} {ζ : Fin n → ℕ → F₁} (slice : X.IsSlice y j N t P a) (pos : 0 < N)
    (gov : X.Governs y X₂ j (Matrix.vecCons ![t, T] D)) (b : X.Bounds y j ![t, T]) (gen : ∀ k, X.Spans y j N (D k 0) (P' k))
    (rep : ∀ k, Represents (fun m => X.κ (j m) * N) P a (P' k) (z k) (ζ k)) (s : ∀ k, X.Sends y j (z k) (D k) ![t, T])
    (total : Rk (X.im (.mk late (od <| a ·)) (const _ T)) ⊥ = .ofReal ((N : ℝ)⁻¹ * (X.len (const _ t) * X.len (const _ T)))) :
    ∃ r, Rk (X₂.image (fun k => .mk late (z k)) D) ⊥ = .ofReal (X₂.v / (X.v * X.v) * r) ∧
      Rk (X.image (fun k => .mk late (ζ k)) fun k => const _ (D k 1)) ⊥ = .ofReal ((N : ℝ)⁻¹ * r) := by
  have v := X.v_pos; have v₂ := X₂.v_pos
  obtain ⟨r, i, l⟩ := b.split (z := Matrix.vecCons 1 z) (D := Matrix.vecCons ![t, T] D) (Fin.cases .one s) (Finset.univ.image Fin.succ)
  have both {S S' r} (p) (l) := And.intro (gov (Matrix.vecCons 1 z) S S' r p l) <| h.Rk_le (P' := Matrix.vecCons P P') (ζ := Matrix.vecCons (od <| a ·) ζ) slice pos
    (Fin.cases slice.spans gen) (Fin.cases (.of_eq (slice.fix.mono fun m e => ⟨dvd_rfl, by simp [← map_mul, e.2]⟩)) rep) p l
  obtain ⟨a₂, a₁⟩ := both (S := Finset.univ.image Fin.succ) (S' := ∅) i.1 fun ε p => (l ε p).mono fun _ k => k.mono fun _ k => k.1.subset le_rfl (empty_subset _)
  obtain ⟨b₂, b₁⟩ := both (S := {0}) (S' := Finset.univ.image Fin.succ) (sub_nonneg.2 i.2) fun ε p => (l ε p).mono fun _ k => k.mono fun _ k =>
    k.2.subset (by rw [Finset.set_biUnion_singleton]; exact one_tens.le) le_rfl
  simp only [Finset.iSup_finset_image, Finset.iSup_singleton, Finset.mem_univ, iSup_true, Finset.notMem_empty, iSup_false, iSup_bot, Matrix.cons_val_succ,
    Matrix.cons_val_zero, Matrix.cons_val_one] at a₁ a₂ b₁ b₂ i
  have eq {M : Type} [AddCommGroup M] [Module (Values K)ᵐᵒᵖ M] {A B : Submodule (Values K)ᵐᵒᵖ M} {c V : ℝ} (p : 0 ≤ c) (i : r ∈ Icc 0 V)
      (a : Rk A ⊥ ≤ .ofReal (c * r)) (b : Rk B A ≤ .ofReal (c * (V - r))) (e : Rk B ⊥ = .ofReal (c * V)) : Rk A ⊥ = .ofReal (c * r) := a.antisymm <| by
    rw [show c * r = c * V - c * (V - r) by ring, ENNReal.ofReal_sub _ (mul_nonneg p (sub_nonneg.2 i.2)), tsub_le_iff_left, ← e]
    exact (Rk.triangle B A ⊥).trans (add_le_add b le_rfl)
  refine ⟨r, eq (by positivity) i a₂ b₂ ?_, eq (by positivity) i a₁ b₁ total⟩
  rw [map_one, X₂.im_one, X₂.Rk_Γ]
  exact congrArg _ (by simp [Tower.len]; field_simp)

end FormsAsCovers.Blur.True
