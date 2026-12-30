import Gln.Reciprocity.FontaineMazur.DeRham.Sections.RiemannRoch.Limit
import Gln.Reciprocity.FontaineMazur.DeRham.Sections.RiemannRoch.ConvergenceRate

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice RealFiltration
open scoped BigOperators

namespace FontaineMazurTheory.DeRham

open Cover Fibres

variable {Λ : DepthSpace} {E W B : Bundle Λ} [IsSpace W] {ι : Type*} {P : PrimeDepths Λ} {s : Finset ι} {a : ι → ℝ} {d : ℝ}

section Far

variable {K : Type} [Group K] [SheetGroup K] {law : FrobeniusLaw K} {V : Cover.Places P law} {S : (Pt K → ℝ) → E.Sub}
  {D : ι → Pt K → ℝ} {y : ι → RealFiltration W.Sub} {L : Pt K → ℝ}

theorem IsMarked.farRank_nonpos (m : IsMarked s D y a) (h : IsWeakCurve V d S) (t : Tensor E W B) (X : Scales ℕ) [X.IsFar]
    [law.Along X] (hL : IsDivisor L) (avoids : ∀ i ∈ s, ∀ x, L x = 0 ∨ D i x = 0) :
    X.farRank d S t (t.left (S L) ⊓ s.inf fun i => condition t S (D i) (y i)) ((farLat X V s D y).hn.step (deg L - d)) ≤ 0 :=
  Dimension.farRank_nonpos m h t X hL avoids

theorem IsMarked.val_eq_far (m : IsMarked s D y a) (h : IsWeakCurve V d S) (t : Tensor E W B) (X : Scales ℕ) [X.IsFar]
    [law.Along X] (hL : IsDivisor L) (avoids : ∀ i ∈ s, ∀ x, L x = 0 ∨ D i x = 0) (room : ∑ i ∈ s, a i * deg (D i) ≤ d) :
    d * val (t.left (S L) ⊓ s.inf fun i => condition t S (D i) (y i)) =
      slopeExcess (farLat X V s D y).deg ⊥ ⊤ (deg L - d) := Dimension.val_eq m h t X hL avoids room

end Far

variable {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] {V : PlaceDepths P (Primes.ramified F) (Primes.law F)}
  {S : (Pt Gal(F/ℚ) → ℝ) → E.Sub} {L : Pt Gal(F/ℚ) → ℝ} {b M : ℝ} {z : Marking Gal(F/ℚ) W} {u r : ι → ℝ}

variable {y : ι → Gal(F/ℚ) → RealFiltration W.Sub}

omit [IsSpace W] [IsGalois ℚ F] in
theorem IsStep.mem_of_hasSize (step : IsStep b z s u r y) (size : HasSize b M z) (nonpos : ∀ v κ, z v κ ≤ const 0) :
    ∀ j ∈ s, 0 ≤ M ∧ ∀ κ, y j κ ∈ Icc (const (-M)) (const 0) := fun _ hj =>
  ⟨size.nonneg, fun κ => step.eq_middle hj ▸ ⟨(size.isBounded _ κ).1, nonpos _ κ⟩⟩

omit [IsSpace W] [IsGalois ℚ F] in
theorem IsStep.sum_mul_le (step : IsStep b z s u r y) (one : 1 ≤ M)
    (within : ∀ j ∈ s, log b - log M ≤ u j ∧ u j + r j ≤ log b) : ∑ j ∈ s, M * r j ≤ M ^ 2 := by
  rw [← Finset.mul_sum, sq]
  gcongr
  linarith [step.sum_le (sub_le_self _ (log_nonneg one)) within, log_le_sub_one_of_pos (one_pos.trans_le one)]

theorem IsStep.abs_val_sub_le {C : ℕ} {γ M' x : ℝ} (step : IsStep b z s u r y) (fibres : HasFibres V W C γ)
    (h : IsWeakCurve V.toPlaces d S) (t : Tensor E W B) (size : HasSize b M z) (nonpos : ∀ v κ, z v κ ≤ const 0)
    (within : ∀ j ∈ s, log b - log M ≤ u j ∧ u j + r j ≤ log b) (two : 2 ≤ M) (hγ : γ ≤ M) (room : M ^ 2 ≤ d)
    (hL : IsDivisor L) (avoids : ∀ x, x.u ∈ Ico (log b - log M) (log b) → L x = 0) (le : M ≤ M') (far : M' ^ (2 * C) ≤ exp x) :
    |d * val (t.left (S L) ⊓ s.inf fun j => sections t S (Ico (u j) (u j + r j)) (y j)) -
      𝔼 κ, meanAbove (eta V b z x κ) (deg L - d)| ≤ 1 / M' :=
  Roch.abs_limit_sub_le fibres (size.mono step.scale_pos.le (by linarith) le) step.scale_pos (by linarith) (hγ.trans le) far
    (step.tendsto_meanAbove h t (step.mem_of_hasSize size nonpos) hL
      (fun j hj x hx => avoids x (Ico_subset_Ico (within j hj).1 (within j hj).2 hx))
      ((step.sum_mul_le (by linarith) within).trans room))

omit [IsSpace W] [IsGalois ℚ F] in
theorem IsStep.extend {x ρ : ℝ} (step : IsStep b z s u r y) (pos : 0 < ρ) (below : ∀ j ∈ s, u j + r j ≤ log b + x)
    (w : Gal(F/ℚ) → RealFiltration W.Sub) :
    IsStep b (Roch.extend z x ρ w) s.insertNone (·.elim (log b + x) u) (·.elim ρ r) (·.elim w y) := by
  refine ⟨step.scale_pos, Finset.forall_mem_insertNone.2 ⟨pos, step.pos⟩, ?_,
    Finset.forall_mem_insertNone.2 ⟨fun v hv => if_pos ?_, fun j hj v hv => (if_neg fun h => ?_).trans (step.eq j hj v hv)⟩,
    fun v out => ?_⟩
  · have key j (hj : some j ∈ s.insertNone) : Disjoint (Ico (u j) (u j + r j)) (Ico (log b + x) (log b + x + ρ)) :=
      disjoint_left.2 fun _ h h' => by linarith [h.2, h'.1, below j (Finset.some_mem_insertNone.1 hj)]
    rintro (_ | i) hi (_ | j) hj ne
    exacts [(ne rfl).elim, (key j hj).symm, key i hi,
      step.apart (Finset.some_mem_insertNone.1 hi) (Finset.some_mem_insertNone.1 hj) (mt (congrArg some) ne)]
  · dsimp at hv; exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  · dsimp at hv; linarith [h.1, hv.2, below j hj]
  · rw [Finset.forall_mem_insertNone] at out
    exact (if_neg fun h => out.1 (by dsimp; exact ⟨by linarith [h.1], by linarith [h.2]⟩)).trans (step.eq_zero v out.2)

omit [IsGalois ℚ F] in
theorem Roch.hasSize_extend {x ρ N : ℝ} {w : Gal(F/ℚ) → RealFiltration W.Sub} (size : HasSize b M z) (hb : 0 < b) (hx : 0 ≤ x)
    (hρ : ρ ≤ 1) (one : 1 ≤ M) (le : M + 2 ≤ N) (wide : log M + (x + 1) ≤ log N) (bd : ∀ κ, (w κ).IsBounded N)
    (ht : ∀ κ, HtLE (w κ) (b * exp (x + 1) * N)) : HasSize (b * exp (x + 1)) N fun v => Roch.extend z x ρ w (v + (x + 1)) := by
  have := log_nonneg one
  obtain ⟨J, card, same⟩ := size.jumps
  refine ⟨fun v out => (if_neg fun h => out ?_).trans (size.eq_zero _ fun h => out ?_), fun v κ => ?_, fun v κ => ?_,
    (insert x (insert (x + ρ) J)).image (· - (x + 1)), ?_, fun v v' le none => ?_⟩
  iterate 2 exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · rw [Roch.extend]; split_ifs
    exacts [bd κ, (size.isBounded _ κ).mono (by linarith)]
  · rw [Roch.extend]; split_ifs
    exacts [ht κ, (size.htLE _ κ).mono
      (mul_le_mul (le_mul_of_one_le_right hb.le (one_le_exp (by linarith))) (by linarith) size.nonneg (by positivity))]
  · grw [Finset.card_image_le, Finset.card_insert_le, Finset.card_insert_le]
    push_cast; linarith
  · simp only [Finset.forall_mem_image, Finset.forall_mem_insert, mem_Icc] at none
    refine if_congr ?_ rfl (same _ _ (by linarith) fun t ht h => none.2.2 t ht ⟨by linarith [h.1], by linarith [h.2]⟩)
    obtain ⟨h₁, h₂, -⟩ := none
    simp only [mem_Ico]
    clear * - h₁ h₂ le
    grind

theorem IsStep.tendsto_extend {x ρ A : ℝ} {w : Gal(F/ℚ) → RealFiltration W.Sub} (step : IsStep b z s u r y)
    (h : IsWeakCurve V.toPlaces d S) (t : Tensor E W B) (pos : 0 < ρ) (below : ∀ j ∈ s, u j + r j ≤ log b + x)
    (mem : ∀ j ∈ s, 0 ≤ a j ∧ ∀ κ, y j κ ∈ Icc (const (-a j)) (const 0)) (hA : 0 ≤ A) (hw : ∀ κ, w κ ∈ Icc (const (-A)) (const 0))
    (hL : IsDivisor L) (avoids : ∀ j ∈ s, ∀ v, v.u ∈ Ico (u j) (u j + r j) → L v = 0)
    (avoids' : ∀ v, v.u ∈ Ico (log b + x) (log b + x + ρ) → L v = 0) (room : A * ρ + ∑ j ∈ s, a j * r j ≤ d) (κ : Gal(F/ℚ)) :
    Tendsto (fun v => meanAbove (eta V b (Roch.extend z x ρ w) v κ) (deg L - d)) atTop
      (𝓝 (d * val (t.left (S L) ⊓ (s.inf fun j => sections t S (Ico (u j) (u j + r j)) (y j)) ⊓
        sections t S (Ico (log b + x) (log b + x + ρ)) w))) := by
  have inf (f : Option ι → B.Sub) : s.insertNone.inf f = (s.inf fun j => f (some j)) ⊓ f none :=
    eq_of_forall_le_iff fun _ => by rw [le_inf_iff, Finset.le_inf_iff, Finset.le_inf_iff, Finset.forall_mem_insertNone, and_comm]
  have := (step.extend pos below w).tendsto_meanAbove (a := fun j => j.elim A a) h t ?_ hL ?_ ?_ κ
  · simpa only [inf, ← inf_assoc, Option.elim] using this
  · simpa only [Finset.forall_mem_insertNone, Option.elim] using ⟨⟨hA, hw⟩, mem⟩
  · simpa only [Finset.forall_mem_insertNone, Option.elim] using ⟨avoids', avoids⟩
  · simpa only [Finset.sum_insertNone, Option.elim] using room

theorem exists_passing (C : ℕ) : ∃ C' : ℕ, ∀ {Λ : DepthSpace} {E W B : Bundle Λ} [IsSpace W] {ι : Type} {P : PrimeDepths Λ}
    {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] {V : PlaceDepths P (Primes.ramified F) (Primes.law F)}
    {S : (Pt Gal(F/ℚ) → ℝ) → E.Sub} {L : Pt Gal(F/ℚ) → ℝ} {b M d γ Γ ρ x : ℝ} {z : Marking Gal(F/ℚ) W} {s : Finset ι} {u r y},
    IsStep b z s u r y → HasFibres V W C γ → IsWeakCurve V.toPlaces d S → ∀ t : Tensor E W B, HasSize b M z →
    (∀ v κ, z v κ ≤ const 0) → (∀ j ∈ s, log b - log M ≤ u j ∧ u j + r j ≤ log b) → C' ≤ M → γ ≤ M → 2 * M ^ 2 ≤ d →
    IsDivisor L → (∀ x, log b - log M ≤ x.u → L x = 0) → 1 ≤ Γ → 0 < ρ → ρ * M ≤ 1 → ρ⁻¹ ^ C' ≤ exp x →
    (∀ p : ℕ, p.Prime → p ∉ Primes.ramified F → log p ∈ Icc x (C' * x) →
      𝔼 κ, mismatch V p (b * exp x / Γ) (eta V b z x κ) (fun g => eta V b z (x + log p) (g * κ)) ≤
        b * exp x / Γ * log p * ρ ^ 2) →
    d * relVal (t.left (S L) ⊓ s.inf fun j => sections t S (Ico (u j) (u j + r j)) (y j))
      (sections t S (Ico (log b + x) (log b + x + ρ)) fun κ =>
        Γ⁻¹.toNNReal • (eta V b z x κ).translate (d - deg L) ⊓ const 0) ≤ M ^ 4 * ρ ^ 2 := by
  obtain ⟨C₀, hC₀, spread⟩ := exists_spread
  refine ⟨4 * C + 40 + ⌈C₀⌉₊, ?_⟩
  intro Λ E W B _ ι P F _ _ _ V S L b M d γ Γ ρ x z s u r y step fibres h t size nonpos within large hγ room hL avoids hΓ pos
    short far near
  rcases le_total d (deg L) with empty | level
  · have := h.val_eq hL
    rw [max_eq_right (sub_nonpos.2 empty), mul_eq_zero_iff_left h.pos.ne'] at this
    rw [CompleteMetricLattice.eq_bot_of_val_nonpos this.le, BotHomClass.map_bot, bot_inf_eq, relVal_eq_zero_iff.2 bot_le, mul_zero]
    positivity
  push_cast at large near
  have hb := step.scale_pos
  have hC := C.cast_nonneg (α := ℝ)
  have ceil := Nat.le_ceil C₀
  have forty : 40 ≤ M := by linarith
  have one : 1 ≤ M := by linarith
  have inv : M ≤ ρ⁻¹ := by rwa [← one_div, le_div_iff₀' pos]
  have hρ : ρ ≤ 1 := (one_le_inv₀ pos).1 (one.trans inv)
  have power n (le : n ≤ 40) : ρ⁻¹ ^ n ≤ exp x := (pow_le_pow_right₀ (one.trans inv) (by omega)).trans far
  replace spread : Spread ρ x := spread pos <| calc
    (C₀ / ρ) ^ 20 ≤ (ρ⁻¹ / ρ) ^ 20 := by gcongr; linarith
    _ = ρ⁻¹ ^ 40 := by ring
    _ ≤ _ := power 40 le_rfl
  have logM := log_nonneg one
  have hx : log M + 1 ≤ x := exp_le_exp.1 <| le_trans (by
    rw [exp_add, exp_log (by linarith), sq]; gcongr; linarith [exp_one_lt_d9]) (power 2 (by norm_num))
  have double : exp x ≤ exp (2 * x) := exp_le_exp.2 (by linarith)
  have square : 1600 ≤ M ^ 2 := by grw [← forty]; norm_num
  have two : M ^ 2 ≤ exp (2 * x) := by grw [inv, power 2 (by norm_num), double]
  have succ : M + 2 ≤ exp (2 * x) := by linarith [mul_le_mul_of_nonneg_left forty (zero_le_one.trans one)]
  have weak : (Γ⁻¹.toNNReal : ℝ) ≤ 1 := by rw [Real.coe_toNNReal _ (by positivity)]; exact inv_le_one_of_one_le₀ hΓ
  have Cx := mul_nonneg hC (show 0 ≤ x by linarith)
  have between := Roch.expect_meanAbove_sub_le (V := V) (c := deg L - d) (x' := ((4 * C + 2) * x - 1) + (x + 1)) size hb one hΓ
    pos hρ spread (by linarith) (by linarith) fun p hp good mem => near p hp good
      ⟨mem.1, by linarith [mem.2, mul_nonneg (⌈C₀⌉₊.cast_nonneg (α := ℝ)) (show 0 ≤ x by linarith)]⟩
  rw [show (fun κ => Γ⁻¹.toNNReal • (eta V b z x κ).translate (d - deg L) ⊓ const 0) =
    fun κ => Roch.follow Γ (deg L - d) (eta V b z x κ) by simp only [Roch.follow, neg_sub]]
  set w := fun κ => Roch.follow Γ (deg L - d) (eta V b z x κ)
  have mem κ : w κ ∈ Icc (const (-M ^ 2)) (const 0) := by
    refine ⟨le_inf ?_ (Pairing.const_mono (by linarith)), inf_le_right⟩
    refine (((Roch.isBounded_eta V size hb one (spread.mono hρ le_rfl) κ).smul Γ⁻¹.toNNReal).mono
      (mul_le_of_le_one_left (sq_nonneg M) weak)).1.trans (smul_le_smul_of_le _ fun a => ?_)
    exact (eta V b z x κ).antitone_step (by linarith)
  have sized := Roch.hasSize_extend (w := w) size hb (show 0 ≤ x by linarith) hρ one succ (by rw [log_exp]; linarith)
    (fun κ => (isBounded_of_le (sq_nonneg M) (mem κ).1 (mem κ).2).mono two) fun κ =>
      ((((size.htLE_eta V IsSpace.dim_eq hb one x κ).translate _).smul _).inf (htLE_const 0)).mono (by
        rw [add_zero, mul_comm (4 * M ^ 4)]
        refine (mul_le_of_le_one_left (by positivity) weak).trans (mul_le_mul (by gcongr; linarith) ?_ (by positivity) (by positivity))
        refine le_trans ?_ ((power 5 (by norm_num)).trans double)
        rw [pow_succ' _ 4]; gcongr; linarith)
  have first := step.abs_val_sub_le (x := ((4 * C + 2) * x - 1) + (x + 1)) (M' := exp (2 * x)) fibres h t size nonpos within
    (by linarith) hγ (by linarith) hL (fun v hv => avoids v hv.1) (by linarith)
    (by rw [← exp_nat_mul, exp_le_exp]; push_cast; linarith)
  clear_value w
  have lim := step.tendsto_extend (x := x) (a := fun _ => M) h t pos (fun j hj => by linarith [within j hj])
    (step.mem_of_hasSize size nonpos) (sq_nonneg M) mem hL (fun j hj v hv => avoids v ((within j hj).1.trans hv.1))
    (fun v hv => avoids v (by linarith [hv.1]))
    (by linarith [step.sum_mul_le one within, mul_le_of_le_one_right (sq_nonneg M) hρ])
  have second := Roch.abs_limit_sub_le (x := (4 * C + 2) * x - 1) (c := deg L - d) fibres sized (by positivity) (by linarith)
    (by linarith) (by rw [← exp_nat_mul, exp_le_exp]; push_cast; linarith)
    fun κ => ((lim κ).comp (tendsto_atTop_add_const_right _ (x + 1) tendsto_id)).congr fun v =>
      congrArg (meanAbove · _) (eta_add V b _ v (x + 1) κ)
  simp only [← eta_add] at second
  have error : 1 / exp (2 * x) ≤ ρ ^ 2 := by
    rw [one_div]; exact inv_le_of_inv_le₀ (by positivity) (by grw [← inv_pow, power 2 (by norm_num), double])
  rw [relVal]
  linarith [le_of_abs_le first, neg_le_of_abs_le second, mul_le_mul_of_nonneg_right square (sq_nonneg ρ),
    mul_le_mul_of_nonneg_right square (sq_nonneg (M * ρ)), sq_nonneg ρ]

end FontaineMazurTheory.DeRham
