import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.KernelFormula.Lengths

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Formula
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand FormsAsCovers.Blur.True Diagonal Set
open QuaternionForms (Gauge)
open scoped ENNReal NNReal FormsAsCovers.Blur.True
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A} [NeZero (2 * frank n - 2)]
  (Q : HodgeSquare M) {γ : ℕ → V} (mem : ∀ i, (γ i).1 ∈ thetas n) {𝔎 ℒ H : Type} [Group 𝔎] [Group H] [Preorder ℒ] [OrderBot ℒ] [IsDirectedOrder ℒ] [Countable ℒ]
  {ι : H →* 𝔾} {C : ℝ} {c : ℝ≥0}
set_option maxHeartbeats 3200000

theorem macaulay (hom : M.X.geometry.Uniform (ℕ → 𝔾) C) (pos : 0 < c) : ∃ θ > (0 : ℚ), ∀ᶠ 𝓡 in (sections M.X.Lim).large,
    ∀ ⦃Λ : Type⦄ [Ring Λ] ⦃G 𝒢 m⦄ ⦃N : SubquotientModule₂ ℚ M.X.Lim Λ⦄, N.Thick 𝓡 G M.X.geometry.toSpace 𝒢 m →
      ∀ T T', T ≤ T' → (∀ g ∈ 𝒢, T' - T ≤ θ * (T - g)) → N.len G T' ≤ (1 + c) * N.len G T := by
  obtain ⟨C', lC, one⟩ := exists_bound C
  obtain ⟨θ, pθ, grows⟩ := (sized M.X (M.X.symmetric 𝔾).1 (M.X.symmetric 𝔾).2 hom lC one).grows pos
  exact ⟨θ, pθ, (eventually_comap.1 (grows .empty)).mono fun _ h _ _ _ _ _ _ thick => by simpa [ThickModuleData.quo_empty] using h ⟨thick⟩ rfl⟩

theorem macaulay_far (hom : M.X.geometry.Uniform (ℕ → 𝔾) C) (k : ℚ) : ∃ B : ℝ≥0, ∀ᶠ 𝓡 in (sections M.X.Lim).large,
    ∀ ⦃Λ : Type⦄ [Ring Λ] ⦃G 𝒢 m⦄ ⦃N : SubquotientModule₂ ℚ M.X.Lim Λ⦄, N.Thick 𝓡 G M.X.geometry.toSpace 𝒢 m →
      ∀ T T', T ≤ T' → (∀ g ∈ 𝒢, g ≤ T ∧ T' - T ≤ k * (T - g)) → N.len G T' ≤ B * N.len G T := by
  obtain ⟨C', lC, one⟩ := exists_bound C
  obtain ⟨k', le, B, grows⟩ := (sized M.X (M.X.symmetric 𝔾).1 (M.X.symmetric 𝔾).2 hom lC one).grows_far k
  exact ⟨B, (eventually_comap.1 (grows .empty)).mono fun _ h _ _ _ _ _ _ thick T T' l near => by
    simpa [ThickModuleData.quo_empty] using h ⟨thick⟩ rfl T T' l fun g m => (near g m).2.trans (mul_le_mul_of_nonneg_right le (sub_nonneg.2 (near g m).1))⟩

theorem total_eq {𝓒 : Cells n 𝔎 ℒ} {G : Type} [Group G] [MulSemiringAction G M.X.Lim] {ν τ 𝓢 Φ k t} (h : IsDirect Q mem true ν τ 𝓢 Φ) (holds : Holds 𝓒 𝓢 k)
    (nice : Nice G M.X.geometry C) (le : t + k ≤ τ) (N : ThickModuleData M.X.geometry.toSpace) (maps : 𝓢.Maps N.𝓡 Prod.snd Φ) (l T) :
    total Q mem 𝓒 𝓢 Φ N.G N.M l t T = ∑ i, N.quo (rel Φ t (𝓒.coset l i)) T := Finset.sum_congr rfl fun i _ =>
  .trans (by simp only [SubquotientModule₂.len, SubquotientModule₂.part]; erw [map_one (Q.square mem).fst]) ((toPush h).len_cut maps nice (by linarith [holds.pos]) (holds.coset i))

variable (𝔎 ι C) in
theorem upper (k : ℚ) : ∃ B : ℝ≥0, ∀ {ℒ : Type} [Preorder ℒ] [OrderBot ℒ] [IsDirectedOrder ℒ] [Countable ℒ] (𝓒 : Cells n 𝔎 ℒ) {K ρ κ}, IsLabelled Q mem 𝓒 ι C → (Q.square mem).IsSharp K (𝓒.set ⊥) ρ κ → 0 < ρ → 1 / 2 ≤ κ →
    ∀ᶠ b : ℚ in atTop, Always Q mem fun ν 𝓢 Φ 𝓡 => ∀ ⦃Λ : Type⦄ [Ring Λ] ⦃G 𝒢 m⦄ ⦃N : SubquotientModule₂ ℚ M.X.Lim Λ⦄, N.Thick 𝓡 G M.X.geometry.toSpace 𝒢 m →
      ↑𝒢 ⊆ Icc 0 (3 * b) → ∀ t ∈ Ioc 0 (k * b), ∀ T ∈ Icc (5 * b) (6 * b), ∀ ε > 0, ∀ᶠ l in atTop,
        total Q mem 𝓒 𝓢 Φ G N l t T ≤ .ofReal (ρ * ν / (Q.square mem).vol) * (B * N.len G (4 * b)) + ε := by
  obtain ⟨C', lC, one⟩ := exists_bound C
  let := sequences M ι
  by_cases geom : Sized (ℕ → H) M.X.geometry C' M.X.tower.v (2 * frank n - 2); swap
  · exact ⟨0, fun _ _ _ _ good => (geom (good.sized lC one)).elim⟩
  obtain ⟨k', two, B, grows⟩ := geom.grows_far 2
  obtain ⟨X, eX⟩ : ∃ X : ℝ≥0, (X : ℝ) = 3 * (((4 + 2 * |k|) * C' : ℚ) : ℝ) ^ (2 * frank n - 2) := ⟨⟨_, by positivity⟩, rfl⟩
  refine ⟨B * B * X, fun 𝓒 K ρ κ good sharp pρ half => ?_⟩
  obtain ⟨C₀, small⟩ := good.small
  obtain ⟨k₀, big, pk⟩ := exists_bound (2 * C₀)
  obtain ⟨K₀, lengths⟩ := exists_lengths sharp pρ one_half_pos half one_pos
  obtain ⟨K₁, lK, -⟩ := exists_bound K₀
  filter_upwards [eventually_ge_atTop k₀, eventually_ge_atTop (K₁ * C')] with b lb lb'
  have pb : 0 < b := by linarith
  filter_upwards [eventually_ge_atTop (k * b + k₀), eventually_small Q mem (ρ / (Q.square mem).vol * X) one_pos] with τ top tiny
  refine (eventually_holds Q mem 𝓒 (k := k₀) (by linarith)).mono fun 𝓢 holds ν Φ h => ?_
  have pr : 0 < ρ * ν / (Q.square mem).vol := div_pos (mul_pos pρ h.comes.pos) (Q.square mem).vol_pos
  have pv := geom.pv
  have key (t : Ioc 0 (k * b)) (T : Icc (5 * b) (6 * b)) := ((toPush h).exists_glued holds geom.toNice small big t.2.1.le (by linarith [t.2.2])).elim fun W glued =>
    System.bounded geom (good.moves h holds (by linarith) (by linarith [t.2.2]) glued) grows (by linarith) (show 4 * b < T by linarith [T.2.1]) (τ := b / C') (by positivity)
      (r := ρ * ν / (Q.square mem).vol * X) ((tiny h).trans_eq' (by ring)) <| by
      refine (lengths h holds glued t.2.1.le (by linarith [t.2.2]) _ (by positivity) (lK.trans (Rat.cast_le.2 ((le_div_iff₀ (by linarith)).2 lb')))).1.trans_lt ?_
      have pt := t.2.1
      have : (k₀ + b / C' + (t + k₀) / (1 / 2) : ℚ) ≤ (4 + 2 * |k|) * C' * (b / C') := by
        rw [mul_assoc, mul_div_cancel₀ _ (by positivity)]; nlinarith [div_le_self pb.le one, t.2.2, le_abs_self k]
      replace this : (k₀ + (b / C' : ℚ) + (t.1 + k₀) / (1 / 2) : ℝ) ≤ ((4 + 2 * |k|) * C' : ℚ) * (b / C' : ℚ) := by simpa using (Rat.cast_le (K := ℝ)).2 this
      rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity), mul_assoc _ (X : ℝ), mul_left_comm (X : ℝ), eX, mul_assoc 3, ← mul_pow]
      grw [this]; gcongr; norm_num
  simp only [← eventually_countable_forall] at key
  refine (eventually_comap.1 key).mono fun 𝓡 key maps Λ _ G 𝒢 m N thick sub t mt T mT ε pos =>
    (key ⟨thick⟩ rfl ⟨t, mt⟩ ⟨T, mT⟩ (fun g m => ⟨?_, ?_⟩) ε pos).mono fun l le => ?_
  · rw [mul_div_cancel₀ _ (by positivity)]; linarith [(sub m).2]
  · dsimp only; nlinarith [(sub m).2, mT.2]
  refine (total_eq Q mem h holds geom.toNice (by linarith [mt.2]) ⟨thick⟩ maps l T).trans_le (le.trans_eq ?_)
  rw [ThickModuleData.quo_empty, ENNReal.ofReal_mul pr.le, ENNReal.ofReal_coe_nnreal]; push_cast; ring

variable (𝔎 ι C) in
theorem lower (monomials : (Q.square mem).HasMonomials) (k : ℚ) {e₀ : ℚ} (pe : 0 < e₀) (pos : 0 < c) : ∃ e ∈ Ioc 0 e₀, ∃ w > (0 : ℚ), ∃ κ₀ < (1 : ℝ), ∃ β ∈ 𝓝 (1 : Label n),
    ∀ {ℒ : Type} [Preorder ℒ] [OrderBot ℒ] [IsDirectedOrder ℒ] [Countable ℒ] (𝓒 : Cells n 𝔎 ℒ) {K ρ κ}, IsLabelled Q mem 𝓒 ι C → 𝓒.set ⊥ ⊆ β → (Q.square mem).IsSharp K (𝓒.set ⊥) ρ κ → 0 < ρ → κ₀ ≤ κ →
    ∀ᶠ b : ℚ in atTop, ∀ t ∈ Icc b (k * b), ∀ T ∈ Icc (5 * b) (6 * b), Always Q mem fun ν 𝓢 Φ 𝓡 =>
      ∀ ⦃Λ : Type⦄ [Ring Λ] ⦃G 𝒢 m⦄ ⦃N : SubquotientModule₂ ℚ M.X.Lim Λ⦄, N.Thick 𝓡 G M.X.geometry.toSpace 𝒢 m → ↑𝒢 ⊆ Icc 0 (w * b) →
        ∀ μ > 0, (∀ s ∈ Icc (w * b) ((k + 7) * b), N.len G s ≤ μ) → ∀ᶠ l in atTop, .ofReal (ρ * ν / (Q.square mem).vol) * N.len G (t + T + e * b) ≤
          total Q mem 𝓒 𝓢 Φ G N l t T + .ofReal (ρ * ν / (Q.square mem).vol) * (c * μ) := by
  obtain ⟨C', lC, one⟩ := exists_bound C
  let := sequences M ι
  by_cases geom : Sized (ℕ → H) M.X.geometry C' M.X.tower.v (2 * frank n - 2); swap
  · exact ⟨e₀, ⟨pe, le_rfl⟩, 1, one_pos, 0, one_pos, _, univ_mem, fun _ _ _ _ good => (geom (good.sized lC one)).elim⟩
  obtain lt | pk := lt_or_ge k 1
  · exact ⟨e₀, ⟨pe, le_rfl⟩, 1, one_pos, 0, one_pos, _, univ_mem, fun _ _ _ _ _ _ _ _ _ => (eventually_gt_atTop 0).mono fun b p t m => by nlinarith [m.1, m.2]⟩
  obtain ⟨c₁, pc, lc⟩ : ∃ c₁ ∈ Ioc (0 : ℝ≥0) 1, 5 * c₁ ≤ c := ⟨min (c / 5) 1, ⟨by positivity, min_le_right ..⟩, by grw [min_le_left]; field_simp; rfl⟩
  obtain ⟨θ, pθ, forms⟩ := System.exists_hasForms geom.toNice pc.1
  obtain ⟨θ', pθ', grows⟩ := geom.grows pc.1
  obtain ⟨e, pe, le₀, leθ, le₁⟩ : ∃ e > 0, e ≤ e₀ ∧ e ≤ θ' ∧ e ≤ 1 := ⟨min e₀ (min θ' 1), by positivity, by simp⟩
  obtain ⟨α, pα, αe, αθ, αC⟩ : ∃ α > 0, 4 * α < e ∧ 2 * α < θ ∧ C' * α < 1 := Eventually.exists_gt <| by
    refine .and ?_ (.and ?_ ?_) <;> exact (Continuous.tendsto (by fun_prop) _).eventually_lt_const (by simp [*])
  obtain ⟨σ, pσ, eσ⟩ : ∃ σ > 0, C' * σ = α := ⟨α / C', by positivity, by field_simp⟩
  obtain ⟨η, pη, lη, loss⟩ : ∃ η > (0 : ℝ), η < 1 ∧ 6 * η * (k + 7) ^ (2 * frank n - 2) < c₁ * σ ^ (2 * frank n - 2) :=
    ((eventually_lt_nhds one_pos).and ((Continuous.tendsto (by fun_prop) _).eventually_lt_const (by have := pc.1; rw [mul_zero, zero_mul]; positivity))).exists_gt
  obtain ⟨z, pz, zα, above, below⟩ : ∃ z > (0 : ℚ), z < α ∧ (1 + z : ℝ) * (σ + 11 * z) ^ (2 * frank n - 2) < (1 + η) * σ ^ (2 * frank n - 2) ∧
      1 - η < ((1 - z : ℝ) * (1 - z)) ^ (2 * frank n - 2) := have := Rat.continuous_coe_real
    ((eventually_lt_nhds pα).and (((Continuous.tendsto (by fun_prop) _).eventually_lt_const (by simpa [pow_pos, pσ])).and
      ((Continuous.tendsto (by fun_prop) _).eventually_const_lt (by simpa)))).exists_gt
  obtain ⟨w, pw, ew⟩ : ∃ w > 0, w * k = z := ⟨z / k, by positivity, by field_simp⟩
  obtain ⟨β, nhd, trade⟩ := Square.exists_canTrade monomials (Rat.cast_pos.2 pw) true
  obtain ⟨N₀, trade⟩ := eventually_atTop.1 trade
  have half : (z : ℝ) ≤ 1 / 2 := by simpa using (Rat.cast_le (K := ℝ)).2 (show z ≤ 1 / 2 by linarith)
  refine ⟨e, ⟨pe, le₀⟩, α, pα, 1 - z, by simpa, β, nhd, fun 𝓒 K ρ κ good inside sharp pρ lκ => ?_⟩
  obtain ⟨C₀, small⟩ := good.small
  obtain ⟨k₀, big, pk₀⟩ := exists_bound (2 * C₀)
  obtain ⟨K₀, lengths⟩ := exists_lengths sharp pρ (by linarith) lκ (Rat.cast_pos.2 pz)
  obtain ⟨K₁, lK, pK⟩ := exists_bound K₀
  filter_upwards [eventually_gt_atTop 0, (tendsto_id.const_mul_atTop pz).eventually_ge_atTop k₀, (tendsto_id.const_mul_atTop pw).eventually_ge_atTop K₁,
    (tendsto_id.const_mul_atTop pσ).eventually_ge_atTop K₁, eventually_ge_atTop (4 * N₀ : ℚ)] with b pb b₁ b₂ b₃ b₄ t ⟨t₁, t₂⟩ T ⟨T₁, T₂⟩
  dsimp only [id] at b₁ b₂ b₃
  have scale {x y : ℚ} (l : x ≤ y) := mul_le_mul_of_nonneg_right l pb.le
  have wt : w * b ≤ w * t ∧ w * t ≤ z * b := ⟨by gcongr, by grw [t₂, ← mul_assoc, ew]⟩
  have s₁ := scale zα.le; have s₂ := scale αe.le; have s₃ := scale le₁; have pa := mul_pos pα pb
  obtain ⟨N, long, room, ⟨n₁, n₂⟩, n₃⟩ := exists_traded (t := t) pw (by nlinarith only [ew, pk, pw, zα, αe, le₁]) (by linarith [wt.1])
  obtain ⟨p, q, swaps, eq, eq'⟩ := exists_swaps (w := w) (N := N) (trade N (by qify; linarith) _ inside) (by positivity) room
  have n₄ : (1 + w) * N + 1 ≤ t := by linarith
  generalize t - N + w * N = t₀, (1 + w) * N + 1 = t' at n₁ n₂ n₃ n₄ eq eq'
  obtain ⟨x, px, lx, fits⟩ : ∃ x > (0 : ℚ), x < 1 ∧ x * ((k + 7) * b) ^ (2 * frank n - 2) < (σ * b) ^ (2 * frank n - 2) :=
    ((eventually_lt_nhds one_pos).and ((Continuous.tendsto (by fun_prop) _).eventually_lt_const (by rw [zero_mul]; positivity))).exists_gt
  obtain ⟨X, -, linear⟩ := exists_linear Q mem 𝓒 k₀ t (mul_pos pσ pb)
  filter_upwards [eventually_ge_atTop (t + k₀), eventually_ge_atTop (t₀ + k₀), eventually_ge_atTop (t + p.1.1 + k₀), eventually_small Q mem X (Rat.cast_pos.2 px),
    eventually_small Q mem (3 * ρ / (Q.square mem).vol) (Rat.cast_pos.2 px)] with τ top top₀ top₁ tiny tiny'
  filter_upwards [eventually_holds Q mem 𝓒 (k := k₀) (by linarith), Graded.eventually_mem (𝓐 := (Q.square mem).graded) (a := p.1) swaps.left.1,
    Graded.eventually_mem (𝓐 := (Q.square mem).graded) (a := q.1) swaps.right.1] with 𝓢 holds mp mq ν Φ h
  obtain ⟨W, glued⟩ := (toPush h).exists_glued holds geom.toNice small big (by linarith) top
  obtain ⟨W₀, glued₀⟩ := (toPush h).exists_glued holds geom.toNice small big (by linarith [wt.1]) top₀
  have pr : 0 < ρ * ν / (Q.square mem).vol := div_pos (mul_pos pρ h.comes.pos) (Q.square mem).vol_pos
  have pv := geom.pv; have pt₀ : 0 ≤ t₀ := by linarith [wt.1]
  have len₀ (s) (l : s ≥ σ * b) := lengths h holds glued₀ pt₀ top₀ s (by linarith) (lK.trans (Rat.cast_le.2 (b₃.trans l)))
  have key := System.sharp geom (good.moves h holds (by linarith) top glued) (good.moves h holds (by linarith) top₀ glued₀)
    (glued.embedsInTwist_of_glued (toPush h) holds geom.toNice small glued₀ swaps mp mq rfl eq eq' top top₀ top₁) (mul_pos pσ pb) (a := α * b) (T := T) (by rw [← mul_assoc, eσ])
    (by linarith [scale αC.le]) (by linarith [wt.2]) (by linarith) forms (by nlinarith only [scale αθ.le, pθ, T₁, pb]) ⟨px.le, lx.le⟩
    ((linear h holds glued le_rfl top).trans_le (by grw [tiny h])) fits pr ((tiny' h).trans_eq' (by ring)) pc ⟨pη, lη.le⟩
    (by push_cast; grw [mul_pow, mul_pow, ← mul_assoc, loss, mul_assoc]) ((len₀ _ le_rfl).1.trans ?_)
    (fun s l => by simpa using (len₀ s l).2 0 le_rfl (by grw [add_zero, lK]; exact Rat.cast_le.2 (by linarith [wt.1])))
    (le_trans ?_ ((lengths h holds glued (by linarith) top _ pa.le (lK.trans (Rat.cast_le.2 (by linarith [wt.1, wt.2])))).2 ((1 - z) * t : ℚ)
      (Rat.cast_nonneg.2 (mul_nonneg (by linarith) (by linarith))) (by grw [lK, ← Rat.cast_add, Rat.cast_le]; nlinarith only [wt.1, wt.2, b₂, t₁, pz])))
  · refine (eventually_comap.1 (key.and (grows .empty))).mono fun 𝓡 key maps Λ _ G 𝒢 m N thick sub μ pμ bound => ?_
    obtain ⟨key, grows⟩ := key ⟨thick⟩ rfl
    simp only [ThickModuleData.quo_empty] at key grows
    induction μ with
    | top => exact .of_forall fun _ => by simp [pos.ne', pr]
    | coe μ =>
    have := collect pc.1 (Real.toNNReal_pos.2 pr) (by simpa using pμ) (key sub) (bound _ ⟨by linarith [wt.2], by linarith⟩) (bound _ ⟨by linarith, by linarith⟩)
      (bound _ ⟨by linarith, by linarith⟩) <| grows _ (t + T + e * b) (by linarith) fun g m =>
        le_trans (by linarith [wt.2, scale leθ]) (mul_le_mul_of_nonneg_left (show b ≤ _ by linarith [wt.2, (sub m).2]) pθ'.le)
    rw [← liminf_add_const (F := atTop) _ _ (by isBoundedDefault) (by isBoundedDefault)] at this
    exact (eventually_lt_of_lt_liminf this).mono fun l lt => lt.le.trans (add_le_add (total_eq Q mem h holds geom.toNice top ⟨thick⟩ maps l T).ge (by grw [lc]; rfl))
  · have : (k₀ + (σ * b : ℚ) + (t₀ + k₀) / (1 - z) : ℝ) ≤ (σ + 11 * z) * b := by
      grw [← show (1 / 2 : ℝ) ≤ 1 - z by linarith]
      simpa using (Rat.cast_le (K := ℝ)).2 (show k₀ + σ * b + (t₀ + k₀) / (1 / 2) ≤ (σ + 11 * z) * b by linarith [wt.2])
    have pκ : (0 : ℝ) < 1 - z := by linarith
    grw [this, mul_pow, ← mul_assoc (1 + z : ℝ), above]; exact le_of_eq (congrArg _ (by push_cast; ring))
  rw [mul_assoc _ (1 - η), mul_left_comm (1 - η)]
  have pt : 0 < t' := by linarith [wt.2]
  have pκ : (0 : ℝ) < 1 - z := by linarith
  grw [below, ← mul_pow]; gcongr ENNReal.ofReal (_ * (_ * ?_ ^ _))
  have : (1 - z) * (1 - z) * (t' + α * b) ≤ α * b + (1 - z) * ((1 - z) * t) := by
    have : (1 - z) * (1 - z) ≤ 1 := by nlinarith only [pz, zα, αe, le₁]
    nlinarith only [this, n₄, pa, mul_self_nonneg (1 - z)]
  exact_mod_cast this

theorem exists_formula {𝓒 : Cells n 𝔎 ℒ} (h : IsLabelled Q mem 𝓒 ι C) {b : ℚ} (pb : 0 < b) (k : ℚ) (pos : 0 < c) :
    ∃ 𝓤 : Finset ℚ, 𝓤.Nonempty ∧ ↑𝓤 ⊆ Icc (5 * b) (6 * b) ∧ ∀ᶠ τ in atTop, ∀ᶠ 𝓢 in (Q.square mem).graded.large, ∀ ν Φ, IsDirect Q mem true ν τ 𝓢 Φ →
      ∀ t ∈ Ioc 0 k, ∃ f : ℚ → Formula M.X.Lim, (∀ T ∈ 𝓤, (f T).src ∈ Ioc 0 (7 * b) ∧ (f T).tgt ∈ Ioc 0 (7 * b)) ∧ (∀ T ∈ 𝓤, (f T).Over (sections _) T) ∧ ∀ᶠ 𝓡 in (sections M.X.Lim).large, 𝓢.Maps 𝓡 Prod.snd Φ →
        ∀ ⦃Λ : Type⦄ [Ring Λ] ⦃G m⦄ ⦃N : SubquotientModule₂ ℚ M.X.Lim Λ⦄, N.Thick 𝓡 G M.X.geometry.toSpace {0} m →
          (∀ T ∈ 𝓤, G ((N.box Φ).part (t, T) ⊓ 𝓒.kernel (Q.square mem) 𝓢 (N.box Φ) (t, T)) ((f T).val N T) = 0) ∧
          ∑ T ∈ 𝓤, G ((N.box Φ).part (t, T) ⊓ (f T).val N T) (𝓒.kernel (Q.square mem) 𝓢 (N.box Φ) (t, T)) ≤ 𝓤.card * (c * .ofReal ν * N.len G (4 * b)) := by
  obtain ⟨C', lC, one⟩ := exists_bound C
  let := sequences M ι
  have geom := h.sized lC one
  have pv := geom.pv
  obtain ⟨C₀, small⟩ := h.small
  obtain ⟨k₀, big, pk⟩ := exists_bound (2 * C₀)
  obtain ⟨k', far, B, growsB⟩ := geom.grows_far 1
  obtain ⟨X, pX, linear⟩ := exists_linear Q mem 𝓒 k₀ k (T := b / C') (by positivity)
  lift X to ℝ≥0 using pX.le
  obtain ⟨N, many⟩ := exists_nat_gt (8 * (B * B * X) / c)
  have pN : 0 < N := mod_cast many.trans_le' zero_le
  obtain ⟨θ, pθ, forms⟩ := System.exists_hasForms geom.toNice (c := (N : ℝ≥0)⁻¹) (by positivity)
  obtain ⟨θ', pθ', grows⟩ := geom.grows (c := (N : ℝ≥0)⁻¹) (by positivity)
  obtain ⟨a, pa, fit, narrow, narrow'⟩ : ∃ a > 0, N * (4 * a) < b ∧ 2 * a < θ * b ∧ a < θ' * b := Eventually.exists_gt <| by
    refine .and ?_ (.and ?_ ?_) <;> exact (Continuous.tendsto (by fun_prop) _).eventually_lt_const (by simp [pb, pθ, pθ'])
  have range {j : ℕ} (l : j < N) : 5 * b + j * (4 * a) ∈ Icc (5 * b) (6 * b) := ⟨le_add_of_nonneg_right (by positivity), by grw [l]; linarith⟩
  obtain ⟨x, px, lx, fits⟩ : ∃ x > (0 : ℚ), x < 1 ∧ x * (6 * b + a + a / C') ^ (2 * frank n - 2) < (a / C') ^ (2 * frank n - 2) :=
    ((eventually_lt_nhds one_pos).and ((Continuous.tendsto (by fun_prop) _).eventually_lt_const (by rw [zero_mul]; positivity))).exists_gt
  obtain ⟨X', -, linear'⟩ := exists_linear Q mem 𝓒 k₀ k (T := a / C') (by positivity)
  refine ⟨(Finset.range N).map ⟨fun j : ℕ => 5 * b + j * (4 * a), fun _ _ => by simp [pa.ne']⟩, by simpa using pN.ne', 
    Finset.forall_mem_map.2 fun _ m => range (Finset.mem_range.1 m), ?_⟩
  filter_upwards [eventually_ge_atTop (k + k₀), eventually_small Q mem X one_pos, eventually_small Q mem X' (Rat.cast_pos.2 px)] with τ top tiny tiny'
  refine (eventually_holds Q mem 𝓒 (k := k₀) (by linarith)).mono fun 𝓢 holds ν Φ direct t ⟨pt, lt⟩ => ?_
  replace top : t + k₀ ≤ τ := by linarith
  obtain ⟨W, glued⟩ := (toPush direct).exists_glued holds geom.toNice small big pt.le top
  have moves := h.moves direct holds (by linarith) top glued
  have : Nonempty (Formula M.X.Lim) := ⟨0, 0, 0, 0⟩
  choose! f degrees letters each using fun T (m : T ∈ Icc (5 * b) (6 * b)) => System.formula geom moves (τ := a / C') (a := a) (T := T) (by positivity) (by field_simp) (by linarith [m.1])
    ⟨px.le, lx.le⟩ ((linear' direct holds glued lt top).trans_le (by grw [tiny' direct])) (fits.trans_le' (by have : 0 < T := (by linarith [m.1]); grw [m.2])) forms grows
      (by nlinarith only [m.1, narrow, pθ, pb]) (by nlinarith only [m.1, narrow', pθ', pb])
  have key := (eventually_countable_ball (to_countable _)).2 fun T m => (each T m).and <|
    System.bounded geom moves growsB (by linarith) (show 4 * b < T by linarith [m.1]) (by positivity) (tiny direct) (linear direct holds glued lt top)
  simp only [Finset.forall_mem_map, Finset.sum_map, Finset.card_map, Finset.card_range, Finset.mem_range, Function.Embedding.coeFn_mk]
  have : 4 * a ≤ N * (4 * a) := le_mul_of_one_le_left (by positivity) (mod_cast pN)
  refine ⟨f, fun j l => (degrees _ (range l)).imp (mem_of_eq_of_mem · (by constructor <;> linarith only [this, fit, pa]))
    (mem_of_eq_of_mem · (by constructor <;> linarith only [this, fit, pa, (range l).1, (range l).2])), fun j l => letters _ (range l), (eventually_comap.1 key).mono fun 𝓡 key maps Λ _ G m P thick => ?_⟩
  choose each bound using key ⟨thick⟩ rfl
  refine ⟨fun j l => G.le_closure_iff.1 (inf_le_right.trans (iSup_le fun i => ((toPush direct).kernel_le (N := ⟨thick⟩) maps geom.toNice (by linarith)
    (fun _ => holds.coset) i (rep_spec (one_mem _)).exists.choose).trans ((each _ (range l) rfl).1 i))), ?_⟩
  refine (Finset.sum_le_sum fun j _ => (toPush direct).le_kernel (N := ⟨thick⟩) maps (fun _ => holds.coset) _).trans <| (telescope pN
    (ℓ := fun j => liminf (fun l => ∑ i, ThickModuleData.quo ⟨thick⟩ (rel Φ t (𝓒.coset l i)) (5 * b + j * (4 * a))) atTop) (B := B * (B * (.ofReal (ν * X) * ThickModuleData.quo ⟨thick⟩ ∅ (4 * b))))
    (fun j l => by rw [Nat.cast_succ, add_one_mul (j : ℚ), ← add_assoc (5 * b)]; exact (each _ (range l) rfl).2) fun j l => ?_).trans ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε p _ => liminf_le_of_frequently_le' (bound _ (range l) (fun g m => ?_) ε (by simpa)).frequently
    obtain rfl := Finset.mem_singleton.1 m
    exact ⟨by rw [mul_div_cancel₀ _ (by positivity)]; linarith, by nlinarith only [(range l).2, far, pb]⟩
  have : (8 * (B * B * X) : ℝ≥0∞) ≤ N * c := mod_cast (div_le_iff₀ pos).1 many.le
  rw [ThickModuleData.quo_empty, ENNReal.ofReal_mul direct.comes.pos.le, ENNReal.ofReal_coe_nnreal]
  convert mul_le_mul_left this (.ofReal ν * P.len G (4 * b)) using 1 <;> ring

end FormsAsCovers.Blur.ModuleRanks.Formula
