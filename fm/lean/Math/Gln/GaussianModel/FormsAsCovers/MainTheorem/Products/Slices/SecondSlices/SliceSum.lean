import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.SecondSlices.StepSum
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Rounding.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Product.ApproximateTestInvariance
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Filtration.Main

namespace FormsAsCovers.Summit.Products.Lat.Second

open Grand.Limit Stage Finset Flight Filter Topology
open _root_.FormsAsCovers.Summit.Products.Second (IsEnd Seconds)
open First (steep Cancels)

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {𝒟 : Family W} {Δ : Deform F} {K : Rounding F.first}
  {K' : Rounding F.second} {E E' : Stage F} {g : Point} {U : Setup F} {q q' : ℕ} {Λ γ ω l l' s N β ε : ℝ}

local notation "𝐟" => Dir.by Dir.two 1

noncomputable def outer (𝒟 : Family W) (g : Point) (I J : W.Part) : ℝ := exc g J I + exc (g + 𝐟) (𝒟.span 𝐟 J) (𝒟.span 𝐟 I)

theorem outer_map {𝒟' : Family E} {I J} (t : Transfer 𝒟 𝒟') (fine : 𝒟.IsFine) (a : 𝒟.Def g I) (b : 𝒟.Def g J) : outer 𝒟' g (t.map g I) (t.map g J) = outer 𝒟 g I J :=
  congrArg₂ _ (t.exc b a) (((Same.of (t.span (e := 𝐟) rfl rfl rfl b)).exc (.of (t.span rfl rfl rfl a))).symm.trans (t.exc (b.span fine rfl) (a.span fine rfl)))

theorem isFirst [fits : Δ.Fits 𝒟] {T I J c D} (reg : 𝒟.IsReg F.second c D) (x : IsEnd Δ 𝒟 g q Λ l T I γ) (y : IsEnd Δ 𝒟 g q Λ l' T J γ) (a : 𝒟.Def g I) (b : 𝒟.Def g J)
    (le : I ≤ J) (mesh : l' - l ∈ Set.Icc 0 ω) (size : 2 * (|c 1| + 1) ^ 2 * (outer 𝒟 g I J + γ) ≤ s) : IsFirst Δ 𝒟 g q Λ l I J s (ω * s + γ) := by
  have row k (m : k ≤ 2 * q) := (row_le reg fits.fine a b le m (y.second 0 (Nat.zero_le _))).trans size
  have room : γ ≤ ω * s + γ := le_add_of_nonneg_left (mul_nonneg (mesh.1.trans mesh.2) ((excess_nonneg₃ ..).trans (row _ le_rfl)))
  refine ⟨⟨a, b, le, row⟩, fun k m => ?_, fun k m => (y.first k m).mono room, fun k m => (y.second k m).trans room,
    fun N n => ⟨(x.lasts n.1 n.2 le_top).trans (add_le_add le_rfl room), (y.grows N).trans (add_le_add le_rfl room)⟩⟩
  have u := x.best k m
  have v := y.best k m
  refine ⟨u.1, v.1, 𝒟.span_mono _ le, fun N n _ h => ?_, ?_⟩ <;> simp only [value_θ, one_mul]
  · exact (u.le n (v.sits.mono h le_rfl)).trans (add_le_add le_rfl room)
  · have p := v.le u.1 u.sits
    have r := mul_le_mul mesh.2 (row k m) (excess_nonneg₃ ..) (mesh.1.trans mesh.2)
    rw [excess_eq_sub_of_le (u.1.bot_le fits.fine) (𝒟.span_mono _ le)] at r
    unfold First.penalisedRank at p; linarith

theorem same_refl {I} (a : (K.both K' E).Def g I) : Same g I (((Copy.refl E).both K K').map g I) :=
  let t := (Copy.refl E).both K K'
  have m := (Copy.refl E).maps_both K K'
  have s : Same g (t.map g I) (t.map g (t.map g I)) := ((Composes.pow (c := .refl E) (c' := .refl E) (c'' := .refl E) (fun _ _ _ => rfl) _).pow _).same m m m a
  ⟨(t.exc a (t.isDef a)).ge.trans s.le, (t.exc (t.isDef a) a).ge.trans s.ge⟩

theorem gap_rows {I J : W.Part} (s : Same g I J) (𝒟 : Family W) (q) : OnGrid q fun o => gap (g + o) (𝒟.span o I) (𝒟.span o J) ≤ 0 :=
  fun _ _ _ _ => add_nonpos (s.span _).le (s.span _).ge

theorem test_end {c : Copy E E'} {T I A τ} (suits : ∀ E, (K.both K' E).Suits U q) (one : 1 ≤ g .slow) (pos : 0 < q') (bounds : F.Bounds (grid q 1 1 1) τ N)
    (x : IsEnd Δ (K.both K' E) g (q' * q) Λ l T (((Copy.refl E).both K K').map g I) γ) (h : (K.both K' E).Def g I) (prep : c.IsPrepared) (a : (K.both K' E').Def g A)
    (s : Same g A ((c.both K K').map g I)) :
    |A.test τ q g - (K.both K' E').bot.test τ q g - (I.test τ q g - (K.both K' E).bot.test τ q g)| ≤ F.cost (grid q 1 1 1) * N * (5 * U.gridKernelConstant q) * γ := by
  have shut : (K.both K' E).HasSmallQuotientKernels g (q' * q) _ γ γ := ⟨Transfer.isDef _ h, fun b _ => x.first b (by omega), x.second⟩
  have u := (suits E).defect_le_of_isShut one ((shut.coarse pos).trim (ζ := 0) (suits E).fine h (same_refl h).le fun _ _ _ _ => ((same_refl h).span _).ge)
  have v : ((c.both K K').map g I).spanIrregularity q g ≤ _ := (suits E).defect_map_copy_le one (suits E') (c.maps_both K K') h
  have w := (suits E').spanIrregularity_le_add_of_gap_le one (Transfer.isDef _ h) a (gap_rows s.symm _ q)
  have p := (suits E').test_near one bounds a (Transfer.isDef _ h) (gap_rows s _ q)
  have r : |((c.both K K').map g I).test τ q g - _ - _| ≤ _ := (suits E).test_copy one bounds (suits E') (c.maps_both K K') ((prep.pow _).pow _) h
  refine (le_of_eq (congrArg _ (by ring))).trans (((abs_add_le ..).trans (add_le_add p r)).trans ?_)
  rw [← mul_add, mul_assoc (_ * N)]
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (F.cost (grid q 1 1 1)).cast_nonneg bounds.nonneg)

theorem cancel {x y z x' y' z' b : Bool → ℝ} {L ρ : ℝ} (εp : 0 ≤ ε) (slope : l ∈ Set.Icc 0 L) (h : ∀ σ, |x' σ - l * y' σ + ε * z' σ| ≤ b σ)
    (near : ∀ σ, |x' σ - x σ| ≤ ρ ∧ |y' σ - y σ| ≤ ρ ∧ |z' σ - z σ| ≤ ρ) (u : |x true - x false| ≤ γ) (v : |y true - y false| ≤ γ) :
    ε * |z true - z false| ≤ b true + b false + (2 * (1 + L + ε) * ρ + (1 + L) * γ) := by
  obtain ⟨a, b, c⟩ := near true
  obtain ⟨a', b', c'⟩ := near false
  have p : |l * (y' true - y' false)| ≤ L * (2 * ρ + γ) := by
    rw [abs_mul, abs_of_nonneg slope.1]
    exact mul_le_mul slope.2 (by rw [abs_le] at *; constructor <;> linarith) (abs_nonneg _) (slope.1.trans slope.2)
  have q : |ε * (z' true - z true - (z' false - z false))| ≤ ε * (ρ + ρ) := by
    rw [abs_mul, abs_of_nonneg εp]; exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add c c')) εp
  have s := h true
  have t := h false
  nth_rw 1 [← abs_of_nonneg εp, ← abs_mul]
  rw [abs_le] at *; constructor <;> linarith

set_option maxHeartbeats 600000 in
theorem exists_total {𝓢 : Profiles} {Δ : 𝓢.Ψ → Deform F} [∀ ψ E, (Δ ψ).Fits (K.both K' E)] {t₂ τ₂ : 𝓢.Ψ → ι → Transport.Test H} (setup : ∀ ψ, (Δ ψ).toSetup = U)
    (suits : ∀ E, (K.both K' E).Suits U q) (embeds : ∀ t ≤ 1, ∃ k, ∀ E, (K.both K' E).Embeds .one (4 * (d + 1))⁻¹ t k) (one : g .slow = 1) (pos : 0 < q') (big : 1 ≤ Λ)
    (γp : 0 < γ) (βp : 0 < β) (εp : 0 < ε) (bounds : ∀ ψ, ∀ τ ∈ [t₂ ψ, τ₂ ψ, fun n => t₂ ψ n ∘ₗ Rough.shift (F.one.deg n)], F.Bounds (grid q 1 1 1) τ N)
    (concave : ∀ E ⦃g I⦄, (K.both K' E).Def g I → 𝓢.Concave fun ψ => (Δ ψ).φ (K.both K' E) g I)
    (treats : ∀ l ∈ Set.Icc (steep d)⁻¹ (steep d), Treats K K' Δ g (q' * q) l Λ γ (β * ε) fun ψ _ => Margins.value ⟨q, 0, ε, 0, 0, 0, 0, 0, l + ε * U.C₀⟩ (t₂ ψ) (τ₂ ψ) g) :
    ∃ (k : ℕ) (ω : ℝ), k * ω = steep d - (steep d)⁻¹ ∧ ∃ γ > 0, ∀ {c ν D E₀} {Q : 𝓢.Ψ → Prop} {m} (S : Seconds K K' c ν D E₀ g q k ω γ),
      (∀ ψ, F.Bounds (grid q 0 1 1) (t₂ ψ) N ∧ Cancels F ν D (t₂ ψ)) → (𝓢.Slice (1 / 2) fun ψ => Q ψ ∧ S.Stay (q' * q) Λ (Δ ψ)) →
      (∀ σ, outer (K.both K' S.E) g (K.both K' S.E).bot (S.J σ k) ≤ m) →
        ∃ ψ, Q ψ ∧ |(S.J true k).test (τ₂ ψ) q g - (S.J false k).test (τ₂ ψ) q g| ≤ β * (6 * bulk d (U.C 1) * (2 * (|U.C 1| + 1) ^ 2) * (m + 1) + 1) := by
  have reg E := (suits E).reg F.second (by simp)
  have two := First.two_le_steep d
  by_cases empty : IsEmpty (Stage F)
  · exact ⟨1, _, by rw [Nat.cast_one, one_mul], 1, one_pos, fun {_ _ _ E} => empty.elim E⟩
  obtain ⟨E⟩ := not_isEmpty_iff.1 empty
  obtain ⟨C, ranges, l₁, l₂⟩ := ((eventually_ranges reg embeds (mul_pos pos (suits E).wide.pos)).and ((eventually_ge_atTop Λ).and (eventually_ge_atTop (steep d)))).exists
  obtain ⟨δ, δp, heir⟩ := exists_slice_bound_of_tight K K' (𝓢 := 𝓢) (C := C) (by linarith) big γp
  obtain ⟨k, fine⟩ := exists_lt_nsmul (show 0 < δ / 4 by positivity) (steep d - (steep d)⁻¹)
  rw [nsmul_eq_mul] at fine
  have kp : (0 : ℝ) < k := pos_of_mul_pos_left (b := δ / 4) (by linarith [inv_le_one_of_one_le₀ (one_le_two.trans two)]) (by positivity)
  obtain ⟨ξ, ξp, share⟩ := exists_pos_mul_lt one_pos (k : ℝ)
  let L := steep d + ε * U.C₀
  let ρ := F.cost (grid q 1 1 1) * N * (5 * U.gridKernelConstant q)
  obtain ⟨γ, γp, a₁, a₂, a₃⟩ : ∃ γ > 0, 1 * γ < ξ ∧ 2 * γ < δ * ξ ∧ k * (4 * (1 + L + ε) * ρ + 2 * (1 + L) * N) * γ < β * ε :=
    have small (a) {b : ℝ} (p : 0 < b) : ∀ᶠ γ in 𝓝[>] 0, a * γ < b :=
      (((continuous_const_mul a).tendsto' 0 0 (mul_zero a)).mono_left nhdsWithin_le_nhds).eventually_lt_const p
    (eventually_mem_nhdsWithin.and ((small _ ξp).and ((small _ (mul_pos δp ξp)).and (small _ (mul_pos βp εp))))).exists
  refine ⟨k, _, mul_div_cancel₀ _ kp.ne', γ, γp, fun {c ν D E₀ Q m} S quiet slice size => ?_⟩
  let s σ j := 2 * (|U.C 1| + 1) ^ 2 * (outer (K.both K' S.E) g (S.J σ j) (S.J σ (j + 1)) + ξ)
  have large σ j : ξ ≤ s σ j := have h : ξ ≤ outer (K.both K' S.E) g (S.J σ j) (S.J σ (j + 1)) + ξ := le_add_of_nonneg_left (add_nonneg (excess_nonneg₃ ..) (excess_nonneg₃ ..))
    h.trans (le_mul_of_one_le_left (ξp.le.trans h) (one_le_double _))
  let v j ψ (W : Stage F) := Margins.value (W := W) ⟨q, 0, ε, 0, 0, 0, 0, 0, S.slope j + ε * U.C₀⟩ (t₂ ψ) (τ₂ ψ) g
  obtain ⟨ψ, ⟨⟨good, stay⟩, h⟩, -⟩ := (slice_all slice (univ ×ˢ range k)
      (R := fun (x : Bool × ℕ) ψ => ∃ p : SliceStepData g (S.J x.1 x.2) (S.J x.1 (x.2 + 1)), |v x.2 ψ _ p.B - v x.2 ψ _ p.A| ≤ β * ε * (bulk d (U.C 1) * (3 * s x.1 x.2))) fun ⟨σ, j⟩ lt R part sub => by
    replace lt : j < k := by simpa using lt
    have mem := S.slope_mem j lt.le
    obtain ⟨p, h⟩ := heir (treats _ mem) (fun ψ => by rw [setup]) concave
      (fun ψ E κ h => ranges E _ _ κ (setup ψ) ⟨by
          have := (inv_le_iff_one_le_mul₀ (First.steep_pos d)).1 mem.1
          unfold steep at this; linarith [(Δ ψ).small], mem.2.trans l₂⟩
        ⟨((inv_le_iff_one_le_mul₀' (by linarith)).1 h.1).trans (mul_le_mul_of_nonneg_right l₁ (le_trans (by positivity) h.1)), h.2.trans l₁⟩)
      mem.2 (ξp.trans_le (large σ j)) (by positivity) (S.isDef σ j) (S.isDef σ (j + 1)) part fun ψ r E' f _ =>
        (isFirst (s := s σ j) (reg E') ((sub ψ r).2 f σ j lt.le) ((sub ψ r).2 f σ _ lt) (Transfer.isDef _ (S.isDef ..)) (Transfer.isDef _ (S.isDef ..))
          (Transfer.mono _ g (S.mono σ j.le_succ)) (S.slope_succ j lt) (by
            rw [outer_map _ (suits _).fine (S.isDef ..) (S.isDef ..)]; exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (by linarith)) (by positivity))).mono (by
          linarith [mul_le_mul_of_nonneg_right ((div_lt_iff₀' kp).2 fine).le (ξp.le.trans (large σ j)), mul_le_mul_of_nonneg_left (large σ j) δp.le])
    exact h.mono fun _ => And.imp_right (⟨p, ·⟩)).most (by norm_num)
  let T τ j σ := (S.J σ (j + 1)).test τ q g - (S.J σ j).test τ q g
  have step j (mem : j ∈ range k) : ε * |T (τ₂ ψ) j true - T (τ₂ ψ) j false| ≤
      β * ε * bulk d (U.C 1) * 3 * (s true j + s false j) + (4 * (1 + L + ε) * ρ + 2 * (1 + L) * N) * γ := by
    choose p h using fun σ => h (σ, j) (mem_product.2 ⟨mem_univ _, mem⟩)
    rw [mem_range] at mem
    let T' τ σ := (p σ).B.test τ q g - (p σ).A.test τ q g
    let t n := t₂ ψ n ∘ₗ Rough.shift (F.one.deg n)
    have near σ τ (i : τ ∈ [t₂ ψ, τ₂ ψ, t]) : |T' τ σ - T τ j σ| ≤ ρ * γ + ρ * γ := (le_of_eq (congrArg _ (by simp only [T, T']; ring))).trans <| (abs_sub ..).trans <| add_le_add
      (test_end suits one.ge pos (bounds ψ τ i) (stay _ σ (j + 1) mem) (S.isDef ..) (p σ).prep (p σ).right (p σ).upper)
      (test_end suits one.ge pos (bounds ψ τ i) (stay _ σ j mem.le) (S.isDef ..) (p σ).prep (p σ).left (p σ).lower)
    have same τ (i : τ ∈ [t₂ ψ, t]) : |T τ j true - T τ j false| ≤ N * γ + N * γ :=
      have u := S.test (quiet ψ).1 (quiet ψ).2 τ i (bounds ψ τ (by simp only [List.mem_cons] at i ⊢; exact i.imp_right .inr))
      (le_of_eq (congrArg _ (by simp only [T]; ring))).trans ((abs_sub ..).trans (add_le_add (u (j + 1) mem) (u j mem.le)))
    have slope := S.slope_mem j mem.le
    refine (cancel (l := S.slope j + ε * U.C₀) (L := L) εp.le ⟨add_nonneg (le_trans (by positivity) slope.1) (mul_pos εp U.C₀_pos).le, add_le_add slope.2 le_rfl⟩
      (fun σ => le_of_eq_of_le (congrArg _ ?_) (h σ)) (fun σ => ⟨near σ t (by simp), near σ (t₂ ψ) (by simp), near σ (τ₂ ψ) (by simp)⟩)
      (same _ (by simp)) (same _ (by simp))).trans_eq (by ring)
    simp only [T', v, t, Margins.value, one, NNRat.cast_one]; ring
  have total σ : ∑ j ∈ range k, s σ j ≤ 2 * (|U.C 1| + 1) ^ 2 * (m + 1) := by
    rw [← mul_sum, sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (add_le_add (le_of_eq_of_le ?_ (size σ)) (by simpa using share.le)) (by positivity)
    unfold outer
    rw [sum_add_distrib, sum_excess_succ (S.mono σ), sum_excess_succ (Y := fun j => (K.both K' S.E).span 𝐟 (S.J σ j)) ((Family.span_mono ..).comp (S.mono σ)), S.zero]
  have sum := sum_le_sum step
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at sum
  replace sum := (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) εp.le).trans sum
  have ends σ : ∑ j ∈ range k, T (τ₂ ψ) j σ = _ := sum_range_sub (fun j => (S.J σ j).test (τ₂ ψ) q g) k
  rw [sum_sub_distrib, ends, ends, S.zero, S.zero, sub_sub_sub_cancel_right] at sum
  have := one_le_bulk d (U.C 1)
  exact ⟨ψ, good, le_of_mul_le_mul_left (by
    linarith [mul_le_mul_of_nonneg_left (add_le_add (total true) (total false)) (show 0 ≤ β * ε * bulk d (U.C 1) by positivity)]) εp⟩

end FormsAsCovers.Summit.Products.Lat.Second
