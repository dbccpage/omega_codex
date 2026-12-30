import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Product.ApproximateTestInvariance
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Product.HalfSlice
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.TelescopingTests

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open Grand.Limit Filter Topology Finset Stage Steps

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {𝒟 : Family W}
  {g o : Point} {I J : W.Part} {q R : ℕ} {A e y : ℝ} {f : ℚ≥0}

namespace Product

theorem exists_power {S : Stairs 𝒟 g f R} {z : W.Scalar (Dir.fast.by f)} {τ} (fine : 𝒟.IsFine) (into : ∀ n < R, letI t (n : ℕ) := Dir.fast.by (n * f) + o
      exc (g + t n) (𝒟.span (t n) S.Z ⊓ z.endo.comap (𝒟.span (t (n + 1)) S.A)) (𝒟.span (t n) S.A) ≤ τ) {n} (l : n ≤ R) {t} (eq : Dir.fast.by (n * f) = t) :
    ∃ x : W.Scalar t, x.endo.map = z.endo.map^[n] ∧ exc (g + o) (𝒟.span o S.Z) (𝒟.span o S.A) ≤ exc (g + (t + o)) (x.endo.map (𝒟.span o S.Z)) (𝒟.span (t + o) S.A) + n * τ := by
  induction n generalizing t with
  | zero =>
    obtain rfl : 0 = t := by simpa using eq
    exact ⟨.one W, funext Deform.map_one, by simp [Deform.map_one]⟩
  | succ n ih =>
    obtain ⟨x, map, le⟩ := ih (by omega) rfl
    have k := (excess_mono₂ (inf_le_inf_right _ (map_spans fine x (add_comm o _) S.Z)) le_rfl _).trans (into n l)
    simp only [eq] at k
    obtain rfl : Dir.fast.by (n * f) + Dir.fast.by f = t := by rw [← eq, Slices.by_add, Nat.cast_succ, add_one_mul]
    refine ⟨x.mul z, by rw [Function.iterate_succ', ← map]; exact funext (x.map_mul z), ?_⟩
    generalize 𝒟.span (Dir.fast.by (n * f) + Dir.fast.by f + o) S.A = J at k ⊢
    rw [x.map_mul, add_right_comm _ (Dir.fast.by f), ← add_assoc g, z.scalar_excess_map_eq_comap, Nat.cast_succ]
    linarith [(excess_mono₂ le_rfl inf_le_right _).trans ((excess_inf_right₂ ..).trans_le (add_le_add le_rfl k))]

variable [NeZero d] {U : Setup F}

theorem exists_pairs {S : Stairs 𝒟 g f R} {z k μ e' τ} (h : S.IsRegular z (k * q) μ e' τ) (pos : 0 < k) (small : R * τ ≤ e) (s : 𝒟.Suits U q) (one : 1 ≤ g .slow) :
    ∃ x : W.Scalar (Dir.fast.by (R * f)), Pairs 𝒟 q x.endo g S.A S.Z (𝒟.span (Dir.fast.by (R * f)) S.A) (S.step z 0 0) e := by
  have all i (li : i ≤ q) j (lj : j ≤ q) := exists_power (o := grid q i j 0) (S := S) (z := z) (τ := τ) s.fine
    (fun n l => by rw [← grid_coarse pos]; exact h.into n (by omega) _ (Nat.mul_le_mul_left k li) _ (by nlinarith)) le_rfl rfl
  obtain ⟨x, map, -⟩ := all 0 q.zero_le 0 q.zero_le
  have a := S.left.span (e := Dir.fast.by (R * f)) s.fine rfl
  rw [show S.step z 0 0 = x.endo.map S.Z ⊔ 𝒟.span (Dir.fast.by (R * f)) S.A by simp [Stairs.step, map, S.right.span_zero s.fine]]
  refine ⟨x, s.fine, s.wide, one, rfl, ⟨S.left, S.right, a, S.right.map_sup s.fine rfl (s.fine.scalar x) a⟩, fun i li j lj => ?_, fun i _ j _ => ?_⟩
  · obtain ⟨_, eq, le⟩ := all i li j lj
    generalize grid q i j 0 = o at le
    have low : 𝒟.span o S.A ≤ x.endo.comap (𝒟.span (Dir.fast.by (R * f)) (𝒟.span o S.A)) := x.endo.gc.le_u (le_sup_of_le_left (map_le_span ..))
    rw [eq, ← map, add_comm (Dir.fast.by _), ← add_assoc, excess_congr_of_gap_eq_zero gap_self (gap_spans S.left s.fine ..), x.scalar_excess_map_eq_comap] at le
    have := excess_inf_right₂ (g + o) (𝒟.span o S.Z) _ _ |>.symm.trans (congrArg _ (inf_of_le_right low))
    rw [𝒟.span_swap o, gap, excess_eq_zero_of_le (le_inf (𝒟.span_mono o S.le) low)]; linarith
  · dsimp only; rw [s.fine.span_map_sup (s.fine.scalar x), gap_self]
    exact (mul_nonneg R.cast_nonneg ((excess_nonneg₃ ..).trans (h.into 0 (by simp) 0 (by simp) 0 (by simp)))).trans small

theorem gap_zero (h : gap g I J = 0) (𝒟 : Family W) (o) : gap (g + o) (𝒟.span o I) (𝒟.span o J) = 0 := gap_eq_zero.2 ((gap_eq_zero.1 h).imp (·.spans 𝒟 o) (·.spans 𝒟 o))

theorem like_copy {E : Stage F} {c : Copy W E} {π 𝒟' J} (m : c.Maps π 𝒟 𝒟') (prep : c.IsPrepared) (s : 𝒟.Suits U q) (s' : 𝒟'.Suits U q) (one : 1 ≤ g .slow)
    (h : 𝒟.Def g I) (k : 𝒟'.Def g J) (eq : gap g J (m.map g I) = 0) (small : I.spanIrregularity q g ≤ 4 * y) : Like 𝒟 𝒟' q g g I J y := by
  have near : OnGrid q fun o => gap (g + o) (𝒟'.span o (m.map g I)) (𝒟'.span o J) ≤ 0 := fun _ _ _ _ => (gap_zero ((gap_comm ..).trans eq) ..).le
  have := s.defect_map_copy_le one s' m h; have := s'.spanIrregularity_le_add_of_gap_le one (m.def_copy h) k near
  refine ⟨by linarith, fun τ n bounds => ?_⟩
  obtain ⟨_, _⟩ := abs_le.1 ((s.test_copy one bounds s' m prep h).trans (mul_le_mul_of_nonneg_left (c := 12 * y) (by linarith) (cost_errorConstant_mul_nonneg bounds)))
  obtain ⟨_, _⟩ := abs_le.1 ((s'.test_near one bounds (m.def_copy h) k near).trans (mul_le_mul_of_nonneg_left (c := 8 * y) (by linarith) (cost_errorConstant_mul_nonneg bounds)))
  rw [abs_le]; constructor <;> linarith

theorem value_ends {S : Stairs 𝒟 g f R} {z} {M : Margins} {t τ} {σ C x : ℝ} (fine : 𝒟.IsFine) : letI G := g + Dir.fast.by (R * f)
    (∀ n ∈ [0, R], 𝒟.Def G (S.step z 0 n) ∧ (S.step z 0 n).spanIrregularity M.q G ≤ x) → (∀ u ∈ [t, τ, fun n => t n ∘ₗ Rough.shift (F.one.deg n)], F.Bounds (grid M.q 1 1 1) u A) →
    (∀ ⦃N x⦄, S.Ends z (grid M.q 1 1 1) N x → σ * (M.product t τ G (N R) - M.product t τ G (N 0)) ≤ y + C * x) →
    σ * (M.value t τ G (S.step z 0 R) - M.value t τ G (S.step z 0 0)) ≤ y + C * x := fun h bounds ends => Family.le_of_forall_mul C fun η p => by
  have lim {G I} (h : 𝒟.Def G I) : Tendsto (fun k => M.product t τ G (approx G I k)) (hyperfilter ℕ) (𝓝 (M.value t τ G I)) :=
    have a τ m := (trend h fine).tendsto_test_limUnder (bounds τ m)
    ((a _ (.tail _ (.tail _ (.head _)))).sub ((a _ (.head _)).const_mul _)).add ((a _ (.tail _ (.head _))).const_mul _)
  have z := (Part.spanIrregularity_nonneg (fine.plain (h 0 (.head _)).1) _).trans (h 0 (.head _)).2
  refine le_of_tendsto (((lim (h R (by simp)).1).sub (lim (h 0 (by simp)).1)).const_mul σ) ?_
  filter_upwards [(List.finite_toSet [0, R]).eventually_all.2 fun n m => (((trend (h n m).1 fine).flaws _).eventually_le_const (lt_add_of_le_of_pos (h n m).2 p)).and
    (Nat.hyperfilter_le_atTop ((F.wideBox (grid M.q 1 1 1)).eventually_all.2 fun o _ =>
      ((approx_spec (fine.plain (h n m).1)).tends o).eventually_le_const (add_pos_of_nonneg_of_pos z p)))] with k all
  exact (ends (N := fun n => approx _ (S.step _ 0 n) k) fun n m => ⟨(trend (h n m).1 fine).tame k, all n m⟩).trans_eq (by ring)

end Product

open Product

set_option maxHeartbeats 400000 in
theorem exists_value_le [NeZero d] (U : Setup F) (q A) {C' : ℝ} (pos : 0 ≤ C') : ∃ C ≥ (0 : ℝ), ∀ {W W' : Stage F} {𝒟 : Family W} {𝒟' : Family W'} {c : Copy W W'} {π g A' B Y e} {R : ℕ} {f : ℚ≥0},
    letI t := Dir.fast.by (R * f); ∀ {b : Bridge 𝒟 R t} {S : Stairs 𝒟' (g + t) f R} (m : c.Maps π 𝒟 𝒟'), c.IsPrepared → 𝒟.Suits U q → 𝒟'.Suits U q → 1 ≤ g .slow →
    b.Halves g q A' B Y e → gap (g + t) S.A (m.map (g + t) (𝒟.span t A')) = 0 → gap (g + t) S.Z (m.map (g + t) (b.moved Y ⊔ 𝒟.span t A')) = 0 →
    ∀ {z k μ e' τ}, 0 < k → S.IsRegular z (k * q) μ e' τ → R * τ ≤ e →
    ∀ {ε l t₂ τ₂ σ y}, |ε| ≤ 1 → |l| ≤ (3 * (d + 1) : ℝ) → |σ| ≤ 1 → (∀ τ ∈ [t₂, τ₂, fun n => t₂ n ∘ₗ Rough.shift (F.one.deg n)], F.Bounds (grid q 1 1 1) τ A) →
    letI M : Margins := ⟨q, 0, ε, 0, 0, 0, 0, 0, l⟩
    (∀ ⦃N x⦄, S.Ends z (grid q 1 1 1) N x → letI T := M.product t₂ τ₂ (g + t + t) ∘ N; σ * (T R - T 0) ≤ y + C' * x) →
    σ * (M.value t₂ τ₂ g B - M.value t₂ τ₂ g A') ≤ 2 * y + C * e := by
  have := U.gridKernelConstant_nonneg q; have := F.gridErrorConstant_nonneg q
  refine ⟨(28 * C' + (3 * (d + 1) + 2) * (F.cost (grid q 1 1 1) * |A| * 388)) * (U.gridKernelConstant q + 8 * F.gridErrorConstant q), by positivity, ?_⟩
  intro W W' 𝒟 𝒟' c π g A' B Y e R f b S m prep s s' one h low up z k μ e' τ kp regular small ε l t₂ τ₂ σ y hε hl hσ bounds ends
  rw [abs_of_nonneg (bounds _ (.head _)).nonneg]
  obtain ⟨x, big⟩ : ∃ x, U.gridKernelConstant q * e + F.gridErrorConstant q * (8 * e) = x := ⟨_, rfl⟩
  obtain ⟨l₁, l₂, l₃, l₄⟩ := h.likes s one big.le
  obtain ⟨-, _, _⟩ := h.flaws s one big.le
  have a := h.left.isDef.span (e := Dir.fast.by (R * f)) s.fine rfl
  have a' := (Slices.moved_def b h.isDef).sup a
  have two : 1 ≤ (g + Dir.fast.by (R * f)) .slow := le_add_right one
  have later {I J} (a : 𝒟.Def (g + Dir.fast.by (R * f)) I) (b : 𝒟'.Def (g + Dir.fast.by (R * f)) J) (eq : gap _ J (m.map _ I) = 0) :=
    like_copy (y := x) m prep s s' (le_add_right two) (a.span (e := Dir.fast.by (R * f)) s.fine rfl) (b.span s'.fine rfl)
      ((gap_congr gap_self (by simpa only [Copy.Maps.transfer] using m.transfer.span (e := Dir.fast.by (R * f)) rfl rfl rfl a)).trans (gap_zero eq 𝒟' _))
  have c₁ := like_copy m prep s s' two a S.left low l₁.1; have c₂ := like_copy m prep s s' two a' S.right up l₂.1
  have c₃ := later a S.left low l₃.1; have c₄ := later a' S.right up l₄.1
  obtain ⟨_, p⟩ := exists_pairs (e := 8 * e) regular kp (by linarith [h.nonneg]) s' two
  have top : S.step z 0 R = 𝒟'.span (Dir.fast.by (R * f)) S.Z := by rw [Stairs.step, Nat.sub_self, add_zero]; exact sup_of_le_left (𝒟'.span_mono _ S.le)
  have first := (p.irregularity_extension_le rfl).trans (c := 14 * x) (by linarith [c₁.1, c₂.1, c₃.1])
  have main := value_ends (M := ⟨q, 0, ε, 0, 0, 0, 0, 0, l⟩) (x := 14 * x) s'.fine (List.forall_mem_cons.2 ⟨⟨p.isDef.2.2.2, first⟩, List.forall_mem_singleton.2
    (by rw [top]; exact ⟨S.right.span s'.fine rfl, c₄.1.trans (by linarith)⟩)⟩) bounds ends
  let G := g + Dir.fast.by (R * f) + Dir.fast.by (R * f)
  let D τ := B.test τ q g - A'.test τ q g - 2 * ((S.step z 0 R).test τ q G - (S.step z 0 0).test τ q G)
  have key {τ} (n : F.Bounds (grid q 1 1 1) τ A) : |D τ| ≤ F.cost (grid q 1 1 1) * A * (388 * x) := by
    have all := And.intro (p.test_le n (y := 28 * x) (by linarith [c₁.1, c₂.1, c₃.1])) <| And.intro ((h.half s one big.le).2 n) <| And.intro (l₁.2 n) <| And.intro (l₂.2 n) <|
      And.intro (l₃.2 n) <| And.intro (l₄.2 n) <| And.intro (c₁.2 n) <| And.intro (c₂.2 n) <| And.intro (c₃.2 n) (c₄.2 n)
    simp only [D, G, top, abs_le] at all ⊢
    clear * - all; casesm* _ ∧ _; constructor <;> linarith
  have rate : |ε / g .slow| ≤ 1 := by rw [abs_div]; exact (div_le_self (abs_nonneg ε) (le_abs.2 (.inl (mod_cast one)))).trans hε
  have rest : σ * (D (fun n => t₂ n ∘ₗ Rough.shift (F.one.deg n)) - l * D t₂ + ε / g .slow * D τ₂) ≤ (3 * (d + 1) + 2) * (F.cost (grid q 1 1 1) * A * (388 * x)) := by
    clear_value D
    grw [le_abs_self (σ * _), abs_mul, hσ, abs_add_le, abs_sub, abs_mul, abs_mul, hl, rate, key (bounds _ (.tail _ (.tail _ (.head _)))), key (bounds _ (.head _)),
      key (bounds _ (.tail _ (.head _)))]
    linarith only []
  refine (le_of_eq_of_le ?_ (add_le_add (add_le_add main main) rest)).trans_eq (by rw [← big]; ring)
  simp only [D, G, Margins.value, show (g + Dir.fast.by (R * f) + Dir.fast.by (R * f)) .slow = g .slow by simp]; ring

end FormsAsCovers.Summit.Products.Lat
