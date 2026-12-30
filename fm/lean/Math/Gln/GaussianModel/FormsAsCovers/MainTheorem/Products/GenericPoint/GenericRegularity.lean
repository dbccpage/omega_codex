import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.ProductRowAgreement

noncomputable section

namespace FormsAsCovers.Summit.Products.Generic

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage Finset Steps Rough.Remote

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W : Lat.Stage F} {r x : ℝ} {S : Site W} {Z : W.Sub}
  {𝒦 : Filter ℕ} {u : ι → ℕ → ℝ}

theorem exactnessDefectAt_top (x : F.Axis) (t g) (Z : W.Sub) (n) : exactnessDefectAt x t g Z ⊤ n = exactnessDefectAt x t g ⊥ Z n := by
  have e := ker_koszul (W := W) x t g n
  simp only [exactnessDefectAt_eq, Pi.bot_apply, GradedSubmodules.bot_apply, Submodule.pi_univ_bot, Pi.top_apply, GradedSubmodules.top_apply, Submodule.pi_top, Submodule.map_top]
  generalize W.koszul x t n _ = D at *
  generalize (Submodule.pi .univ fun T : Finset (Fin (x.r + 1)) => (Z n).1 (F.deg (g + T.card • x.i.by t) n)) = S
  have i := relLength_index D
  rw [← e] at i ⊢
  rw [relLength_map_left, Submodule.comap_bot, relLength_eq_sub_inf S D.ker, relLength_eq_sub_inf D.ker S, inf_comm, relLength_of_le₂ le_top]
  congr 1; linarith [relLength_of_le₂ (le_top (a := D.ker))]

namespace Site

theorem unit_pos (S : Site W) (n i) : 0 < S.unit n i := mul_pos (by positivity) (W.pos n)

theorem far_eq (S : Site W) (i) : S.far i = S.g + S.L.up (2 ^ i) + Dir.slow.by (2 ^ i) := by simp [far]

theorem GenericLengthLe.mono (h : S.GenericLengthLe u r) (l : r ≤ x) : S.GenericLengthLe u x := Eventually.mono h fun n h => h.mono fun i k => k.trans (mul_le_mul_of_nonneg_right l (S.unit_pos n i).le)

theorem Rounds.mono {κ} {o : κ → _} {T n Q} (h : S.Rounds o T r n Q) (l : r ≤ x) : S.Rounds o T x n Q := h.imp_right <| .imp fun _ h k =>
  ⟨fun a p b q => ((h k).1 a p b q).mono fun i h => h.trans (by have := S.unit_pos n i; gcongr), (h k).2.mono fun i h => h.trans (by have := S.unit_pos n i; gcongr)⟩

theorem length (S : Site W) {T U} (h : IsFamily S.L S.g T) (k : IsFamily S.L S.g U) (slow : S.g .slow = 1) (p : 0 < r) :
    S.GenericLengthLe (fun n i => |xs (S.space T n i) (S.space U n i) - excess S.L S.g T U * S.unit n i|) r :=
  (eventually_curry_iff.1 ((h.tendsto k).eventually (eventually_abs_sub_lt _ p))).mono fun n h => h.mono fun i h => by
    rw [slow, NNRat.cast_one, div_one, ← S.far_eq, ← unit.eq_1 S, div_sub' (S.unit_pos n i).ne', abs_div, abs_of_pos (S.unit_pos n i), div_lt_iff₀ (S.unit_pos n i), mul_comm] at h
    exact h.le

theorem fault_le [𝒦.NeBot] (S : Site W) (l : 𝒦 ≤ atTop) (slow : S.g .slow = 1) (y : F.Axis) (ne : .slow ≠ y.i) (θ) {T : ℕ → ℕ → W.Sub} (p : 0 < r)
    (near : ∀ k ≤ y.r + 1, IsFamily S.L (S.g + k • y.i.by θ) (T k) ∧ Rate atTop (fun K => gap (S.g + k • y.i.by θ + S.L.up K) ↓Z ↓(T k K)) r)
    (h : Rate 𝒦 (fun K => Stage.fault (W.vertex y θ) (S.g + S.L.up K) Z ⊤) r) : S.GenericLengthLe (S.fault y θ T) (2 ^ (y.r + 4) * r) := by
  replace near (U : Finset (Fin (y.r + 1))) := near #U (by simpa using U.card_le_univ)
  let o (U : Finset (Fin (y.r + 1))) := S.g + #U • y.i.by θ
  let D U := excess S.L (o U) (fun _ => ⊤) (T #U)
  have top U : IsFamily S.L (o U) fun _ => (⊤ : W.Sub) := .const (.top (near U).1.3.pos)
  obtain ⟨K, small, K0⟩ := (((h.add (Rate.filter (l := l) <| (Rate.of_tendsto (u := fun K => ∑ U, co S.L (T #U K) (o U) K) ((tendsto_finsetSum univ fun U _ => (top U).2.tendsto (near U).1.2 (o U)).congr
    fun _ => (sum_div ..).symm)).add (.sum univ fun U _ => (near U).2.add (near U).2))) (∑ U, D U + (2 * 2 ^ (y.r + 1) + 2) * r) (by simp [D]; linarith)).and (l (eventually_gt_atTop 0))).exists
  have sc : Scales W (fun n => exactnessDefectAt y θ (S.g + S.L.up K) Z ⊤ n * W.unit n) _ := (tendsto_fault (S.g + S.L.up K) Z y θ).congr fun n => by
    rw [mul_div_cancel_right₀ _ (W.pos n).ne', exactnessDefectAt_top]
  filter_upwards [Tendsto.eventually_le_const (small.trans_lt (lt_add_of_pos_right _ (mul_pos p (Nat.cast_pos.2 K0))))
    (sc.add ((Scales.sum univ fun U => scales ..).add (.sum univ fun U => ((scales ..).add (scales ..)).add ((scales ..).add (scales ..))))),
    eventually_all.2 fun U => (S.add (#U • y.i.by θ)).length (top U) (near U).1 (by simp [slow, ne]) p] with n small low
  let V j (a : Finset (Fin (y.r + 1)) → Deg H) := (W.koszul y θ n a).range ⊔ .pi .univ fun U => (T #U j n).1 (a U)
  filter_upwards [eventually_all.2 low, eventually_colength (x := (∑ U, D U + (2 * 2 ^ (y.r + 1) + 4) * r) * W.unit n / 2) S.L V (fun e i j z k a b e =>
    (Submodule.map_sup ..).trans_le (sup_le_sup (by
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; refine ⟨diagonal z n a b v, funext fun U => ?_⟩
      simp only [LinearMap.coe_piMap, Pi.map_apply, Model.block_apply, map_sum]; exact sum_congr rfl fun V _ => ((z.endo.u n).comm (e V) (e U) _ _).symm)
      (Submodule.map_le_iff_le_comap.2 fun v m U t => k (near U).1.2 n _ ((z.endo.u n).app_mem (e U) (m U t))))) (o := o) (fun _ => by simp [o, slow, ne]) one_pos K0 0 (by
    have eq U : o U + S.L.up K = S.g + S.L.up K + #U • y.i.by θ := add_right_comm ..
    rw [div_lt_iff₀ (by positivity)]; refine (congrArg (fun a => xs ⊤ (V K a)) (show _ = fun U => F.deg (o U + S.L.up K) n by simp)).trans_lt ?_
    rw [exactnessDefectAt_eq, div_mul_cancel₀ _ (W.pos n).ne', div_le_iff₀ (W.pos n)] at small
    have key (a b : Finset (Fin (y.r + 1)) → Deg H) (e : a = b) : 2 * xs ⊤ (V K a) ≤ xs (.pi .univ (((⊤ : W.Sub) n).1 <| b ·)) (.pi .univ ((Z n).1 <| b ·)) -
        2 * xs (.map (W.koszul y θ n b) (.pi .univ (((⊤ : W.Sub) n).1 <| b ·))) (.pi .univ ((Z n).1 <| b ·)) + (∑ U, xs ⊤ ((T #U K n).1 (a U)) +
          ∑ U, letI x := xs ((Z n).1 (a U)) ((T #U K n).1 _) + xs ((T #U K n).1 (a U)) ((Z n).1 _); x + x) := by
      subst e; simp only [sum_add_distrib, ← relLength_pi₂, Pi.top_apply, GradedSubmodules.top_apply, Submodule.pi_top, Submodule.map_top, V]
      generalize Submodule.pi .univ ((Z n).1 <| a ·) = A, Submodule.pi .univ (fun U => (T #U K n).1 (a U)) = B, (W.koszul y θ n a).range = R
      linarith [relLength_triangle₂ R B A, relLength_triangle₂ ⊤ A B, excess_eq_sup_bot_sub_bot R B, relLength_of_le₂ (le_top (a := R ⊔ B)), relLength_of_le₂ (le_top (a := B)), relLength_nonneg A B]
    push_cast; linarith [(key _ _ (funext fun U => congrArg (F.deg · n) (eq U))).trans small, mul_pos (mul_pos p (Nat.cast_pos.2 K0)) (W.pos n)])] with i low high
  have row (U : Finset (Fin (y.r + 1))) : S.far i + #U • y.i.by θ = (S.add (#U • y.i.by θ)).far i := by simp only [far]; abel
  have sum := sum_le_sum fun U (_ : U ∈ univ) => (abs_le.1 (low U)).1
  rw [sum_sub_distrib, ← relLength_pi₂] at sum; simp only [space, unit, Pi.top_apply, GradedSubmodules.top_apply, Submodule.pi_top, ← sum_mul] at sum
  replace high := (congrArg (fun a => xs ⊤ (V (2 ^ i) a)) (funext fun U => congrArg (F.deg · n) ((S.add (#U • y.i.by θ)).far_eq i))).trans_le high
  refine (congrArg (fun a => 2 * xs ⊤ (V (2 ^ i) a) - xs ⊤ (.pi .univ fun U => (T #U (2 ^ i) n).1 (a U))) (funext fun U => congrArg (F.deg · n) (row U))).trans_le ?_
  simp only [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, unit, D, o] at sum high ⊢
  push_cast at sum; linear_combination 2 * high + sum + 10 * le_mul_of_one_le_left (mul_pos p (mul_pos (pow_pos four_pos i) (W.pos n))).le (one_le_pow₀ (n := y.r) one_le_two) +
    6 * mul_pos p (mul_pos (pow_pos four_pos i) (W.pos n))

theorem label_eq (S : Site W) (τ : ι → Transport.Test H) (n) (Q : (W.Y n).Cx H) (k : ℕ) :
    τ n (Rough.shift (F.deg (S.g + S.L.up k) n) Q.obj.chi) = τ n (Rough.shift (F.deg S.g n) Q.obj.chi) + k * (S.label τ n Q * W.unit n) := by
  rw [label, div_mul_cancel₀ _ (W.pos n).ne', ← smul_eq_mul, ← map_smul, ← map_add]; congr 1; ext a
  simpa [F.deg_add, S.L.deg_up, add_assoc] using chi_line (noZero_form (z := W.vertex F.fastAxis S.L.f) (divides_vertex F.fastAxis _ n)) rfl Q (a + F.deg S.g n) k

end Site

variable [NeZero d]

variable (d) in
theorem cost_exists_constant_of_span_eq (σ) : ∃ c, ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} {F : Lat.Frame ι X H} {w}, F.span w = σ → F.cost w = c := by
  obtain ⟨_, _, _, costs⟩ := cost_exists_constants_of_span_eq d σ
  by_contra! h
  obtain ⟨_, _, _, _, _, F, w, a, -⟩ := h 0; obtain ⟨_, _, _, _, _, _, _, b, ne⟩ := h (F.cost w)
  exact ne (by simp only [Frame.cost, Frame.ruleNearThresholdCost, Frame.irregularityLipschitzConstantCost, Frame.centre, costs a, costs b, a, b])

set_option maxHeartbeats 800000 in
variable (d) in
set_option maxHeartbeats 800000 in
theorem exists_rounds (σ N : ℕ) {q : ℕ} (fit : σ ≤ N ∧ start d σ N + σ < q) (A : ℝ) : ∃ C ≥ (1 : ℝ), ∀ {P ι κ : Type} [Divisors P] [Finite κ] {X : Summit.Model P d} {H} {F : Lat.Frame ι X H}
    {W : Lat.Stage F} (S : Site W) {Z : W.Sub} {e : ℕ} {r : ℝ} {𝒦 : Filter ℕ} [𝒦.NeBot] (𝒯 : Finset (ι → Transport.Test H)) {o : κ → Lat.Point} {T}, letI w := grid q 1 e 1
    F.span w = σ → (∀ τ ∈ 𝒯, F.Bounds w τ A) → S.g.Pos → S.g .slow = 1 → 𝒦 ≤ atTop → 0 < r → (∀ᶠ K in 𝒦, IsBoxed w (S.g + S.L.up K) Z (side d σ N) (r * K)) →
    e ≤ 1 ∧ F.r₁ < σ ∧ e * F.r₂ < σ → (∀ s ≤ q, ∀ᶠ K in 𝒦, IsSpread q e (S.g + grid q 0 0 s + S.L.up K) Z (r * K)) →
    (∀ k, (∃ a ≤ q, ∃ b ≤ e * (q - 1), grid q a b 0 = o k) ∧ IsFamily S.L (S.g + o k) (T k) ∧
      ∀ s ≤ start d σ N + 1, Rate atTop (fun K => gap (S.g + o k + S.L.up K + tick .slow q s) ↓Z ↓(T k K)) r) →
    ∀ᶠ K in 𝒦, Tamely W fun n Q => S.Rounds o T (C * r) n Q ∧ ∀ τ ∈ 𝒯, |S.label τ n Q - (test τ w (S.g + S.L.up K) (⊤ : W.Sub) - test τ w (S.g + S.L.up K) Z) / K| ≤ C * r := by
  have q0 := fit.2.pos
  obtain ⟨C₀, one, complex⟩ := exists_complex d σ N A
  obtain ⟨c, cost⟩ := cost_exists_constant_of_span_eq d σ
  generalize lead d σ N = b at complex
  obtain ⟨m, hm⟩ := exists_gt (side d σ N + b + 2)
  obtain ⟨C₁, l₁, l₂⟩ := ((eventually_ge_atTop (m : ℝ)).and (eventually_ge_atTop (5 * #(Iic fun _ : Dir => side d σ N) * m : ℝ))).exists
  have p₁ : 0 < C₁ := (Nat.cast_pos.2 hm.pos).trans_le l₁
  obtain ⟨C₂, l₃, l₄⟩ := ((eventually_ge_atTop (rowAgreementConstantCost σ (q - 1) * (rowAgreementConstantCost σ q * (C₀ * C₁ + 1)))).and (eventually_gt_atTop (2 * ((b + 1 : ℕ) + 1) : ℝ))).exists
  obtain ⟨C, l₅, l₆, l₇⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop (400 * q * C₂)).and (eventually_ge_atTop (2 * (C₀ * C₁ + 1) + (2 * b + 1) * (c * A * (6 * C₁)))))).exists
  refine ⟨C, l₅, fun {P ι κ _ _ X H F W} S Z e r 𝒦 _ 𝒯 o T span bounds pos slow top r0 boxed few spread near => ?_⟩
  have flat : grid q 1 e 1 .fast = 0 := by simp [grid]
  replace boxed := boxed_multiple top pos r0 boxed m
  have flaws := boxed.mono fun K h j (l : j ≤ b + 1) => ((h (j + 1) (by simp; omega)).koszulLength_le_of_isBoxed (by
    rw [show F.centre _ = centreOf d σ from span ▸ rfl, span, side, start]; omega) (by positivity)).trans (show _ ≤ C₁ * r * K by
      linarith only [mul_le_mul_of_nonneg_right l₂ (mul_nonneg r0.le K.cast_nonneg)])
  replace boxed := boxed.mono fun K h j (l : j + 1 < m) => (h (j + 1) (by simpa)).mono (s := C₁ * r * K) (by gcongr)
  filter_upwards [boxed, flaws, top (eventually_gt_atTop 0), top ((eventually_all_finset (Iic fun _ : Dir => side d σ N)).2 fun u _ =>
      rate_pole (L := S.L) Z (S.g + fun i => u i * grid q 1 e 1 i) (u .fast).succ_pos _ (mul_pos p₁ r0)),
    (eventually_all_finset 𝒯).2 fun τ k => (eventually_all_finset (Iic 1)).2 fun i l => rate_test (L := S.L) (Z := Z) (r := C₁ * r) (bounds τ k) top pos (b + i)
      (fun j k => .of_le (flaws.mono fun _ h => h j (by have := mem_Iic.1 l; omega))) _ (lt_add_of_pos_right _ r0),
    top (eventually_all.2 fun k => (near k).2.1.eventually_near (x := C₂ * r) (by obtain ⟨_, -, _, -, e⟩ := (near k).1; simp [← e, grid, slow]) q0 b.succ_pos (start d σ N) r0.le
      (by linarith only [mul_lt_mul_of_pos_right l₄ r0]) fun j l => (near k).2.2 _ (by omega)),
    (eventually_all_finset (Iic 1)).2 fun i li => (eventually_all_finset (Iic 1)).2 fun j lj => spread_multiple (j := b + 1 + i) (x := C₁ * r) top
      (spread (start d σ N + j) (by have := mem_Iic.1 lj; omega)) (by omega) (mul_lt_mul_of_pos_right (l₁.trans_lt' (Nat.cast_lt.2 (by have := mem_Iic.1 li; omega))) r0)]
    with K boxed flaws (K0 : 0 < K) poles tests rows spread
  replace spread := (eventually_all_finset _).2 fun i li => (eventually_all_finset _).2 fun j lj => (spread i li j lj).eventually (x := (C₀ * C₁ + 1) * r * K) few.1 few.2 fit.2
    (by positivity) (by gcongr; exact (le_mul_of_one_le_left p₁.le one).trans_lt (lt_add_one _))
  have corner i : S.g + S.L.up K + (b + i) • Dir.fast.by (K * S.L.f) = S.g + S.L.up ((b + i + 1) * K) := by ext1 j; cases j <;> simp [Leg.up]; ring
  refine (complex (Z := Z) (g := S.g + S.L.up K) (t := K * S.L.f) (r := C₁ * r * K) 𝒯 span flat (by simp [grid]) bounds (pos.add _) (by positivity) (fun u l => by
    have h := boxed (u .fast) (by have := l .fast; omega) u l
    rw [show (S.g + S.L.up K + fun i => _) = S.g + S.L.up ((u .fast + 1) * K) + fun i => u i * grid q 1 e 1 i by ext1 j; cases j <;> simp [Leg.up, flat]; ring]
    refine ⟨h.1, fun j => ?_⟩
    obtain rfl | ne := eq_or_ne j 2
    · intro; rw [add_right_comm, show (grid q 1 e 1 + Dir.fast.by (K * S.L.f)) (F.axis 2).i = K * S.L.f by simp [Frame.axis, flat]]; exact poles u (mem_Iic.2 l)
    rw [show (grid q 1 e 1 + Dir.fast.by (K * S.L.f)) (F.axis j).i = grid q 1 e 1 (F.axis j).i from add_eq_left.2 (Pi.single_eq_of_ne (F.axis_injective.ne ne) _)]; exact h.2 j)
    fun i l => by beta_reduce; rw [corner]; exact ⟨boxed _ (by omega), flaws _ (by omega)⟩).mp (((eventually_all.2 rows).and spread).mono fun n ⟨rows, spread⟩ Q ⟨p, thick, agrees, labels⟩ => ?_)
  have unit := W.pos n
  refine ⟨Site.Rounds.mono (r := 400 * q * (C₂ * r)) ⟨thick, p, fun k => ?_⟩ (by linarith only [mul_le_mul_of_nonneg_right l₆ r0.le]), fun τ k => ?_⟩
  · obtain ⟨x, lx, y, ly, eq⟩ := (near k).1
    refine (rows k Q p fun i li j lj => ?_).imp_right (·.mono fun i h => by rwa [← (S.add (o k)).far_eq] at h)
    rw [show S.g + o k + S.L.up ((b + 1 + i) * K) + tick .slow q (start d σ N + j) = S.g + grid q 0 0 (start d σ N + j) + S.L.up ((b + 1 + i) * K) + grid q x y 0 by
      rw [← eq]; ext1 j; cases j <;> simp [Leg.up, grid]]
    refine (spread i (mem_Iic.2 li) j (mem_Iic.2 lj) p (fun x _ y _ => ?_) x lx y ly).mono (by grw [← l₃]; exact le_of_eq (by ring))
    exact (agrees (fun | .one => x | .two => y | .fast => i | .slow => j | _ => 0) (by rintro ⟨⟩ <;> dsimp only <;> omega) li _
      (by congr 1; ext1 j; cases j <;> simp [Leg.up, grid] <;> ring)).mono (by linarith only [show 0 ≤ r * K * W.unit n by positivity])
  have a₀ := abs_le.1 (labels τ k 0 zero_le_one); have a₁ := abs_le.1 (labels τ k 1 le_rfl)
  have t i l := (abs_le.1 (tests τ k i (mem_Iic.2 l))).imp (mul_le_mul_of_nonneg_right · unit.le) (mul_le_mul_of_nonneg_right · unit.le)
  beta_reduce at a₀ a₁; rw [corner, S.label_eq] at a₀ a₁; rw [cost span] at t
  rw [sub_div' (by positivity), abs_div, Nat.abs_cast, div_le_iff₀ (by positivity)]; grw [← l₇, abs_le]
  constructor <;> refine le_of_mul_le_mul_right ?_ unit <;> have t₀ := t 0 zero_le_one <;> have t₁ := t 1 le_rfl <;> push_cast at a₀ a₁ t₀ t₁ <;> linarith only [a₀, a₁, t₀, t₁]

end FormsAsCovers.Summit.Products.Generic
