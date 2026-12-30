import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.RelationsBetweenSteps
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.RelationCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.GenericStabilityQuery

noncomputable section

namespace FormsAsCovers.Summit.Products.Generic

open Grand.Limit Filter Topology Products.Lat Products.Lat.Stage Finset Steps

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W : Lat.Stage F} {g : Lat.Point} {Q s q t : ℕ}
  {A N Ker : W.Sub} {ξ x : ℝ} {L : Leg ι} {𝒦 : Filter ℕ} {n : ℚ≥0 → ℕ} {r r' : ℕ → ℝ} {p : Presented W}

theorem sits_image (h : SingleSlice.IsImage g A) (t k) : Sits (g + t + L.up (k + 1)) ↓A ↓((pencilSpan L)^[k] A) := by
  obtain ⟨κ, _, v, early, e⟩ := h
  nth_rw 1 [← e, ← sup_univ_eq_iSup, principal_finsetSup, sup_univ_eq_iSup]
  refine .iSup_le fun j => ?_
  obtain ⟨o, z, rfl⟩ := (early j).split
  have lin := ((isLinear (formula_pencilSpan (W := W) L (.top (z.add t)) k)).add (L.up 1)).cast (e := o + t + L.up (k + 1)) (by rw [L.up_add, add_assoc (o + t)])
  have : Sits _ _ _ := (excess_le_gap₂ ..).trans ((gap_map_le (IsLinear.top lin.pos).part lin.part lin.pos (v j).2).trans (gap_eq_zero.2 ⟨top_sits L _ k, .of_le (down_mono le_top)⟩).le)
  rw [Endo.map_principal, Endo.map_principal, Function.Semiconj.iterate_right (push_pencilSpan (v j).2) k] at this
  rw [add_right_comm o, add_right_comm (o + t)]; exact this.mono le_rfl (down_mono ((pencilSpan_mono L).iterate k (e ▸ le_iSup (v · |>.2.push ⊤) j)))

def Close (L : Leg ι) (Ker N : W.Sub) (g : Lat.Point) (Q s : ℕ) (𝒦 : Filter ℕ) (ξ : ℝ) : Prop :=
  ∀ k, ∀ᶠ K in 𝒦, ∀ a ≤ Q, ∀ b, b + s ≤ Q → letI near j := gap (g + grid Q a b 0 + L.up (K + (k + 1))) ↓N ↓(L.big K j (L.small Ker)) ≤ ξ * K; near (k + 1) ∧ near k

omit [NeZero d] in
theorem Close.mono (h : Close L Ker N g Q s 𝒦 ξ) (l : ξ ≤ x) : Close L Ker N g Q s 𝒦 x := fun k =>
  (h k).mono fun _ h a la b lb => (h a la b lb).imp (le_trans · (by gcongr)) (le_trans · (by gcongr))

omit [NeZero d] in
theorem rate_fibre (L : Leg ι) (g k) : Rate atTop (fun K => exc (g + L.up (K + (k + 1))) ↓(L.fibre (⊥ : W.Sub) (range (K + 1))) ↓⊥) 0 :=
  Rate.mono (within_fibre L (g + L.up k)) fun K => le_of_eq (by congr 1; simp only [L.up_add]; abel)

theorem close_relations {u : Presented W} (h : Sound L p.ker g Q n r) (h' : Sound L p.ker (g + L.up 1) Q n r') (big : F.r₁ + F.r₂ < s ∧ (s + 1) * s ≤ Q) (top : 𝒦 ≤ atTop)
    (rel : SingleSlice.Relates u p (g + grid Q s s 0) x) (lt : x < ξ) {y : ℕ → ℝ} (sum : ∀ᶠ K in 𝒦, ∑ j ∈ range (K + 1), y j ≤ ξ * K) (le : r ≤ y ∧ r' ≤ y)
    (rows : ∀ j, ∀ a ≤ Q, ∀ b ≤ Q, letI o := grid Q a b 0; letI N := L.small p.ker j
      torsion (vertices W F.first (s / Q)) (g + L.up 1 + o) N ≤ y j ∧ exc (g + o) ↓⊤ ↓N - exc (g + L.up 1 + o) ↓⊤ ↓N ≤ y j) :
    Close L p.ker (relations u (s / Q) (s / (2 * Q))) g Q s 𝒦 ((F.r₂ + 4 + (F.r₂ + 2) ^ (Q + 1) * (F.r₁ + 2) ^ (Q + 1)) * ξ) := fun k => by
  obtain ⟨z, a, b⟩ := exists_between lt
  have x0 := (excess_nonneg₃ ..).trans rel.ge
  filter_upwards [sum, top ((tendsto_add_atTop_nat (k + 1)).eventually (Within.pencilSpan (L := L) rel.ge z a)),
    top ((rate_fibre (W := W) L (g + grid Q s s 0) k).add (.const (z * (k + 1))) (ξ - z) (by linarith))] with K sum (first : _ ≤ _) (rest : _ ≤ _)
  have row o : g + L.up (K + (k + 1)) + o = g + L.up 1 + o + L.up (K + k) := by simp only [L.up_add]; abel
  have ov := (L.over_small h.lt p.ker).add; have ov' := (L.over_small h'.lt p.ker).add
  replace sum {v : ℕ → ℝ} (l : ∀ j, v j ≤ y j) := (sum_le_sum fun j _ => l j).trans sum
  have steady a (la : a ≤ Q) b (lb : b ≤ Q) : gap (g + L.up (K + (k + 1)) + grid Q a b 0) ↓(L.big K (k + 1) (L.small p.ker)) ↓(L.big K k (L.small p.ker)) ≤ ξ * K := by
    rw [gap_of_le (L.big_succ_le _)]; nth_rw 2 [row]
    rw [add_right_comm, (ov _).excess_top_big_eq_sum, (ov' _).excess_top_big_eq_sum, ← sum_sub_distrib]; exact sum (rows · a la b lb |>.2)
  intro a la b lb; beta_reduce; rw [add_right_comm]
  refine (fun h => ⟨le_trans h (by linarith only [(gap_nonneg ..).trans (steady a la b (by omega))]),
    (gap_trans ..).trans ((add_le_add h (steady a la b (by omega))).trans_eq (by ring))⟩ : _ ≤ (F.r₂ + 3 + (F.r₂ + 2) ^ (Q + 1) * (F.r₁ + 2) ^ (Q + 1)) * (ξ * K) → _) ?_
  refine gap_relations (B := L.big K k (L.small p.ker)) ⟨big.1, by nlinarith only [big.2, big.1.pos]⟩ (mul_nonneg (by linarith) K.cast_nonneg) ?_ (fun t => ?_)
    (fun a la b lb => ⟨fun l => ?_, fun l => ?_, ?_, ?_, (excess_swap_le_gap ..).trans (steady a la b lb)⟩) la lb
  · grw [add_right_comm, excess_congr_of_gap_eq_zero (sits_pencilSpan (ov _).lt K _) gap_self, principal_sup, excess_sup_left_le,
      (excess_mono₂ le_rfl (down_mono (show _ ≤ u.ker from pencilSpan_anti L u.ker (Nat.zero_le _))) _).trans first, excess_mono₂ le_rfl (down_mono (bot_le (a := u.ker)))]
    push_cast; linarith only [rest]
  · obtain ⟨A, image, sub⟩ := rel.le
    have a := (sub (t + L.up (K + k + 1))).1
    have c := excess_iterate_pencilSpan_le L (sub (t + L.up 1)).2 (K + k)
    rw [← add_assoc] at a; rw [show g + grid Q s s 0 + (t + L.up 1) + L.up (K + k) = g + grid Q s s 0 + t + L.up (K + k + 1) by simp only [L.up_add]; abel] at c
    rw [add_assoc, row]; refine Sits.trans ?_ (gap_eq_zero.1 (sits_pencilSpan (ov' _).lt K k)).2
    convert ((a.trans (sits_image image t _)).trans (c.trans (by simp))).mono le_rfl (down_mono le_sup_left) using 1; simp only [L.up_add]; abel
  · rw [add_right_comm]; exact ((ov _).fault_big (isIrregularityMeasure_koszul ..) K _).trans (sum fun j => le_trans (by
      rw [← Nat.cast_one (R := ℚ≥0)]; simpa [add_assoc, grid_add] using h.first j b lb a 1 one_pos (by omega) 0) (le.1 j))
  · rw [add_right_comm]; exact ((ov _).fault_big (isIrregularityMeasure_koszul ..) K _).trans (sum fun j => le_trans (by
      rw [← Nat.cast_one (R := ℚ≥0)]; exact h.second j a la 0 (by simp) b 1 one_pos (by omega)) (le.1 j))
  · rw [row]; exact ((ov' _).fault_big (isIrregularityMeasure_torsion _) K k).trans (sum (rows · a la b lb |>.1))
  · rw [row]; exact ((ov' _).fault_big (isIrregularityMeasure_torsion _) K k).trans (sum fun j => (torsion_le_fault ..).trans
      ((h'.second j a la 0 (by simp) b s big.1.pos (by grw [show F.r₂ ≤ s by omega, big.2]; omega)).trans (le.2 j)))

structure Even (Q s : ℕ) (g : Lat.Point) (N : W.Sub) (x : ℝ) : Prop where
  first (b : ℕ) : b + s ≤ Q → Regular Q (g + grid Q 0 b 0) N x
  second : ∀ a ≤ Q, ∀ u ≤ Q, ∀ b, ∀ t > 0, b + (F.r₂ + 1) * t + s ≤ Q → fault (W.vertex F.second (t / (2 * Q))) (g + grid Q a b u) N ⊤ ≤ x

omit [NeZero d]

theorem Even.coarse (h : Even (t * q) s g N x) (p : 0 < t) (le : s ≤ t) : Even q 1 g N x := by
  refine ⟨fun b l => regular_coarse (grid_mul p q 0 b 0 ▸ h.1 _ (by nlinarith only [l, le, p])) p, fun a la u lu b k z l => ?_⟩
  have := h.2 (t * a) (by gcongr) (t * u) (by gcongr) (t * b) (t * k) (by positivity) (by nlinarith only [l, le, p])
  rwa [grid_mul p, Nat.cast_mul, Nat.cast_mul, mul_left_comm, mul_div_mul_left _ _ (by positivity)] at this

theorem Close.even (c : Close L Ker N g Q s 𝒦 ξ) (h : Sound L Ker g Q n r) (lin : IsLinear g N) (p : 0 ≤ ξ) (sum : ∀ᶠ K in 𝒦, ∑ j ∈ range (K + 1), r j ≤ ξ * K)
    (le : (1 + 2 ^ (F.r₁ + F.r₂ + 1) * 4) * ξ ≤ x) : ∀ᶠ K in 𝒦, Even Q s (g + L.up 3 + L.up K) N (x * K) := by
  filter_upwards [c 2, sum] with K near sum
  have key (y : F.Axis) (θ) (ly : y.r ≤ F.r₁ + F.r₂) a b u (lu : u ≤ Q) (small : ∀ j, fault (W.vertex y θ) (g + grid Q a b u) (L.small Ker j) ⊤ ≤ r j)
      (rows : ∀ k ≤ y.r + 1, ∃ a' ≤ Q, ∃ b', b' + s ≤ Q ∧ grid Q a b u + k • y.i.by θ = grid Q a' b' 0 + tick .slow Q u) :
      fault (W.vertex y θ) (g + L.up 3 + L.up K + grid Q a b u) N ⊤ ≤ x * K := by
    rw [show g + L.up 3 + L.up K + grid Q a b u = g + grid Q a b u + L.up (K + 3) by rw [L.up_add]; abel]
    have ov := (L.over_small h.lt Ker).add
    refine ((isIrregularityMeasure_koszul y θ).le_add (N := L.big K 3 (L.small Ker)) (r := 2 * (ξ * K)) fun U => ?_).trans ?_
    · obtain ⟨a, la, b, lb, e⟩ := rows #U (by simpa using U.card_le_univ)
      grw [add_right_comm, add_assoc g, e, ← add_assoc, add_right_comm, gap_comm, ((lin.add _).add _).gap_slow_le ((ov _).isLinear (h.linear · |>.add _) K 3)
        (le_add_right (le_add_right ((tick_le lu).trans h.one))), ← (near a la b lb).1]
    grw [((ov _).fault_big (isIrregularityMeasure_koszul y θ) K 3).trans ((sum_le_sum fun j _ => small j).trans sum), ← le, ← ly]
    simp only [Fintype.card_finset, Fintype.card_fin]; push_cast; linarith only []; norm_num
  refine ⟨fun b lb a t z l u lu => ?_, fun a la u lu b t z l => key _ _ le_add_self a b u lu (h.second · a la u lu b t z (by omega)) fun k m =>
    ⟨a, la, b + k * t, by grw [m, l], by ext1 i; cases i <;> simp [grid]; ring⟩⟩
  rw [add_assoc, grid_add]; simp only [zero_add, add_zero]
  exact key _ _ le_self_add a b u lu (fun j => by simpa [add_assoc, grid_add] using h.first j b (by omega) a t z l u lu) fun k m =>
    ⟨a + k * t, by grw [m, l], b, lb, by ext1 i; cases i <;> simp [grid]; ring⟩

theorem gap_query {𝒟 : Lat.Family W} {c} (u : Query 𝒟 p L q c) (lt : L.f < g .fast) (lin : IsLinear g N) (small : ∀ j, IsLinear g (L.small p.ker j)) {K}
    (first : gap (g + L.up (K + 3)) ↓N ↓(L.big K 3 (L.small p.ker)) ≤ x)
    (rows : ∀ a ≤ q, gap (g + grid q a 0 0 + L.up 1 + L.up (K + (3 + u.k))) ↓N ↓(L.big K (3 + u.k) (L.small p.ker)) ≤ x) :
    gap (g + L.up (K + 3)) ↓(u.solve N ⊔ N) ↓(u.total K 3) ≤ (2 * c + 3) * x := by
  have ov := L.over_small lt p.ker; have top e := (IsLinear.top (W := W) ((lin.pos.add (L.up (K + 3))).add e)).part
  have row a : g + L.up (K + 3) + (grid q a 0 0 + Dir.fast.by L.f + L.up u.k) = g + grid q a 0 0 + L.up 1 + L.up (K + (3 + u.k)) := by simp only [L.up_add, L.up_one]; abel
  have := gap_solve (r := x) u.plain (lin.pos.add (L.up (K + 3))) (fun _ => ⟨top _, top _, gap_self.trans_le ((gap_nonneg ..).trans first)⟩)
    (J := fun _ => ↓N) (J' := fun _ => ↓(L.big K (3 + u.k) (L.small p.ker))) fun j => by
      beta_reduce; rw [row]; exact ⟨(((lin.add _).add _).add _).part, (((ov.add _).add _).isLinear (small · |>.add _ |>.add _) K _).part, rows _ (u.right j).is_le⟩
  rw [solve_principal, solve_principal] at this
  have eq : u.solve (L.big K (3 + u.k) (L.small p.ker)) ⊔ L.big K 3 (L.small p.ker) = u.solve _ ⊔ L.fibre ⊥ (range (K + 1)) ⊔ _ :=
    (congrArg _ (sup_of_le_right (L.big_eq.ge.trans' le_sup_right)).symm).trans (sup_assoc ..).symm
  grw [gap_trans _ _ ↓(u.solve (L.big K (3 + u.k) (L.small p.ker)) ⊔ L.big K 3 (L.small p.ker))]; nth_rw 2 [eq]
  rw [show u.total K 3 = _ from L.big_sup (K := K) (k := 3) (N := fun l => u.part (L.small p.ker l) l) (Z := L.small p.ker)]
  simp only [principal_sup _ (L.big K 3 _), principal_sup _ N]
  exact (add_le_add ((gap_sup ..).trans (add_le_add this first)) ((gap_sup ..).trans (add_le_add (u.gap_big ov K 3).le gap_self.le))).trans_eq (by simp; ring)

end FormsAsCovers.Summit.Products.Generic
