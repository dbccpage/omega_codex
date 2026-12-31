import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.AsymptoticLinearity

noncomputable section

namespace FormsAsCovers.Summit.Products.Generic

open GaussianFoundations.Laurent QuaternionForms Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage Finset Steps

theorem eventually_square {a b : ℝ} (l : a < b) (C : ℝ) : ∀ᶠ i : ℕ in atTop, a * 4 ^ i + C * 2 ^ i ≤ b * 4 ^ i :=
  (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop (sub_pos.2 l)).eventually_ge_atTop C).mono fun i h => by
    grw [h, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; linarith

theorem le_of_subadditive {u : ℕ → ℝ} (h : Subadditive u) (p : ∀ i, 0 ≤ u i) {k} (k0 : 0 < k) (i) : u i ≤ i / k * u k + ∑ r ∈ range k, u r := by
  have := h.apply_mul_add_le (i / k) k (i % k)
  rw [Nat.div_add_mod'] at this
  exact this.trans (add_le_add (mul_le_mul_of_nonneg_right Nat.cast_div_le (p k)) (single_le_sum (fun r _ => p r) (mem_range.2 (i.mod_lt k0))))

theorem exists_le_product {u : ℕ → ℕ → ℝ} (p : ∀ i j, 0 ≤ u i j) (left : ∀ j, Subadditive (u · j)) (right : ∀ i, Subadditive (u i)) {k l} (k0 : 0 < k) (l0 : 0 < l) :
    ∃ C ≥ 0, ∀ i j, u i j ≤ i * j * (u k l / (k * l)) + C * (i + j + 1) := by
  obtain ⟨C, a, b, c, z⟩ := ((eventually_ge_atTop ((∑ r ∈ range l, u k r) / k)).and <| (eventually_ge_atTop (∑ r ∈ range k, u r 1)).and <|
    (eventually_ge_atTop (∑ r ∈ range k, u r 0)).and (eventually_ge_atTop 0)).exists
  refine ⟨C, z, fun i j => (le_of_subadditive (left j) (p · j) k0 i).trans ?_⟩
  grw [le_of_subadditive (right k) (p k) l0 j, sum_le_sum (s := range k) fun r _ => le_of_subadditive (right r) (p r) one_pos j]
  simp only [sum_add_distrib, ← mul_sum, sum_range_one, Nat.cast_one, div_one]
  linear_combination (i : ℝ) * a + (j : ℝ) * b + c

variable {P ι α : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W : Lat.Stage F} {e : Lat.Point} {n : ι} [Fintype α]

abbrev diagonal (z : W.Scalar e) (n) (a b : α → Deg H) := LinearMap.piMap fun l => (z.endo.u n).app (a l) (b l)

theorem powers_onto {ν : Deg H} (z : Fin 2 → W.Scalar e) (onto : ∀ g, ((⨆ j, (z j).endo.push ⊤) n).1 (ν + F.deg (g + e + e) n) = ⊤) (g) (a b : ℕ) :
    (((z 0).endo.push^[a] ⊤ ⊔ (z 1).endo.push^[b] ⊤) n).1 (ν + F.deg (g + (a + b) • e) n) = ⊤ := by
  induction a generalizing b with
  | zero => simp
  | succ a ih => induction b with
    | zero => simp
    | succ b ih' =>
      have row := onto (g + (a + b) • e); have left := ih (b + 1)
      rw [show g + (a + b) • e + e + e = g + (a + 1 + (b + 1)) • e by module] at row; rw [show a + (b + 1) = a + 1 + b by ring] at left
      have deg : ν + F.deg (g + (a + 1 + b) • e) n + F.deg e n = ν + F.deg (g + (a + 1 + (b + 1)) • e) n := by rw [add_assoc ν, ← F.deg_add]; congr 2; module
      have key j {V : W.Sub} (h : (V n).1 (ν + F.deg (g + (a + 1 + b) • e) n) = ⊤) := ((z j).push_apply ⊤ deg).trans ((congrArg _ h.symm).trans ((z j).push_apply V deg).symm)
      rw [eq_top_iff, ← row, Sub.iSup_apply]
      have le {U V : W.Sub} (h : U ≤ V) := h n (ν + F.deg (g + (a + 1 + (b + 1)) • e) n)
      exact iSup_le (Fin.forall_fin_two.2 ⟨(key 0 left).trans_le (le ((z 0).endo.gc_push.l_sup.trans_le (sup_le_sup (Function.iterate_succ_apply' _ a ⊤).ge ((z 0).push_le _)))),
        (key 1 ih').trans_le (le ((z 1).endo.gc_push.l_sup.trans_le (sup_le_sup ((z 1).push_le _) (Function.iterate_succ_apply' _ b ⊤).ge)))⟩)

theorem relLength_top_le_add {e'} (x : W.Scalar e) (y : W.Scalar e') {a b c : α → Deg H} (p : ∀ l, a l + F.deg e n = c l) (q : ∀ l, b l + F.deg e' n = c l)
    (onto : ∀ l, ((x.endo.push ⊤ ⊔ y.endo.push ⊤) n).1 (c l) = ⊤) {A B C} (h : Submodule.map (diagonal x n a c) A ≤ C) (k : Submodule.map (diagonal y n b c) B ≤ C) :
    xs ⊤ C ≤ xs ⊤ A + xs ⊤ B := by
  refine (relLength_mono₂ (fun v _ => ?_) le_rfl).trans ((relLength_sup_le₂ ..).trans (add_le_add ((relLength_mono₂ le_rfl h).trans (relLength_map_le₂ _ ⊤ _)) ((relLength_mono₂ le_rfl k).trans (relLength_map_le₂ _ ⊤ _))))
  choose s m t o eq using fun l => Submodule.mem_sup.1 ((onto l).ge (Submodule.mem_top (x := v l)))
  choose s' _ f using fun l => (x.push_apply ⊤ (p l)).le (m l)
  choose t' _ g using fun l => (y.push_apply ⊤ (q l)).le (o l)
  exact Submodule.mem_sup.2 ⟨s, ⟨s', trivial, funext f⟩, t, ⟨t', trivial, funext g⟩, funext eq⟩

variable (L : Leg ι)

def Grows (T : ℕ → W.Sub) : Prop := ∀ j, pencilSpan L (T j) ≤ T (j + 1)

variable {L} in
theorem Grows.pole {T : ℕ → W.Sub} (h : Grows L T) (j a b) : (pole W L j b).endo.push (T a) ≤ T (a + b) := by
  refine (congrFun (push_vertex F.fastAxis L.f j b) _).trans_le ((push_le_pencilSpan L j b _).trans ?_)
  induction b with
  | zero => rfl
  | succ b ih => rw [Function.iterate_succ_apply']; exact (pencilSpan_mono L ih).trans (h _)

theorem eventually_colength_near {ν : α → Deg H} (cv : ∀ l, IsConvex (ν l).1) (V : ℕ → ∀ a : α → Deg H, Submodule (W.Y n).Cᵐᵒᵖ (∀ l, (W.M n).obj (a l)))
    (keeps : ∀ ⦃e i j⦄ (z : W.Scalar e), (∀ ⦃T⦄, Grows L T → z.endo.push (T i) ≤ T j) → ∀ ⦃a b⦄, (∀ l, a l + F.deg e n = b l) → (V i a).map (diagonal z n a b) ≤ V j b)
    {o : α → Lat.Point} {s : ℚ≥0} (slow : ∀ l, o l .slow = s) (s0 : 0 < s) {K} (K0 : 0 < K) (t : ℚ≥0) {x : ℝ}
    (lt : xs ⊤ (V K fun l => ν l + F.deg (o l + L.up K + Dir.slow.by t) n) / (K * (s + t)) < x) :
    ∀ᶠ i in atTop, xs ⊤ (V (2 ^ i) fun l => ν l + F.deg (o l + L.up (2 ^ i) + Dir.slow.by (2 ^ i)) n) ≤ x * 4 ^ i := by
  obtain ⟨N, N0, a, b, rfl, rfl⟩ : ∃ N : ℕ, 0 < N ∧ ∃ a b : ℕ, s = a / N ∧ t = b / N :=
    ⟨s.den * t.den, by positivity, s.num * t.den, s.den * t.num, by push_cast; rw [mul_div_mul_right _ _ (by simp), mul_div_mul_left _ _ (by simp)]; simp [NNRat.num_div_den]⟩
  let row (i j : ℕ) l := Function.update (o l) .slow 0 + L.up i + Dir.slow.by (j * (N : ℚ≥0)⁻¹)
  have eq i j l : row i (a + j) l = o l + L.up i + Dir.slow.by (j / N) := by ext1 k; cases k <;> simp [row, slow, Leg.up]; ring
  have fast i k j l : row i j l + L.up k = row (i + k) j l := by simp only [row, L.up_add]; abel
  have next i j (k : ℕ) l : row i j l + Dir.slow.by (k * (N : ℚ≥0)⁻¹) = row i (j + k) l := by simp only [row, Nat.cast_add, add_mul, Pi.single_add, add_assoc]
  have deg {ν g e c} (h : g + e = c) : ν + F.deg g n + F.deg e n = ν + F.deg c n := by rw [← h, F.deg_add, add_assoc]
  obtain ⟨C, C0, le⟩ := exists_le_product (u := fun i j => xs ⊤ (V i fun l => ν l + F.deg (row i j l) n)) (fun _ _ => relLength_nonneg ..)
    (fun j i k => relLength_top_le_add (pole W L 0 k) (pole W L 1 i) (deg <| fast i k j ·) (add_comm k i ▸ (deg <| fast k i j ·)) (fun l => by
      erw [push_vertex F.fastAxis L.f 0 k, push_vertex F.fastAxis L.f 1 i, show row (i + k) j l = row 0 j l + (k + i) • Dir.fast.by L.f by
        ext1 c; cases c <;> simp [row, Leg.up, add_comm]]
      exact powers_onto _ (fun g => vertex_onto F.fastAxis rfl _ (a := ν l + F.deg g n) (Divisors.add_mem (cv l) (F.convex_deg g n)) (by simp only [F.deg_add, add_assoc])) ..)
      (keeps _ (fun _ h => h.pole _ _ _) (deg <| fast i k j ·)) (add_comm k i ▸ keeps _ (fun _ h => h.pole _ _ _) (deg <| fast k i j ·)))
    (fun i j k => relLength_top_le_add (W.vertex F.slowAxis (k * (N : ℚ≥0)⁻¹) 0) (W.vertex F.slowAxis (j * (N : ℚ≥0)⁻¹) 1) (deg <| next i j k ·) (add_comm k j ▸ (deg <| next i k j ·)) (fun l => by
      rw [push_vertex, push_vertex, show row i (j + k) l = row i 0 l + (k + j) • Dir.slow.by (N : ℚ≥0)⁻¹ by ext1 c; cases c <;> simp [row, add_comm]]
      exact powers_onto _ (fun g => vertex_onto F.slowAxis rfl _ (a := ν l + F.deg g n) (Divisors.add_mem (cv l) (F.convex_deg g n)) (by simp only [F.deg_add, add_assoc])) ..)
      (keeps _ (fun T _ => Scalar.push_le _ (T i)) (deg <| next i j k ·)) (keeps _ (fun T _ => Scalar.push_le _ (T i)) (add_comm k j ▸ (deg <| next i k j ·))))
    K0 (l := a + b) (Nat.add_pos_left (Nat.pos_of_ne_zero (by rintro rfl; simp at s0)) _)
  have z := relLength_nonneg ⊤ (V K fun l => ν l + F.deg (o l + L.up K + Dir.slow.by (b / N)) n)
  have same i j := congrArg (fun r : α → Lat.Point => xs ⊤ (V i fun l => ν l + F.deg (r l) n)) (funext (eq i j))
  beta_reduce at same le; rw [same] at le
  generalize xs ⊤ (V K fun l => ν l + F.deg (o l + L.up K + Dir.slow.by (b / N)) n) = y at z le lt
  refine (eventually_square lt (a * (y / (K * (a + b))) + C * (N + a + 2))).mono fun i h => le_trans ?_ h
  have := le (2 ^ i) (a + N * 2 ^ i)
  rw [same, show ((N * 2 ^ i : ℕ) / N : ℚ≥0) = 2 ^ i by push_cast; field_simp] at this
  refine this.trans ?_
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; push_cast; rw [← add_div, ← mul_div_assoc (K : ℝ), div_div_eq_mul_div]
  linear_combination C * (a + 1) * one_le_pow₀ (n := i) (one_le_two (α := ℝ))

theorem eventually_colength (V : ℕ → ∀ a : α → Deg H, Submodule (W.Y n).Cᵐᵒᵖ (∀ l, (W.M n).obj (a l)))
    (keeps : ∀ ⦃e i j⦄ (z : W.Scalar e), (∀ ⦃T⦄, Grows L T → z.endo.push (T i) ≤ T j) → ∀ ⦃a b⦄, (∀ l, a l + F.deg e n = b l) → (V i a).map (diagonal z n a b) ≤ V j b)
    {o : α → Lat.Point} {s : ℚ≥0} (slow : ∀ l, o l .slow = s) (s0 : 0 < s) {K} (K0 : 0 < K) (t : ℚ≥0) {x : ℝ}
    (lt : xs ⊤ (V K fun l => F.deg (o l + L.up K + Dir.slow.by t) n) / (K * (s + t)) < x) :
    ∀ᶠ i in atTop, xs ⊤ (V (2 ^ i) fun l => F.deg (o l + L.up (2 ^ i) + Dir.slow.by (2 ^ i)) n) ≤ x * 4 ^ i := by
  have eq j (a : α → Deg H) := congrArg (fun a => xs ⊤ (V j a)) (funext fun l => zero_add (a l))
  exact (eventually_colength_near L (ν := fun _ => 0) (fun _ => (convex P).Convex.zero_mem) V keeps slow s0 K0 t ((congrArg (· / _) (eq ..)).trans_lt lt)).mono fun _ => (eq ..).ge.trans

end FormsAsCovers.Summit.Products.Generic
