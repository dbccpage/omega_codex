import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Filtration.SmallKernels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Filtration.TightSums

noncomputable section
namespace FormsAsCovers.Summit.Products.Lat.Flight
open Grand.Limit Stage Finset Row Filter Topology

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {𝒟 : Family W} {Δ : Deform F} {g : Point}
  {w w' : Weight} {e e' m κ γ δ U : ℝ} {Y : ℕ → W.Part} {N : ℕ} {p p' : ℕ → ℝ → Prop}
local notation "𝐞" => Dir.by Dir.one 1
local notation "𝐟" => Dir.by Dir.two 1

def Shared (N : ℕ) (e : ℝ) (p : ℕ → ℝ → Prop) : Prop := ∃ u : ℕ → ℝ, ∑ n ∈ range N, u n ≤ e ∧ ∀ n < N, p n (u n)

theorem Shared.imp (h : Shared N e p) (l : e ≤ e') (f : ∀ n < N, ∀ x, p n x → p' n x) : Shared N e' p' := let ⟨u, a, b⟩ := h; ⟨u, a.trans l, fun n l => f n l _ (b n l)⟩

theorem Shared.snoc (h : Shared N e p) (k : p N e') : Shared (N + 1) (e + e') p := by
  obtain ⟨u, a, b⟩ := h
  refine ⟨fun n => if n < N then u n else e', ?_, Nat.forall_lt_succ_right.2 ⟨fun n l => by simpa [l] using b n l, by simpa⟩⟩
  rw [sum_range_succ, sum_ite_of_true fun _ => mem_range.1]; simpa

theorem Shared.and (h : Shared N e p) (k : Shared N e' p') : Shared N (e + e') fun n x => ∃ a b, p n a ∧ p' n b ∧ a + b = x :=
  let ⟨u, a, b⟩ := h; let ⟨v, x, y⟩ := k; ⟨u + v, sum_add_distrib.trans_le (add_le_add a x), fun n l => ⟨_, _, b n l, y n l, rfl⟩⟩

structure Run (Δ : Deform F) (𝒟 : Family W) (w : Weight) (κ : ℝ) (g : Point) (Y : ℕ → W.Part) (N : ℕ) (m e : ℝ) : Prop where
  mono : Monotone Y
  isDef (n : ℕ) : 𝒟.Def g (Y n)
  size : exc g (Y (N + 1)) (Y 0) ≤ m
  taut : Taut Δ 𝒟 w g (Y 0) (Y (N + 1)) e
  low : ∃ τ, (N + 1) * τ ≤ e ∧ ∀ n ≤ N, IsLow Δ 𝒟 (w.both κ) g (Y 0) (Y n) τ

variable (Δ) in
def ends (h : ∀ n, 𝒟.Def g (Y n)) (N j : ℕ) (n : Fin N) : Δ.At 𝒟 g := ⟨Y (n + j), h _⟩

section
variable [fits : Δ.Fits 𝒟] (h : ∀ n, 𝒟.Def g (Y n))

theorem len_pi {I J : Fin N → Δ.At 𝒟 g} (l : I ≤ J) : len J - len I = ∑ n, exc g (J n).1 (I n).1 := by
  simp only [pi_len, ← sum_sub_distrib]; exact sum_congr rfl fun n _ => (ex_of_ge (l n)).symm.trans (Slices.ex_val ..)

theorem val_ends (w : Weight) (N) : w.val (ends Δ h N 1) - w.val (ends Δ h N 0) = value Δ 𝒟 w g (Y N) - value Δ 𝒟 w g (Y 0) := by
  rw [w.val_pi, w.val_pi, ← sum_sub_distrib, ← sum_range_sub fun n => value Δ 𝒟 w g (Y n), sum_range]; rfl

theorem shared_of (t : Tight w (ends Δ h N 0) (ends Δ h N 1) e) : Shared N (3 * e) fun n => Taut Δ 𝒟 w g (Y n) (Y (n + 1)) := by
  obtain ⟨u, a, b⟩ := tight_split t
  exact ⟨fun n => if l : n < N then u ⟨n, l⟩ else 0, by simpa [sum_range] using a, fun n l => by simp only [l, ↓reduceDIte]; exact .of (b ⟨n, l⟩)⟩

namespace Run
variable (r : Run Δ 𝒟 w κ g Y N m e)

theorem len_le : len (ends Δ r.isDef (N + 1) 1) - len (ends Δ r.isDef (N + 1) 0) ≤ m :=
  (len_pi (I := ends Δ r.isDef _ 0) (J := ends Δ r.isDef _ 1) fun n => r.mono n.1.le_succ).trans_le (((sum_range _).symm.trans (sum_excess_succ r.mono g _)).trans_le r.size)

theorem steps (a : w'.m ≤ w.m) (b : w'.s ≤ w.s + 1) (c : w.l + κ ≤ w'.l) (last : Low (L := Δ.At 𝒟 g) w' ⟨_, r.isDef 0⟩ ⟨_, r.isDef (N + 1)⟩ (2 * e)) :
    Low w' (ends Δ r.isDef (N + 1) 0) (ends Δ r.isDef (N + 1) 1) (3 * e) := by
  obtain ⟨τ, small, low⟩ := r.low
  have k n l := (low_iff (Δ := Δ) (I := ⟨_, r.isDef 0⟩) (J := ⟨_, r.isDef n⟩)).2 (low n l)
  obtain ⟨u, s, h⟩ := Shared.snoc (N := N) (p := fun n => Low (L := Δ.At 𝒟 g) w' ⟨_, r.isDef 0⟩ ⟨_, r.isDef (n + 1)⟩) ⟨fun _ => τ, le_rfl, fun n l => (k _ l).weight a b c⟩ last
  rw [sum_const, card_range, nsmul_eq_mul, sum_range] at s
  exact (Low.pi (A := ends Δ r.isDef (N + 1) 0) (X := ends Δ r.isDef _ 1) fun n => (h n n.2).mono (r.mono n.1.zero_le) le_rfl).mono le_rfl (by linarith [(k 0 N.zero_le).nonneg])

theorem hasBoundedSlopes_ends (l : κ ≤ U) (p : 0 ≤ U) : HasBoundedSlopes₂ w U (ends Δ r.isDef (N + 1) 0) (ends Δ r.isDef (N + 1) 1) m (5 * e) :=
  have v := val_ends (Δ := Δ) r.isDef w (N + 1)
  have ep := r.taut.nonneg
  ⟨⟨(r.steps (w' := w.add U) le_rfl (by simp) (by simpa) (r.taut.tight.last.low.add p)).mono le_rfl (by linarith),
    by linarith [r.taut.least r.taut.right r.taut.le le_rfl]⟩, by linarith [r.taut.top], r.len_le⟩

end Run

theorem Run.tight (r : Run Δ 𝒟 w (κ + γ) g Y N m (γ * m)) (p : 0 ≤ γ) (t : Taut Δ 𝒟 (w.both κ) g (Y 0) (Y (N + 1)) (γ * m)) :
    Tight (w.both κ) (ends Δ r.isDef (N + 1) 0) (ends Δ r.isDef (N + 1) 1) (5 * (γ * m)) := by
  have v := val_ends (Δ := Δ) r.isDef (w.both κ) (N + 1)
  refine ⟨⟨le_rfl, fun n => r.mono n.1.le_succ, fun Z a b => ?_⟩, by linarith [t.top, t.nonneg]⟩
  have k := (r.steps (w' := (w.both κ).add γ) le_rfl le_rfl (add_assoc ..).ge (t.tight.last.low.add p)).le a b
  simp only [Weight.val_add] at k
  linarith [t.least t.right t.le le_rfl, mul_le_mul_of_nonneg_left r.len_le p, mul_le_mul_of_nonneg_left (len_mono a) p]

end

variable (F) in
theorem exists_row (C : ℝ) (pos : 0 < δ) : ∃ ε > 0, ∀ᶠ γ in 𝓝[>] 0, ∀ {W : Stage F} {𝒟 : Family W} {Δ : Deform F} [Δ.Fits 𝒟] {g w κ m Y N c D} {t : ℚ≥0},
    𝒟.Reg F.second 1 c D → |c| ≤ C → κ ∈ Set.Icc 0 C → 0 < m → t ≤ 1 → Taut Δ 𝒟 (Weight.both w κ) g (Y 0) (Y (N + 1)) (γ * m) → Run Δ 𝒟 w (κ + γ) g Y N m (γ * m) →
    Run Δ 𝒟 w (κ + γ) (g + 𝐟) (fun n => 𝒟.span 𝐟 (Y n)) N m (γ * m) → Run Δ 𝒟 w (κ + γ) (g + Dir.two.by t) (fun n => 𝒟.span (Dir.two.by t) (Y n)) N m (γ * m) →
    t = 0 ∨ t = 1 ∨ ∑ n ∈ range (N + 1), 𝒟.kernel g 𝐟 (Y n) (Y (n + 1)) + 𝒟.kernel g 𝐟 (Y (N + 1)) ⊤ ≤ ε * m →
    Shared (N + 1) (δ * m) fun n => Taut Δ 𝒟 w (g + Dir.two.by t) (𝒟.span (Dir.two.by t) (Y n)) (𝒟.span (Dir.two.by t) (Y (n + 1))) := by
  have Up := sq_nonneg (C + 1)
  obtain ⟨ε, εp, h⟩ := exists_tight_image Up (δ := δ / 3) (by positivity)
  refine ⟨ε, εp, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos, Ioc_mem_nhdsGT (show 0 < ε / 5 by positivity)] with γ ⟨γp, one⟩ ⟨_, tiny⟩ W 𝒟 Δ fits g w κ m Y N c D t reg bound k mp le sum first last mid small
  have Cp := (abs_nonneg c).trans bound
  have big : C + 1 ≤ (C + 1) ^ 2 := by nlinarith only [Cp]
  have U : κ + γ ≤ (C + 1) ^ 2 := by linarith [k.2]
  have span t := IsSpan.pi (ι := Fin (N + 1)) fun _ => Δ.isSpan (𝒟 := 𝒟) (g := g) (e := Dir.two.by t) rfl rfl
  have key := h mp (by linarith [mul_le_mul_of_nonneg_right tiny mp.le]) ⟨k.1, by linarith⟩ (span 1) (span t) (fun _ => rfl) (first.tight γp.le sum) (first.hasBoundedSlopes_ends U Up)
    (last.hasBoundedSlopes_ends U Up) (mid.hasBoundedSlopes_ends U Up)
  refine (shared_of mid.isDef (key fun Z a b => ?_)).imp (by linarith) fun _ _ _ => id
  clear key h
  obtain ⟨V, v, eq⟩ : ∃ V : ℕ → W.Part, (∀ n, 𝒟.Def g (V n) ∧ Y n ≤ V n ∧ V n ≤ Y (n + 1)) ∧ ∀ n, (Z n).1 = V n := by
    refine ⟨fun n => if l : n < N + 1 then (Z ⟨n, l⟩).1 else Y n, fun n => ?_, fun n => by simp only [n.2, ↓reduceDIte]⟩
    dsimp only; split_ifs with l
    exacts [⟨(Z _).2, a ⟨n, l⟩, b ⟨n, l⟩⟩, ⟨first.isDef n, le_rfl, first.mono n.le_succ⟩]
  let E t := ∑ n ∈ range (N + 1), exc (g + Dir.two.by t) (𝒟.span (Dir.two.by t) (Y (n + 1))) (𝒟.span (Dir.two.by t) (V n))
  have Ep t : 0 ≤ E t := sum_nonneg fun _ _ => excess_nonneg₃ ..
  have rows t := (len_pi ((span t).mono b)).trans (show _ = E t by simp only [E, sum_range, ← eq]; rfl)
  have zero : E 0 = ∑ n ∈ range (N + 1), exc g (Y (n + 1)) (V n) := sum_congr rfl fun n _ => by
    simp only [Pi.single_zero, add_zero, (first.isDef _).span_zero fits.fine, (v n).1.span_zero fits.fine]
  rw [rows, rows, (len_pi b).trans (show _ = E 0 by simp only [zero, sum_range, ← eq]; rfl)]
  have p := mul_pos εp mp
  have all : 0 ≤ E 0 + E 1 + ε * m := by linarith [Ep 0, Ep 1]
  obtain rfl | rfl | small := small
  · exact le_trans (by linarith [Ep 1]) (le_mul_of_one_le_left all (by linarith))
  · exact le_trans (by linarith [Ep 0]) (le_mul_of_one_le_left all (by linarith))
  · exact (reg_sum reg fits.fine first.isDef (v · |>.1) (v · |>.2.1) (v · |>.2.2) le (N + 1)).trans
      (mul_le_mul_of_nonneg (by nlinarith only [bound, abs_nonneg c]) (add_le_add (add_le_add zero.ge le_rfl) small) (by positivity) all)

variable (F) in
theorem eventually_chain (C : ℝ) (pos : 0 < δ) : ∀ᶠ γ in 𝓝[>] 0, ∀ {W : Stage F} {𝒟 : Family W} {Δ : Deform F} [Δ.Fits 𝒟] {g q M l κ m Y N} (one : 1 ≤ M), Δ.Ranges 𝒟 q C l κ →
    0 < m → Taut Δ 𝒟 ((θ one l).both κ) g (Y 0) (Y (N + 1)) (γ * m) → Monotone Y → (∀ n, 𝒟.Def g (Y n)) → Y (N + 2) = ⊤ →
    (∀ b ≤ 2 * q, Run Δ 𝒟 (θ one l) (κ + γ) (g + grid q 0 b 0) (fun n => 𝒟.span (grid q 0 b 0) (Y n)) N m (γ * m)) →
    𝒟.Lasts .one (4 * (d + 1))⁻¹ g (Y (N + 1)) ⊤ (γ * m) → 𝒟.kernel g 𝐟 (Y (N + 1)) ⊤ ≤ γ * m →
    (∀ b ≤ 2 * q, letI o := grid q 0 b 0; Shared (N + 1) (δ * m) fun n => Taut Δ 𝒟 (θ one l) (g + o) (𝒟.span o (Y n)) (𝒟.span o (Y (n + 1)))) ∧
    ∀ a ≤ q, letI o := grid q a 0 0; ∑ n ∈ range (N + 1), 𝒟.kernel (g + o) 𝐟 (𝒟.span o (Y n)) (𝒟.span o (Y (n + 1))) ≤ δ * m := by
  obtain ⟨ε, εp, middle⟩ := exists_row F C pos
  obtain ⟨x, xp, x₁, x₂⟩ : ∃ x, 0 < x ∧ x ≤ δ / 2 ∧ x ≤ ε / 3 := ⟨min (δ / 2) (ε / 3), by positivity, by simp, by simp⟩
  obtain ⟨ζ, ζp, hζ⟩ := exists_pos_mul_lt xp (C * (2 * (C * C)))
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ζ)
  obtain ⟨e, ep, he⟩ := exists_pos_mul_lt xp (18 * C * (2 * (C * C + 1) * (k + 2) + 1))
  obtain ⟨_, -, outer⟩ := exists_row F C ep
  filter_upwards [middle, outer, Ioc_mem_nhdsGT ep, Ioc_mem_nhdsGT xp] with γ mid out ⟨γp, γe⟩ ⟨_, γx⟩ W 𝒟 Δ fits g q M l κ m Y N one r mp sum mono y top run lasts shut
  clear middle outer
  obtain ⟨Cp, -, κp⟩ := r.nonneg
  obtain ⟨reg⟩ := r.reg.reg one_pos le_rfl
  have scale {a b : ℝ} (h : a ≤ b) := mul_le_mul_of_nonneg_right h mp.le
  have first := run 0 (by omega)
  have last := run _ le_rfl
  simp only [grid_nil, add_zero, fun n => (y n).span_zero fits.fine, end_two r.pos] at first last
  have a := out (t := 0) reg r.bound ⟨κp, r.second.2⟩ mp zero_le_one sum first last
    (by simpa only [Pi.single_zero, add_zero, fun n => (y n).span_zero fits.fine] using first) (.inl rfl)
  simp only [Pi.single_zero, add_zero, fun n => (y n).span_zero fits.fine] at a
  have b := out reg r.bound ⟨κp, r.second.2⟩ mp le_rfl sum first last last (.inr (.inl rfl))
  obtain ⟨u, total, hu⟩ := Shared.snoc (p := fun n x => 𝒟.Lasts .one (4 * (d + 1))⁻¹ g (Y n) (Y (n + 1)) x ∧ (n < N + 1 → Taut Δ 𝒟 ((θ one l).both κ) g (Y n) (Y (n + 1)) x ∧
      Taut Δ 𝒟 (θ one l) g (Y n) (Y (n + 1)) x ∧ Taut Δ 𝒟 (θ one l) (g + 𝐟) (𝒟.span 𝐟 (Y n)) (𝒟.span 𝐟 (Y (n + 1))) x)) (e' := γ * m)
    (((shared_of y (first.tight γp.le sum)).and (a.and b)).imp le_rfl (by
      rintro n - _ ⟨_, _, a, ⟨_, _, b, c, rfl⟩, rfl⟩
      have := a.nonneg; have := b.nonneg; have := c.nonneg
      exact ⟨(b.mono (by linarith)).lasts r.first.1 (by gcongr; norm_num), fun _ => ⟨a.mono (by linarith), b.mono (by linarith), c.mono (by linarith)⟩⟩))
    ⟨by rwa [top], fun h => absurd h (lt_irrefl _)⟩
  have kernel a (le : a ≤ q) : letI o := grid q a 0 0; ∑ n ∈ range (N + 1), 𝒟.kernel (g + o) 𝐟 (𝒟.span o (Y n)) (𝒟.span o (Y (n + 1))) ≤ 2 * x * m := by
    obtain ⟨j, few, embeds⟩ := r.embeds a le
    rw [grid_one]
    refine ((sum_kernel_le (C := C * C) (e := 18 * e * m) (k := k) (ζ := ζ * m) embeds (div_le_one_of_le₀ (Nat.cast_le.2 le) (by simp)) (by positivity)
      (by linarith [mul_le_mul_of_nonneg_left r.second.1 Cp, r.first.2]) mono y top (hu · · |>.1) (by linarith [scale γe])
      (by linarith [first.size, mul_lt_mul_of_pos_right ((div_lt_iff₀ ζp).1 hk) mp]) fun n l => ((hu n (by omega)).2 l).imp_left Taut.least).trans (mul_le_mul_of_nonneg_right few (by positivity))).trans ?_
    linarith [scale hζ.le, scale he.le]
  refine ⟨fun b le => ?_, fun a le => by linarith [kernel a le, scale x₁]⟩
  have small := kernel 0 (by omega)
  simp only [grid_nil, add_zero, fun n => (y n).span_zero fits.fine] at small
  have row := run b le
  rw [grid_two] at row ⊢
  exact mid reg r.bound ⟨κp, r.second.2⟩ mp (div_le_one_of_le₀ (mod_cast le) (by simp)) sum first last row (.inr (.inr (by linarith [scale x₂, scale γx])))

end FormsAsCovers.Summit.Products.Lat.Flight
