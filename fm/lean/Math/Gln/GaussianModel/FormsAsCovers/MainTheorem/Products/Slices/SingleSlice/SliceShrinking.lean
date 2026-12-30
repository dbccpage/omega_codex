import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.SingleSlice.SubspaceValueBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Filtration.TightnessPersistence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Product.ApproximateTestInvariance
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.AtomicFormulas

noncomputable section
namespace FormsAsCovers.Summit.Products.Lat.SingleSlice
open Grand.Limit Filter Topology Finset Stage Flight
open Order.Ideal (principal)
set_option linter.unusedSectionVars false

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W W' : Stage F} {𝒟 : Family W} {𝒟' : Family W'}
  {K : Rounding F.first} {K' : Rounding F.second} {E E' E'' : Stage F} {Δ : Deform F} {g o : Point}
  {I J A B A' B' : W.Part} {w : Weight} {q : ℕ} {ζ M l κ m m' e e' : ℝ}

variable (𝒟) in
structure Trimmed (g : Point) (q : ℕ) (I J : W.Part) (ζ : ℝ) : Prop where
  left : 𝒟.Def g I
  right : 𝒟.Def g J
  le : I ≤ J
  near : ∀ a ≤ q, ∀ b ≤ 4 * q, letI o := grid q a b 0; exc (g + o) (𝒟.span o J) (𝒟.span o I) ≤ ζ

theorem Trimmed.copy (h : Trimmed 𝒟 g q I J ζ) (fine : 𝒟.IsFine) (fine' : 𝒟'.IsFine) (t : Transfer 𝒟 𝒟') : Trimmed 𝒟' g q (t.map g I) (t.map g J) ζ :=
  ⟨t.isDef h.left, t.isDef h.right, t.mono g h.le, fun a x b y =>
    (((Twin.of t h.right).span fine fine' (plain_grid ..)).exc ((Twin.of t h.left).span fine fine' (plain_grid ..))).trans_le (h.near a x b y)⟩

theorem Trimmed.onGrid {k : ℕ} (h : Trimmed 𝒟 g (k * q) I J ζ) (p : 0 < k) (l : ζ ≤ e) : OnGrid q fun o => gap (g + o) (𝒟.span o J) (𝒟.span o I) ≤ e := fun a x b y => by
  have := h.near (k * a) (by gcongr) (k * b) (by nlinarith)
  rw [grid_coarse p] at this
  simp only [gap, excess_eq_zero_of_le (𝒟.span_mono _ h.le)]; linarith

variable (𝒟) in
def IsUniformlyDefinable (g : Point) (I : W.Part) : Prop := 𝒟.Def g I ∧ ∀ e, e .slow = 0 → 𝒟.HasSmallDefect (g + e) (𝒟.span e I)

theorem exists_trimmed (h : 𝒟.Trims) (a : 𝒟.Def g A) (b : 𝒟.Def g B) (l : A ≤ B) (q) (p : 0 < ζ) :
    ∃ I J, I ≤ J ∧ IsUniformlyDefinable 𝒟 g I ∧ IsUniformlyDefinable 𝒟 g J ∧ Trimmed 𝒟 g q I A ζ ∧ Trimmed 𝒟 g q J B ζ := by
  obtain ⟨Z, le, mono, calm, near⟩ := h (g := g) (Y := fun j => j.casesOn A fun _ => B) (monotone_nat_of_le_succ (by rintro (_ | _); exacts [l, le_rfl]))
    (by rintro (_ | _); exacts [a, b]) 1 (image₂ (grid q · · 0) (Iic q) (Iic (4 * q))) ζ p
  have key j (m : j ≤ 1) a (x : a ≤ q) b (y : b ≤ 4 * q) := (near j m).2 _ (mem_image₂_of_mem (mem_Iic.2 x) (mem_Iic.2 y))
  exact ⟨Z 0, Z 1, mono zero_le_one, ⟨(calm 0).1, (calm 0).2.2⟩, ⟨(calm 1).1, (calm 1).2.2⟩, ⟨(calm 0).1, a, le 0, key 0 zero_le_one⟩, (calm 1).1, b, le 1, key 1 le_rfl⟩

section
variable [fits : Δ.Fits 𝒟]

theorem Trimmed.close (h : Trimmed 𝒟 g q I J ζ) (p : 0 < q) {b} (l : b ≤ 2 * q) :
    Products.Close (L := Δ.At 𝒟 (g + grid q 0 b 0)) ⟨_, h.left.span fits.fine (plain_grid ..).1⟩ ⟨_, h.right.span fits.fine (plain_grid ..).1⟩ (2 * ζ) := by
  refine Slices.close_of (𝒟.span_mono _ h.le) (h.near 0 (by omega) b (by omega)) fun i n => ?_
  obtain ⟨a, x, c, y, eq⟩ : ∃ a ≤ q, ∃ c ≤ 4 * q, grid q 0 b 0 + i.by 1 = grid q a c 0 := by
    obtain rfl | rfl := n
    · exact ⟨q, le_rfl, b, by omega, by rw [← end_one p, add_comm, Flight.grid_add]⟩
    · exact ⟨0, by omega, b + 2 * q, by omega, by rw [← end_two p]; simp only [Flight.grid_two, Slices.by_add, Nat.cast_add, add_div]⟩
  have s {I} (a : 𝒟.Def g I) := same_spans (g' := g + grid q 0 b 0 + i.by 1) fits.fine a eq (by rw [add_assoc, eq])
  exact ((s h.right).exc (s h.left)).trans_le (by rw [add_assoc, eq]; exact h.near a x c y)

theorem taut_trim (a : Trimmed 𝒟 g q A' A ζ) (b : Trimmed 𝒟 g q B' B ζ) (le : A' ≤ B') (p : 0 < q) {j} (l : j ≤ 2 * q) (small : 4 * w.norm * ζ ≤ e' - e) :
    letI o := grid q 0 j 0; Taut Δ 𝒟 w (g + o) (𝒟.span o A) (𝒟.span o B) e → Taut Δ 𝒟 w (g + o) (𝒟.span o A') (𝒟.span o B') e' := fun t =>
  (Taut.of (t.tight.trim (a.close p l) (b.close p l) (𝒟.span_mono _ le))).mono (by linarith)

theorem isTight_of {one : 1 ≤ M} (t : Taut Δ 𝒟 (θ one l) g I J e) : Δ.IsTight 𝒟 l g I J (e / M) := by
  refine ⟨fun N n a b => ?_, ?_⟩ <;> rw [← sub_le_iff_le_add', le_div_iff₀ (one_pos.trans_le one)]
  · linarith [t.least n a b, value_sub (Δ := Δ) (one := one) (l := l) t.left a]
  · linarith [t.top, value_sub (Δ := Δ) (one := one) (l := l) t.left t.le]

theorem ready_mono (r : Δ.Ready 𝒟 g q M l κ A B m e) (le : e ≤ e') : Δ.Ready 𝒟 g q M l κ A B m e' :=
  have k : e / M ≤ e' / M := div_le_div_of_nonneg_right le (zero_le_one.trans r.one_le)
  ⟨r.one_le, r.left.mono k le, r.right.mono k le, r.size, r.sum.mono le, fun _ y => isTight_of ((ready_row r y).mono le)⟩

end

variable (F) in
theorem eventually_ready (one : 1 ≤ M) (p : 0 < q) (l κ) (size : m < m') (error : e < e') : ∀ᶠ ζ in 𝓝[>] 0, ∀ {W : Stage F} {𝒟 : Family W} {Δ : Deform F} [Δ.Fits 𝒟] {g A B A' B'},
    Δ.Ready 𝒟 g q M l κ A B m e → Trimmed 𝒟 g q A' A ζ → Trimmed 𝒟 g q B' B ζ → A' ≤ B' → Δ.Ready 𝒟 g q M l κ A' B' m' e' := by
  have z := sub_pos.2 error
  filter_upwards [tiny 1 (sub_pos.2 size), tiny 1 z, tiny 1 (sub_pos.2 (div_lt_div_of_pos_right error (one_pos.trans_le one))), tiny (4 * (θ one l).norm) z,
    tiny (4 * ((θ one l).both κ).norm) z] with ζ s₁ s₂ s₃ s₄ s₅ W 𝒟 Δ fits g A B A' B' r a b le
  have shut {I J} (h : 𝒟.HasSmallQuotientKernels g q J (e / M) e) (t : Trimmed 𝒟 g q I J ζ) : 𝒟.HasSmallQuotientKernels g q I (e' / M) e' :=
    (h.trim (ζ := ζ) fits.fine t.left (.of_le t.le) fun a x b y => t.near a x b (by omega)).mono (by linarith) (by linarith)
  refine ⟨one, shut r.left a, shut r.right b, fun i x j y => ?_, ?_, fun j y => isTight_of (taut_trim a b le p y s₄ (ready_row r y))⟩
  · refine (excess_mono₂ (𝒟.span_mono _ b.le) le_rfl _).trans ((excess_triangle₃ _ _ (𝒟.span (grid q i j 0) A) _).trans ?_)
    linarith [r.size i x j y, a.near i x j (by omega)]
  · have := taut_trim (Δ := Δ) a b le p (Nat.zero_le _) s₅
    simp only [Flight.grid_nil, add_zero, a.left.span_zero fits.fine, a.right.span_zero fits.fine, b.left.span_zero fits.fine, b.right.span_zero fits.fine] at this
    exact (this (Taut.of r.sum)).tight

theorem exists_value_near (U : Setup F) (q) (N : ℝ) : ∃ C : ℝ, ∀ {W W' : Stage F} {𝒟 : Family W} {𝒟' : Family W'} {c : Lat.Copy W W'} {π} (m : c.Maps π 𝒟 𝒟') {g A B A' B' e ε l t τ},
    c.IsPrepared → 𝒟.Suits U q → 𝒟'.Suits U q → 1 ≤ g .slow →
    letI p I J := 𝒟.HasSmallQuotientKernels g q I e e ∧ 𝒟.HasSmallQuotientKernels g q J e e ∧ OnGrid q fun o => gap (g + o) (𝒟.span o I) (𝒟.span o J) ≤ e
    p A A' → p B B' → |ε| ≤ 1 → |l| ≤ (3 * (d + 1) : ℝ) → (∀ u ∈ [t, τ, fun n => t n ∘ₗ Rough.shift (F.one.deg n)], F.Bounds (grid q 1 1 1) u N) →
    letI M : Margins := ⟨q, 0, ε, 0, 0, 0, 0, 0, l⟩; |M.value t τ g B - M.value t τ g A - (M.value t τ g (m.map g B') - M.value t τ g (m.map g A'))| ≤ C * e := by
  refine ⟨(3 * (d + 1) + 2) * (2 * (F.cost (grid q 1 1 1) * N * (5 * U.gridKernelConstant q + F.gridErrorConstant q))), fun {W W' 𝒟 𝒟' c π} m {g A B A' B' e ε l t τ} prep s s' one a b hε hl bounds => ?_⟩
  let D τ := B.test τ q g - A.test τ q g - ((m.map g B').test τ q g - (m.map g A').test τ q g)
  have key {τ} (n : F.Bounds (grid q 1 1 1) τ N) : |D τ| ≤ 2 * (F.cost (grid q 1 1 1) * N * (5 * U.gridKernelConstant q + F.gridErrorConstant q)) * e := by
    have flaw {I} (h : 𝒟.HasSmallQuotientKernels g q I e e) := mul_le_mul_of_nonneg_left (s.defect_le_of_isShut one h) (mul_nonneg (F.cost (grid q 1 1 1)).cast_nonneg n.nonneg)
    have all := And.intro (s.test_near one n a.1.isDef a.2.1.isDef a.2.2) <| And.intro (s.test_near one n b.1.isDef b.2.1.isDef b.2.2) <|
      And.intro (s.test_copy one n s' m prep a.2.1.isDef) <| And.intro (s.test_copy one n s' m prep b.2.1.isDef) <| And.intro (flaw a.1) <| And.intro (flaw a.2.1) <|
      And.intro (flaw b.1) (flaw b.2.1)
    simp only [D, abs_le] at all ⊢
    clear * - all; casesm* _ ∧ _; constructor <;> linarith
  have rate : |ε / g .slow| ≤ 1 := by rw [abs_div]; exact (div_le_self (abs_nonneg ε) (le_abs.2 (.inl (mod_cast one)))).trans hε
  refine le_of_eq_of_le (b := |D (fun n => t n ∘ₗ Rough.shift (F.one.deg n)) - l * D t + ε / g .slow * D τ|) (congrArg _ (by simp only [D, Margins.value]; ring)) ?_
  clear_value D
  grw [abs_add_le, abs_sub, abs_mul, abs_mul, hl, rate, key (bounds _ (.tail _ (.tail _ (.head _)))), key (bounds _ (.head _)), key (bounds _ (.tail _ (.head _)))]
  linarith only []

end FormsAsCovers.Summit.Products.Lat.SingleSlice
