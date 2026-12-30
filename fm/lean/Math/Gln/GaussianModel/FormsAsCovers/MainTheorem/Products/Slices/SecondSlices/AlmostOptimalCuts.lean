import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.SecondSlices.SliceMinimisers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Semistability.SimultaneousApproximateOptimum
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.LowSubspaces

namespace FormsAsCovers.Summit.Products.Lat.Second

open Grand.Limit Stage Finset Flight Row Filter Topology

section

variable {L L' : Type} [Row L] [Row L'] {S : L → L'} {A X : L} {w : Weight} {k : ℕ} {ζ t μ e : ℝ}

theorem exists_cover (s : IsGeneral S) (l : A ≤ X) (size : len (S X) - len (S A) < k * ζ) (low : Low w A X t) :
    ∃ Y Z, A ≤ Y ∧ Y ≤ X ∧ len X - len Y ≤ ζ ∧ S A ≤ Z ∧ Z ≤ S X ∧ φ (S Y) ≤ φ Z ∧ Low w (S A) Z (k * t) := by
  by_contra bad
  suffices ∀ i ≤ k, ∃ Z, S A ≤ Z ∧ Z ≤ S X ∧ len (S A) + i * ζ ≤ len Z ∧ Low w (S A) Z (i * t) by
    obtain ⟨Z, -, b, c, -⟩ := this k le_rfl
    linarith [len_mono b]
  intro i
  induction i with
  | zero => exact fun _ => ⟨S A, le_rfl, s.mono l, by simp, by simpa using Low.of_le le_rfl⟩
  | succ i ih =>
    intro lt
    obtain ⟨Z, a, b, long, h⟩ := ih (by omega)
    obtain ⟨f, le, gen⟩ := s.general X Z
    have next : Low w (S A) (f.map X ⊔ Z) ((i + 1 : ℕ) * t) := ((low.map f (le A)).sup h).mono le_rfl (by push_cast; linarith)
    exact ⟨_, a.trans le_sup_right, sup_le (le X) b, not_lt.1 fun short => bad ⟨_, _, le_inf l (f.gc.le_u ((le A).trans a)), inf_le_left,
      by push_cast at short; linarith [f.len_eq X Z], a.trans le_sup_right, sup_le (le X) b, (φ_mono le_sup_left).trans (gen.φ.trans_eq (add_zero _)),
        next.mono le_rfl (mul_le_mul_of_nonneg_right (mod_cast lt) low.nonneg)⟩, next⟩

theorem exists_penalty {B : ℝ} (s : ℝ) (Bp : 0 ≤ B) (μp : 0 < μ) (pos : 0 < e) : ∃ t > 0, ∀ {L L' : Type} [Row L] [Row L'] {S : L → L'} {A X} {w : Weight},
    IsGeneral S → A ≤ X → w.m ≤ B → w.l ∈ Set.Icc 0 B → len (S X) - len (S A) ≤ s →
      (∀ ⦃Y⦄, A ≤ Y → Y ≤ X → w.val X + μ * φ (S X) ≤ w.val Y + μ * φ (S Y) + t) → w.m * (φ (S X) - φ (S A)) ≤ w.l * (len (S X) - len (S A)) + e := by
  obtain ⟨η, ηp, small⟩ := exists_pos_mul_lt (half_pos pos) (2 * B)
  obtain ⟨ζ, ζp, tiny⟩ := exists_pos_mul_lt (mul_pos μp ηp) B
  obtain ⟨k, big⟩ := exists_lt_nsmul ζp s
  obtain ⟨t, tp, least⟩ := exists_pos_mul_lt (half_pos pos) k
  refine ⟨min t (μ * η), by positivity, fun {L L' _ _ S A X w} gen l m slope size best => ?_⟩
  obtain ⟨Y, Z, a, b, near, x, y, le, low⟩ := exists_cover (w := w) (t := t) gen l (size.trans_lt (big.trans_eq (nsmul_eq_mul ..)))
    (Least.low (B := X) ⟨l, le_rfl, fun Y a b => by linarith [best a b, mul_le_mul_of_nonneg_left (φ_mono (gen.mono b)) μp.le, min_le_left t (μ * η)]⟩)
  have gap : φ (S X) - φ Z ≤ 2 * η := le_of_mul_le_mul_left (by
    linarith [best a b, abs_of_nonneg slope.1 ▸ w.le_sub b, mul_le_mul slope.2 near (sub_nonneg.2 (len_mono b)) Bp, min_le_right t (μ * η),
      mul_le_mul_of_nonneg_left le μp.le]) μp
  have v := low.le le_rfl x
  simp only [Weight.val] at v
  linarith [mul_le_mul m gap (sub_nonneg.2 (φ_mono y)) Bp, mul_le_mul_of_nonneg_left (wide_mono x) w.s_nonneg, mul_le_mul_of_nonneg_left (len_mono y) slope.1]

end

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {𝒟 : Family W} {Δ : Deform F} {g : Point}
  {I J Y N : W.Part} {q : ℕ} {Λ l s γ M ρ μ A : ℝ}

variable (Δ 𝒟 g q) in
noncomputable def penalty (N : W.Part) : ℝ := ∑ b ∈ Iic (2 * q), Δ.φ 𝒟 (g + grid q 0 b 0) (𝒟.span (grid q 0 b 0) N)

variable (Δ 𝒟 g q) in
noncomputable def score (M l κ μ : ℝ) (N : W.Part) : ℝ :=
  M * (Δ.φ 𝒟 g N - l * exc g N 𝒟.bot) + (𝒟.grow .two g N - κ * exc g N 𝒟.bot) + μ * penalty 𝒟 Δ g q N

variable (Δ) in
theorem φ_span [fits : Δ.Fits 𝒟] (a : 𝒟.Def g I) (b : 𝒟.Def g J) (le : I ≤ J) (q k) : letI o := grid q 0 k 0
    Δ.φ 𝒟 (g + o) (𝒟.span o I) ∈ Set.Icc 0 (Δ.φ 𝒟 (g + o) (𝒟.span o J)) :=
  have x := a.span fits.fine (Flight.grid_flat q 0 k)
  ⟨(First.φ_bot x.has).ge.trans (φ_mono (L := Δ.At 𝒟 _) (a := ⟨_, .bot x.has⟩) (b := ⟨_, x⟩) (x.bot_le fits.fine)),
    φ_mono (L := Δ.At 𝒟 _) (a := ⟨_, x⟩) (b := ⟨_, b.span fits.fine (Flight.grid_flat ..)⟩) (𝒟.span_mono _ le)⟩

variable (F) in
theorem exists_isCut_of_almost_optimal (one : 1 ≤ M) (lp : 0 ≤ l) (Λp : 0 ≤ Λ) (μp : 0 < μ) (γp : 0 < γ) (sp : 0 < s) (big : 1 ≤ ρ) (room : Λ + γ ≤ ρ * γ) : ∃ t > 0,
    ∀ {W : Stage F} {𝒟 : Family W} {Δ : Deform F} [Δ.Fits 𝒟] {g q I J Y κ}, Sized 𝒟 g q I J s → Within 𝒟 g I J Y → κ ∈ Set.Icc 0 Λ →
      (∀ ⦃N⦄, Within 𝒟 g I J N → score 𝒟 Δ g q (ρ * M) l κ μ Y ≤ score 𝒟 Δ g q (ρ * M) l κ μ N + t) →
      (∀ ⦃N⦄, Within 𝒟 g I J N → score 𝒟 Δ g q M l κ 0 Y ≤ score 𝒟 Δ g q M l κ 0 N + γ * s) → IsCut Δ 𝒟 g q (θ one l) κ I J Y (γ * s) := by
  have large := one_le_mul_of_one_le_of_one_le big one
  have slope : 0 ≤ ρ * M * l := by positivity
  obtain ⟨t, tp, key⟩ := exists_penalty (B := ρ * M + ρ * M * l + Λ) s (by positivity) μp (mul_pos γp sp)
  refine ⟨t, tp, fun {W 𝒟 Δ fits g q I J Y κ} h y mem first second => ⟨y, fun N n => ?_, fun b lb => ?_⟩⟩
  · have := second n
    simp only [score, value, θ, Weight.both] at this ⊢; linarith
  let S := Δ.span (𝒟 := 𝒟) (g := g) _ (Flight.grid_flat q 0 b) rfl
  have size : len (S ⟨_, y.isDef⟩) - len (S ⟨_, h.left⟩) ≤ s :=
    (len_le_ex ..).trans ((Slices.ex_val ..).trans_le ((excess_mono₂ (𝒟.span_mono _ y.upper) le_rfl _).trans (h.size b lb)))
  have v := key (w := (θ large l).both κ) (Slices.isGeneral ..) y.lower (by simp only [θ, Weight.both]; linarith)
    (by constructor <;> simp only [θ, Weight.both] <;> linarith [mem.1, mem.2]) size fun N a c => by
      have x := first ⟨N.2, a, le_trans c y.upper⟩
      have z := mul_le_mul_of_nonneg_left (single_le_sum (fun k _ => sub_nonneg.2 (φ_span Δ N.2 y.isDef c q k).2) (mem_Iic.2 lb)) μp.le
      simp only [score, penalty, sum_sub_distrib, Weight.val, θ, Weight.both, Row.φ, Row.len, Row.wide, Deform.span] at x z ⊢
      linarith
  have u := (mul_le_mul_of_nonneg_left size mem.1).trans (mul_le_mul_of_nonneg_right mem.2 sp.le)
  simp only [S, value, θ, Weight.both, Row.φ, Row.len, Deform.span] at u v ⊢
  exact le_of_mul_le_mul_left (a := ρ) (by linarith [mul_le_mul_of_nonneg_right room sp.le]) (by linarith)

structure Below {W' : Stage F} (Δ : Deform F) (𝒟' : Family W') (𝒟 : Family W) (g : Point) (q : ℕ) (Y : W'.Part) (N : W.Part) : Prop where
  len : exc g Y 𝒟'.bot = exc g N 𝒟.bot
  wide : 𝒟'.grow .two g Y = 𝒟.grow .two g N
  φ : Δ.φ 𝒟' g Y ≤ Δ.φ 𝒟 g N
  penalty : penalty 𝒟' Δ g q Y ≤ penalty 𝒟 Δ g q N

theorem Within.bounds [fits : Δ.Fits 𝒟] (n : Within 𝒟 g I J N) (h : Sized 𝒟 g q I J s) (pos : 0 < q) (top : penalty 𝒟 Δ g q J ≤ A) :
    exc g N 𝒟.bot - exc g I 𝒟.bot ∈ Set.Icc 0 s ∧ 𝒟.grow .two g N - 𝒟.grow .two g I ∈ Set.Icc 0 s ∧ |Δ.φ 𝒟 g N| ≤ A ∧ |penalty 𝒟 Δ g q N| ≤ A := by
  have k := φ_span Δ n.isDef h.right n.upper q
  have le : penalty 𝒟 Δ g q N ≤ A := (sum_le_sum fun b _ => (k b).2).trans top
  rw [← excess_eq_sub_of_le (h.left.bot_le fits.fine) n.lower, 𝒟.grow_sub n.lower]
  refine ⟨⟨excess_nonneg₃ .., (excess_mono₂ n.upper le_rfl _).trans (h.len_le fits.fine)⟩, ⟨excess_nonneg₃ .., (excess_mono₂ (𝒟.span_mono _ n.upper) le_rfl _).trans (h.wide_le pos)⟩, ?_,
    (abs_of_nonneg (sum_nonneg fun b _ => (k b).1)).trans_le le⟩
  simpa only [grid_nil, add_zero, n.isDef.span_zero fits.fine] using
    (abs_of_nonneg (k 0).1).trans_le ((single_le_sum (fun b _ => (k b).1) (mem_Iic.2 (Nat.zero_le _))).trans le)

theorem abs_sum_fin {n} {f : Fin n → ℝ} (h : ∀ i, |f i| ≤ A) : |∑ i, f i| ≤ n * A := (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => h i).trans (by simp))

variable (F) in
theorem exists_cuts.{u} (n : ℕ) (Λp : 0 ≤ Λ) (γp : 0 < γ) : ∃ K ≥ (1 : ℝ), ∀ {Ω : Type u} [Nonempty Ω] {W : Ω → Stage F} (𝒟 : ∀ p, Family (W p)) (I J : ∀ p, (W p).Part)
    {𝓢 : Profiles} (Δ : 𝓢.Ψ → Deform F) [∀ ψ p, (Δ ψ).Fits (𝒟 p)] {g q l s A x y Q} (κ : Fin n → ℝ), 0 < q → 0 < s → 0 ≤ l → (∀ i, κ i ∈ Set.Icc 0 Λ) →
      (∀ p ⦃g N⦄, (𝒟 p).Def g N → 𝓢.Concave fun ψ => (Δ ψ).φ (𝒟 p) g N) → 𝓢.Slice (1 / 2) Q → (∀ p, Sized (𝒟 p) g q (I p) (J p) s) →
      (∀ p, exc g (I p) (𝒟 p).bot = x ∧ (𝒟 p).grow .two g (I p) = y ∧ ∀ ψ, penalty (𝒟 p) (Δ ψ) g q (J p) ≤ A) →
      ∃ M ≤ K, ∃ (one : 1 ≤ M) (p : Ω) (Z : Fin n → (W p).Part), (∀ i, Within (𝒟 p) g (I p) (J p) (Z i)) ∧ 𝓢.Slice (1 / 2) fun ψ => Q ψ ∧ ∀ r (Y : Fin n → (W r).Part),
        (∀ i, Within (𝒟 r) g (I r) (J r) (Y i) ∧ Below (Δ ψ) (𝒟 r) (𝒟 p) g q (Y i) (Z i)) → ∀ i, IsCut (Δ ψ) (𝒟 r) g q (θ one l) (κ i) (I r) (J r) (Y i) (γ * s) := by
  have big : 1 ≤ (Λ + γ) / γ := (one_le_div γp).2 (by linarith)
  have γ4 : 0 < γ / 4 := by positivity
  obtain ⟨K, K1, plateau⟩ := Profiles.exists_plateau.{u} (n * (Λ + 1)) γ4 big
  refine ⟨K, K1, ?_⟩
  intro Ω ⟨p₀⟩ W 𝒟 I J 𝓢 Δ fits g q l s A x y Q κ pos sp lp mem concave slice sized same
  let C := Σ p, Fin n → {N // Within (𝒟 p) g (I p) (J p) N}
  have : Nonempty C := ⟨p₀, fun _ => ⟨_, (sized p₀).left, le_rfl, (sized p₀).le⟩⟩
  let a (z : C) ψ := s⁻¹ * ∑ i, ((Δ ψ).φ (𝒟 z.1) g (z.2 i) - l * exc g (z.2 i).1 (𝒟 z.1).bot)
  let b (z : C) := s⁻¹ * ∑ i, ((𝒟 z.1).grow .two g (z.2 i) - κ i * exc g (z.2 i).1 (𝒟 z.1).bot)
  let c (z : C) ψ := s⁻¹ * ∑ i, penalty (𝒟 z.1) (Δ ψ) g q (z.2 i)
  have inv := (inv_pos.2 sp).le
  have bounds (z : C) ψ i := (z.2 i).2.bounds (sized _) pos ((same _).2.2 ψ)
  simp only [(same _).1, (same _).2.1] at bounds
  have scale {f : Fin n → ℝ} {A} (h : ∀ i, |f i| ≤ A) : |s⁻¹ * ∑ i, f i| ≤ s⁻¹ * (n * A) := by
    rw [abs_mul, abs_of_nonneg inv]; exact mul_le_mul_of_nonneg_left (abs_sum_fin h) inv
  obtain ⟨ψ₀, -⟩ := slice.most (by norm_num)
  obtain ⟨M, ⟨one, le⟩, h⟩ := plateau (a := a) (b := b) slice
    (fun z => .mul (.sum _ fun i _ => (concave _ (z.2 i).2.isDef).add (.const _)) inv)
    (fun z ψ => scale (A := A + l * (x + s)) fun i => (abs_sub ..).trans <| add_le_add (bounds z ψ i).2.2.1 <| by
      rw [abs_of_nonneg (mul_nonneg lp (excess_nonneg₃ ..))]; gcongr; linarith [(bounds z ψ i).1.2])
    fun z w => by
      rw [← sub_le_iff_le_add', ← mul_sub, inv_mul_le_iff₀ sp, ← sum_sub_distrib]
      refine (sum_le_sum (g := fun _ => s * (Λ + 1)) fun i _ => ?_).trans_eq (by simp; ring)
      obtain ⟨⟨a, -⟩, ⟨-, b⟩, -⟩ := bounds z ψ₀ i
      obtain ⟨⟨-, c⟩, ⟨d, -⟩, -⟩ := bounds w ψ₀ i
      linarith [mul_nonneg (mem i).1 a, mul_le_mul_of_nonneg_left c (mem i).1, mul_le_mul_of_nonneg_right (mem i).2 sp.le]
  obtain ⟨μ, μp, small⟩ := exists_pos_mul_lt γ4 (s⁻¹ * (n * A))
  obtain ⟨t, tp, cut⟩ := exists_isCut_of_almost_optimal F one lp Λp μp γp sp big (div_mul_cancel₀ _ γp.ne').ge
  obtain ⟨z, h⟩ := h (p := fun z ψ => μ * c z ψ)
    (fun z => .mul (.mul (.sum _ fun i _ => .sum _ fun k _ => concave _ ((z.2 i).2.isDef.span (fits ψ₀ _).fine (Flight.grid_flat ..))) inv) μp.le)
    (fun z ψ => by rw [abs_mul, abs_of_pos μp, mul_comm]; exact (mul_le_mul_of_nonneg_right (scale fun i => (bounds z ψ i).2.2.2) μp.le).trans small.le)
    (min (t / s) (γ / 4)) ⟨by positivity, min_le_right ..⟩ _ one_half_pos
  refine ⟨M, le, one, z.1, (z.2 ·), fun i => (z.2 i).2, h.mono fun ψ h => ⟨h.1, fun r Y k i => ?_⟩⟩
  have total M μ (z : C) : M * a z ψ + b z + μ * c z ψ = s⁻¹ * ∑ i, score (𝒟 z.1) (Δ ψ) g q M l (κ i) μ (z.2 i) := by
    simp only [a, b, c, score, sum_add_distrib, ← mul_sum]; ring
  have key {M μ t} (Mp : 0 ≤ M) (μp : 0 ≤ μ) (h : ∀ w, M * a z ψ + b z + μ * c z ψ ≤ M * a w ψ + b w + μ * c w ψ + t) ⦃N⦄ (m : Within (𝒟 r) g (I r) (J r) N) :
      score (𝒟 r) (Δ ψ) g q M l (κ i) μ (Y i) ≤ score (𝒟 r) (Δ ψ) g q M l (κ i) μ N + t * s := by
    have fall j : score (𝒟 r) (Δ ψ) g q M l (κ j) μ (Y j) ≤ score (𝒟 z.1) (Δ ψ) g q M l (κ j) μ (z.2 j) := by
      obtain ⟨a, b, c, d⟩ := (k j).2
      simp only [score, a, b]; gcongr
    have := h ⟨r, Function.update (fun j => ⟨_, (k j).1⟩) i ⟨N, m⟩⟩
    rw [total, total, ← sub_le_iff_le_add', ← mul_sub, inv_mul_le_iff₀ sp, ← sum_sub_distrib, ← add_sum_erase _ _ (mem_univ i)] at this
    replace := (le_add_of_nonneg_right (sum_nonneg fun j m => by simpa only [Function.update_of_ne (ne_of_mem_erase m), sub_nonneg] using fall j)).trans this
    simp only [Function.update_self] at this
    linarith [fall i]
  exact cut (sized r) (k i).1 (mem i) (fun N m => (key (by positivity) μp.le (fun w => (h.2 w).1) m).trans (add_le_add le_rfl ((le_div_iff₀ sp).1 (min_le_left ..))))
    (key (by linarith) le_rfl fun w => by linarith [(h.2 w).2])

end FormsAsCovers.Summit.Products.Lat.Second
