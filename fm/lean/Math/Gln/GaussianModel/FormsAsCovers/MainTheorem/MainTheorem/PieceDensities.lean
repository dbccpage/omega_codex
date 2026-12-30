import Gln.GaussianModel.FormsAsCovers.MainTheorem.MainTheorem.PieceTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.TheoremOnPieces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.SolutionBound

noncomputable section
namespace FormsAsCovers.Summit
open Grand Grand.Limit Filter Topology
open Products.Lat (grid Dir)

theorem Prime.Term.TestConstants.eventually_suits {d r : ℕ} [NeZero d] (π : TestConstants d r) {c K : ℝ} (c0 : 0 < c) (K0 : 0 ≤ K) (drift : 1024 * (d + 1) * c ≤ π.drift) :
    ∀ᶠ C in atTop, ∀ᶠ ε in 𝓝[>] 0, ∃ δ ∈ Set.Ioc 0 ε, ∀ᶠ η in 𝓝[>] 0,
    η ∈ Set.Icc 0 ε ∧ ∀ {q m n q' l ζ}, ζ ≤ δ → π.Suits c ⟨q, K, ε, δ, m, n, q', η, l⟩ C ζ := by
  obtain ⟨k0, Λ0, α0, -⟩ := π.pos
  have few (a : ℝ) {b : ℝ} (p : 0 < b) : ∀ᶠ r in 𝓝[>] 0, a * r ≤ b := nhdsWithin_le_nhds (((continuous_const_mul a).tendsto' 0 0 (mul_zero a)).eventually_le_const p)
  obtain ⟨A, e⟩ : ∃ A, cost ⟨π.count, 0, 0, 0⟩ (π.Δ.C * 2 ^ (r + 5)) K = A := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [← e, cost]; positivity
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop ((A ⊔ (π.bound c K + 1 + 1 + 1)) * (4 * π.Λ * π.k)), eventually_ge_atTop (10 * c * π.k),
    eventually_ge_atTop ((π.bound c K + 1) * 4)] with C big top more bulk
  have C0 := A0.trans big
  filter_upwards [Ioo_mem_nhdsGT one_pos, few (C * A + π.k * K) k0, few ((C * A + π.k * K) * (A * (2 * π.Λ))) (b := π.α / 16) (by positivity),
    few (2 * π.Λ * ((C * A + π.k * K) * (π.bound c K + 1) + C * A * (π.bound c K + 3 + A))) (b := π.α / 32) (by positivity),
    few (π.sides * (2 * π.Λ) * (d + 1) * (K + π.bound c K)) (b := π.α / 16) (by positivity), few K one_pos] with ε ⟨ε0, ε1⟩ half room first sides little
  obtain ⟨δ, last, mem, fine, tiny⟩ := ((few (2 * π.Λ * (2 / π.ε K C ε)) (b := π.α / 32) (by positivity)).and <|
    Eventually.and (Ioc_mem_nhdsGT ε0) ((few 1 (mul_pos α0 (π.ε_mem K0 C0 ε0).1)).and (few (π.k / ε * (40 + 6 * π.Λ)) (b := π.α / 16) (by positivity)))).exists
  refine ⟨δ, mem, ?_⟩
  filter_upwards [Icc_mem_nhdsGT ε0, few (π.k * (2 * π.Λ)) (b := π.α / 16) (by positivity), few (2 * (2 * π.price c K + 3 * π.extra c K)) α0] with η i x y
  refine ⟨i, fun le => ⟨⟨c0.le, ε1⟩, e.trans_le big, ?_, ⟨c0, drift.trans' (by gcongr; linarith only [d.cast_nonneg (α := ℝ)]), more⟩, le.trans ((one_mul _).ge.trans fine), ?_, ⟨x, y⟩,
    ⟨drift, bulk, little, by rw [TestConstants.ε, e]; exact div_le_div_of_nonneg_left ε0.le (by positivity) (by linarith only [half])⟩, sides, ?_⟩⟩ <;> simp only [TestConstants.ε, e] at last ⊢
  · exact le_trans (le_of_eq (by field_simp; ring)) (mul_le_mul top (div_le_div_of_nonneg_left ε0.le (by positivity) (show _ ≤ 2 * π.k by linarith only [half])) (by positivity) C0)
  · grw [le]; linarith only [room, tiny]
  linarith only [first, last]

namespace Main.Choices
variable {G : Given} (C : Choices G) [C.HasGrids]

def Exceeds (Q : C.T.P → ℝ) : Prop := ∃ U, Fibres.Polytope.Exceeds C.total (C.fast + ∑ j, ![C.slow] j) majorant U Q

set_option maxHeartbeats 1200000 in
theorem exists_spot (a k) (y : ℝ) : ∃ c ≥ 0, ∀ {Q : Fin 2 → _}, (∀ i, C.Exceeds (Q i)) → ∀ᶠ H in Fibres.polars C.Top, ∀ (F : C.Frame Q H) {E : Products.Lat.Stage F.frame} (𝒬 : Prime.Term.Query E)
    {u : ℕ}, C.dim < 𝒬.q₂ → 0 < u → 𝒬.M.q' = u * 𝒬.q₂ → ∀ t ≤ C.dim, ∀ (x : 𝒬.Spot) j, ∀ κ > 0, ∀ μ, ∀ᶠ n in F.frame.𝒰, ∀ V, x.Rounds κ μ n V →
      ∀ z, |GaussianFoundations.Flow.pos _ z| ≤ y → |F.solution a ((𝒬.site x.r x.g).add (Dir.one.by t)) k j n V z| ≤ (c * (1 + 4 * 𝒬.M.η) + 1) * x.m := by
  have h := @exists_solution_le G C _ a k y
  obtain ⟨d, e⟩ : ∃ d, C.dim = d := ⟨_, rfl⟩
  refine (@h (4 * (d + 1))⁻¹ (by positivity) (inv_le_one_of_one_le₀ (by norm_cast; omega)) (4 * (d + 1) * (d + 1)) (by positivity)).imp fun c => .imp_right fun h Q ex =>
    (h Q fun i _ => ex i).mono fun H h F E 𝒬 u big u0 eq t low x j κ κ0 μ => ?_
  replace big := e.ge.trans_lt big; replace low := low.trans e.le
  obtain ⟨v, v0, lo, hi⟩ : ∃ v > 0, (d + 1) * v ≤ 𝒬.q₂ ∧ 𝒬.q₂ ≤ 2 * (d + 1) * v :=
    have p := Nat.div_pos big d.succ_pos; ⟨_, p, Nat.mul_div_le .., by nlinarith only [p, Nat.lt_mul_div_succ 𝒬.q₂ d.succ_pos]⟩
  have q0 := Nat.zero_lt_of_lt big
  have two : (4 * (d + 1) : ℚ≥0)⁻¹ ≤ grid 𝒬.q₂ v v 0 .two := by grw [show grid 𝒬.q₂ v v 0 .two = v / (2 * 𝒬.q₂) by simp [grid], hi]; exact le_of_eq (by push_cast; field_simp; norm_num)
  have one : (4 * (d + 1) : ℚ≥0)⁻¹ ≤ grid 𝒬.q₂ v v 0 .one := two.trans (by simp [grid]; gcongr; norm_cast; omega)
  have inside {m} (l : m ≤ C.dim) : m * v < 𝒬.q₂ := lo.trans_lt' (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le (l.trans e.le)) v0)
  filter_upwards [h F (𝒬.site x.r x.g) j (e := Dir.one.by t) (o := 0) (p := grid 𝒬.q₂ v v 0)
    (fun i => by
      obtain rfl | n := eq_or_ne i .one
      · norm_cast; grw [← one, show Dir.one.by t .one = t by simp, low.trans d.le_succ]; exact le_of_eq (by push_cast; field_simp)
      exact le_trans (b := 0) (by simp [n]) (by positivity))
    (fun _ => by simp only [Pi.zero_apply, NNRat.cast_zero]; positivity) (Fin.forall_fin_two.2 ⟨fun _ => two, fun _ => one⟩) κ κ0 μ _ x.pos,
    (Set.finite_Iic C.dim).eventually_all.2 fun m l => have lt := (Nat.mul_lt_mul_of_pos_left (inside l) u0).trans_eq eq.symm; x.smooth.size _ lt.le _ lt] with n h size V r z slab
  refine (h (s := x.m + 4 * (𝒬.M.η * x.m)) r.2.1 r.1 (fun m l => ?_) z slab).trans_eq (by ring)
  specialize size m l; specialize inside l
  rw [zero_add, show m • grid 𝒬.q₂ v v 0 = grid 𝒬.q₂ (m * v : ℕ) (m * v : ℕ) 0 from funext fun i => by cases i <;> simp [grid] <;> field_simp]
  generalize m * v = m at size inside
  have k := r.2.row_le (k := (⟨m, Finset.mem_Iic.2 inside.le⟩, ⟨m, Finset.mem_Iio.2 inside⟩)) (s := x.m)
  dsimp only at k size
  rw [eq, show grid (u * 𝒬.q₂) (u * m : ℕ) (u * m : ℕ) 0 = grid 𝒬.q₂ m m 0 from funext fun i => by cases i <;> simp [grid] <;> field_simp] at size
  exact k size

set_option maxHeartbeats 800000 in
theorem exists_drifts : ∃ B ≥ (1 : ℝ),
    ∀ {Q H} (F : C.Frame Q H) {W : Products.Lat.Stage F.frame} (S : Products.Generic.Site W) (a o j n V z) {x : ℚ≥0} {b}, x ≤ 1 → (∀ t ≤ C.dim, |F.solution a (S.add (Dir.one.by t)) o j n V z| ≤ b) →
      |F.solution a (S.add (Dir.one.by x)) o j n V z - F.solution a S o j n V z| ≤ x * (B * b) := by
  obtain ⟨B, big, drift⟩ := exists_drift C.dim
  refine ⟨B, big, fun {Q H} F W S a o j n V z x b low h => ?_⟩
  have e (x : ℚ≥0) : F.solution a (S.add (Dir.one.by x)) o j n V z = ((F.area S n * F.N n ^ (C.factorParameters a o).lines.length) • LinearMap.proj (φ := fun _ => ℝ) z ∘ₗ
      C.density a o j H) (Products.Rough.shift (F.frame.deg S.g n + (x : ℝ) • F.frame.one.deg n) V.obj.chi) := by
    simp only [Frame.solution, F.frame.deg_add, F.frame.deg_by]; rfl
  conv in F.solution a S => rw [← show S.add (Dir.one.by 0) = S by simp [Products.Generic.Site.add, Dir.by]]
  rw [e, e, NNRat.cast_zero]
  refine drift x low V _ _ (F.frame.one.isConvex n) fun k l => ?_
  beta_reduce; rw [← NNRat.cast_natCast, ← e]; exact h k l

set_option maxHeartbeats 2400000 in
theorem exists_read (A : C.FilterPositions) : ∃ c > 0, ∀ {Q : Fin 2 → _}, (∀ i, C.Exceeds (Q i)) →
    ∀ {a 𝓛} (Φ : A.FarTestFamily a 𝓛), ∀ᶠ H in Fibres.polars C.Top, ∀ (F : C.Frame Q H) {E : Products.Lat.Stage F.frame} (𝒬 : Prime.Term.Query E) {u : ℕ}, C.dim < 𝒬.M.q → 0 < u →
      𝒬.M.q' = u * 𝒬.q₂ → C.dim < 𝒬.q₂ → (F.densities a).Read c C.recurrence 𝒬 (F.τ₁ Φ) (F.t₂ Φ) (F.τ₂ Φ) := by
  choose c c0 first using fun a => C.exists_first_le a (|A.y₁| + 1)
  choose s s0 spot using fun a k => C.exists_spot a k (|A.y₁| + 1)
  obtain ⟨⟨b, one, most⟩, B, big, drift⟩ := And.intro ((Set.finite_range fun a => c a ⊔ (5 * s a none + 1)).bddAbove.exists_ge 1) C.exists_drifts
  have le : ∀ x ∈ Set.range c, x ≤ b := Set.forall_mem_range.2 fun a => le_sup_left.trans (most _ ⟨a, rfl⟩)
  refine ⟨B * b, by positivity, fun {Q} ex a _ Φ => ?_⟩
  filter_upwards [Φ.eventually_labels, first a Q (ex 1), spot a (some 0) ex, spot a none ex] with H labels first second both F E 𝒬 u fine u0 eq wide
  specialize second F 𝒬 wide u0 eq; specialize both F 𝒬 wide u0 eq
  have size {S : Products.Generic.Site 𝒬.stage} {n} {V : (𝒬.stage.Y n).Cx H} {g : ℕ → _} {s} (h : ∀ᶠ i in atTop, FormsAsCovers.Tests.Mods.row V (g i) ≤ s * S.unit n i) : 0 ≤ s :=
    h.exists.elim fun i k => nonneg_of_mul_nonneg_left (le_trans (FormsAsCovers.Tests.Mods.row_nonneg ..) k) (S.unit_pos n i)
  have zero (S : Products.Generic.Site 𝒬.stage) : S.add (Dir.one.by 0) = S := by simp [Products.Generic.Site.add, Dir.by]
  refine ⟨fun S j n V ψ on thick => ⟨(labels on F S thick).1, ?_⟩, fun S j n V => ⟨F.holds a S _ j n V, ((F.holds ..).1.sub ((F.holds ..).1.const_smul _)).add ((F.holds ..).1.const_smul _)⟩,
    fun S j κ κ0 μ ε ε0 => (first F S j _ fine κ κ0 μ ε ε0).mono fun n h V s thick tame rows z slab => ?_,
    fun S j t q x mesh fine low κ κ0 μ ε ε0 => (first F S j q fine κ κ0 μ (ε / B) (by positivity)).mono fun n h V s thick tame rows z slab => ?_, fun p j x low η κ κ0 μ => ?_, ?_⟩
  · rw [Prime.Term.product, Prime.Term.label_shift, (labels on F _ thick).2.1, (labels on F S thick).2.1, (labels on F S thick).2.2]
    exact (Prime.Term.integral_product ψ on (F.holds ..).1 (F.holds ..).1 (F.holds ..).1 ..).symm
  · have := size (rows _ ⟨Nat.zero_lt_of_lt fine, le_rfl⟩)
    grw [← (le _ ⟨a, rfl⟩).trans (le_mul_of_one_le_left (zero_le_one.trans one) big)]; simpa only [Nat.cast_zero, zero] using! h 0 (Nat.zero_le _) thick tame rows z slab
  · have := size (rows _ le_rfl)
    have t0 : 0 < t := Nat.pos_of_mul_pos_right ((Nat.zero_lt_of_lt ‹C.dim < 𝒬.M.q›).trans_eq mesh.symm)
    simp only [Frame.densities]
    refine (drift F S a (some 1) j n V z (b := c a * s + ε / B) low fun k l => ?_).trans (by grw [le _ ⟨a, rfl⟩]; exact le_of_eq (by field_simp))
    refine h k l thick tame (fun m i => ?_) z slab
    rw [show Products.Steps.tick .one q m = Products.Steps.tick .one 𝒬.M.q (t * m) by rw [← mesh]; rw [Products.Steps.tick, Products.Steps.tick]; push_cast; rw [mul_div_mul_left _ _ (by positivity)]]; exact rows m i.2
  · filter_upwards [(Set.finite_Iic C.dim).eventually_all.2 fun t l => both t l p j κ κ0 μ] with n h V r
    refine ⟨(F.holds ..).1.sub (F.holds ..).1, fun z slab => ?_⟩
    simp only [Frame.densities, Pi.sub_apply]
    refine (drift F (𝒬.site p.r p.g) a none j n V z low (h · · V r z slab)).trans ?_
    have m0 := p.pos; have s0 := s0 a none
    grw [η, show s a none * (1 + 4 * 1) + 1 ≤ b by linarith only [le_sup_right.trans (most _ ⟨a, rfl⟩)], mul_assoc B]
  obtain ⟨D, e⟩ : ∃ D : _ → ℝ, ∀ k, s a k * (1 + 4 * 𝒬.M.η) + 1 = D k := ⟨_, fun _ => rfl⟩
  refine ⟨D (some 0) + |𝒬.M.l| * D (some 0) + |𝒬.M.ε| * D none, fun p j κ κ0 μ => ?_⟩
  filter_upwards [second 1 NeZero.one_le p j κ κ0 μ, second 0 (Nat.zero_le _) p j κ κ0 μ, both 0 (Nat.zero_le _) p j κ κ0 μ] with n x y z V r σ slab
  rw [e] at x y z; rw [Nat.cast_zero, zero] at y z; rw [Nat.cast_one] at x
  simp only [Frame.densities, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  grw [abs_add_le, abs_sub, abs_mul, abs_mul, x V r σ slab, y V r σ slab, z V r σ slab]; exact le_of_eq (by ring)

end FormsAsCovers.Summit.Main.Choices
