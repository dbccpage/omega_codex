import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Walls.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Polarisation.Main

namespace FormsAsCovers.Summit.Model.IsGrid
open Grand.Limit Filter Topology Finset Real
open Transport (Polar)

variable {P : Type} [Divisors P] {d r : ℕ} {X : Model P d} {U f : P → ℝ} {s : Fin r → P → ℝ} {δ : ℝ} (G : X.IsGrid f s)
include G

theorem eventually_shape : ∀ᶠ k in atTop, ∀ B ≥ (0 : ℝ), ∀ t ≥ (0 : Fin r → ℝ), X.IsShape k k (B • f + ∑ j, t j • s j) := by
  have (S : Finset (Fin r)) : X.AreShapes fun x : Set.Ici (0 : ℝ × (Fin r → ℝ)) => x.1.1 • f + ∑ j ∈ S, x.1.2 j • s j := by
    induction S using Finset.cons_induction with
    | empty => simpa using G.first.areShapes.smul fun x : Set.Ici (0 : ℝ × (Fin r → ℝ)) => x.2.1
    | cons j S _ k => simpa only [sum_cons, add_left_comm] using ((G.segment j).areShapes.smul fun x : Set.Ici (0 : ℝ × (Fin r → ℝ)) => x.2.2 j).add k
  exact (this univ).eventually.mono fun _ h B p t q => h ⟨(B, t), p, q⟩

variable (big : X.IsBig U) (maj : majorant ∈ Deg ⟨U, big.convex⟩)
include maj

theorem exists_polar_wall (pos : 0 < δ) (q : ℝ) : ∃ n e, ∃ γ > 0, ∀ᶠ M : ℕ in atTop, ∀ w > 0, ∃ Z, 0 ≤ Z ∧ Dominates (δ • U) Z ∧ ∃ N : ℝ,
    ∀ ⦃H⦄ ⦃h F : Deg H⦄ ⦃g : ℕ⦄ ⦃B⦄ ⦃t c : Fin r → ℝ⦄ ⦃W E⦄, N ≤ g → B ∈ Set.Icc 0 (q * g) → (∀ j, N ≤ t j) → c ∈ Set.Icc 0 t →
      X.IsWall ((g : ℝ) • f + w • ∑ j, t j • s j) (∑ j, c j • s j) W → IsConvex E → E ∈ Set.Icc 0 ((γ * w) • majorant) →
      h.1 = U + (B • f + ∑ j, t j • s j) + W + E → F.1 = (M * g : ℝ) • f → ∃ m : Z ∈ Deg H, Nonempty (Polar X n e w h F ⟨Z, m⟩) := by
  obtain ⟨k, shape, one, large⟩ := (G.eventually_shape.and (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop 1).and (eventually_ge_atTop q)))).exists
  obtain ⟨⟨n, e, main⟩, C, C0, tiny⟩ := And.intro (G.exists_polar big maj pos k) (big.exists_pseudo Divisors.majorant_mem)
  refine ⟨n, e, (2 * C)⁻¹, by positivity, main.mono fun M main w w0 => (main w w0).imp fun Z => .imp_right <| .imp_right <| .imp
    fun N main H h F g B t c W E fast mB long mc wall cE mE eq eF => ?_⟩
  have t0 := mc.1.trans mc.2
  have sum {t : Fin r → ℝ} (z : 0 ≤ t) p : 0 ≤ (∑ j, t j • s j) p := sum_nonneg (fun j _ => smul_nonneg (z j) (G.segment j).1) p
  have split : ∑ j, (t + c) j • s j = ∑ j, t j • s j + ∑ j, c j • s j := by simp [add_smul, sum_add_distrib]
  have f0 p : 0 ≤ B * f p := mul_nonneg mB.1 (G.first.1 p)
  have low p : U p + (∑ j, t j • s j) p ≤ h.1 p := by have := wall.2 p; have := mE.1 p; rw [eq]; dsimp at *; linarith [f0 p]
  replace main := @main H h F g _ ⟨shape B mB.1 (t + c) (add_nonneg t0 mc.1), fast, t + c, fun j => le_add_of_le_of_nonneg (long j) (mc.1 j),
    le_add_of_nonneg_left f0, .of_nonneg fun p => by
      have := mul_le_mul_of_nonneg_right (mB.2.trans (mul_le_mul_of_nonneg_right large g.cast_nonneg)) (G.first.1 p)
      have := le_mul_of_one_le_left (sum (add_nonneg t0 mc.1) p) one
      dsimp at *; linarith [majorant_pos p]⟩
  refine main ⟨fun p => (add_nonneg (big.2 p) (sum t0 p)).trans (low p), ?_, ?_, ?_⟩ eF
  · refine Set.mem_of_eq_of_mem ?_ (Divisors.add_mem (G.convex_box (add_nonneg mB.1 g.cast_nonneg) (sub_nonneg.2 <| mc.2 ·))
      (Divisors.smul_mem zero_le_two (Divisors.add_mem wall.1 cE)))
    simp only [eq, split, sub_smul, sum_sub_distrib]; module
  · have quarter := big.smul (div_pos w0 four_pos)
    refine ((wall.le one_pos quarter).add (tiny (t := (2 * C)⁻¹ * w) (by positivity) quarter)).mono fun p => ?_
    have x := mE.2 p; have y := congrFun eq p
    have z : (2 * C)⁻¹ * w * (C * U p) = w / 2 * U p := by field_simp
    rw [split]; dsimp at x y ⊢; linarith [mul_le_mul_of_nonneg_left (low p) w0.le]
  refine (wall.ge one_pos (big.smul w0)).mono fun p => ?_
  have x := mE.1 p; have y := congrFun eq p
  rw [split]; dsimp at x y ⊢; linarith [mul_le_mul_of_nonneg_left (low p) w0.le]

theorem exists_polar_far (pos : 0 < δ) (q : ℝ) : ∃ n e, ∀ᶠ M : ℕ in atTop, ∀ ⦃i W⦄, X.AreWalls f (s i) s W → ∃ K : ℝ, ∀ᶠ L : ℝ in atTop,
    ∃ Z, 0 ≤ Z ∧ Dominates (δ • U) Z ∧ ∀ᶠ N : ℝ in atTop, ∀ ⦃H⦄ ⦃h F : Deg H⦄ ⦃g : ℕ⦄ ⦃B⦄ ⦃t : Fin r → ℝ⦄ ⦃E⦄,
      N * exp (-(L / 2)) ≤ g → B ∈ Set.Icc 0 (q * g) → (∀ j, K ≤ t j) → exp (L / 9) ≤ t i → IsConvex E → E ∈ Set.Icc 0 (exp (-(L / 9)) • majorant) →
      h.1 = U + B • f + N • (∑ j, t j • s j + W L) + E → F.1 = (M * g : ℝ) • f → ∃ m : Z ∈ Deg H, Nonempty (Polar X n e (exp (-(10⁻¹ * L))) h F ⟨Z, m⟩) := by
  obtain ⟨n, e, γ, γ0, main⟩ := G.exists_polar_wall big maj pos q
  refine ⟨n, e, main.mono fun M main i W ⟨K, C, _, walls⟩ => ⟨max K 1, ?_⟩⟩
  have lim := tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (r := (90 : ℝ)) (by simp))
  filter_upwards [eventually_ge_atTop 0, lim.eventually_ge_atTop C, lim.eventually_ge_atTop γ⁻¹, walls] with L L0 (x : C ≤ exp (L / 90)) (y : γ⁻¹ ≤ exp (L / 90)) ⟨c, mc, wall⟩
  obtain ⟨Z, Z0, dom, N₀, main⟩ := main _ (exp_pos (-(10⁻¹ * L)))
  refine ⟨Z, Z0, dom, ?_⟩
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop N₀, (tendsto_id.atTop_mul_const (exp_pos (-(L / 2)))).eventually_ge_atTop N₀]
    with N N0 a b H h F g B t E fast mB long slow cE mE eq eF
  have one j := le_of_max_le_right (long j)
  replace mc : c ∈ Set.Icc 0 t := ⟨(mc · |>.1), fun j => (mc j).2.trans (le_of_max_le_left (long j))⟩
  have out (t : Fin r → ℝ) : ∑ j, (N • t) j • s j = N • ∑ j, t j • s j := by simp [smul_sum, mul_smul]
  refine main (t := N • t) (c := N • c) (W := N • W L) (b.trans fast) mB (fun j => a.trans (le_mul_of_one_le_right N0 (one j)))
    ⟨smul_nonneg N0 mc.1, smul_le_smul_of_nonneg_left mc.2 N0⟩ ?_ cE ⟨mE.1, mE.2.trans (smul_le_smul_of_nonneg_right ?_ fun p => (majorant_pos p).le)⟩ (by rw [eq, out]; module) eF
  · rw [out, out]
    refine (wall.smul N0).mono fun p => ?_
    have u : N * (C * exp (-L)) ≤ g := by grw [← fast, x, ← exp_add]; gcongr; linarith
    have v : C ≤ exp (-(10⁻¹ * L)) * t i := by grw [← slow, x, ← exp_add]; gcongr; linarith
    have z : t i * s i p ≤ _ := single_le_sum (f := fun j => t j • s j) (fun j _ => smul_nonneg (zero_le_one.trans (one j)) (G.segment j).1) (mem_univ i) p
    dsimp; grw [← z]
    linarith [mul_le_mul_of_nonneg_right u (G.first.1 p), mul_le_mul_of_nonneg_right v (mul_nonneg N0 ((G.segment i).1 p))]
  grw [← inv_mul_le_iff₀ γ0, y, ← exp_add]; gcongr; linarith

end FormsAsCovers.Summit.Model.IsGrid
