import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.NearlyRegularSite
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.BoundaryRemainder

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Interior
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Filter Finset Model Model.Over
open Grand.Limit (Divisors)
open Products (GradedSubmodules Shifted)
open Products.Rough (ex dm HasLengths ex_eq dim_map_eq_sub_dim_inf_ker dim_submodule_mono convex_of convex_add convex_smul convex_nsmul)
open Transport (IsAmple)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b c e o : Deg H} {s t : Y.Ring}

local notation "𝐡" => Tests.Space.polar H
local notation "Cvx" => Grand.Limit.IsConvex

open Grand Grand.Variety Topology
open FormsAsCovers.Summit.Products.Lat (Stage Margins grid)
open scoped NNRat

variable {F : Products.Lat.Frame ι X H} {W : Stage F}

variable (F) in
structure Side (p : Products.Lat.Point) (D : Deg H) (z : ι → Deg H) where
  (Q u : ι → Deg H)
  ν : twists F
  e : Fin 3 → ι → Deg H
  sum (n : ι) : F.deg p n = Q n + ∑ j, e j n
  lines (j : Fin 3) (n : ι) (Y : X.Over) : Ends.IsPencil Y (e j n)
  out (n : ι) : X.Effective ((ν.1 n).1 - (D - (Q n + u n)).1⁺) ∧ Split.IsLinear (u n) ∧ Cvx (Q n).1 ∧ 0 ≤ D ∧ 0 ≤ z n ∧ Q n + u n ≤ z n

structure Box (S : Products.Generic.Site W) (q N : ℕ) (p₁ p₂ : Products.Lat.Point) (m δ₁ δ₂ θ₁ θ₂ : ℝ) (D₁ D₂ : Deg H) (z₁ z₂ : ι → Deg H) where
  (s k t l : ℕ)
  le : k ≤ s ∧ l ≤ t
  pos : 0 < m ∧ δ₂ ∈ Set.Ioc 0 δ₁ ∧ 0 ≤ D₁ ∧ 0 ≤ D₂
  soft : IsSoft S
  small (i : Products.Lat.Dir) : (s • p₁) i ≤ θ₁ * grid q 1 0 0 i ∧ (t • p₂) i ≤ θ₂ * grid q 0 1 0 i
  (ρ τ : ∀ n, Sect (W.Y n) H)
  comm : Commute ρ τ
  (ν₁ ν₂ : twists F)
  deg (n : ι) : (ρ n).e = degree F n (k • p₁) + term n ν₁ ∧ (τ n).e = degree F n (l • p₂) + term n ν₂
  edge (i : Bool) : letI g := grid q i.toNat 1 0; IsEdge S τ δ₂ g q (l • z₂) ∧ IsOnto S g q (fun _ => ⟨0, 0, zero_mem _⟩) (δ₁ / θ₁ ⊓ δ₂ / θ₂)
  edges : letI g := grid q 1 1 0; IsEdge S ρ δ₁ g q (k • z₁) ∧ IsEdge S (ρ * τ) δ₁ g q (k • z₁ + l • z₂)
  short {x y j : ℕ} : x < q ∧ j = s ∨ x ≤ q ∧ j = 0 → y + 1 < q → Short S (grid q x y 0 + j • p₁ + t • p₂) m
  second {x y j : ℕ} : x < q ∧ j = s ∨ x ≤ q ∧ j = 0 → y + 1 < q → SplitsRowsNear S τ (grid q x y 0 + j • p₁ + t • p₂) δ₂ fun _ => D₂
  both {x y : ℕ} : x < q → y + 1 < q → SplitsRowsNear S (ρ * τ) (grid q x y 0 + s • p₁ + t • p₂) δ₁ fun _ => D₁ + D₂
  parts {x y : ℕ} : x < q → y + 1 < q → Parts S ρ τ (grid q x y 0 + s • p₁ + t • p₂) δ₁
  even {x y j u v : ℕ} : x + (N + 1) * u < q ∧ j = s ∨ x + (N + 1) * u ≤ q ∧ j = 0 → y + (N + 1) * v + 1 < q → N * u ≤ x → N * v ≤ y →
    IsEven S δ₂ N (grid q u v 0) (grid q x y 0 + j • p₁ + t • p₂)

theorem grid_mul {u : ℕ} (pos : 0 < u) (q x y) : grid q x y 0 = grid (q * u) (x * u) (y * u) 0 := by
  simp only [grid, Nat.cast_mul, ← mul_assoc, mul_div_mul_right _ _ (Nat.cast_ne_zero (R := ℚ≥0).2 pos.ne'), Nat.cast_zero, zero_div]

theorem grid_mono {q x y u v : ℕ} (l : x ≤ u) (k : y ≤ v) : grid q x y 0 ≤ grid q u v 0 := by
  obtain ⟨⟨u, rfl⟩, v, rfl⟩ := And.intro (exists_add_of_le l) (exists_add_of_le k); exact le_self_add.trans_eq (add_grid ..)

theorem smul_grid (k q x y : ℕ) : k • grid q x y 0 = grid q (k * x) (k * y) 0 := by simp [grid, ← Pi.single_smul, mul_div_assoc, -nsmul_eq_mul]; simp

set_option maxHeartbeats 800000 in
theorem exists_box (d : ℕ) [NeZero d] : ∃ N : ℕ, ∀ q > 1, ∀ μ₁ > (0 : ℝ), ∀ᶠ θ₁ in 𝓝[>] (0 : ℝ), ∀ᶠ u₁ in atTop, ∀ᶠ μ₂ in 𝓝[>] (0 : ℝ), ∀ᶠ θ₂ in 𝓝[>] (0 : ℝ), ∀ᶠ u₂ in atTop,
    ∀ r, ∃ u > 0, ∀ᶠ η in 𝓝[>] (0 : ℝ),
    ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} {F : Products.Lat.Frame ι X H} {W : Stage F} {S : Products.Generic.Site W} {M : Margins} {m D₁ D₂ z₁ z₂},
      letI p₁ := grid u₁ 1 0 0; letI p₂ := grid u₂ 0 1 0
      S.IsSmooth M m → IsSoft S → 0 < m → M.η = η → 0 < M.q' → q * u₁ * u₂ * u ∣ M.q' → F.r₁ ⊔ F.r₂ ≤ r → Side F p₁ D₁ z₁ → Side F p₂ D₂ z₂ →
      Nonempty (Box S q N p₁ p₂ m (μ₁ * m) (μ₂ * m) θ₁ θ₂ D₁ D₂ z₁ z₂) := by
  refine (exists_even d).imp fun N even q q1 μ₁ pos₁ => ?_
  obtain ⟨A, A0, hA⟩ : ∃ A > (0 : ℝ), (d + 1 : ℝ) ^ (d * q) = A := ⟨_, by positivity, rfl⟩
  have choice (K : ℕ) {μ : ℝ} (pos : 0 < μ) : ∀ᶠ θ in 𝓝[>] (0 : ℝ), A ≤ μ / θ ∧ ∃ L > (0 : ℕ), K * (4 * (A * 2)) / L ≤ μ / 2 ∧ ∀ᶠ u : ℕ in atTop, (L + 1) * q < u ∧ K * q ≤ u ∧ K * q / u ≤ θ :=
    Eventually.mono (Ioc_mem_nhdsGT (div_pos pos A0)) fun θ m => ⟨(le_div_comm₀ m.1 A0).1 m.2,
      ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat _).eventually_le_const (half_pos pos))).exists.imp fun L h =>
        ⟨h.1, h.2, ((eventually_gt_atTop _).and ((eventually_ge_atTop _).and ((tendsto_const_div_atTop_nhds_zero_nat _).eventually_le_const m.1)))⟩⟩
  obtain ⟨K₁, cleave⟩ := exists_cleaves ((q + 1) * q) (show 0 < μ₁ / 32 by positivity)
  refine (choice K₁ pos₁).mono fun θ₁ ⟨A₁, L₁, z₁, few₁, h⟩ => h.mono fun u₁ ⟨big₁, le₁, small₁⟩ => Eventually.mono (Ioc_mem_nhdsGT (show 0 < μ₁ / 4 by positivity)) fun μ₂ ⟨pos₂, less⟩ => ?_
  obtain ⟨K₂, cleave⟩ := cleave ((q + 1) * q) (μ₂ / 8) (by positivity)
  refine (choice K₂ pos₂).mono fun θ₂ ⟨A₂, L₂, z₂, few₂, h⟩ => h.mono fun u₂ ⟨big₂, le₂, small₂⟩ r => (even r).imp fun u ⟨u0, C, even⟩ => ⟨u0, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (((continuous_const_mul (C : ℝ)).tendsto 0).eventually_le_const (u := μ₂) (by simpa))]
  rintro η (η0 : 0 < η) (tiny : C * η ≤ μ₂) P ι _ X H F W S M m D₁ D₂ x₁ x₂ smooth soft m0 rfl q0 ⟨w, eq⟩ few one two
  obtain ⟨p₁, p₂, w0⟩ : 0 < u₁ ∧ 0 < u₂ ∧ 0 < w := ⟨by omega, by omega, pos_of_mul_pos_right (eq ▸ q0) zero_le⟩
  obtain ⟨e, he⟩ : ∃ e, e = u₁ * u₂ * u * w := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  have mesh : M.q' = q * e := by rw [eq, he]; ring
  have spot (x y : ℕ) {s t} (a : s ≤ K₁) (b : t ≤ K₂) : ∃ i ≤ e, (s = 0 → i = 0) ∧ ∃ j ≤ e,
      grid q x y 0 + s • grid u₁ 1 0 0 + t • grid u₂ 0 1 0 = grid M.q' (x * e + i) (y * e + j) 0 :=
    ⟨s * q * (u₂ * u * w), by grw [a, le₁, he]; linarith only, by simp +contextual, t * q * (u₁ * u * w), by grw [b, le₂, he]; linarith only, by
      rw [grid_mul e0 q, grid_mul (u := q * (u₂ * u * w)) (by positivity) u₁, grid_mul (u := q * (u₁ * u * w)) (by positivity) u₂, ← mesh,
        show u₁ * (q * (u₂ * u * w)) = M.q' by linarith only [eq], show u₂ * (q * (u₁ * u * w)) = M.q' by linarith only [eq], smul_grid, smul_grid, add_grid, add_grid]; simp [mul_assoc]⟩
  have inside {x i} (l : i ≤ e) : x < q ∨ x ≤ q ∧ i = 0 → x * e + i ≤ M.q' := by rintro (c | ⟨c, o⟩); exacts [by nlinarith only [c, l, mesh], by nlinarith only [c, o, mesh]]
  have below {y j} (l : j ≤ e) (c : y + 1 < q) : y * e + j < M.q' := by nlinarith only [c, l, mesh, e0]
  have short {x y s t} (a : s ≤ K₁) (b : t ≤ K₂) (c : x < q ∨ x ≤ q ∧ s = 0) (l : y + 1 < q ∨ y < q ∧ s = 0 ∧ t = 0) :
      Short S (grid q x y 0 + s • grid u₁ 1 0 0 + t • grid u₂ 0 1 0) m := by
    have key a (l : a ≤ M.q') b (k : b < M.q') : Short S (grid M.q' a b 0) m := by
      have := smooth.size a l b k
      simp only [Short, ← F.deg_add, Products.Generic.Site.far, ← add_assoc, add_comm (grid M.q' a b 0) S.g]; exact this
    obtain l | ⟨l, rfl, rfl⟩ := l; swap
    · rw [zero_nsmul, zero_nsmul, add_zero, add_zero, grid_mul e0, ← mesh]; exact key _ (by rw [mesh]; gcongr; omega) _ (by rw [mesh]; gcongr)
    obtain ⟨i, li, z, j, lj, h⟩ := spot x y a b
    exact h ▸ key _ (inside li (c.imp_right (.imp_right z))) _ (below lj l)
  have base (i : Bool) : Short S (grid q i.toNat 1 0) m := by simpa using short (x := i.toNat) (y := 1) zero_le zero_le (.inl (i.toNat_le.trans_lt q1)) (by omega)
  have fit {L u : ℕ} (l : (L + 1) * q < u) (x y) : (L + 1) • grid u x y 0 ≤ grid q x y 0 := by
    rw [grid_mul (zero_le.trans_lt l) q, grid_mul (one_pos.trans q1) u, mul_comm u, smul_grid]; exact grid_mono (by nlinarith only [l]) (by nlinarith only [l])
  obtain ⟨R, deg₁, onto₁⟩ := exists_constantOfNorm (D := fun _ => D₁) (g := fun _ => grid q 1 1 0) (R := q) GaussianFoundations.TestsBoundedBy.even soft one.sum (one.lines · · _) one.ν.2.1 (one.ν.2.2 · |>.1) m0 z₁ (by omega)
    (fun _ => base true) (fun _ => (fit big₁ 1 0).trans (le_self_add.trans_eq (add_grid q 1 0 0 1))) one.out
  obtain ⟨T, deg₂, onto₂⟩ := exists_constantOfNorm (D := fun _ => D₂) (R := q) GaussianFoundations.TestsBoundedBy.odd soft two.sum (two.lines · · _) two.ν.2.1 (two.ν.2.2 · |>.1) m0 z₂ (by omega) base
    (fun i => (fit big₂ 0 1).trans (le_add_self.trans_eq (add_grid q i.toNat 0 0 1))) two.out
  obtain ⟨n₀⟩ := nonempty_of_neBot (F.𝒰 : Filter ι)
  have comm := R.commute T (by rintro _ ⟨_, rfl⟩ ⟨_, e⟩; simp at e)
  let Γ (n : ℕ) := (range n ×ˢ range (q - 1)).image fun p => grid q p.1 p.2 0
  have card {n} (l : n ≤ q + 1) : #(Γ n) ≤ (q + 1) * q := card_image_le.trans (by simpa using Nat.mul_le_mul l (q.sub_le 1))
  have mem {n x y} (a : x < n) (b : y + 1 < q) : grid q x y 0 ∈ Γ n := mem_image.2 ⟨(x, y), by simp; omega, rfl⟩
  obtain ⟨s, ls, k, lk, t, lt, l, ll, second, both⟩ := cleave (Γ₁ := Γ q) (Γ₂ := Γ (q + 1)) soft comm R.deg T.deg (fun n => ⟨R.broad n, T.broad n⟩)
    (image_subset_image (by gcongr; omega)) (card q.le_succ) (card le_rfl) m0 fun g i s a t b c => by
      obtain c | c := c
      · obtain ⟨p, o, rfl⟩ := mem_image.1 i; simp at o; exact short a b (by omega) (by omega)
      obtain ⟨p, o, rfl⟩ := mem_image.1 c; simp at o; exact short a b (by omega) (by omega)
  have edge₁ := ((R.isEdge (onto₁ true)).pow k).mono (ε := μ₁ / 2 * m) (by grw [hA, lk, ls, ← few₁]; exact le_of_eq (by simp; ring))
  have edge₂ i := ((T.isEdge (onto₂ i)).pow l).mono (ε := μ₂ / 2 * m) (by grw [hA, ll, lt, ← few₂]; exact le_of_eq (by simp; ring))
  refine ⟨s, k, t, l, ⟨lk, ll⟩, ⟨m0, ⟨mul_pos pos₂ m0, by nlinarith only [m0, pos₁, less]⟩, (one.out n₀).2.2.2.1, (two.out n₀).2.2.2.1⟩, soft, fun i => ⟨?_, ?_⟩,
    R.τ ^ k, T.τ ^ l, comm.pow_pow k l, k • one.ν, l • two.ν, fun n => ?_, fun i => ⟨(edge₂ i).mono (by nlinarith only [m0, pos₂]),
    ((base i).isOnto (by omega)).mono (by rw [hA, mul_div_right_comm, mul_div_right_comm]; exact le_inf (by gcongr) (by gcongr))⟩,
    ⟨edge₁.mono (by nlinarith only [m0, pos₁]), (edge₁.mul (edge₂ true)).mono (by nlinarith only [m0, pos₁, less])⟩,
    fun a b => short (by omega) lt (by omega) (.inl b), fun a b => (second _ (mem (by omega) b) _ (by omega) (a.symm.imp (·.2) (mem ·.1 b))).mono (by linarith only),
    fun a b => (both _ (mem a b)).1.mono (by nlinarith only [m0, less]), fun a b => Parts.mono (both _ (mem a b)).2 (by nlinarith only [m0, less, pos₁]),
    fun {x y j a b} h₁ h₂ h₃ h₄ => ?_⟩
  · grw [← small₁, ← ls]; exact le_of_eq (by cases i <;> simp [grid]; field_simp)
  · grw [← small₂, ← lt]; exact le_of_eq (by cases i <;> simp [grid]; field_simp)
  · simp only [Pi.pow_apply, Sect.e_pow, deg₁, deg₂, map_nsmul, smul_add]; exact ⟨rfl, rfl⟩
  obtain ⟨i, li, z, j', lj, h⟩ := spot x y (s := j) (by omega) lt
  have unit a : a * e = u * (a * (u₁ * u₂ * w)) := by rw [he]; ring
  rw [h, grid_mul e0 q, ← mesh, unit a, unit b]
  refine fun ν ξ wide => (even smooth soft few (mul_pos η0 m0) ?_ ?_ ν ξ wide).mono fun n h V => (h V).mono (by have := V.pos; grw [← mul_assoc _ M.η, tiny]) <;> rw [← unit]
  · exact ⟨by nlinarith only [h₃], by linarith only [inside li (h₁.imp (·.1) (.imp_right z))]⟩
  exact ⟨by nlinarith only [h₄], by linarith only [below lj h₂]⟩

end FormsAsCovers.Summit.Prime.Interior
