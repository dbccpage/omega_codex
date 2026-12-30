import Gln.GaussianModel.Foundations.Moduli.Tripod.Plane

noncomputable section
namespace GaussianFoundations.Moduli.Tripod.Plane
open Set
variable {α β γ β' γ' : Type} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
  [Lattice γ] [BoundedOrder γ] [RankLattice γ] [Lattice β'] [BoundedOrder β'] [RankLattice β'] [Lattice γ'] [BoundedOrder γ'] [RankLattice γ']
  {n k j : ℕ} {s t a c e e' : ℝ} (P : Plane n α β γ) {G G' : γ}
local notation "η" => ((n : ℝ)⁻¹)
local notation "h" => ((k : ℝ)⁻¹)

structure Fits (e : ℝ) (G : γ) (c t : ℝ) : Prop where
  low : tri (t - c) - e ≤ rk (G ⊓ P.R t)
  x : exc G (P.X t) ≤ tri (t - c) + e
  m : exc G (P.M t) ≤ tri (t - c) + e

def bands (k j : ℕ) (c : ℝ) : γ := (Finset.range j).sup fun i => P.R (i * (k : ℝ)⁻¹ + (k : ℝ)⁻¹) ⊓ P.X (i * (k : ℝ)⁻¹) ⊓ P.M c

theorem anti_bands : Antitone (P.bands k j) := fun _ _ l => Finset.sup_mono_fun fun _ _ => inf_le_inf_left _ (P.anti_M l)

theorem bands_succ : P.bands k (j + 1) c = P.R (j * h + h) ⊓ P.X (j * h) ⊓ P.M c ⊔ P.bands k j c := by simp [bands, Finset.range_add_one]

theorem bands_le : P.bands k j c ≤ P.R (j * h) := Finset.sup_le fun i m => inf_le_left.trans <| inf_le_left.trans <| P.mono_R <| by
  rw [← add_one_mul]; gcongr; exact_mod_cast Finset.mem_range.1 m

private theorem mem (l : j ≤ k) : j * h ∈ Icc 0 1 := grid_mem (mem_grid.2 ⟨j, l, rfl⟩)

theorem rk_bands_le (u : 12 * η ≤ h ^ 2) (l : j ≤ k) (c) : rk (P.bands k j c) ≤ tri (j * h - c) + 4 * h := by
  suffices rk (P.bands k j c) ≤ tri (j * h - c) + 4 * h * (j * h) by grw [this]; gcongr 1; grw [(mem l).2]; simp
  induction j with | zero => simp [bands, rk_bot, tri_nonneg] | succ j ih
  have m := mem l; rw [Nat.cast_succ, add_one_mul] at m ⊢
  grw [bands_succ, rk_sup_le, ih (by omega), P.rank_band_le₂ m.2 ⟨by positivity, by simp⟩]
  linarith [tri_le (j * h + h - c) (j * h - c), sq_nonneg h]

theorem le_rk_inf_X (l : t ≤ 1) (m : c ∈ Icc 0 1) : c - tri t + tri (t - c) - 12 * η ≤ rk (P.r (P.V.A c) ⊓ P.X t) := by
  refine le_trans ?_ (P.le_rk_of_layers P.U.swap.scale_m (fun s => c * s - tri (t - (1 - s)) + tri (t - (1 - s) - c))
    fun s _ _ => ⟨P.V.A c ⊓ P.V.x (t - (1 - (s + η))), ?_, ?_⟩)
  · rw [tri_of_nonpos (u := t - (1 - 0)) (by linarith), tri_of_nonpos (u := t - (1 - 0) - c) (by linarith [m.1])]; simp
  · have := P.le_X (1 - (s + η)) t; dsimp only; rw [map_inf]; order
  · have := (abs_le.1 (P.V.near m.2 (t - (1 - (s + η))) 0)).1
    have e (v) : max (c - max v 0 - max 0 0) 0 = c - max v 0 + max (v - c) 0 := by have := m.1; clear * - this; grind
    rw [e, P.V.m_zero, inf_top_eq] at this
    linear_combination η * this + tri_le (t - (1 - (s + η))) (t - (1 - s)) + le_tri (t - (1 - (s + η)) - c) (t - (1 - s) - c) + sq_nonneg η / 2

theorem abs_rk_inf {a b} (u : |rk a - s| ≤ η ^ 2) (v : |rk b - t| ≤ η ^ 2) (m : s ∈ Icc 0 1) : |rk (P.l a ⊓ P.r b) - s * t| ≤ 3 * η := by
  rw [rk_inf, show rk a * rk b - s * t = (rk a - s) * rk b + s * (rk b - t) by ring]
  grw [abs_add_le, abs_mul, abs_mul, u, v, abs_of_nonneg m.1, abs_of_nonneg (rk_nonneg b), P.V.rk_le, m.2, Leg.sq_le]; linarith

variable {P}

theorem Fits.of_dist (f : P.Fits e G c t) (d : e + dist G G' ≤ e') : P.Fits e' G' c t := by
  have := dist_comm G G' ▸ excess_le_dist₂ G' G
  exact ⟨by linarith [f.low, rk_le_rk_add_excess (G ⊓ P.R t) (G' ⊓ P.R t), excess_inf_right_le G G' (P.R t), excess_le_dist₂ G G'],
    by linarith [f.x, excess_triangle₄ G' G (P.X t)], by linarith [f.m, excess_triangle₄ G' G (P.M t)]⟩

theorem Fits.mono (f : P.Fits e G c t) (l : e ≤ e') : P.Fits e' G c t := f.of_dist (by simpa)

theorem fits_of_grid {G : ℝ → γ} (p : 0 < k) (g : Antitone G) (f : ∀ c ∈ grid k, ∀ t ∈ grid k, P.Fits e (G c) c t) (u : c ∈ Icc 0 1)
    (v : t ∈ Icc 0 1) : P.Fits (e + 2 * h) (G c) c t := by
  obtain ⟨c₀, m₀, a₀, b₀⟩ := exists_grid_le p u; obtain ⟨c₁, m₁, a₁, b₁⟩ := exists_le_grid p u
  obtain ⟨t₀, n₀, d₀, e₀⟩ := exists_grid_le p v; obtain ⟨t₁, n₁, d₁, e₁⟩ := exists_le_grid p v
  have x : tri (t - c) ≤ tri (t₀ - c₁) + 2 * h := tri_le_add (by linarith [u.1, v.2]) (by simp) (by linarith)
  have y : tri (t₁ - c₀) ≤ tri (t - c) + 2 * h := tri_le_add (by linarith [(grid_mem m₀).1, (grid_mem n₁).2]) (by simp) (by linarith)
  exact ⟨by linarith [(f _ m₁ _ n₀).low, rk_mono (inf_le_inf (g a₁) (P.mono_R d₀))],
    by linarith [(f _ m₀ _ n₁).x, excess_mono₃ (g a₀) (P.anti_X d₁)], by linarith [(f _ m₀ _ n₁).m, excess_mono₃ (g a₀) (P.anti_M d₁)]⟩

variable (P) in
structure IsStep (k : ℕ) (G : γ) (c : ℝ) : Prop where
  pos : 0 < k
  fine : 12 * (n : ℝ)⁻¹ ≤ (k : ℝ)⁻¹ ^ 2
  mem : c ∈ Icc 0 1
  fits {t : ℝ} : t ∈ Icc 0 1 → P.Fits ((k : ℝ)⁻¹ ^ 2) G c t

theorem split_inf (Y Z R X : γ) : exc (Y ⊓ Z) X - rk (Y ⊓ Z ⊓ R) ≤ exc Y X - rk (Y ⊓ R) + (exc Z X - rk (Z ⊓ R)) + rk (R ⊓ X) := by
  have a := rk_sup_add_inf (Y ⊓ R) (Z ⊓ R); have b := rk_sup_add_inf (Y ⊓ X) (Z ⊓ X); rw [← inf_inf_distrib_right] at a b
  have c : rk (Y ⊓ R ⊔ Z ⊓ R) + rk (Y ⊓ X ⊔ Z ⊓ X) ≤ rk (Y ⊔ Z) + rk (R ⊓ X) := by
    rw [← rk_sup_add_inf]; exact add_le_add (rk_mono (by order)) (rk_mono (by order))
  simp only [excess_eq_rank_sub_rank_inf₂]; linarith [rk_sup_add_inf Y Z]

variable (P) in
structure IsHalf (k : ℕ) (G : γ) (c : ℝ) : Prop where
  pos : 0 < k
  fine : 12 * (n : ℝ)⁻¹ ≤ (k : ℝ)⁻¹ ^ 2
  mem : c ∈ Icc 0 1
  low {t : ℝ} : t ∈ Icc 0 1 → tri (t - c) - (k : ℝ)⁻¹ ^ 2 ≤ rk (G ⊓ P.R t)
  x {t : ℝ} : t ∈ Icc 0 1 → exc G (P.X t) ≤ tri (t - c) + (k : ℝ)⁻¹ ^ 2
  excess_M : exc G (P.M c) ≤ (k : ℝ)⁻¹ ^ 2

namespace IsHalf
variable (g : P.IsHalf k G c)
include g

theorem tri_sub_tri_le_rk_band (u : t ∈ Icc 0 1) (v : a ∈ Icc 0 1) : tri (t - c) - tri (a - c) - 2 * h ^ 2 ≤ rk (G ⊓ P.R t ⊓ P.X a) := by
  linarith [excess_eq_rank_sub_rank_inf₂ (G ⊓ P.R t) (P.X a), excess_mono₃ (inf_le_left : G ⊓ P.R t ≤ _) (le_refl (P.X a)), g.low u, g.x v]

theorem dist_bands (l : j ≤ k) : dist (G ⊓ P.R (j * h)) (P.bands k j c) ≤ 14 * h := by
  have : tri (j * h - c) - 4 * h * (j * h) ≤ rk (G ⊓ P.bands k j c) := by
    induction j with | zero => simp [tri_of_nonpos (neg_nonpos.2 g.mem.1)] | succ j ih
    have m := Plane.mem l; have m' := Plane.mem (Nat.le_of_succ_le l); have b := P.bands_le (k := k) (j := j) (c := c)
    rw [Nat.cast_succ, add_one_mul] at m ⊢; rw [bands_succ]; generalize j * h = s at *
    let B := G ⊓ P.R (s + h) ⊓ P.X s
    have : rk (B ⊓ P.M c) + rk (G ⊓ P.bands k j c) ≤ rk (G ⊓ (P.R (s + h) ⊓ P.X s ⊓ P.M c ⊔ P.bands k j c)) + rk (P.R s ⊓ P.X s) := by
      rw [← rk_sup_add_inf]; unfold B; exact add_le_add (rk_mono (by order)) (rk_mono (by order))
    linarith [ih (by omega), g.tri_sub_tri_le_rk_band m m', excess_eq_rank_sub_rank_inf₂ B (P.M c), excess_mono₃ (inf_le_left.trans inf_le_left : B ≤ G) (le_refl (P.M c)),
      g.excess_M, P.rk_R_X m'.2, g.fine]
  have m := Plane.mem l; have r := mul_le_of_le_one_right (by simp : 0 ≤ 4 * h) m.2
  rw [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 P.bands_le]
  linarith [P.rk_bands_le g.fine l c, excess_eq_rank_sub_rank_inf₂ (G ⊓ P.R (j * h)) (P.X (j * h)), excess_mono₃ (inf_le_left : G ⊓ P.R (j * h) ≤ _) (le_refl (P.X (j * h))),
    g.x m, rk_mono (inf_le_inf_right (P.X (j * h)) (inf_le_right : G ⊓ P.R (j * h) ≤ _)), P.rk_R_X m.2, g.fine, Leg.sq_le (n := k)]

theorem dist_all : dist (G ⊓ P.R 1) (P.bands k k c) ≤ 14 * h := by simpa [g.pos.ne'] using g.dist_bands le_rfl

end IsHalf

namespace IsStep
variable (g : P.IsStep k G c)
include g

theorem flip : P.flip.IsStep k G c := ⟨g.1, g.2, g.3, fun m => let ⟨a, b, c⟩ := g.fits m; ⟨by rwa [flip_R], by rwa [flip_X], by rwa [flip_M]⟩⟩
theorem swap : P.swap.IsStep k G c := ⟨g.1, g.2, g.3, fun m => let ⟨a, b, c⟩ := g.fits m; ⟨a, c, b⟩⟩
theorem excess_M : exc G (P.M c) ≤ h ^ 2 := by simpa using (g.fits g.mem).m

theorem half : P.IsHalf k G c := ⟨g.1, g.2, g.3, fun m => (g.fits m).low, fun m => (g.fits m).x, g.excess_M⟩

theorem fits_bands (m : t ∈ Icc 0 1) : P.Fits (15 * h) (P.bands k k c) c t := by
  obtain ⟨a, b, d⟩ := g.fits m
  exact Fits.of_dist (G := G ⊓ P.R 1) (e := h ^ 2) ⟨by rwa [inf_assoc, inf_eq_right.2 (P.mono_R m.2)], (excess_mono₃ inf_le_left le_rfl).trans b,
    (excess_mono₃ inf_le_left le_rfl).trans d⟩ (by linarith [g.half.dist_all, Leg.sq_le (n := k)])

theorem rk_low : rk (G ⊓ P.r (P.V.A c) ⊓ P.R 1) ≤ 17 * h := by
  have f := g.fine; have q := Leg.sq_le (n := k); have q' := Leg.sq_le (n := n); have p : 0 ≤ η := by simp
  have one : |rk (⊤ : α) - 1| ≤ η ^ 2 := by simpa using P.U.rk_A le_rfl
  have size {c} (m : c ∈ Icc 0 1) : rk (P.r (P.V.A c)) - c ≤ 3 * η := by
    simpa using (abs_le.1 (P.abs_rk_inf one (P.V.scale_A.near c m) (by simp))).2
  have near : exc (P.M c ⊓ P.r (P.V.A c)) (P.l (P.U.m h)) ≤ 4 * h ^ 2 := by
    obtain ⟨u, m, a, b⟩ := exists_le_grid (t := h) P.pos ⟨by simp, k.cast_inv_le_one⟩
    have l := P.flip.inf_l_le (Y := P.M c) (a := P.V.m (c - u)) (b := P.U.m h)
      ((stair_le m).trans (sup_le (le_sup_of_le_right (P.l_mono (P.U.anti_m a))) le_sup_left)) (P.V.A c)
    have x := (abs_le.1 (P.V.near g.mem.2 0 (c - u))).2; have y := (abs_le.1 (P.U.rk_m (c := h) k.cast_inv_le_one)).1
    have z : max (c - max 0 0 - max (c - u) 0) 0 ≤ u := by have := (grid_mem m).1; clear * - this; grind
    rw [P.V.x_zero, inf_top_eq] at x; rw [max_eq_left (by simp)] at y; dsimp only at l; grw [l]; rw [exc, sup_right_idem, sup_comm, rk_sup, rk_l]
    linarith [mul_le_mul (show rk (⊤ : α) - rk (P.U.m h) ≤ 2 * h by linarith [abs_le.1 one])
      (show rk (P.V.A c ⊓ P.V.m (c - u)) ≤ 2 * h by linarith) (by simp) (by simp)]
  refine (grid_le g.pos (fun s => rk (G ⊓ P.r (P.V.A c) ⊓ P.R s)) 16 fun s m m' => ?_).trans ?_; swap
  · linarith [rk_mono (inf_le_right : G ⊓ P.r (P.V.A c) ⊓ P.R 0 ≤ _), P.rk_R_le zero_le_one, tri_zero]
  replace m := grid_mem m; have l : P.R s ≤ P.R (s + h) := P.mono_R (by simp)
  have a := P.le_rk_inf_X m.2 g.mem; have b := P.le_rk_low m.2 g.mem.1 fun _ _ => P.le_R ..; have d := size g.mem
  generalize P.r (P.V.A c) = N at *
  have u := split_inf G N (P.R s) (P.X s); have v := split_inf (G ⊓ N) (P.R (s + h)) (P.R s) (P.X s)
  rw [excess_eq_rank_sub_rank_inf₂ N, inf_comm N (P.R s)] at u; rw [excess_eq_rank_sub_rank_inf₂, inf_assoc _ _ (P.R s), inf_eq_right.2 l] at v
  have w : exc (P.R (s + h)) (P.X s) ≤ rk (P.r (P.V.A 1)) - rk (P.X s) := by simpa [exc] using rk_mono le_top
  have x : 1 - tri s - 12 * η ≤ rk (P.X s) := P.swap.sub_tri_le_rk m fun _ _ => P.le_X ..
  have y := P.flip.rk_band_inf_le (grid_mem m').2 h; simp only [flip_R, flip_X, flip_M, add_sub_cancel_right] at y
  have z := excess_triangle₄ (G ⊓ N) (P.M c ⊓ N) (P.l (P.U.m h))
  have e : exc (G ⊓ N ⊓ P.R (s + h) ⊓ P.X s) (P.l (P.U.m h)) ≤ exc (G ⊓ N) _ := excess_mono₃ (inf_le_left.trans inf_le_left) le_rfl
  have e' := (rk_mono (a := G ⊓ N ⊓ P.R (s + h) ⊓ P.X s ⊓ P.l (P.U.m h)) (inf_le_inf (inf_le_inf_right _ inf_le_right) le_sup_right)).trans y
  rw [excess_eq_rank_sub_rank_inf₂] at e; linarith [excess_inf_right_le G (P.M c) N, g.excess_M, (g.fits m).low, (g.fits m).x, P.rk_R_X m.2, P.le_rk_R m.2, size (c := 1) (by simp)]

theorem rk_inf_le (l : t + c ≤ 1) {y} (u : y ≤ P.U.A t) : rk (P.l y ⊓ P.r (P.V.A c) ⊓ G) ≤ 17 * h := by
  have a := (P.le_R t (t + c)).trans (P.mono_R l); have := P.l_mono u; rw [add_sub_cancel_left] at a
  exact (rk_mono (by order)).trans g.rk_low

theorem dist_step_aux (l : t + c ≤ 1) (p : 0 ≤ a) :
    dist (P.l (P.U.A t ⊓ P.U.x a) ⊓ P.r (P.V.A c) ⊔ G) (if a ≤ t then P.R (t + c) ⊓ P.X a ⊔ G else G) ≤ c ^ 2 + 23 * h := by
  have f := g.fine; have q := Leg.sq_le (n := k); obtain ⟨c0, c1⟩ := g.mem; have t1 : t ≤ 1 := by linarith
  have r := abs_le.1 (P.abs_rk_inf (P.U.rk_A_x t1 p) (P.V.scale_A.near c g.mem) ⟨le_max_right .., max_le (by linarith) zero_le_one⟩)
  have e : 0 ≤ η := by simp
  split_ifs with u; swap
  · rw [max_eq_right (by linarith)] at r; rw [dist_comm, dist_of_le le_sup_right]; grw [rk_sup_le]; linarith [sq_nonneg c]
  have b := g.half.tri_sub_tri_le_rk_band ⟨by linarith, l⟩ ⟨p, u.trans t1⟩; rw [add_sub_cancel_right, inf_assoc, inf_comm] at b
  have d : rk (P.R (t + c) ⊓ P.X a) + rk (P.R a) ≤ rk (P.R (t + c)) + rk (P.R a ⊓ P.X a) := by
    rw [← rk_sup_add_inf]; exact add_le_add (rk_mono (sup_le inf_le_left (P.mono_R (by linarith)))) (rk_mono (by order))
  have v := tri_le a (a - c); rw [max_eq_left (by linarith)] at r v; rw [dist_of_le]
  · linarith [rk_sup_add_inf (P.R (t + c) ⊓ P.X a) G, rk_sup_add_inf (P.l (P.U.A t ⊓ P.U.x a) ⊓ P.r (P.V.A c)) G,
      g.rk_inf_le l (inf_le_left (b := P.U.x a)), P.rk_R_le l, P.le_rk_R (u.trans t1), P.rk_R_X (u.trans t1), tri_of_nonneg (p.trans u),
      tri_of_nonneg (add_nonneg (p.trans u) c0)]
  · have x := P.le_R t (t + c); have y := P.le_X a a; simp only [add_sub_cancel_left, sub_self, Leg.x_zero, map_top, inf_top_eq] at x y
    rw [map_inf]; clear * - x y; order

theorem dist_step (l : t + c ≤ 1) (a) :
    dist (P.l (P.U.A t ⊓ P.U.x a) ⊓ P.r (P.V.A c) ⊔ G) (P.l (P.U.A c) ⊓ P.r (P.V.A t ⊓ P.V.x a) ⊔ G) ≤ 2 * c ^ 2 + 46 * h := by
  wlog p : 0 ≤ a generalizing a
  · rw [top_unique (P.U.x_zero.ge.trans (P.U.anti_x (le_of_not_ge p))), top_unique (P.V.x_zero.ge.trans (P.V.anti_x (le_of_not_ge p)))]
    simpa using this 0 le_rfl
  have v := g.flip.dist_step_aux l p; simp only [flip_R, flip_X, inf_comm (P.r _)] at v
  exact (dist_triangle_right ..).trans ((add_le_add (g.dist_step_aux l p) v).trans (by linarith))

end IsStep

structure Onto (P' : Plane n α β' γ') (P : Plane n α β γ) (f : SupBotHom γ' γ) (ρ : ℝ) : Prop where
  nonneg : 0 ≤ ρ
  exc_le (Y Z) : exc (f Y) (f Z) ≤ ρ * exc Y Z
  l (t : ℝ) : f (P'.l (P'.U.A t)) ≤ P.l (P.U.A t) ∧ f (P'.l (P'.U.x t)) ≤ P.l (P.U.x t) ∧ f (P'.l (P'.U.m t)) ≤ P.l (P.U.m t)
  r (t : ℝ) : f (P'.r (P'.V.A t)) ≤ P.r (P.V.A t) ∧ f (P'.r (P'.V.x t)) ≤ P.r (P.V.x t) ∧ f (P'.r (P'.V.m t)) ≤ P.r (P.V.m t)
  onto (s : ℝ) {t : ℝ} : t ∈ Icc 0 1 → P.l (P.U.A s) ⊓ P.r (P.V.A t) ≤ f (P'.l (P'.U.A s) ⊓ P'.r (P'.V.A t))

theorem Onto.fits {P' : Plane n α β' γ'} {f ρ G} (o : Onto P' P f ρ) (g : P'.IsStep k G c) (m : t ∈ grid k) :
    P.Fits ((4 + 20 * ρ) * h) (f G) c t := by
  have mo : Monotone f := OrderHomClass.mono f; have u := g.fine; have q := Leg.sq_le (n := k); have p : 0 ≤ h := by simp
  have st {y' z' y z} (a : ∀ t, f (y' t) ≤ y t) (b : ∀ t, f (z' t) ≤ z t) (t) : f (stair n y' z' t) ≤ stair n y z t :=
    Finset.le_inf fun s m => (mo (Finset.inf_le m)).trans (by grw [mo.map_inf_le, map_sup, map_sup, a, b, a, b])
  have R (t) : f (P'.R t) ≤ P.R t := st (fun t => (o.l t).1) (fun t => (o.r t).1) t
  have X (t) : f (P'.X t) ≤ P.X t := st (fun t => (o.l t).2.1) (fun t => (o.r t).2.1) t
  have M (t) : f (P'.M t) ≤ P.M t := st (fun t => (o.l t).2.2) (fun t => (o.r t).2.2) t
  obtain ⟨j, l, e⟩ := mem_grid.1 m; replace m := grid_mem m; obtain ⟨a, b, d⟩ := g.fits m
  have key {Z' Z} (b : exc G Z' ≤ tri (t - c) + h ^ 2) (r : rk (P'.R t ⊓ Z') ≤ 12 * η) (z : f Z' ≤ Z) :
      exc (f G) Z ≤ tri (t - c) + (4 + 20 * ρ) * h := by
    have x : exc G (G ⊓ P'.R t ⊔ Z') ≤ 3 * h := by
      rw [exc, ← sup_assoc, sup_inf_self]; rw [exc] at b
      linarith [rk_sup_add_inf (G ⊓ P'.R t) Z', rk_mono (inf_le_inf_right Z' (inf_le_right : G ⊓ P'.R t ≤ _))]
    have y : exc G (P'.bands k j c ⊔ Z') ≤ 20 * h := by
      grw [excess_triangle₄ _ (G ⊓ P'.R t ⊔ Z'), x, excess_sup_right_le, excess_le_dist₂, ← e, g.half.dist_bands l]; linarith
    have w : f (P'.bands k j c) ≤ P.bands k j c := (map_finset_sup ..).trans_le <| Finset.sup_mono_fun fun _ _ => by
      grw [Function.comp, mo.map_inf_le, mo.map_inf_le, R, X, M]
    grw [excess_triangle₄ _ (f (P'.bands k j c ⊔ Z')), o.exc_le, mul_le_mul_of_nonneg_left y o.nonneg, map_sup, excess_sup_le₂, excess_eq_zero₂.2 z, excess_le_rk₂, w,
      P.rk_bands_le u l, e]
    linarith
  refine ⟨?_, key b (P'.rk_R_X m.2) (X t), key d (P'.swap.rk_R_X m.2) (M t)⟩
  let N := P'.R t ⊓ P'.r (P'.V.A c)
  have x : exc (P'.R t) (G ⊓ P'.R t ⊔ N) ≤ 20 * h := by
    rw [excess_of_ge₂ (sup_le inf_le_right inf_le_left)]
    linarith [rk_sup_add_inf (G ⊓ P'.R t) N, (rk_mono (a := G ⊓ P'.R t ⊓ N) (by have := P'.mono_R m.2; unfold N; clear * - this; order)).trans g.rk_low,
      P'.rk_R_le m.2, P'.le_rk_low m.2 g.mem.1 fun _ _ => P'.le_R ..]
  have y := P.tri_le_rk (Y := f (P'.R t)) m.2 fun s k => (o.onto s ⟨sub_nonneg.2 k.2, by linarith [k.1, m.2]⟩).trans (mo (P'.le_R ..))
  grw [rk_le_rk_add_excess _ (f (G ⊓ P'.R t ⊔ N)), o.exc_le, mul_le_mul_of_nonneg_left x o.nonneg, map_sup, rk_sup_le] at y
  have z : f N ≤ P.R t ⊓ P.r (P.V.A c) := (mo.map_inf_le ..).trans (inf_le_inf (R t) (o.r c).1)
  linarith [rk_mono z, P.rk_R_inf_le m.2 g.mem.1, rk_mono ((mo.map_inf_le G _).trans (inf_le_inf_left _ (R t)))]

end GaussianFoundations.Moduli.Tripod.Plane
