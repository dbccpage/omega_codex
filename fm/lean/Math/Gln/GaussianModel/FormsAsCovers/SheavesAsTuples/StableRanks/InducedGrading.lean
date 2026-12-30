import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRanks.MengerRankBound
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.GradingAction

noncomputable section

namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)
open Stable

variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {M : Mod k} {j : SitedFieldEmbedding k L} {P : L.Sub Unit} {ε : ℝ}

namespace Grading
variable {A : Set (Op L)} (G : Grading A P) {u γ : Op L} {n : ℕ}

theorem cost_norm_gr_eq_of_mem (m : u ∈ A) : ‖G.gr u‖ = cost u G.step G.n := G.norm_gr m

theorem rk_mul_pow_le (g : ∀ l, Keeps γ (G.step l)) (m : u ∈ A) (l : G.n ≤ n) : rk (img ((γ * u) ^ n) P) ≤ ‖G.gr u‖ := by
  simpa [G.cost_norm_gr_eq_of_mem m, G.step_of_le] using exc_img_pow_le g (G.keeps_step m) l

theorem rk_pow_le (m : u ∈ A) (l : G.n ≤ n) : rk (img (u ^ n) P) ≤ ‖G.gr u‖ := by simpa using G.rk_mul_pow_le (fun _ => .one) m l

def moved (g : Laurent.Sym) {B : Set (Op L)} {Q : L.Sub Unit} (e : perm g P = Q) (h : ∀ l, ∀ b ∈ B, Keeps b (perm g (G.step l))) : Grading B Q where
  n := G.n
  e i := g • G.e i
  orth := G.orth.map (MulSemiringAction.toRingHom _ _ g)
  zero l := by simp [G.zero l]
  range_eq := by rw [← Finset.smul_sum, Op.range_smul, G.range_eq, e]
  keeps l := by rw [← Finset.smul_sum, Op.range_smul]; exact h l

omit [Complete L] [Products L] in
theorem step_moved {g B Q} (e : perm g P = Q) (h l) : (G.moved g (B := B) e h).step l = perm g (G.step l) := by simp [step, moved, ← Finset.smul_sum]

omit [Complete L] [Products L] in
theorem gr_moved {g B Q} (e : perm g P = Q) (h) : (G.moved g (B := B) e h).gr (g • u) = g • G.gr u := by simp [gr, moved, Finset.smul_sum]

end Grading

theorem Mod.rank_le (G : Grading (up j '' M.ring) P) (f : Op k) : M.rank j P f ≤ ‖G.gr (up j f)‖ :=
  ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ G

namespace Stable

structure Ladder (M : Mod k) (D : ℕ → k.Sub Unit) (n : ℕ) : Prop where
  mono : Monotone D
  zero : D 0 = ⊥
  last (l) : n ≤ l → D l = ⊤
  good (l) : Good M (D l)

def Sharp (M : Mod k) (D : ℕ → k.Sub Unit) (n : ℕ) (f : Op k) (ε : ℝ) : Prop := ∀ N : ℕ, ∃ γ ∈ M.ring, cost f D n ≤ ‖(γ * f) ^ N‖ + ε

theorem exists_ladder {F : Finset (Op k)} (m : ∀ f ∈ F, f ∈ M.ring) (pos : 0 < ε) : ∃ D n, Ladder M D n ∧ ∀ f ∈ F, Sharp M D n f ε := by
  obtain ⟨c, h, b⟩ := exists_chain m pos
  obtain ⟨D, n, mono, z, t, g, l⟩ := h.exists_fun
  exact ⟨D, n, ⟨mono, z, t, g⟩, fun f k N => (b f k N).imp fun _ => .imp_right (l f (m f k)).trans⟩

namespace Ladder
variable {D : ℕ → k.Sub Unit} {n : ℕ} {f γ : Op k} (d : Ladder M D n) (h : M.IsSub j P)
include d h

theorem exists_induced : ∃ G : Grading (up j '' M.ring) P, G.n = n ∧ G.step = fun l => P ⊓ j (D l) :=
  exists_grading (fun _ _ l => inf_le_inf_left _ (j.mono (d.mono l))) (by simp [d.zero]) (fun l b => by simp [d.last l b])
    fun l => Set.forall_mem_image.2 fun a m => (h.keeps m).inf (((d.good l).2 a m).up j)

theorem cost_induced_grading_le_rank_image_add (m : f ∈ M.ring) (g : γ ∈ M.ring) {N : ℕ} (b : cost f D n ≤ ‖(γ * f) ^ (N + n)‖ + ε) :
    cost (up j f) (fun l => P ⊓ j (D l)) n ≤ rk (img (up j ((γ * f) ^ N)) P) + ε := by
  have cut := cost_chainFunctional_inf_add_sup_le (h.keeps m) (fun l => j (D l)) n
  rw [show cost (up j f) (fun l => j (D l)) n = cost f D n by simp [cost, img_up]] at cut
  have keeps {a} (m : a ∈ M.ring) l := (h.keeps m).sup (((d.good l).2 a m).up j)
  have quot := exc_img_pow_le (keeps g) (keeps m n) le_rfl
  simp only [d.last n le_rfl, d.zero, Lax.map_top, Lax.map_bot, sup_top_eq, sup_bot_eq, img_top] at quot
  rw [← (up j).rank_map, map_pow, map_mul, pow_add, ← Op.rk_range, ← img_range] at b
  rw [map_pow, map_mul]; generalize up j γ * up j f = u at *
  linarith [exc_img_img_le (u ^ N) (u ^ n).range P, rk_le_rk_add_excess (img (u ^ N) (u ^ n).range) (img (u ^ N) P)]

theorem rank_le (m : f ∈ M.ring) : M.rank j P f ≤ cost (up j f) (fun l => P ⊓ j (D l)) n := by
  obtain ⟨G, rfl, e⟩ := d.exists_induced h
  rw [← e, ← G.cost_norm_gr_eq_of_mem ⟨f, m, rfl⟩]; exact Mod.rank_le ..

theorem le_rank (m : f ∈ M.ring) (s : Sharp M D n f ε) : cost (up j f) (fun l => P ⊓ j (D l)) n ≤ M.rank j P f + ε := by
  have := (d.exists_induced h).nonempty
  refine sub_le_iff_le_add.1 (le_ciInf fun G => ?_)
  obtain ⟨γ, g, b⟩ := s (G.n + n)
  have := d.cost_induced_grading_le_rank_image_add h m g b
  rw [map_pow, map_mul] at this; linarith [G.rk_mul_pow_le (fun _ => G.keeps_step ⟨γ, g, rfl⟩) ⟨f, m, rfl⟩ le_rfl]

end Ladder
end Stable
end FormsAsCovers.Tuples
