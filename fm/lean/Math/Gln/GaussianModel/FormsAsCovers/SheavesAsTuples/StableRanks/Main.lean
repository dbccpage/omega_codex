import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRanks.InducedGrading

noncomputable section

namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)
open Stable

variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {M : Mod k} {j : SitedFieldEmbedding k L} {P : L.Sub Unit} {ε : ℝ}

theorem Mod.exists_regular {f : Op k} (m : f ∈ M.ring) (pos : 0 < ε) : ∃ γ ∈ M.ring, defect (γ * f) ≤ ε ∧
    ∀ {L : Lin} [Tensor L] [Complete L] [Products L] {j : SitedFieldEmbedding k L} {P}, M.IsSub j P → |M.rank j P f - rk (img (up j (γ * f)) P)| ≤ ε := by
  obtain ⟨D, n, d, s⟩ := exists_ladder (M := M) (F := {f}) (by simpa) pos
  have s := s f (by simp)
  obtain ⟨γ, g, b⟩ := s (n + 1 + (n + 1))
  have e : (γ * f) ^ n * γ * f = (γ * f) ^ (n + 1) := by rw [pow_succ, mul_assoc]
  refine ⟨(γ * f) ^ n * γ, mul_mem (pow_mem (mul_mem g m) _) g, ?_, fun {L} _ _ _ j P h => ?_⟩
  · have := exc_img_pow_le (fun l => (d.good l).2 γ g) ((d.good n).2 f m) n.le_succ
    simp only [d.last n le_rfl, d.zero, excess_bot₂, img_top, Op.rk_range] at this
    rw [e, defect, ← pow_add]; linarith
  have lo := d.cost_induced_grading_le_rank_image_add h m g (N := n + 1) (ε := ε) (b.trans (by rw [← add_assoc, pow_succ]; gcongr 1; exact rank_mul_le_left ..))
  obtain ⟨G, rfl, st⟩ := d.exists_induced h
  have hi := G.rk_mul_pow_le (fun _ => G.keeps_step ⟨γ, g, rfl⟩) ⟨f, m, rfl⟩ G.n.le_succ
  rw [G.cost_norm_gr_eq_of_mem ⟨f, m, rfl⟩, st, ← map_mul, ← map_pow] at hi
  rw [e, abs_le]; constructor <;> linarith [d.rank_le h m, d.le_rank h m s]

theorem Mod.IsSub.exists_fine (h : M.IsSub j P) {F : Finset (Op k)} (m : ∀ f ∈ F, f ∈ M.ring) (pos : 0 < ε) {T : Set Site} (c : T.Countable) :
    ∃ G : Grading (up j '' M.ring) P, (∀ i, Lies (M.sites ∪ Tᶜ) (G.e i)) ∧ (∀ l, ∃ D, Definable M.ring D ∧ On M.sites D ∧ G.step l = P ⊓ j D) ∧
      ∀ f ∈ F, |‖G.gr (up j f)‖ - M.rank j P f| ≤ ε := by
  obtain ⟨D, n, d, s⟩ := exists_ladder m pos
  obtain ⟨G, rfl, st⟩ := d.exists_induced h
  obtain ⟨g, fix, o⟩ := exists_copy M.countable c G.e
  have e {X : L.Sub Unit} : On M.sites X → perm g X = X := fun ⟨_, l, _, h⟩ => h g fun s m => fix s (l m)
  have e' l : perm g (G.step l) = G.step l := by
    rw [st]; exact e (Class.inf _ h.lies (by simpa using (d.good l).lies))
  let G' : Grading (up j '' M.ring) P := G.moved g (e h.lies) fun l => by rw [e']; exact G.keeps l
  have st : G'.step = fun l => P ⊓ j (D l) := st ▸ funext fun l => (G.step_moved ..).trans (e' l)
  refine ⟨G', o.apply, fun l => ⟨D l, (d.good l).1, (d.good l).lies, congrFun st l⟩, fun f k => ?_⟩
  rw [G'.cost_norm_gr_eq_of_mem ⟨f, m f k, rfl⟩, st, abs_le, show G'.n = G.n from rfl]
  constructor <;> linarith [d.rank_le h (m f k), d.le_rank h (m f k) (s f k)]

end FormsAsCovers.Tuples
