import Gln.GaussianModel.AllRanks.Units.Product
import Gln.GaussianModel.AllRanks.Heights.Discrepancy
import Gln.GaussianModel.AllRanks.Heights.ScalarMatrices
namespace FormsAsCovers.Blur.Thin
open Grand GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω Ω' L : Lin} {ι κ : Type} [Finite ι] [Fintype κ] {R R' : κ → Ω.Sub (Unit ⊕ Unit)} {Q : Class Ω} {Λ s δ : ℝ}

variable (κ) in
noncomputable def rowMat : Mat (κ × (Unit ⊕ Unit)) ((κ × Unit) ⊕ Unit) := .pair (.pi fun _ => .fst) (Mat.snd.comp (.sumFst κ))

noncomputable def row (R : κ → Ω.Sub (Unit ⊕ Unit)) : Ω.Sub ((κ × Unit) ⊕ Unit) := (pi R).map (rowMat κ)

theorem row_mem (h : ∀ j, Q (R j)) : Q (row R) := Q.map (Q.pi h)

theorem mem_row {x} : x ∈ row R ↔ ∃ y : κ → Ω.M, (∀ j, Sum.elim (fun _ => x (.inl (j, ()))) (fun _ => y j) ∈ R j) ∧ ∑ j, y j = x (.inr ()) := by
  constructor
  · rintro ⟨z, h, rfl⟩
    refine ⟨fun j => z (j, .inr ()), fun j => ?_, by simp [rowMat]⟩
    convert mem_pi.1 h j using 1; ext (_ | _) <;> simp [rowMat]
  · rintro ⟨y, h, e⟩
    exact mem_map.2 ⟨fun p => Sum.elim (fun _ => x (.inl (p.1, ()))) (fun _ => y p.1) p.2, mem_pi.2 h, by ext (_ | _) <;> simp [rowMat, e]⟩

theorem row_fst (R : κ → Ω.Sub (Unit ⊕ Unit)) : (row R).map .fst = pi fun j => (R j).map .fst := by
  rw [row, Lin.Sub.map_map, pi_map]; congr 1; ext; simp [rowMat]

theorem row_graph (f : κ → Ω.Map Unit Unit) : (row fun j => (f j).graph) = (Lin.Map.cotuple f).graph := by
  ext x
  simp only [mem_row, Lin.Map.mem_graph, Lin.Map.cotuple_apply, funext_iff, Sum.elim_inl, Sum.elim_inr, Unique.forall_iff]
  exact ⟨fun ⟨y, h, e⟩ => (Finset.sum_congr rfl fun j _ => h j).trans e, fun e => ⟨_, fun _ => rfl, e⟩⟩

theorem map_row (φ : PHom Q Ω') (h : ∀ j, Q (R j)) : φ (row R) = row fun j => φ (R j) := by rw [row, φ.map_map _ (Q.pi h), φ.map_pi h, row]

open Classical in
noncomputable def entry (j : κ) : Mat (Unit ⊕ Unit) ((κ × Unit) ⊕ Unit) := .prod (.tuple fun i => if i = j then 1 else 0) 1

theorem le_row (R : κ → Ω.Sub (Unit ⊕ Unit)) (j) : R j ≤ (row R).comap (entry j) := fun x h => by
  classical
  refine mem_comap.2 (mem_row.2 ⟨Pi.single j (x (.inr ())), fun i => ?_, by simp [entry]⟩)
  obtain rfl | n := eq_or_ne i j
  · convert h using 1; ext (_ | _) <;> simp [entry]
  · convert zero_mem (R i) using 1; ext (_ | _) <;> simp [entry, n]

omit [Fintype κ] in
theorem ker_le_entry [Finite κ] (j : κ) : (ker .fst : Ω.Sub _) ≤ (ker .fst).map (entry j) := fun x h =>
  mem_map.2 ⟨Sum.elim 0 fun _ => x (.inr ()), by simp [funext_iff], by
    have e p : x (.inl p) = 0 := by simpa using congrFun (mem_bot.1 (mem_comap.1 h)) p
    ext (_ | _) <;> simp [entry, e]⟩

section
variable [Ranked Ω] [Ranked Ω']

theorem dist_row (R R' : κ → Ω.Sub (Unit ⊕ Unit)) : dist (row R) (row R') ≤ ∑ j, dist (R j) (R' j) := (dist_map_le ..).trans (dist_pi ..).le

theorem rk_row (R : κ → Ω.Sub (Unit ⊕ Unit)) : rk (row R) ≤ ∑ j, rk (R j) := (rk_map_le ..).trans (rk_pi _).le

theorem dist_spec_row (φ : PSpec Q Ω') {f : κ → Ω.Map Unit Unit} (h : ∀ j, Q (f j).graph) (g : κ → Ω'.Map Unit Unit) :
    dist (row fun j => (g j).graph) (φ (row fun j => (f j).graph)) ≤ 2 * ∑ j, dist (g j).graph (φ (f j).graph) := by
  have l : (row fun j => φ (f j).graph) ≤ φ (row fun j => (f j).graph) := by rw [row, ← φ.map_pi h]; exact φ.map_le _ (Q.pi h)
  have := ((excess_mono₃ le_rfl l).trans (excess_le_dist₂ ..)).trans (dist_row (fun j => (g j).graph) _)
  have r : rk (φ (row fun j => (f j).graph)) = rk (row fun j => (g j).graph) := by rw [φ.rk_eq (row_mem h)]; simp [row_graph]
  rw [dist_eq_two_mul_excess]; linarith

end

variable [World L]

theorem sum_tiltHt_le (p : 0 ≤ Λ) (X : κ → L.Sub ι) : ∑ j, tiltHt Λ (X j) ≤ tiltHt Λ (pi X) := by
  classical
  suffices ∀ (s : Finset κ) (X : κ → L.Sub ι), ∑ j ∈ s, tiltHt Λ (X j) ≤ tiltHt Λ (pi X) from this _ _
  intro s
  induction s using Finset.induction with
  | empty => exact fun X => tiltHt_nonneg p _
  | insert j s n ih =>
    refine fun X => le_tiltHt fun B b => ?_
    obtain ⟨t, ε, k, m⟩ := HasSize.exact (X := pi X) ⟨B, b, le_rfl, le_rfl⟩ (.pull (j, ·))
    have e : pi X ⊓ ker (.pull (j, ·)) = pi (Function.update X j ⊥) := by
      ext x
      rw [mem_inf, Lin.Sub.mem_pi, Lin.Sub.mem_pi, Function.forall_update_iff X fun a Y => (fun i => x (a, i)) ∈ Y]
      simp only [Lin.Sub.mem_comap, Mat.pull_app, mem_bot]
      exact ⟨fun h => ⟨h.2, fun a _ => h.1 a⟩, fun h => ⟨fun a => (eq_or_ne a j).elim (fun e => by simp [e, Lin.Sub.mem_bot.1 h.1]) (h.2 a), h.1⟩⟩
    rw [map_pull_pi] at m
    have := (ih _).trans ((e ▸ k).tiltHt_le p)
    rw [Finset.sum_congr rfl fun i h => by rw [Function.update_of_ne (ne_of_mem_of_not_mem h n)]] at this
    rw [Finset.sum_insert n]; linarith [m.tiltHt_le p]

theorem hasSize_row_comp {f g : κ → L.Map Unit Unit} {t ε : κ → ℝ} (h : HasSize (row fun j => (f j).graph) s δ) (k : ∀ j, HasSize (g j).graph (t j) (ε j)) :
    HasSize (row fun j => ((f j).comp (g j)).graph) (s + ∑ j, t j) (δ + ∑ j, ε j) := by
  rw [row_graph] at h ⊢
  rw [show (Lin.Map.cotuple fun j => (f j).comp (g j)) = (Lin.Map.cotuple f).comp (.pi g) by ext; simp]
  refine h.comp ?_
  convert (HasSize.pi k).reindex (.prodSumDistrib κ Unit Unit) using 1
  ext; simp [Lin.Map.mem_graph, funext_iff]

end FormsAsCovers.Blur.Thin
