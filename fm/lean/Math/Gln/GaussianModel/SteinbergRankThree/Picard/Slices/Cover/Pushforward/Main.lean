import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.Pushforward.Exactness

namespace SteinbergRankThree.Picard.Slices.Nets.Hom
open Finset

variable {κ ι S S' : Type} [DecidableEq κ] [CommRing S] {N : Nets κ S} [Fintype ι] [DecidableEq ι] [CommRing S'] {R : Pencils ι S'} {π : ι → κ}
  (φ : N.Hom R π) {D : κ → ℕ} {W : ι → ℕ}

def push (Y : Graded R.sec W) (l : D ∘ π ≤ W) : Graded N.sec D :=
  have t {b} (h : b ≤ D) : b ∘ π ≤ W := fun i => (h _).trans (l i)
  have u {a d b : κ → ℕ} (e : a + d = b) : a ∘ π + d ∘ π = b ∘ π := e ▸ rfl
  { L := Y.L
    top a := Y.top (a ∘ π)
    bot a := Y.bot (a ∘ π)
    bot_le _ := Y.bot_le _
    act a b s := Y.act (a ∘ π) (b ∘ π) (φ.map (b - a) s)
    act_top e h m := Y.act_top (u e) (t h) (by simpa [← e] using φ.map_mem m)
    act_bot e h m := Y.act_bot (u e) (t h) (by simpa [← e] using φ.map_mem m)
    act_one h x := by simpa [φ.map_one] using Y.act_one (t h) x
    act_add e h m k x := by subst e; simpa [φ.map_add m k] using Y.act_add (u rfl) (t h) (φ.map_mem m) (φ.map_mem k) x
    act_mul := by
      rintro a d _ e _ s s' x rfl rfl h m k o
      rw [show a + d + e - a = e + d by rw [add_assoc, add_tsub_cancel_left, add_comm], φ.map_mul m k]
      simpa using Y.act_mul (u rfl) (u rfl) (t h) (φ.map_mem m) (φ.map_mem k) o }

variable (Y : Graded R.sec W) (l : D ∘ π ≤ W)

theorem killsAt_push {a d s} : (φ.push Y l).KillsAt a d s ↔ Y.KillsAt (a ∘ π) (d ∘ π) (φ.map d s) := by
  simp only [Graded.KillsAt, push, add_tsub_cancel_left]; rfl

theorem defect_push (a d) {n} (s : Fin n → S) : (φ.push Y l).defect a d s = Y.defect (a ∘ π) (d ∘ π) fun c => φ.map d (s c) := by
  have : (φ.push Y l).koszul a d s = Y.koszul (a ∘ π) (d ∘ π) fun c => φ.map d (s c) := by
    refine congrArg GaussianFoundations.Lin.Map.matrix (funext₂ fun I J => sum_congr rfl fun c m => ite_congr rfl ?_ fun _ => rfl)
    rintro rfl
    have : a + #I • d - (a + #(I.erase c) • d) = d := by rw [← Graded.degree_erase m, add_tsub_cancel_left]
    simp only [push, this]; rfl
  rw [Graded.defect, this]; rfl

theorem map_prod {m : List ((κ → ℕ) × S)} (h : ∀ s ∈ m, s.2 ∈ N.sec s.1) : (m.map (·.2)).prod ∈ N.sec (m.map (·.1)).sum ∧
    (m.map (·.1)).sum ∘ π = (m.map (·.1 ∘ π)).sum ∧ φ.map (m.map (·.1)).sum (m.map (·.2)).prod = (m.map fun s => φ.map s.1 s.2).prod := by
  induction m with
  | nil => exact ⟨N.one_mem, rfl, φ.map_one⟩
  | cons s m i =>
    rw [List.forall_mem_cons] at h
    obtain ⟨a, b, c⟩ := i h.2
    exact ⟨N.mul_mem h.1 a, congrArg (s.1 ∘ π + ·) b, (φ.map_mul h.1 a).trans (congrArg (_ * ·) c)⟩

include φ in
theorem exists_push [Fintype κ] {T : Finset ((κ → ℕ) × S)} (h : ∀ s ∈ T, s.2 ∈ N.sec s.1) (r : ℕ) :
    ∃ T' : Finset ((ι → ℕ) × S'), (∀ s ∈ T', s.2 ∈ R.sec s.1) ∧ ∃ c : κ → ℕ, ∀ D ≥ c, ∀ Y : Graded R.sec ((D + c) ∘ π),
      Y.Regular R.x → Y.Kills 0 R.ϖ → Y.IsPrime T' r →
        ∃ E : Graded N.sec D, (E.Regular N.x ∧ E.Kills 0 N.ϖ ∧ E.IsPrime T r) ∧ ∀ a, E.rank a = Y.rank (a ∘ π) := by
  classical
  choose e net using φ.empty
  obtain ⟨B, b⟩ := Finite.exists_le fun p : κ × ι =>
    ((N.n p.1 + 1) • (e p.1 + Pi.single p.1 1 ∘ π + 1) + N.n p.1 • Pi.single p.1 1 ∘ π : ι → ℕ) p.2
  let F (s : (κ → ℕ) × S) := (s.1 ∘ π, φ.map s.1 s.2)
  refine ⟨T.image F, forall_mem_image.2 fun s m => φ.map_mem (h s m), (fun _ => B) + (2 + r • T.sup (·.1)), fun D o Y reg k p => ?_⟩
  have l {c} : D ∘ π ≤ (D + c) ∘ π := fun _ => Nat.le_add_right ..
  have kills {d s} (k : Y.Kills (d ∘ π) (φ.map d s)) : (φ.push Y l).Kills d s := fun a u =>
    (φ.killsAt_push Y l).2 (k _ fun i => (u _).trans (l i))
  refine ⟨φ.push Y l, ⟨fun j a u => ?_, kills (φ.map_ϖ ▸ k), fun m n t u z => ?_⟩, fun _ => rfl⟩
  · rw [defect_push]
    exact Push.defect_le reg (fun c => φ.map_mem (N.x_mem j c)) (net j) fun i =>
      Nat.add_le_add (le_self_add.trans u _) ((b (j, i)).trans (Nat.le_add_right ..))
  obtain ⟨x, y, w⟩ := φ.map_prod fun s m => h s (u s m)
  have v : 2 + (m.map (·.1)).sum ≤ D := by
    refine le_trans (add_le_add le_rfl ((List.sum_le_length_nsmul _ (T.sup (·.1)) ?_).trans ?_)) (le_add_self.trans o)
    exacts [List.forall_mem_map.2 fun s m => le_sup (u s m), nsmul_le_nsmul_left zero_le (by simpa using t)]
  have z := Push.kills_of_one reg (φ.map_mem x) (fun i => (v _).trans (l i))
    ((φ.killsAt_push Y l).1 (z 1 (le_trans (add_le_add (fun _ => one_le_two) le_rfl) v)))
  obtain ⟨_, i, z⟩ := p (m.map F) (by simpa using n) (by simpa using t) (List.forall_mem_map.2 fun s m => mem_image_of_mem F (u s m))
    (by rw [y, w] at z; rw [List.map_map, List.map_map]; exact z)
  obtain ⟨s, m, rfl⟩ := List.mem_map.1 i
  exact ⟨s, m, kills z⟩

end SteinbergRankThree.Picard.Slices.Nets.Hom
