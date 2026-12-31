import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRankInvariance
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.ShadowSubspace
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRankField.Main

noncomputable section

namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.Nullstellensatz (SeparablyClosed)

variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {M : Mod k} {j : SitedFieldEmbedding k L} {P P' : L.Sub Unit}
  {ι : Type} [Fintype ι] {a : ι → Op k} {η : ℝ} {S W : Set Site}

def Mod.of (c : S.Countable) (A : Set (Op k)) : Mod k := ⟨S, c, .closure (A ∪ {a | Lies Sᶜ a}), fun h => Subring.subset_closure (.inr h)⟩

theorem Mod.isSub_of {c : S.Countable} {A : Set (Op k)} : (Mod.of c A).IsSub j P ↔ On S P ∧ ∀ a ∈ A, Keeps (up j a) P :=
  ⟨fun h => ⟨h.lies, fun _ m => h.keeps (Subring.subset_closure (.inl m))⟩, fun ⟨o, h⟩ => ⟨o, fun m =>
    (Subring.closure_le (t := (stabiliser P).comap (up j).toRingHom)).2 (Set.union_subset h fun _ l => keeps_of_lies o ((up j).lies_iff.2 l)) m⟩⟩

theorem Mod.IsSub.pad (h : M.IsSub j P) (c : W.Countable) : (M.pad c).IsSub j P := ⟨On.inl h.lies, fun m => h.keeps m.1⟩

theorem Dominates.shades {Y} (h : Dominates j W P Y) (c : W.Countable) (d : Disjoint M.sites W) : (M.pad c).DominatesIntersectionRanks j P (j Y) := by
  have o {u} (m : u ∈ (M.pad c).ring) : On Wᶜ u.graph := Op.lies_iff.1 (Lies.mono m.2 (by grind))
  have l {C} (o : On Wᶜ C) : rk (P ⊓ j C) ≤ rk (j Y ⊓ j C) := by rw [← Hom.map_inf, Emb.rk_eq]; exact h.le o
  exact ⟨by simpa using h.rk_eq, fun m => by simpa [Op.ker] using l (Class.comap (f := .inl) _ (o m)),
    fun m => by simpa [Op.range] using l (Class.map (f := .snd) _ (o m))⟩

variable [RamanujanBound.IsHard k] (closed : SeparablyClosed k) (h : M.IsSub j P) (letters : ∀ i, a i ∈ M.ring ∧ Lies M.sites (a i)) (pos : 0 < η)
include closed h letters pos

theorem Alike.sameFactors (h' : M.IsSub j P') (alike : Alike j M.ring P P') : M.SameFactors j a η P P' := by
  have r := alike.rk_eq
  obtain rfl | ne := eq_or_ne P ⊥
  · obtain rfl : P' = ⊥ := by rw [← rk_eq_zero, ← r, rk_bot]
    let G : Grading ∅ (⊥ : L.Sub Unit) := ⟨0, 0, ⟨fun _ => .zero, fun _ _ _ => by simp⟩, by simp, by simp, by simp⟩
    have c l : M.Cuts j ⊥ (G.step l) := by rw [bot_unique G.step_le]; exact .bot
    exact M.sameFactors_of_cuts c c ⟨0, by simp [rk_bot, pos.le]⟩
  obtain ⟨g, n, side, e, F, δ, d, i, l, z, m, p, rel⟩ := h.exists_relation ne (letters · |>.1) (letters · |>.2) pos
  let π s := if side s then P else P'
  have sub s : M.IsSub j (π s) := by simp only [π]; split <;> assumption
  have like s : Alike j M.ring P (π s) := by simp only [π]; split; exacts [.refl, alike]
  have size : rk (product g π n) = rk P ^ n := by simp [rk_product d (sub · |>.lies), ← (like _).rk_eq]
  obtain ⟨T, t, c, o⟩ := (lies_pi.2 fun b => lies_pi.2 (l b)).exists_countable
  obtain ⟨G, off, steps, near⟩ := (M.isSub_product sub g n).exists_fine m p c
  obtain ⟨T, c, G, G', x, y, z, iso⟩ := M.sameFactors_of_relation (P' := P') (G := G) d (sub · |>.lies) (fun l => (steps l).imp fun _ h => ⟨h.1, h.2.2⟩)
    h.lies h'.lies ne r.symm (by rw [Ne, ← rk_eq_zero, size]; simp [ne]) i l (fun b s => (lies_pi.2 off).apart ((o.apply b).apply s) (by grind))
    (fun s n => z _ _ (by grind)) (fun s n => z _ _ (by grind)) (letters · |>.2) <| rel G size fun f n => by
      rw [M.rank_product_eq closed d (fun _ => h) sub like (m f n)]; exact near f n
  exact ⟨T, c, G, G', x, y, z, iso.mono (mul_le_of_le_one_right pos.le (rk_le_one P))⟩

theorem Mod.DominatesIntersectionRanks.sameFactors (s : M.DominatesIntersectionRanks j P P') (o : On M.sites P') : M.SameFactors j a η P P' :=
  (s.alike h).sameFactors closed h letters pos (s.isSub h o)

theorem theorem_A {Y} (s : Dominates j W P Y) (o : On (M.sites ∪ W) Y) (c : W.Countable) (d : Disjoint M.sites W) :
    (M.pad c).SameFactors j a η P (j Y) :=
  (s.shades c d).sameFactors closed (h.pad c) (fun i => ⟨⟨(letters i).1, (letters i).2.mono Set.subset_union_left⟩,
    (letters i).2.mono Set.subset_union_left⟩) pos (by simpa using o)

end FormsAsCovers.Tuples
