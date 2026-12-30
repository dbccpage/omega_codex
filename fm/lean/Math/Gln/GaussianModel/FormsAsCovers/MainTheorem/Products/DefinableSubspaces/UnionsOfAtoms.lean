import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.UnionsOfImages
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.DefinableSpanApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Rounding.Defs

namespace FormsAsCovers.Summit.Products.Bridges

open Grand.Limit Filter Topology Products.Lat Products.Lat.Stage

variable {P ι α : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E : Stage F} {g : Point}

theorem exists_cores {𝒟 : Family E} {I} (fine : 𝒟.IsFine) (low : Lowers 𝒟) (h : 𝒟.Def g I) : ∃ (g₀ : ℕ → Point) (t : ℕ → ℚ≥0) (J : ℕ → E.Part),
    (∀ j, 0 < t j ∧ g₀ j + Dir.fast.by (t j) = g ∧ 𝒟.Def (g₀ j) (J j)) ∧
      ∀ {W : Stage F} {𝒟' : Family W} (c : Transfer 𝒟 𝒟'), gap g (⨆ j, 𝒟'.span (Dir.fast.by (t j)) (c.map (g₀ j) (J j))) (c.map g I) = 0 := by
  choose t pos k near using fun j : ℕ => ((eventually_lower h.has).and (eventually_core fine low h (η := 1 / (j + 1)) (by positivity))).exists_gt
  have core j := def_core fine h (k j).1
  refine ⟨_, t, _, fun j => ⟨pos j, (k j).2.1, core j⟩, fun {_ 𝒟'} c => ?_⟩
  have a j := (core j).span fine (e := Dir.fast.by (t j)) (by simp)
  have b j := gap_eq_zero.1 (c.span (e := Dir.fast.by (t j)) (by simp) (by simp) (by simp) (core j))
  simp only [fun j => (k j).2.1] at a b
  refine gap_eq_zero.2 ⟨.iSup_le fun j => (b j).2.trans ((c.exc (a j) h).trans_le (sits_core.sup_le (.of_le (h.bot_le fine)))), le_of_forall_pos_le_add fun ε p => ?_⟩
  obtain ⟨j, small⟩ := exists_nat_one_div_lt p
  exact ((Sits.of_le le_rfl).excess_le_excess₂ ((b j).1.mono le_rfl (le_iSup_of_le j le_rfl))).trans ((c.exc h (a j)).trans_le
    ((excess_mono₂ le_rfl inf_le_right _).trans ((near j).trans (by linarith))))

variable (full : F.IsFull) (K : Rounding F.first)
include full

theorem exists_covered [Countable α] {g : α → Point} {J : α → (K.on E).Part} (h : ∀ k, (K.family E).Def (g k) (J k)) :
    ∃ (D : Stage F) (c : Lat.Copy E D), ∀ k, ∃ U : (K.on D).Images (g k), K.Covers D (g k) U ((c.family K).map (g k) (J k)) := by
  obtain ⟨D, c, u⟩ := exists_images full fun k => (K.isFine (by simp) E).plain (h k)
  have m := c.maps_family K (by simp)
  refine ⟨D, c, fun k => (u k).imp fun U near => ⟨le_rfl, (c.family K).isDef (h k), ?_⟩⟩
  obtain ⟨_, -, t⟩ := m.exists_tracks (h k)
  have a := gap_eq_zero.1 (m.gap_map (h k) t)
  have b := gap_eq_zero.1 (near t)
  exact gap_eq_zero.2 ⟨a.1.trans (b.1.sup (.of_le le_rfl)), (b.2.sup (.of_le le_rfl)).trans a.2⟩

theorem _root_.FormsAsCovers.Summit.Products.Second.hasAtoms (K' : Rounding F.second) : Products.Second.HasAtoms K K' := fun E κ _ g J h => by
  choose g₀ t I low near using fun k => exists_cores (K.isFine (by simp) E) (fun _ _ _ => False.elim) (h k)
  obtain ⟨D, c, covers⟩ := exists_covered full K fun x : κ × ℕ => (low x.1 x.2).2.2
  refine ⟨D, c, fun k => ⟨_, ?_, gap_eq_zero.2 ((gap_eq_zero.1 (near k (c.family K))).imp
    (fun s => (Sits.inner (m' := K'.toMult) ((s.span (Dir.two.by K'.ℓ)).sup (.of_le (le_refl (K.family D).bot)))).sup (.of_le (le_refl (K.both K' D).bot)))
    fun s => (Sits.inner (m' := K'.toMult) ((s.span (Dir.two.by K'.ℓ)).sup (.of_le le_rfl))).sup (.of_le le_rfl))⟩⟩
  rw [span_iSup, iSup_sup, (Part.gc_inner (E := D) (m := K.toMult) K'.toMult).l_iSup, iSup_sup]
  refine .iSup fun j => .atom (fun i => add_lt_add_left ((h k).has i) _) ?_
  obtain ⟨U, u⟩ := covers (k, j)
  obtain ⟨p, e, -⟩ := low k j
  have := (u.span (e := Dir.fast.by (t k j)) (by simp)).span (e := Dir.two.by K'.ℓ) (by simp)
  rw [e] at this
  exact ⟨_, _, _, Dir.fast.by (t k j) + Dir.two.by K'.ℓ, U, rfl, by rw [← add_assoc, e], by simpa, le_add_self, u, this⟩

end FormsAsCovers.Summit.Products.Bridges
