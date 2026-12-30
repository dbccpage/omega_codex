import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Windows.FiniteDepth.Defs
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Generators

namespace SteinbergRankThree.Separation
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology RankTwoForms RankTwoForms.ValuedField

variable {L : Lin} [Tensor L] [ValuedField L] {κ μ : Type} [Finite κ] [Finite μ] {a b : ℝ} (X Y X' Y' : L.Sub κ)

theorem boundedElementaryDivisorRank_eq (h : 0 ≤ a) : boundedElementaryDivisorRank a X Y = rk (lead a (lat X ⊔ sub Y)) - rk Y := by
  rw [boundedElementaryDivisorRank, ← lead_inf_ball (_ ⊔ sub Y) h, sup_inf_assoc_of_le _ (lat_le_ball X)]
  rfl

@[simp] theorem boundedElementaryDivisorRank_zero : boundedElementaryDivisorRank 0 X Y = exc (red X) (red Y) := by simp [boundedElementaryDivisorRank, exc, fib_sup]

theorem boundedElementaryDivisorRank_mono (h : a ≤ b) : boundedElementaryDivisorRank a X Y ≤ boundedElementaryDivisorRank b X Y := sub_le_sub_right (monotone_rk_lead _ h) _

theorem boundedDivisorRank_le_excess (a) : boundedElementaryDivisorRank a X Y ≤ exc X Y := by simpa [boundedElementaryDivisorRank, exc] using rk_lead_le a (lat X ⊔ lat Y)

theorem abs_boundedElementaryDivisorRank_le (a) : |boundedElementaryDivisorRank a X Y| ≤ Nat.card κ :=
  abs_sub_le_of_nonneg_of_le (rk_nonneg _) ((rk_mono le_top).trans (by simp)) (rk_nonneg _) ((rk_mono le_top).trans (by simp))

theorem tendsto_boundedElementaryDivisorRank_zero : Tendsto (boundedElementaryDivisorRank · X Y) (𝓝[>] 0) (𝓝 (boundedElementaryDivisorRank 0 X Y)) := (tendsto_rk_lead _ 0).sub_const _

theorem tendsto_boundedElementaryDivisorRank_atTop : Tendsto (boundedElementaryDivisorRank · X Y) atTop (𝓝 (exc X Y)) := by
  simpa [boundedElementaryDivisorRank, exc] using (tendsto_lead_atTop (lat X ⊔ lat Y)).sub_const (rk Y)

theorem boundedElementaryDivisorRank_le_add (a) : boundedElementaryDivisorRank a X Y ≤ boundedElementaryDivisorRank a X' Y' + dist X X' + 2 * dist Y Y' := by
  have k {A B : L.Sub κ} {Z} (l : lat B ≤ Z) : gens (lat A) Z ≤ dist A B :=
    (gens_anti _ l).trans (by simpa [gens_lat, lat_inf_sub, excess_eq_rank_sub_rank_inf₂, inf_comm] using excess_le_dist₂ A B)
  have h := (excess_lead_le_gens a (lat X ⊔ lat Y) (lat X' ⊔ lat Y')).trans (gens_sup_le ..)
  grw [k (A := X) (B := X') (le_sup_of_le_right le_sup_left), k (A := Y) (B := Y') le_sup_right] at h
  unfold boundedElementaryDivisorRank
  linarith [rk_le_rk_add_excess (lead a (lat X ⊔ lat Y)) (lead a (lat X' ⊔ lat Y')), (abs_le.1 (abs_rk_sub_le Y Y')).1]

@[fun_prop] theorem continuous_boundedElementaryDivisorRank {T : Type*} [TopologicalSpace T] {X Y : T → L.Sub κ} (x : Continuous X) (y : Continuous Y) :
    Continuous fun t => boundedElementaryDivisorRank a (X t) (Y t) := by
  have h := LipschitzWith.of_le_add_mul' (f := fun p : L.Sub κ × L.Sub κ => boundedElementaryDivisorRank a p.1 p.2) 3 fun p q => by
    rw [Prod.dist_eq]
    linarith [boundedElementaryDivisorRank_le_add p.1 p.2 q.1 q.2 a, le_max_left (dist p.1 q.1) (dist p.2 q.2), le_max_right (dist p.1 q.1) (dist p.2 q.2)]
  simpa only [Function.comp_def] using h.continuous.comp (x.prodMk y)

theorem boundedElementaryDivisorRank_pi {J : Type} [Fintype J] (X Y : J → L.Sub κ) : boundedElementaryDivisorRank a (pi X) (pi Y) = ∑ j, boundedElementaryDivisorRank a (X j) (Y j) := by
  simp only [boundedElementaryDivisorRank, lat_pi, ← pi_sup, lead_pi, rk_pi, Finset.sum_sub_distrib]

theorem lax_comap_of_section {F F' : Lin} (φ : Lax F F') {f : Mat κ μ} (u : Mat μ κ) (s : ∀ (M : Type) [AddCommGroup M] (x : μ → M), f.app (u.app x) = x)
    (M : F.Sub μ) : φ (M.comap f) = (φ M).comap f := (φ.comap_le M f).antisymm fun x m => by
  have p := φ.le_comap (f := u) (X := M) (Y := M.comap f) (fun x m => by simpa [s] using m) (Lin.Sub.mem_comap.1 m)
  have q := φ.le_comap (f := 1 - u.comp f) (X := ⊤) (Y := M.comap f) (fun x _ => by simp [s]) (x := x) (by simp)
  simpa using add_mem (Lin.Sub.mem_comap.1 p) (Lin.Sub.mem_comap.1 q)

theorem boundedElementaryDivisorRank_ker (h : 0 ≤ a) {f : Mat κ μ} (u : Mat μ κ) (s : ∀ (M : Type) [AddCommGroup M] (x : μ → M), f.app (u.app x) = x) :
    boundedElementaryDivisorRank a X (Lin.Sub.ker f) = rk (lead a ((lat X).map f)) := by
  have t (F : Lin) : (⊤ : F.Sub κ).map f = ⊤ := top_unique fun x _ => Lin.Sub.mem_map.2 ⟨u.app x, by simp, s ..⟩
  have e : lat X ⊔ sub (Lin.Sub.ker f) = ((lat X).map f).comap f := by simp [Lin.Sub.comap_map]
  have k (M : L.Mod μ) : lead a (M.comap f) = (lead a M).comap f := lax_comap_of_section (fib.comp (twist (-a)).toLax) u s M
  rw [boundedElementaryDivisorRank_eq _ _ h, e, k, rk_comap, rk_comap, t, t, excess_of_ge₂ le_top]
  simp

theorem exists_boundedElementaryDivisorRank_pair : ∃ Y : L.Sub (Bool × κ), ∀ a ≥ 0, ∀ X, boundedElementaryDivisorRank a (pi X) Y = boundedElementaryDivisorRank a (X false) (X true) + rk (X true) := by
  refine ⟨ker (.pull (false, ·) + .pull (true, ·)), fun a h X => ?_⟩
  rw [boundedElementaryDivisorRank_ker _ h (.of fun x k => if k.1 then 0 else x k.2) fun _ _ _ => by ext; simp, boundedElementaryDivisorRank, sub_add_cancel, lat_pi]
  congr 2
  refine le_antisymm ?_ (sup_le (fun x m => ?_) fun x m => ?_)
  · rintro _ ⟨x, m, rfl⟩
    rw [Mat.add_app]
    exact add_mem (le_sup_left (a := lat (X false)) (by simpa using Lin.Sub.mem_pi.1 m false))
      (le_sup_right (b := lat (X true)) (by simpa using Lin.Sub.mem_pi.1 m true))
  · exact Lin.Sub.mem_map.2 ⟨fun k => if k.1 then 0 else x k.2, by simpa [← Pi.zero_def] using m, by ext; simp⟩
  · exact Lin.Sub.mem_map.2 ⟨fun k => if k.1 then x k.2 else 0, by simpa [← Pi.zero_def] using m, by ext; simp⟩

end SteinbergRankThree.Separation
