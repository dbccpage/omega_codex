import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.BigFibreLengths

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat.Leg

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Stage Finset
open Steps hiding fibre big embed point

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {g t o : Point} {K k q c : ℕ}
  {Ker rel B V : W.Sub} {r : ℝ} {ρ : ℚ≥0} (L : Leg ι)

theorem _root_.FormsAsCovers.Summit.Products.System.excess_solve_le_sum {n} {α β : Type} [Fintype α] [Fintype β] (s : System α β (W.M n)) (N N' A A' i₀ g) :
    xs ((s.solve N A i₀).1 g) ((s.solve N' A' i₀).1 g) ≤ ∑ i, xs ((N i).1 (g + s.a i)) ((N' i).1 _) + ∑ j, xs ((A j).1 (g + s.b j)) ((A' j).1 _) := by
  rw [← relLength_pi₂, ← relLength_pi₂]; exact ENNReal.toReal_le_add (by rw [Gauge.pi, Gauge.pi]; exact System.gauge_solve Rk) (Rk_finite _ _) (Rk_finite _ _)

theorem exists_unit (W : Stage F) (t) : ∃ z : W.Scalar t, ∀ n, IsUnit (z.1 n).1 := let ⟨x, h⟩ := W.exists_central (F.convex_deg t); ⟨⟨x.z, x.mem⟩, h⟩

theorem over_small (l : L.f < g .fast) (Ker : W.Sub) : L.Over g (L.small Ker) := ⟨l, fun _ => L.fibre_mono bot_le _⟩

theorem big_succ_le (N : ℕ → W.Sub) : L.big K (k + 1) N ≤ L.big K k N := fun n b v m => by
  obtain ⟨a, high⟩ : ∃ a, a + (K + (k + 1)) • F.deg (Dir.fast.by L.f) n = b := ⟨_, sub_add_cancel ..⟩
  obtain ⟨w, m, e⟩ := (mem_big high).1 m
  refine (mem_big (a := a + F.deg (Dir.fast.by L.f) n) (by rw [← high]; module)).2 ⟨fun j => (W.M n).act _ _ (L.x W n) (w j), fun j l => GradedSubmodules.act_mem _ (m j l) _ _, ?_⟩
  refine Set.mem_of_eq_of_mem (congrArg (v - ·) (sum_congr rfl fun j _ => ?_)) e
  rw [lagrange, lagrange, pow_succ, ← mul_assoc]; exact congr($((W.M n).act_mul _ _ (L.x_mem W n) (add_comm ..)) _).symm

theorem Over.anti {L : Leg ι} {N : ℕ → W.Sub} (h : L.Over g N) (j) : Antitone fun k => Stage.exc (g + L.up k) ↓⊤ ↓(N j) := antitone_nat_of_succ_le fun k => by
  have a k := ((h.mono (Z := Function.update ⊤ j (N j)) (le_update_iff.2 (by simp))).add (L.up k)).excess_top_big_eq_sum j
  have b g : ∑ i ∈ range (j + 1), exc g ↓⊤ ↓(Function.update (⊤ : ℕ → W.Sub) j (N j) i) = exc g ↓⊤ ↓(N j) := by
    rw [sum_eq_single_of_mem j (by simp) (by simp +contextual), Function.update_self]
  simp only [b, add_assoc, ← up_add] at a
  rw [← a k 1, ← a (k + 1) 0, show k + 1 + (j + 0) = k + (j + 1) by ring]; exact excess_mono₂ le_rfl (down_mono (L.big_succ_le _)) _

namespace Extends

variable {L}

theorem sits_upper (h : L.Extends Ker rel t) (l : t + Dir.fast.by L.f ≤ g) (K k) : Sits (g + L.up (K + k)) ↓(L.fibre rel (range (K + 1))) ↓(L.big K k (L.small Ker)) :=
  .mono (I := ↓(L.fibre rel (range (K + 1)))) (J := ↓(L.big K k fun _ => Ker)) (sits_of_le fun n => by
    simp only [fibre, Steps.fibre, GradedSubmodules.sup_apply, big, sup_le_iff]
    rw [F.deg_add, deg_up]
    refine ⟨(h.high _ (convex_of_le l n)).trans (iSup₂_le fun i l => Submodule.map_le_iff_le_comap.2 fun v m => ?_), ?_⟩
    · rw [Submodule.mem_comap]; exact monomial_mem (A := Ker n) (L.x_mem W n) (L.y_mem W n) rfl l m
    · rw [Steps.big, Steps.fibre, GradedSubmodules.sup_apply, GradedSubmodules.sup_apply]; exact le_sup_of_le_right le_sup_right) le_rfl
    (down_mono (L.big_mono fun j => by rw [small, fibre_single]; exact le_sup_left))

end Extends

theorem _root_.FormsAsCovers.Summit.Products.Lat.Query.gap_big {L : Leg ι} {𝒟 : Family W} {p} (s : Query 𝒟 p L q c) (ov : L.Over g (L.small Ker)) (K k) :
    gap (g + L.up (K + k)) ↓(s.solve (L.big K (k + s.k) (L.small Ker)) ⊔ L.fibre ⊥ (range (K + 1))) ↓(L.big K k fun l => s.part (L.small Ker l) l) = 0 := by
  have ca n i : IsConvex (s.a n i).1 := by simpa using! Divisors.add_mem (s.above n i).1 (F.convex_deg (grid q (s.left i) 0 0) n)
  have cb n i : IsConvex (s.b n i).1 := by simpa using! Divisors.add_mem (s.above n i).2 (F.convex_deg (grid q (s.right i) 0 0 + Dir.fast.by L.f) n)
  have up n {a : Deg H} (k : IsConvex a.1) : IsConvex (F.deg g n + a - F.deg (Dir.fast.by L.f) n).1 := by
    rw [add_sub_right_comm]; exact Divisors.add_mem (ov.isConvex n) k
  exact gap_of_eq fun n => IsSteady.solve_big (a := F.deg g n) (fun i => L.isSteady W n (up n (ca n i)))
      (fun j m => L.isSteady W n (up n (Divisors.add_mem (cb n j) ((convex P).Convex.nsmul_mem (F.convex_deg _ n) m)))) (by rw [F.deg_add g, deg_up]) (ov.le · n)
      fun l j i v => s.same l n j i v (Divisors.add_mem (F.convex_deg ..) (ca n i))

end FormsAsCovers.Summit.Products.Lat.Leg
