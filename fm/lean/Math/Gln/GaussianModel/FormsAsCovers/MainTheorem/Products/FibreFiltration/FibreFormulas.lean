import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.ChineseRemainder
import Gln.GaussianModel.QuaternionForms.Length.Gauge

noncomputable section

namespace FormsAsCovers.Summit.Products

open CategoryTheory RamanujanBound Finset

variable {G B S R α β κ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R]
  {M : GrMod 𝒜 (ModuleCat.{0} R)} {a b e f g : G} {x y : Subring.center B} {j k K : ℕ} [Fintype α]

def Shifted.Commutes (u : Shifted M e) (v : Shifted M f) : Prop :=
  ∀ ⦃a b c d⦄, a + e = b → a + f = c → b + f = d → ∀ w, v.app b d (u.app a b w) = u.app c d (v.app a c w)

theorem Shifted.commutes_central (u : Shifted M e) (f x) : u.Commutes (.central M f x) := by
  rintro a _ _ _ rfl rfl rfl w; exact (u.comm rfl (add_right_comm ..) x w).symm

theorem Shifted.app_mem (u : Shifted M e) (h : a + e = b) {N : GradedSubmodules M} {v} (m : v ∈ N.1 a) : u.app a b v ∈ (u.map N).1 b := u.map_apply h N ▸ ⟨v, m, rfl⟩

theorem GradedSubmodules.finsetSup_row (s : Finset κ) (N : κ → GradedSubmodules M) (a) : (s.sup N).1 a = s.sup fun j => (N j).1 a :=
  apply_sup_eq_sup_comp (fun N : GradedSubmodules M => N.1 a) (GradedSubmodules.sup_apply · · a) (GradedSubmodules.bot_apply a)

namespace System

variable {s : System α β M} {N N' : α → GradedSubmodules M} {A A' : β → GradedSubmodules M} {i₀ : α} {u : Shifted M e}

theorem solve_le_solve (h : N ≤ N') (k : A ≤ A') : s.solve N A i₀ ≤ s.solve N' A' i₀ :=
  fun _ => Submodule.map_mono fun _ m => ⟨fun i => h i _ (m.1 i), fun j => k j _ (m.2 j)⟩

theorem gauge_solve [Fintype β] (Γ : QuaternionForms.Gauge R) : Γ ((s.solve N A i₀).1 g) ((s.solve N' A' i₀).1 g) ≤
    ∑ i, Γ ((N i).1 (g + s.a i)) ((N' i).1 _) + ∑ j, Γ ((A j).1 (g + s.b j)) ((A' j).1 _) := by
  have eq N A : s.solutions N A g = .pi .univ (fun i => (N i).1 _) ⊓
      (Submodule.pi .univ fun j => (A j).1 (g + s.b j)).comap (.pi fun j => ∑ i, (s.u j i).app _ _ ∘ₗ .proj (φ := fun i => M.obj (g + s.a i)) i) := by
    ext; simp [solutions, Solves]
  refine (Γ.map_le ..).trans ?_
  rw [eq, eq]; grw [Γ.inf_inf, Γ.comap_le, Γ.pi, Γ.pi]

section
variable (zero : s.a i₀ = 0) (comm : ∀ j i, (s.u j i).Commutes u)
include comm

omit [DecidableEq G] [AddSubgroupClass S B] [GradedRing 𝒜] in
theorem sum_app (h : a + e = b) (w : ∀ i, M.obj (a + s.a i)) (j) :
    ∑ i, (s.u j i).app _ (b + s.b j) (u.app _ (b + s.a i) (w i)) = u.app _ _ (∑ i, (s.u j i).app _ (a + s.b j) (w i)) := by
  rw [map_sum]; refine sum_congr rfl fun i _ => (comm j i ?_ ?_ ?_ (w i)).symm <;> subst h <;> abel

include zero

theorem map_solve : u.map (s.solve N (u.comap <| A ·) i₀) = s.solve (u.map <| N ·) A i₀ := GradedSubmodules.ext fun b => by
  obtain ⟨a, h⟩ : ∃ a, a + e = b := ⟨_, sub_add_cancel ..⟩
  have up c : a + c + e = b + c := by rw [add_right_comm, h]
  have last w := u.comm (up (s.a i₀)) h 1 w
  rw [u.map_apply h]; apply le_antisymm
  · rintro _ ⟨_, ⟨w, m, rfl⟩, rfl⟩
    exact ⟨fun i => u.app _ _ (w i), ⟨fun i => u.app_mem (up _) (m.1 i), fun j => by
      rw [sum_app comm h]; exact (u.comap_apply (up _) _).le (m.2 j)⟩, (last _).symm⟩
  · rintro _ ⟨v, m, rfl⟩
    choose w k eq using fun i => (u.map_apply (up _) _).le (m.1 i)
    obtain rfl := funext eq
    exact ⟨_, ⟨w, ⟨k, fun j => (u.comap_apply (up _) _).ge (by rw [Submodule.mem_comap, ← sum_app comm h]; exact m.2 j)⟩, rfl⟩, last _⟩

end

theorem solve_sup_le (h : ∀ j i, (s.u j i).map (N' i) ≤ A j) : s.solve (N ⊔ N') A i₀ ≤ s.solve N A i₀ ⊔ N' i₀ := by
  rintro g _ ⟨w, m, rfl⟩
  choose p hp q hq eq using fun i => Submodule.mem_sup.1 (m.1 i)
  obtain rfl := funext eq
  refine Submodule.mem_sup.2 ⟨_, ⟨p, ⟨hp, fun j => ?_⟩, rfl⟩, _, GradedSubmodules.act_mem _ (hq i₀) g 1, (map_add ..).symm⟩
  simpa [sum_add_distrib] using sub_mem (m.2 j) (sum_mem (t := univ) fun i _ => h j i _ ((s.u j i).app_mem (a := g + s.a i) (b := g + s.b j) (by abel) (hq i)))

end System

namespace Steps

variable {A : GradedSubmodules M}

theorem map_fibre {u : Shifted M e} (h : u.map A ≤ A) (s) : u.map (fibre f x y A s) ≤ fibre f x y A s := by
  rw [fibre, u.gc.l_sup]; refine sup_le_sup h ?_
  rintro g _ ⟨_, ⟨v, -, rfl⟩, rfl⟩
  exact ⟨u.app _ _ v, by simp, u.commutes_central (#s • f) _ (by abel) (by abel) (by abel) v⟩

variable (M f x y) in
abbrev embed (K k j : ℕ) : Shifted M ((K + k) • f) := .central M _ (lagrange x y K k j)

variable (f x y) in
def big (K k : ℕ) (N : ℕ → GradedSubmodules M) : GradedSubmodules M := (range (K + 1)).sup (fun j => (embed M f x y K k j).map (N j)) ⊔ fibre f x y ⊥ (range (K + 1))

variable {N : ℕ → GradedSubmodules M}

theorem mem_big (high : a + (K + k) • f = b) {v} : v ∈ (big f x y K k N).1 b ↔
    ∃ w : ℕ → M.obj a, (∀ j ∈ range (K + 1), w j ∈ (N j).1 a) ∧ v - ∑ j ∈ range (K + 1), M.act a b (lagrange x y K k j) (w j) ∈ (fibre f x y (⊥ : GradedSubmodules M) (range (K + 1))).1 b := by
  refine ⟨fun m => ?_, fun ⟨w, m, e⟩ => Submodule.mem_sup.2 ⟨_, sum_mem fun j l =>
    le_sup (f := fun i => (embed M f x y K k i).map (N i)) l b ((embed M f x y K k j).app_mem high (m j l)), _, e, add_sub_cancel ..⟩⟩
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 m
  simp only [GradedSubmodules.finsetSup_row, Shifted.map_apply _ high, sup_eq_iSup (β := Submodule R _), Submodule.mem_iSup_finset_iff_exists_sum] at hp
  obtain ⟨c, rfl⟩ := hp
  choose w m eq using fun i => (c i).2
  exact ⟨w, fun j _ => m j, by simpa [← eq] using hq⟩

variable [Algebra ℚ B]

namespace IsSteady

section
variable (h : IsSteady x y f (⊥ : GradedSubmodules M) g) (low : g + f = a) (high : a + (K + k) • f = b)
include h low high

theorem sum_mem_big (le : ∀ j, fibre f x y ⊥ {j} ≤ N j) {w : ℕ → M.obj a} :
    ∑ j ∈ range (K + 1), M.act a b (lagrange x y K k j) (w j) ∈ (big f x y K k N).1 b ↔ ∀ j ∈ range (K + 1), w j ∈ (N j).1 a := by
  refine (mem_big high).trans ⟨fun ⟨u, m, e⟩ j l => ?_, fun m => ⟨w, m, by simp⟩⟩
  exact (Submodule.sub_mem_iff_left _ (m j l)).1 (le j a ((h.sum_mem_iff (w := w - u) low high).1 (by simpa using e) j l))

omit high in
theorem comap_big (le : ∀ j, fibre f x y ⊥ {j} ≤ N j) (m : j ∈ range (K + 1)) : ((embed M f x y K k j).comap (big f x y K k N)).1 a = (N j).1 a := by
  ext v
  have := h.sum_mem_big (K := K) (k := k) low rfl le (w := fun i => if i = j then v else 0)
  rw [sum_eq_single_of_mem j m (by simp +contextual), ite_eq_left rfl] at this
  exact this.trans ⟨fun k => by simpa using k j m, fun k i _ => by split <;> simp [*]⟩

theorem big_top : (big f x y K k fun _ => (⊤ : GradedSubmodules M)).1 b = ⊤ :=
  eq_top_iff.2 fun v _ => (mem_big high).2 ((h.exists_sum low high v).imp fun _ m => ⟨by simp, m⟩)

end

theorem solve_big {p : α → G} {q : β → G} {t : ℕ} {u : ∀ j i, Shifted M (q j + t • f - p i)} {s : ℕ → ∀ j i, Shifted M (q j - p i)} {i₀ : α}
    (h : ∀ i, IsSteady x y f (⊥ : GradedSubmodules M) (a + p i - f)) (h' : ∀ j (n : ℕ), IsSteady x y f (⊥ : GradedSubmodules M) (a + (q j + n • f) - f)) (high : a + (K + k) • f = b)
    (le : ∀ j, fibre f x y ⊥ {j} ≤ N j)
    (same : ∀ l j i v, (u j i).app (a + p i) (a + (q j + t • f)) v - M.act (a + q j) _ ↑(x ^ t) ((s l j i).app _ _ v) ∈ (fibre f x y (⊥ : GradedSubmodules M) {l}).1 _) :
    (System.solve ⟨p, _, u⟩ ⊤ (fun _ => big f x y K (k + t) N) i₀ ⊔ fibre f x y ⊥ (range (K + 1))).1 b =
      (big f x y K k fun l => System.solve ⟨p, q, s l⟩ ⊤ (fun _ => N l) i₀).1 b := by
  have hi c : a + c + (K + k) • f = b + c := by rw [add_right_comm, high]
  let Φ c (w : ℕ → M.obj (a + c)) := ∑ l ∈ range (K + 1), M.act _ (b + c) (lagrange x y K k l) (w l)
  have last w : M.act _ b 1 (Φ (p i₀) w) = ∑ l ∈ range (K + 1), M.act a b (lagrange x y K k l) (M.act _ a 1 (w l)) :=
    (map_sum ..).trans (sum_congr rfl fun l _ => ((embed M f x y K k l).comm (hi _) high 1 _).symm)
  have key (w : ∀ i, ℕ → M.obj (a + p i)) j : ∑ i, (u j i).app _ (b + (q j + t • f)) (Φ _ (w i)) ∈ (big f x y K (k + t) N).1 _ ↔
      ∀ l ∈ range (K + 1), ∑ i, (s l j i).app _ (a + q j) (w i l) ∈ (N l).1 _ := by
    have m := ((h' j t).sum_mem_iff (sub_add_cancel ..) (hi _)).2 fun l _ => sum_mem (t := univ) fun i _ => same l j i (w i l)
    rw [← (h' j 0).sum_mem_big (K := K) (k := k + t) (b := b + (q j + t • f)) (by simp) (by rw [← high]; module) le, 
      ← Submodule.sub_mem_iff_left ((big f x y K (k + t) N).1 _) (Submodule.mem_sup_right m)]
    refine iff_of_eq (congrArg _ ?_)
    simp only [Φ, map_sum]; rw [sum_comm, ← sum_sub_distrib]; refine sum_congr rfl fun l _ => ?_
    rw [← sum_sub_distrib]; refine sum_congr rfl fun i _ => ?_
    rw [(u j i).comm (a' := a + (q j + t • f)) (by abel) (by abel), map_sub, sub_sub_cancel, lagrange, lagrange, pow_add, ← mul_assoc]
    exact congr($(M.act_mul _ _ (SetLike.pow_mem_graded t (h' j 0).left) (by abel)) _).symm
  ext v; rw [mem_big high, GradedSubmodules.sup_apply, Submodule.mem_sup]; constructor
  · rintro ⟨_, ⟨v, m, rfl⟩, z, hz, rfl⟩
    choose w near using fun i => (h i).exists_sum (sub_add_cancel ..) (hi _) (v i)
    have sol j := (key w j).1 (by
      simpa [Φ] using sub_mem (m.2 j) (Submodule.mem_sup_right (sum_mem (t := univ) fun i _ =>
        map_fibre (u j i).gc.l_bot.le _ _ ((u j i).app_mem (a := b + p i) (b := b + (q j + t • f)) (by abel) (near i)))))
    refine ⟨fun l => M.act _ a 1 (w i₀ l), fun l m => ⟨(w · l), ⟨by simp, (sol · l m)⟩, rfl⟩, ?_⟩
    rw [← last, add_sub_right_comm]
    exact add_mem ((map_sub ..).subst (GradedSubmodules.act_mem _ (near i₀) b 1)) hz
  · rintro ⟨c, m, e⟩
    choose! w sol eq using m
    refine ⟨_, ⟨fun i => Φ _ (w · i), ⟨by simp, fun j => (key _ j).2 fun l m => (sol l m).2 j⟩, rfl⟩, _, e, ?_⟩
    rw [← sum_congr rfl fun l m => congrArg _ (eq l m)]
    exact (congrArg (· + _) (last _)).trans (add_sub_cancel ..)

end IsSteady

theorem monomial_mem (p : x.1 ∈ 𝒜 f) (q : y.1 ∈ 𝒜 f) (high : a + (K + k) • f = b) {i} (l : i ≤ K + k) {v} (m : v ∈ A.1 a) :
    M.act a b ↑(x ^ (K + k - i) * y ^ i) v ∈ (big f x y K k fun _ => A).1 b := by
  let V (n : ℕ) := Submodule.span ℚ {w | ∃ i j, i + j + 1 = n ∧ (x ^ i * y ^ j) • Whole.of M a v = w}
  have le n : V n ≤ whole A (a + n • f - f) := Submodule.span_le.2 <| by
    rintro _ ⟨i, j, rfl, rfl⟩
    exact ⟨_, GradedSubmodules.act_mem A m _ _, center_of (z := x ^ i * y ^ j) (SetLike.mul_mem_graded (SetLike.pow_mem_graded i p) (SetLike.pow_mem_graded j q)) (by module) v⟩
  have steady : Steady x y V ⊤ := by
    let μ := DistribSMul.toLinearMap (S := Subring.center B) ℚ (Whole M)
    refine ⟨fun {n _} m => (Submodule.span_le (p := (V (n + 1)).comap (μ x))).2 ?_ m, fun {n _} m => (Submodule.span_le (p := (V (n + 1)).comap (μ y))).2 ?_ m,
      fun {n w} m => ?_, fun _ _ _ => ⟨0, zero_mem _, trivial⟩⟩
    · rintro _ ⟨i, j, rfl, rfl⟩; exact Submodule.subset_span ⟨i + 1, j, by ring, by simp only [μ, DistribSMul.toLinearMap_apply]; module⟩
    · rintro _ ⟨i, j, rfl, rfl⟩; exact Submodule.subset_span ⟨i, j + 1, by ring, by simp only [μ, DistribSMul.toLinearMap_apply]; module⟩
    suffices w ∈ (V (n + 1)).map (μ x) ⊔ (V (n + 1)).map (μ y) by simpa [Submodule.mem_sup, μ] using this
    refine Submodule.span_le.2 ?_ m
    rintro _ ⟨_ | i, j, e, rfl⟩
    · obtain rfl : j = n + 1 := by omega
      exact Submodule.mem_sup_right ⟨_, Submodule.subset_span ⟨0, n, by ring, rfl⟩, by simp only [μ, DistribSMul.toLinearMap_apply]; module⟩
    · exact Submodule.mem_sup_left ⟨_, Submodule.subset_span ⟨i, j, by omega, rfl⟩, by simp only [μ, DistribSMul.toLinearMap_apply]; module⟩
  obtain ⟨u, hu, c, hc, e⟩ := steady.exists_sum (n := 0) (k := k) (range (K + 1)) (Submodule.subset_span ⟨K + k - i, i, by rw [card_range]; omega, rfl⟩)
  choose w mem hw using fun j => (mem_whole (b := a) (by simp)).1 (le _ (hu j))
  have deg : a + (0 + k) • f - f + #(range (K + 1)) • f = b := by rw [card_range, ← high]; module
  obtain ⟨c, -, rfl⟩ := (mem_whole rfl).1 (le _ hc)
  refine (mem_big high).2 ⟨w, fun j _ => mem j, Submodule.mem_sup_right ((Shifted.map_apply _ deg _).ge ⟨c, by simp, Whole.of_injective ?_⟩)⟩
  rw [Shifted.central_app, center_of (prod_mem p q _) deg, map_sub, map_sum, sum_congr rfl fun j l => center_of (lagrange_mem p q l) high _,
    center_of (z := x ^ _ * y ^ i) (SetLike.mul_mem_graded (SetLike.pow_mem_graded _ p) (SetLike.pow_mem_graded i q)) (by rwa [← add_smul, Nat.sub_add_cancel l]), ← e]
  simp [lagrange, mul_smul, hw]

end Steps

end FormsAsCovers.Summit.Products
