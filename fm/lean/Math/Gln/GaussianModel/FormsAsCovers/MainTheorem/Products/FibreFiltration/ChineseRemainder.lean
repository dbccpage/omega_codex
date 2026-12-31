import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.TotalModuleExactness
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.PencilFibres
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FibreFiltration.TwistedEndomorphismSystems

noncomputable section

namespace FormsAsCovers.Summit.Products.Steps

open CategoryTheory RamanujanBound Finset Summit.Model Whole

variable {G B S R α β : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R]
  {M : GrMod 𝒜 (ModuleCat.{0} R)} {a b e f g : G} {x y z : Subring.center B} {A N : GradedSubmodules M} {j k K : ℕ}

theorem point_mem (p : x.1 ∈ 𝒜 f) (q : y.1 ∈ 𝒜 f) (j) : (point x y j).1 ∈ 𝒜 f := by
  simpa [point] using sub_mem q (nsmul_mem p j)

theorem prod_mem (p : x.1 ∈ 𝒜 f) (q : y.1 ∈ 𝒜 f) (s : Finset ℕ) : (∏ j ∈ s, point x y j).1 ∈ 𝒜 (#s • f) := by
  induction s using Finset.induction_on with
  | empty => simpa using SetLike.one_mem_graded 𝒜
  | insert j s k ih => rw [prod_insert k, card_insert_of_notMem k, succ_nsmul']; exact SetLike.mul_mem_graded (point_mem p q j) ih

variable (x y) in
def lagrange (K k j : ℕ) : Subring.center B := (∏ i ∈ (range (K + 1)).erase j, point x y i) * x ^ k

theorem lagrange_mem (p : x.1 ∈ 𝒜 f) (q : y.1 ∈ 𝒜 f) (m : j ∈ range (K + 1)) : (lagrange x y K k j).1 ∈ 𝒜 ((K + k) • f) := by
  have := SetLike.mul_mem_graded (prod_mem p q ((range (K + 1)).erase j)) (SetLike.pow_mem_graded k p)
  rwa [card_erase_of_mem m, card_range, ← add_smul] at this

theorem center_of (m : z.1 ∈ 𝒜 e) (h : a + e = b) (v) : of M b (M.act a b z v) = z • of M a v := (smul_of m h v).symm

variable [Algebra ℚ B]

instance instAlgebraRatSubtypeMemSubringCenter : Algebra ℚ (Subring.center B) := inferInstanceAs (Algebra ℚ (Subalgebra.center ℚ B))

instance : Module ℚ (Whole M) := .compHom _ (algebraMap ℚ B)

variable (𝒜) in
theorem rat_mem (q : ℚ) : algebraMap ℚ B q ∈ 𝒜 0 := by
  have : IsAddTorsionFree B := .of_module_rat B
  have e : q.den • algebraMap ℚ B q = q.num := by rw [← map_nsmul]; simp
  convert (DirectSum.decompose 𝒜 (algebraMap ℚ B q) 0).2
  refine nsmul_right_injective q.den_ne_zero (.trans ?_ (map_nsmul (GradedRing.proj 𝒜 0) ..))
  dsimp only; rw [e]; exact (DirectSum.decompose_of_mem_same 𝒜 (SetLike.intCast_mem_graded 𝒜 _)).symm

def whole (N : GradedSubmodules M) (g : G) : Submodule ℚ (Whole M) where
  __ := (N.1 g).toAddSubmonoid.map (of M g)
  smul_mem' q := by rintro _ ⟨v, m, rfl⟩; exact ⟨_, GradedSubmodules.act_mem N m g _, (smul_of (rat_mem 𝒜 q) (add_zero g) v).symm⟩

@[simp] theorem of_mem_whole {v} : of M g v ∈ whole N g ↔ v ∈ N.1 g := of_injective.mem_set_image

theorem mem_whole {v} (h : a = b) : v ∈ whole N a ↔ ∃ w ∈ N.1 b, of M b w = v := h ▸ .rfl

structure IsSteady (x y : Subring.center B) (f : G) (A : GradedSubmodules M) (g : G) : Prop where
  left : x.1 ∈ 𝒜 f
  right : y.1 ∈ 𝒜 f
  exact (n : ℕ) : IsKoszul (rows M) ![x, y] f (g + n • f)
  spans (n : ℕ) : A.1 (g + (n + 2) • f) ≤ ((Shifted.central M f x).map A ⊔ (Shifted.central M f y).map A).1 _

variable (x y f) in
def fibre (A : GradedSubmodules M) (s : Finset ℕ) : GradedSubmodules M := A ⊔ (Shifted.central M (#s • f) (∏ j ∈ s, point x y j)).map ⊤

namespace IsSteady

variable (h : IsSteady x y f A g)
include h

theorem steady : Steady x y (fun n => whole (⊤ : GradedSubmodules M) (g + n • f)) fun n => whole A (g + n • f) := by
  have top {a v} : v ∈ whole (⊤ : GradedSubmodules M) a ↔ v ∈ rows M a := by simp [mem_whole rfl]
  have up {z : Subring.center B} (m : z.1 ∈ 𝒜 f) {n : ℕ} {v} (k : v ∈ whole (⊤ : GradedSubmodules M) (g + n • f)) : z • v ∈ whole (⊤ : GradedSubmodules M) (g + (n + 1) • f) := by
    rw [top, succ_nsmul, ← add_assoc]; exact smul_mem m _ _ (top.1 k)
  have all (T : Finset (Fin 2)) : T = ∅ ∨ T = {0} ∨ T = {1} ∨ T = {0, 1} := by revert T; decide
  have last (c : Finset (Fin 2) → Whole M) : Koszul.d ![x, y] c {0, 1} = x • c {1} - y • c {0} := by
    simp [Koszul.d_apply, Koszul.sign, sub_eq_add_neg, show ({0, 1} : Finset (Fin 2)).erase 1 = {0} by decide]
  refine ⟨up h.left, up h.right, fun {n v} m => ?_, fun {j n a b} p q k => ?_⟩
  · obtain ⟨b, k, e⟩ := h.exact n (Pi.single {0, 1} v) (fun T => by
      rw [Pi.single_apply]; split
      exacts [by subst T; simpa only [add_smul, add_assoc] using! top.1 m, zero_mem _])
      (by ext1 T; obtain rfl | rfl | rfl | rfl := all T <;> simp +decide [Koszul.d_apply])
    exact ⟨b {1}, top.2 (by simpa [add_smul, add_assoc] using k {1}), -b {0}, neg_mem (top.2 (by simpa [add_smul, add_assoc] using k {0})),
      by simpa [last, sub_eq_add_neg] using congrFun e {0, 1}⟩
  obtain ⟨w, m, e⟩ := k
  have step : g + (n + 1) • f + f = g + (n + 2) • f := by module
  have := h.spans n m
  rw [GradedSubmodules.sup_apply, Shifted.map_apply _ step, Shifted.map_apply _ step, Submodule.mem_sup] at this
  obtain ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩ := this
  replace e : x • of M _ s + y • of M _ t = x • a - point x y j • b := by rw [← center_of h.left step, ← center_of h.right step, ← map_add]; exact e
  obtain ⟨c, k, eq⟩ := h.exact n (Pi.single {1} (a + j • b - of M _ s) + Pi.single {0} (b + of M _ t)) (fun T => by
    refine add_mem ?_ ?_ <;> rw [Pi.single_apply] <;> split <;> try exact zero_mem _
    all_goals subst T; rw [card_singleton, add_assoc, ← add_smul]
    exacts [sub_mem (add_mem (top.1 p) (nsmul_mem (top.1 q) j)) ⟨s, rfl⟩, add_mem (top.1 q) ⟨t, rfl⟩]) (by
    ext1 T; obtain rfl | rfl | rfl | rfl := all T
    iterate 3 simp +decide [Koszul.d_apply]
    rw [last]; rw [point_smul] at e
    simp +decide only [Pi.add_apply, Pi.single_apply, ↓reduceIte, Pi.zero_apply]; linear_combination (norm := module) -e)
  have e₀ : x • c ∅ = b + of M _ t := by simpa +decide [Koszul.d_apply, Koszul.sign] using congrFun eq {0}
  have e₁ : y • c ∅ = a + j • b - of M _ s := by simpa +decide [Koszul.d_apply, Koszul.sign] using congrFun eq {1}
  refine ⟨c ∅, top.2 (by simpa using k ∅), s + j • t, add_mem hs (nsmul_mem ht j), ?_⟩
  rw [map_add, map_nsmul, point_smul, e₀, e₁]; module

theorem mem_fibre {s : Finset ℕ} {v} (e : a + #s • f = b) :
    v ∈ (fibre f x y A s).1 b ↔ ∃ c ∈ whole (⊤ : GradedSubmodules M) a, of M b v - (∏ j ∈ s, point x y j) • c ∈ whole A b := by
  rw [fibre, GradedSubmodules.sup_apply, Shifted.map_apply _ e, Submodule.mem_sup]
  have k := center_of (M := M) (prod_mem h.left h.right s) e
  constructor
  · rintro ⟨u, m, _, ⟨c, -, rfl⟩, rfl⟩; exact ⟨of M a c, by simp, by simpa [k]⟩
  · rintro ⟨_, ⟨c, -, rfl⟩, m⟩
    exact ⟨v - _, of_mem_whole.1 (by rwa [map_sub, Shifted.central_app, k]), _, ⟨c, by simp, rfl⟩, sub_add_cancel ..⟩

variable (low : g + f = a) (high : a + (K + k) • f = b)
include low high

theorem sum_mem_iff {w : ℕ → M.obj a} : ∑ j ∈ range (K + 1), M.act a b (lagrange x y K k j) (w j) ∈ (fibre f x y A (range (K + 1))).1 b ↔
    ∀ j ∈ range (K + 1), w j ∈ (fibre f x y A {j}).1 a := by
  have one : g + (0 + 1) • f = a := by simpa
  have last : g + (0 + k + #(range (K + 1))) • f = b := by rw [card_range, ← high, ← low]; module
  have step : g + (0 + k) • f + #(range (K + 1)) • f = b := by rw [← last]; module
  have small j := h.mem_fibre (s := {j}) (v := w j) (a := g + 0 • f) (by simpa)
  simp only [prod_singleton] at small
  refine ⟨fun m j l => ?_, fun m => sum_mem fun j l => ?_⟩
  · obtain ⟨c, hc, e⟩ := (h.mem_fibre step).1 m
    rw [map_sum, sum_congr rfl fun j l => center_of (lagrange_mem h.left h.right l) high _] at e
    have := h.steady.of_sum (n := 0) (k := k) (a := (of M a <| w ·)) (fun j => by simp only [one]; simp) (neg_mem hc) l
      (by simpa only [last, lagrange, mul_smul, smul_neg, sub_eq_add_neg] using e)
    rwa [one, ← small] at this
  · obtain ⟨c, hc, v, hv, e⟩ := (small j).1 (m j l)
    refine (h.mem_fibre step).2 ⟨_, h.steady.pow_mem k hc, _, GradedSubmodules.act_mem A hv b (lagrange x y K k j), ?_⟩
    simp only [center_of (lagrange_mem h.left h.right l) high]
    erw [e]; rw [← mul_prod_erase _ _ l, lagrange]; module

theorem exists_sum (v : M.obj b) : ∃ w : ℕ → M.obj a, v - ∑ j ∈ range (K + 1), M.act a b (lagrange x y K k j) (w j) ∈ (fibre f x y A (range (K + 1))).1 b := by
  have last : g + (0 + k + #(range (K + 1))) • f = b := by rw [card_range, ← high, ← low]; module
  obtain ⟨u, hu, c, hc, e⟩ := h.steady.exists_sum (n := 0) (k := k) (v := of M b v) (range (K + 1)) (by simp only [last]; simp)
  choose w _ hw using fun j => (mem_whole (b := a) (by simpa)).1 (hu j)
  refine ⟨w, (h.mem_fibre (by rw [← last]; module)).2 ⟨c, hc, ?_⟩⟩
  rw [map_sub, map_sum, sum_congr rfl fun j l => center_of (lagrange_mem h.left h.right l) high _, ← e]
  simp [lagrange, mul_smul, hw]

end IsSteady

end FormsAsCovers.Summit.Products.Steps
