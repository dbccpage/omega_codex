import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.TwistedMapCopies

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes Finset Filter Topology FormsAsCovers.Summit.Transport
open Transport.Frame (rowsOf irreg IsSharp)
open FormsAsCovers.Shear (tw)
open Grand (PolyFun)
open Grand.Limit (Divisors IsConvex)
open First (mat mat_apply entries mat_entries entries_mat mat_comp range_mat limAll limAll_mat limAll_comp copied subspaceCopy_mono subspaceCopy_le_of_excess_eq_zero subspaceCopy_range exists_le_range_excess_eq_zero subspaceCopy_map
  subspaceCopy_bot subspaceCopy_sup length_subspaceCopy excess_subspaceCopy subspaceCopy_subspaceCopy)
open Spans (Slide)

variable {P κ ι α β : Type} [Divisors P] {d m n R : ℕ} {X : Summit.Model P d} {Y Y₁ Y' : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {M₁ : Y₁.Mod H} {M' : Y'.Mod H} {w δ ε : ℝ}
  {a b c h s t : Deg H} [Fintype κ] [Fintype ι] [Fintype α] [Fintype β]

section

variable {N : Y.Mod H} [HasLengths M] [HasLengths N] {U Z : GradedSubmodules M} (𝔸 : Axes (Y.all.deg H) d) {p : ℕ}

theorem chains_same {k} (e : ∀ n ≤ k, U.1 (a + n • h) = Z.1 _) (p) : chains (k := k) h U p a = chains h Z p a :=
  congrArg _ (funext fun T => by rw [e _ (card_finset_fin_le T)])

theorem koszulDefect_congr_rows (e : ∀ n ≤ d + 1, U.1 (a + n • 𝔸.h) = Z.1 _) : submoduleKoszulLength 𝔸.cen 𝔸.h U a = submoduleKoszulLength 𝔸.cen 𝔸.h Z a := congrArg _ (chains_same e 0)

theorem tail_same (e : ∀ n ≤ d + 1, U.1 (a + n • 𝔸.h) = Z.1 _) : tail 𝔸.cen 𝔸.h U p a = tail 𝔸.cen 𝔸.h Z p a := by simp only [tail, chains_same e]

theorem tail_twisted {k} {z : Fin k → Subring.center (Y.all.Alg H)} {e : Deg H} : tail z e (twist Z s) p a = tail z e Z p (a + s) := by
  let f (b : Finset (Fin k) → Deg H) := letI D := Model.block M b b fun U T => (Koszul.coef z U T).1
    ex (Submodule.pi .univ (fun T => if p ≤ #T then Z.1 (b T) else ⊥) ⊓ D.ker) ((Submodule.pi .univ fun T => if 0 ≤ #T then Z.1 (b T) else ⊥).map D)
  exact congrArg f (funext fun T => add_right_comm a (#T • e) s)

def ofTwistedHom (u : Slide M N t) : M ⟶ N.twist t := ⟨fun a => ModuleCat.ofHom (u.app a (a + t)), fun _ _ x => ModuleCat.hom_ext (LinearMap.ext (u.comm rfl rfl x))⟩

theorem submoduleKoszulLength_ker_le (u : Slide M N t) (a) : submoduleKoszulLength 𝔸.cen 𝔸.h u.ker a ≤ submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : GradedSubmodules M) a + submoduleKoszulLength 𝔸.cen 𝔸.h u.range (a + t) := by
  have := (submoduleKoszulLength_map_two_of_three (z := 𝔸.cen) 𝔸.mem (ofTwistedHom u) ⊤ a).2.1
  rwa [top_inf_eq, show GradedSubmodules.map (ofTwistedHom u) ⊤ = twist u.range t from GradedSubmodules.ext fun _ => (Submodule.map_top _).trans (u.range_apply rfl).symm, submoduleKoszulLength_twist] at this

theorem koszulDefect_summand_of_regular (e : Slide M M 0) (z : submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : GradedSubmodules M) a = 0) (fix : ∀ n : ℕ, letI b := a + n • 𝔸.h; e.app b b ∘ₗ e.app b b = e.app b b) :
    submoduleKoszulLength 𝔸.cen 𝔸.h e.range a ≤ 0 := by
  let f : M ⟶ M := ⟨fun a => ModuleCat.ofHom (e.app a a), fun _ _ x => ModuleCat.hom_ext (LinearMap.ext (e.comm (add_zero _) (add_zero _) x))⟩
  rw [show e.range = GradedSubmodules.map f ⊤ from GradedSubmodules.ext fun _ => (e.range_apply (add_zero _)).trans (Submodule.map_top _).symm, ← z, ← tail_zero 𝔸.mem, ← tail_zero 𝔸.mem, tail, chains_map]
  refine (ex_mono ?_ ?_).trans (ex_map_le (onChains f 𝔸.h a) ..)
  · rintro _ ⟨⟨v, -, rfl⟩, k⟩
    exact ⟨_, ⟨mem_chains.2 fun _ => ⟨trivial, nofun⟩, k⟩, funext fun T => congr($(fix #T) (v T))⟩
  · rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩; exact ⟨_, ⟨v, m, rfl⟩, (onChains_diff f v).symm⟩

end

structure Link (u : Slide (power M α) (power M κ) t) (e : Slide (power M α) (power M α) 0) (v : Slide (power M β) (power M α) s) (h a : Deg H) (R : ℕ) (δ : ℝ) : Prop where
  nef : IsConvex s.1
  start : IsConvex (a - s - (R + 1) • h).1
  rows {b : Deg H} : IsConvex ((R : ℝ) • h + (b - a)).1 →
    e.app b b ∘ₗ e.app b b = e.app b b ∧ u.app b (b + t) ∘ₗ e.app b b = u.app b (b + t) ∧ v.range.1 b ≤ (e.range ⊓ u.ker).1 b
  len {b : Deg H} : b ∈ ball h a R → dm (e.range.1 b) ≤ dm (v.range.1 b) + dm (u.range.1 (b + t)) + δ

inductive Resolved (h : Deg H) (R : ℕ) (δ : ℝ) : ℕ → ∀ {α κ : Type} {t : Deg H}, Slide (power M α) (power M κ) t → Deg H → Prop
  | zero {α κ : Type} {t a : Deg H} {u : Slide (power M α) (power M κ) t} : Resolved h R δ 0 u a
  | succ {n : ℕ} {α κ β : Type} [Fintype β] {t s a : Deg H} {u : Slide (power M α) (power M κ) t} {e} {v : Slide (power M β) (power M α) s} :
    Link u e v h a R δ → Resolved h R δ n v (a - s) → Resolved h R δ (n + 1) u a

variable {u : Slide (power M α) (power M κ) t} {e : Slide (power M α) (power M α) 0} {v : Slide (power M β) (power M α) s}

theorem Resolved.mono (r : Resolved h R δ n u a) (l : δ ≤ ε) (k : m ≤ n := by omega) : Resolved h R ε m u a := by
  clear * - r l k
  induction r generalizing m with
  | zero => exact Nat.le_zero.1 k ▸ .zero
  | succ i _ ih => obtain _ | m := m; exacts [.zero, .succ ⟨i.1, i.2, i.3, fun p => (i.4 p).trans (by gcongr)⟩ (ih (by omega))]

theorem Link.map (k : Link u e v h a R δ) (p : b ∈ ball h a R) : (e.range.1 b).map (u.app b (b + t)) = u.range.1 (b + t) := by
  rw [e.range_apply (add_zero b), ← LinearMap.range_comp, (k.rows p.1).2.1, u.range_apply rfl]

theorem Link.ex_le [HasLengths M] (k : Link u e v h a R δ) (p : b ∈ ball h a R) : ex ((e.range ⊓ u.ker).1 b) (v.range.1 b) ≤ δ := by
  have : _ = _ - dm ((e.range ⊓ u.ker).1 b) := k.map p ▸ dim_map_eq_sub_dim_inf_ker (u.app b (b + t)) (e.range.1 b)
  linarith only [this, k.len p, ex_of_le (k.rows p.1).2.2]

theorem Link.koszulLength_range_nonpos (𝔸) [Same (Y.all.axes H) 𝔸] (k : Link u e v 𝔸.h a R δ) (sheaf : IsSheaf M) (nef : IsConvex 𝔸.h.1) (p : b ∈ ball 𝔸.h a R) : submoduleKoszulLength 𝔸.cen 𝔸.h e.range b ≤ 0 :=
  have := sheaf.lengths
  koszulDefect_summand_of_regular 𝔸 e ((sheaf.pow α).submoduleKoszulLength_top_eq_zero 𝔸 nef (convex_add (convex_add k.start p.1 rfl) (convex_add k.nef nef rfl))) fun n => (k.rows (convex_add p.1 (convex_nsmul nef n))).1

theorem Resolved.tail_le (𝔸) [Same (Y.all.axes H) 𝔸] (sheaf : IsSheaf M) (nef : IsConvex 𝔸.h.1) {p : ℕ} (r : Resolved 𝔸.h R δ n u a) (eq : p + n = d + 2) (l : m + n * (d + 1) ≤ R)
    (mem : b ∈ ball 𝔸.h a m) : tail (k := d + 1) 𝔸.cen 𝔸.h u.range p (b + t) ≤ n * (2 ^ (d + 1) * δ) := by
  have := sheaf.lengths
  induction n generalizing p α κ t a b with
  | zero => obtain rfl : p = _ := eq; exact tail_last.trans_le (by simp)
  | succ n ih =>
    obtain _ | @⟨_, _, _, β, _, _, s, _, _, e, v, k, r⟩ := r
    rw [add_one_mul] at l
    replace ih := ih (p := p + 1) (b := b - s) r (by omega) (by omega) (ball_congr mem)
    have on {j} (l : j ≤ d + 1) : b + j • 𝔸.h ∈ ball 𝔸.h a R := ball_trans nef mem (ball_step nef l)
    have x := tail_map (z := 𝔸.cen) 𝔸.mem (ofTwistedHom u) e.range p b
    have y := (tail_near (z := 𝔸.cen) (e := 𝔸.h) (inf_le_right (a := v.range) (b := e.range ⊓ u.ker)) (p + 1) b).trans
      (add_le_add (tail_same 𝔸 fun j l => inf_eq_left.2 (k.rows (on l).1).2.2).le (sum_le_card_nsmul _ _ δ fun T _ =>
        have m := on (card_finset_fin_le T); (ex_mono le_rfl (le_inf le_rfl (k.rows m.1).2.2)).trans (k.ex_le m)))
    rw [tail_same 𝔸 (U := GradedSubmodules.map (ofTwistedHom u) e.range) (a := b) (Z := twist u.range _) fun j l => k.map (on l), tail_twisted] at x
    rw [sub_add_cancel] at ih
    refine x.trans ((add_le_add y (k.koszulLength_range_nonpos 𝔸 sheaf nef (ball_mono nef mem))).trans ?_)
    simpa [add_one_mul] using ih

theorem Resolved.isNear (r : Resolved h R δ n u a) (sheaf : IsSheaf M) (nef : IsConvex h.1) (m) (k : d + 2 ≤ n := by omega) (l : m + (d + 2) * (d + 1) ≤ R := by omega) :
    IsNear (GradedSubmodules.mod u.range) h (ball h (a + t) m) ((d + 2) * 2 ^ (d + 1) * δ) := by
  have := sheaf.lengths
  refine isNear_iff.2 ?_
  rintro 𝔸 _ rfl b mem
  simpa [mul_assoc, tail_zero (z := 𝔸.cen) 𝔸.mem] using (r.mono (m := d + 2) le_rfl).tail_le (b := b - t) 𝔸 sheaf nef (zero_add _) l (ball_congr mem)

end FormsAsCovers.Summit.Products.Rough
