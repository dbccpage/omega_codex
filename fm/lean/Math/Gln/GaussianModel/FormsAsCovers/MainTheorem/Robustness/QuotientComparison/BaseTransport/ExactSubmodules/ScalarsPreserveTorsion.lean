import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.RowImages
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Summands.TorsionFree

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Along
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Summit.Model Summit.Model.Over Matrix
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Weak (ample)
open Summit.Prime.Pairs (Leaf)
variable {P : Type} [Grand.Limit.Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {a b : Deg H} {𝕋 : Summit.Near.EvenSiteBaseChange Y}
  {χ : Change Y.C Y.Fn 𝕋.base.C 𝕋.base.Fn} {T : Leaf H 𝕋 χ} {n : Deg H → ℕ} {R : Weak.Rows 𝕋.base.C (ample H) n Y.all.sec}

theorem IsScalar.smul_mem {K α : Type} [OpField K] [Fintype α] [DecidableEq α] {Z : Set K} {S U} (h : IsScalar (α := α) Z S U) (few : S.Countable) {z : K} (l : Lies (even '' Sᶜ) z) :
    ∀ v ∈ U, z • v ∈ U := by
  obtain ⟨N, on, eq⟩ := h.stays.liesOn few h.fg
  obtain rfl := eq.trans ((le_of_zero h.fg ((Rk.closure_left ..).trans (Rk.eq_zero le_rfl))).antisymm (Rk.le_closure _))
  rintro _ ⟨v, rfl⟩
  exact ⟨_, commute_mulVec (fun i j => (l.apart (on i j) (Set.disjoint_left.2 (by rintro _ ⟨t, n, rfl⟩; simpa using n))).commute) v⟩

theorem Rk_of_off {K V W : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W] {f : V →ₗ[Kᵐᵒᵖ] W} (h : Exact.off Rk f = 0) :
    Rk (⊤ : Submodule Kᵐᵒᵖ W) ⊥ = Rk (⊤ : Submodule Kᵐᵒᵖ V) ⊥ := by
  obtain ⟨x, y⟩ := add_eq_zero.1 h
  rw [← Rk.add_of_le (le_top (a := f.range)) bot_le, ← Rk.add_of_le (le_top (a := f.ker)) bot_le, x, y, add_comm, ← Rk.map_bot, Submodule.map_top]

theorem IsScalar.inf_comap {K α β : Type} [OpField K] [Fintype α] [Fintype β] {Z : Set K} {S U V} (h : IsScalar (α := α) Z S U) (k : IsScalar (α := β) Z S V) {M : Matrix β α K}
    (q : ∀ i j, IsWellBehaved Z (M i j)) : IsScalar Z S (U ⊓ V.comap (Mx.lin M)) := by
  refine ⟨QuaternionForms.Saturated.fg_inf (fun _ e => Submodule.map_le_iff_le_comap.1 (le_of_zero k.fg ((Rk.map_left ..).trans e))) h.fg,
    fun g fix v m => ⟨h.stays g fix v m.1, Set.mem_of_eq_of_mem (s := (V : Set (β → K))) (funext fun i => ?_) (k.stays g fix _ m.2)⟩,
    fun z mem v m => ⟨h.keeps z mem v m.1, Set.mem_of_eq_of_mem (s := (V : Set (β → K))) (funext fun i => ?_) (k.keeps z mem _ m.2)⟩⟩ <;>
    simp only [Mx.lin_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Finset.smul_sum] <;> refine Finset.sum_congr rfl fun j _ => ?_
  · rw [smul_mul', (q i j).1.fixed (g := spare g) (by rintro _ ⟨t, rfl⟩; simp)]
  exact ((q i j).2 z mem).symm.left_comm _

namespace Stem
variable (u : Stem T R) (𝒯 : Set (Deg H))

abbrev clean : Stem (T.clean 𝒯) R := ⟨u.down, u.comm, u.odd, fun p => (u.ker p).trans (T.le_torsion 𝒯 _), u.top, u.stiff⟩

theorem mem_torsion (p : ample H a) {v} (m : v ∈ T.Y.row a) :
    v ∈ (T.torsion 𝒯).row a ↔ ∀ b ∈ 𝒯, ample H b → ∀ s ∈ Y.all.sec ↑(b - a), R.act a b s *ᵥ u.app a v ∈ (T.X.row b).map (u.app b) :=
  Leaf.mem_torsion.trans <| (and_iff_right m).trans <| forall₅_congr fun b _ q s k => by
    rw [← u.act p q k, ← Submodule.mem_comap (f := u.app b), Submodule.comap_map_eq_self (u.ker q)]

theorem isScalar_clean {Z} (p : ample H a) (h : ∀ b, ample H b → ∀ N ∈ [T.X, T.Y], IsScalar Z ∅ ((N.row b).map (u.app b)))
    (smul : ∀ {a b : Deg H} {s} (g : 𝔖), s ∈ Y.all.sec ↑(b - a) → R.act a b (g • s) = spare g • R.act a b s)
    (comm : ∀ z ∈ Z, ∃ S : Set Site, S.Countable ∧ ∀ b, ample H b → ∀ s ∈ Y.all.sec ↑(b - a), Lies Sᶜ s → ∀ i j, Commute z (R.act a b s i j)) (S) :
    IsScalar Z S (((T.torsion 𝒯).row a).map (u.app a)) := by
  have inv : Weak.Invariant (((T.torsion 𝒯).row a).map (u.app a)) := by
    rw [Submodule.map_comp]; rintro g _ ⟨v, m, rfl⟩
    exact ⟨_, ((T.clean 𝒯).odd p _ List.mem_cons_self).2 g v m, Summit.Prime.Inner.Folding.spare_mulVec (u.odd p) g v⟩
  refine ⟨(u.clean 𝒯).fg p List.mem_cons_self, fun g _ => inv g, fun z i v m => ?_⟩
  obtain ⟨⟨w, top, e⟩, S, few, comm⟩ := And.intro ((h a p T.Y (by simp)).keeps z i v (Submodule.map_mono inf_le_left m)) (comm z i)
  refine ⟨w, (u.mem_torsion 𝒯 p top).2 fun b late q s k => ?_, e⟩
  obtain ⟨⟨V, count, l⟩, low⟩ := And.intro (exists_lies s) (h b q T.X (by simp))
  refine e ▸ keeps_fresh inv (low.stays · nofun) low.fg few count (low.keeps z i) (fun _ ⟨v, m, e⟩ => e ▸ (u.mem_torsion 𝒯 p m.1).1 m b late q s k) (fun γ far x y => ?_) m
  rw [← smul_inv_smul γ s, smul γ (Y.hasSwaps.copy _ k)]
  exact (comm b q _ (Y.hasSwaps.copy γ⁻¹ k) ((l.image γ⁻¹).mono (by rintro _ ⟨t, n, rfl⟩ o; exact far _ o (by simpa using n))) x y).map (MulSemiringAction.toRingHom 𝔖 𝕋.base.C (spare γ))

variable {u} in
theorem IsLevel.clean (h : u.IsLevel a b) (p : ample H a) (q : ample H b) (e : Rk (T.Y.row b) ((T.torsion 𝒯).row b) = Rk (T.Y.row a) ((T.torsion 𝒯).row a)) :
    (u.clean 𝒯).IsLevel a b := by
  have top := h.2.2 T.Y (by simp)
  refine ⟨h.1, h.2.1, List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 top⟩⟩
  have eq {a} (p : ample H a) : Rk (T.Y.row a) ((T.torsion 𝒯).row a) = Rk ((T.Y.row a).map (u.app a)) (((T.torsion 𝒯).row a).map (u.app a)) := by
    rw [Rk.map_left, Submodule.comap_map_eq_self ((u.clean 𝒯).ker p)]
  have split (a) := Rk.add_of_le (Submodule.map_mono (f := u.app a) ((T.clean 𝒯).le a)) bot_le
  rw [eq p, eq q] at e
  exact (ENNReal.add_right_inj finite).1 (((congrArg (· + _) e.symm).trans (split b)).trans (top.trans (split a).symm))

def Marks (u : Stem T T.Γ.R) (Z : Set 𝕋.base.C) {x y} (r : T.Row x y a) : Prop := u.app a = T.val a ∧ (∀ i j, IsWellBehaved Z (r.down i j)) ∧ ∀ i j, IsWellBehaved Z (r.col i j)

end Stem

theorem IsScalar.hit {ι : Type} [Fintype ι] [DecidableEq ι] {T : ι → Leaf H 𝕋 χ} {n : ι → _} {R : ∀ l, Weak.Rows 𝕋.base.C (ample H) (n l) Y.all.sec} {Z S U s} (u : ∀ l, Stem (T l) (R l))
    (h : IsScalar Z S (Submodule.map ((down u).app a) U)) (mem : s ∈ Y.all.sec ↑(b - a))
    (k : ∀ l, ∃ M : Matrix _ _ _, (∀ i j, IsWellBehaved Z (M i j)) ∧ ∀ v, (u l).app b (Compare.hit (T l).V a b s v) = M *ᵥ (u l).app a v) :
    IsScalar Z S ((U.map (Compare.hit (Summit.Prime.Pairs.total T) a b s)).map ((down u).app b)) := by
  choose M quiet eq using k
  convert h.map (Summit.Prime.diagOf_entry (x := M) _ ⟨.of_fixed smul_zero, fun _ _ => .zero_right _⟩ quiet) using 1
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  exact congrArg (Submodule.map · U) (LinearMap.ext fun v => .trans (congrArg Summit.Prime.Strong.flatten
    (funext fun l => (congrArg ((u l).app _) (total_act mem v l)).trans (eq l _))) (Summit.Prime.Strong.mul_flatten ..).symm)

theorem IsScalar.relation {ι : Type} [Fintype ι] [DecidableEq ι] {T : ι → Leaf H 𝕋 χ} {Z S V} {x y : ι → 𝕋.base.C}
    (h : IsScalar Z S V) (u : ∀ l, Stem (T l) (T l).Γ.R) (r : ∀ l, (T l).Row (x l) (y l) a) (top : IsScalar Z S (slice u ∅ a)) (k : ∀ l, (u l).Marks Z (r l)) :
    IsScalar Z S ((Summit.Prime.Pairs.relation r V).map ((down u).app a)) := by
  have key := top.inf_comap (h.cols (k · |>.2.2)) (Summit.Prime.diagOf_entry (x := (r · |>.down)) _ ⟨.of_fixed smul_zero, fun _ _ => .zero_right _⟩ (k · |>.2.1))
  have eq : Mx.lin (Summit.Prime.diagOf (r · |>.down)) ∘ₗ (down u).app a = Summit.Prime.Strong.flatten ∘ₗ Summit.Prime.Pairs.quotientRowMaps r := LinearMap.ext fun v =>
    (Summit.Prime.Strong.mul_flatten (r · |>.down) fun l => (u l).app a (v l).1).trans
      (congrArg Summit.Prime.Strong.flatten (funext fun l => congrArg ((r l).down *ᵥ ·) (LinearMap.congr_fun (k l).1 (v l).1)))
  rwa [← map_down (A := ⊤) u (by simp), Submodule.map_inf_eq_map_inf_comap, top_inf_eq, ← Submodule.comap_comp, eq, Submodule.comap_comp,
    show Submodule.map (Along.cols (r · |>.col)) V = (V.map (Summit.Prime.Pairs.cols r)).map Summit.Prime.Strong.flatten from Submodule.map_comp ..,
    Submodule.comap_map_eq_of_injective flatten_injective] at key

end FormsAsCovers.Summit.Robustness.Along
