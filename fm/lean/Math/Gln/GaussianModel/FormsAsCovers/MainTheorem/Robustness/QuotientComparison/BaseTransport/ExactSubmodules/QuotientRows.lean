import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.BasePreservesSubmodules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.Existence

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Along
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Summit.Model Summit.Model.Over Matrix
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Grand.Limit (Divisors IsConvex)
open Weak (ample)
open Summit.Prime.StrongRankDescent (Stiff Termwise)
open Summit.Prime.Strong (flatten mul_flatten)
open Summit.Prime.Pairs (Leaf)
variable {P K ι : Type} [Divisors P] [OpField K] [Fintype ι] [DecidableEq ι] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {a b Z : Deg H} {ε : ℝ}
local notation "𝐡" => FormsAsCovers.Tests.Space.polar H

section
variable {k : ι → ℕ}

abbrev heap (A : ∀ l, Submodule Kᵐᵒᵖ (Fin (k l) → K)) := (Submodule.pi .univ A).map flatten

theorem flatten_injective : Function.Injective (flatten (K := K) (k := k)) := fun v w e => funext₂ fun l r => by
  simpa only [Summit.Prime.Strong.flatten_apply] using congrFun e ((Summit.Prime.label k).symm ⟨l, r⟩)

theorem flatten_zero {v : ∀ l, Fin (k l) → K} (e : flatten v = 0) (l) : v l = 0 := congrFun (flatten_injective (e.trans (map_zero flatten).symm)) l

theorem heap_img {j : ι → ℕ} (M : ∀ l, Matrix (Fin (k l)) (Fin (j l)) K) : heap (Mx.img <| M ·) = Mx.img (Summit.Prime.diagOf M) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, m, rfl⟩
    choose w e using (m · trivial)
    exact ⟨flatten w, (mul_flatten M w).trans (congrArg _ (funext e))⟩
  rintro _ ⟨v, rfl⟩
  refine ⟨_, fun l _ => ⟨fun r => v ((Summit.Prime.label j).symm ⟨l, r⟩), rfl⟩, (mul_flatten ..).symm.trans (congrArg _ (funext fun _ => congrArg v (Equiv.symm_apply_apply ..)))⟩

theorem Rk_heap {A : ∀ l, Submodule Kᵐᵒᵖ (Fin (k l) → K)} (fg : ∀ l, (A l).FG) : (heap A).FG ∧ Rk (heap A) ⊥ = ∑ l, Rk (A l) ⊥ := by
  choose M e using (exists_img <| fg ·)
  rw [funext e, heap_img]
  exact ⟨fg_img _, by simp only [Mx.Rk_img, Summit.Prime.rk_diagOf]; exact ENNReal.ofReal_sum_of_nonneg fun _ _ => Mx.rk_nonneg _⟩

theorem Rk_pi_le {V : ι → Type} [∀ l, AddCommGroup (V l)] [∀ l, Module Kᵐᵒᵖ (V l)] (A B : ∀ l, Submodule Kᵐᵒᵖ (V l)) :
    Rk (Submodule.pi .univ A) (.pi .univ B) ≤ ∑ l, Rk (A l) (B l) := by
  suffices ∀ s : Finset ι, Rk (s.sup fun l => (A l).map (.single _ V l)) (.pi .univ B) ≤ ∑ l ∈ s, Rk (A l) (B l) by
    simpa only [Finset.sup_univ_eq_iSup, Submodule.iSup_map_single] using this .univ
  intro s
  induction s using Finset.cons_induction with
  | empty => exact (Rk.eq_zero bot_le).le
  | cons l s _ ih =>
    rw [Finset.sup_cons, Finset.sum_cons]
    exact (Rk.sup_le_add ..).trans (add_le_add ((Rk.anti_right ((le_iSup (fun l => (B l).map (.single _ V l)) l).trans Submodule.iSup_map_single_le)).trans (Rk.map_le ..)) ih)

theorem Rk_ker_le {n} (R : Weak.Rows K (ample H) n Y.all.sec) {s} (m : s ∈ Y.all.sec ↑(b - a)) (l : R.dim a ≤ Mx.rk (R.act a b s) + ε) :
    Rk (Mx.img (R.act a a 1) ⊓ (Mx.lin (R.act a b s)).ker) ⊥ ≤ .ofReal ε := by
  have e := Rk.add_of_le (inf_le_left (a := Mx.img (R.act a a 1)) (b := (Mx.lin (R.act a b s)).ker)) bot_le
  nth_rw 1 [inf_comm] at e
  rw [Rk.inf_self, ← Rk.map_bot, map_img, R.mul_one m, Mx.Rk_img, Mx.Rk_img] at e
  exact ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top (e.trans_le ((ENNReal.ofReal_le_ofReal l).trans ENNReal.ofReal_add_le))

theorem eventually_full {n} {R : Weak.Rows K (ample H) n Y.all.sec} (h : Stiff R) (g : ample H a) (z : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ᶠ ρ in 𝓝[>] 0,
    ∀ s ∈ Y.all.sec ↑(a + θ • 𝐡 - a), 1 - ρ ≤ ‖Y.fn s‖ → max (R.dim a) (R.dim (a + θ • 𝐡)) ≤ Mx.rk (R.act a (a + θ • 𝐡) s) + ε := by
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt (div_pos z three_pos) (R.dim a)
  filter_upwards [h.upper g (div_pos z three_pos), self_mem_nhdsWithin] with θ ⟨size, ker⟩ (θ0 : 0 < θ)
  filter_upwards [Ioc_mem_nhdsGT δ0] with ρ ⟨_, le⟩ s m large
  have := h.le_rk ker (Divisors.smul_mem θ0.le H.2) (s := s) (by rwa [add_sub_cancel_left] at m)
  refine max_le ?_ ?_ <;> nlinarith [R.dim_nonneg a]
end

variable {𝕋 : Summit.Near.EvenSiteBaseChange Y} {χ : Change Y.C Y.Fn 𝕋.base.C 𝕋.base.Fn}

structure Stem (T : Leaf H 𝕋 χ) {n} (R : Weak.Rows 𝕋.base.C (ample H) n Y.all.sec) where
  down (a : Deg H) : Matrix (Fin (n a)) (Fin (T.Γ.n a)) 𝕋.base.C
  comm {a b : Deg H} {s} : ample H a → ample H b → s ∈ Y.all.sec ↑(b - a) → down b * T.Γ.R.act a b s = R.act a b s * down a
  odd {a : Deg H} : ample H a → ∀ i j, Lies (.range odd) (down a i j)
  ker {a : Deg H} : ample H a → (Mx.lin (down a) ∘ₗ T.val a).ker ≤ T.X.row a
  top : Stiff T.Γ.R
  stiff : Stiff R

namespace Stem
variable {T : Leaf H 𝕋 χ} {n : Deg H → ℕ} {R : Weak.Rows 𝕋.base.C (ample H) n Y.all.sec} (u : Stem T R)

abbrev app (a) := Mx.lin (u.down a) ∘ₗ T.val a

theorem act (p : ample H a) (q : ample H b) {s} (m : s ∈ Y.all.sec ↑(b - a)) (v) : u.app b (Compare.hit T.V a b s v) = R.act a b s *ᵥ u.app a v := by
  refine (congrArg (u.down b *ᵥ ·) (T.of.comm p q m v).symm).trans ?_
  rw [mulVec_mulVec, u.comm p q m, ← mulVec_mulVec]; rfl

theorem range_le (p : ample H a) : (u.app a).range ≤ Mx.img (R.act a a 1) := by
  rintro _ ⟨v, rfl⟩
  refine ⟨u.app a v, (mulVec_mulVec (T.val a v) (R.act a a 1) (u.down a)).trans ?_⟩
  rw [← u.comm p p (R.one a), ← mulVec_mulVec, (T.of.shows p).fix]; rfl

omit u in
theorem Rk_top (T : Leaf H 𝕋 χ) (p : ample H a) : Rk (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ (T.V.obj a)) ⊥ = .ofReal (T.Γ.R.dim a) := by
  rw [← LinearMap.ker_eq_bot.2 (T.inj p), ← Rk.map_bot, Submodule.map_top, Weak.Rows.dim, ← Mx.Rk_img,
    ← Rk.add_of_le (show (T.val a).range ≤ Mx.img (T.Γ.R.act a a 1) by rintro _ ⟨v, rfl⟩; exact ⟨_, (T.of.shows p).fix v⟩) bot_le, (T.of.shows p).dense, zero_add]

theorem thick (p : ample H a) (z : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ᶠ ρ in 𝓝[>] 0, ∀ s ∈ Y.all.sec ↑(a + θ • 𝐡 - a), 1 - ρ ≤ ‖Y.fn s‖ →
    Rk (u.app (a + θ • 𝐡)).ker ((u.app a).ker.map (Compare.hit T.V a (a + θ • 𝐡) s)) ≤ .ofReal ε := by
  filter_upwards [eventually_full u.top p (half_pos z), eventually_full u.stiff p (half_pos z), self_mem_nhdsWithin] with θ x y θ0
  filter_upwards [x, y] with ρ x y s m large
  have q := (ample H).up p θ0
  rw [← add_halves ε, ENNReal.ofReal_add (half_pos z).le (half_pos z).le]
  refine (leak_rank_ker_map_le (g' := Mx.lin (R.act a _ s)) (LinearMap.ext (u.act p q m))).trans (add_le_add ?_
    ((Rk.mono_left (inf_le_inf_right _ (u.range_le p))).trans (Rk_ker_le R m (le_sup_left.trans (y s m large)))))
  have e := Rk.add_of_le (le_top (a := (Compare.hit T.V a (a + θ • 𝐡) s).range)) bot_le
  rw [Rk_top T q] at e
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans e.le)
  rw [← ENNReal.ofReal_toReal fin, show (Rk (Compare.hit T.V a (a + θ • 𝐡) s).range ⊥).toReal = _ from T.of.reach p q m, add_comm] at e
  exact ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top (e.trans_le ((ENNReal.ofReal_le_ofReal (le_sup_right.trans (x s m large))).trans ENNReal.ofReal_add_le))

theorem fg (p : ample H a) {N} (m : N ∈ [T.X, T.Y]) : ((N.row a).map (u.app a)).FG := by rw [Submodule.map_comp]; exact (T.odd p N m).1.map _

def IsLevel (a b : Deg H) : Prop := T.Γ.R.dim b = T.Γ.R.dim a ∧ Rk (u.app b).range ⊥ = Rk (u.app a).range ⊥ ∧
  ∀ N ∈ [T.X, T.Y], Rk ((N.row b).map (u.app b)) ⊥ = Rk ((N.row a).map (u.app a)) ⊥

variable {u} in
theorem IsLevel.size (h : u.IsLevel a b) (p : ample H a) (q : ample H b) {N} (m : N ∈ [T.X, T.Y]) : Rk (N.row b) ⊥ = Rk (N.row a) ⊥ := by
  have split {a} {A} (l : (u.app a).ker ≤ A) : Rk A ⊥ = Rk (A.map (u.app a)) ⊥ + Rk (u.app a).ker ⊥ := by rw [Rk.map_bot, Rk.add_of_le l bot_le]
  have ker {a} (p : ample H a) : (u.app a).ker ≤ N.row a := by obtain rfl | rfl := List.mem_pair.1 m; exacts [u.ker p, (u.ker p).trans (T.le a)]
  have e := (Rk_top T q).trans (h.1 ▸ Rk_top T p).symm
  rw [split le_top, split le_top, Submodule.map_top, Submodule.map_top, h.2.1] at e
  rw [split (ker p), split (ker q), h.2.2 N m, (ENNReal.add_right_inj finite).1 e]

theorem isLevel_all {𝓑} (big : X.IsBig H) (filled : IsFilled Z 𝓑) (cZ : IsConvex Z.1) (flat : IsFlat (Y := Y) 𝓑 T.Γ.R ∧ IsFlat 𝓑 R) (p : ample H a) {x t : ℝ} (x0 : 0 ≤ x) (le : x ≤ t)
    (h : u.IsLevel a (a + t • Z)) : u.IsLevel a (a + x • Z) := by
  have up {a} {t : ℝ} (p : ample H a) (z : 0 ≤ t) : ample H (a + t • Z) := (ample H).add p (Divisors.smul_mem z cZ)
  have mono (N : Generic.Part T.V) {a} {x : ℝ} (p : ample H a) (x0 : 0 ≤ x) : Rk ((N.row a).map (u.app a)) ⊥ ≤ Rk ((N.row (a + x • Z)).map (u.app _)) ⊥ := by
    refine ENNReal.le_of_forall_pos_le_add fun ε z _ => ?_
    obtain ⟨y, my, full⟩ := exists_monomial big (fun _ : Unit => u.stiff) (fun _ => flat.2) filled cZ x0 (fun _ => p) (NNReal.coe_pos.2 z)
    have mem := Link.Wide.Cone.up (my.2 Y) a
    rw [← Rk.map_add_ker (Mx.lin (R.act a (a + x • Z) (Summit.Transport.fixed Y y))), ← ENNReal.ofReal_coe_nnreal]
    refine add_le_add (Rk.mono_left ?_) ((Rk.mono_left (inf_le_inf_right _ (LinearMap.map_le_range.trans (u.range_le p)))).trans (Rk_ker_le R mem (full ())))
    rintro _ ⟨_, ⟨v, k, rfl⟩, rfl⟩
    exact ⟨_, N.keeps (FormsAsCovers.Tests.Filtration.of_mem ..) k, u.act p (up p x0) mem v⟩
  have same (N : Generic.Part T.V) (e : Rk ((N.row (a + t • Z)).map (u.app _)) ⊥ = Rk ((N.row a).map (u.app a)) ⊥) :=
    ((mono N (up p x0) (sub_nonneg.2 le)).trans_eq (by rwa [add_assoc, ← add_smul, add_sub_cancel])).antisymm (mono N p x0)
  refine ⟨flat.1.dim_eq big (filled.onBase.smul x0) (Divisors.smul_mem x0 cZ) p, ?_, fun N m => same N (h.2.2 N m)⟩
  have := h.2.1
  rw [← Submodule.map_top, ← Submodule.map_top] at this ⊢
  exact same ⊤ this
end Stem

variable {T : ι → Leaf H 𝕋 χ} {n : ι → Deg H → ℕ} {R : ∀ l, Weak.Rows 𝕋.base.C (ample H) (n l) Y.all.sec} (u : ∀ l, Stem (T l) (R l))

theorem total_act {s} (m : s ∈ Y.all.sec ↑(b - a)) (v l) : (Compare.hit (Summit.Prime.Pairs.total T) a b s v l).1 = Compare.hit (T l).V a b s (v l).1 :=
  (congrArg Subtype.val (Summit.Prime.Pairs.pi_act (FormsAsCovers.Tests.Filtration.of_mem ..) v l)).trans (Summit.Prime.Pairs.sub_act (FormsAsCovers.Tests.Filtration.of_mem ..) (T l).Y (v l))

def down : Down (sum Y.all R) (Summit.Prime.Pairs.total T) where
  app a := flatten ∘ₗ .piMap fun l => (u l).app a ∘ₗ ((T l).Y.row a).subtype
  comm p q m := LinearMap.ext fun v => .trans (congrArg flatten (funext fun l => (congrArg ((u l).app _) (total_act m v l)).trans ((u l).act p q m _))) (mul_flatten ..).symm
  thick {a} p ε z := by
    obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt z (Fintype.card ι)
    filter_upwards [eventually_all.2 (u · |>.thick p δ0)] with θ each
    obtain ⟨ρ, each, ρ0⟩ := ((eventually_all.2 each).and self_mem_nhdsWithin).exists
    refine ⟨ρ, ρ0, fun s m large => ?_⟩
    have key := (Rk_pi_le (fun l => ((u l).app (a + θ • 𝐡)).ker.comap ((T l).Y.row _).subtype) fun l => (((u l).app a).ker.map (Compare.hit (T l).V a _ s)).comap ((T l).Y.row _).subtype).trans
      (Finset.sum_le_card_nsmul _ _ _ fun l _ => (Rk.comap_le ..).trans (each l s m large))
    rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul] at key
    refine (key.trans (ENNReal.ofReal_le_ofReal small.le)).trans' (Rk.mono (fun v e l _ => ?_) fun v k => ?_)
    · exact flatten_zero (v := fun l => (u l).app _ (v l).1) e l
    choose w zero e using (k · trivial)
    exact ⟨fun l => ⟨w l, (T l).le a ((u l).ker p (zero l))⟩, (congrArg flatten (funext zero)).trans (map_zero _), funext fun l => Subtype.ext ((total_act m _ l).trans (e l))⟩

variable (T) in
def part (low : Finset ι) (l) : Generic.Part (T l).V := if l ∈ low then (T l).X else (T l).Y

omit [Fintype ι] in
theorem part_mem (low l) : part T low l ∈ [(T l).X, (T l).Y] ∧ part T low l ≤ (T l).Y := by unfold part; split; exacts [⟨by simp, (T l).le⟩, by simp]

abbrev slice (low : Finset ι) (a) := heap fun l => ((part T low l).row a).map ((u l).app a)

theorem map_part {k : ι → ℕ} (f : ∀ l, (T l).V.obj a →ₗ[𝕋.base.Cᵐᵒᵖ] Fin (k l) → 𝕋.base.C) {low} {A : Submodule 𝕋.base.Cᵐᵒᵖ ((Summit.Prime.Pairs.total T).obj a)}
    (h : ∀ v, v ∈ A ↔ ∀ l ∈ low, (v l).1 ∈ (T l).X.row a) :
    A.map (flatten ∘ₗ .piMap fun l => f l ∘ₗ ((T l).Y.row a).subtype) = heap fun l => ((part T low l).row a).map (f l) := by
  refine le_antisymm ?_ ?_ <;> rintro _ ⟨v, m, rfl⟩
  · exact ⟨_, fun l _ => ⟨(v l).1, by unfold part; split; exacts [(h v).1 m l ‹_›, (v l).2], rfl⟩, rfl⟩
  choose w k e using (m · trivial)
  exact ⟨fun l => ⟨w l, (part_mem low l).2 a (k l)⟩, (h _).2 fun l i => by simpa [part, i] using k l, congrArg flatten (funext e)⟩

theorem map_down {low} {A : Submodule 𝕋.base.Cᵐᵒᵖ ((Summit.Prime.Pairs.total T).obj a)} (h : ∀ v, v ∈ A ↔ ∀ l ∈ low, (v l).1 ∈ (T l).X.row a) :
    A.map ((down u).app a) = slice u low a := map_part _ h

theorem same_size (level : ∀ l, (u l).IsLevel a b) (p : ample H a) (q : ample H b) {low : Finset ι} {A : Submodule 𝕋.base.Cᵐᵒᵖ ((Summit.Prime.Pairs.total T).obj a)}
    {B : Submodule 𝕋.base.Cᵐᵒᵖ ((Summit.Prime.Pairs.total T).obj b)} (h : ∀ v, v ∈ A ↔ ∀ l ∈ low, (v l).1 ∈ (T l).X.row a) (k : ∀ v, v ∈ B ↔ ∀ l ∈ low, (v l).1 ∈ (T l).X.row b) :
    Rk B ⊥ = Rk A ⊥ ∧ Rk A ⊥ ≠ ⊤ := by
  have eq {a} (p : ample H a) (A : Submodule 𝕋.base.Cᵐᵒᵖ _) : Rk A ⊥ = Rk (A.map (Summit.Prime.Pairs.chart T a)) ⊥ := by
    rw [Rk.map_bot, LinearMap.ker_eq_bot.2 (Summit.Prime.Pairs.chart_injective T p)]
  rw [eq p A, eq q B, Summit.Prime.Pairs.chart, Summit.Prime.Pairs.chart]
  refine ⟨?_, finite⟩
  rw [map_part _ h, map_part _ k, (Rk_heap fun l => ((T l).odd p _ (part_mem low l).1).1).2, (Rk_heap fun l => ((T l).odd q _ (part_mem low l).1).1).2]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Rk.map_bot, Rk.map_bot, LinearMap.ker_eq_bot.2 ((T l).inj p), LinearMap.ker_eq_bot.2 ((T l).inj q), (level l).size p q (part_mem low l).1]

theorem isKept (low) (cZ : IsConvex Z.1) (p : ample H a) (level : ∀ l, ∀ x ≥ (0 : ℝ), (u l).IsLevel a (a + x • Z)) {x : ℝ} (x0 : 0 ≤ x) :
    IsKept Z (sum Y.all R) (slice u low) a (a + x • Z) ∧ Rk (slice u low (a + x • Z)) ⊥ = Rk (slice u low a) ⊥ := by
  have am {x : ℝ} (z : 0 ≤ x) : ample H (a + x • Z) := (ample H).add p (Divisors.smul_mem z cZ)
  have size {x : ℝ} (z : 0 ≤ x) : Rk (slice u low (a + x • Z)) ⊥ = Rk (slice u low a) ⊥ := by
    rw [(Rk_heap fun l => (u l).fg (am z) (part_mem low l).1).2, (Rk_heap fun l => (u l).fg p (part_mem low l).1).2]
    exact Finset.sum_congr rfl fun l _ => (level l x z).2.2 _ (part_mem low l).1
  refine ⟨fun t t0 => ?_, size x0⟩
  have z := add_nonneg x0 t0.le
  rw [add_assoc, ← add_smul, size z, size x0]
  refine ⟨le_rfl, fun g i s m => ?_⟩
  rintro _ ⟨_, ⟨v, k, rfl⟩, rfl⟩
  refine ⟨_, fun l _ => ?_, (mul_flatten ..).symm⟩
  obtain ⟨w, k, e⟩ := k l trivial
  exact ⟨_, (part T low l).keeps (FormsAsCovers.Tests.Filtration.of_mem ..) k, ((u l).act (by obtain rfl | rfl := List.mem_pair.1 i; exacts [p, am x0]) (am z) m w).trans (congrArg _ e)⟩

end FormsAsCovers.Summit.Robustness.Along
