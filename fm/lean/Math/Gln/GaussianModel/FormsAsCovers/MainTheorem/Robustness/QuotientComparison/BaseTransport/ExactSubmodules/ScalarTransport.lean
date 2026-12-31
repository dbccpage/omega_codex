import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.QuotientRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Degrees.CellOrder

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Along
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Summit.Model Summit.Model.Over Matrix
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Grand.Limit (Divisors IsConvex)
open Weak (ample)
open Summit.Prime.StrongRankDescent (Stiff Termwise)
open Summit.Prime.Strong (flatten mul_flatten)
open Summit.Prime.Pairs (Leaf toHalf Stays)
variable {P P₀ ι : Type} [Divisors P] [Divisors P₀] [Fintype ι] [DecidableEq ι] {d d₀ : ℕ} {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {H : (convex P).Convex} {a b Z : Deg H}
  {ε : ℝ} {𝕋 : Summit.Near.EvenSiteBaseChange X.self} {χ : Change X.self.C X.self.Fn 𝕋.base.C 𝕋.base.Fn} {T : ι → Leaf H 𝕋 χ} {n : ι → Deg H → ℕ}
  {R : ∀ l, Weak.Rows 𝕋.base.C (ample H) (n l) X.self.all.sec} (u : ∀ l, Stem (T l) (R l)) (side : ι → Bool)

def free (S₀ : Subring X.self.Fn) (taken : Set Site) : Submonoid X.self.Fn := (S₀ ⊓ lying X.self.Fn takenᶜ).toSubmonoid

theorem mem_side {j v} : v ∈ ((toHalf T side j).app a).hom.ker ↔ ∀ l ∈ ({l | side l = j} : Finset ι), (v l).1 ∈ (T l).X.row a :=
  (Summit.Prime.Pairs.mem_ker T side).trans (by simp)

theorem ker_down (p : ample H a) {v} (m : v ∈ ((down u).app a).ker) (l) : (v l).1 ∈ (T l).X.row a :=
  (u l).ker p (flatten_zero (v := fun l => (u l).app _ (v l).1) m l)

set_option maxHeartbeats 1600000 in
theorem exists_baseSurjectionDatum_scalars {O : Compare.Order X H} {rows : Set (Deg H)} {U : ∀ a, Submodule 𝕋.base.Cᵐᵒᵖ ((Summit.Prime.Pairs.total T).obj a)}
    {k : Deg H → ℕ} {val : ∀ a, (Summit.Prime.Pairs.total T).obj a →ₗ[𝕋.base.Cᵐᵒᵖ] Fin (k a) → 𝕋.base.C}
    (chart : ∀ a S (U : Submodule _ ((Summit.Prime.Pairs.total T).obj a)), Compare.LiesOn S (U.map (Summit.Prime.Pairs.chart T a)) → Compare.LiesOn S (U.map (val a)))
    {pull S₀ 𝓒} {f : X₀.Lower X pull} (big : X.IsBig H) (base : IsBase (Y := X.self) O.Z f S₀ 𝓒) (flat : ∀ l, IsFlat (exps f 𝓒) (R l)) (few : O.taken.Countable) (am : ample H O.p)
    (mem : ∀ g ∈ O.base, Summit.Transport.ground X.self g ∈ S₀)
    (smul : ∀ l {a b : Deg H} {s} (g : 𝔖), s ∈ X.self.all.sec ↑(b - a) → (R l).act a b (g • s) = spare g • (R l).act a b s)
    (each : ∀ a ∈ rows, ample H a ∧ (∀ l, ∀ x ≥ (0 : ℝ), (u l).IsLevel a (a + x • O.Z)) ∧
      ((toHalf T side true).app a).hom.ker ⊓ ((toHalf T side false).app a).hom.ker ≤ U a ∧ letI V := (U a).map ((down u).app a); Stays O.taken V ∧
      ∀ W : ∀ l, _, (∀ l, Termwise (.id _) (R l) (W l)) → ∀ b : Deg H, IsConvex (b - a).1 → a.1 ≤ b.1 → ∀ A ∈ insert V (Set.range (slice u · a)),
        IsLinear (a := a) (free S₀ O.taken) (sum X.self.wide W) A b) :
    ∃ V, Compare.BaseSurjectionDatum val (fun j a => ((toHalf T side j).app a).hom.ker) U rows O V := by
  choose W seq using fun l => (u l).stiff.exists_wide big (.id _)
  have top (a) : ((down u).app a).range = slice u ∅ a := (Submodule.map_top _).symm.trans (map_down u (by simp))
  choose low level kers stays linear using each
  refine Feeds.exists_baseSurjectionDatum (S := free S₀ O.taken) (W := sum X.self.wide W) (u := down u) ⟨big, stiff_sum (u · |>.stiff), termwise_sum seq, ⟨base.cvx, am, low⟩, 
    fun g m l => ⟨mem g m, (Summit.Transport.ground X.self).lies_iff.2 l⟩,
    fun g m => (congrArg _ (funext (smul · g m))).trans (Summit.Prime.diagOf_map _ (smul_zero (spare g))).symm, fun g fix => ⟨fun s m => ⟨base.has.copy g m.1,
      lies_smul_iff.2 (Lies.mono m.2 fun t n k => n (g.injective (fix _ k) ▸ k))⟩, fun a m => stays a m g fix⟩, fun {b V} q fg k => chart _ _ _ ?_,
    fun j p v m => (mem_side side).2 fun l _ => ker_down u p m l, kers, ?_⟩
  · refine Summit.Prime.Pairs.liesOn_chart T q few (fun A e => Submodule.map_le_iff_le_comap.1 (le_of_zero fg (le_zero_iff.1
      (((Rk.anti_right (Submodule.map_comap_le ..)).trans (Rk.map_le ..)).trans e.le)))) fun g fix v m w e => Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (funext fun r => ?_) (k g fix _ m))
    exact congrFun ((congrArg ((u _).down b *ᵥ ·) (e _)).trans (Summit.Prime.Inner.Folding.spare_mulVec ((u _).odd q) g _)) _
  rintro a m x x0 _ rfl
  have cZ : IsConvex (x • O.Z).1 := Divisors.smul_mem x0.le base.cvx
  have q := (ample H).add (low a m) cZ
  replace linear := linear a m W seq (a + x • O.Z) (by rwa [add_sub_cancel_left]) (le_add_of_nonneg_right (smul_nonneg x0.le base.bounded.choose_spec.2.1))
  have carries (s) := have kept := isKept u s base.cvx (low a m) (level a m) x0.le
    base.carries big (u · |>.stiff) seq flat few (S := free S₀ O.taken) (fun _ => And.intro) (low a m) x0.le kept.1 (linear _ (.inr ⟨s, rfl⟩))
      (Rk_heap fun l => (u l).fg q (part_mem s l).1).1
      ((Submodule.map_mono (Submodule.pi_mono fun l _ => LinearMap.map_le_range.trans ((u l).range_le q))).trans (heap_img _).le) kept.2.le
  simp only [top, map_down u fun _ => mem_side side]
  exact ⟨linear _ (.inl rfl), hasInjective_sum big (u · |>.stiff) seq (low a m) flat base.hasMatrices few (fun _ => And.intro) cZ (base.isFilled.onBase.smul x0.le),
    (same_size u (level a m · x x0.le) (low a m) q (low := ∅) (by simp) (by simp)).1, carries _, fun _ => carries _⟩

theorem off_level {K V W : Type} [OpField K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W] (f : V →ₗ[Kᵐᵒᵖ] W)
    (h : Rk (⊤ : Submodule Kᵐᵒᵖ W) ⊥ = Rk (⊤ : Submodule Kᵐᵒᵖ V) ⊥) (fin : Rk (⊤ : Submodule Kᵐᵒᵖ V) ⊥ ≠ ⊤) : Rk ⊤ f.range = Rk f.ker ⊥ := by
  rw [← Rk.add_of_le (le_top (a := f.range)) bot_le, ← Rk.add_of_le (le_top (a := f.ker)) bot_le, add_comm, ← Rk.map_bot, Submodule.map_top] at h
  exact (ENNReal.add_right_inj (ne_top_of_le_ne_top fin (by rw [← Submodule.map_top, Rk.map_bot]; exact Rk.anti_right bot_le))).1 h

theorem side_level (level : ∀ l, (u l).IsLevel a b) (p : ample H a) (q : ample H b) (j) :
    Rk (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((Summit.Prime.Pairs.half T side j).obj b)) ⊥ = Rk (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((Summit.Prime.Pairs.half T side j).obj a)) ⊥ := by
  have same := (same_size u level p q (low := ∅) (A := ⊤) (B := ⊤) (by simp) (by simp)).1
  have split (a) : Rk (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((Summit.Prime.Pairs.half T side j).obj a)) ⊥ + Rk ((toHalf T side j).app a).hom.ker ⊥ =
      Rk (⊤ : Submodule 𝕋.base.Cᵐᵒᵖ ((Summit.Prime.Pairs.total T).obj a)) ⊥ := by
    rw [← LinearMap.range_eq_top.2 (Summit.Prime.Pairs.toHalf_onto T side j), ← Submodule.map_top, Rk.map_bot, Rk.add_of_le le_top bot_le]
  obtain ⟨low, small⟩ := same_size u level p q (fun _ => mem_side side (j := j)) fun _ => mem_side side
  rw [← split, ← split, low] at same
  exact (ENNReal.add_left_inj small).1 same

theorem moves (level : ∀ l, (u l).IsLevel a b) (p : ample H a) (q : ample H b) {y} (mem : y ∈ X.self.all.sec ↑(b - a)) (z : 0 ≤ ε)
    (full : ∑ l, (T l).Γ.R.dim a ≤ ∑ l, Mx.rk ((T l).Γ.R.act a b y) + ε) : Exact.off Rk (Compare.hit (Summit.Prime.Pairs.total T) a b y) ≤ .ofReal (ε + ε) := by
  obtain ⟨same, fin⟩ := same_size u level p q (low := ∅) (A := ⊤) (B := ⊤) (by simp) (by simp)
  have ker : Rk (Compare.hit (Summit.Prime.Pairs.total T) a b y).ker ⊥ ≤ .ofReal ε := by
    rw [← LinearMap.ker_eq_bot.2 (Summit.Prime.Pairs.chart_injective T p), ← Rk.map_bot]
    refine (Rk.mono_left ?_).trans (Rk_ker_le (sum X.self.all (T · |>.Γ.R)) mem (by simpa only [Weak.Rows.dim, Summit.Prime.rk_diagOf] using full))
    rintro _ ⟨v, e, rfl⟩
    refine ⟨⟨_, (mul_flatten _ _).trans (congrArg flatten (funext fun l => ((T l).of.shows p).fix (v l).1))⟩, ?_⟩
    have zero (l) : (T l).Γ.R.act a b y *ᵥ (T l).val a (v l).1 = 0 :=
      ((T l).of.comm p q mem _).trans ((congrArg ((T l).val b) ((total_act mem v l).symm.trans (congrArg Subtype.val (congrFun (LinearMap.mem_ker.1 e) l)))).trans ((T l).val b).map_zero)
    exact (mul_flatten (T · |>.Γ.R.act a b y) fun l => (T l).val a (v l).1).trans (funext fun _ => congrFun (zero _) _)
  exact (add_le_add ker ((off_level _ same fin).trans_le ker)).trans (ENNReal.ofReal_add z z).ge

theorem exists_moves {𝓑} (big : X.IsBig H) (filled : IsFilled Z 𝓑) (cZ : IsConvex Z.1) (flat : ∀ l, IsFlat (Y := X.self) 𝓑 (T l).Γ.R) {rows : Finset (Deg H)}
    (level : ∀ a ∈ rows, ample H a ∧ ∀ l, ∀ x ≥ (0 : ℝ), (u l).IsLevel a (a + x • Z)) {x : ℝ} (x0 : 0 ≤ x) (z : 0 < ε) :
    ∃ y ∈ Link.monomials X ↑(x • Z), ∀ a ∈ rows, ∀ t ≥ (0 : ℝ),
      Exact.off Rk (Compare.hit (Summit.Prime.Pairs.total T) (a + t • Z) (a + t • Z + x • Z) (Summit.Transport.fixed _ y)) ≤ .ofReal ε := by
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt (half_pos z) (2 * Fintype.card ι)
  obtain ⟨y, my, first⟩ := exists_monomial big (fun l : ι × rows => (u l.1).top) (flat ·.1) filled cZ x0 (fun l => (level _ l.2.2).1) δ0
  refine ⟨y, my, fun a m t t0 => ?_⟩
  obtain ⟨w, e⟩ : ∃ w : Subring.center X.self.Ring, w.1 = Summit.Transport.fixed _ y := ⟨⟨_, Degrees.monomials_central my⟩, rfl⟩
  rw [← e]
  obtain ⟨p, level⟩ := level a m
  have up {a} {t : ℝ} (p : ample H a) (z : 0 ≤ t) : ample H (a + t • Z) := (ample H).add p (Divisors.smul_mem z cZ)
  have step {v : Deg H} {y} (k : y ∈ Link.monomials X v) (a : Deg H) := Link.Wide.Cone.up (k.2 X.self) a
  obtain ⟨v, mv, second⟩ := exists_monomial big (u · |>.top) flat filled cZ t0 (fun _ => up p x0) δ0
  refine add_halves ε ▸ moves u (fun l => ?_) (up p t0) (up (up p t0) x0) (e ▸ step my _) (half_pos z).le
    ((Finset.sum_le_sum (g := fun l => Mx.rk ((T l).Γ.R.act (a + t • Z) (a + t • Z + x • Z) w) + 2 * δ) fun l _ => ?_).trans (by simp [Finset.sum_add_distrib]; linarith only [small]))
  · obtain ⟨i, j⟩ := And.intro (level l t t0) (level l _ (add_nonneg t0 x0))
    rw [add_assoc, ← add_smul]; exact ⟨j.1.trans i.1.symm, j.2.1.trans i.2.1.symm, fun N k => (j.2.2 N k).trans (i.2.2 N k).symm⟩
  have key := Summit.Model.rk_frobenius ((T l).Γ.R.act (a + x • Z) (a + x • Z + t • Z) (Summit.Transport.fixed _ v)) ((T l).Γ.R.act (a + x • Z) _ 1) ((T l).Γ.R.act a _ w)
  rw [Weak.Rows.mul_one _ (step mv _), Weak.Rows.one_mul _ (e ▸ step my a), Weak.Rows.mul _ (up p x0) (e ▸ step my a) (step mv _), Subring.mem_center_iff.1 w.2] at key
  have last : Mx.rk ((T l).Γ.R.act a (a + x • Z + t • Z) (w.1 * Summit.Transport.fixed X.self v)) ≤ Mx.rk ((T l).Γ.R.act (a + t • Z) (a + t • Z + x • Z) w) := by
    rw [add_right_comm, ← Weak.Rows.mul _ (up p t0) (step mv a) (e ▸ step my _)]; exact Mx.rk_mul_le_left ..
  have same := (level l t t0).1
  replace first : (T l).Γ.R.dim a ≤ Mx.rk ((T l).Γ.R.act a (a + x • Z) w) + δ := e ▸ first (l, ⟨a, m⟩)
  simp only [Weak.Rows.dim] at first second same ⊢
  linarith only [key, last, first, second l, same]

end FormsAsCovers.Summit.Robustness.Along
