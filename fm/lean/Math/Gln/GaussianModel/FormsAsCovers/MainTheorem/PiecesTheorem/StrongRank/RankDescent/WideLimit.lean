import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.Relations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.ApproximateSections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Denominators

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Matrix Summit.Model Summit.Model.Over
open Weak (Rows terms ample Degrees)
open Products.Rough (ex dm Finite')

variable {P K L : Type} [Divisors P] [OpField K] [OpField L] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {G : Degrees H} {n : Deg H → ℕ} {a b v : Deg H} {r : ℝ}

local notation "𝐡" => Tests.Space.polar H
local notation "𝕃" => UltraPower (UltraPower (UltraPower K late) late) late

structure Stiff (R : Rows K G n Y.all.sec) : Prop where
  const (a : Deg H) (c) : Mx.rk (R.act a a (Y.const c)) ≤ ‖UltraPower.mk late c‖ * R.dim a
  upper {a : Deg H} {ε : ℝ} : G a → 0 < ε → ∀ᶠ θ : ℝ in 𝓝[>] 0, R.dim (a + θ • 𝐡) ≤ R.dim a + ε ∧ R.Kernels a (θ • 𝐡) ε
  lower {a : Deg H} {ε : ℝ} : G a → 0 < ε → ∀ᶠ θ : ℝ in 𝓝[>] 0, R.dim a ≤ R.dim (a - θ • 𝐡) + ε ∧ R.Kernels (a - θ • 𝐡) (θ • 𝐡) ε

theorem stiff_action {j : Y.C →ₒ K} (A : Weak.Action G j) : Stiff A.R := ⟨fun a c => by
  rw [A.const, Mx.rk_smul (a := A.R.act a a 1) ((lies_ev _).apart (y := A.R.act a a 1) (lies_pi.2 fun i => lies_pi.2 (A.odd_one (A.R.one a) i)) disjoint_halves), rkOf_field, norm_hom,
    j.rank_map]; rfl, A.upper, A.lower⟩

def Termwise (χ : 𝕃 →+* L) (R : Rows K G n Y.all.sec) (W : Rows L G n Y.wideSec) : Prop :=
  ∀ ⦃a b : Deg H⦄ ⦃t⦄, t ∈ terms Y ↑(b - a) → W.act a b (Y.seq t) = (limitMatrix fun q => R.act a b (t q)).map χ

variable {R : Rows K G n Y.all.sec}

namespace Stiff

variable (h : Stiff R)
include h

theorem le_rk {s} (k : R.Kernels a v r) (c : IsConvex v.1) (m : s ∈ Y.all.sec v) : R.dim a * ‖Y.fn s‖ ≤ Mx.rk (R.act a (a + v) s) + r := by
  obtain ⟨z, n, c, l, u⟩ := exists_completion c m
  have o : z * Y.const c ∈ Y.all.sec v := by simpa using Y.all.mul n (Y.const_mem_sec c)
  have := k _ (add_mem m o) u
  grw [R.add (mem_step m a) (mem_step o a), Mx.rk_add_le, ← R.mul' (fun h _ => h) (const_mem_sub c a) (mem_step n a), Mx.rk_mul_le_right, h.const] at this
  linarith [mul_le_mul_of_nonneg_right l (R.dim_nonneg a)]

theorem le_lim {t} (k : R.Kernels a v r) (c : IsConvex v.1) (m : t ∈ terms Y v) (u : IsUnit (Y.seq t)) : R.dim a ≤ Mx.rk (limitMatrix fun q => R.act a (a + v) (t q)) + r := by
  have := le_of_tendsto_of_tendsto' ((tendsto_mk₃ (Y.fn <| t ·)).const_mul (R.dim a)) ((tendsto_limitMatrix _).add_const r) fun q => h.le_rk k c (m q)
  rwa [← seq_apply, isUnit_iff_rank.1 u, mul_one] at this

theorem exists_wide (big : X.IsBig H) (χ : 𝕃 →+* L) : ∃ W, Termwise χ R W := by
  let Z : Rows 𝕃 G n (terms Y) := ⟨fun a b t => limitMatrix fun q => R.act a b (t q), fun m k => .trans (congrArg limitMatrix (funext fun q => R.add (m q) (k q))) (limitMatrix_add ..),
    fun g m k => (limitMatrix_mul₂ ..).symm.trans (congrArg limitMatrix (funext fun q => R.mul g (m q) (k q))),
    fun _ h => (congrArg limitMatrix (funext fun _ => R.off _ h)).trans (Matrix.ext fun _ _ => map_zero mk₃), fun a _ => R.one a⟩
  have dim a : Z.dim a = R.dim a := tendsto_nhds_unique (tendsto_limitMatrix fun _ => R.act a a 1) tendsto_const_nhds
  obtain ⟨W, e⟩ := Rows.IsThick.exists_wide (Z := Z) big ⟨fun {a b β} m z => Mx.rk_eq_zero.1 <| le_antisymm (le_of_forall_pos_le_add fun ε p => by
      by_cases g : G a; swap; rw [Z.off _ (g ·.1), Mx.rk_zero]; positivity
      obtain ⟨θ, ⟨l, k⟩, (y : 0 < θ)⟩ := ((h.lower g (div_pos p three_pos)).and self_mem_nhdsWithin).exists
      obtain ⟨δ, x, lt⟩ := exists_pos_mul_lt (div_pos p three_pos) (R.dim (a - θ • 𝐡))
      obtain ⟨U, c, le⟩ := exists_convex_ge (b - a)
      obtain ⟨η, pos, ann⟩ := exists_annihilator (Y := Y) c (big.smul y).1 (big.smul y).3 x
      refine le_of_tendsto (tendsto_limitMatrix _) (((tendsto_mk₃ (Y.fn <| β ·)).eventually_le_const (u := η) (by rwa [← seq_apply, z, norm_zero])).mono fun q small => ?_)
      obtain ⟨τ, i, large, e⟩ := ann _ (Y.sec_le le (m q)) small
      have mem : τ ∈ Y.all.sec ↑(a - (a - θ • 𝐡)) := by rwa [sub_sub_cancel]
      have frob := rk_frobenius (R.act a b (β q)) (R.act a a 1) (R.act (a - θ • 𝐡) a τ)
      rw [R.mul_one (m q), R.one_mul mem, R.mul g mem (m q), e, Rows.act_zero, Mx.rk_zero, ← Rows.dim] at frob
      have := h.le_rk k (big.smul y).1 i
      rw [sub_add_cancel] at this; nlinarith [R.dim_nonneg (a - θ • 𝐡)]) (Mx.rk_nonneg _),
    fun g p => ((h.upper g p).and self_mem_nhdsWithin).exists.imp fun θ k => ⟨k.2, fun τ m u =>
      (dim _).trans_le (h.le_lim k.1.2 (big.smul k.2).1 m u)⟩,
    fun {a ε} g p => ((h.lower g (half_pos p)).and self_mem_nhdsWithin).exists.imp fun θ k => ⟨k.2, fun τ m u => by
      have := h.le_lim k.1.2 (big.smul k.2).1 m u
      rw [sub_add_cancel] at this
      rw [dim]; dsimp only [Z, Over.lower]; linarith [k.1.1]⟩⟩
  exact ⟨W.map χ, fun _ _ _ m => congrArg (Matrix.map · χ) (e m)⟩

end Stiff

theorem seq_wide (_ : X.IsBig H) {t} (m : t ∈ terms Y v) (c : IsConvex v.1) : Y.seq t ∈ Y.wideSec v := Free.seq_mem m c

theorem exists_hull (big : X.IsBig H) {V : Deg H → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module Lᵐᵒᵖ (V a)] (op : ∀ a b, Y.flat.Fn → V a →ₗ[Lᵐᵒᵖ] V b)
    (mul : ∀ ⦃a b c : Deg H⦄ ⦃s t⦄, ample H b → s ∈ Y.wideSec ↑(b - a) → t ∈ Y.wideSec ↑(c - b) → ∀ v, op b c t (op a b s v) = op a c (t * s) v) (U : ∀ a, Submodule Lᵐᵒᵖ (V a))
    (keeps : ∀ ⦃a b : Deg H⦄ ⦃t⦄, ample H a → ample H b → t ∈ terms Y ↑(b - a) → ∀ v ∈ U a, op a b (Y.seq t) v ∈ U b) : ∃ Z : ∀ a, Submodule Lᵐᵒᵖ (V a),
    (∀ ⦃a b : Deg H⦄ ⦃s⦄, ample H b → s ∈ Y.wideSec ↑(b - a) → ∀ v ∈ Z a, op a b s v ∈ Z b) ∧ ∀ ⦃a⦄, ample H a → (∀ v, (∀ θ > (0 : ℝ), op a (a + θ • 𝐡) 1 v ∈ U _) → v ∈ Z a) ∧
      ∀ S ≤ Z a, S.FG → ∀ θ > (0 : ℝ), ∃ σ ∈ terms Y ↑(θ • 𝐡), IsUnit (Y.seq σ) ∧ S ≤ (U _).comap (op a (a + θ • 𝐡) (Y.seq σ)) := by
  let Good a (S : Set (V a)) := ∀ ⦃c e : Deg H⦄ ⦃w⦄ ⦃θ : ℝ⦄, ample H c → w ∈ Y.wideSec ↑(c - a) → 0 < θ → e = c + θ • 𝐡 →
    ∃ σ ∈ terms Y ↑(e - c), IsUnit (Y.seq σ) ∧ ∀ v ∈ S, op a e (Y.seq σ * w) v ∈ U e
  have seq {c e : Deg H} {t} {θ : ℝ} (m : t ∈ terms Y ↑(e - c)) (p : 0 < θ) (eq : e = c + θ • 𝐡) : Y.seq t ∈ Y.wideSec ↑(e - c) :=
    seq_wide big m (by rw [eq, add_sub_cancel_left]; exact (big.smul p).1)
  have times {a b c : Deg H} {s t} (m : s ∈ Y.wideSec ↑(b - a)) (k : t ∈ Y.wideSec ↑(c - b)) : t * s ∈ Y.wideSec ↑(c - a) := Y.wide.mul_mem_sub m k
  have union {a S T} (x : Good a S) (y : Good a T) : Good a (S ∪ T) := fun c e w θ g m p eq => by
    have mid := (ample H).up g (half_pos p)
    obtain ⟨σ, i, u, x⟩ := x g m (half_pos p) rfl
    obtain ⟨τ, j, u', y⟩ := y (e := e) mid (times m (seq i (half_pos p) rfl)) (half_pos p) (by rw [eq]; module)
    refine ⟨_, Weak.exact_mul i j, _root_.map_mul Y.seq .. ▸ u'.mul u, fun v o => ?_⟩
    rw [_root_.map_mul, mul_assoc]
    exact o.elim (fun o => mul mid (times m (seq i (half_pos p) rfl)) (seq j (half_pos p) (by rw [eq]; module)) v ▸ keeps mid (eq ▸ (ample H).up g p) j _ (x v o)) (y v)
  have less {a S} {T : Set (V a)} (x : Good a S) (l : T ⊆ Submodule.span Lᵐᵒᵖ S) : Good a T := fun c e w θ g m p eq =>
    (x g m p eq).imp fun σ => .imp_right (.imp_right fun k _ o => (Submodule.span_le (p := (U e).comap (op a e _))).2 k (l o))
  have none {a} : Good a ∅ := fun c e w θ _ _ p eq => ⟨1, fun _ => Y.all.one (by simpa [eq] using! (big.smul p).nonneg), by simp, nofun⟩
  refine ⟨fun a => ⟨⟨⟨{v | Good a {v}}, fun x y => less (union x y) (Set.singleton_subset_iff.2 (add_mem (Submodule.subset_span (.inl rfl)) (Submodule.subset_span (.inr rfl))))⟩,
    less none (by simp)⟩, fun c _ x => less x (Set.singleton_subset_iff.2 (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))⟩,
    fun a b s g m v x c e w θ g' k p eq => (x g' (times m k) p eq).imp fun σ ⟨i, u, o⟩ => ⟨i, u, by rintro _ rfl; rw [mul g m (times k (seq i p eq)), mul_assoc]; exact o v rfl⟩,
    fun a g => ⟨fun v x c e w θ g' m p eq => ?_, fun _ l ⟨S, span⟩ θ p => ?_⟩⟩
  · obtain ⟨σ, i, β, j, u, q⟩ := Rows.exists_left big m (half_pos p) rfl
    have z := (big.smul (half_pos p)).nonneg
    have wide := q ▸ times m (seq i (half_pos p) rfl)
    rw [show c + (θ / 2) • 𝐡 - a = e - (a + (θ / 2) • 𝐡) by rw [eq]; module] at j wide
    refine ⟨σ, fun k => Y.sec_le (le_of_le_of_eq (le_add_of_nonneg_right z) (congrArg Subtype.val (show c + (θ / 2) • 𝐡 - c + (θ / 2) • 𝐡 = e - c by rw [eq]; module))) (i k), u, ?_⟩
    rintro _ rfl
    rw [q, ← mul_one (Y.seq β), ← mul ((ample H).up g (half_pos p)) (Y.wide.one (by simpa using! z)) wide]
    exact keeps ((ample H).up g (half_pos p)) (eq ▸ (ample H).up g' p) j _ (x _ (half_pos p))
  subst span
  obtain ⟨σ, i, u, k⟩ := S.finite_toSet.induction_on_subset (motive := fun S _ => Good a S) _ none (fun m _ _ => union (l (Submodule.subset_span m))) g (Y.wide.one_mem_sub a) p rfl
  exact ⟨σ, by simpa using i, u, Submodule.span_le.2 (mul_one (Y.seq σ) ▸ k)⟩

end FormsAsCovers.Summit.Prime.StrongRankDescent
