import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Flat.Action
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Flat.NoCommonZero
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.SectionRanks

noncomputable section
namespace FormsAsCovers.Summit.Model.Over
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Matrix MulOpposite Tests.Filtration
open scoped ENNReal

local notation "I" => ℕ × ℕ × ℕ

variable {P α β : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} (M : I → Y.Mod H) {a b g v : Deg H} [Fintype α] [Fintype β] {r : ℝ}

structure Flat where
  n : Deg H → ℕ
  ι (q : I) (a : Deg H) : (M q).obj a →ₗ[Y.Cᵐᵒᵖ] Fin (n a) → Y.C
  term : I → Matrices Y.all Y.C n
  of (q : I) : (term q).IsMatrixModel (M q) (ι q)
  even {q : I} {a : Deg H} : IsOver (M q) a → ∀ c v, ι q a (mul (M q) a a (Y.const c) v) = ev (UltraPower.mk late c) • ι q a v
  limit : Matrices Y.wide Y.flat.C n
  act_seq {a b : Deg H} {s : I → Y.Ring} : (∀ q, s q ∈ Y.all.sec ↑(b - a)) → limit.act a b (Y.seq s) = limitMatrix fun q => (term q).act a b (s q)

variable {M}

theorem nonempty_flat (big : X.IsBig H) (bound : ∀ a, ∃ n : ℕ, ∀ q, elen ((M q).obj a) ≤ n) (thick : AreUniformlyThick tripleUltrafilter M) : Nonempty (Flat M) := by
  choose n l using bound
  have this (q a) : ∃ ι : (M q).obj a →ₗ[Y.Cᵐᵒᵖ] Fin (n a) → Y.C, Rk ι.ker ⊥ = 0 ∧ (IsOver (M q) a → IsEven (fun c => mul (M q) a a (Y.const c)) (UltraPower.mk late) ι) := by
    by_cases h : IsOver (M q) a
    · obtain ⟨_, _, h⟩ := h
      exact (IsEven.shrink (ρ := fun c => mul (M q) a a (Y.const c)) h (UltraPower.mk_surjective late) (l a q)).imp fun _ h => ⟨h.1, fun _ => h⟩
    · exact (exists_embedding (l a q)).imp fun _ z => ⟨z, (h · |>.elim)⟩
  choose ι z even using this
  choose R of using fun q => exists_matrices (z q)
  refine (exists_wide (R := R) big fun a δ τ m u => ?_).elim fun L e => ⟨n, ι, R, of, fun h => (even _ _ h).2, L, e⟩
  refine Tendsto.congr (f₁ := fun q => loss (M q) (lower a (δ.1 q)) a (τ q)) (fun q => ?_) (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_)
  · have fin a := ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (l a q)
    rw [loss_eq (fin _) (fin _), ← reach_one, ← reach_one, (of q).reach (m q), (of q).reach (Y.all.one_mem_sub _), (of q).reach (Y.all.one_mem_sub _)]
  obtain ⟨θ, z, k⟩ := thick a ε p
  filter_upwards [k, δ.2.2.eventually_le_const z, (tendsto_mk₃ (Y.fn <| τ ·)).eventually_const_le ((sub_lt_self 1 z).trans_eq (isUnit_iff_rank.1 u).symm)] with q k x y
  exact (Real.dist_0_eq_abs _).trans_le ((abs_of_nonneg (loss_nonneg ..)).trans_le (k _ ⟨δ.2.1 q, x⟩ _ (by simpa using! m q) y))

namespace Flat
variable (L : Flat M)

abbrev wide := L.limit.module

abbrev mod : Y.flat.Mod H := (Y.flatMap H).res L.wide

abbrev old := (Y.constantSectionMap H).res L.wide

theorem mul_apply {s} (m : s ∈ Y.flat.all.sec ↑(b - a)) (v : L.mod.obj a) : (mul L.mod a b s v).1 = L.limit.act a b (Y.flat.fn s) *ᵥ v.1 :=
  congr(($((Y.flatMap H).res_act L.wide m) v).1).trans (L.limit.of_module.comm (fn_mem_wideSec m) v).symm

include L in
theorem finite (q a) : elen ((M q).obj a) ≠ ∞ := show Rk ⊤ ⊥ ≠ ∞ by rw [← Rk.range_add_ker (L.ι q a), ((L.of q).shows a).ker]; simp

theorem limitMatrix_mulVec₂ {K : Type} [OpField K] (T : I → Matrix β α K) (v : I → α → K) : limitMatrix T *ᵥ (fun j => mk₃ (v · j)) = fun i => mk₃ fun q => (T q *ᵥ v q) i :=
  funext fun i => congr($((limitMatrix_mul₂ T fun q => replicateCol Unit (v q)).symm) i ())

theorem act_mk₃ {s : I → Y.Ring} (m : ∀ q, s q ∈ Y.all.sec ↑(b - a)) (v : ∀ q, (M q).obj a) :
    L.limit.act a b (Y.seq s) *ᵥ (fun j => mk₃ fun q => L.ι q a (v q) j) = fun j => mk₃ fun q => L.ι q b (mul (M q) a b (s q) (v q)) j := by
  rw [L.act_seq m, limitMatrix_mulVec₂ _ fun q => L.ι q a (v q)]; simp only [(L.of _).comm (m _)]

def lim (a : Deg H) : (∀ q, (M q).obj a) →+ L.mod.obj a := .mk' (fun v => ⟨fun j => mk₃ fun q => L.ι q a (v q) j, fun j => mk₃ fun q => L.ι q a (v q) j, by
    simpa only [map_one, Pi.one_apply, mul, sub_self, of_one, GrMod.act_one] using! L.act_mk₃ (s := 1) (fun _ => Y.all.one_mem_sub a) v⟩)
  fun _ _ => Subtype.ext (funext fun _ => .trans (congrArg mk₃ (funext fun _ => by simp)) (map_add mk₃ ..))

theorem val_lim (v) : (L.lim a v).1 = fun j => mk₃ fun q => L.ι q a (v q) j := rfl

theorem act_lim {s : I → Y.Ring} (m : ∀ q, s q ∈ Y.all.sec ↑(b - a)) (v) :
    L.limit.act a b (Y.seq s) *ᵥ (L.lim a v).1 = (L.lim b fun q => mul (M q) a b (s q) (v q)).1 := L.act_mk₃ m v

theorem tendsto_reach {s : I → Y.Ring} (m : ∀ q, s q ∈ Y.all.sec ↑(b - a)) : Tendsto (fun q => reach (M q) a b (s q)) tripleUltrafilter (𝓝 (Mx.rk (L.limit.act a b (Y.seq s)))) :=
  L.act_seq m ▸ (tendsto_limitMatrix _).congr fun q => ((L.of q).reach (m q)).symm

theorem reach_mod {s} (m : s ∈ Y.flat.all.sec ↑(b - a)) : reach L.mod a b s = Mx.rk (L.limit.act a b (Y.flat.fn s)) :=
  (congrArg (fun f : L.mod.obj a ⟶ L.mod.obj b => (Rk f.hom.range ⊥).toReal) ((Y.flatMap H).res_act L.wide m)).trans (L.limit.of_module.reach (fn_mem_wideSec m))

theorem dim_mod (a) : dim L.mod a = Mx.rk (L.limit.act a a 1) := by rw [← reach_one, L.reach_mod (Y.flat.all.one_mem_sub a), map_one]

theorem tendsto_dim (a) : Tendsto (fun q => dim (M q) a) tripleUltrafilter (𝓝 (dim L.mod a)) := by
  simpa only [Pi.one_apply, reach_one, map_one, dim_mod] using L.tendsto_reach (s := 1) fun _ => Y.all.one_mem_sub a

theorem tendsto_blockRank (a : α → Deg H) (b : β → Deg H) (x) : Tendsto (fun q => blockRank (M q) a b x) tripleUltrafilter (𝓝 (blockRank L.old a b x)) := by
  let R : Matrices Y.all Y.flat.C L.n := ⟨fun a b s => L.limit.act a b (Y.steady s), fun m k => by rw [map_add, L.limit.add (steady_mem m) (steady_mem k)],
    fun m k => by rw [map_mul, L.limit.mul (steady_mem m) (steady_mem k)]⟩
  have of : R.IsMatrixModel L.old fun _ => Submodule.subtype _ := ⟨fun a => by simpa only [R, map_one] using! L.limit.of_module.shows a,
    fun m v => (L.limit.of_module.comm (steady_mem m) v).trans congr(($((Y.constantSectionMap H).res_act L.wide m) v).1).symm⟩
  rw [of.rank, show R.blocks a b x = limitMatrix fun q => (L.term q).blocks a b x from Matrix.ext fun p q =>
    congrFun₂ (L.act_seq fun _ => (exists_part (a q.1) (b p.1) (x p.1 q.1)).choose_spec.1) p.2 q.2]
  exact (tendsto_limitMatrix _).congr fun q => ((L.of q).rank ..).symm

theorem tendsto_fault (g) : Tendsto (fun q => fault (M q) g) tripleUltrafilter (𝓝 (fault L.old g)) :=
  (tendsto_finsetSum _ fun _ _ => L.tendsto_dim _).sub ((L.tendsto_blockRank ..).const_mul 2)

instance (a) : IsLat Y.flat.C (L.old.obj a) := inferInstanceAs (IsLat _ (L.wide.obj a))

instance (a) : IsLat Y.flat.C (L.mod.obj a) := inferInstanceAs (IsLat _ (L.wide.obj a))

theorem isRegular (h : ∀ g : Deg H, IsConvex g.1 → Tendsto (fun q => fault (M q) g) tripleUltrafilter (𝓝 0)) : IsRegular L.mod := fun _ =>
  (Y.isProper_flat H).good fun g c => (AxesMap.Affine.good_iff (f := (Y.isProper_constantSectionMap H).axes) (a := g) fun j => (Y.wide.rich H).irrelevant 1 one_pos _
    (by rw [one_smul]; exact (Y.constantSectionMap H).alg_mem _ _ ((Y.all.axes H).mem j))).1
      (good_of_fault (M := L.old) (fun g c => tendsto_nhds_unique (L.tendsto_fault g) (h g c)) c)

theorem act_const (h : ∀ q, IsOver (M q) a) (c : Y.flat.C) : L.limit.act a a (emb _ _ c) = ev c • L.limit.act a a 1 := by
  obtain ⟨c, rfl⟩ := mk₃_surjective.comp (UltraPower.mk_surjective late).comp_left c
  have e : emb Y.flat.C Y.flat.Fn (mk₃ (UltraPower.mk late ∘ c)) = Y.seq (Y.const <| c ·) := (emb_mk₃ _).trans (congrArg mk₃ (funext fun q => (Y.fn_const _).symm))
  have k q : (L.term q).act a a (Y.const (c q)) = ev (UltraPower.mk late (c q)) • (L.term q).act a a 1 := by
    rw [← (L.term q).mul_one (const_mem_sub _ a), smul_eq_diagonal_mul]
    exact ((L.of q).shows a).ext fun v => by rw [(L.of q).comm (const_mem_sub _ a), L.even (h q), diagonal_const_mulVec]
  rw [Function.comp_apply, e, ← map_one Y.seq, L.act_seq fun _ => const_mem_sub _ a, L.act_seq (s := 1) fun _ => Y.all.one_mem_sub a, funext k]
  exact Matrix.ext fun i j => (map_mul mk₃ (fun q => ev (UltraPower.mk late (c q))) _).trans (congrArg (· * _) (move_mk₃ ..).symm)

theorem isOver (h : ∀ q, IsOver (M q) a) : IsOver L.mod a := ⟨L.n a, Submodule.subtype _, (L.limit.of_module.shows a).ker, fun c v =>
  (L.mul_apply (const_mem_sub c a) v).trans <| by
    rw [Y.flat.fn_const, L.act_const h]; exact (smul_mulVec ..).trans (congrArg _ ((L.limit.of_module.shows a).fix v))⟩

theorem isPlain (h : ∀ q a, IsOver (M q) a) : IsPlain L.mod := ⟨inferInstance, fun a => L.isOver (h · a)⟩

theorem kills {D} (p : 0 ≤ D) (h : ∀ a b : Deg H, a.1 + D ≤ b.1 → Tendsto (fun q => reach (M q) a b 1) tripleUltrafilter (𝓝 0)) : Kills L.mod D := fun a b l => by
  have z : 0 ≤ (b - a).1 := p.trans (le_sub_iff_add_le'.2 l)
  refine eq_zero_of_reach ?_
  rw [L.reach_mod (Y.flat.all.one z), map_one, ← map_one Y.seq]
  exact tendsto_nhds_unique (L.tendsto_reach (s := 1) fun _ => Y.all.one z) (h a b l)

theorem le_rank (big : X.IsBig H) (h : ∀ q, IsOver (M q) a) {δ : ℝ} (p : 0 < δ) (c : IsConvex (b - a).1)
    (k : ∀ᶠ q in tripleUltrafilter, Kernels (M q) a (b - a + δ • (convex P).polar H) r) {s} (m : s ∈ Y.wideSec ↑(b - a)) (u : IsUnit s) :
    dim L.mod a ≤ Mx.rk (L.limit.act a b s) + r := by
  obtain ⟨τ, den, t, f, e⟩ := exists_den big m
  obtain ⟨θ, f⟩ := Eventually.exists f
  have unit := isUnit_iff_rank.1 (e ▸ u.mul den.2)
  have one : 1 ∈ Y.wide.sec ↑(a + (b - a + δ • (convex P).polar H) - b) := Y.wide.one ((big.smul p).nonneg.trans_eq (by push_cast; abel))
  have den := show Y.seq τ ∈ Y.wide.sec ↑(a - a) by simpa using! den.1.mem big (zero_mem (convex P).Convex)
  obtain ⟨t', n, q⟩ : ∃ t' : I → Y.Ring, (∀ q, t' q ∈ Y.all.sec ↑(b - a + δ • (convex P).polar H)) ∧ Y.seq t' = Y.seq t :=
    ⟨fun q => if θ.1 q ≤ δ then t q else 0, fun q => by
      dsimp only; split; exacts [Y.sec_le (add_le_add le_rfl (smul_le_smul_of_nonneg_right ‹_› big.nonneg)) (f q), zero_mem _],
      mk₃_eq_iff.2 (tendsto_const_nhds.congr' ((θ.2.2.eventually_le_const p).mono fun q l => by simp [l]))⟩
  have lim := L.tendsto_reach (a := a) (b := a + (b - a + δ • (convex P).polar H)) (by simpa only [add_sub_cancel_left] using n)
  have := le_of_tendsto_of_tendsto ((L.tendsto_dim a).mul (tendsto_mk₃ (Y.fn <| t' ·))) (lim.add_const r)
    (k.mono fun q k => k.le (h q) (Divisors.add_mem c (big.smul p).convex) (n q))
  rw [show ‖mk₃ (Y.fn <| t' ·)‖ = 1 from (congrArg _ q).trans unit, _root_.mul_one, q, ← e, ← L.limit.mul den (by simpa using Y.wide.mul_mem_sub m one)] at this
  grw [this, Mx.rk_mul_le_left, ← _root_.one_mul s, ← L.limit.mul m one, Mx.rk_mul_le_right, _root_.one_mul]

theorem kernels (big : X.IsBig H) (h : ∀ q, IsOver (M q) a) {δ : ℝ} (p : 0 < δ) (c : IsConvex v.1)
    (k : ∀ᶠ q in tripleUltrafilter, Kernels (M q) a (v + δ • (convex P).polar H) r) : Kernels L.mod a v r := fun s m u => by
  rw [← add_sub_cancel_left a v] at m c k
  exact L.reach_mod m ▸ L.le_rank big h p c k (fn_mem_wideSec m) (u.map _)

end Flat
end FormsAsCovers.Summit.Model.Over
