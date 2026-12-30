import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.GeneratingScalars

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Tests Tests.Sec Finset Model Model.Over
open scoped ENNReal

variable {K κ : Type} [OpField K] [Fintype κ] [LinearOrder κ]

theorem sum_steps {V : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] (A : κ → Submodule Kᵐᵒᵖ V) (W) : ∑ t, Rk (A t) (W ⊔ ⨆ u < t, A u) = Rk (⨆ t, A t) W := by
  suffices ∀ s : Finset κ, ∑ t ∈ s, Rk (A t) (W ⊔ {u ∈ s | u < t}.sup A) = Rk (s.sup A) W by simpa [Finset.sup_eq_iSup] using this univ
  intro s
  induction s using Finset.induction_on_max with
  | empty => exact (Rk.eq_zero bot_le).symm
  | insert t s l ih =>
    rw [sum_insert fun m => (l t m).false, filter_insert, if_neg (lt_irrefl t), filter_true_of_mem l, sum_congr rfl fun u m => by rw [filter_insert, if_neg (l u m).not_gt], ih,
      sup_insert, sup_comm (A t), Rk.sup_left, add_comm, sup_comm]

theorem exists_stage_sum {E : Type} [AddCommGroup E] [Module ℚ E] {d} (X : Variety K E d) (N Q) (x : κ → X.Lim) (s : X.Lim) (t : κ) :
    ∃ τ : κ → X.Lim, (∀ u, τ u ∈ X.𝒜 N) ∧ ∃ b ∈ X.𝒜 Q, ∑ u with u ≤ t, x u * τ u = s * b ∧
      .ofReal (X.vol N * (1 - ‖τ t‖)) ≤ Rk ((X.Γ N).map (X.act (x t))) ((X.Γ Q).map (X.act s) ⊔ ⨆ u < t, (X.Γ N).map (X.act (x u))) := by
  obtain ⟨b, q, m, e, r, z⟩ := Sec.exists_greatest (X := X) (fun (_ : Unit) (j : Option κ) => j.elim (-s) fun u => if u ≤ t then x u else 0) (·.elim Q fun _ => N) (some t)
  refine ⟨(b <| some ·), (m <| some ·), _, m none, by simpa [neg_add_eq_zero, sum_filter, eq_comm (a := s * _)] using e (), ?_⟩
  have k := Sheaf.Ring.Rk_ker_le X q N
  rw [r, sub_sub_cancel] at k
  grw [mul_one_sub, ENNReal.ofReal_sub _ (mul_nonneg (by simp) (norm_nonneg _)), tsub_le_iff_right, ← k, ← X.Rk_Γ, Rk.triangle _ (X.Γ N ⊓ (X.act q).ker), Rk.map_left,
    ← Rk.self_inf _ (.comap ..)]
  gcongr Rk _ ?_ + _
  rintro ξ ⟨m, n⟩
  obtain ⟨_, ⟨η, i, rfl⟩, _, j, e⟩ := Submodule.mem_sup.1 n
  obtain ⟨v, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (s := {u | u < t}) (fun u => (X.Γ N).map (X.act (x u))) _).1 (by simpa using j)
  choose w o same using fun u => (v u).2
  refine ⟨m, ?_⟩
  simpa using z (·.elim η fun u => if u = t then ξ else -w u) (Option.forall.2 ⟨i, fun u => by dsimp; split_ifs; exacts [m, neg_mem (o u)]⟩) fun _ => by
    have term (u) : (if u ≤ t then x u else 0) • (if u = t then ξ else -w u) = (if u = t then x t • ξ else 0) - if u < t then (v u).1 else 0 := by
      obtain l | rfl | l := lt_trichotomy u t; exacts [by simp [l, l.le, l.ne, ← same], by simp, by simp [l.not_ge, l.ne', l.not_gt]]
    simp only [Fintype.sum_option, Option.elim, term, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
    rw [← sum_filter, show x t • ξ = _ from e.symm]; simp

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b c f g z z' : Deg H} {s : Y.Ring} {m n : ℕ}

open Free in
theorem exists_triangle {V R D g : P → ℝ} {x : κ → Y.Ring} (mem : ∀ t, x t ∈ Y.all.sec V) (m : s ∈ Y.all.sec g) (unit : IsUnit s) (r : IsConvex R) (c : IsConvex D)
    (k : IsConvex (g + D)) (e : V + R = g + D) : ∃ τ : κ → κ → Y.Ring, (∀ t, (∀ u, τ t u ∈ Y.all.sec R) ∧ ∃ b ∈ Y.all.sec D, ∑ u with u ≤ t, x u * τ t u = s * b) ∧
      ∑ t, X.vol R * (1 - ‖Y.fn (τ t t)‖) + X.vol D ≤ X.vol (g + D) := by
  obtain ⟨⟨N, n⟩, ⟨Q, q⟩, T, top⟩ := And.intro (X.exists_near r) (And.intro (X.exists_near c) (X.exists_near k))
  choose τ mτ b mb eq le using fun t i => exists_stage_sum (Y.variety i) (N i) (Q i) (x · i) (s i) t
  refine ⟨fun t u i => τ t i u, fun t => ⟨fun u => (Tower.mem_sec (T := Y.tower) n).2 (.of_mem (mτ t · u)), b t, (Tower.mem_sec (T := Y.tower) q).2 (.of_mem (mb t)),
    funext fun i => (Finset.sum_apply ..).trans (eq t i)⟩, ?_⟩
  have lim := le_of_tendsto_of_tendsto' (tendsto_finsetSum univ fun t _ => ENNReal.tendsto_ofReal ((Y.tower.tendsto n).mul
    ((UltraPower.tendsto_rank (F := UltraPower Y.F late) late (τ t · t)).const_sub 1))) ((tendsto_finsetSum univ fun t _ => tendsto_defect n top (x t) 1).add (tendsto_defect top q 1 s))
    fun i => (sum_le_sum fun t _ => le t i).trans ((sum_steps ..).trans_le ((Rk.triangle ..).trans (add_le_add ((sum_steps ..).ge.trans
      (sum_le_sum fun _ _ => Rk.anti_right le_sup_left)) le_rfl)))
  simp only [map_one, Module.End.one_eq_id, Submodule.map_id, fun t => Rk.eq_zero (e ▸ map_Γ_le (mem t) R), sum_const_zero, zero_add] at lim
  replace lim := (add_le_add_left lim _).trans_eq (Rk.add_of_le (map_Γ_le m D) bot_le)
  have pos (t) : 0 ≤ X.vol R * (1 - ‖Y.fn (τ t · t)‖) := mul_nonneg (vol_nonneg X r) (sub_nonneg.2 (rank_le_one _))
  rw [Rk.map_bot, LinearMap.ker_eq_bot.2 ((Module.End.isUnit_iff _).1 (unit.map (op Y))).1, Rk_Γ Y c, Rk_Γ Y k] at lim
  rwa [← ENNReal.ofReal_le_ofReal_iff (vol_nonneg X k), ENNReal.ofReal_add (sum_nonneg fun t _ => pos t) (vol_nonneg X c), ENNReal.ofReal_sum_of_nonneg fun t _ => pos t]

open Products Products.Lat

variable (X) in
def IsLeg (f : P → ℝ) : Prop := ∃ n φ, (X.val n · φ) ⊔ 0 = f

theorem IsLeg.isConvex {f} : IsLeg X f → IsConvex f | ⟨n, φ, e⟩ => e ▸ Divisors.sup_mem (Divisors.unit_mem (X.unit n φ)) IsConvex.zero

theorem IsLeg.nsmul (j : ℕ) : IsLeg X f.1 → IsLeg X (j • f).1 | ⟨n, φ, e⟩ => ⟨n, j • φ, funext fun p => by simp [← e, mul_max_of_nonneg]⟩

variable (Y) in
theorem IsLeg.divides : IsLeg X f.1 → ∃ (x : Fin 2 → _) (δ : Deg H), Divides Y x f δ
  | ⟨n, φ, e⟩ => ⟨_, (_ : ℝ) • f, divides_units Y (φ := ![φ, 0]) (v := f) fun p => by
    rw [← e]; exact ⟨(max_choice (X.val n p φ) 0).elim (⟨0, ·.symm⟩) fun k => ⟨1, (map_zero _).trans k.symm⟩, Set.forall_mem_range.2 (by simp)⟩⟩

variable (M) in
def Fills (a b : Deg H) (n : ℕ) : Prop := ∃ x : Fin n → Y.Ring, (∀ t, x t ∈ Y.all.sec ↑(b - a)) ∧ ⨆ t, (mul M a b (x t)).hom.range = ⊤

theorem Fills.trans : Fills M a b m → Fills M b c n → Fills M a c (n * m)
  | ⟨x, p, h⟩, ⟨y, q, k⟩ => ⟨(fun t => y t.1 * x t.2) ∘ finProdFinEquiv.symm, fun _ => Y.all.mul_mem_sub (p _) (q _), top_unique <| k.ge.trans <| iSup_le fun j => by
    rw [← Submodule.map_top, ← h, Submodule.map_iSup]
    refine iSup_le fun i => le_iSup_of_le (finProdFinEquiv (j, i)) ?_
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    rw [Function.comp_apply, Equiv.symm_apply_apply]; exact ⟨v, (mul_mul (p i) (q j) v).symm⟩⟩

variable (reg : IsRegular M)
include reg

theorem IsLeg.fills (h : IsLeg X f.1) (c : IsConvex (a - f).1) (e : a + f = b) : Fills M a b 2 := by
  obtain ⟨x, δ, div⟩ := h.divides Y
  obtain rfl := eq_sub_of_add_eq' e
  exact ⟨(x ·), div.mem, div.spans reg (by rwa [one_nsmul]) h.isConvex e⟩

theorem IsLeg.doubles (h : IsLeg X f.1) (c : IsConvex a.1) : ∀ j : ℕ, Fills M (a + f) (a + 2 ^ j • f) (2 ^ j)
  | 0 => by rw [pow_zero 2, one_nsmul]; exact ⟨1, fun _ => Y.all.one_mem_sub _, top_unique (le_iSup_of_le 0 fun v _ => ⟨v, by simp [Over.mul, Filtration.of_one]⟩)⟩
  | j + 1 => pow_succ' 2 j ▸ (h.doubles c j).trans ((h.nsmul (2 ^ j)).fills reg (by rwa [add_sub_cancel_right]) (by module))

variable (x : IsLeg X z.1) (y : IsLeg X z'.1) (convex : IsConvex a.1)
include x y convex

theorem fills_grid (i j : ℕ) : Fills M (a + (z + z')) (a + (2 ^ i • z + 2 ^ j • z')) (2 ^ i * 2 ^ j) := by
  have := x.doubles (a := a + (2 ^ j : ℕ) • z') reg (Divisors.add_mem convex (y.nsmul (2 ^ j)).isConvex) i
  rw [add_right_comm a _ z, add_right_comm a _ (2 ^ i • z)] at this
  simpa only [add_assoc] using (y.doubles (a := a + z) reg (Divisors.add_mem convex x.isConvex) j).trans this

theorem fills_legs (j : ℕ) : Fills M (a + (z + z')) (a + 2 ^ j • (z + z')) (4 ^ j) := by simpa only [← nsmul_add, ← mul_pow] using! fills_grid reg x y convex j j

theorem exists_affine [∀ a, Module.Finite Y.Cᵐᵒᵖ (M.obj a)] : ∃ A B C D : ℝ, ∀ i j : ℕ, dim M (a + (i • z + j • z')) = A + B * i + C * j + D * (i * j) := by
  have key {a f : Deg H} (c : IsConvex a.1) (h : IsLeg X f.1) (n : ℕ) : dim M (a + n • f) = dim M a + n * (dim M (a + f) - dim M a) := by
    induction n using Nat.twoStepInduction with
    | zero | one => simp
    | more n p q =>
      obtain ⟨_, _, div⟩ := h.divides Y
      have := div.pencil (a := a + n • f) reg (Divisors.add_mem c (h.nsmul n).isConvex) h.isConvex
      simp only [add_assoc a, ← succ_nsmul] at this; push_cast at q ⊢; linarith
  refine ⟨dim M a, dim M (a + z) - dim M a, dim M (a + z') - dim M a, dim M (a + z + z') - dim M (a + z) - dim M (a + z') + dim M a, fun i j => ?_⟩
  rw [← add_assoc, key (a := a + i • z) (Divisors.add_mem convex (x.nsmul i).isConvex) y, add_right_comm a (i • z), key (a := a + z') (Divisors.add_mem convex y.isConvex) x,
    key convex x, add_right_comm a z']; ring

omit x y convex reg in
theorem exists_coker_le [∀ a, Module.Finite Y.Cᵐᵒᵖ (M.obj a)] (thick : AreUniformlyThick tripleUltrafilter.1 fun _ => M) (big : X.IsBig H) (a) {ε : ℝ} (pos : 0 < ε) :
    ∃ δ > (0 : ℝ), letI R := δ • Space.polar H; ∃ C : ℝ, ∀ {b f g : Deg H} {n s}, Fills M a b n → IsConvex (R + f).1 → IsConvex g.1 → a + f + g = b → s ∈ Y.all.sec g → IsUnit s →
      dim M b - reach M (a + f) b s ≤ n * ε + C * (X.vol (R + (f + g)).1 - X.vol (R + f).1) := by
  obtain ⟨δ, δ0, thick⟩ := thick a ε pos
  replace thick := eventually_const.1 thick
  have r : IsConvex (δ • H.1) := Divisors.smul_mem δ0.le H.2
  have vol : 0 < X.vol (δ • H.1) := X.vol_smul H.2 δ0.le ▸ mul_pos (pow_pos δ0 d) big.3
  refine ⟨δ, δ0, dim M a / (δ * X.vol (δ • H.1)), fun {b f g n s} ⟨x, mem, all⟩ p q e m unit => ?_⟩
  obtain ⟨τ, solves, le⟩ := exists_triangle (D := δ • H.1 + f.1) mem m unit r p (Divisors.add_mem q p) (by simp [← e]; abel)
  have D0 := dim_nonneg (M := M) (a := a)
  have step (t) : Rk (mul M a b (x t)).hom.range ((mul M (a + f) b s).hom.range ⊔ ⨆ u < t, (mul M a b (x u)).hom.range) ≤ Rk ⊤ (mul M (a - δ • Space.polar H) a (τ t t)).hom.range := by
    obtain ⟨low, β, k, eq⟩ := solves t
    replace low (u) : τ t u ∈ Y.all.sec ↑(a - (a - δ • Space.polar H)) := by rw [sub_sub_cancel]; exact low u
    rw [← Submodule.map_top, Rk.map_left]; refine Rk.anti_right ?_
    rintro _ ⟨v, rfl⟩
    have := mul_mul (M := M) (a := a - δ • Space.polar H) (b := a + f) (c := b) (sec_of k (by simp [Space.polar]; abel)) (sec_of m (by simp [← e])) v
    rw [← eq, Over.mul.eq_def _ _ _ (∑ _ ∈ _, _), Filtration.of_sum fun u _ => Y.all.mul_mem_sub (low u) (mem u), map_sum] at this
    change _ = ModuleCat.Hom.hom _ v at this
    rw [ModuleCat.hom_sum, LinearMap.sum_apply, sum_congr rfl fun u _ => (mul_mul (low u) (mem u) v).symm, ← add_sum_erase _ _ (a := t) (by simp)] at this
    refine (Submodule.add_mem_iff_left _ (Submodule.mem_sup_right (Submodule.sum_mem _ fun u l => Submodule.mem_iSup_of_mem u (Submodule.mem_iSup_of_mem ?_
      (LinearMap.mem_range_self (mul M a b (x u)).hom _))))).1 (Submodule.mem_sup_left (S := (mul M (a + f) b s).hom.range) (T := ⨆ u < t, (mul M a b (x u)).hom.range) ⟨_, this⟩)
    grind
  have each (t) : (Rk ⊤ (mul M (a - δ • Space.polar H) a (τ t t)).hom.range).toReal ≤ ε + dim M a / (δ * X.vol (δ • H.1)) * (X.vol (δ • H.1) * (1 - ‖Y.fn (τ t t)‖)) := by
    have := sub_nonneg.2 (rank_le_one (Y.fn (τ t t)))
    obtain l | l := le_total (1 - δ) ‖Y.fn (τ t t)‖
    · exact le_add_of_le_of_nonneg ((le_add_of_nonneg_left ENNReal.toReal_nonneg).trans (thick δ ⟨δ0, le_rfl⟩ _ ((solves t).1 t) l)) (by positivity)
    grw [← le_sub_comm.1 l, mul_comm _ δ, div_mul_cancel₀ _ (by positivity)]
    exact le_add_of_nonneg_of_le pos.le (ENNReal.toReal_mono (Rk.ne_top _ _) (Rk.anti_right bot_le))
  rw [← coker_eq (Rk.ne_top _ _), ← all, ← sum_steps, ENNReal.toReal_sum fun _ _ => Rk.ne_top _ _]
  refine (sum_le_sum fun t _ => (ENNReal.toReal_mono (Rk.ne_top _ _) (step t)).trans (each t)).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_fin, nsmul_eq_mul]
  gcongr
  exact le_sub_iff_add_le.2 (le.trans_eq (congrArg X.vol (by simp [Space.polar]; abel)))

theorem eventually_kernels [∀ a, Module.Finite Y.Cᵐᵒᵖ (M.obj a)] (thick : AreUniformlyThick tripleUltrafilter.1 fun _ => M) (big : X.IsBig H) (k : ℕ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Kernels M (a + n • (z + z')) (k • (z + z')) (ε * n ^ 2) := by
  obtain ⟨η, η0, lt⟩ := exists_pos_mul_lt pos ((d + 1) * 32)
  obtain ⟨δ, δ0, C, bound⟩ := exists_coker_le thick big (a + (z + z')) η0
  have r : IsConvex (δ • Space.polar H).1 := Divisors.smul_mem δ0.le H.2
  generalize δ • Space.polar H = R at r bound
  have _ (a) := (Free.isPlain (Y := Y) (pos := one_pos) (H := H)).space a
  obtain ⟨⟨A₀, A₁, A₂, A, size⟩, B₀, B₁, B₂, B, vol⟩ := And.intro (exists_affine reg x y convex) (exists_affine (M := Free.module Y one_pos H) Free.isRegular x y r)
  have legs (n : ℕ) : IsConvex (n • (z + z')).1 := nsmul_add z z' n ▸ Divisors.add_mem (x.nsmul n).isConvex (y.nsmul n).isConvex
  replace vol (n : ℕ) : X.vol (R + n • (z + z')).1 = B₀ + B₁ * n + B₂ * n + B * (n * n) := by
    rw [← vol, ← nsmul_add, Free.dim_module (a := R + n • (z + z')) (Divisors.add_mem r (legs n)), one_mul]
  have small (α β : ℝ) : ∀ᶠ m : ℕ in atTop, α * m + β ≤ η * (m + 1 + k) ^ 2 := by
    filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop η0).eventually_ge_atTop (|α| + |β|)] with m l
    have m0 := m.cast_nonneg (α := ℝ)
    grw [← k.cast_nonneg (α := ℝ), le_abs_self α, le_abs_self β]; nlinarith [abs_nonneg α, abs_nonneg β]
  filter_upwards [eventually_forall_ge_atTop.2 (small (2 * k * (C * B - A)) (k * (C * (B₁ + B₂ + B * k) - A₁ - A₂ - A * (2 + k)))), eventually_gt_atTop k] with n small large
  obtain ⟨j, m, le, few, e⟩ : ∃ j m : ℕ, n ≤ m ∧ m + 1 + k ≤ 4 * n ∧ 2 ^ j = m + 1 + k := by
    obtain ⟨j, p, q⟩ := exists_nat_pow_near (x := n + k) (by omega) Nat.one_lt_two
    exact ⟨j + 1, 2 ^ (j + 1) - 1 - k, by omega⟩
  have main : Kernels M (a + (m + 1) • (z + z')) (k • (z + z')) (2 * η * (m + 1 + k) ^ 2) := fun s mem unit => by
    have := bound (b := a + (m + 1) • (z + z') + k • (z + z')) (by simpa only [e, add_nsmul _ _ k, add_assoc a] using fills_legs reg x y convex j)
      (f := m • (z + z')) (Divisors.add_mem r (legs m)) (legs k) (by module) mem unit
    have one := size (m + 1) (m + 1); have two := size (m + 1 + k) (m + 1 + k)
    rw [← nsmul_add] at one two
    rw [add_nsmul _ _ k, ← add_assoc a] at two
    rw [add_assoc a (z + z'), ← succ_nsmul', ← add_nsmul, vol, vol, show 4 ^ j = (2 ^ j) ^ 2 from pow_right_comm 2 2 j, e] at this
    push_cast at this one two; linarith [small m le]
  refine fun s mem unit => (main.lower (a := a + n • (z + z')) reg (Rk.ne_top _ _) (Rk.ne_top _ _) (Divisors.add_mem convex (legs n))
    (by rw [add_sub_add_left_eq_sub, sub_eq_add_neg, ← sub_nsmul _ (by omega)]; exact legs _) s mem unit).trans (add_le_add le_rfl ?_)
  grw [show (m + 1 + k : ℝ) ≤ 4 * n from mod_cast few, ← lt]; exact le_of_eq (by ring)

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
