import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.RoundScale
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.LocalInverses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.WeakAndSocle
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.TwistSum
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.Base.Poles

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda.Sites
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over NearSectionPair
open Grand.Limit (Divisors)
open scoped ENNReal
local notation "I" => ℕ × ℕ × ℕ
local notation "Cvx" => Grand.Limit.IsConvex
variable {F P : Type} [OpField F] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {a b f g h z W Φ : Deg H} {B : Ground} {A : B.Tame tripleUltrafilter}
  [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {N : Sites T A}
local notation "𝐡" => Tests.Space.polar H

theorem _root_.FormsAsCovers.Summit.Prime.Ground.SplitsAt.map_mul (h : B.SplitsAt tripleUltrafilter) (c : B.Cell tripleUltrafilter) (m) {i j k} {x : Matrix (Fin i) (Fin j) (Op A.L)} {y : Matrix (Fin j) (Fin k) _}
    (p : ∀ r c, B.IsLocal (A.ι (x r c))) (q : ∀ r c, B.IsLocal (A.ι (y r c))) :
    (x * y).map (c.loc m <| A.ι ·) = x.map (c.loc m <| A.ι ·) * y.map (c.loc m <| A.ι ·) := Matrix.ext fun r s => by
  have := map_sum (h.loc c m) (fun t => ⟨_, p r t⟩ * ⟨_, q t s⟩) .univ
  simp only [RingHom.map_mul] at this; exact .trans (congrArg (c.loc m) (by simp [Matrix.mul_apply])) this

section
variable {M : Y.Mod H} {L : Flat fun _ => M} {n : Deg H → ℕ} {o : Deg H} {R : ∀ a : Deg H, Cvx a.1 → N.Row L (a + o) (n a)} {y : Subring.center Y.Ring}

variable (f R) in
def HasPole : Prop := ∃ y, IsUnit y ∧ ((inner R).allPoles N.splits).Mem f y

theorem IsOpen.mem (k : IsOpen f R) (c : B.Cell tripleUltrafilter) : ((inner R).allPoles N.splits).Mem f 1 := (poles c R).all ⟨k, rfl⟩

theorem HasPole.add : HasPole f R → HasPole g R → HasPole (f + g) R := fun ⟨_, u, x⟩ ⟨_, v, y⟩ => ⟨_, .symm ⟨((inner R).allPoles N.splits).mul x y, by simp [u, v]⟩⟩

theorem pole_le (k : ((inner R).allPoles N.splits).Mem f y) (c m) (p : Cvx a.1) : letI r := Mx.rk ((inner R).on c m a (a + f) fun _ => y.1)
    Joins a (a + f) (fun _ : I => y.1) ∧ size c m R a a ≤ r ∧ size c m R (a + f) (a + f) ≤ r := by
  have j : Joins a (a + f) fun _ : I => y.1 := ⟨p, p.add k.1, fun _ => mem_step k.2.1 _⟩
  obtain ⟨W, mem, u, v⟩ := k.2.2 p
  exact ⟨j, (congrArg Mx.rk ((congrArg (Matrix.map · fun x => c.loc m (A.ι x)) u).symm.trans (N.splits.map_mul c m (mem · · |>.1) ((inner R).isLocal j)))).trans_le (Mx.rk_mul_le_right ..),
    (congrArg Mx.rk ((congrArg (Matrix.map · fun x => c.loc m (A.ι x)) v).symm.trans (N.splits.map_mul c m ((inner R).isLocal j) (mem · · |>.1)))).trans_le (Mx.rk_mul_le_left ..)⟩

theorem HasPole.cvx (k : HasPole f R) : Cvx f.1 := k.choose_spec.2.1

theorem HasPole.rk_eq (x : HasPole f R) (c m) {s : I → Y.Ring} (p : Joins a b s) {u v} (q : Joins u v s) (e : u = a + f) (k : v = b + f) :
    Mx.rk ((inner R).on c m u v s) = Mx.rk ((inner R).on c m a b s) := by
  subst e k
  obtain ⟨y, -, x⟩ := x
  obtain ⟨⟨u, -, l⟩, v, k, -⟩ := And.intro (pole_le x c m p.1) (pole_le x c m p.2)
  have i := rk_trans c m R u q; have j := rk_trans c m R p v
  rw [show (s * fun _ => y.1) = (fun _ => y.1) * s from funext fun _ => Subring.mem_center_iff.1 y.2 _] at i
  simp only [size] at i j l k; linarith only [i.2.1, i.2.2, j.1, j.2.1, j.2.2, i.1, l, k]

end

section
variable {R : Inner Y H A} (k : B.SplitsAt tripleUltrafilter) (c : B.Cell tripleUltrafilter) (m : ℕ) {s : Y.Ring} (j : Joins a b fun _ : ℕ × ℕ × ℕ => s)

theorem isLat_row (p : Cvx a.1) : IsLat (Op (c.Λ m).L) ((R.module k c m).obj a) :=
  have : IsLat (Op (c.Λ m).L) ((R.cone k c m).val p).range := .of_fg ((R.cone k c m).range_val p ▸ Mx.fg_img _)
  .of_equiv (LinearEquiv.ofInjective _ ((R.cone k c m).val_injective p))

include j

theorem module_ker : Rk ((R.module k c m).act a b (Y.all.of (b - a) s)).hom.ker ⊥ = .ofReal (Mx.rk (R.act a a 1) - Mx.rk (R.on c m a b fun _ => s)) := by
  have := isLat_row (R := R) k c m j.1
  have e := Rk.range_add_ker ((R.module k c m).act a b (Y.all.of (b - a) s)).hom
  have fin := ENNReal.add_ne_top.1 (e.trans_ne (Rk.ne_top _ _))
  rw [← R.dim_module k c m j.1, ← R.reach_module k c m j, ← ENNReal.ofReal_toReal fin.2]
  exact congrArg _ (eq_sub_of_add_eq' ((ENNReal.toReal_add fin.1 fin.2).symm.trans (congrArg _ e)))

theorem module_zero (e : (R.on c m a b fun _ => s) = 0) : (R.module k c m).act a b (Y.all.of (b - a) s) = 0 :=
  have := isLat_row (R := R) k c m j.2; ModuleCat.hom_ext <| LinearMap.range_eq_bot.1 <| bot_unique <|
  saturated_bot.eq_zero_iff.1 (((ENNReal.toReal_eq_zero_iff _).1 ((R.reach_module k c m j).trans (Mx.rk_eq_zero.2 e))).resolve_right (Rk.ne_top _ _))

omit j in
theorem exists_unit_of {y} (h : y ∈ (Generic.kind Y z W).U) (m : y ∈ Y.all.deg H a) : ∃ s ∈ Y.all.sec a, IsUnit s ∧ Y.all.of a s = y := by
  obtain ⟨⟨g, s, i, u, rfl⟩, t, k, e⟩ := And.intro h (Tests.Filtration.exists_of m)
  exact ⟨t, k, by rwa [← Tests.Filtration.value_of k, e, Tests.Filtration.value_of i], e⟩

end

variable (z W Φ) in
structure Suits (y : Subring.center Y.Ring) {R : Inner Y H A} {splits : B.SplitsAt tripleUltrafilter} (π : R.Poles splits) (β : ℕ) : Prop where
  pos : 0 < β
  thick : R.IsThick
  regular : R.genericCone.IsRegular
  pole : π.Mem Φ y ∧ 0 ≤ Φ.1
  unit : π.Mem z 1 ∧ 0 ≤ z.1
  rest : π.Mem (Φ - z) y
  dom : Transport.Dom (Y.all.rich H) Φ W
  nonneg : 0 ≤ W.1
  kills (c : B.Cell tripleUltrafilter) (m : ℕ) {a : Deg H} : Cvx a.1 → Cvx (a + (β * (m + 1)) • W).1 → R.on c m a (a + (β * (m + 1)) • W) 1 = 0
  bounded {h g : Deg H} : Cvx h.1 → Cvx g.1 → ∀ N : ℝ, ∃ V, ∀ (k : ℕ), ∀ x ∈ Set.Icc 0 N, letI a := x • (h + k • Φ) + g; Mx.rk (R.act a a 1) ≤ V
  uniform (c : B.Cell tripleUltrafilter) {h g : Deg H} : Weak.ample H h → Cvx g.1 → ∀ (N : ℝ) (K : ℕ) {ε : ℝ}, 0 < ε → ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ᶠ m : ℕ in atTop, ∀ x ∈ Set.Icc (1 / 2) N,
    ∀ u, u = h + (K * (m + 1)) • Φ → letI a := x • u + g; Mx.rk (R.act (a + θ • u) (a + θ • u) 1) ≤ Mx.rk (R.act a a 1) + ε ∧
      ∀ s, Joins a (a + θ • u) s → IsUnit (Y.seq s) → Mx.rk (R.act a a 1) ≤ Mx.rk (R.on c m a (a + θ • u) s) + ε

theorem Suits.sum {R : Inner Y H A} {splits : B.SplitsAt tripleUltrafilter} {π : R.Poles splits} {y β} (s : Suits z W Φ y π β) {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → Deg H}
    (cv : ∀ j, Cvx (v j).1) : Suits z W Φ y (π.sum splits cv) β := by
  refine ⟨s.pos, s.thick.sum splits cv, Inner.isRegular_sum splits cv s.regular, s.pole, s.unit, s.rest, s.dom, s.nonneg, fun c m a p q => Mx.rk_eq_zero.1 ?_, fun p q N => ?_,
    fun c h g p q N K ε e => ?_⟩
  · refine (Inner.rk_on_sum ..).trans (Finset.sum_eq_zero fun j _ => ?_)
    rw [add_right_comm]; exact Mx.rk_eq_zero.2 (s.kills c m (a := a + v j) (p.add (cv j)) (by rw [add_right_comm]; exact q.add (cv j)))
  · choose V l using fun j => s.bounded (g := _ + v j) p (q.add (cv j)) N
    exact ⟨∑ j, V j, fun k x m => (Inner.rk_sum ..).trans_le (Finset.sum_le_sum fun j _ => by rw [add_assoc]; exact l j k x m)⟩
  obtain ⟨δ, pos, lt⟩ := exists_pos_mul_lt e (Fintype.card ι)
  refine (eventually_all.2 fun j => s.uniform (g := g + v j) c p (q.add (cv j)) N K pos).mono fun θ k => (eventually_all.2 k).mono fun m k x i u eq => ?_
  have sum {f g : ι → ℝ} (l : ∀ j, f j ≤ g j + δ) : ∑ j, f j ≤ ∑ j, g j + ε := by grw [Finset.sum_le_sum fun j _ => l j, ← lt]; simp [Finset.sum_add_distrib]
  simp only [rk_diagOf]
  refine ⟨sum fun j => ?_, fun t joins unit => ?_⟩
  · rw [add_right_comm _ (θ • u), add_assoc _ g]; exact (k j x i u eq).1
  rw [Inner.rk_on_sum]; refine sum fun j => ?_
  replace joins := joins.twist (cv j)
  rw [add_right_comm _ (θ • u), add_assoc _ g] at joins ⊢; exact (k j x i u eq).2 t joins unit

theorem Suits.deep {R : Inner Y H A} {splits : B.SplitsAt tripleUltrafilter} {π : R.Poles splits} {y β} (s : Suits z W Φ y π β) (c : B.Cell tripleUltrafilter) (am : Weak.ample H h) (cg : Cvx g.1) {n : ℕ}
    (one : 1 ≤ n) (K : ℕ) {ε : ℝ} (p : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ᶠ m : ℕ in atTop, ∀ u, u = h + (K * (m + 1)) • Φ →
      ∀ s ∈ Y.all.sec ↑(θ • u), IsUnit s → Mx.rk (R.act (n • u + g) (n • u + g) 1) ≤ Mx.rk (R.on c m (n • u + g) (n • u + g + θ • u) fun _ => s) + ε :=
  ((s.uniform c am cg n K p).and self_mem_nhdsWithin).mono fun θ ⟨k, θ0⟩ => k.mono fun m k u eq t mem unit => by
    have cu : Cvx u.1 := eq ▸ (Weak.isConvex_of_ample am).add ((convex P).Convex.nsmul_mem (π.isConvex s.pole.1) _)
    have ca : Cvx ((n : ℝ) • u + g).1 := Divisors.add_mem (Divisors.smul_mem n.cast_nonneg cu) cg
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact (k n ⟨by grw [← one]; norm_num, le_rfl⟩ u eq).2 _ ⟨ca, ca.add (Divisors.smul_mem (le_of_lt θ0) cu), fun _ => mem_step mem _⟩ (steady_apply (Y := Y) t ▸ unit.map _)

variable [NeZero d] {E : Y.Sheaf H} {L : Flat fun _ => E.M} {ν : Deg H → ℕ} {o : Deg H} {Ω : ∀ a : Deg H, Cvx a.1 → N.Row L (a + o) (ν a)}

omit [NeZero d] in
theorem IsOpen.smul {x : ℝ} (p : 0 ≤ x) (k : IsOpen f Ω) : IsOpen (x • f) Ω :=
  (k.nsmul ⌈x⌉₊).of_le (Divisors.smul_mem p k.1) (smul_nonneg p k.2) ((smul_le_smul_of_nonneg_right (Nat.le_ceil x) k.2).trans (Nat.cast_smul_eq_nsmul ..).le)

variable (Ω z W Φ) in
structure IsSuited (b : ℕ) : Prop where
  pos : 0 < b
  bed : IsBaseLattice Ω
  unit : IsOpen z Ω ∧ z.1 ≤ Φ.1
  rest : Nonempty (B.Cell tripleUltrafilter) → ∀ x ≥ (0 : ℝ), HasPole (x • (Φ - z)) Ω
  dom : Transport.Dom (Y.all.rich H) Φ W
  base : ∃ r : ℕ, X.Effective ↑(r • T.deg 1 - Φ)
  kills (c : B.Cell tripleUltrafilter) (m : ℕ) {a : Deg H} : Cvx a.1 → Cvx (a + (b * (m + 1)) • W).1 → (inner Ω).on c m a (a + (b * (m + 1)) • W) 1 = 0
  nonneg : 0 ≤ W.1

variable {β : ℕ} (suit : IsSuited z W Φ Ω β)
include suit

theorem IsSuited.pole (c : B.Cell tripleUltrafilter) {x : ℝ} (p : 0 ≤ x) : HasPole (x • Φ) Ω := by
  convert (suit.rest ⟨c⟩ x p).add ⟨1, isUnit_one, (suit.unit.1.smul p).mem c⟩ using 1; module

set_option maxHeartbeats 800000 in
theorem IsSuited.exists_row (c : B.Cell tripleUltrafilter) (ca : Cvx a.1) {ε : ℝ} (p : 0 < ε) : ∃ t > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ y ∈ Set.Icc 0 (t * m), ∀ (v : Deg H) b s, Cvx v.1 →
    Cvx (t • 𝐡 - v).1 → b = a + (v + y • Φ) → Joins a b s → IsUnit (Y.seq s) → size c m Ω a a ≤ Mx.rk ((inner Ω).on c m a b s) + ε := by
  obtain ⟨⟨r, eff⟩, t, (t0 : 0 < t), deep⟩ := And.intro suit.base (eventually_mem_nhdsWithin.and (suit.bed.eventually c ca p)).exists
  have base : IsOpen (T.deg 1) Ω := ⟨T.isConvex zero_le_one, T.nonneg zero_le_one, fun c m a k =>
    let ⟨_, x, y⟩ := exists_inverse Ω c m (r := 1) (joins_one (b := a + T.deg 1) Y k (k.add (T.isConvex zero_le_one)) (le_add_of_nonneg_right (T.nonneg zero_le_one))) (by simp; rfl)
    ⟨(congrArg Mx.rk x).ge.trans (Mx.rk_mul_le_right ..), (congrArg Mx.rk y).ge.trans (Mx.rk_mul_le_left ..)⟩⟩
  obtain ⟨θ, θ0, low⟩ := exists_pos_mul_lt t0 (2 * r + 1)
  refine ⟨θ, θ0, ?_⟩
  filter_upwards [deep, (tendsto_natCast_atTop_atTop.const_mul_atTop θ0).eventually_ge_atTop 1] with m deep late
  rintro y ⟨y0, y1⟩ v _ s cv narrow rfl j unit
  obtain ⟨k, k0, k1⟩ : ∃ k : ℕ, y ≤ k ∧ k < y + 1 := ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one y0⟩
  replace base := base.nsmul (k * r)
  obtain ⟨σ, uσ, broad⟩ := (Model.Effective.sum (s := .range k) fun _ _ => eff).mono (w := ↑((k * r) • T.deg 1 - k • Φ))
    (by rw [Finset.sum_const, Finset.card_range, ← Submodule.coe_smul_of_tower]; exact (congrArg Subtype.val (by module)).le) Y
  obtain ⟨ζ, mζ, uζ, -⟩ := Free.exists_scalar Y (D := ↑(t • 𝐡 - v)) (by
    rw [show t • 𝐡 - v = θ • 𝐡 - v + (t - θ) • 𝐡 by module]; exact narrow.add (Divisors.smul_mem (by nlinarith only [low, θ0, r.cast_nonneg (α := ℝ)]) H.2))
  specialize deep (k * r) (by push_cast; grw [k1, y1, ← low]; linarith only [mul_le_mul_of_nonneg_right late r.cast_nonneg, late])
  generalize (k * r) • T.deg 1 = Ψ at base broad deep
  obtain ⟨⟨u, uu, pole⟩, w, mw, uw, -⟩ := And.intro (suit.pole c y0) (Free.exists_scalar Y (suit.pole c (sub_nonneg.2 k0)).cvx)
  obtain ⟨σ, uσ, mem⟩ : ∃ σ, IsUnit σ ∧ ∀ {v : Deg H} {s}, Cvx v.1 → s ∈ Y.all.sec ↑(v + y • Φ) → s * σ ∈ Y.all.sec ↑(v + Ψ) := ⟨w * σ, uw.mul uσ, fun {v s} cv m => mul_assoc s w σ ▸
    broad.mem (cv.add base.1) (congrArg Subtype.val (show v + y • Φ + (k - y) • Φ + (Ψ - k • Φ) = v + Ψ by module)).le (Y.all.mul m mw)⟩
  have all : Joins a (a + t • 𝐡 + Ψ) ((fun _ => ζ) * (s * fun _ => σ)) := ⟨ca, (ca.add (suit.bed.big.smul t0).1).add base.1, fun q => Y.all.mul_mem_sub (b := a + (v + Ψ))
    (mem_step (mem cv (add_sub_cancel_left a (v + y • Φ) ▸ j.3 q)) _) (by rwa [show a + t • 𝐡 + Ψ - _ = t • 𝐡 - v by abel])⟩
  have first : Joins a (a + Ψ) fun _ : I => u.1 * σ := ⟨ca, ca.add base.1, fun _ => mem_step (zero_add Ψ ▸ mem (v := 0) .zero ((zero_add (y • Φ)).symm ▸ pole.2.1)) _⟩
  have js := j.twist base.1
  obtain ⟨ju, full, -⟩ := pole_le pole c m all.2
  have last : Joins (a + (v + y • Φ) + Ψ) (a + t • 𝐡 + Ψ + y • Φ) fun _ : I => ζ := ⟨js.2, ju.2, fun _ => by rwa [show a + t • 𝐡 + Ψ + y • Φ - _ = t • 𝐡 - v by abel]⟩
  have x := (rk_trans c m Ω (js.mul first) last).1.trans (rk_trans c m Ω first js).2.1; have l := (rk_trans c m Ω all ju).2.2
  beta_reduce at x
  rw [HasPole.rk_eq ⟨1, isUnit_one, base.mem c⟩ c m j js rfl rfl, show (fun _ => ζ) * (s * fun _ => u.1 * σ) = (fun _ => u.1) * ((fun _ => ζ) * (s * fun _ => σ)) from
    funext fun _ => by simp only [Pi.mul_apply, Commute.left_comm (Subring.mem_center_iff.1 u.2 ζ), Commute.left_comm (Subring.mem_center_iff.1 u.2 (s _))]] at x
  have := deep _ _ rfl all (by simp only [RingHom.map_mul, ← steady_apply]; exact (uζ.map _).mul (unit.mul (uσ.map _)))
  simp only [size] at full l ⊢; linarith only [this, x, l, full]

variable (reg : (inner Ω).genericCone.IsRegular)
include reg

omit suit in
theorem size_grows (c : B.Cell tripleUltrafilter) (m) (p : Cvx a.1) (q : Cvx (b - a).1) : size c m Ω a a ≤ size c m Ω b b :=
  by have := Inner.rk_mono reg p q; rwa [add_sub_cancel, rk_one Ω p, rk_one (a := b) Ω (by simpa using p.add q), ← on_one Ω c m, ← on_one Ω c m] at this

set_option maxHeartbeats 800000 in
theorem IsSuited.exists_near (c : B.Cell tripleUltrafilter) {e} (am : Weak.ample H e) {ε : ℝ} (p : 0 < ε) : ∃ t > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ y ∈ Set.Icc 0 (t * m), ∀ (a v : Deg H) s, Cvx v.1 →
    Cvx (a - (e - t • 𝐡)).1 → Cvx (e + t • 𝐡 - (a + v)).1 → Joins a (a + (v + y • Φ)) s → IsUnit (Y.seq s) →
      size c m Ω (a + v) (a + v) ≤ Mx.rk ((inner Ω).on c m a (a + (v + y • Φ)) s) + ε := by
  replace p := div_pos p three_pos
  have ce := Weak.isConvex_of_ample am
  obtain ⟨⟨r, r0, row⟩, x, x0, ample⟩ := And.intro (suit.exists_row c ce p) (show Transport.IsAmple (Y.all.rich H) e from am)
  obtain ⟨t, ⟨t0, low⟩, ⟨-, less⟩, down, up⟩ := (Eventually.and (Ioo_mem_nhdsGT (half_pos r0)) (Eventually.and (Ioo_mem_nhdsGT x0)
    ((suit.bed.thick c e _ p).and (suit.bed.thick c e _ p)))).exists
  have cl : Cvx (e - t • 𝐡).1 := by rw [show e - t • 𝐡 = e - x • 𝐡 + (x - t) • 𝐡 by module]; exact Divisors.add_mem ample (Divisors.smul_mem (sub_pos.2 less).le H.2)
  have scalar {a b : Deg H} (k : Cvx a.1) (l : Cvx (b - a).1) : ∃ z : I → Y.Ring, IsUnit (Y.seq z) ∧ (∀ s, Commute z s) ∧ Joins a b z :=
    let ⟨z, m, u, c⟩ := Free.exists_scalar Y l; ⟨fun _ => z, steady_apply (Y := Y) z ▸ u.map _, fun _ => funext fun _ => c _, k, by simpa using k.add l, fun _ => m⟩
  have ct := (suit.bed.big.smul t0).1
  refine ⟨t, t0, row.mono fun m row y my a v s cv lo hi j unit => ?_⟩
  obtain ⟨⟨z, uz, comm, jz⟩, ⟨w, uw, -, jw⟩, u, uu, -, ju⟩ := And.intro (scalar (b := e) cl (by rwa [sub_sub_cancel]))
    (And.intro (scalar cl lo) (scalar (b := e + t • 𝐡) ce (by rwa [add_sub_cancel_left])))
  have far := (j.mul jw).twist (u := t • 𝐡) ct
  rw [sub_add_cancel] at far
  specialize row y ⟨my.1, by grw [my.2]; gcongr; linarith⟩ (a - (e - t • 𝐡) + v) _ _ (lo.add cv) (by
    rw [show r • 𝐡 - _ = e + t • 𝐡 - (a + v) + (r - 2 * t) • 𝐡 by module]; exact hi.add (Divisors.smul_mem (by linarith) H.2)) (by abel) far (Y.seq.map_mul .. ▸ unit.mul uw)
  specialize down m _ _ z (.inr rfl) (sub_add_cancel ..).symm jz uz; specialize up m _ _ u (.inl rfl) rfl ju uu
  simp only [rk_one Ω cl, rk_one Ω ce, rk_one Ω ju.2, ← on_one Ω c m] at down up
  have k₁ := (rk_trans c m Ω jz far).2.2; have k₂ := (rk_trans c m Ω (t := z) (j.mul jw) ⟨j.2, far.2, by simpa only [add_sub_cancel_left, sub_sub_cancel] using jz.3⟩).1
  have k₃ := (rk_trans c m Ω jw j).2.1; have k₄ := (rk_trans c m Ω (.one cl) jz).1; have k₅ := (rk_trans c m Ω (.one ce) ju).1; have k₆ := size_grows reg c m (a := a + v) (j.1.add cv) hi
  simp only [(comm (s * w)).eq, mul_one, size] at k₁ k₂ k₃ k₄ k₅ k₆ ⊢; linarith only [k₁, k₂, k₃, k₄, k₅, k₆, down, up, show Mx.rk _ ≤ _ from row]

set_option maxHeartbeats 1600000 in
theorem IsSuited.suits (c₀ : B.Cell tripleUltrafilter) {y} (rest : ((inner Ω).allPoles N.splits).Mem (Φ - z) y) : Suits z W Φ y ((inner Ω).allPoles N.splits) β := by
  have o {y : ℝ} (p : 0 ≤ y) := suit.pole c₀ p
  have len (c m) {a b : Deg H} {y : ℝ} (k : Cvx a.1) (p : 0 ≤ y) (e : b = a + y • Φ) : Mx.rk ((inner Ω).act b b 1) = size c m Ω a a := by
    have l : Cvx b.1 := e ▸ k.add (o p).cvx
    rw [rk_one _ l, ← on_one _ c m l]; exact (o p).rk_eq c m (.one k) (.one l) e e
  refine ⟨suit.pos, suit.bed.thick, reg, ⟨by simpa using ((inner Ω).allPoles N.splits).mul rest (suit.unit.1.mem c₀), suit.unit.1.2.trans suit.unit.2⟩,
    ⟨suit.unit.1.mem c₀, suit.unit.1.2⟩, rest, suit.dom, suit.nonneg, suit.kills,
    fun {h g} p q N => ⟨size c₀ 0 Ω (N • h + g) (N • h + g), fun k x m => ?_⟩, fun c h g am q N K ε p => ?_⟩
  · have ca : Cvx (x • h + g).1 := Divisors.add_mem (Divisors.smul_mem m.1 p) q
    exact (len c₀ 0 ca (mul_nonneg m.1 k.cast_nonneg) (by module)).trans_le
      (size_grows reg c₀ 0 ca (by rw [show N • h + g - _ = (N - x) • h by module]; exact Divisors.smul_mem (sub_nonneg.2 m.2) p))
  have compact {q : ℝ → ℕ → ℝ → Prop} := (isCompact_Icc (a := 1 / 2) (b := N)).induction_on (p := fun S => ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ᶠ m : ℕ in atTop, ∀ x ∈ S, q θ m x) (by simp)
    (fun _ _ l k => k.mono fun _ k => k.mono fun _ k x m => k x (l m)) fun _ _ x y => (x.and y).mono fun _ k => (k.1.and k.2).mono fun _ k x m => m.elim (k.1 x) (k.2 x)
  refine compact fun x₀ m₀ => ?_
  have ch := Weak.isConvex_of_ample am
  obtain ⟨⟨t, t0, near⟩, ρ, ρ1, dom⟩ := And.intro (suit.exists_near (e := x₀ • h + g) reg c ((Weak.ample H).add (Transport.IsAmple.smul (A := Y.all.rich H) am
    (one_half_pos.trans_le m₀.1)) q) p) ((eventually_ge_atTop 1).and ((Transport.IsAmple.polar (A := Y.all.rich H)).eventually h)).exists
  obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt t0 (2 * ρ + 2 * K)
  have small {x : ℝ} (l : -(2 * δ) ≤ x) {a : Deg H} (e : a = t • 𝐡 + x • h) : Cvx a.1 := by
    rw [show a = (2 * δ) • (ρ • 𝐡 - h) + (t - 2 * δ * ρ) • 𝐡 + (x + 2 * δ) • h by rw [e]; module]
    exact Divisors.add_mem (Divisors.add_mem (Divisors.smul_mem (by positivity) dom.2) (Divisors.smul_mem (by nlinarith only [lt, δ0, K.cast_nonneg (α := ℝ)]) H.2))
      (Divisors.smul_mem (by linarith) ch)
  refine ⟨_, inter_mem_nhdsWithin _ (Ioo_mem_nhds (sub_lt_self x₀ δ0) (lt_add_of_pos_right x₀ δ0)), Eventually.mono (Ioo_mem_nhdsGT δ0) fun θ ⟨θ0, θ1⟩ => ?_⟩
  filter_upwards [near, eventually_ge_atTop 1] with m near one x ⟨⟨x0, _⟩, lo, hi⟩ u eq
  replace x0 := one_half_pos.trans_le x0
  have ca : Cvx (x • h + g).1 := Divisors.add_mem (Divisors.smul_mem x0.le ch) q; have cv : Cvx (θ • h).1 := Divisors.smul_mem θ0.le ch
  have step : θ • h + (θ * (K * (m + 1))) • Φ = θ • u := by rw [eq]; module
  have cθ : Cvx (θ • u).1 := step ▸ cv.add (o (by positivity)).cvx
  replace near (s) := near (θ * (K * (m + 1))) ⟨by positivity, by
    grw [θ1, ← lt, show (m + 1 : ℝ) ≤ 2 * m by norm_cast; omega]; linarith only [show 0 ≤ ρ * δ * m by positivity]⟩ (x • h + g) _ s cv
    (small (x := x - x₀) (by linarith) (by module)) (small (x := x₀ - x - θ) (by linarith) (by module))
  rw [step] at near
  rw [len c m (b := x • u + g) (y := x * (K * (m + 1))) ca (by positivity) (by rw [eq]; module),
    len c m (a := x • h + g + θ • h) (y := (x + θ) * (K * (m + 1))) (ca.add cv) (by positivity) (by rw [eq]; module)]
  refine ⟨?_, fun s j unit => ?_⟩
  · obtain ⟨s, mem, unit, -⟩ := Free.exists_scalar Y cθ
    have j : Joins _ (x • h + g + θ • u) fun _ : I => s := ⟨ca, ca.add cθ, fun _ => mem_step mem _⟩
    exact (near _ j (steady_apply (Y := Y) s ▸ unit.map _)).trans (add_le_add (by simpa only [mul_one] using! (rk_trans c m Ω (.one ca) j).1) le_rfl)
  have i : Joins _ (x • h + g + θ • u) s := ⟨ca, ca.add cθ, by simpa only [add_sub_cancel_left] using j.3⟩
  replace o := @o (x * (K * (m + 1))) (by positivity)
  rw [o.rk_eq c m i j (by rw [eq]; module) (by rw [eq]; module)]
  exact (size_grows reg c m ca (by rwa [add_sub_cancel_left])).trans (near s i unit)

end FormsAsCovers.Summit.Prime.Yoneda.Sites
