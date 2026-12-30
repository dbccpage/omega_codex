import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Exchange
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.FreeCover

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over RamanujanBound
open Free (act act_act act_one act_lim Gives IsSeed IsNarrow IsNull)

local notation "I" => ℕ × ℕ × ℕ

variable {K F : Type} [OpField K] [OpField F]

def up (ι : F →ₒ K) : Up F →ₒ Up K := UltraPower.map late (UltraPower.map late (UltraPower.map late ι))

theorem up_mk (ι : F →ₒ K) (a) : up ι (mk₃ a) = mk₃ (ι <| a ·) := letI : Consts F K := ⟨ι⟩; emb_mk₃ a

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {u v w : ℝ × ℝ} {δ : ℝ} {a b c h : Deg H}

variable (H) in
structure Degrees where
  deg : ℝ × ℝ →ₗ[ℝ] Deg H
  isConvex {v : ℝ × ℝ} : 0 ≤ v → IsConvex (deg v).1
  nonneg {v : ℝ × ℝ} : 0 ≤ v → 0 ≤ (deg v).1

namespace Degrees
variable (D : Degrees H) {α : I → Type} {s : Y.Ring}

theorem mono (l : v ≤ w) : (D.deg v).1 ≤ D.deg w := by simpa using D.nonneg (sub_nonneg.2 l)

theorem low (m : s ∈ Y.all.sec (D.deg v)) (l : v ≤ w) : s ∈ Y.all.sec ↑(a + D.deg w - a) := by rw [add_sub_cancel_left]; exact Y.sec_le (D.mono l) m

theorem step (l : v + u ≤ w) : (D.deg u).1 ≤ ↑(a + D.deg w - (a + D.deg v)) := by
  rw [add_sub_add_left_eq_sub, ← map_sub]; exact D.mono (le_sub_iff_add_le'.2 l)

theorem wide {s : I → Y.Ring} (m : ∀ q, s q ∈ Y.all.sec (D.deg u)) (p : 0 ≤ u) (l : v + u ≤ w) : Y.seq s ∈ Y.wideSec ↑(a + D.deg w - (a + D.deg v)) :=
  wideSec_mono (D.step l) (Free.seq_mem m (D.isConvex p))

def Clear (v : ℝ × ℝ) (a : ∀ q, α q → Y.Fn) : Prop := ∀ ε > 0, ∀ᶠ q in tripleUltrafilter, Y.IsCleared ε (D.deg (ε, ε)) (D.deg (v + (ε, ε))) (.range (a q))

structure Clearing (T : Set Site) (v : ℝ × ℝ) (δ : ℝ) (a : ∀ q, α q → Y.Fn) where
  σ : I → Y.Ring
  β (q : I) : α q → Y.Ring
  y : I → Y.Fn
  narrow : IsNarrow Y (Y.fn <| σ ·)
  null : mk₃ y = 0
  den (q : I) : σ q ∈ Y.all.sec (D.deg (δ, δ))
  num (q : I) (l : α q) : β q l ∈ Y.all.sec (D.deg (v + (δ, δ)))
  lies (q : I) : Lies T (σ q) ∧ Lies T (β q) ∧ Lies T (y q)
  dvd (q : I) (l : α q) : y q ∣ Y.fn (σ q) * a q l - Y.fn (β q l)

theorem _root_.FormsAsCovers.Summit.Prime.Yoneda.fn_smul (g : 𝔖) (s : Y.Ring) : Y.fn (g • s) = g • Y.fn s := (UltraPower.smul_mk ..).symm

variable {D} in
theorem Clear.nonempty [∀ q, Finite (α q)] {a : ∀ q, α q → Y.Fn} (h : D.Clear v a) {T} (o : ∀ q l, Lies T (a q l)) (J : Site ↪ Site) (p : 0 < δ) :
    Nonempty (D.Clearing (T ∪ .range J) v δ a) := by
  let W (q) := {x : Y.Ring × (α q → Y.Ring) × Y.Fn // x.1 ∈ Y.all.sec (D.deg (δ, δ)) ∧ Lies (T ∪ .range J) x ∧
    ∀ l, x.2.1 l ∈ Y.all.sec (D.deg (v + (δ, δ))) ∧ x.2.2 ∣ Y.fn x.1 * a q l - Y.fn (x.2.1 l)}
  have : ∀ q, Nonempty (W q) := fun q => ⟨(0, 0, 1), zero_mem _, .of_fixed (by simp), fun _ => ⟨zero_mem _, one_dvd _⟩⟩
  obtain ⟨x, t⟩ := Free.exists_tendsto (l := tripleUltrafilter.1) (ℓ := Y.nearby 0 ×ˢ 𝓝 (0 : ℝ)) (fun q (x : W q) => (Y.fn x.1.1, max ‖x.1.2.2‖ (1 - ‖Y.fn x.1.1‖))) fun V m => by
    obtain ⟨U, u, B, b, sub⟩ := mem_prod_iff.1 m
    obtain ⟨η, pos, ball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 b
    obtain ⟨ε, u, z, l⟩ := ((eventually_mem_nearby (Divisors.unit_mem (zero_mem (units P))) (D.isConvex zero_le_one) u).and (Ioc_mem_nhdsGT (lt_min p pos))).exists
    rw [le_min_iff] at l
    refine (h ε z).mono fun q h => ?_
    obtain ⟨_, ⟨σ, m, rfl⟩, -, y, large, small, k⟩ := h.fresh (Set.countable_range _) Set.countable_empty
    replace k (l) : ∃ β ∈ Y.all.sec (D.deg (v + (ε, ε))), y ∣ Y.fn σ * a q l - Y.fn β := by
      obtain ⟨_, ⟨β, m, rfl⟩, w, d, e⟩ := Submodule.mem_sup.1 (k _ ⟨l, rfl⟩)
      exact ⟨β, m, (eq_sub_of_add_eq' e) ▸ d⟩
    choose β num dvd using k
    obtain ⟨A, le, count, on⟩ := (lies_pi.2 (o q)).exists_countable
    obtain ⟨g, fix, lies⟩ := Free.exists_into count (Nominal.lies (σ, β, y)) J
    have two := Prod.mk_le_mk.2 ⟨l.1, l.1⟩
    refine ⟨⟨_, Y.sec_le (D.mono two) (Y.hasSwaps.copy g m), lies.mono (Set.union_subset_union_left _ (Set.inter_subset_left.trans le)), fun i =>
      ⟨Y.sec_le (D.mono (add_le_add le_rfl two)) (Y.hasSwaps.copy g (num i)), ?_⟩⟩, sub ⟨?_, ball ?_⟩⟩
    · obtain ⟨w, e⟩ := dvd i
      refine ⟨g • w, ?_⟩
      simp only [Prod.smul_mk, Pi.smul_apply g β, fn_smul, ← smul_mul', ← e, smul_sub]
      rw [smul_mul', show g • a q i = _ from congrFun (on.fixed fix) i]
    · exact nearby_sec (l := (⊤ : Filter Unit)) (s := fun _ => g • σ) (.of_forall fun _ => by
        rw [zero_add, ← Submodule.coe_smul, ← map_smul, show ε • (1 : ℝ × ℝ) = (ε, ε) by ext <;> simp]; exact Y.hasSwaps.copy g m) u ()
    · simp only [Prod.smul_mk, fn_smul, Laurent.rank_smul, mem_closedBall_zero_iff, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity)]; exact max_le (by linarith) (by linarith [show 1 - ε ≤ ‖Y.fn σ‖ from large])
  obtain ⟨t, z⟩ := tendsto_prod_iff'.1 t
  exact ⟨(x · |>.1.1), (x · |>.1.2.1), (x · |>.1.2.2), ⟨t, isUnit_iff_rank.2 ((Laurent.rank_le_one _).antisymm <| sub_nonpos.1 <|
    le_of_tendsto_of_tendsto' ((tendsto_mk₃ _).const_sub 1) z fun _ => le_max_right ..)⟩, mk₃_eq_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun _ => le_max_left ..) z),
    (x · |>.2.1), fun q l => ((x q).2.2.2 l).1, fun q => (lies_prod.1 (x q).2.2.1).imp_right lies_prod.1, fun q l => ((x q).2.2.2 l).2⟩

end Degrees

variable (H) in
structure NearSectionPair (S : Exchange Y.C F) extends Degrees H where
  ι : F →ₒ Y.Fn
  const (c : Y.C) : ι (emb _ _ c) = emb _ _ c
  (second spare free : Site ↪ Site)
  range_second : .range second = S.B
  disjoint : Disjoint (.range spare) S.B
  off_free : Disjoint (.range free) (S.A ∪ S.B ∪ .range spare)
  clear (v : ℝ × ℝ) : toDegrees.Clear v fun q l => ι (S.pad q v l)
  clear' (v : ℝ × ℝ) : toDegrees.Clear v fun q (p : _ × _) => ι (S.E' q p.1 p.2 * emb _ _ (S.V' q v))

namespace NearSectionPair
variable {S : Exchange Y.C F} (T : NearSectionPair H S) {M : Y.Mod H} (L : Flat fun _ => M) {x y : AmbientSpace Y.C F} {z : I → F}

theorem isNull (e : vec Y.C z = 0) : IsNull Y.C tripleUltrafilter S.κ (T.ι <| z ·) := by
  obtain ⟨y, a, p, o, e⟩ := mem_nulls.1 (vec_eq_zero.1 e)
  choose w e using e
  choose b r using fun q => OpField.regular (1 - a q)
  have t : mk₃ (b * (1 - a)) = 0 := by rw [RingHom.map_mul, RingHom.map_sub, RingHom.map_one, o, sub_self, mul_zero]
  refine ((IsNull.of_small (s := (T.ι <| y ·)) (by simpa using mk₃_eq_zero.1 p) (T.ι <| w ·)).add (w := fun q => op (1 - a q) • T.ι (z q)) ?_).congr fun q => ?_
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal (mk₃_eq_zero.1 t)) (fun _ => bot_le) fun q =>
      (Free.weight_le _ 0).trans ?_
    rw [norm_zero, ENNReal.ofReal_zero, zero_add]
    refine (Bezout.Rk_span_le (a := 1 - b q * (1 - a q)) ?_).trans (ENNReal.ofReal_le_ofReal ?_)
    · rw [← mul_smul, ← op_mul, mul_one_sub, ← mul_assoc, r, sub_self, op_zero, zero_smul]; exact zero_mem _
    · simpa only [norm_one, sub_sub_cancel] using! norm_sub_norm_le 1 (1 - b q * (1 - a q))
  · simp only [Pi.add_apply, ← map_ev, ← map_mul T.ι, ← e]
    rw [map_mul, T.const, Variety.smul_eq, unop_op, ← mul_add, ← map_add, add_sub_cancel, map_one, mul_one]

variable (ξ : I → M.obj h)

def Sends (x : AmbientSpace Y.C F) (w : L.mod.obj b) : Prop := ∃ σ z, IsNarrow Y σ ∧ vec Y.C z = x ∧ Gives L S.κ ξ b (fun q => ev (σ q) * T.ι (z q)) (act L b b (mk₃ σ) w)

def π (b : Deg H) (x : AmbientSpace Y.C F) : L.mod.obj b := Classical.epsilon (T.Sends L ξ x)

variable (S) in
structure IsGood : Prop extends IsSeed M S.κ ξ where
  big : X.IsBig H
  steady : IsSteady M h

theorem _root_.FormsAsCovers.Summit.Free.IsNarrow.bijective {σ} (k : IsNarrow Y σ) (b) : Function.Bijective (act L b b (mk₃ σ)) := by
  obtain ⟨u, e, m, i⟩ := k.exists b
  rw [e]; exact Function.bijective_iff_has_inverse.2 ⟨act L b b u⁻¹.1, fun _ => by rw [act_act L m i, u.inv_mul, act_one], fun _ => by rw [act_act L i m, u.mul_inv, act_one]⟩

variable {T L ξ}

theorem Sends.eq_of_gives (g : IsGood S ξ) {w : L.mod.obj b} {t w'} (k : T.Sends L ξ (vec Y.C z) w) (m : mk₃ t ∈ Y.wideSec ↑(c - b))
    (l : Gives L S.κ ξ c (fun q => ev (t q) * T.ι (z q)) w') : w' = act L b c (mk₃ t) w := by
  obtain ⟨σ, y, n, e, k⟩ := k
  obtain ⟨u, eu, mu, iu⟩ := n.exists b
  obtain ⟨x, ex⟩ := mk₃_surjective (mk₃ t * u⁻¹.1)
  have mx : mk₃ x ∈ Y.wideSec ↑(c - b) := ex ▸ Y.wide.mul_mem_sub iu m
  have cancel : mk₃ x * mk₃ σ = mk₃ t := by rw [ex, eu, Units.inv_mul_cancel_right]
  replace k : Gives L S.κ ξ b (fun q => ev (σ q) * T.ι (z q)) _ :=
    k.congr (((T.isNull (z := z - y) (by rw [map_sub, e, sub_self])).ev σ).congr fun q => by simp only [Pi.sub_apply, map_sub, mul_sub])
  rw [k.eq_act (w' := w') g.big g.steady g.toIsSeed mx (by simpa only [Pi.mul_apply, map_mul, mul_assoc] using l.same ((mk₃.map_mul x σ).trans cancel)),
    act_act L (eu ▸ mu) mx, cancel]

theorem Sends.eq_act (g : IsGood S ξ) {w : L.mod.obj b} {w' : L.mod.obj c} {s} (m : up T.ι s ∈ Y.wideSec ↑(c - b)) (k : T.Sends L ξ x w) (l : T.Sends L ξ (s • x) w') :
    w' = act L b c (up T.ι s) w := by
  obtain ⟨⟨z, rfl⟩, s, rfl⟩ := And.intro (vec_surjective x) (mk₃_surjective s)
  obtain ⟨σ, y, n, e, l⟩ := l
  obtain ⟨u, eu, mu, -⟩ := n.exists c
  rw [up_mk] at m ⊢; rw [← eu] at mu
  refine (n.bijective L c).1 ?_
  rw [act_act L m mu, ← RingHom.map_mul]
  refine k.eq_of_gives g (mk₃.map_mul σ _ ▸ Y.wide.mul_mem_sub m mu) (l.congr ?_)
  exact ((T.isNull (z := (fun q => ev (s q) * z q) - y) (by rw [map_sub, e, smul_vec, sub_self])).ev σ).congr fun q => by
    simp only [Pi.sub_apply, Pi.mul_apply, map_sub, mul_sub, map_mul, map_ev, mul_assoc]

theorem Sends.eq (g : IsGood S ξ) {w : L.mod.obj b} (k : T.Sends L ξ x w) : T.π L ξ b x = w := by
  rw [k.eq_act g (s := 1) (w' := T.π L ξ b x) ((map_one (up T.ι)).symm ▸ Y.wide.one_mem_sub b) (by rw [one_smul]; exact Classical.epsilon_spec ⟨w, k⟩), map_one, act_one]

variable (L ξ) in
theorem gives_comb {α : I → Type} [∀ q, Fintype (α q)] {n} {a : ∀ q, α q → Y.Fn} {y : I → Y.Fn} (null : mk₃ y = 0) {β : ∀ q, α q → Y.Ring}
    (m : ∀ q l, β q l ∈ Y.all.sec ↑(b - h)) (e : ∀ q l, y q ∣ a q l - Y.fn (β q l)) (x : ∀ q, α q → Y.C) :
    Gives L n ξ b (fun q => comb Y.C (ev <| a q ·) (x q)) (L.lim b fun q => Free.comb (fun l => mul M h b (β q l) (ξ q)) (x q)) := by
  choose w e using e
  refine ⟨fun q => Free.comb (fun a => (ev (Y.fn (β q a)), mul M h b (β q a) (ξ q))) (x q),
    fun q => Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨_, m q a⟩, rfl⟩),
    (IsNull.of_small (mk₃_eq_zero.1 null) fun q => comb Y.C (ev <| w q ·) (x q)).congr fun q => ?_, congrArg _ (funext fun _ => Prod.snd_sum)⟩
  simp only [comb_eq, Free.comb_apply, Prod.fst_sum, Prod.smul_fst, Variety.smul_eq, unop_op, Finset.mul_sum, ← mul_assoc, ← map_mul, ← e, map_sub, sub_mul, Finset.sum_sub_distrib]

variable (T) in
abbrev Exact (v : ℝ × ℝ) (δ : ℝ) := T.Clearing (S.A ∪ .range T.spare) v δ fun q l => T.ι (S.pad q v l)

variable (T) in
theorem nonempty_exact (v) (p : 0 < δ) : Nonempty (T.Exact v δ) :=
  (T.clear v).nonempty (fun q l => T.ι.lies_iff.2 ((lying F _).mul_mem (S.lies_E q l) ((emb _ F).lies_iff.2 (S.lies_V q v)))) _ p

variable (L ξ) in
theorem gives_out (C : T.Exact v δ) (l : v + (δ, δ) ≤ w) {c} (k : S.Has v c) :
    Gives L S.κ ξ (h + T.deg w) (fun q => ev (Y.fn (C.σ q)) * T.ι (comb Y.C (ev <| S.E q ·) (c q)))
      (L.lim _ fun q => Free.comb (fun l => mul M h _ (C.β q l) (ξ q)) (c q)) := by
  refine (congrArg (Gives L S.κ ξ _ · _) (funext fun q => ?_)).mp (gives_comb L ξ C.null (fun q i => T.low (C.num q i) l) C.dvd c)
  rw [← Pads.comb_pad (k q)]; simp only [comb_eq, map_sum, map_mul, Finset.mul_sum, T.const, map_ev, mul_assoc]

variable (g : IsGood S ξ)
include g

theorem sends_out (C : T.Exact v δ) (l : v + (δ, δ) ≤ w) {c} (k : S.Has v c) : T.Sends L ξ (S.out c) (T.π L ξ (h + T.deg w) (S.out c)) ∧
    act L _ _ (Y.seq C.σ) (T.π L ξ (h + T.deg w) (S.out c)) = L.lim (h + T.deg w) fun q => Free.comb (fun l => mul M h _ (C.β q l) (ξ q)) (c q) := by
  have k := gives_out L ξ C l k
  generalize L.lim _ _ = y at k
  obtain ⟨y, rfl⟩ := (C.narrow.bijective L _).2 y
  have s : T.Sends L ξ (S.out c) y := ⟨_, _, C.narrow, rfl, k⟩
  rw [s.eq g]; exact ⟨s, rfl⟩

variable (T L)

theorem sends (m : x ∈ S.O v) : T.Sends L ξ x (T.π L ξ (h + T.deg v) x) := by
  obtain ⟨δ, p, c, k, rfl⟩ := S.mem_O.1 m
  exact (sends_out g (T.nonempty_exact _ p).some (sub_add_cancel ..).le k).1

theorem π_add (m : x ∈ S.O v) (n : y ∈ S.O v) : T.π L ξ (h + T.deg v) (x + y) = T.π L ξ _ x + T.π L ξ _ y := by
  obtain ⟨δ, p, ⟨c, k, rfl⟩, d, l, rfl⟩ := (eventually_mem_nhdsWithin.and ((S.eventually_mem m).and (S.eventually_mem n))).exists
  obtain ⟨C⟩ := T.nonempty_exact (v - (δ, δ)) p
  have e {c} k := (sends_out (L := L) (c := c) g C (sub_add_cancel ..).le k).2
  refine (C.narrow.bijective L _).1 ?_
  rw [← seq_apply, ← map_add S.out, map_add (act ..), e k, e l, e (c := c + d) fun q => (fixed _ _).add_mem (k q) (l q), ← map_add]
  exact congrArg _ (funext fun _ => map_add ..)

theorem π_smul (m : x ∈ S.O v) (c : Up Y.C) : T.π L ξ (h + T.deg v) (op c • x) = op c • T.π L ξ _ x := by
  obtain ⟨⟨δ, p, d, k, rfl⟩, c, rfl⟩ := And.intro (S.mem_O.1 m) (mk₃_surjective c)
  obtain ⟨C⟩ := T.nonempty_exact (v - (δ, δ)) p
  have e {c} k := (sends_out (L := L) (c := c) g C (sub_add_cancel ..).le k).2
  refine (C.narrow.bijective L _).1 ?_
  rw [← seq_apply, S.op_out, (act ..).map_smul, e k, e (k.smul c), ← L.lim_smul]
  exact congrArg _ (funext fun _ => LinearMap.map_smul ..)

theorem π_act {s} (k : up T.ι s ∈ Y.wideSec (T.deg u)) (l : v + u ≤ w) (m : x ∈ S.O v) (n : s • x ∈ S.O w) :
    T.π L ξ (h + T.deg w) (s • x) = act L _ _ (up T.ι s) (T.π L ξ (h + T.deg v) x) :=
  (T.sends L g m).eq_act g (wideSec_mono (T.step l) k) (T.sends L g n)

theorem π_one (l : v ≤ w) (m : x ∈ S.O v) : T.π L ξ (h + T.deg w) x = act L _ _ 1 (T.π L ξ (h + T.deg v) x) := by
  have := T.π_act L g (s := 1) (u := 0) (w := w) (by rw [map_one]; exact Y.wide.one (T.nonneg le_rfl)) (by simpa) m (by rw [one_smul]; exact S.O_mono l m)
  rwa [one_smul, map_one] at this

end FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair
