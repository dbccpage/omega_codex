import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.LatticeEmbedding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.SingleRound

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open scoped ENNReal
local notation "I" => ℕ × ℕ × ℕ

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b p v : Deg H} {K K' s θ x ε : ℝ} {ω : ℝ → ℝ}
  {𝒵 : Set (P → ℝ)}
local notation "𝐡" => Tests.Space.polar H

def Cvx (a : Deg H) : Prop := IsConvex a.1

theorem Cvx.add (h : Cvx a) (k : Cvx b) : Cvx (a + b) := Divisors.add_mem h k
theorem Cvx.smul (h : Cvx a) (z : 0 ≤ x) : Cvx (x • a) := Divisors.smul_mem z h
theorem Cvx.congr (h : Cvx a) (e : a = b := by module) : Cvx b := e ▸ h
theorem Cvx.nef (h : Cvx a) (e : a = b := by module) : b ∈ (Y.all.rich H).nef := e ▸ h
theorem Cvx.zero : Cvx (0 : Deg H) := Transport.convex_zero
theorem Cvx.polar : Cvx 𝐡 := H.2
theorem Cvx.of (h : IsConvex a.1) : Cvx a := h

abbrev In (K : ℝ) (p a : Deg H) : Prop := Cvx (K • p + a) ∧ Cvx (K • p - a)

theorem In.mono (h : In K p a) (c : Cvx p) (l : K ≤ K') : In K' p a := have k := c.smul (sub_nonneg.2 l); ⟨(h.1.add k).congr, (h.2.add k).congr⟩
theorem In.add (h : In K p a) (k : In K' p b) : In (K + K') p (a + b) := ⟨(h.1.add k.1).congr, (h.2.add k.2).congr⟩
theorem In.neg (h : In K p a) : In K p (-a) := ⟨h.2.congr, h.1.congr⟩
theorem In.smul (h : In K p a) (z : 0 ≤ x) : In (x * K) p (x • a) := ⟨(h.1.smul z).congr, (h.2.smul z).congr⟩
theorem In.of (c : Cvx a) (k : Cvx (K • p - a)) : In K p a := ⟨((k.add c).add c).congr, k⟩
theorem In.congr (h : In K p a) (e : a = b := by module) : In K p b := e ▸ h

variable (X) in
theorem vol_le (c : Cvx a) (k : Cvx (b - a)) : X.vol a ≤ X.vol b := by
  have cb : Cvx b := (c.add k).congr
  obtain ⟨z, m, u, -⟩ := Free.exists_scalar X.self k
  rw [← ENNReal.ofReal_le_ofReal_iff (Free.vol_nonneg X cb), ← Free.Rk_Γ X.self c, ← Free.Rk_Γ X.self cb,
    ← Rk.map_eq ((Module.End.isUnit_iff _).1 (u.map (Free.op X.self))).1, Submodule.map_bot]
  exact Rk.mono_left (by simpa using Free.map_Γ_le m a.1)

theorem vol_pos (big : X.IsBig H) : IsAmple (Y.all.rich H) p → 0 < X.vol p | ⟨_, z, c⟩ => (big.smul z).pos.trans_le (vol_le X (Cvx.polar.smul z.le) c)

theorem eventually_narrow (am : IsAmple (Y.all.rich H) p) (z : 0 < θ) : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ Cvx (θ • p - δ • 𝐡) := by
  obtain ⟨c, q, k⟩ := am
  filter_upwards [Ioc_mem_nhdsGT (mul_pos z q)] with δ m using ⟨m.1, (((Cvx.of (a := p - c • 𝐡) k).smul z.le).add (Cvx.polar.smul (sub_nonneg.2 m.2))).congr⟩

theorem isExactAt_spread {𝔸 : Axes (Y.all.deg H) d} (h : IsExactAt 𝔸 M a) : IsExactAt 𝔸 (Over.spread M) a := by
  have e : ⇑(koszul 𝔸 (Over.spread M) (a + Finset.card · • 𝔸.h)) = ⇑(koszul 𝔸 M (a + Finset.card · • 𝔸.h)) := funext₂ fun v U =>
    (koszul_apply ..).trans <| .trans (Finset.sum_congr rfl fun i m => congrArg (_ • ·) <| by
      have k : 𝔸.x i ∈ Y.all.deg H (a + U.card • 𝔸.h - (a + (U.erase i).card • 𝔸.h)) := by
        rw [← Finset.card_erase_add_one m, succ_nsmul, ← add_assoc, add_sub_cancel_left]; exact 𝔸.mem i
      have := unspread_mul M (value_mem k) (v (U.erase i))
      rwa [toEven_central ⟨_, Transport.Frame.value_central (𝔸.central i)⟩, Over.mul, Over.mul, of_value k] at this) (koszul_apply 𝔸 M _ v U).symm
  rw [IsExactAt, e]; exact h

def modulus (d : ℕ) (ω : ℝ → ℝ) (s θ : ℝ) : ℝ := (d + 1) * (2 * |ω θ| + Transport.Frame.slope d * (θ * s))

def deepModuleThinness (d : ℕ) (K : ℝ) (ω : ℝ → ℝ) (s θ : ℝ) : ℝ := cost d K * ((1 + cost d 1) * modulus d ω s θ)

def slower (ω : ℝ → ℝ) (s θ : ℝ) : ℝ := if θ ≤ 1 / 2 then ω (2 * θ) else s

section
variable (lim : Tendsto ω (𝓝[>] 0) (𝓝 0))
include lim

theorem tendsto_modulus (d s) : Tendsto (modulus d ω s) (𝓝[>] 0) (𝓝 0) := by
  simpa using! ((lim.abs.const_mul 2).add (((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const s).const_mul (Transport.Frame.slope d))).const_mul (d + 1 : ℝ)

theorem tendsto_deepModuleThinness (d K s) : Tendsto (deepModuleThinness d K ω s) (𝓝[>] 0) (𝓝 0) := by
  simpa using! ((tendsto_modulus lim d s).const_mul (1 + cost d 1)).const_mul (cost d K)

theorem tendsto_slower (s) : Tendsto (slower ω s) (𝓝[>] 0) (𝓝 0) :=
  (lim.comp (f := (2 * ·)) (by simpa using Filter.TendstoNhdsWithinIoi.const_mul two_pos (tendsto_id (x := 𝓝[>] (0 : ℝ))))).congr'
    (by filter_upwards [Ioc_mem_nhdsGT one_half_pos] with θ m using (ite_eq_left m.2).symm)

end

section
variable (L : Flat fun _ => M)

theorem dim_next (a) : dim (Over.spread L.mod) a = dim M a := dim_spread.trans (tendsto_nhds_unique (L.tendsto_dim a) tendsto_const_nhds)

theorem reach_next (pos : 0 ≤ (b - a).1) : reach (Over.spread L.mod) a b 1 = reach M a b 1 := by
  rw [reach_spread (Y.flat.all.one pos), map_one, L.reach_mod (Y.flat.all.one pos), map_one, ← map_one Y.seq]
  exact tendsto_nhds_unique (L.tendsto_reach (s := 1) fun _ => Y.all.one pos) (tendsto_const_nhds (x := reach M a b 1))

variable (big : X.IsBig H) (plain : IsPlain M)
include big plain

theorem kernels_next {r} (q : 0 < x) (c : Cvx v) (k : Kernels M a (v + x • 𝐡) r) : Kernels (Over.spread L.mod) a v r :=
  (L.kernels big (fun _ => plain.isOver a) q c (.of_forall fun _ => k)).spread

theorem areThick_next (thick : AreUniformlyThick tripleUltrafilter.1 fun _ => M) : AreUniformlyThick tripleUltrafilter.1 fun _ => Over.spread L.mod := fun a ε q => by
  obtain ⟨δ, pos, k⟩ := Transport.exists_onto L big thick a (div_pos q three_pos)
  replace plain := (L.isPlain fun _ => plain.isOver).spread
  refine ⟨δ, pos, .of_forall fun _ θ m t i u => ?_⟩
  have j : t ∈ Y.flat.all.sec ↑(a - (a - θ • 𝐡)) := by rwa [sub_sub_cancel]
  rw [loss_eq (plain.isOver _).finite (plain.isOver _).finite, dim_next, dim_next, reach_spread j, L.reach_mod (toEven_mem j), fn_toEven]
  linarith [(k θ m).1, (k θ m).2 _ (ev_mem_wide i) (u.trans (norm_hom ev _).ge)]

end

namespace IsDeep
variable (am : IsAmple (Y.all.rich H) p)

theorem finite (h : IsDeep p K ω 𝒵 M s) (a) : elen (M.obj a) ≠ ∞ := (h.plain.isOver a).finite

theorem nonneg (h : IsDeep p K ω 𝒵 M s) : 0 ≤ s := (Finset.sum_nonneg fun _ _ => dim_nonneg).trans h.size

theorem nonempty_flat (h : IsDeep p K ω 𝒵 M s) (big : X.IsBig H) : Nonempty (Flat fun _ => M) :=
  Over.nonempty_flat big (fun a => (ENNReal.exists_nat_gt (h.finite a)).imp fun _ l _ => l.le) h.thick

include am

theorem mono (h : IsDeep p K' ω 𝒵 M s) (l : K ≤ K') : IsDeep p K ω 𝒵 M s := { h with
  exact := h.exact.mono ((Cvx.of am.nef).smul (sub_nonneg.2 l)).nef
  kills z m n a b x y := h.kills z m n a b (In.mono x am.nef l) (In.mono y am.nef l) }

theorem exactAt (h : IsDeep p (26 * K) ω 𝒵 M s) (z : 0 < K) {𝔸} [Transport.Same (Y.all.axes H) 𝔸] (x : In K p a) (y : In K p (a + (d + 1) • 𝔸.h)) : IsExactAt 𝔸 M a := by
  have e := h.exact
  have := h.plain.space
  rw [show (26 * K) • p = (2 : ℝ) • (13 : ℝ) • K • p by module] at e
  exact (e.rounding ((am.smul z).smul (by simp)) fun a _ => h.finite a).some.isExactAt x y

section
variable (h : IsDeep p (2 * K) ω 𝒵 M s) (l : d + 1 ≤ K)
include h l

theorem rounding : ∃ L : Rounding (Y.all.axes H) {a | Dom (Y.all.rich H) (K • p) a} M, Transport.size p L.cx ≤ s ∧ ∀ θ ∈ Set.Ioc 0 1, thinAt p θ L.cx ≤ modulus d ω s θ := by
  obtain ⟨L⟩ := (mul_smul 2 K p ▸ h.exact).rounding (am.smul (l.trans_lt' (by positivity))) fun a _ => h.finite a
  have size : Transport.size p L.cx ≤ s := ((Transport.size_eq_sum ..).trans (Finset.sum_congr rfl fun n m =>
    L.row_eq (Transport.Frame.dom_row (v := 0) am.nef m l (.zero (by simpa using am.nef))).1)).trans_le h.size
  refine ⟨L, size, fun θ m => (L.thinAt_le am l m.1.le m.2 (abs_nonneg (ω θ)) fun n i => (h.kernels n (Finset.mem_range_succ_iff.1 i) θ m).mono (le_abs_self _)).trans ?_⟩
  have := Transport.Frame.slope_pos d
  have := m.1
  unfold modulus; gcongr

theorem dim_le (x : In K p a) : dim M a ≤ cost d K * s := let ⟨L, size, _⟩ := h.rounding am l
  (L.row_eq x).ge.trans ((Transport.row_le am.nef x _).trans (mul_le_mul_of_nonneg_left size (Transport.cost_twist_constant_pos ..).le))

theorem thin (x : In K p a) (y : In K p (a + v)) (m : θ ∈ Set.Ioc 0 1) (c : Cvx v) (k : Cvx (θ • p - v)) :
    Kernels M a v (deepModuleThinness d K ω s θ) ∧ |dim M (a + v) - dim M a| ≤ deepModuleThinness d K ω s θ := by
  obtain ⟨L, -, thin⟩ := h.rounding am l
  have key {t} (i : t ∈ Y.all.sec v) (u : IsUnit t) : dim M a + dim M (a + v) - 2 * reach M a (a + v) t ≤ deepModuleThinness d K ω s θ := by
    rw [reach, add_sub_cancel_left, ← show erank (M.act a (a + v) (Y.all.of v t)) = Rk (A := Y.C) _ ⊥ from Sub.erank_eq _]
    have := Transport.cost_twist_constant_pos d K; have := Transport.cost_twist_constant_pos d 1
    refine (L.lossAt_eq x y _).ge.trans ((Transport.cost_lossAt_le_const_mul_loss am.nef x ..).trans ?_)
    grw [Transport.loss_le_thin (U := Transport.injective Y H) ⟨v, t, i, u, rfl⟩ (of_mem ..), Transport.thin_le_thinAt am.nef c k m.2, thin θ m, deepModuleThinness]
  refine ⟨fun t i u => by linarith [key i u, reach_le_right (a := a) (s := t) (h.finite (a + v))], ?_⟩
  obtain ⟨z, i, u⟩ := Y.exists_central c
  exact abs_le.2 ⟨by linarith [key i u, reach_le_right (a := a) (s := z.1) (h.finite (a + v))], by linarith [key i u, reach_le_left (b := a + v) (s := z.1) (h.finite a)]⟩

theorem steady (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (x : In (K - 1) p a) : IsSteady M a := ⟨h.plain, h.firm, Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε z => by
  obtain ⟨θ, small, m⟩ := (((tendsto_deepModuleThinness lim d K s).eventually_le_const z).and (Ioc_mem_nhdsGT one_pos)).exists
  filter_upwards [eventually_narrow am m.1] with δ ⟨q, k⟩
  exact (h.thin am l (x.mono am.nef (by simp)) ((x.add (.of (Cvx.polar.smul q.le) k)).mono am.nef (by linarith [m.2])) m (Cvx.polar.smul q.le) k).2.trans small⟩

end

theorem exactAt_next (h : IsDeep p (676 * K) ω 𝒵 M s) (z : 0 < K) (L : Flat fun _ => M) {𝔸} [Transport.Same (Y.flat.all.axes H) 𝔸] (x : In K p a) (y : In K p (a + (d + 1) • 𝔸.h)) :
    IsExactAt 𝔸 (Over.spread L.mod) a := isExactAt_spread (L.isExactAt (am.smul z) (by rw [smul_smul]; exact h.exact) x y)

theorem next (h : IsDeep p (676 * K) ω 𝒵 M s) (big : X.IsBig H) (z : 0 < K) (L : Flat fun _ => M) : IsDeep p K (slower ω s) 𝒵 (Over.spread L.mod) s where
  plain := (L.isPlain fun _ => h.plain.isOver).spread
  thick := areThick_next L big h.plain h.thick
  firm a ε q := by
    obtain ⟨δ, k, pos : 0 < δ⟩ := ((h.firm a ε q).and self_mem_nhdsWithin).exists
    filter_upwards [Ioo_mem_nhdsGT pos] with x m using kernels_next L big h.plain (sub_pos.2 m.2) (Cvx.polar.smul m.1.le) (by rwa [← add_smul, add_sub_cancel])
  exact _ k := ⟨k.axes, rfl, Transport.Same.left, fun _ x y => h.exactAt_next am z L x y⟩
  size := (Finset.sum_congr rfl fun _ _ => dim_next L _).trans_le h.size
  kernels n l θ m := by
    rw [slower]; split
    · obtain ⟨δ, q, k⟩ := (eventually_narrow am m.1).exists
      exact kernels_next L big h.plain q ((Cvx.of am.nef).smul m.1.le) ((h.kernels n l (2 * θ) ⟨by linarith [m.1], by linarith⟩).anti (h.finite _) (show Cvx _ from k.congr))
    exact fun _ _ _ => le_add_of_nonneg_of_le reach_nonneg ((dim_next L _).trans_le
      ((Finset.single_le_sum (f := fun n => dim M (n • p)) (fun _ _ => dim_nonneg) (Finset.mem_range_succ_iff.2 l)).trans h.size))
  kills w m n a b x y e := (reach_next L (by rwa [Submodule.coe_sub, ← e, add_sub_cancel_left])).trans
    (h.kills w m n a b (In.mono (K := K) x am.nef (by linarith)) (In.mono (K := K) y am.nef (by linarith)) e)

end IsDeep

section
variable {ι : Type} {M : ι → Y.Mod H}

theorem act_total (x v j) : (total M).act a b x v j = (M j).act a b x (v j) := by
  obtain ⟨s, m, e⟩ := exists_part (F := Y.all) a b x
  rw [e, e, GrMod.mk'_act (of_mem ..)]; rfl

variable (M) in
def proj (j : ι) : total M ⟶ M j := homOf (fun _ => .proj (φ := fun j => (M j).obj _) j) fun _ _ _ _ _ => act_total ..

variable [Fintype ι]

theorem reach_total (t) : reach (total M) a b t = ∑ j, reach (M j) a b t ∨ ∃ j, elen ((M j).obj a) = ∞ := or_iff_not_imp_right.2 fun fin => by
  simp only [reach]
  rw [← ENNReal.toReal_sum fun j _ => Rk_range_ne_top (not_exists.1 fin j) _, ← Rk.pi, Submodule.pi_univ_bot]
  congr 2; ext w
  refine ⟨fun ⟨v, e⟩ j _ => ⟨v j, (act_total (M := M) _ v j).symm.trans (congrFun e j)⟩, fun h => ?_⟩
  choose v e using fun j => h j trivial
  exact ⟨v, funext fun j => (act_total (M := M) _ v j).trans (e j)⟩

theorem IsDeep.total {M : Bool → Y.Mod H} (h : ∀ j, IsDeep p (26 * K) ω 𝒵 (M j) s) (am : IsAmple (Y.all.rich H) p) (z : 0 < K) : IsDeep p K (2 * ω ·) ∅ (total M) (2 * s) := by
  have rank (a b t) := (reach_total (M := M) (a := a) (b := b) t).resolve_right (not_exists.2 fun j => (h j).finite a)
  have eq (a) := rank a a 1
  simp only [reach_one, Fintype.sum_bool] at eq rank
  have ker {a v r} (k : ∀ j, Kernels (M j) a v r) : Kernels (Covers.total M) a v (2 * r) := fun t m u => by linarith [eq a, rank a (a + v) t, k true t m u, k false t m u]
  refine ⟨⟨fun a => have := fun j => (h j).plain.space a; inferInstanceAs (IsLat _ (∀ j, (M j).obj a)), fun a => ?_⟩, fun a ε q => ?_, fun a ε q => ?_,
    fun g k => ⟨k.axes, rfl, Transport.Same.left, fun a x y v => ?_⟩, by simp only [eq, Finset.sum_add_distrib]; linarith [(h true).size, (h false).size],
    fun n l θ m => ker fun j => (h j).kernels n l θ m, nofun⟩
  · choose n f null e using fun j => (h j).plain.isOver a
    let i := (Fintype.equivFin (Σ j, Fin (n j))).symm
    refine ⟨_, .funLeft _ _ i ∘ₗ .pi fun k : Σ j, Fin (n j) => .proj k.2 ∘ₗ f k.1 ∘ₗ .proj (φ := fun j => (M j).obj a) k.1, bot_unique ?_, fun c v => funext fun k => ?_⟩
    · refine (Rk.mono (X' := .pi .univ fun j => (f j).ker) (Y' := .pi .univ fun _ => ⊥) (fun v m j _ => funext fun k => ?_) Submodule.pi_univ_bot.le).trans (by rw [Rk.pi]; simp [null])
      exact (i.surjective.forall (p := fun k => f k.1 (v k.1) k.2 = 0)).2 (congrFun m) ⟨j, k⟩
    exact congrFun ((congrArg (f (i k).1) (act_total _ v _)).trans (e ..)) (i k).2
  · choose δ pos k using fun j => (h j).thick a _ (half_pos q)
    refine ⟨_, lt_min (pos true) (pos false), ((k true).and (k false)).mono fun _ k θ m t i u => ?_⟩
    have x := k.1 θ ⟨m.1, m.2.trans (min_le_left ..)⟩ t i (by linarith [min_le_left (δ true) (δ false)])
    have y := k.2 θ ⟨m.1, m.2.trans (min_le_right ..)⟩ t i (by linarith [min_le_right (δ true) (δ false)])
    have fin (a) : elen ((Covers.total M).obj a) ≠ ∞ := have := fun j => (h j).plain.space a; Rk.ne_top (M := ∀ j, (M j).obj a) _ _
    rw [loss_eq ((h _).finite _) ((h _).finite _)] at x y
    rw [loss_eq (fin _) (fin _), eq, eq, rank]; linarith
  · exact (eventually_all.2 fun j => (h j).firm a _ (half_pos q)).mono fun _ k => (ker k).mono (by linarith)
  have e (v U j) : koszul k.axes (Covers.total M) (a + Finset.card · • k.axes.h) v U j = koszul k.axes (M j) (a + Finset.card · • k.axes.h) (v · j) U := by
    rw [koszul_apply, koszul_apply]; exact (Finset.sum_apply ..).trans (Finset.sum_congr rfl fun i _ => congrArg (Koszul.sign i U • ·) (act_total (M := M) ..))
  refine ⟨fun m => ?_, fun ⟨w, m⟩ => m ▸ koszul_koszul w⟩
  choose w m using fun j => ((h j).exactAt (𝔸 := k.axes) am z x y (v · j)).1 (funext fun U => (e v U j).symm.trans congr($m U j))
  exact ⟨fun U j => w j U, funext₂ fun U j => (e ..).trans (congrFun (m j) U)⟩

end

end FormsAsCovers.Summit.Robustness.Covers
