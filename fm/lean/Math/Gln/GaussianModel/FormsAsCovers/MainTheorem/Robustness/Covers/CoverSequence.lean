import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.ApproximateSectionLimits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.HodgeRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.VolumeNormalisation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.LatticeQuotients.Defs

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open Robustness.Bridge hiding Limit Plain Whole
open GaussianFoundations.Galois
open Robustness.Middle (Legs)
open scoped Grand.Volume
open scoped ENNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d}
local notation "𝚽" => UltraPower X.F tripleUltrafilter

abbrev third : Site ↪ Site := TestsBoundedBy.even.trans (TestsBoundedBy.even.trans TestsBoundedBy.even)

theorem move_third {K : Type} [OpField K] (f : K) : QuaternionForms.move third f = ev (ev (ev f)) := (Transport.move_trans ..).symm.trans (Transport.move_trans ..).symm

variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {𝔠 : Blur.ModuleRanks.Setup Ω n} [Consts (Legs 𝔠) X.self.Fn] {N : ℕ}
  {distant : Bool} (E : Middle.Scene 𝔠 X N distant)

abbrev valued (Y : E.I × ℕ → X.Over) : Middle.Scene 𝔠 X N distant := { E with
  L := fun q => ⟨⟨(E.L q).A, ⟨(Y q).Cᵐᵒᵖ⟩⟩, (E.L q).moves, (E.L q).h, (E.L q).ample, (E.L q).κ⟩
  gauged := fun q => inferInstanceAs (Gauged (Y q).Cᵐᵒᵖ)
  T := limitOf E.T.𝒰 Y
  nested := E.nested
  gauge := fun _ => rfl }

structure Coefficients (𝓐 : Set X.F) (Z : E.I × ℕ → P → ℝ) (level : E.β → ℝ) where
  hom (i : E.I) : (E.S i).Φ →ₒ 𝚽
  eq (i s) : hom i ((E.S i).ι s) = Diagonal.Seeds.raise s
  const (i c) : hom i (emb E.k _ c) ∈ limits 𝓐 0
  wide (i) : ∀ D ∈ E.𝓔, ∀ φ ∈ (E.S i).wide D, hom i φ ∈ limits 𝓐 D
  bounded (q) : ∀ D ∈ E.𝓔, ∃ x ≥ (0 : ℝ), D ≤ x • Z q
  small (i) : ∀ D ∈ E.𝓔, ∀ θ > (0 : ℝ), ∀ᶠ n in late, D ≤ θ • Z (i, n)
  carried ⦃a b q φ⦄ : φ ∈ E.𝒮 a b q → Lies ∅ φ → φ = 0 ∨ level a ≤ level b ∧ hom q.1 φ ∈ limits 𝓐 ((level b - level a) • Z q)

structure Setting (H : (convex P).Convex) (c : Numbers) (T : ℚ) (k : ℕ) (𝓣 : Finset ℚ) (ε : ℝ) where
  (Y Y' : E.I × ℕ → X.Over)
  g : E.I × ℕ → Degrees X H
  r (q) : Ray (g q)
  𝒵 : E.I × ℕ → Set (P → ℝ)
  M (q) : Bool → (Y q).Mod H
  R (q a) : Submodule (Y q).Cᵐᵒᵖ ((total (M q)).obj a)
  S (q) : Presented (g q) c (c.step d) (𝒵 q) (R q) (Y' q)
  eqT : T = c.T
  half : c.T ≤ 1 / 2
  one : 1 ≤ c.K
  z : Fin k → E.I × ℕ → Deg H
  kills (i q) : (r q).Kills c.T (𝒵 q) (z i q)
  level : E.β → ℝ
  mem (b) : 3 * c.T ≤ level b ∧ level b ≤ c.K
  rows : ∀ t ∈ 𝓣, 2 * c.T ≤ t ∧ t ≤ c.K
  𝓐 : Set X.F
  copy (J) : Set.MapsTo (QuaternionForms.move J) 𝓐 𝓐
  sites : Site ↪ Site
  off : (placed Middle.taken)ᶜ ⊆ .range sites
  coeff : Coefficients E 𝓐 (r · |>.Z.1) level
  (x y : ℝ)
  polarisation_eq_neg_row (q) : (g q).h = -(r q).row x y
  alike (q) : Alike (g q).p (r q).Q (r q).Z (fun e => nearIn 𝓐 (e • (r q).Z.1)) (sites.trans third) ((fun t : ℚ => t - x) '' 𝓣) (.Icc (2 * c.T - y) (c.K - y)) ε (M q) (R q)
  hosts : FreeLatticeLimitHypotheses E.Z E.Q E.f
  deg (j) : E.Q j ∈ Deg H ∧ E.Z.W j ∈ Deg H
  j₀ : ℕ
  eqQ (q) : E.Q j₀ = (r q).Q
  dom (i) : ∃ k ≥ (0 : ℝ), ∀ n, Cvx (k • (g (i, n)).u - ⟨_, (deg (E.clock.idx i)).1⟩)
  volumes : ∀ b ∈ Set.Ioc 0 c.K, ∀ y ∈ Set.Ioc (0 : ℝ) 1, ∃ μ ≤ (2 * c.K) ^ d,
    HasVolumes (2 * frank n - 2) E.Z E.Q E.clock.fst E.T.𝒰 (fun q => ↑(b • (r q).Z + y • (r q).w)) (X.vol <| g · |>.u) μ
  stretch : ℚ := 1
  extra : E.β → E.I × ℕ → Deg H := 0
  aside : ∀ b, extra b = 0 ∨ b ∉ E.window ∧ ∀ q, Cvx (extra b q) ∧ Cvx ((1 - c.T) • (r q).Z - extra b q) := by intro; exact .inl rfl
  shifts : ∀ b, extra b = 0 ∨ ∃ μ ≤ (2 * c.K) ^ d,
    HasVolumes (2 * frank n - 2) E.Z E.Q E.clock.fst E.T.𝒰 (fun q => ↑(level b • (r q).Z + ((r q).w + extra b q))) (X.vol <| g · |>.u) μ := by intro; exact .inl rfl
  plain : extra = 0 ∨ ∀ a b q, E.𝒮 a b q = ∅ := by exact .inl rfl
  rows_interchanged : distant → ∀ a b i, ∀ θ > (0 : ℝ), ∀ᶠ n in late, ∀ φ ∈ E.𝒯 a b (i, n), (𝓣.Nonempty → level a ≤ level b ∧ extra b = extra a) ∧
    ∃ U, IsConvex U ∧ U ≤ ↑((level b + θ - level a) • (r (i, n)).Z + extra b (i, n) - extra a (i, n)) ∧ coeff.hom i φ ∈ limits 𝓐 U := by intro h; cases h
  bases : distant → ∀ (q : E.I × ℕ) ⦃U : P → ℝ⦄, IsConvex U →
    ∃ W, ∃ x ≥ (0 : ℝ), (E.S q.1).HasBases E.k ((E.S q.1).wide W) U 1 ∧ ∀ φ ∈ (E.S q.1).wide W, coeff.hom q.1 φ ∈ limits 𝓐 (x • (r q).Z.1) := by intro h; cases h

namespace Setting
variable {E} {H : (convex P).Convex} {c : Numbers} {T : ℚ} {k : ℕ} {𝓣 : Finset ℚ} {ε : ℝ} (A : Setting E H c T k 𝓣 ε) (γ : 𝔖) {t : ℚ} {b b' : ℝ} {q : E.I × ℕ} {W : Set Site}

abbrev scene := valued E fun q => (A.Y' q).flat

abbrev Sub (q) := Submodule (A.Y' q).flat.Cᵐᵒᵖ (A.S q).V

abbrev hodge (q : E.I × ℕ) : Deg H := ⟨_, (A.deg (E.clock.idx q.1)).1⟩

def IsLargeIndexLevel (q : E.I × ℕ) : Prop := A.j₀ ≤ E.clock.idx q.1

theorem eventually_isLargeIndexLevel : ∀ᶠ q in E.T.𝒰, A.IsLargeIndexLevel q := E.free.relative.lattices.runs.2 fun _ => A.j₀

theorem convex_hodge (q) : Cvx (A.hodge q) := A.hosts.nef _

theorem le_hodge (h : A.IsLargeIndexLevel q) : (A.r q).Q.1 ≤ (A.hodge q).1 := (A.eqQ q).ge.trans (E.free.holds.mono h)

def V (q : E.I × ℕ) : Type := Sited γ (A.S q).V

instance : AddCommGroup (A.V γ q) := inferInstanceAs (AddCommGroup (Sited ..))
instance : Module (A.Y' q).flat.Cᵐᵒᵖ (A.V γ q) := inferInstanceAs (Module _ (Sited ..))
instance values : Module (E.S q.1).Φ (A.V γ q) := .compHom (A.S q).V ((A.S q).ρ.comp ((up (A.Y' q)).comp (A.coeff.hom q.1).toRingHom))
instance comm : SMulCommClass (E.S q.1).Φ (A.Y' q).flat.Cᵐᵒᵖ (A.V γ q) := ⟨fun _ _ _ => ((A.S q).ρ _).map_smul ..⟩

def Takes (W : Set Site) (q) (θ : ℝ) (U U' : A.Sub q) : Prop := ∀ φ ∈ limits A.𝓐 (θ • (A.r q).Z.1), Lies Wᶜ φ → U ≤ U'.comap ((A.S q).ρ (up _ φ))

theorem const_mem (q c) : A.coeff.hom q.1 (emb E.k _ c) ∈ limits A.𝓐 ((0 : ℝ) • (A.r q).Z.1) := (zero_smul ℝ (A.r q).Z.1).symm ▸ A.coeff.const ..

structure Based (W : Set Site) (U : ℝ → ∀ q, A.Sub q) : Prop where
  takes (q : E.I × ℕ) ⦃a b : E.β⦄ : A.level a ≤ A.level b → A.Takes W q (A.level b - A.level a) (U (A.level a) q) (U (A.level b) q)
  near (b : E.β) (i) : ∀ ε > 0, ∀ᶠ θ in 𝓝[>] 0, (∀ n, A.Takes W (i, n) θ (U (A.level b) _) (U (A.level b + θ) _)) ∧
    ulim late (fun n => Rk (U (A.level b + θ) (i, n)) (U (A.level b) (i, n))) ≤ ε

variable {A}

theorem Based.iSup {κ : Type} [Fintype κ] {U : κ → ℝ → ∀ q, A.Sub q} (h : ∀ i, A.Based W (U i)) : A.Based W fun b q => ⨆ i, U i b q := by
  have takes {q θ b b'} (h : ∀ i, A.Takes W q θ (U i b q) (U i b' q)) : A.Takes W q θ (⨆ i, U i b q) (⨆ i, U i b' q) :=
    fun φ m l => iSup_le fun i => (h i φ m l).trans (Submodule.comap_mono (le_iSup (U · b' q) i))
  refine ⟨fun q _ _ l => takes fun i => (h i).takes q l, fun b i ε z => (eventually_all.2 fun j => (h j).near b i (ε / Fintype.card κ) (by simpa using z.ne')).mono fun θ k =>
    ⟨fun n => takes fun j => (k j).1 n, ?_⟩⟩
  refine le_trans (ultralimit_mono (g := fun n => ∑ j, Rk (U j (A.level b + θ) (i, n)) (U j (A.level b) (i, n))) (.of_forall fun n =>
    (Rk.iSup_le_sum ..).trans (Finset.sum_le_sum fun j _ => Rk.anti_right (le_iSup (U · (A.level b) (i, n)) j)))) ?_
  rw [ultralimit_sum]; exact (Finset.sum_le_sum fun j _ => (k j).2).trans (by simpa using ENNReal.mul_div_le)

theorem Based.inf {U U'} (h : A.Based W U) (k : A.Based W U') : A.Based W fun b q => U b q ⊓ U' b q :=
  ⟨fun q _ _ l φ m s => inf_le_inf (h.takes q l φ m s) (k.takes q l φ m s), fun b i ε z => ((h.near b i _ (ENNReal.half_pos z.ne')).and (k.near b i _ (ENNReal.half_pos z.ne'))).mono
    fun _ ⟨h, k⟩ => ⟨fun n φ m s => inf_le_inf (h.1 n φ m s) (k.1 n φ m s),
      (ultralimit_mono (.of_forall fun _ => Rk.inf_inf ..)).trans (ultralimit_add₂.trans_le ((add_le_add h.2 k.2).trans (ENNReal.add_halves ε).le))⟩⟩

theorem spread_le {U U' : A.Sub q} {θ D} (h : A.Takes W q θ U U') (m : D ∈ E.𝓔) (l : D ≤ θ • (A.r q).Z.1) :
    spreadOff (R := fun q => (A.Y' q).flat.Cᵐᵒᵖ) (N := A.V γ) E.S W D q (site γ U) ≤ site γ U' :=
  Submodule.span_le.2 fun _ ⟨φ, i, k, _, j, e⟩ => e ▸ h _ (limits_mono _ l (A.coeff.wide _ D m φ i)) ((OpHom.lies_iff _).2 k) j

theorem Based.isBased {U} (h : A.Based W U) (b) : IsBased (N := A.V γ) E.k E.S (limitOf E.T.𝒰 fun q => (A.Y' q).flat) E.𝓔 W fun q => site γ (U (A.level b) q) :=
  ⟨fun q c l => h.takes q le_rfl _ ((sub_self (A.level b)).symm ▸ A.const_mem q c) ((OpHom.lies_iff _).2 ((OpHom.lies_iff _).2 l)),
    fun i D m => bot_unique <| le_of_forall_gt_imp_ge_of_dense fun ε z =>
    let ⟨θ, k, p⟩ := ((h.near b i ε z).and self_mem_nhdsWithin).exists
    (ultralimit_mono ((A.coeff.small i D m θ p).mono fun n l => (Rk.mono_left (spread_le γ (k.1 n) m l)).trans (Rk_site ..).le)).trans k.2⟩

theorem Based.carried {U} (h : A.Based W U) : Carried (R := fun q => (A.Y' q).flat.Cᵐᵒᵖ) (N := A.V γ) E.𝒮 fun b q => site γ (U (A.level b) q) := fun _ _ q _ m k v i => by
  obtain rfl | ⟨l, m⟩ := A.coeff.carried m k
  exacts [by rw [zero_smul]; exact zero_mem _, h.takes q l _ m ((OpHom.lies_iff _).2 (k.mono (Set.empty_subset _))) i]

variable (A)

theorem respects (m : t ∈ 𝓣) (x : 2 * c.T ≤ b) (l : b ≤ b') (y : b' ≤ c.K) :
    A.Takes (placed Middle.taken) q (b' - b) ((A.S q).Rel ((A.r q).row t b)) ((A.S q).Rel ((A.r q).row t b')) := by
  intro φ i lies
  obtain ⟨f, lim, rfl⟩ := exists_moved _ A.copy i (lies.mono A.off)
  obtain ⟨⟨_, _⟩, _, _⟩ := And.intro (A.rows t m) (And.intro A.half c.mem.1)
  rw [up_mk]
  refine (A.S q).keeps ((A.r q).pos (t - c.T) (b - c.T) (1 - c.T) (by rw [(A.r q).eq]; module)).1 fun ε z => ?_
  obtain ⟨θ₀, p, h⟩ := (A.alike q).base _ ⟨t, m, rfl⟩ (b - A.y) ⟨by linarith, by linarith⟩ (b' - A.y) ⟨by linarith, by linarith⟩ (by linarith) ε z
  rw [sub_sub_sub_cancel_right] at h
  filter_upwards [Ioc_mem_nhdsGT (half_pos p)] with θ ⟨θ0, small⟩
  have cv := (A.g q).cu.smul θ0.le
  filter_upwards [lim.eventually h, (tendsto_comap_iff.1 (tendsto_inf.1 ((nearIn_move _ A.sites (A.copy _)).comp lim)).1).eventually
    (eventually_fraction ((A.r q).cZ.smul (sub_nonneg.2 l)) cv (vol_pos (A.g q).big ((A.g q).ample.smul θ0)) θ0)] with j h ⟨σ, x, s, y, rank, near⟩
  have eq (b) : (A.r q).row t b + (A.g q).h = (t - A.x) • (A.r q).Q + (b - A.y) • (A.r q).Z := by rw [A.polarisation_eq_neg_row]; module
  exact ⟨by rw [eq, eq, ← move_third, Transport.move_trans]; exact h.mono (A.g q).cp (by linarith) le_rfl,
    _, σ, s, cv, show Cvx _ from Cvx.zero.congr, x, X.self.sec_le (le_of_eq (by push_cast; module)) y, rank, near⟩

theorem exists_offset (i : E.I) : ∃ s ∈ Set.Ioo (-c.step d) 0, ∀ t ∈ 𝓣, ∀ b, ∀ ε > 0, ∀ᶠ θ in 𝓝[>] 0,
    ulim late (fun n => Rk ((A.S (i, n)).Rel ((A.r (i, n)).row t (A.level b + θ + s))) ((A.S (i, n)).Rel ((A.r (i, n)).row t (A.level b + s)))) ≤ ε := by
  obtain ⟨p, half, -⟩ := c.step_spec d
  let U (t : ℚ) b s n := (A.S (i, n)).Rel ((A.r (i, n)).row t (A.level b + s))
  have mono {t} (m : t ∈ 𝓣) (b n) : MonotoneOn (U t b · n) (.Ioo (-c.step d) 0) := fun s x s' y l v k => by
    simpa using A.respects (q := (i, n)) m (by linarith [(A.mem b).1, x.1]) (add_le_add le_rfl l) (by linarith [(A.mem b).2, y.2]) _
      (limits_mono _ (smul_nonneg (by linarith) (A.r _).nonneg.2.1) (A.coeff.const i 1)) (.of_fixed (by simp)) k
  obtain ⟨s, no, mem⟩ := ((Set.countable_iUnion fun x : 𝓣 × E.β => MonotoneOn.countable_not_continuousWithinAt (s := .Ioo (-c.step d) 0)
    (f := fun s => ulim late fun n => Rk (U x.1 x.2 s n) ⊥) fun _ a _ b l => ultralimit_mono (.of_forall fun n => Rk.mono_left (mono x.1.2 x.2 n a b l))).dense_compl ℝ).exists_between (neg_neg_of_pos p)
  refine ⟨s, mem, fun t m b ε z => ?_⟩
  have lim := (not_not.1 fun k => no (Set.mem_iUnion.2 ⟨(⟨t, m⟩, b), mem, k⟩)).continuousAt (Ioo_mem_nhds mem.1 mem.2)
  obtain ⟨⟨⟨_, _⟩, _, _⟩, ⟨_, _⟩, _⟩ := And.intro (And.intro (A.rows t m) (A.mem b)) (And.intro mem A.one)
  have fin : ulim late (fun n => Rk (U t b s n) ⊥) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ultralimit_le (.of_forall fun n => (Rk.mono_left ((A.S _).links.le _)).trans
    ((A.S (i, n)).size ((A.r (i, n)).pos t (A.level b + s) 1 (by module)).1 c.K0 ((A.r (i, n)).pos (c.K - t) (c.K - A.level b - s) (c.K - 1) (by rw [(A.r (i, n)).eq]; module)).1)))
  filter_upwards [nhdsWithin_le_nhds (((continuous_const_add s).tendsto' 0 s (add_zero s)).eventually (lim.eventually_le_const (ENNReal.lt_add_right fin z.ne'))),
    Ioo_mem_nhdsGT (neg_pos.2 mem.2)] with θ le k
  rw [add_right_comm, add_assoc]
  refine (ENNReal.add_le_add_iff_right fin).1 (le_trans (ultralimit_add₂.ge.trans (ultralimit_mono (.of_forall fun n => le_of_eq ?_))) (le_trans le (add_comm ..).le))
  exact Rk.add_of_le (mono m b n mem ⟨by linarith [k.1], by linarith [k.2]⟩ (by linarith [k.1])) bot_le

open Classical in
def rel (t : ℚ) (b : ℝ) (q) : A.Sub q := if t ∈ 𝓣 then (A.S q).Rel ((A.r q).row t (b + (A.exists_offset q.1).choose)) else ⊥

theorem based_rel (t) : A.Based (placed Middle.taken) (A.rel t) := by
  unfold rel
  by_cases m : t ∈ 𝓣 <;> simp only [m, ite_true, ite_false]
  swap; · exact ⟨fun _ _ _ _ _ _ _ => bot_le, fun _ _ _ _ => .of_forall fun _ => ⟨fun _ _ _ _ => bot_le, ultralimit_le (by simp)⟩⟩
  obtain ⟨_, half, -⟩ := c.step_spec d
  refine ⟨fun q a b l => ?_, fun b i ε z => ?_⟩
  · obtain ⟨⟨_, _⟩, -⟩ := (A.exists_offset q.1).choose_spec
    exact add_sub_add_right_eq_sub (A.level b) _ _ ▸ A.respects m (by linarith [(A.mem a).1]) (add_le_add l le_rfl) (by linarith [(A.mem b).2])
  obtain ⟨⟨_, neg⟩, h⟩ := (A.exists_offset i).choose_spec
  filter_upwards [h t m b ε z, Ioo_mem_nhdsGT (neg_pos.2 neg)] with θ le ⟨_, _⟩
  exact ⟨fun n => by convert A.respects (q := (i, n)) (b := A.level b + _) (b' := A.level b + θ + _) m _ _ _ using 1 <;> linarith [(A.mem b).1, (A.mem b).2], le⟩

structure Piece where
  Z (q : E.I × ℕ) : Deg H → A.Sub q
  (m : ℝ) (o : Prop)
  mem : m ∈ Set.Ioc 0 (c.m + c.m')
  image (q : E.I × ℕ) : IsImage (A.S q).ρ (m / X.vol (A.g q).u) (Z q) o
  wide (q : E.I × ℕ) {a b : Deg H} {s} : Cvx a → Cvx b → s ∈ (A.Y' q).wideSec ↑(b - a) → Z q a ≤ (Z q b).comap ((A.S q).ρ s)
  s : ℚ
  B : E.I × ℕ → Deg H
  low (q : E.I × ℕ) : Cvx (c.T • (A.r q).Z + B q - (1 / 2 : ℝ) • (A.r q).w)
  high (q : E.I × ℕ) : Cvx ((A.r q).Z + (A.r q).w - B q)

namespace Piece
variable {A} (π : A.Piece)

abbrev lat (b : ℝ) (D : P → ℝ) (q) : A.Sub q := ⨆ _ : A.IsLargeIndexLevel q, gen (TestsBoundedBy.even.trans third) (A.S q).ρ (π.Z q (b • (A.r q).Z + π.B q)) D

theorem ample (l : c.T ≤ b) (q) : IsAmple (X.self.all.rich H) (b • (A.r q).Z + π.B q) :=
  ample_of (A.r q).ample one_half_pos ((π.low q).add ((A.r q).cZ.smul (sub_nonneg.2 l))).congr _

theorem cvx (z : 0 ≤ t) (l : c.T ≤ b) (q) : Cvx ((t : ℝ) • A.hodge q + (b • (A.r q).Z + π.B q)) := ((A.convex_hodge q).smul (by positivity)).add (Covers.cvx (π.ample l q))

theorem lattice_eq_of_convex {a : Deg H} (x : Cvx a) (l : c.T ≤ b) (h : A.IsLargeIndexLevel q) : π.lat b a q = π.Z q (a + (b • (A.r q).Z + π.B q)) :=
  (iSup_pos h).trans ((π.image q).gen_eq _ (ample_of (π.ample l q) one_pos Cvx.zero.congr _) x)

theorem lat_eq (z : 0 ≤ t) (l : c.T ≤ b) (h : A.IsLargeIndexLevel q) : E.clock.fst.row E.Q (π.lat b) t q = π.Z q ((t : ℝ) • A.hodge q + (b • (A.r q).Z + π.B q)) :=
  by rw [← π.lattice_eq_of_convex ((A.convex_hodge q).smul (x := t) (by positivity)) l h, Submodule.coe_smul]

theorem lat_cases (b t q) : E.clock.fst.row E.Q (π.lat b) t q = ⊥ ∨ 0 ≤ t ∧ A.IsLargeIndexLevel q := or_iff_not_imp_right.2 fun no => bot_unique <| iSup_le fun h => gen_le (A.S q).closed fun s m => by
  have z : (t : ℝ) < 0 := mod_cast not_le.1 (no ⟨·, h⟩)
  simp [sec_neg (A.r q).cQ (A.r q).grows z (X.self.sec_le (fun p => mul_le_mul_of_nonpos_left (A.le_hodge h p) z.le) m)]

theorem takes (x : c.T ≤ b) (l : b ≤ b') (t q) : A.Takes W q (b' - b) (E.clock.fst.row E.Q (π.lat b) t q) (E.clock.fst.row E.Q (π.lat b') t q) := fun φ m _ => by
  obtain e | ⟨z, h⟩ := π.lat_cases b t q
  · exact e.trans_le bot_le
  rw [π.lat_eq z x h, π.lat_eq z (x.trans l) h]
  exact π.wide q (π.cvx z x q) (π.cvx z (x.trans l) q) (wideSec_mono (le_of_eq (by push_cast; module)) (up_mem _ _ ((A.r q).cZ.smul (sub_nonneg.2 l)) m))

theorem based (t) : A.Based W fun b => E.clock.fst.row E.Q (π.lat b) t := by
  have low (b) : c.T ≤ A.level b := by linarith [(A.mem b).1, c.mem.1]
  refine ⟨fun q a _ l => π.takes (low a) l t q, fun b i ε p => ?_⟩
  obtain ⟨k, k0, dom⟩ := A.dom i
  filter_upwards [Ioc_mem_nhdsGT one_pos, (ENNReal.tendsto_ofReal ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul
    ((c.m + c.m') * (2 * (t * k + c.K + 1) + 1) ^ d))).eventually_le_const (u := ε) (by simpa using p)] with θ ⟨θ0, _⟩ small
  refine ⟨fun n => by simpa only [add_sub_cancel_left] using π.takes (low b) (le_add_of_nonneg_right θ0.le) t (i, n), ultralimit_le (.of_forall fun n => ?_)⟩
  obtain e | ⟨z, h⟩ := π.lat_cases (A.level b + θ) t (i, n)
  · rw [e, Rk.bot_left]; exact zero_le
  obtain ⟨_, _, t0 : (0 : ℝ) ≤ t⟩ := And.intro (A.mem b).2 (And.intro c.K0 (Rat.cast_nonneg (K := ℝ) |>.2 z))
  have := mul_nonneg t0 k0
  rw [π.lat_eq z (low b) h, π.lat_eq z ((low b).trans (le_add_of_nonneg_right θ0.le)) h]
  exact ((π.image _).slow (k := t * k + c.K + 1) (θ := θ) π.mem (π.cvx z (low b) _)
    ((((π.high (i, n)).add ((dom n).smul t0)).add ((A.r (i, n)).pos (c.K + 1) (c.K - A.level b) c.K rfl).1).congr (by rw [(A.r (i, n)).eq]; module))
    ((A.r (i, n)).pos 0 θ 0 (by module)) ((A.r (i, n)).pos θ 0 θ (by rw [(A.r (i, n)).eq]; module)).1 ⟨θ0.le, by linarith⟩).2.trans small

end Piece

def whole : A.Piece := ⟨fun q => (A.S q).Γ, _, _, ⟨c.m0, le_add_of_nonneg_right c.m'0.le⟩, fun q => (A.S q).free, fun q _ _ _ x y m => ((A.S q).wide x y m).1, 0, fun q => (A.r q).w,
  fun q => ((A.r q).pos 0 c.T (1 / 2) (by module) le_rfl c.mem.1.le).1, fun q => (A.r q).cZ.congr⟩

def piece (j : Bool) : Option (Fin k) → A.Piece
  | none => ⟨fun q => ((A.S q).side j).Z, _, _, ⟨c.m'0, le_add_of_nonneg_left c.m0.le⟩, fun q => ((A.S q).side j).image, fun q _ _ _ x y m => ((A.S q).wide x y m).2 j, T,
    fun q => (1 - c.T) • (A.r q).w - c.T • (A.r q).Z, fun q => ((cvx (A.r q).ample).smul (sub_nonneg.2 A.half)).congr, fun q => have := c.mem.1; ((A.r q).pos 0 (1 + c.T) c.T (by module)).1⟩
  | some i => { A.whole with
    B := fun q => (A.r q).w - A.z i q
    low := fun q => ((A.kills i q).small.2.add ((cvx (A.r q).ample).smul one_half_pos.le)).congr
    high := fun q => ((A.kills i q).small.1.add ((A.r q).cZ.smul (sub_nonneg.2 c.mem.2))).congr }

abbrev sub (j : Bool) (t : ℚ) (b : ℝ) (q) : A.Sub q := ⨆ i, E.clock.fst.row E.Q ((A.piece j i).lat b) (t - (A.piece j i).s) q

end Setting

end FormsAsCovers.Summit.Robustness.Covers
