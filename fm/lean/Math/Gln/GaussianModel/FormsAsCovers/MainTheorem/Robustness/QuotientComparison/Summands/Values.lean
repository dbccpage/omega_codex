import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.UniformModulus.InfinitelyManyTerms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Sums.Main

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Inner

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Maass Summit.Prime.Strong Set
open Robustness.Covers (Cvx)

variable {B : Ground} {P : Type} [Limit.Divisors P] {d : ℕ} {X : Model P d} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {h : B.SplitsAt tripleUltrafilter} {f : X.self.C →ₒ B.E} {R : Inner X.self H A}

set_option maxHeartbeats 1600000 in
theorem AreThin.isSturdy {𝓩 : Set (Deg H)} {𝓞 : AddSubmonoid (Deg H)} {p : Deg H} {D : ℕ → Deg H} {Ψ : P → ℝ} {J : ℕ} {c C e : ℝ} {cell} (k : AreThin h f (C • p) 𝓩 fun _ : Unit => R) (O : CellChoice f cell)
    (liftingCondition : R.IsFed f) (cp : Cvx p) (nef : ∀ Z ∈ 𝓞, Cvx Z) (base : ∀ Z, (∀ x ≥ (0 : ℝ), x • Z ∈ 𝓞) → Z.1 ∈ Icc 0 Ψ → Z ∈ 𝓩) (pos : 0 ≤ c ∧ 0 ≤ e ∧ 0 ≤ Ψ) (large : (2 * J + 1) * c ≤ C)
    (slope : ∀ᶠ m : ℕ in hyperfilter ℕ, (D m).1 ≤ (e * m) • Ψ) : Rays.IsSturdy (hyperfilter ℕ) 𝓞 p D J c (bed O h liftingCondition) := fun r u amid => by
  obtain ⟨c0, e0, Ψ0⟩ := pos
  refine k.imp fun V ⟨V0, k⟩ ω ω0 => ?_
  obtain ⟨ε, ε0, lt⟩ := exists_pos_mul_lt ω0 (O.V.k * 13)
  obtain ⟨ρ, ρ0, k⟩ := k ε ε0
  obtain ⟨L, S, size, thin⟩ := k ()
  obtain ⟨E, E1, vast⟩ := exists_ge_ge 1 ((2 * J + 1) * c * e)
  suffices ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ᶠ m in hyperfilter ℕ, ∀ x ∈ Icc (1 : ℝ) J, (bed O h liftingCondition m).R.dim (x • r m + u m) ≤ V ∧ Robustness.Values.Hall (bed O h liftingCondition m).R (x • r m + u m) (θ ^ 3 • r m) ω by
    filter_upwards [(tendsto_pos (φ := (· ^ ((3 : ℕ) : ℝ)⁻¹)) (Real.continuous_rpow_const (by simp)) (by simp) fun _ _ => by positivity).eventually this, self_mem_nhdsWithin] with θ k z
    rwa [Real.rpow_inv_natCast_pow (le_of_lt z) three_ne_zero] at k
  filter_upwards [Ioc_mem_nhdsGT one_half_pos, (tendsto_pos (φ := fun x => (x + x ^ 3) * E) (by fun_prop) (by simp) fun _ _ => by positivity).eventually (Ioc_mem_nhdsGT (half_pos ρ0)),
    (tendsto_pos (φ := (3 ^ d * · * ((V + 1 + 1) ^ 2 * V))) (by fun_prop) (by simp) fun _ _ => by positivity).eventually (Ioc_mem_nhdsGT ε0)] with θ ⟨θ0, half⟩ narrow small
  filter_upwards [Nat.hyperfilter_le_atTop (thin.and (eventually_gt_atTop 0)), slope] with m ⟨thin, m0⟩ slope x ⟨lo, hi⟩
  obtain ⟨⟨a, pa, ⟨cr, hr⟩, am, -, ba, eff⟩, b, pb, ⟨cu, hu⟩, -, -, bb, -⟩ := amid m
  generalize r m = r, u m = u at cr hr am eff cu hu ⊢
  have ca {x : ℝ} (z : 0 ≤ x) := nef _ (pa x z).1; have cb {x : ℝ} (z : 0 ≤ x) := nef _ (pb x z).1
  have cv : Cvx r := (cr.add (ca zero_le_one)).congr; have θ3 := pow_pos θ0 3; have κ0 : 0 < E * m := by positivity
  have row {y : ℝ} (z : 1 / 2 ≤ y) (l : y ≤ J) : letI s := y • r + u; Weak.ample H s ∧ (R.length s ≤ V ∧ R.n s ≤ V + 1) ∧ ∀ t > 0, t ≤ θ + θ ^ 3 →
      R.length (s + t • r) ≤ R.length s + ε ∧ L O.V.cell m s (t • r) ε := by
    have y0 := one_half_pos.trans_le z
    have mem := base ((E * m)⁻¹ • (y • a + b)) (fun t t0 => by simpa only [smul_add, smul_smul] using add_mem (pa (t * ((E * m)⁻¹ * y)) (by positivity)).1 (pb (t * (E * m)⁻¹) (by positivity)).1)
      ⟨smul_nonneg (inv_pos.2 κ0).le (add_nonneg (smul_nonneg y0.le ba.1) bb.1), fun q => (inv_mul_le_iff₀ κ0).2 (show y * a.1 q + b.1 q ≤ _ by
        have : 0 ≤ Ψ q := Ψ0 q
        grw [show a.1 q ≤ (c + c) * (D m).1 q from ba.2 q, show b.1 q ≤ c * (D m).1 q from bb.2 q, show (D m).1 q ≤ e * m * Ψ q from slope q, l, ← vast]; exact le_of_eq (by ring))⟩
    have under : Under (C • p) ((E * m)⁻¹ • (y • a + b)) (y • r + u) := ⟨_, κ0.le, by
      rw [smul_inv_smul₀ κ0.ne']; exact ⟨((cr.smul y0.le).add cu).congr, (((hr.smul y0.le).add hu).add (cp.smul (x := C - (2 * y + 1) * c) (by nlinarith only [large, l, c0]))).congr⟩⟩
    refine ⟨(by module : y • (r - a) + (y • a + (u - b) + (1 : ℝ) • b) = y • r + u) ▸ (Weak.ample H).add (Transport.IsAmple.smul (A := X.self.all.rich H) (am trivial) y0)
      (((ca y0.le).add cu).add (cb zero_le_one)), size _ mem _ under, fun t t0 le => (thin _ mem _ under _ (cv.smul t0.le) ?_).imp_right (· O.V)⟩
    have short : t * E ≤ ρ / 2 := by grw [le]; exact narrow.2
    have E0 := one_pos.trans_le E1; have less : t ≤ ρ := by nlinarith only [short, E1, t0, ρ0]
    rw [← Nat.cast_smul_eq_nsmul ℝ m, smul_smul (m : ℝ), mul_inv_rev, mul_inv_cancel_left₀ (by positivity)]
    exact ((((hr.smul t0.le).add (cp.smul (x := ρ * C - t * (c + c)) (sub_nonneg.2 (mul_le_mul less (by nlinarith only [large, lo, hi, c0]) (by positivity) ρ0.le)))).add
      (ca (x := ρ * y * E⁻¹ - t) (sub_nonneg.2 ((le_mul_inv_iff₀ E0).2 (by nlinarith only [short, z, ρ0]))))).add (cb (x := ρ * E⁻¹) (by positivity))).congr
  obtain ⟨⟨ga, sa, ta⟩, gb, sb, tb⟩ := And.intro (row (by linarith only [lo]) hi) (row (y := x - θ) (by linarith only [lo, half]) (by linarith only [hi, θ0]))
  obtain ⟨grow, last⟩ := ta _ θ3 (le_add_of_nonneg_left θ0.le)
  have step : (x - θ) • r + u + θ • r = x • r + u := by module
  exact ⟨((Weak.Action.rk_map ..).trans (R.dim_rows h cell m ga)).trans_le sa.1, Weak.StrongHallCondition.hall (hall O h S ga (cv.smul θ3.le)
    (let _ := O.consts m; fun s n u => (((S.cut O.V (O.plain m)).2.snd.2 ga (cv.smul θ3.le) last ε0.le).2 grow s n u).trans (by gcongr; linarith only [ε0]))
    (kernels_new O h S gb cv (eff trivial) ⟨θ0, by linarith only [half]⟩ (by positivity) (by have : 0 ≤ R.length ((x - θ) • r + u) := Mx.rk_nonneg _; grw [sb.2, sb.1]) ε0 small.2
      (tb _ (by positivity) le_rfl).2 step (step ▸ (tb _ θ0 (le_add_of_nonneg_right θ3.le)).1) grow) (by linarith only [lt]))⟩

end FormsAsCovers.Summit.Prime.Inner

namespace FormsAsCovers.Summit.Prime.Inner.Folding.Term

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone Pairs
open Robustness.Compare (hit table Mimics IsGuided)
open Robustness.Covers (Cvx)
open Robustness.Exact (off)
open Summit.Model.Over (mem_step)

variable {B : Ground} {P ν : Type} [Limit.Divisors P] {d N W m : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ν] [DecidableEq ν]
  {𝔸 : ν → Window 𝕏.self H d} {R Q : Inner 𝕏.self H A} {h : B.SplitsAt tripleUltrafilter} {g : ν → Deg H} {F : Q.Folding fun l : Finset (Fin (d + 1)) × ν => g l.2 + #l.1 • (𝔸 l.2).h} {p : Q.Poles h}
  {f : 𝕏.self.C →ₒ B.E} {Θ : Ray 𝕏.self H N} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {c : B.Cell tripleUltrafilter} {X Y : c.Sub} {a : Deg H} {η : ℝ}
  {S : F.Term p R f Θ W} (O : CellChoice f c) {b u : Deg H}

set_option maxHeartbeats 800000 in
theorem act_zero (u0 : 0 ≤ u.1) (kills : ∀ ⦃a b : Deg H⦄, Cvx a → Cvx b → ∀ t ∈ 𝕏.self.all.sec ↑(b - a - u), R.on c m a b (fun _ => t) = 0) (p : Cvx a) (q : Cvx (a + u)) :
    (((R.twist S.cv).cone h c m).map (O.φ m)).module.act a (a + u) (𝕏.self.all.of u 1) = 0 := by
  have mem := 𝕏.self.all.one u0
  have deg : 𝕏.self.all.of u 1 ∈ 𝕏.self.all.deg H (a + u - a) := by simpa using Tests.Filtration.of_mem ..
  refine ModuleCat.hom_ext (LinearMap.ext fun v => (((R.twist S.cv).cone h c m).map (O.φ m)).val_injective q (((((R.twist S.cv).cone h c m).map (O.φ m)).val_act p q deg v).trans ?_))
  have zero := kills (p.add S.cv) (q.add S.cv) 1 (𝕏.self.all.one (by simp))
  rw [Tests.Filtration.value_of mem]
  change ((R.on c m (a + S.o) (a + u + S.o) fun _ => 1).map R.hide).map (O.φ m) *ᵥ _ = _
  rw [zero]; simp

set_option maxHeartbeats 800000 in
theorem serene {le : X ≤ Y} {𝒯 𝓞 n μ} (k : (S.leaf m O le).IsTorsionReduced 𝒯 𝓞 b n (.ofReal η)) (x : S.tuple.IsTrue c X) (y : S.tuple.IsTrue c Y) (row : ∃ k, g k = S.o) (pos : 0 ≤ η) (u0 : 0 ≤ u.1)
    (size : exc (Y m) (X m) ≤ μ) (kills : ∀ ⦃a b : Deg H⦄, Cvx a → Cvx b → ∀ t ∈ 𝕏.self.all.sec ↑(b - a - u), R.on c m a b (fun _ => t) = 0) :
    Rays.SummandHypotheses (bed O h (S.ready.twist S.cv).sound m) (S.leaf m O le).Y ((S.leaf m O le).torsion 𝒯) 𝓞 u b n η (η + (d + 1) * μ) := by
  obtain ⟨i, row⟩ := row
  refine Rays.serene_of_pow_dvd_ramDeg k ⟨_, (S.leaf m O le).of, fun a am => ((S.leaf m O le).odd am _ (by simp)).2⟩
    (fun a q => (((R.twist S.cv).cone h c m).map (O.φ m)).ne_top q ⊤ ⊥) (fun a p q => ?_) ⟨pos, (exc_nonneg ..).trans size⟩
    ((length_le (m := m) (a := 0) O x y Cvx.zero (i := (∅, i)) (by simp [row])).trans (ENNReal.ofReal_le_ofReal size))
  exact act_zero O u0 kills p q

variable (S) in
set_option maxHeartbeats 800000 in
theorem eventually_reads {K j} (ρ : (S.weak O).FiniteModuleReading K) (x : S.tuple.IsTrue c X) (y : S.tuple.IsTrue c Y) (le : X ≤ Y) (lt : S.tuple.cellKoszulLength c X Y < η) (far : j ≤ K ∧ j ≤ W ∧ N ≤ W)
    {δ μ} (large : N * ((d + 2) * η) ≤ δ) (size : exc (Ground.Cell.limit Y) (Ground.Cell.limit X) < μ) : ∀ᶠ m in hyperfilter ℕ, letI M := ρ.mod (S.sub O Y) (S.sub O X) m
    Generic.Casts (S.part m X Y O) ((Transport.Frame.rowModuleFunctor _ _).obj M) (Rays.bare 𝕏.self H) (Θ.D.h m) j δ ∧ ∀ n ∈ Icc 1 j, RamanujanBound.len (M.obj (n • Θ.D.h m)) ≤ μ + δ := by
  have η0 : 0 < η := (ge_of_tendsto' (Tuple.tendsto_homology h x y le) fun _ => exc_nonneg ..).trans_lt lt
  obtain ⟨E, -, round⟩ := ρ.rounds (S.steady O X) (S.steady O Y) (η := (d + 2) * η) (by positivity) ((flawed (O := O) x y le lt).mono fun _ k j i => k j (Icc_subset_Icc_right far.2.2 i))
  filter_upwards [round.filter_mono (congrArg _ Θ.on.filter).ge, (tendsto_exc_ultralimit (hyperfilter ℕ) Y X).eventually_le_const size] with m k light
  replace k := Rays.casts_bare k.1 large
  have sub : Generic.window (Rays.bare 𝕏.self H) (Θ.D.h m) j ⊆ Generic.window (Rays.bare 𝕏.self H) (Θ.D.h m) K := fun _ => .imp fun _ => .imp_left (Icc_subset_Icc_right far.1 ·)
  obtain ⟨φ, small⟩ := k.near
  refine ⟨⟨(k.finite <| sub ·), φ.mono sub, fun n i => small n (Icc_subset_Icc_right far.1 i)⟩, fun n i => ?_⟩
  obtain ⟨u, pole, eq⟩ : ∃ u ∈ p.degrees, Θ.𝔹.h + u = Θ.D.h m := ⟨_, nsmul_mem (show Θ.Φ ∈ p.degrees from ⟨_, S.poles.1⟩) ((S.weak O).w m), (S.weak O).eq m⟩
  obtain ⟨l, row, -⟩ := S.rows n (Icc_subset_Icc_right far.2.1 i)
  replace i := Icc_subset_Icc_right far.1 i
  have first := (StrongRankDescent.finite_of_off (Robustness.Compare.off_error (k.finite (Generic.rung i).2) (Generic.hasRows_rowModule _ _) (small n i))).2
  have second := (StrongRankDescent.finite_of_off (η := 0) (((S.isInverted m X Y O (nsmul_mem pole n).choose_spec).2.2 (nef Θ n) (show _ = n • Θ.D.h m by rw [← eq, smul_add])).trans_le bot_le)).2
  have third := ((rk_mod ..).trans_le (length_le (m := m) O x y (nef Θ n) (i := (∅, l)) (by simp [row]))).trans (ENNReal.ofReal_le_ofReal light)
  have z := (exc_nonneg ..).trans light; have δ0 : 0 ≤ δ := le_trans (by positivity) large
  rw [ENNReal.ofReal_zero, add_zero] at second
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg z δ0)).1 <| (Transport.Frame.length_gradedPoints_obj ..).ge.trans
    ((first.trans (add_le_add (second.trans third) le_rfl)).trans (ENNReal.ofReal_add z δ0).ge)

variable (S) in
theorem reads {K j} (ρ : (S.weak O).FiniteModuleReading K) (x : S.tuple.IsTrue c X) (y : S.tuple.IsTrue c Y) (le : X ≤ Y) (lt : S.tuple.cellKoszulLength c X Y < η) (far : j ≤ K ∧ j ≤ W ∧ N ≤ W)
    (τ : Robustness.Values.Ground (fun _ => H) O.𝕋 → ℝ) {δ} (large : N * ((d + 2) * η) ≤ δ) :
    Rays.Reads (H := fun _ => H) j δ (τ (ρ.mod (S.sub O Y) (S.sub O X))) (hyperfilter ℕ) Θ.D.h τ (S.part · X Y O) :=
  ⟨_, _, rfl, S.eventually_reads O ρ x y le lt far large (lt_add_one _)⟩

def HasValue {𝕋 : ℕ → Summit.Near.EvenSiteBaseChange 𝕏.self} {χ : ∀ m, _} (L : ∀ m, Leaf H (𝕋 m) (χ m)) (j : ℕ) (δ x : ℝ) (r : ℕ → Deg H) (τ : Robustness.Values.Ground (fun _ => H) 𝕋 → ℝ) : Prop :=
  Rays.Reads (H := fun _ => H) (𝕋 := 𝕋) j δ x (hyperfilter ℕ) r τ fun m => (L m).Y.mod (L m).X

variable (S) in
set_option maxHeartbeats 800000 in
theorem hasValue {K j} (ρ : (S.weak O).FiniteModuleReading K) (x : S.tuple.IsTrue c X) (y : S.tuple.IsTrue c Y) (le : X ≤ Y) (lt : S.tuple.cellKoszulLength c X Y < η) (far : j ≤ K ∧ j ≤ W ∧ N ≤ W)
    (τ : Robustness.Values.Ground (fun _ => H) O.𝕋 → ℝ) {δ} (large : N * ((d + 2) * η) ≤ δ) : HasValue (S.leaf · O le) j δ (τ (ρ.mod (S.sub O Y) (S.sub O X))) Θ.D.h τ :=
  S.reads O ρ x y le lt far τ large

end FormsAsCovers.Summit.Prime.Inner.Folding.Term
