import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.QuotientRoundings
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.TwistInvariantDensity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.LargeTwists
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.SmallSection

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit
open Grand.Limit Filter Topology Products Products.Lat Strong RamanujanBound RamanujanBound.Axes
open Transport (Dom cost cost_twist_constant_pos Test injective lossAt)
open Products.Generic (Site)
open Products.Rough (shift ex)
open Products.Rough.Remote (Agrees)

section
variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {𝒯 : Deg H → Set (Test H)} {K : ℝ} {F : Lat.Frame ι X H} {W : Lat.Stage F}

namespace Strong

variable (X 𝒯 K) in
def corners (h : Deg H) : Set (Test H) := {t | ∃ τ ∈ 𝒯 h, ∃ e, Dom (X.self.all.rich H) (K • h) e ∧ t = τ ∘ₗ Products.Rough.shift e}

theorem Grows.corners (g : Grows 𝒯) (K0 : 0 ≤ K) : Grows (corners X 𝒯 K) := fun h h' c _ ⟨τ, m, e, dom, eq⟩ =>
  ⟨τ, g c m, e, dom.mono (smul_sub K h' h ▸ (X.self.all.rich H).nef.smul_mem (x := h' - h) K0 c), eq⟩

theorem HasNorm.corners {U 𝒟 b a} (norm : HasNorm X 𝒯 U 𝒟 b a) (a0 : 0 ≤ a) (K) : HasNorm X (corners X 𝒯 K) U 𝒟 b (a * cost d K) := fun r r0 ω pos ε ε0 => by
  have := cost_twist_constant_pos d K
  filter_upwards [norm r r0 pos _ (div_pos ε0 this)] with ζ le
  filter_upwards [le]
  rintro N le Y R _ _ _ E h m o has s on _ ⟨τ, admits, e, (dom : Dom (Y.all.rich H) _ _), rfl⟩
  have nef := o.nef (Y := Y)
  replace le := le (E := (Shear.tw _ _ e).obj E) (m := cost d K * m) o has ⟨thick_iff.2 (squeeze_zero (fun _ => Transport.thin_nonneg ..) (fun _ => Transport.thin_tw nef dom ..)
    (by simpa using (thick_iff.1 s.1).const_mul (cost d K))), by grw [Transport.size_tw nef dom, s.2], fun η p z θ i => by grw [Transport.thin_tw nef dom, s.3 η p z θ i, mul_left_comm]⟩
    (fun D i => (on D i).imp fun _ => .imp_right Tests.Mods.kills_twist_obj.2) τ admits
  grw [Transport.size_tw nef dom, show _ = Products.Rough.shift e E.obj.chi from funext (Transport.Frame.chi_shift E e)] at le
  exact le.trans_eq (by field_simp)

theorem eventually_lossAt (S : Site W) {κ δ : ℝ} (κ0 : 0 < κ) (δ0 : 0 < δ) (μ : ℝ) : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ ⦃n⦄ ⦃Q : (W.Y n).Cx H⦄ ⦃g s⦄, Rough.IsTame (F.deg 1 n) κ (μ * W.unit n) Q →
    Dom ((W.Y n).all.rich H) (θ • F.deg 1 n) g → s ∈ injective (W.Y n) H → s ∈ (W.Y n).all.deg H g → ∀ i, lossAt (F.deg (S.far i) n) (F.deg (S.far i) n + g) s Q ≤ δ * S.unit n i := by
  obtain ⟨L, dom⟩ := ([S.g, S.g + S.L.up 1, S.g + Dir.slow.by 1, S.g + S.L.up 1 + Dir.slow.by 1].finite_toSet.eventually_all.2 fun g _ =>
    eventually_all.2 fun i => eventually_ge_atTop (g i : ℝ)).exists
  have := cost_twist_constant_pos d L; have := cost_twist_constant_pos d 1
  filter_upwards [Ioc_mem_nhdsGT one_half_pos, (((Real.continuous_rpow_const κ0.le).continuousWithinAt (x := 0)).tendsto.const_mul (16 * cost d L * (1 + cost d 1) * μ)).eventually_le_const
    (u := δ) (by simpa [κ0.ne'])] with θ m le n Q g s tame narrow inj mem i
  have u0 := W.pos n
  have near (e) (k : e ∈ [S.g, S.g + S.L.up 1, S.g + Dir.slow.by 1, S.g + S.L.up 1 + Dir.slow.by 1]) : lossAt (F.deg e n) (F.deg e n + g) s Q ≤ δ / 16 * W.unit n := by
    grw [lossAt_le (nef_deg 1 n) (dom_deg (K := L) (by simpa using dom e k) n), Transport.loss_le_thin inj mem, Robustness.Hodge.thin_le_thinAt (nef_deg 1 n) narrow m.2,
      show Transport.thinAt _ θ Q ≤ _ from (le_add_of_nonneg_right (mul_nonneg m.1.le (Transport.size_nonneg ..))).trans (tame θ ⟨m.1, by linarith only [m.2]⟩), ← le]
    linarith only
  have linear {u} (p : IsLeg (W.Y n) u) : Strong.IsLinear (fun a => lossAt a (a + g) s Q) u := by
    simpa only [Transport.lossAt_tw, zero_add, add_comm g] using p.isPencil.isLinear (Transport.isSize_lossAt 0 g s) Q
  have key := (linear (u := F.deg (S.L.up 1) n) (isLeg_deg W n _).1).square (linear (isLeg_deg W n 1).2) (F.deg S.g n) (2 ^ i) (2 ^ i)
  simp only [← (deg_legs S _ n).1, ← (deg_legs S _ n).2, ← Lat.Frame.deg_add] at key
  grw [Site.far, one_mul, Nat.cast_one, one_mul, ← Nat.cast_two (R := ℚ≥0), ← Nat.cast_pow, key, near _ (by simp), near _ (by simp), near _ (by simp), near _ (by simp), Site.unit,
    show (4 : ℝ) ^ i = 2 ^ i * 2 ^ i by rw [← mul_pow]; norm_num, ← sq, show ((2 ^ i : ℕ) + 1 : ℝ) ≤ 2 * 2 ^ i by push_cast; linarith only [one_le_pow₀ (n := i) (one_le_two (α := ℝ))]]
  linarith only

structure Pairing [NeZero d] (S : Site W) (n : ι) (h : Deg H) (v : ℕ × ℕ) (K κ μ x : ℝ) (ω : ℝ → ℝ) where
  (l o : Deg H)
  long : h + v.1 • F.deg (S.L.up 1) n + v.2 • F.deg (Dir.slow.by 1) n = l
  ne : l ≠ 0
  near : Dom ((W.Y n).all.rich H) (K • l) o
  E : (W.Y n).Cx H
  thick : Transport.IsThick E
  tame : Rough.IsTame (F.deg 1 n) κ (μ * W.unit n) E
  π : W.M n ⟶ Transport.Frame.rowsOf E
  Z : GradedSubmodules (W.M n)
  agrees : ∀ m ∈ Finset.Icc 1 (Summit.Generic.reach d), Agrees π (m • l + (F.deg S.g n + o)) (Z.1 _) (x * (v.1 * v.2 * W.unit n))
  R : Type
  [ring : Ring R]
  [algebra : Algebra ℚ R]
  [big : BigLength R]
  E' : ((W.Y n).all.axes H).Mod R
  V : GrMod ((W.Y n).all.deg H) (ModuleCat.{0} R)
  deep : ∀ θ ∈ Set.Ioc 0 1, Robustness.Hodge.gaugeOf l θ E' ≤ ω θ * (v.1 * v.2 * W.unit n)
  reads : Reads l V E' (2 * x * (v.1 * v.2 * W.unit n))
  same : SameRanks l V ((Transport.Frame.rowModuleFunctor _ _).obj ((Prime.Split.sq ⊤ Z).twist (F.deg S.g n + o)))

attribute [instance] Pairing.ring Pairing.algebra Pairing.big

noncomputable def Pairing.chi [NeZero d] {S : Site W} {n h v κ μ x ω} (T : Pairing S n h v K κ μ x ω) : Deg H → ℝ := Products.Rough.shift (-T.o) T.E'.obj.chi

set_option maxHeartbeats 800000 in
theorem HasNorm.eventually_compare [NeZero d] {U b a} (norm : HasNorm X 𝒯 U ∅ b a) (a0 : 0 ≤ a) (nb : IsConvex b.1) (S : Site W) {L : ι → ℕ} {N : ι → ℝ}
    (lim : Tendsto (fun n => (L n, N n)) F.𝒰 (atTop.curry atTop)) {γ : ℕ → ℝ} {ω : ℕ → ℝ → ℝ} (each : ∀ L, 0 < γ L ∧ Tendsto (ω L) (𝓝[>] 0) (𝓝 0)) (K0 : 0 < K) (Λ : ℝ) {ρ κ μ x ε : ℝ}
    (ρ0 : 0 < ρ) (κ0 : 0 < κ) (μ0 : 0 ≤ μ) (x0 : 0 ≤ x) (ε0 : 0 < ε) : ∀ᶠ n in F.𝒰, ∀ᶠ v : ℕ × ℕ in atTop,
      ∀ ⦃h : Deg H⦄, IsConvex (h.1 - (γ (L n) • H.1 + (ρ * N n) • b.1)) → IsConvex (h.1 - U) → Dom ((W.Y n).all.rich H) (Λ • F.deg 1 n) h → ∀ (T : Pairing S n h v K κ μ x (ω (L n))), ∀ τ ∈ 𝒯 T.l,
        |τ T.chi - τ (Products.Rough.shift (F.deg S.g n) T.E.obj.chi)| ≤ ((a + 1) * cost d K * Summit.Generic.Scale.slack d * (2 * x) + ε) * (v.1 * v.2 * W.unit n) := by
  have := cost_twist_constant_pos d K
  replace norm : HasNorm X 𝒯 U ∅ b (a + 1) := fun r p _ q ε z => (norm r p q ε z).mono fun _ k => k.mono fun _ le _ _ _ _ _ E h _ o u s on τ m =>
    (le o u s on τ m).trans (by linarith only [Transport.size_nonneg h E])
  obtain ⟨D, ⟨D0, D1⟩, dom⟩ := (((eventually_gt_atTop 0).and (eventually_ge_atTop (max K Λ))).and
    ([S.g, S.L.up 1, Dir.slow.by 1].finite_toSet.eventually_all.2 fun g _ => eventually_all.2 fun i => eventually_ge_atTop (g i : ℝ))).exists
  have late (L) := (tendsto_id.const_mul_atTop (div_pos ρ0 (each L).1)).eventually
    ((norm.corners (by positivity) K).compare (η := 2 * x) (by positivity) nb (each L).1 D0 κ0 μ0 (each L).2 (by positivity) ε0)
  have curry {q : ℕ → ℝ → Prop} (h : ∀ L, ∀ᶠ N in atTop, q L N) : ∀ᶠ n in F.𝒰, q (L n) (N n) := lim.eventually (p := fun x => q x.1 x.2) (eventually_curry_iff.2 (.of_forall h))
  filter_upwards [curry late] with n le
  obtain ⟨B, big⟩ := exists_nat_ge (ρ / γ (L n) * N n)
  filter_upwards [eventually_ge_atTop (B, B)] with v long h inside has above
  rintro @⟨l, o, eq, ne, far, E, thick, tame, π, Z, agrees, R, _, _, _, E', V, deep, reads, same⟩ τ admits
  have γ0 := (each (L n)).1
  have nef (g) := nef_deg (F := F) (Y := W.Y n) g n
  replace dom (g m) := dom_deg (F := F) (Y := W.Y n) (e := 1) (K := D) (g := g) (by simpa using dom g m) n
  have legs : AreLegs (W.Y n) D (F.deg S.g n) h (F.deg 1 n) (F.deg (S.L.up 1) n) (F.deg (Dir.slow.by 1) n) := ⟨(isLeg_deg W n _).1, (isLeg_deg W n 1).2, nef 1,
    List.forall_mem_cons.2 ⟨dom _ (.head _), List.forall_mem_cons.2 ⟨above.of_le (nef 1) (le_of_max_le_right D1),
      (List.forall_mem_map (f := (F.deg · n)) (l := [S.L.up 1, Dir.slow.by 1])).2 fun g m => dom g (.tail _ m)⟩⟩⟩
  replace inside : IsConvex (h - γ (L n) • (Tests.Space.polar H + (ρ / γ (L n) * N n) • b)).1 := by
    rw [smul_add, smul_smul, ← mul_assoc, mul_div_cancel₀ _ γ0.ne']; exact inside
  have wide : Dom ((W.Y n).all.rich H) (D • l) o := far.of_le (inv_smul_smul₀ K0.ne' l ▸ ((W.Y n).all.rich H).nef.smul_mem (inv_pos.2 K0).le far.nef) (le_of_max_le_left D1)
  have own := Reads.of_agrees agrees
  rw [← mul_assoc] at own
  have back : Products.Rough.shift (-o) (Products.Rough.shift (F.deg S.g n + o) E.obj.chi) = Products.Rough.shift (F.deg S.g n) E.obj.chi :=
    funext fun g => congrArg E.obj.chi (show g + -o + (_ + o) = g + _ by abel)
  dsimp only
  rw [← back]
  exact le legs inside has (W.pos n) thick tame (big.trans (Nat.cast_le.2 long.1)) (big.trans (Nat.cast_le.2 long.2)) eq ne wide deep reads own same (τ ∘ₗ Products.Rough.shift (-o))
    ⟨τ, admits, -o, ⟨far.neg.1, far.neg.2⟩, rfl⟩

end Strong

theorem Products.Generic.Site.Rounds.agrees {κ : Type} {S : Site W} {o : κ → _} {T x n Q} (r : S.Rounds o T x n Q) : ∃ π : W.M n ⟶ Transport.Frame.rowsOf Q, ∀ k, ∀ᶠ i in atTop, ∀ Z,
    letI V := (S.add (o k)).space (T k) n i; Agrees π (F.deg ((S.add (o k)).far i) n) Z (x * S.unit n i + (xs Z V + xs V Z)) := by
  refine r.2.imp fun π near k => ?_
  filter_upwards [(near k).1 1 one_pos 1 one_pos, (near k).2] with i a b Z
  simp only [Nat.cast_one, one_mul] at a
  generalize (S.add (o k)).space (T k) n i = V at b
  have pos (A B : Submodule (W.Y n).Cᵐᵒᵖ ((S.add (o k)).Row n i)) : 0 ≤ xs A B := ENNReal.toReal_nonneg
  refine ⟨le_add_of_le_of_nonneg a (add_nonneg (pos ..) (pos ..)), (relLength_triangle₂ _ V _).trans ?_, (relLength_triangle₂ _ V _).trans ?_⟩ <;>
    linarith only [b, pos Z V, pos V Z, pos V (π.app _).hom.ker, pos (π.app _).hom.ker V]

end

namespace Main.Choices
open Fibres (polars polars_mem)
open Real (exp)
variable {G : Given} (C : Choices G) [C.HasGrids] (a : Fin 2 → signs)

set_option maxHeartbeats 800000 in
theorem exists_compare (k : Option (Fin 2)) (y : ℝ) {t : ℚ≥0} (t0 : 0 < t) (t1 : t ≤ 1) {K : ℝ} (K0 : 0 < K) : ∃ c, ∀ Q : Fin 2 → C.T.P → ℝ,
    (∀ i, k.getD i = i → ∃ U, Fibres.Polytope.Exceeds C.total (C.fast + ∑ j, ![C.slow] j) majorant U (Q i)) →
    ∀ᶠ H in polars C.Top, ∀ (F : C.Frame Q H) {W : Stage F.frame} (S : Site W) (j) {p : Point} {γ : ℕ → ℝ} {ω : ℕ → ℝ → ℝ}, (∀ i, k.getD i = i → t ≤ p (![.two, .one] i)) → S.L.up 1 + Dir.slow.by 1 ≤ p →
    (∀ L, 0 < γ L ∧ Tendsto (ω L) (𝓝[>] 0) (𝓝 0)) → ∀ Λ : ℝ, ∀ κ > 0, ∀ μ ≥ 0, ∀ x ≥ 0, ∀ ε > 0, ∀ᶠ n in F.frame.𝒰, ∀ᶠ v : ℕ × ℕ in atTop,
      ∀ ⦃h : Deg H⦄, IsConvex (h.1 - (F.frame.deg p n).1 - γ (F.L n) • H.1) → Dom ((W.Y n).all.rich H) (Λ • F.frame.deg 1 n) h → ∀ T : Pairing S n h v K κ μ x (ω (F.L n)),
        ∀ σ, |GaussianFoundations.Flow.pos _ σ| ≤ y →
          |F.area S n * F.N n ^ (C.factorParameters a k).lines.length * C.density a k j H T.chi σ - F.solution a S k j n T.E σ| ≤ c * x + ε := by
  have pos : (0 : ℝ) < t := mod_cast t0
  have deg : (0 : ℝ) < Grand.fdeg G.n := mod_cast Module.finrank_pos
  obtain ⟨c, c0, strong⟩ := C.exists_strong a k y (K := (t : ℝ)⁻¹) ((one_le_inv₀ pos).2 (mod_cast t1))
  have := cost_twist_constant_pos C.dim K
  refine ⟨4 / t ^ (C.factorParameters a k).lines.length * ((c + 1) * cost C.dim K * Summit.Generic.Scale.slack C.dim * 2), fun Q exceeds => ?_⟩
  have nb := (C.lifting_place 0).pulls C.convex_poles
  replace strong := strong ((t : ℝ) • Q ·) (by simpa only [inv_smul_smul₀ pos.ne'] using exceeds)
  refine (strong.and (polars_mem (Tests.Space.mem_div (Y := convex C.Top) nb))).mono ?_
  intro H both F W S j p γ ω large base each Λ κ κ0 μ μ0 x x0 ε ε0
  have norm := both.1; have mem := both.2
  have f0 : (0 : ℝ) < S.L.f := mod_cast S.L.pos
  have main := (norm F.frame.big j (b := ⟨_, mem⟩) rfl).eventually_compare c0 nb S F.lim each K0 Λ (lt_min f0 one_pos) κ0 μ0 x0
    (ε := t ^ (C.factorParameters a k).lines.length / 4 * ε) (by positivity)
  refine main.mp ((F.between.1.eventually_le_const one_pos).mono fun n between le => le.mp ((eventually_ge_atTop 1).mono ?_))
  intro v long le h inside above T σ slab
  have u0 := W.pos n; have v₁ : 0 < v.1 := long.1; have v₂ : 0 < v.2 := long.2
  obtain ⟨N0, N1, -⟩ := F.pos n
  replace base : IsConvex ((F.frame.deg p n).1 - ((S.L.f * (legUnit * F.N' n)) • C.fast ∘ C.place 0 + (legUnit * ⌈exp (F.L n / 9)⌉₊ * F.N n) • C.slow ∘ C.place 0)) := by
    refine Eq.subst (motive := IsConvex) (a := ((1 : ℝ) • F.frame.deg p n - F.frame.deg (S.L.up 1 + Dir.slow.by 1) n).1) ?_ (dom_deg (Y := W.Y n) (K := 1) (fun i => by rw [one_mul]; exact mod_cast base i) n).2
    simp only [Lat.Frame.deg_add, Leg.up, Lat.Frame.deg_by, Lat.Frame.dir, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, F.fast, F.slow]
    push_cast; module
  have has {U} (c : IsConvex ((F.frame.deg p n).1 - U)) : IsConvex (h.1 - U) :=
    Eq.subst (motive := IsConvex) (by abel) (Divisors.add_mem (Divisors.add_mem inside c) (Divisors.smul_mem (each (F.L n)).1.le H.2))
  have round : IsConvex (h.1 - (γ (F.L n) • H.1 + (min (S.L.f : ℝ) 1 * F.N n) • C.T.poles ∘ C.place 0)) :=
    Eq.subst (motive := IsConvex) (by rw [C.poles_add, Pi.add_comp]; module) (Divisors.add_mem (Divisors.add_mem inside base) (Divisors.add_mem
      (Divisors.smul_mem (sub_nonneg.2 (mul_le_mul (min_le_left (S.L.f : ℝ) 1) (((div_le_one N1).1 between).trans (le_legUnit N1.le)) N0.le f0.le)) C.convex_legs.1)
      (Divisors.smul_mem (sub_nonneg.2 (mul_le_mul_of_nonneg_right ((min_le_right (S.L.f : ℝ) 1).trans
        (one_le_mul_of_one_le_of_one_le legUnit_mem.1 (Nat.one_le_cast.2 (Nat.ceil_pos.2 (Real.exp_pos (F.L n / 9)))))) N0.le)) C.convex_legs.2)))
  replace le := le round (has (F.has_sides t0 large n).1) above T
  have legs : T.l.1 = h.1 + ((v.1 * S.L.f * (legUnit * F.N' n)) • C.fast ∘ C.place 0 + (v.2 * (legUnit * ⌈exp (F.L n / 9)⌉₊) * F.N n) • C.slow ∘ C.place 0) := by
    simp only [← T.long, Leg.up, Lat.Frame.deg_by, Lat.Frame.dir, Submodule.coe_add, Submodule.coe_smul_of_tower, F.fast, F.slow]
    push_cast; module
  obtain ⟨w, w0, hw⟩ : ∃ w > 0, w = (t : ℝ) ^ (C.factorParameters a k).lines.length / 4 * (v.1 * v.2 * W.unit n) := ⟨_, mul_pos (div_pos (pow_pos pos _) four_pos) (show 0 < v.1 * v.2 * W.unit n by positivity), rfl⟩
  replace le := le _ <| C.mem_densities a (j := j) (h := T.l) (w := w * (F.area S n * F.N n ^ (C.factorParameters a k).lines.length))
    (x := v.1 * S.L.f * (legUnit * F.N' n)) (y := v.2 * (legUnit * ⌈exp (F.L n / 9)⌉₊) * F.N n) (K := t * F.N n) (by positivity) (by positivity) (by positivity)
    (by rw [legs, add_sub_cancel_right, ← sub_zero h.1]; exact has (by rw [sub_zero]; exact nef_deg (Y := W.Y n) p n))
    (fun i m => by
      rw [legs, add_sub_right_comm]
      exact Divisors.add_mem (has ((F.has_sides t0 large n).2 i m (exceeds i m).choose_spec.convex))
        (Divisors.add_mem (Divisors.smul_mem (by positivity) C.convex_legs.1) (Divisors.smul_mem (by positivity) C.convex_legs.2)))
    (by grw [Frame.area, abs_of_pos (by positivity), mul_pow, hw]; exact le_of_eq (by field_simp)) slab
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul] at le
  rw [← mul_sub, mul_assoc w, abs_mul, abs_of_pos w0, mul_sub] at le
  exact le_of_mul_le_mul_left (le.trans_eq (by rw [hw]; field_simp)) w0

end Main.Choices

end FormsAsCovers.Summit
