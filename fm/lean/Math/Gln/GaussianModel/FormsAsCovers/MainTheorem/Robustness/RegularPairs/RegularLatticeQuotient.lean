import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RegularPairs.FreeCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RegularPairs.SmoothComplexModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.LatticeQuotientLimit

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.RegularPairs
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt)
open scoped ENNReal NNReal
open Diagonal (Native gauge_eq_Rk)
open Diagonal.PartialClassEmbedding (Test)
open Summit.Free (rows)
open Covers (In Cvx)

variable {P κ : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H h : (convex P).Convex} {M : Y.Mod H} {E : Y.Cx H} {i : M ⟶ Transport.Frame.rowsOf E}
  {r K θ δ : ℝ} {s η m : ℝ≥0} {D : Set (P → ℝ)} {v : Deg h} {dom : h.1 ∈ Deg H} {p a b : Deg H}
local notation "𝐡" => Tests.Space.polar h

theorem rows_step (pos : 0 < r) {U V : P → ℝ} (c : IsConvex U) (k : IsConvex V) (z : 0 ≤ δ) (le : U ≤ V) (near : V ≤ (1 + δ) • U) (size : r * X.vol U ≤ m)
    (small : ((1 + δ) ^ d - 1) * m ≤ η) : Rk (rows Y pos V) (rows Y pos U) ≤ η := by
  refine ENNReal.le_of_add_le_add_right ((Rk_rows (Y := Y) pos c).trans_ne ENNReal.ofReal_ne_top) ?_
  rw [Rk.add_of_le (rows_mono pos le) bot_le, Rk_rows pos c, Rk_rows pos k, ← ENNReal.ofReal_coe_nnreal]
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  grw [Summit.Free.vol_mono X k (Divisors.smul_mem (by positivity) c) near, Summit.Free.vol_smul X c (by positivity)]
  nlinarith [one_le_pow₀ (n := d) (le_add_of_nonneg_right z)]

theorem Cover.quotient_le {pos : 0 < r} {u} {W : Y.flat.Mod H} (φ : Cover pos u W) : Rk (rows Y pos (a.1 + u)) (φ.ker a) ≤ elen (W.obj a) :=
  (Rk.mono_left (Submodule.map_subtype_top _).ge).trans ((Rk.map_le ..).trans (Rk.comap_le (φ.val a) ⊤ ⊥))

variable (θ v) in
structure IsOffset : Prop where
  pos : θ ∈ Set.Ioc 0 1
  low : Cvx (v - (θ / 2) • 𝐡)
  high : Cvx (θ • 𝐡 - v)
  mem : v.1 ∈ Set.Icc 0 h.1

theorem IsOffset.cvx (o : IsOffset θ v) : Cvx v := (o.low.add (Cvx.polar.smul (half_pos o.pos.1).le)).congr

theorem in_ray (c : Cvx p) {t : ℝ} (l : -K ≤ t ∧ t ≤ K) (e : t • p = a := by module) : In K p a := e ▸ ⟨(c.smul (x := K + t) (by linarith)).congr, (c.smul (sub_nonneg.2 l.2)).congr⟩

namespace IsReady

theorem dim_le (k : IsReady p K θ s η D i) (m : In K p a) (l : a.1 ≤ b.1) (c : Cvx (θ • p - (b - a))) : dim M a ≤ reach M a b 1 + η := by
  simpa using (k.kernels m).anti (k.plain.isOver a).finite c 1 (Y.all.one (sub_nonneg.2 l)) isUnit_one

variable (L : Flat fun _ => M)

theorem flat (k : IsReady p K θ s η D i) : IsPlain (Over.spread L.mod) := (L.isPlain fun _ => k.plain.isOver).spread

theorem ker_le (k : IsReady p K θ s η D i) (m : In K p a) (l : a.1 ≤ b.1) (c : Cvx (θ • p - (b - a))) : Rk (mul (Over.spread L.mod) a b 1).hom.ker ⊥ ≤ η := by
  have fin := ((k.flat L).isOver a).finite
  rw [← ENNReal.toReal_le_toReal (Rk_row_ne_top fin _ _) ENNReal.coe_ne_top, ker_eq fin, Covers.dim_next, Covers.reach_next L (sub_nonneg.2 l)]
  exact sub_le_iff_le_add'.2 (k.dim_le m l c)

theorem exists_first (k : IsReady (down dom 𝐡) K θ s η D i) (big : X.IsBig H) (o : IsOffset θ v) (pos : 0 < r) (vol : 0 < X.vol v) (large : s * s ≤ η * (r * X.vol v)) {u a : Deg h}
    (e : a + u = v) (x : In K 𝐡 a) (y : In K 𝐡 (-u)) (steady : IsSteady M (-down dom u)) : ∃ φ : Cover pos u.1 (Over.spread L.mod), Rk ⊤ (φ.val (down dom a)).range ≤ ↑(5 * η) := by
  obtain ⟨φ, onto⟩ := Summit.Free.exists_large_hom (v := down dom v) L big steady o.cvx vol pos ((k.kernels (a := -down dom u) y).anti (k.plain.isOver _).finite o.high)
  obtain ⟨ψ, same⟩ := exists_cover pos φ
  have fin := ((k.flat L).isOver (down dom a)).finite
  refine ⟨ψ, (ENNReal.toReal_le_toReal (Rk_row_ne_top fin _ _) ENNReal.coe_ne_top).1 ?_⟩
  have sum := (congrArg ENNReal.toReal (Rk.add_of_le (le_top (a := (ψ.val (down dom a)).range)) bot_le)).trans (Covers.dim_next L _)
  rw [ENNReal.toReal_add (Rk_row_ne_top fin _ _) (Rk_row_ne_top fin _ _), same, ← map_add, e] at sum
  rw [show -down dom u + down dom v = down dom a by simp [← e], mul_one_sub, ← mul_div_assoc] at onto
  have small := (div_le_iff₀ (mul_pos pos vol)).2 ((mul_le_mul (k.size (a := -down dom u) y) (k.size (a := down dom a) x) dim_nonneg s.2).trans large)
  obtain ⟨z, m, unit, -⟩ := Summit.Free.exists_scalar Y o.high
  have late := (k.kernels (a := down dom a) x).anti (w := down dom (θ • 𝐡 - v)) (k.plain.isOver _).finite (by simpa using! o.cvx) z m unit
  grw [reach_le_right (k.plain.isOver _).finite, show down dom a + down dom (θ • 𝐡 - v) = -down dom u + θ • down dom 𝐡 by simp only [← e, map_add, map_sub, map_smul]; module,
    k.grows (a := -down dom u) y] at late
  change _ ≤ 5 * (η : ℝ)
  change _ - _ / (r * X.vol v) - _ ≤ _ at onto
  linarith

end IsReady

variable (d) in
set_option maxHeartbeats 600000 in
theorem exists_quotient [NeZero d] (N : ℕ) : ∃ (K : ℝ) (C : ℝ≥0), N + 3 * d + 1 ≤ K ∧ 2 ≤ C ∧ ∀ {P κ : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H h M} {E : Y.Cx H}
    {i : M ⟶ Transport.Frame.rowsOf E} {dom T θ s η D r δ} {m ζ : ℝ≥0} {v : Deg h} {g : κ → Deg h} (L : Flat fun _ => M) (pos : 0 < r), letI q := (convex P).polar h
    letI u := (3 * d : ℝ) • q + v; IsSuited (X := X) T → X.IsBig H → IsAmple (Y.all.rich H) (down dom q) → IsReady (down dom q) K θ s η D i → IsOffset θ v → IsSteady M (-down dom u) →
    (∀ j, (g j).1 ∈ D ∧ 0 ≤ (g j).1) → (∀ a, In (N + 3 * d) (down dom q) a → dim M a ≤ ζ) → s * s ≤ η * (r * X.vol ((θ / 2) • h.1)) → r * X.vol ((N + 1 : ℝ) • h.1) ≤ m →
    δ ∈ Set.Icc 0 θ → ((1 + δ) ^ d - 1) * m ≤ η → ∃ φ : Cover pos u.1 (Over.spread L.mod), (∀ n ≤ N, Rk ⊤ (φ.val ((n : ℝ) • down dom q)).range ≤ ↑(C * η)) ∧
      (Native.free Y pos).Quotient T g N δ m (C * η) ζ (fun D => rows Y pos (D.1 + v.1)) (fun D => φ.ker (down dom (D + -(3 * d : ℝ) • q))) (testOf T (E.obj.chi <| down dom ·)) := by
  obtain ⟨J, B, has⟩ := exists_has d (N + 3 * d)
  obtain ⟨w, A, flat⟩ := exists_flat d ⌈J + 3 * d⌉₊
  obtain ⟨C, two, fair, cost⟩ := ((eventually_ge_atTop 2).and ((eventually_ge_atTop (2 ^ (d + 1) * (3 * d + 5) * (B * (A + 5)))).and (eventually_ge_atTop (B * (A + B * (A + 5)) + A)))).exists
  obtain ⟨K, far, wide⟩ := exists_ge_ge (N + 3 * d + 1 : ℝ) w
  refine ⟨K, C, far, two, fun {P κ _ X Y H h M E i dom T θ s η D r δ m ζ v g} L pos suits big am k o steady kills size large bound mem small => ?_⟩
  obtain ⟨⟨d0, N0⟩, up, vol⟩ := And.intro (And.intro (d.cast_nonneg (α := ℝ)) (N.cast_nonneg (α := ℝ))) (And.intro suits.large.nonneg ((suits.large.isBig (X := X) h.2 le_rfl).smul (half_pos o.pos.1)))
  let q := (convex P).polar h
  have more := Covers.vol_le X (a := (θ / 2) • q) vol.1 o.low
  obtain ⟨φ, first⟩ := k.exists_first L big o pos (vol.3.trans_le more) (large.trans (by gcongr; exact more)) (u := (3 * d : ℝ) • q + v) (a := -(3 * d : ℝ) • q) (by module)
    (in_ray .polar ⟨by linarith, by linarith⟩ rfl) ((((in_ray (K := 3 * d) .polar ⟨by linarith, le_rfl⟩ rfl).add (In.of o.cvx o.high)).mono .polar (by linarith [o.pos.2])).neg) steady
  obtain ⟨χ, worth, near⟩ := flat dom L suits rfl am (k.worth.mono am.nef wide le_rfl) k.parameterCondition
  obtain ⟨⟨_, top₀, bot₀⟩, onto⟩ := has φ (v := v) (t := -(3 * d)) (η := (A + 5) * η) suits (worth.mono h.2 le_rfl (by gcongr; simp)) (by rw [abs_neg, abs_of_nonneg (by positivity)]; exact Nat.le_ceil _) o.cvx
    (by module) (first.trans (by gcongr; simp))
  obtain ⟨⟨a, top, bot⟩, onto⟩ := has φ (v := (3 * d : ℝ) • q + v) (t := 0) (η := (A + B * (A + 5)) * η) suits (worth.mono h.2 le_rfl (by gcongr; simp))
    (le_trans (by simp) (Nat.le_ceil _)) ((Cvx.polar.smul (by positivity)).add o.cvx) (by module) (by
      rw [show (0 : ℝ) • q = (3 * d) • q + -(3 * d : ℝ) • q by module]; exact (onto _ le_add_self).trans (by rw [← mul_assoc]; gcongr; simp))
  have lattice := lattice_free Y pos v
  have eq (D : Deg h) : (down dom (D + -(3 * d : ℝ) • q)).1 + ((3 * d : ℝ) • q + v).1 = D.1 + v.1 := congrArg Subtype.val (show D + -(3 * d : ℝ) • q + (_ + v) = D + v by module)
  have sub (D : Deg h) := (φ.ker_le (a := down dom (D + -(3 * d : ℝ) • q))).trans_eq (congrArg _ (eq D))
  have kernel : (Native.free Y pos).Lattice fun D => φ.ker (down dom (D + -(3 * d : ℝ) • q)) :=
    ⟨(Diagonal.PartialClassEmbedding.IsAction.keeps _).1 ((φ.onto dom).shift (-(3 * d : ℝ) • q)).ker.stable, fun D => ne_top_of_le_ne_top (lattice.finite D) (Gauge.mono_left _ (sub D))⟩
  have cvx {t : ℝ} (z : 0 ≤ t) : IsConvex ((t • q).1 + v.1) := (Cvx.polar.smul z).add o.cvx
  have short {n} (l : n ≤ N) : r * X.vol (((n : ℝ) • q).1 + v.1) ≤ m := by
    grw [← bound, Summit.Free.vol_mono X (cvx n.cast_nonneg) (Divisors.smul_mem (add_nonneg N0 zero_le_one) h.2)]
    rw [add_smul, one_smul]; exact add_le_add (smul_le_smul_of_nonneg_right (Nat.cast_le.2 l) up) o.mem.2
  have later (t : ℝ) : (t • q).1 ≤ ((t + δ) • q).1 := smul_le_smul_of_nonneg_right (le_add_of_nonneg_right mem.1) up
  have margin (n) (l : n ∈ Finset.Icc 1 N) := rows_step (Y := Y) pos (cvx n.cast_nonneg) (cvx (add_nonneg n.cast_nonneg mem.1)) mem.1 (add_le_add (later n) le_rfl) (fun x => by
    change (n + δ) * h.1 x + v.1 x ≤ (1 + δ) * (n * h.1 x + v.1 x)
    nlinarith [mul_nonneg mem.1 (o.mem.1 x), mul_nonneg mem.1 (up x), Nat.one_le_cast (α := ℝ) |>.2 (Finset.mem_Icc.1 l).1]) (short (Finset.mem_Icc.1 l).2) small
  have bounded := (gauge_eq_Rk ..).trans_le ((Rk_rows (Y := Y) pos (cvx N0)).trans_le (ENNReal.ofReal_le_coe.2 (short le_rfl)))
  have range {n} (l : n ∈ Finset.Icc 1 N) : In (N + 3 * d) q ((n : ℝ) • q + -(3 * d : ℝ) • q) :=
    in_ray (t := n - 3 * d) .polar ⟨by linarith [n.cast_nonneg (α := ℝ)], by linarith [Nat.cast_le (α := ℝ) |>.2 (Finset.mem_Icc.1 l).2]⟩
  refine ⟨φ, fun n l => ?_, ⟨a - testOf T (E.obj.chi <| down dom ·), ⟨lattice, ?_, ?_, fun n l => ?_, bounded⟩, kernel, ?_, ?_, fun n l => ?_, (Gauge.mono_left _ (sub _)).trans bounded⟩, sub,
    fun j D x m => ?_, fun n l => ?_⟩
  · rw [← map_smul, show (n : ℝ) • q = n • q + (0 : ℝ) • q by module]; exact (onto n (le_add_right l)).trans (by grw [← cost, ← le_self_add (b := A), mul_assoc])
  · have f := (top₀.mono (le_self_add (a := N)) le_rfl).isNearlyRegularLattice_of_has lattice.keeps; exact ⟨f.1, fun a x y => (f.2 a x y).trans (by simp)⟩
  · simpa only [add_sub_cancel, Submodule.coe_add, add_assoc] using! top.mono (le_self_add (a := N)) (bot_le (a := C * η))
  · exact (gauge_eq_Rk ..).trans_le ((margin n l).trans (ENNReal.coe_le_coe.2 (le_mul_of_one_le_left' (one_le_two.trans two))))
  · have f := (bot₀.mono (le_self_add (a := N)) le_rfl).isNearlyRegularLattice_of_has kernel.keeps; exact ⟨f.1, fun a x y => (f.2 a x y).trans (by grw [← fair]; simp only [mul_assoc, le_rfl])⟩
  · convert (bot.congr (y := a - testOf T (E.obj.chi <| down dom ·)) (δ := A * η) (by simpa [abs_sub_comm] using near)).mono (le_self_add (a := N))
      (show _ ≤ C * η by grw [← cost]; exact le_of_eq (by ring)) using 1
    exact funext fun D => congrArg (φ.ker <| down dom ·) (by module)
  · have le : (down dom ((n : ℝ) • q + -(3 * d : ℝ) • q)).1 ≤ (down dom ((n + δ) • q + -(3 * d : ℝ) • q)).1 := add_le_add (later n) le_rfl
    have ker := (φ.late le).trans (k.ker_le L ((range l).mono .polar (by linarith)) le ((Cvx.smul am.nef (sub_nonneg.2 mem.2)).congr (by simp only [map_add, map_smul]; module)))
    rw [eq] at ker
    refine (gauge_eq_Rk ..).trans_le (((Rk.triangle ..).trans (add_le_add ((Rk.inf_self ..).trans_le ((Rk.mono_left (sub _)).trans (margin n l))) ker)).trans ?_)
    grw [← two, two_mul, ENNReal.coe_add]
  · have le : (down dom (D - g j + -(3 * d : ℝ) • q)).1 ≤ (down dom (D + -(3 * d : ℝ) • q)).1 := add_le_add (sub_le_self _ (kills j).2) le_rfl
    have := (k.flat L).space
    have zero := k.kills (g := down dom (g j)) (kills j).1 (down dom (D - g j + -(3 * d : ℝ) • q))
    rw [← map_add, add_right_comm, sub_add_cancel, ← Covers.reach_next L (sub_nonneg.2 le)] at zero
    exact (φ.mem_ker le ⟨x, (eq _).symm ▸ m⟩).2 congr($(eq_zero_of_reach zero) _)
  rw [← eq]
  refine (gauge_eq_Rk ..).trans_le (φ.quotient_le.trans ?_)
  exact (ENNReal.toReal_le_toReal ((k.flat L).isOver _).finite ENNReal.coe_ne_top).1 ((Covers.dim_next L _).trans_le (size (down dom _) (range l)))

end FormsAsCovers.Summit.Robustness.RegularPairs
