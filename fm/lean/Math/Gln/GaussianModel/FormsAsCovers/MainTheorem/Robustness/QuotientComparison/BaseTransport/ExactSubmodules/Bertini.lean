import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.SumOfThickModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.Descent
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Relations.PolytopeVertices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.Base.Poles

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Along
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Summit.Model Summit.Model.Over Matrix
open Grand.Limit (Divisors IsConvex)
open Weak (ample terms)
open Summit.Prime.StrongRankDescent (Stiff Termwise)
open Robustness.Link.Wide (Cone OnBase rationals)
variable {P K A ι : Type} [Divisors P] [OpField K] [Ring A] [Finite ι] {d r n₀ : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {n : ι → Deg H → ℕ}
  {a b Q Z : Deg H} {ε x : ℝ} {𝓑 : ∀ n, Submodule ℚ (X.E n)}
local notation "𝐡" => FormsAsCovers.Tests.Space.polar H

def HasCommutingGenerators (F : FormsAsCovers.Tests.Filtration (convex P) d A) (f : Y.Ring →+* A) (p : (P → ℝ) → A → Prop) (Q : P → ℝ) (φ : Fin (r + 1) → X.E n₀) : Prop :=
  ∀ t : ℚ, 0 ≤ (t : ℝ) → ∃ y : Fin (r + 1) → A, (∀ i j, Commute (y i) (y j)) ∧ (∀ c : _ → ℕ, p ((t : ℝ) • Q) (∑ j, c j • y j)) ∧
    ∀ j, y j ∈ F.sec ((t : ℝ) • Q) ∧ ∃ v ∈ F.sec 0, v * y j = f (Products.Lat.unit Y (t • φ j))

theorem exists_graded {F : FormsAsCovers.Tests.Filtration (convex P) d A} {C : ∀ l, Cone K F (n l)} {f : Y.Ring →+* A} (flat : ∀ l, (C l).IsFlat 𝓑 f) (χ : ℚ →+* A)
    (const : ∀ c, χ c ∈ F.sec 0) {p : (P → ℝ) → A → Prop} (one : p 0 1) (mul : ∀ {D E s t}, p D s → p E t → p (D + E) (t * s)) {φ : Fin (r + 1) → X.E n₀}
    (v : Link.Wide.HasVertices 𝓑 Q φ) (stock : HasCommutingGenerators F f p Q φ) (am : ample H a) (pos : 0 < ε) :
    ∃ s, p Q s ∧ s ∈ F.sec Q ∧ ∀ l, (C l).dim (a + Q) = (C l).dim a ∧ (C l).dim a ≤ Mx.rk ((C l).act a (a + Q) s) + ε := by
  obtain ⟨k, small⟩ := Cone.exists_root am (r • Q)
  obtain ⟨y, comm, good, each⟩ := stock (k + 1)⁻¹ (by positivity)
  replace v := v.smul (t := (k + 1)⁻¹) (by positivity)
  obtain ⟨g, e, whole, small⟩ : ∃ g : Deg H, (((k + 1)⁻¹ : ℚ) : ℝ) • Q.1 = g.1 ∧ (k + 1) • g = Q ∧ IsConvex (a - r • g).1 :=
    ⟨(k + 1 : ℝ)⁻¹ • Q, by simp, by rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_succ, smul_inv_smul₀ (by positivity)], by rwa [smul_comm]⟩
  rw [e] at v good each; rw [← whole]
  choose mem u zero eq using each
  have ray (i : ℕ) : IsConvex (i • g).1 := nsmul_mem (S := (convex P).Convex) v.isConvex i
  have cv i : IsConvex (a + i • g).1 := Weak.isConvex_of_ample ((ample H).add am (ray i))
  have step l {b} (late : IsConvex (b - a).1) := (flat l).step (a := b) v (add_sub_cancel a b ▸ (ample H).add am late) (Cone.isConvex_of_isConvex_sub small (by rwa [sub_sub_sub_cancel_right]))
  suffices ∀ δ > 0, ∀ i : ℕ, ∃ s, p ↑(i • g) s ∧ s ∈ F.sec ↑(i • g) ∧ ∀ l, (C l).dim (a + i • g) = (C l).dim a ∧ (C l).dim a ≤ Mx.rk ((C l).act a (a + i • g) s) + i * δ by
    simpa only [Nat.cast_succ, mul_div_cancel₀ _ (k.cast_add_one_ne_zero (R := ℝ))] using this _ (div_pos pos k.cast_add_one_pos) (k + 1)
  intro δ pos i
  induction i with
  | zero => rw [zero_smul, add_zero]; exact ⟨1, one, F.one le_rfl, by simp [Cone.dim]⟩
  | succ i ih =>
    obtain ⟨s, o, m, ih⟩ := ih
    obtain ⟨c, full⟩ := (eventually_all.2 fun l => Cone.eventually_injective (C := C l) (cv i) v.isConvex pos χ (fun c => ⟨const c, Link.Wide.commute_rat χ c⟩)
      (t := (Nat.cast : ℕ → ℚ)) (fun _ _ ne => (sub_ne_zero.2 (Nat.cast_injective.ne ne)).isUnit) mem comm fun b late =>
        (step l (Cone.isConvex_of_isConvex_sub (ray i) (by rwa [sub_sub]))).2.of_sum (Cone.isConvex_of_isConvex_sub (cv i) late) v.isConvex mem fun j =>
          ⟨fun k => if k = j then u j else 0, fun _ => by dsimp only; split; exacts [zero j, zero_mem _], by simp [eq]⟩).exists
    have sec : ∑ j, χ ((c : ℚ) ^ j.1) * y j ∈ F.sec g := sum_mem fun j _ => by simpa only [zero_add] using F.mul (const _) (mem j)
    rw [succ_nsmul, ← add_assoc]
    refine ⟨(∑ j, χ ((c : ℚ) ^ j.1) * y j) * s, mul o (by simpa using good (c ^ ·.1)), by rw [add_comm _ g]; exact F.mul sec m, fun l => ?_⟩
    refine ⟨(step l (b := a + i • g) (by rw [add_sub_cancel_left]; exact ray i)).1.trans (ih l).1, ?_⟩
    push_cast
    linarith [full l, ih l, ((C l).rk_mul (c := a + i • g + g) (Weak.isConvex_of_ample am) (cv i) (Cone.up m a) (Divisors.add_mem (cv i) v.isConvex) (Cone.up sec _)).2.2]

section
variable {k : Deg H → ℕ} {R : Weak.Rows K (ample H) k Y.all.sec} {W : Weak.Rows (Power K) (ample H) k Y.wideSec}

theorem rk_steady (seq : Termwise (.id _) R W) {s} (m : s ∈ Y.all.sec ↑(b - a)) : Mx.rk (W.act a b (Y.steady s)) = Mx.rk (R.act a b s) :=
  (congrArg Mx.rk (act_seq seq (t := fun _ => s) fun _ => m)).trans (tendsto_nhds_unique (tendsto_limitMatrix fun _ => R.act a b s) tendsto_const_nhds)

theorem rk_one (seq : Termwise (.id _) R W) (l : a.1 ≤ b.1) : Mx.rk (W.act a b 1) = Mx.rk (R.act a b 1) := by
  rw [← rk_steady seq (Y.all.one (sub_nonneg.2 l)), _root_.map_one]

theorem IsFlat.dim_eq (h : IsFlat 𝓑 R) (big : X.IsBig H) (on : OnBase 𝓑 Z) (cZ : IsConvex Z.1) (am : ample H a) : R.dim (a + Z) = R.dim a := by
  obtain ⟨_, _, Y₁, C, ψ, flat, eq⟩ := h
  have one (Y : X.Over) : (Products.Lat.unit Y (0 : X.E 0)).1 = 1 := funext fun _ => by simp [Products.Lat.unit, Summit.Transport.fixed]
  have dim {a} (g : ample H a) : R.dim a = C.dim a := by rw [Weak.Rows.dim, ← one Y, eq _ g g, one, Weak.Action.rk_map]; rfl
  rw [dim am, dim ((ample H).add am cZ)]
  exact Cone.dim_eq (fun _ : Unit => flat) Summit.Prime.Inner.IsLean.stocks ((rationals Y₁).comp (Pi.constRingHom ..)) (fun _ => Y₁.const_mem_sec _) big on cZ (Weak.isConvex_of_ample am) ()

theorem eventually_below (h : Stiff R) (big : X.IsBig H) (g : ample H b) (z : 0 < ε) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ ⦃c⦄, ample H c → (b - c).1 ∈ Set.Icc 0 (θ • H.1) → R.dim b ≤ Mx.rk (R.act c b 1) + ε := by
  filter_upwards [h.lower g (half_pos z), self_mem_nhdsWithin] with θ ⟨x, y⟩ θ0 c am l
  replace y := y 1 (Y.all.one (big.smul θ0).nonneg) isUnit_one
  rw [sub_add_cancel, ← one_mul 1, ← R.mul (a := b - θ • 𝐡) am (Y.all.one (sub_nonneg.2 (sub_le_comm.1 l.2))) (Y.all.one l.1)] at y
  linarith [Mx.rk_mul_le_left (R.act c b 1) (R.act (b - θ • 𝐡) c 1)]
end

variable {R : ∀ l, Weak.Rows K (ample H) (n l) Y.all.sec} (big : X.IsBig H) (stiff : ∀ l, Stiff (R l)) (flat : ∀ l, IsFlat 𝓑 (R l))
include big stiff flat

set_option maxHeartbeats 800000 in
theorem exists_step {W : ∀ l, Weak.Rows (Power K) (ample H) (n l) Y.wideSec} (seq : ∀ l, Termwise (.id _) (R l) (W l)) {p : (P → ℝ) → Y.flat.Fn → Prop} (one : p 0 1)
    (mul : ∀ {D E s t}, p D s → p E t → p (D + E) (t * s)) (on : OnBase 𝓑 Z) (cZ : IsConvex Z.1) (inner : ∀ θ > (0 : ℝ), ∃ (n r : ℕ) (φ : Fin (r + 1) → X.E n) (Q : Deg H),
      Link.Wide.HasVertices 𝓑 Q φ ∧ (Z - Q).1 ∈ Set.Icc 0 (θ • H.1) ∧ HasCommutingGenerators Y.wide Y.steady p Q φ) {a : ι → Deg H} (am : ∀ l, ample H (a l)) (pos : 0 < ε) :
    ∃ D ≤ Z.1, ∃ s, p D s ∧ ∀ l, (R l).dim (a l) ≤ Mx.rk ((W l).act (a l) (a l + Z) s) + ε := by
  obtain ⟨θ, near, θ0⟩ := ((eventually_all.2 fun l => ((ample H).down (am l)).and (eventually_below (stiff l) big ((ample H).add (am l) cZ) (half_pos pos))).and self_mem_nhdsWithin).exists
  obtain ⟨_, _, φ, Q, v, close, stock⟩ := inner θ θ0
  obtain ⟨s, good, mem, full⟩ := exists_graded (𝓑 := 𝓑) (C := fun l => Cone.of Y.wide (W l) (show ample H (a l - θ • 𝐡) from (near l).1)) (fun l => by
      obtain ⟨_, _, _, C, ψ, flat, eq⟩ := flat l
      refine flat.wide (ψ := diag.comp ψ) big _ fun φ x y le => (act_seq (seq l) (t := fun _ => Products.Lat.unit Y φ) fun _ => Products.Lat.unit_mem Y le).trans ?_
      rw [eq φ x y]; rfl) (Y.steady.comp ((rationals Y).comp (Pi.constRingHom ..)))
    (fun _ => Summit.Free.seq_mem (H := H) (g := 0) (fun _ => Y.const_mem_sec _) .zero) one mul v stock (a := θ • 𝐡) ⟨θ, θ0, by rw [Over.lower, sub_self]; exact .zero⟩ (half_pos pos)
  refine ⟨Q, sub_nonneg.1 close.1, s, good, fun l => ?_⟩
  obtain ⟨same, full⟩ := full l
  rw [Cone.dim, Cone.dim, Cone.rk_of (a l + Q) (a l + Q), Cone.rk_of (a l) (a l), rk_one (seq l) le_rfl, rk_one (seq l) le_rfl] at same
  rw [Cone.dim, Cone.rk_of (a l) (a l), Cone.rk_of (a l) (a l + Q), rk_one (seq l) le_rfl] at full
  have mid := (ample H).add (am l) v.isConvex
  rw [← add_sub_add_left_eq_sub Z Q (a l)] at close
  have key := (Link.Wide.rk_rows (W l) mid (Cone.up mem (a l)) (Y.wide.one close.1)).2.2
  rw [one_mul, Weak.Rows.dim] at key
  have last := (flat l).dim_eq big on cZ (am l)
  simp only [Weak.Rows.dim] at near last ⊢
  linarith! only [key, last, same, full, (near l).2 mid close, rk_one (seq l) (a := a l + Q) (b := a l + Z) (sub_nonneg.1 close.1), rk_one (seq l) (a := a l + Q) le_rfl]

omit big stiff flat in
variable (𝓑 Z) in
def IsFilled : Prop := ∀ x ≥ (0 : ℝ), ∀ θ > (0 : ℝ), ∃ (n r : ℕ) (φ : Fin (r + 1) → X.E n) (Q : Deg H), Link.Wide.HasVertices 𝓑 Q φ ∧ (x • Z - Q).1 ∈ Set.Icc 0 (θ • H.1)

omit big stiff flat in
theorem IsFilled.onBase (h : IsFilled Z 𝓑) : OnBase 𝓑 Z := fun x p θ z => let ⟨_, _, _, _, v, l⟩ := h x p θ z
  ⟨_, _, _, _, v, fun p => (abs_sub_comm ..).trans_le ((abs_of_nonneg (l.1 p)).trans_le (l.2 p))⟩

theorem exists_monomial (h : IsFilled Z 𝓑) (cZ : IsConvex Z.1) (x0 : 0 ≤ x) {a : ι → Deg H} (am : ∀ l, ample H (a l)) (pos : 0 < ε) :
    ∃ y ∈ Link.monomials X ↑(x • Z), ∀ l, (R l).dim (a l) ≤ Mx.rk ((R l).act (a l) (a l + x • Z) (Summit.Transport.fixed Y y)) + ε := by
  choose W seq using fun l => (stiff l).exists_wide big (.id _)
  let fix (Y : X.Over) : X.F →+* Y.Ring := (Pi.constRingHom ..).comp ((UltraPower.diag late).comp Y.change.hom).toRingHom
  obtain ⟨D, le, _, ⟨y, fixed, mem, rfl⟩, full⟩ := exists_step big stiff flat seq
    (p := fun D s => ∃ y ∈ FixedPoints.subring X.F 𝔖, (∀ Y : X.Over, fix Y y ∈ Y.all.sec D) ∧ Y.steady (fix Y y) = s)
    ⟨1, one_mem _, fun Y => (_root_.map_one (fix Y)).symm ▸ Y.all.one le_rfl, by rw [_root_.map_one, _root_.map_one]⟩
    (fun ⟨y, a, b, e⟩ ⟨z, c, d, f⟩ => ⟨z * y, mul_mem c a, fun Y => by rw [_root_.map_mul, add_comm]; exact Y.all.mul (d Y) (b Y), by rw [_root_.map_mul, _root_.map_mul, e, f]⟩)
    (h.onBase.smul x0) (Divisors.smul_mem x0 cZ) (fun θ z => by
      obtain ⟨_, _, φ, Q, v, close⟩ := h x x0 θ z
      refine ⟨_, _, φ, Q, v, close, fun t t0 => ?_⟩
      have mem (Y : X.Over) (j) := Products.Lat.unit_mem Y fun p => ((v.smul t0).top p).2 ⟨j, rfl⟩
      refine ⟨fun j => Y.steady (Products.Lat.unit Y (t • φ j)), fun _ j => Commute.map (Subring.mem_center_iff.1 (Products.Lat.unit Y (t • φ j)).2 _) _, fun c =>
        ⟨∑ j, c j • (X.chart _).x (t • φ j), sum_mem fun j _ => nsmul_mem (show _ ∈ FixedPoints.subring X.F 𝔖 from fun _ => (X.chart _).smul_x ..) _, fun Y => ?_, ?_⟩, fun j =>
          ⟨Summit.Free.seq_mem (g := (t : ℝ) • Q) (fun _ => mem Y j) (v.smul t0).isConvex, 1, Y.wide.one le_rfl, one_mul _⟩⟩ <;> simp only [map_sum, map_nsmul]
      exacts [sum_mem fun j _ => nsmul_mem (mem Y j) _, rfl]) am pos
  exact ⟨y, ⟨fixed, fun Y => Y.sec_le le (mem Y)⟩, fun l => (full l).trans_eq (congrArg (· + ε) (rk_steady (seq l) (Cone.up (Y.sec_le le (mem Y)) (a l))))⟩

end FormsAsCovers.Summit.Robustness.Along
