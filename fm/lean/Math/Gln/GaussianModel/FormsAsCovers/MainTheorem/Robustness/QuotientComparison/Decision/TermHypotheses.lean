import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Comparison.Inequality
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Assembly.Defs

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Inner.Folding

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone Pairs
open Ground.Cell (limit)
open Robustness.Compare (Wish Facts)
open Robustness.Covers (Cvx)
open Robustness.Compare (cube)

variable {B : Ground} {P P₀ I κ F : Type} [Limit.Divisors P] [Limit.Divisors P₀] [Fintype κ] [DecidableEq κ] {d d₀ N W : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕏₀ : Model P₀ d₀}
  {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {h : B.SplitsAt tripleUltrafilter} {f : 𝕏.self.C →ₒ B.E} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]
  {𝒰 : Ultrafilter I} {c : B.Cell 𝒰} {a Z : Deg H} {𝓑 : ∀ n, Submodule ℚ (𝕏.E n)}

variable {ν : Type} (b : ν → Bundle N W H A h f) (terms : Set ν) (𝓨 : ν → Set (Deg H))

def Slender (C : ℝ) : Prop := ∃ V > 0, ∀ ε > 0, ∃ θ > 0, ∀ l ∈ terms, ∀ ⦃G e : Deg H⦄ (cv : Limit.IsConvex e.1), Cvx G → Cvx (e - (b l).S.o) → Cvx (C • (b l).Θ.𝔹.h + (b l).S.o - (G + e)) →
  ∃ L, ((b l).R.twist cv).IsThin h f G (𝓨 l) V θ ε L

set_option genSizeOf false in
set_option genInjectivity false in
structure Setting (𝓩 : Set (Deg H)) (V : ν → Tuple A) (Q : Inner 𝕏.self H A) (𝓞 : ν → AddSubmonoid (Deg H)) (𝓕 : Set 𝕏.F) (w q : Deg H) (Z K : ℕ → Deg H) (β : ℕ) (C : ℝ) : Prop where
  nef : 𝕏.IsBig H ∧ Cvx q ∧ Cvx (w - q) ∧ 0 < β
  pos : 0 ≤ w.1
  consts (x) : f x ∈ B.consts
  splits (I : Type) [Countable I] (𝒰 : Ultrafilter I) (π : I → ℕ × ℕ × ℕ) : 𝒰.map π = tripleUltrafilter → B.SplitsAt 𝒰
  sites : (Q.site ⁻¹' B.sites).Infinite ∧ Q.site ⁻¹' B.sites ⊆ Robustness.Degrees.taken
  tuple (l) : (b l).S.tuple.ops ⊆ (V l).ops ∧ (b l).S.tuple.d = (V l).d
  ground : ∃ (P₀ F : Type) (_ : Limit.Divisors P₀) (d₀ : ℕ) (𝕏₀ : Model P₀ d₀) (pull : _) (low : 𝕏₀.Lower 𝕏 pull) (S 𝓒 : _) (j : F → _) (ψ : _),
    (∀ Z ∈ 𝓩, (Cvx Z ∧ 0 ≤ Z.1) ∧ (∀ t > (0 : ℝ), Robustness.Along.IsBase (Y := 𝕏.self) (t • Z) low S 𝓒 ∧ Robustness.Along.IsFilled (t • Z) (Robustness.Along.exps low 𝓒)) ∧
      ∀ l ∈ terms, (b l).IsOver Q low 𝓒 j ψ Z ∧ ∀ t ≥ (0 : ℝ), t • Z ∈ (b l).p.degrees) ∧ (∀ y ∈ S, Lies (Q.site ⁻¹' B.sites)ᶜ y → ∃ x, j x = y ∧ Lies B.sitesᶜ (ψ x)) ∧
    ∀ x ∈ 𝓕, Transport.ground 𝕏.self x ∈ S
  hull : ∀ l ∈ terms, ∀ e ∈ 𝓞 l, ((∀ x ≥ (0 : ℝ), x • e ∈ 𝓞 l) ∧ e ∈ (b l).p.degrees) ∧ ∃ Z ∈ 𝓨 l, Cvx Z ∧ ∃ t > (0 : ℝ), t • Z = e
  bases (i) : ∃ Y ∈ 𝓩, ∃ t > (0 : ℝ), t • Y = Z i ∧ ∀ l ∈ terms, Y ∈ 𝓨 l ∧ Z i ∈ 𝓞 l
  poles : ∀ l ∈ terms, ∀ m, (b l).Θ.D.h m - (b l).Θ.𝔹.h ∈ 𝓞 l
  slope : ∀ l ∈ terms, ∃ Ψ ≥ (0 : P → ℝ), (∀ Z ∈ 𝓞 l, Z.1 ∈ Set.Icc 0 Ψ → Z ∈ 𝓨 l) ∧
    ∀ i, ∃ e ≥ (0 : ℝ), ∀ m > 0, ((b l).Θ.D.h m - (b l).Θ.𝔹.h + ((β * (m + 1) : ℕ) : ℝ) • Z i).1 ≤ (e * m) • Ψ
  above : ∀ᶠ γ : ℝ in 𝓝[>] 0, ∀ l ∈ terms, Rays.IsLow (b l).Θ.𝔹.h (w + γ • Tests.Space.polar H) 1
  thin : Slender b terms 𝓨 C
  kills (i) : 0 ≤ (K i).1 ∧ ∀ l ∈ terms, ∀ c, ∀ᶠ m in hyperfilter ℕ, ∀ ⦃p q : Deg H⦄, Cvx p → Cvx q → ∀ s ∈ 𝕏.self.all.sec ↑(q - p - (β * (m + 1)) • K i), (b l).R.on c m p q (fun _ => s) = 0

structure Bundle.Tail (b : Bundle N W H A h f) (n M : ℕ) where
  o : Deg H
  cv : Limit.IsConvex o.1
  eq : o = n • b.Θ.𝔹.h + b.S.o
  rows : ∀ i ∈ Icc 1 M, ∃ k, b.g k = i • b.Θ.𝔹.h + o ∧ b.𝔸 k = .of b.Θ.𝔹

abbrev Bundle.Tail.S {b : Bundle N W H A h f} {n M} (t : b.Tail n M) : b.F.Term b.p b.R f b.Θ M := { b.S with o := t.o, cv := t.cv, rows := t.rows }

variable {b terms 𝓨} {C : ℝ} {o : ℕ} (k : Slender b terms 𝓨 C) (consts : ∀ x, f x ∈ B.consts) (r : ℝ)

include k consts

set_option maxHeartbeats 1000000 in
theorem Slender.exists_tiny {𝓞 : ν → AddSubmonoid (Deg H)} {n : ℕ} {η : ℝ} (large : n + 1 + o ≤ C) 
    (hull : ∀ l ∈ terms, ∀ e ∈ 𝓞 l, ∃ Z ∈ 𝓨 l, Cvx Z ∧ ∃ t > (0 : ℝ), t • Z = e) (η0 : 0 < η) :
    ∃ θ > (0 : ℝ), ∀ l ∈ terms, ∀ v : Deg H, Cvx v ∧ 0 ≤ v.1 → Cvx (θ • (b l).Θ.𝔹.h - v) → (⟨(b l).S.termFromRow o⟩ : Bundle N 0 H A h f).IsTiny (𝓞 l) n r η v := by
  obtain ⟨⟨V, -, k⟩, ε, ε0, lt⟩ := And.intro k (exists_pos_mul_lt η0 ((r + 1) * 4))
  obtain ⟨ρ, ρ0, k⟩ := k ε ε0
  obtain ⟨j, j0, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const η0).eventually_ge_atTop V)).exists
  obtain ⟨θ, ⟨θ0, less⟩, -, small⟩ := (Eventually.and (Ioc_mem_nhdsGT ρ0) (Ioc_mem_nhdsGT (Nat.one_div_pos_of_nat (n := (d + 1) * j)))).exists
  refine ⟨θ, θ0, fun l i v cv narrow => ?_⟩
  have ch : Cvx (b l).Θ.𝔹.h := Weak.isConvex_of_ample (b l).Θ.ample.1
  obtain ⟨L, S, size, thin⟩ := k l i ((b l).S.termFromRow o).cv (ch.smul (x := n + 1) (by positivity)) ((ch.smul o.cast_nonneg).congr (by dsimp only; module))
    ((ch.smul (sub_nonneg.2 large)).congr (by dsimp only; module))
  refine ⟨j, ⟨j0, show Cvx ((b l).Θ.𝔹.h - _) from ((narrow.smul ((d + 1) * j + 1).cast_nonneg).add (ch.smul (sub_nonneg.2 ((le_div_iff₀ (by positivity)).1 small)))).congr⟩,
    thin.mono fun m thin c O within a (low : Cvx (a - (b l).Θ.𝔹.h)) (high : Cvx (n • (b l).Θ.𝔹.h - a)) e mem => ?_⟩
  obtain ⟨⟨Z, base, cZ, t, t0, rfl⟩, _, few, covered⟩ := And.intro (hull l i e mem) within.1
  have am := (Weak.ample H).add (add_sub_cancel (b l).Θ.𝔹.h a ▸ (Weak.ample H).add (b l).Θ.ample.1 low) (cZ.smul t0.le)
  have under : Under ((n + 1 : ℝ) • (b l).Θ.𝔹.h) Z (a + t • Z) := ⟨t, t0.le, (low.add ch).congr, (high.add ch).congr⟩
  obtain ⟨⟨U, count⟩, grow, lose⟩ := And.intro (Ground.Cell.exists_cover covered) (thin Z base _ under v cv.1
    ((narrow.add (ch.smul (sub_nonneg.2 less))).add (((ch.smul n.cast_nonneg).add (cZ.smul m.cast_nonneg)).smul ρ0.le)).congr)
  obtain ⟨p, q⟩ := rk_ker (((b l).S.termFromRow o).leaf m O (le_refl ⊤)).of am ((Weak.ample H).add am cv.1) (Summit.Model.Over.mem_step (𝕏.self.all.one cv.2) _)
  have := let _ := O.consts m; ((S.cut U (O.plain_of consts U m)).2.snd.2 am cv.1 (lose U) ε0.le).2 grow 1 (𝕏.self.all.one cv.2) isUnit_one
  exact ⟨ENNReal.toReal_le_of_le_ofReal (by positivity) (p.trans_le (ENNReal.ofReal_le_ofReal
      (((Weak.Action.rk_map ..).trans (dim_rows _ h c m am)).trans_le ((size Z base _ under).1.trans big)))),
    ENNReal.toReal_le_of_le_ofReal η0.le (q.trans_le (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.2
      ((Weak.Action.rk_map ..).trans_le (this.trans (add_le_add (Weak.Action.rk_map ..).ge (by grw [count, Nat.cast_succ, few]; linarith only [lt])))))))⟩

set_option maxHeartbeats 1000000 in
theorem Slender.exists_uniform_modulus_along_ray {p : Deg H} (base : Cvx Z ∧ 0 ≤ Z.1) (am : Weak.ample H p) (eff : ∃ δ > (0 : ℝ), δ • H.1 ≤ p.1) : k.choose > 0 ∧ ∀ E ≥ (1 : ℝ), ∀ ω > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0,
    ∀ l ∈ terms, Z ∈ 𝓨 l → ∀ {e g : Deg H} {J : ℝ} (cv : Limit.IsConvex e.1), Cvx g → 1 ≤ J → Cvx (e - (b l).S.o) → Cvx (C • (b l).Θ.𝔹.h + (b l).S.o - (J • p + g + e)) → ∀ᶠ m : ℕ in atTop,
    ∀ (c : B.Cell tripleUltrafilter) (O : CellChoice f c), c.Within r → ∀ t ∈ Set.Icc 0 (E * m), ∀ x ∈ Set.Icc 1 J, ∀ ⦃a u⦄, p + t • Z = u → x • u + g = a →
      letI T := (((b l).R.twist cv).rows h c m).map (O.φ m); T.dim a ≤ k.choose ∧ Weak.StrongHallCondition (O.χ m) T a (θ ^ 3 • u) ω := by
  obtain ⟨⟨cZ, pos⟩, V0, all⟩ := And.intro base k.choose_spec
  generalize k.choose = V at V0 all
  refine ⟨V0, fun E E1 ω ω0 => ?_⟩
  obtain ⟨ε, ε0, lt⟩ := exists_pos_mul_lt ω0 ((r + 1) * 13)
  obtain ⟨ρ, ρ0, all⟩ := all ε ε0
  filter_upwards [Ioc_mem_nhdsGT one_half_pos, (tendsto_pos (φ := fun x => (x + x ^ 3) * E) (by fun_prop) (by simp) fun _ _ => by positivity).eventually (Ioc_mem_nhdsGT ρ0),
    (tendsto_pos (φ := (3 ^ d * · * ((V + 1 + 1) ^ 2 * V))) (by fun_prop) (by simp) fun _ _ => by positivity).eventually (Ioc_mem_nhdsGT ε0)] with θ ⟨θ0, half⟩ narrow small l i base e g J ce cg J1 low high
  have cp : Cvx p := Weak.isConvex_of_ample am; have θ3 := pow_pos θ0 3
  obtain ⟨L, S, size, thin⟩ := all l i ce ((cp.smul (zero_le_one.trans J1)).add cg) low high
  refine thin.mono fun m thin => ?_
  rintro c O within t ⟨t0, slope⟩ x ⟨lo, hi⟩ _ _ rfl rfl
  obtain ⟨n, few, covered⟩ := within.1
  obtain ⟨U, count⟩ := Ground.Cell.exists_cover covered
  let O' : CellChoice f c := { O with V := U, plain := O.plain_of consts U }
  replace lt : (O'.V.k : ℝ) * 13 * ε < ω := by grw [show O'.V.k = n + 1 from count, Nat.cast_succ, few]; exact lt
  have cv := cp.add (cZ.smul t0)
  have row {y : ℝ} (z : 0 < y) (l : y ≤ x) : letI a := y • (p + t • Z) + g; Weak.ample H a ∧ Under (J • p + g) Z a :=
    ⟨(Weak.ample H).add (Transport.IsAmple.smul (A := 𝕏.self.all.rich H) ((Weak.ample H).add am (cZ.smul t0)) z) cg, y * t, by positivity, ((cp.smul z.le).add cg).congr,
      (cp.smul (sub_nonneg.2 (l.trans hi))).congr⟩
  replace thin {a} (u : Under (J • p + g) Z a) {y : ℝ} (z : 0 < y) (l : y ≤ θ + θ ^ 3) := thin Z base a u _ (cv.smul z.le) <| by
    replace l : y * E ≤ ρ := by grw [l]; exact narrow.2
    exact (((cp.smul (x := ρ * J - y) (by nlinarith only [l, z, E1, J1, ρ0])).add (cg.smul ρ0.le)).add (cZ.smul (x := ρ * m - y * t) (by grw [slope, ← l]; linarith only))).congr
  obtain ⟨⟨ga, ua⟩, gb, ub⟩ := And.intro (row (one_pos.trans_le lo) le_rfl) (row (y := x - θ) (by linarith only [lo, half]) (sub_le_self _ θ0.le))
  obtain ⟨grow, last⟩ := thin ua θ3 (le_add_of_nonneg_left θ0.le)
  have step : (x - θ) • (p + t • Z) + g + θ • (p + t • Z) = x • (p + t • Z) + g := by module
  exact ⟨((Weak.Action.rk_map ..).trans (((b l).R.twist ce).dim_rows h c m ga)).trans_le (size Z base _ ua).1, hall O' h S ga (cv.smul θ3.le)
    (let _ := O.consts m; fun s n u => (((S.cut O'.V (O'.plain m)).2.snd.2 ga (cv.smul θ3.le) (last _) ε0.le).2 grow s n u).trans (by gcongr; linarith only [ε0]))
    (kernels_new O' h S gb cv (eff.imp fun _ => .imp_right (le_add_of_le_of_nonneg · (smul_nonneg t0 pos))) ⟨θ0, by linarith only [half]⟩ (by positivity)
      (by have : 0 ≤ ((b l).R.twist ce).length ((x - θ) • (p + t • Z) + g) := Mx.rk_nonneg _; grw [(size Z base _ ub).2, (size Z base _ ub).1]) ε0 small.2
      ((thin ub (by positivity) le_rfl).2 _) step (step ▸ (thin ub θ0 (le_add_of_nonneg_right θ3.le)).1) grow) (by linarith only [lt])⟩

end FormsAsCovers.Summit.Prime.Inner.Folding
