import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Decision.TwistedSummands
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Moduli.UniformOverSums
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Conversion.OrderForm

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

theorem _root_.FormsAsCovers.Summit.Robustness.Compare.Facts.mono {J K : Type} [OpField K] {w : Wish 𝕏 H J} {M : RamanujanBound.GrMod (𝕏.self.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {V : Bool → _} {g : ∀ j, M ⟶ V j} {U m η δ}
    (k : Facts w g U m η) (le : η ≤ δ) : Facts w g U m δ := have l := ENNReal.ofReal_le_ofReal le
  ⟨k.onto, fun u i => (k.windows u i).imp fun _ => .imp_right fun k j a i => (k j a i).trans l, k.size, fun G u i a j => (k.fills G u i a j).trans (add_le_add l le_rfl),
    fun a i => (k.ties a i).mono l, fun i => (k.exact i).trans l⟩

def Summands.HasModulus (s : Summands N W H A h f κ c) (m : ℕ) (S : Set (Deg H)) (p E : Deg H) (V θ : ℝ) (ω : ℝ → ℝ) : Prop := ∀ (Γ : Robustness.Values.Bed H (s.O.𝕋 m)) ι, Γ.R.IsRowMatrixModel (total (s.leaf m)) ι →
  ∀ a ∈ S, ∀ t ≥ (0 : ℝ), Γ.R.dim (a + t • E) ≤ V ∧ ∀ x ∈ Set.Icc θ 1, Γ.R.Kernels (a + t • E) (x • p) (ω x)

set_option maxHeartbeats 600000 in
theorem exists_cube {ν : Type} [Finite ν] (b : ν → Bundle N W H A h f) {𝓩} {w q g : Deg H} (base : ∀ i, ((b i).R.twist (b i).S.cv).HasBase h f 𝓩) (consts : ∀ x, f x ∈ B.consts)
    (cv : Cvx q ∧ Cvx (w - q)) (am : Weak.ample H g) (L : ℝ) (k : ℕ) (r : ℝ) : ∃ V ω, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ ∀ θ ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ m : ℕ in atTop,
    ∀ {I κ : Type} [Fintype κ] [DecidableEq κ] {𝒰 : Ultrafilter I} {c : B.Cell 𝒰} (s : Summands N W H A h f κ c) {u p Z : Deg H} {e : ℝ}, Z ∈ 𝓩 → Cvx Z → Fintype.card κ ≤ k →
    (∀ l, s.term l ∈ Set.range b ∧ (s.cell l).Within r) → Cvx u ∧ Cvx (θ • g - L • u) ∧ Cvx p ∧ Cvx (w + (2 : ℝ) • g + m • Z - p) ∧ 0 ≤ e → s.HasModulus m (cube w q g u L) p (e • Z) V θ ω := by
  obtain ⟨cq, less⟩ := cv
  have cw : Cvx w := (less.add cq).congr; have cg : Cvx g := Weak.isConvex_of_ample am
  have sum (x : Fin 3 → ℝ) : ∑ i, x i • ![w, q, g] i = x 0 • w + x 1 • q + x 2 • g := Fin.sum_univ_three _
  have good {x y z : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) (c : 2⁻¹ ≤ z) : Weak.ample H (x • w + y • q + z • g) :=
    add_comm (z • g) _ ▸ (Weak.ample H).add (Transport.IsAmple.smul (A := 𝕏.self.all.rich H) am (lt_of_lt_of_le (by simp) c)) ((cw.smul a).add (cq.smul b))
  obtain ⟨V, ω, lim, main⟩ := exists_modulus b (G := w + (0 : ℝ) • q + (2 : ℝ) • g) (S := L • w + q + L • g) (v := ![w, q, g]) base consts
    (by simpa only [one_smul] using good (z := 2) zero_le_one le_rfl (by norm_num)) (isCompact_Icc (a := ![0, 0, 2⁻¹]) (b := ![L, 1, L]))
    (Fin.forall_fin_succ.2 ⟨⟨cw, show Cvx (_ - w) from (cg.add cg).congr⟩, Fin.forall_fin_two.2 ⟨⟨cq, show Cvx (_ - q) from ((less.add cg).add cg).congr⟩, cg, show Cvx (_ - g) from (cw.add cg).congr⟩⟩)
    (fun x i => sum x ▸ ⟨good (i.1 0) (i.1 1) (i.1 2),
      (((cw.smul (x := L - x 0) (sub_nonneg.2 (i.2 0))).add (cq.smul (x := 1 - x 1) (sub_nonneg.2 (i.2 1)))).add (cg.smul (x := L - x 2) (sub_nonneg.2 (i.2 2)))).congr⟩) k r
  refine ⟨V, ω, lim, fun θ i => (main θ i.1).mono fun m main => ?_⟩
  rintro I κ _ _ 𝒰 c s u p Z e inside cZ few each ⟨cu, tiny, cp, short, e0⟩ Γ ι of _ ⟨x, mx, y, my, z, mz, n, mn, rfl⟩ t t0
  have key ρ (j : ρ ∈ Set.Icc θ 1) := main s Γ inside cZ few each of ![x, y, z] ⟨Fin.forall_fin_succ.2 ⟨mx.1, Fin.forall_fin_two.2 ⟨my.1, mz.1⟩⟩, Fin.forall_fin_succ.2 ⟨mx.2, Fin.forall_fin_two.2 ⟨my.2, mz.2⟩⟩⟩
    ρ j _ (cu.smul mn.1) (((tiny.add (cu.smul (sub_nonneg.2 mn.2))).add (cg.smul (sub_nonneg.2 j.1))).add ((cw.add cg).smul (i.1.le.trans j.1))).congr _ (mul_nonneg t0 e0)
  rw [sum, mul_smul] at key
  exact ⟨(key 1 ⟨i.2, le_rfl⟩).1, fun ρ j => kernels_less Γ (key ρ j).2 ((Weak.ample H).add ((Weak.ample H).add (good mx.1 my.1 mz.1) (cu.smul mn.1)) ((cZ.smul e0).smul t0))
    (cp.smul (i.1.le.trans j.1)) (short.smul (i.1.le.trans j.1)).congr⟩

set_option maxHeartbeats 1000000 in
theorem Summands.HaveFacts.exists_freeCoverSmallKernel [Countable I] {J : Type} {s : Summands N W H A h f κ c} {w : Wish 𝕏 H J} {Q Good m μ δ pull S rows p V θ ω} {e ε : ℝ} {low : 𝕏₀.Lower 𝕏 pull} {𝓒} {j : F → _} {ψ}
    (facts : s.HaveFacts w Q m Good μ δ) (site : ∀ l, (s.term l).Q.site = Q.site) (splits : B.SplitsAt 𝒰) (big : 𝕏.IsBig H) (consts : ∀ x, f x ∈ B.consts)
    (base : Robustness.Along.IsBase (Y := 𝕏.self) Z low S 𝓒) (filled : Robustness.Along.IsFilled Z (Robustness.Along.exps low 𝓒)) (along : ∀ l, (s.term l).IsAlong (Robustness.Along.exps low 𝓒) Z)
    (obeys : ∀ l, Robustness.Along.Obeys (s.term l).R j ψ ⊤) (value : ∀ y ∈ S, Lies (Q.site ⁻¹' B.sites)ᶜ y → ∃ x, j x = y ∧ Lies B.sitesᶜ (ψ x))
    (am : ∀ a ∈ w.rows, Weak.ample H a) (poles : ∀ o ∈ w.poles, ∃ t ≥ (0 : ℝ), t • Z = o) (modulus : s.HasModulus m rows p (e • Z) V θ ω) (e0 : 0 ≤ e) (ε0 : 0 < ε) (D : ℕ) :
    ∃ (𝒯 U : _) (Γ : Robustness.Values.Bed H (s.O.𝕋 m)) (ι Y : _), letI g := toHalf (s.pure m 𝒯) Sum.isLeft
      Good 𝒯 ∧
      (∀ a, Γ.R.dim a ≤ ∑ l, (s.leaf m l).Γ.R.dim a ∧ ∀ v ω, 0 ≤ ω → (∀ l, Weak.StrongHallCondition (s.O.χ m) (s.leaf m l).Γ.R a v ω) → Robustness.Values.Hall Γ.R a v (Fintype.card (κ ⊕ κ) * ω)) ∧
      Y ∈ Robustness.Link.monomials 𝕏 ↑((D : ℝ)⁻¹ • e • Z) ∧ Facts w g U ((d + 1) * μ + δ) ((2 * (d + 3) ^ 4 : ℕ) * δ) ∧ Robustness.Compare.FreeCoverSmallKernel w Γ ι g p rows (e • Z) D V θ ω Y ε ∧
      ∀ O : Robustness.Compare.Order 𝕏 H, O.Z = Z ∧ O.taken = Q.site ⁻¹' B.sites ∧ Weak.ample H O.p → (∀ x ∈ O.base, Transport.ground 𝕏.self x ∈ S) →
        (∀ l, ∀ z ∈ O.𝒵, ∀ ⦃a b : Deg H⦄, Cvx a → Cvx b → ∀ t ∈ 𝕏.self.all.sec ↑(b - a - z), (s.term l).R.on (s.cell l) m a b (fun _ => t) = 0) →
        Robustness.Compare.Still w O g U ∧ ∃ V, Robustness.Compare.BaseSurjectionDatum ι (fun j a => ((g j).app a).hom.ker) U w.all O V := by
  obtain ⟨𝒯, U, good, inv, facts, each⟩ := facts
  have cZ : Cvx Z := base.cvx
  obtain ⟨Γ, ι, of, bed, less⟩ := exists_hall_of_firm (s.pure m 𝒯)
  obtain ⟨Y, mem, step⟩ := Summands.exists_step big along filled cZ inv am (x := (D : ℝ)⁻¹ * e) (by positivity) ε0
  rw [mul_smul] at mem step
  refine ⟨𝒯, _, Γ, ι, Y, good, less, mem, facts, ⟨of, fun j a g => bed _ _ _ (liesOn_ker _ _ g j), modulus Γ ι of _, fun a i x x0 => ?_, 
    ⟨FormsAsCovers.Summit.Robustness.Degrees.monomials_central mem, mem.2 _⟩, ?_⟩, ?_⟩
  · have near {ε : NNReal} (z : 0 < ε) := StrongRankDescent.finite_of_off ((Summands.exists_step big along filled cZ inv am (mul_nonneg x0 e0) (ε := ε) z).choose_spec.2 a i 0 le_rfl)
    simp only [ENNReal.ofReal_coe_nnreal] at near; rw [zero_smul, add_zero, mul_smul] at near
    exact congrArg ENNReal.toReal (le_antisymm (ENNReal.le_of_forall_pos_le_add fun _ z _ => (near z).2) (ENNReal.le_of_forall_pos_le_add fun _ z _ => (near z).1))
  · rintro _ ⟨a, i, x, x0, rfl⟩; rw [smul_smul x]; exact step a i _ (mul_nonneg x0 e0)
  rintro O ⟨rfl, taken, ap⟩ ground kills
  exact ⟨Summands.still big along filled cZ inv taken poles am (each along) kills,
    Summands.exists_baseSurjectionDatum_summands site splits big consts inv taken ap base ground along obeys (taken ▸ value) (each along) bed⟩

structure Bundle.IsOver (b : Bundle N W H A h f) (Q : Inner 𝕏.self H A) {pull} (low : 𝕏₀.Lower 𝕏 pull) (𝓒 : ∀ n, Submodule ℚ (𝕏₀.E n)) (j : F → 𝕏.self.Fn) (ψ : F → B.E) (Z : Deg H) : Prop where
  site : b.Q.site = Q.site
  along : ∀ t > (0 : ℝ), b.IsAlong (Robustness.Along.exps low 𝓒) (t • Z)
  obeys : Robustness.Along.Obeys b.R j ψ ⊤

def Summands.Supplies (s : Summands N W H A h f κ c) (m : ℕ) (𝒯 : κ ⊕ κ → Set (Deg H)) (O : Robustness.Compare.Order 𝕏 H) (a g : Deg H) (C η θ : ℝ) : Prop :=
  ∃ (W' : Bool → _) (e : ∀ j, W' j ⟶ half (s.pure m 𝒯) Sum.isLeft j) (S : Robustness.Compare.LatticeWithQuotients O (s.O.𝕋 m) (fun j => RamanujanBound.GrMod.twist (W' j) g) C η θ),
    (∀ j a, Function.Surjective ((S.g j).app a).hom) ∧
    (∀ j b, Function.Injective ((e j).app b).hom ∧ ((e j).app b).hom.range = ((Products.GradedSubmodules.gen (M := total (s.pure m 𝒯)) (a := a) ⊤).1 b).map ((toHalf (s.pure m 𝒯) Sum.isLeft j).app b).hom) ∧
    ∀ b, S.Γ.R.dim b ≤ ∑ l, (s.leaf m l).Γ.R.dim (b + g) ∧ ∀ v ω, 0 ≤ ω → (∀ l, Weak.StrongHallCondition (s.O.χ m) (s.leaf m l).Γ.R (b + g) v ω) → Robustness.Values.Hall S.Γ.R b v (Fintype.card (κ ⊕ κ) * ω)

def Summands.Serves {ι : Type} (s : Summands N W H A h f κ c) (m : ℕ) (Good : (κ ⊕ κ → Set (Deg H)) → Prop)
    (Q : Inner 𝕏.self H A) (S : Set 𝕏.self.Fn) (𝒳 : Finset (ℝ × ℝ × ℝ)) (w q g u E : Deg H) (D : ℕ) (𝓛 : ι → Deg H × 𝕏.F)
    (σ y C η θ : ℝ) : Prop := ∀ ρ > (0 : ℝ),
  ∃ 𝒯, Good 𝒯 ∧
  ∃ Y ∈ Robustness.Link.monomials 𝕏 ↑((D : ℝ)⁻¹ • E), ∀ O, Robustness.Compare.Grid O 𝒳 w q u E ρ D Y 𝓛 → O.p = σ⁻¹ • O.k ∧ O.taken = Q.site ⁻¹' B.sites →
    (∀ x ∈ O.base, Transport.ground 𝕏.self x ∈ S) → (∀ l, ∀ z ∈ O.𝒵, ∀ ⦃a b : Deg H⦄, Cvx a → Cvx b → ∀ t ∈ 𝕏.self.all.sec ↑(b - a - z), (s.term l).R.on (s.cell l) m a b (fun _ => t) = 0) →
    s.Supplies m 𝒯 O ((2 * σ)⁻¹ • w + (2 : ℝ)⁻¹ • g) ((4 : ℝ) • g + y • E) C η θ

set_option maxHeartbeats 2000000 in
variable (d) in
theorem exists_supplied (K : ℕ) {σ : ℝ} (two : 2 ≤ σ) : ∃ L : ℕ, ∀ C ≥ 1, ∃ μ > 0, ∀ η > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ (𝒳 : Finset (ℝ × ℝ × ℝ)) (ι : Type) [Finite ι], ∀ᶠ count : ℕ in atTop,
    ∀ {B : Ground} {P ν : Type} [Limit.Divisors P] [Finite ν] {N W : ℕ} [NeZero N] {𝕏 : Model P d} {H} {A : B.Tame tripleUltrafilter} {h} {f : 𝕏.self.C →ₒ B.E} [Algebra ℚ (Op A.L)]
    [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] (b : ν → Bundle N W H A h f) (Q : Inner 𝕏.self H A) {𝓩} {w q g : Deg H} {y : ℝ} (k : ℕ) (r : ℝ),
    (∀ x ∈ 𝒳, x.1 ∈ Set.Icc (2 : ℝ) K ∧ x.2.1 ∈ Set.Icc 0 1 ∧ x.2.2 ∈ Set.Icc 2 (K - y)) → 0 ≤ y → 𝕏.IsBig H ∧ Cvx q ∧ Cvx (w - q) ∧ Weak.ample H g → (∀ x, f x ∈ B.consts) →
    (∀ i, ((b i).R.twist (b i).S.cv).HasBase h f 𝓩) → ∃ Λ : ℝ, ∀ u : Deg H, 0 ≤ u.1 ∧ Weak.ample H u ∧ Cvx (g - Λ • u) → ∀ Z ∈ 𝓩, Cvx Z ∧ 0 ≤ Z.1 → ∀ e : ℝ,
    ∀ᶠ D : ℕ in atTop, ∀ᶠ θ in 𝓝[>] 0, ∀ x ≥ (0 : ℝ), ∀ 𝓛 : ι → _, (∀ l, Robustness.Compare.HasFraction (X := 𝕏) (Q.site ⁻¹' B.sites) θ (u + x • Z) (𝓛 l)) →
    ∃ (J : Type) (𝒲 : Wish 𝕏 H J) (list : Fin count → 𝒲.Letter), (Function.Surjective list ∧ 𝒲.IsSupportedOnSites (Q.site ⁻¹' B.sites) ∧ 𝒲.poles = {0, x • Z} ∧
      ∀ a, a ∈ 𝒲.rows ∨ a ∈ 𝒲.steps → Cvx (L • (w + g) - a)) ∧ ∀ᶠ m : ℕ in atTop, ∀ t ∈ Set.Ioc (D * x) (e * m),
    ∀ {I κ P₀ F : Type} [Countable I] [Fintype κ] [DecidableEq κ] [Limit.Divisors P₀] {𝒰 : Ultrafilter I} {c : B.Cell 𝒰} (s : Summands N W H A h f κ c) {Good d₀ pull S} {𝕏₀ : Model P₀ d₀}
      {low : 𝕏₀.Lower 𝕏 pull} {𝓒} {j : F → _} {ψ}, s.HaveFacts 𝒲 Q m Good μ δ → Fintype.card κ ≤ k → B.SplitsAt 𝒰 →
      (∀ l, (s.term l ∈ Set.range b ∧ (s.cell l).Within r) ∧ (s.term l).IsOver Q low 𝓒 j ψ Z) →
      (∀ t > (0 : ℝ), Robustness.Along.IsBase (Y := 𝕏.self) (t • Z) low S 𝓒 ∧ Robustness.Along.IsFilled (t • Z) (Robustness.Along.exps low 𝓒)) →
      (∀ y ∈ S, Lies (Q.site ⁻¹' B.sites)ᶜ y → ∃ x, j x = y ∧ Lies B.sitesᶜ (ψ x)) →
      s.Serves m Good Q S 𝒳 w q g u (t • Z) D 𝓛 σ y C η θ := by
  obtain ⟨L, a, L0, main⟩ := Robustness.Compare.exists_wished d K two
  refine ⟨L + 1, fun C C1 => ?_⟩
  obtain ⟨μ, μ0, light⟩ := exists_pos_mul_lt one_half_pos (4 * C * (d + 1))
  refine ⟨μ, μ0, fun η η0 => ?_⟩
  obtain ⟨ε, ε0, main⟩ := main C C1 η η0
  have tiny (c : ℝ) {x : ℝ} (z : 0 < x) := (((continuous_const_mul c).tendsto' 0 0 (mul_zero c)).mono_left (nhdsWithin_le_nhds (s := .Ioi 0))).eventually_le_const z
  filter_upwards [tiny (4 * C) one_half_pos, tiny (2 * (d + 3) ^ 4 : ℕ) ε0] with δ small least 𝒳 ι _
  refine (eventually_ge_atTop (2 + (((a * 𝒳.card + 2 * a) * 2 + Nat.card (𝒳 × 𝒳 × Fin (d + 1) × Bool × Option (ι ⊕ ι))) * ((d + 1) * (d + 1))) * ((d + 1) * (d + 1)))).mono fun count many => ?_
  intro B P ν _ _ N W _ 𝕏 H A h f _ _ b Q 𝓩 w q g y k r box y0 nef consts base
  obtain ⟨V, ω, lim, modulus⟩ := exists_cube b base consts ⟨nef.2.1, nef.2.2.1⟩ nef.2.2.2 L k r
  obtain ⟨θ₁, ⟨Λ, main⟩, unit⟩ := ((main 𝕏 𝒳 box y0 nef V ω lim).and (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨M, M1, M2, M3⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop Λ).and (eventually_ge_atTop (L / θ₁)))).exists
  refine ⟨M, fun u ⟨u0, au, below⟩ Z inside ⟨cZ, Z0⟩ e => ?_⟩
  have cu : Cvx u := Weak.isConvex_of_ample au; have cw : Cvx w := (nef.2.2.1.add nef.2.1).congr; have cg : Cvx g := Weak.isConvex_of_ample nef.2.2.2
  replace below {x} (l : x ≤ M) : Cvx (g - x • u) := (below.add (cu.smul (sub_nonneg.2 l))).congr
  obtain ⟨rows, steps, card, inner, short, main⟩ := main u ⟨u0, au, below M2⟩
  obtain ⟨γ, slope, half⟩ := ((tiny e one_pos).and (Ioc_mem_nhdsGT (inv_pos.2 two_pos))).exists
  filter_upwards [main γ half, eventually_gt_atTop 0] with D main D0
  filter_upwards [main] with θ main x x0 𝓛 fractions
  obtain ⟨letter, sound, main⟩ := main fractions
  generalize eq : (⟨rows, steps, {0, x • Z}, letter⟩ : Wish 𝕏 H _) = 𝒲
  obtain ⟨list, onto⟩ : ∃ list : Fin count → 𝒲.Letter, Function.Surjective list := by
    have : Finite 𝒲.all := eq ▸ (rows.finite_toSet.add (Set.toFinite {0, x • Z})).to_subtype
    have few : Nat.card 𝒲.all ≤ (a * 𝒳.card + 2 * a) * 2 := eq ▸ Set.natCard_add_le.trans (Nat.mul_le_mul (by simpa using le_self_add.trans card) ((Set.ncard_insert_le ..).trans (by simp)))
    have := Fintype.ofFinite 𝒲.Letter
    obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le (α := 𝒲.Letter) (β := Fin count) (by
      rw [← Nat.card_eq_fintype_card, Fintype.card_fin]; clear this; grw [← many, ← few]; simp [Nat.card_sum, -Nat.card_coe_set_eq])
    have : Nonempty 𝒲.Letter := ⟨.inl true⟩
    exact ⟨_, Function.invFun_surjective i.injective⟩
  subst eq
  refine ⟨_, _, list, ⟨onto, ⟨fun a i => i.elim (inner a · |>.1) (short a · |>.1), by rintro _ (rfl | rfl); exacts [.zero, cZ.smul x0], sound⟩, rfl, fun a i =>
    i.elim (fun i => (((inner a i).2.add cw).add cg).congr) fun i => ((short a i).2.add ((cw.add cg).smul L.cast_nonneg)).congr⟩, (modulus θ₁ unit).mono fun m modulus => ?_⟩
  rintro t ⟨late, high⟩ I κ P₀ F _ _ _ _ 𝒰 c s Good d₀ pull S 𝕏₀ low 𝓒 j ψ facts few splits each ground value ρ ρ0
  have t0 : 0 < t := late.trans_le' (by positivity); have z := mul_pos (inv_pos.2 ρ0) t0
  have σ0 := inv_pos.2 (two_pos.trans_le two); have σ1 := sub_nonneg.2 (inv_le_one_of_one_le₀ (one_le_two.trans two))
  have cE := cZ.smul t0.le; have cp := (cw.add (cE.smul half.1.le)).add cu
  have same : ρ • (ρ⁻¹ * t) • Z = t • Z := by rw [smul_smul, mul_inv_cancel_left₀ ρ0.ne']
  replace modulus := modulus s (e := t) inside cZ few (each · |>.1) ⟨cu, ((below M3).smul unit.1.le).congr (by have := unit.1; match_scalars <;> field_simp), (cp.smul σ0.le).add cg,
    (((cp.smul σ1).add (below M1)).add (cZ.smul (x := m - γ * t) (by nlinarith only [high, slope, half.1, m.cast_nonneg (α := ℝ)]))).congr, t0.le⟩
  obtain ⟨𝒯, U, Γ, val, Y, pure, less, mem, facts, beds, rest⟩ := facts.exists_freeCoverSmallKernel (ε := ε / (2 * (L * D))) (each · |>.2.site) splits nef.1 consts (ground _ z).1 (ground _ z).2
    (each · |>.2.along _ z) (each · |>.2.obeys) value (inner · · |>.1)
    (by rintro _ (rfl | rfl); exacts [⟨0, le_rfl, zero_smul ..⟩, ⟨x / (ρ⁻¹ * t), by positivity, by rw [smul_smul, div_mul_cancel₀ _ z.ne']⟩])
    ((congrArg (s.HasModulus m _ _ · V θ₁ ω) same).mpr modulus) ρ0.le (by positivity) D
  rw [same] at mem beds
  refine ⟨𝒯, pure, Y, mem, fun O grid shape sites kills => ?_⟩
  obtain ⟨still, _, beam⟩ := rest O ⟨grid.eq.2.1.trans (smul_smul ..), shape.2, by
    rw [shape.1, grid.eq.1, add_comm]; exact Transport.IsAmple.smul (A := 𝕏.self.all.rich H) ((Weak.ample H).add au (cw.add cE)) σ0⟩ sites kills
  obtain ⟨W', i, S, covers, image, le⟩ := main grid ⟨shape.1, cE, smul_nonneg t0.le Z0⟩ ⟨x / t, ⟨by positivity, (div_le_div_iff₀ t0 (by positivity)).2 (by linarith only [late])⟩,
    by rw [smul_smul, div_mul_cancel₀ _ t0.ne']⟩ (facts.mono least) (by linarith only [light, small]) still beds beam
  exact ⟨W', i, S, covers, image, fun b => ⟨(le b).1.trans (less _).1, fun v ω z k => (le b).2 ((less _).2 v ω z k)⟩⟩

end FormsAsCovers.Summit.Prime.Inner.Folding
