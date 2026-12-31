import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Summands.HypothesesHold
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Decision.SumsAgree
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.UniformModulus.ThinTermSums
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.UniformModulus.GeneratorPoles

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Prime.Inner.Folding.Uniform

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone Pairs
open Ground.Cell (limit)
open Robustness.Compare (Wish Facts)
open Robustness.Covers (Cvx)
open Robustness.Compare (cube)

variable {B : Ground} {P P₀ I κ F : Type} [Limit.Divisors P] [Limit.Divisors P₀] [Fintype κ] [DecidableEq κ] {d d₀ N W : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕏₀ : Model P₀ d₀}
  {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {h : B.SplitsAt tripleUltrafilter} {f : 𝕏.self.C →ₒ B.E} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]
  {𝒰 : Ultrafilter I} {c : B.Cell 𝒰} {a Z : Deg H} {𝓑 : ∀ n, Submodule ℚ (𝕏.E n)}

set_option maxHeartbeats 1000000 in
theorem exists_cube {ν : Type} (b : ν → Bundle N W H A h f) {𝓩} {G w q g : Deg H} {L : ℝ} (thin : AreThin h f G 𝓩 fun i => (b i).R.twist (b i).S.cv) (nef : ∀ Z ∈ 𝓩, Cvx Z)
    (top : Cvx (G - (L + 1) • (w + g))) (one : 1 ≤ L) (consts : ∀ x, f x ∈ B.consts) (cv : Cvx q ∧ Cvx (w - q)) (am : Weak.ample H g) (k : ℕ) (r : ℝ) :
    ∃ V ω, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ ∀ θ ∈ Set.Ioc (0 : ℝ) 1, ∀ T : Finset ν, ∀ᶠ m : ℕ in atTop,
    ∀ {I κ : Type} [Fintype κ] [DecidableEq κ] {𝒰 : Ultrafilter I} {c : B.Cell 𝒰} (s : Summands N W H A h f κ c) {u p Z : Deg H} {e : ℝ}, Z ∈ 𝓩 → Cvx Z → Fintype.card κ ≤ k →
    (∀ l, s.term l ∈ b '' T ∧ (s.cell l).Within r) → Cvx u ∧ Cvx (θ • g - L • u) ∧ Cvx p ∧ Cvx (w + (2 : ℝ) • g + m • Z - p) ∧ 0 ≤ e → s.HasModulus m (cube w q g u L) p (e • Z) V θ ω := by
  obtain ⟨cq, less⟩ := cv
  have cw : Cvx w := (less.add cq).congr; have cg : Cvx g := Weak.isConvex_of_ample am
  have wide : Cvx (G - (w + (2 : ℝ) • g)) := ((top.add ((cw.add cg).smul (sub_nonneg.2 one))).add cw).congr
  obtain ⟨V, ω, lim, main⟩ := exists_uniform b thin consts (wide.add (cw.add (cg.add cg))).congr nef k r
  refine ⟨V, ω, lim, fun θ i T => (main θ i.1 T).mono fun m main => ?_⟩
  rintro I κ _ _ 𝒰 c s u p Z e inside cZ few each ⟨cu, tiny, cp, short, e0⟩ Γ ι of _ ⟨x, mx, y, my, z, mz, n, mn, rfl⟩ t t0
  have first := (cw.smul mx.1).add (cq.smul my.1)
  have good : Weak.ample H (x • w + y • q + z • g + n • u) := (Weak.ample H).add (add_comm (z • g) _ ▸
    (Weak.ample H).add (Transport.IsAmple.smul (A := 𝕏.self.all.rich H) am (lt_of_lt_of_le (by simp) mz.1)) first) (cu.smul mn.1)
  have row := (Weak.ample H).add good ((cZ.smul e0).smul t0)
  obtain ⟨dim, ker⟩ := main s Γ inside few each of row ⟨_, mul_nonneg t0 e0, (Cvx.of (Weak.isConvex_of_ample good)).congr,
    ((((top.add (cw.smul (sub_nonneg.2 mx.2))).add (less.add (cq.smul (sub_nonneg.2 my.2)))).add (cg.smul (sub_nonneg.2 mz.2))).add
      ((tiny.add (cu.smul (sub_nonneg.2 mn.2))).add (cg.smul (sub_nonneg.2 i.2)))).congr⟩
  exact ⟨dim, fun ρ j => kernels_less Γ (ker ρ j.1) row (cp.smul (i.1.le.trans j.1)) ((short.add wide).smul (i.1.le.trans j.1)).congr⟩

set_option maxHeartbeats 2000000 in
variable (d) in
theorem exists_supplied (K : ℕ) {σ : ℝ} (two : 2 ≤ σ) : ∃ L : ℕ, ∀ C ≥ 1, ∃ μ > 0, ∀ η > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ (𝒳 : Finset (ℝ × ℝ × ℝ)) (ι : Type) [Finite ι], ∀ᶠ count : ℕ in atTop,
    ∀ {B : Ground} {P ν : Type} [Limit.Divisors P] {N W : ℕ} [NeZero N] {𝕏 : Model P d} {H} {A : B.Tame tripleUltrafilter} {h} {f : 𝕏.self.C →ₒ B.E} [Algebra ℚ (Op A.L)]
    [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] (b : ν → Bundle N W H A h f) (Q : Inner 𝕏.self H A) {𝓩} {G w q g : Deg H} {y : ℝ} (k : ℕ) (r : ℝ),
    (∀ x ∈ 𝒳, x.1 ∈ Set.Icc (2 : ℝ) K ∧ x.2.1 ∈ Set.Icc 0 1 ∧ x.2.2 ∈ Set.Icc 2 (K - y)) → 0 ≤ y → 𝕏.IsBig H ∧ Cvx q ∧ Cvx (w - q) ∧ Weak.ample H g → (∀ x, f x ∈ B.consts) →
    AreThin h f G 𝓩 (fun i => (b i).R.twist (b i).S.cv) ∧ (∀ Z ∈ 𝓩, Cvx Z) ∧ Cvx (G - L • (w + g)) →
    ∃ Λ : ℝ, ∀ u : Deg H, 0 ≤ u.1 ∧ Weak.ample H u ∧ Cvx (g - Λ • u) → ∀ Z ∈ 𝓩, Cvx Z ∧ 0 ≤ Z.1 → ∀ e : ℝ,
    ∀ᶠ D : ℕ in atTop, ∀ᶠ θ in 𝓝[>] 0, ∀ x ≥ (0 : ℝ), ∀ 𝓛 : ι → _, (∀ l, Robustness.Compare.HasFraction (X := 𝕏) (Q.site ⁻¹' B.sites) θ (u + x • Z) (𝓛 l)) →
    ∃ (J : Type) (𝒲 : Wish 𝕏 H J) (list : Fin count → 𝒲.Letter), (Function.Surjective list ∧ 𝒲.IsSupportedOnSites (Q.site ⁻¹' B.sites) ∧ 𝒲.poles = {0, x • Z} ∧
      ∀ a, a ∈ 𝒲.rows ∨ a ∈ 𝒲.steps → Cvx (L • (w + g) - a)) ∧ ∀ terms : Finset ν, ∀ᶠ m : ℕ in atTop, ∀ t ∈ Set.Ioc (D * x) (e * m),
    ∀ {I κ P₀ F : Type} [Countable I] [Fintype κ] [DecidableEq κ] [Limit.Divisors P₀] {𝒰 : Ultrafilter I} {c : B.Cell 𝒰} (s : Summands N W H A h f κ c) {Good d₀ pull S} {𝕏₀ : Model P₀ d₀}
      {low : 𝕏₀.Lower 𝕏 pull} {𝓒} {j : F → _} {ψ}, s.HaveFacts 𝒲 Q m Good μ δ → Fintype.card κ ≤ k → B.SplitsAt 𝒰 →
      (∀ l, (s.term l ∈ b '' terms ∧ (s.cell l).Within r) ∧ (s.term l).IsOver Q low 𝓒 j ψ Z) →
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
  intro B P ν _ N W _ 𝕏 H A h f _ _ b Q 𝓩 G w q g y k r box y0 nef consts base
  obtain ⟨V, ω, lim, modulus⟩ := exists_cube b (L := L) (w := w) (g := g) base.1 base.2.1 base.2.2.congr (Nat.one_le_cast.2 L0) consts ⟨nef.2.1, nef.2.2.1⟩ nef.2.2.2 k r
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
    i.elim (fun i => (((inner a i).2.add cw).add cg).congr) fun i => ((short a i).2.add ((cw.add cg).smul L.cast_nonneg)).congr⟩, 
    fun terms => (modulus θ₁ unit terms).mono fun m modulus => ?_⟩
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

def Compares {ν : Type} (b : ν → Bundle N W H A h f) (τ : ν → ∀ c : B.Cell tripleUltrafilter, c.Sub → c.Sub → ℝ) (Ours : ν → ∀ c, CellChoice f c → Prop) (Q : Inner 𝕏.self H A) (S : Set 𝕏.self.Fn)
    (𝓩 : Set (Deg H)) (ι : Type) (𝒳 : Finset (ℝ × ℝ × ℝ)) (w q g : Deg H) (o n k : ℕ) {v : ν → Deg H} (cv : ∀ l, Cvx (v l)) (terms : Set ν) (r σ y C μ δ η α : ℝ) : Prop :=
  ∀ Λ : ℝ, ∃ u : Deg H, (0 ≤ u.1 ∧ Weak.ample H u ∧ Cvx (g - Λ • u)) ∧ ∃ Z ∈ 𝓩, ∃ e : ℝ, ∃ᶠ D : ℕ in atTop, ∃ᶠ θ in 𝓝[>] 0, ∃ x ≥ (0 : ℝ), ∃ 𝓛 : ι → _,
    (∀ l, Robustness.Compare.HasFraction (X := 𝕏) (Q.site ⁻¹' B.sites) θ (u + x • Z) (𝓛 l)) ∧
    ∀ {I κ : Type} [Countable I] [Fintype κ] [DecidableEq κ] {𝒰 : Ultrafilter I} {c : B.Cell 𝒰} (s : Summands N W H A h f κ c) (i : κ ⊕ κ → ν),
      (∀ l, i l ∈ terms ∧ s.term l = b (i l) ∧ Ours (i l) _ (s.outlet l)) → Fintype.card κ ≤ k → c.Within r → ∑ l, exc (limit (s.Y l)) (limit (s.X l)) < μ →
      ∑ l, (s.term l).S.tuple.cellKoszulLength (s.cell l) (s.X l) (s.Y l) < δ →
      (∀ᶠ m : ℕ in hyperfilter ℕ, ∀ t ∈ Set.Ioc (D * x) (e * m), 
        ((s.summandsFromRow o).beyond (cv <| i ·)).Serves m ((s.summandsFromRow o).Purges (cv <| i ·) m n δ) Q S 𝒳 w q g u (t • Z) D 𝓛 σ y C η θ) →
      ∑ l, τ (i (.inr l)) (s.cell (.inr l)) (s.X (.inr l)) (s.Y (.inr l)) ≤ ∑ l, τ (i (.inl l)) (s.cell (.inl l)) (s.X (.inl l)) (s.Y (.inl l)) + α

set_option maxHeartbeats 2000000 in
variable (d) in
theorem exists_decided (K : ℕ) {σ : ℝ} (two : 2 ≤ σ) : ∀ᶠ T : ℕ in atTop, ∀ n : ℕ, ∀ᶠ o : ℕ in atTop, ∃ L : ℕ, ∀ C ≥ 1, ∃ μ > 0, ∀ η > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ (N : ℕ) [NeZero N], ∀ᶠ ε in 𝓝[>] 0,
    ∀ (𝒳 : Finset (ℝ × ℝ × ℝ)) (ι : Type) [Finite ι], ∀ᶠ count : ℕ in atTop, ∀ {B : Ground} {P P₀ F ν : Type} [Limit.Divisors P] [Limit.Divisors P₀] {W M d₀ : ℕ} {𝕏 : Model P d}
    {𝕏₀ : Model P₀ d₀} {H} {A : B.Tame tripleUltrafilter} {h} {f : 𝕏.self.C →ₒ B.E} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] (b : ν → Bundle N W H A h f)
    (Q : Inner 𝕏.self H A) {V : ν → Tuple A} {τ Ours 𝓩 pull S k} {terms : Set ν} {low : 𝕏₀.Lower 𝕏 pull} {𝓒} {j : F → _} {ψ} {w q g : Deg H} {y r α : ℝ} {v : ν → Deg H} (cv : ∀ l, Cvx (v l)),
    L ≤ M ∧ L ≤ W ∧ N ≤ W ∧ 0 ≤ α → (∀ x ∈ 𝒳, x.1 ∈ Set.Icc (2 : ℝ) K ∧ x.2.1 ∈ Set.Icc 0 1 ∧ x.2.2 ∈ Set.Icc 2 (K - y)) → 0 ≤ y → 𝕏.IsBig H ∧ Cvx q ∧ Cvx (w - q) ∧ Weak.ample H g →
    (∀ x, f x ∈ B.consts) → (∀ (I : Type) [Countable I] (𝒰 : Ultrafilter I) (π : I → ℕ × ℕ × ℕ), 𝒰.map π = tripleUltrafilter → B.SplitsAt 𝒰) →
    (∀ Z ∈ 𝓩, (Cvx Z ∧ 0 ≤ Z.1) ∧ (∀ t > (0 : ℝ), Robustness.Along.IsBase (Y := 𝕏.self) (t • Z) low S 𝓒 ∧ Robustness.Along.IsFilled (t • Z) (Robustness.Along.exps low 𝓒)) ∧
      ∀ l ∈ terms, (b l).IsOver Q low 𝓒 j ψ Z ∧ ∀ t ≥ (0 : ℝ), t • Z ∈ (b l).p.degrees) → (∀ y ∈ S, Lies (Q.site ⁻¹' B.sites)ᶜ y → ∃ x, j x = y ∧ Lies B.sitesᶜ (ψ x)) →
    (∀ l, (b l).S.tuple.ops ⊆ (V l).ops ∧ (b l).S.tuple.d = (V l).d) →
    AreThin h f (T • (w + g)) 𝓩 (fun l : terms => (b l).R.twist (((b l).S.termFromRow o).beyond (cv l)).cv) → (∀ l ∈ terms,
      (Cvx ((b l).Θ.𝔹.h - (w + g)) ∧ Cvx (v l - T • (b l).Θ.𝔹.h) ∧ Cvx (n • (b l).Θ.𝔹.h - v l - T • (b l).Θ.𝔹.h)) ∧
      ∀ c, ∃ O : CellChoice f c, O.IsUsual ∧ Nonempty (((b l).S.weak O).FiniteModuleReading M) ∧ Ours l c O) →
    Compares b τ Ours Q S 𝓩 ι 𝒳 w q g o n (k * ⌊μ / 3 * r⌋₊) cv terms r σ y C μ δ η (α * (μ / 3 / 2)) →
    ∃ Z ∈ 𝓩, ∃ x ≥ (0 : ℝ), ∃ a : ν → Fin count → Op A.L, (∀ l i, a l i ∈ (V l).ops ∧ Lies B.sites (a l i)) ∧ (∀ l ∈ terms, ∀ i, (b l).F.IsFraction (b l).p {0, x • Z} (a l i)) ∧
      ∀ some : Finset ν, ↑some ⊆ terms → Decide A V τ a ε α k some r := by
  obtain ⟨L₀, supplied⟩ := exists_supplied d K two
  refine ((eventually_ge_atTop L₀).and (eventually_ge_atTop (d * L₀ + 1))).mono fun T long n => (exists_decide d n).mono fun o all => ?_
  obtain ⟨L, one, range, decide⟩ := all
  refine ⟨L, fun C C1 => ?_⟩
  obtain ⟨μ, μ0, supplied⟩ := supplied C C1
  refine ⟨μ, μ0, fun η η0 => ?_⟩
  filter_upwards [supplied η η0, self_mem_nhdsWithin] with δ supplied δ0 N _
  filter_upwards [decide N (μ / 3) (by positivity) δ δ0] with ε decide 𝒳 ι _
  filter_upwards [supplied 𝒳 ι] with count supplied
  intro B P P₀ F ν _ _ W M d₀ 𝕏 𝕏₀ H A h f _ _ b Q V τ Ours 𝓩 pull S k terms low 𝓒 j ψ w q g y r α v twist numbers box y0 nef consts splits base value tuple thin each compares
  obtain ⟨Λ, main⟩ := supplied (fun l : terms => (⟨((b l).S.termFromRow o).beyond (twist l)⟩ : Bundle N 0 H A h f)) Q (k * ⌊μ / 3 * r⌋₊) r box y0 nef consts ⟨thin, (base · · |>.1.1),
    (((nef.2.2.1.add nef.2.1).add (Cvx.of (Weak.isConvex_of_ample nef.2.2.2))).smul (sub_nonneg.2 (Nat.cast_le.2 long.1))).congr⟩
  obtain ⟨u, tiny, Z, inside, e, often⟩ := compares Λ
  obtain ⟨cv, ground, above⟩ := base Z inside
  obtain ⟨D, often, main⟩ := (often.and_eventually (main u tiny Z inside cv e)).exists
  obtain ⟨θ, ⟨x, x0, 𝓛, fractions, compares⟩, main⟩ := (often.and_eventually main).exists
  obtain ⟨J, 𝒲, list, ⟨onto, sane, poles, short⟩, main⟩ := main x x0 𝓛 fractions
  have := Finite.of_surjective list onto
  have pair : insert 0 𝒲.poles = {0, x • Z} := by rw [poles, Set.insert_idem]
  replace poles l (i : l ∈ terms) : 𝒲.poles ⊆ (b l).p.degrees := poles ▸ Set.pair_subset (zero_mem _) ((above l i).2 x x0)
  have ch l : Cvx (b l).Θ.𝔹.h := Weak.isConvex_of_ample (b l).Θ.ample.1
  replace short l (i : l ∈ terms) a (m : a ∈ 𝒲.rows ∨ a ∈ 𝒲.steps) : Cvx (n • (b l).Θ.𝔹.h - (a + v l)) ∧ Weak.ample H (v l - d • a) := by
    obtain ⟨step, low, high⟩ := (each l i).1
    have k := (short a m).add (step.smul L₀.cast_nonneg)
    exact ⟨((k.add high).add ((ch l).smul (sub_nonneg.2 (Nat.cast_le.2 long.1)))).congr, add_sub_cancel (b l).Θ.𝔹.h (v l - d • a) ▸ (Weak.ample H).add (b l).Θ.ample.1
      (show Cvx (v l - d • a - (b l).Θ.𝔹.h) from (((k.smul d.cast_nonneg).add low).add ((ch l).smul (sub_nonneg.2 (Nat.cast_le.2 long.2)))).congr)⟩
  have letters l : ∃ a : 𝒲.Letter → Op A.L, (∀ i, a i ∈ (b l).S.tuple.ops ∧ Lies B.sites (a i)) ∧ 
      (l ∈ terms → (∀ i, (b l).F.IsFraction (b l).p (insert 0 𝒲.poles) (a i)) ∧ ((b l).S.termFromRow o).AreLetters 𝒲 n (v l) a) := by
    by_cases i : l ∈ terms; swap; · exact ⟨0, fun _ => ⟨.inl ⟨0, map_zero _⟩, .of_fixed smul_zero⟩, (absurd · i)⟩
    exact (((b l).S.termFromRow o).exists_fractions (n := n) (twist l) (by rw [(above l i).1.site]; exact sane) ⟨(b l).S.hasRow_of_add_le (by omega), (b l).S.hasRow_of_add_le (by omega)⟩ (poles l i)
      fun a m => (short l i a (.inl m)).1).imp fun _ k => ⟨k.2.1, fun _ => k⟩
  choose a mem letters using letters
  refine ⟨Z, inside, x, x0, (a · <| list ·), fun l _ => (mem l _).imp_left ((tuple l).1 ·), fun l i _ => pair ▸ (letters l i).1 _, fun some sub => ?_⟩
  intro I κ _ _
  refine decide b (Q := Q) (Ours := Ours) twist onto numbers consts sane (fun l i => have i := sub i; ⟨tuple l, (above l i).1.site, poles l i, (letters l i).2,
    ((each l i).1.2.2.add ((ch l).smul T.cast_nonneg)).congr, short l i, (each l i).2⟩) ?_
  rw [mul_div_cancel₀ μ three_ne_zero]
  intro I κ _ _ _ 𝒰 c s i own few within size flaws facts
  have finite l := (own l).1
  replace own l := (own l).imp_left (@sub _)
  refine compares s i own few within size flaws ?_
  filter_upwards [facts, Nat.hyperfilter_le_atTop (main (some.preimage _ Subtype.val_injective.injOn))] with m facts main t mem
  refine main t mem ((s.summandsFromRow o).beyond (twist <| i ·)) (j := j) (ψ := ψ) facts few (splits I 𝒰 _ (s.on s.first)) (fun l => ?_) ground value
  have k := (own l).2.1 ▸ (above _ (own l).1).1
  exact ⟨⟨⟨⟨_, (own l).1⟩, Finset.mem_preimage.2 (finite l),
    congrArg (fun b : Bundle N W H A h f => (⟨(b.S.termFromRow o).beyond (twist (i l))⟩ : Bundle N 0 H A h f)) (own l).2.1.symm⟩, Ground.Cell.Within.along within (s.on l)⟩, 
    k.site, fun t z => { k.along t z with }, k.obeys⟩

theorem _root_.FormsAsCovers.Summit.Prime.Decide.single {B : Ground} {A : B.Tame tripleUltrafilter} {ν ι : Type} {V : ν → Tuple A} {t η α k l r} {a : ν → ι → Op A.L} (h : Decide A V t a η α k {l} r) :
    Decide A (fun _ : Unit => V l) (fun _ => t l) (fun _ => a l) η α k {()} r := by
  intro I κ _ _ _ 𝒰 c π on X Y Z Z' R T U m few _
  exact h (fun _ => l) c π on X Y Z Z' R T U m few fun _ => Finset.mem_singleton_self l

end FormsAsCovers.Summit.Prime.Inner.Folding.Uniform
