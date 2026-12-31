import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Decision.TermHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.TermHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.BaseDivisorRoot

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Prime.Inner.Folding
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Maass Summit.Prime.Strong
open Robustness.Covers (Cvx)
variable {B : Ground} {P P₀ F ν : Type} [Limit.Divisors P] [Limit.Divisors P₀] {d d₀ N W : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕏₀ : Model P₀ d₀} {H : (convex P).Convex}
  {A : B.Tame tripleUltrafilter} {h : B.SplitsAt tripleUltrafilter} {f : 𝕏.self.C →ₒ B.E} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]

structure Bundle.IsSet (b : Bundle N W H A h f) (V : Tuple A) (𝓞 : AddSubmonoid (Deg H)) (𝓑 : ∀ n, Submodule ℚ (𝕏.E n)) (j : F → 𝕏.self.Fn) (ψ : F → B.E) (Ψ U : P → ℝ)
    (Z K : ℕ → Deg H) (β : ℕ) : Prop where
  tuple : b.S.tuple.ops ⊆ V.ops ∧ b.S.tuple.d = V.d
  cone : ∀ e ∈ 𝓞, ((∀ x ≥ (0 : ℝ), x • e ∈ 𝓞) ∧ e ∈ b.p.degrees) ∧ ∃ c > (0 : ℝ), e.1 ≤ c • U
  own : b.Θ.Φ ∈ 𝓞 ∧ ∃ r > (0 : ℕ), 𝕏.Effective (r • Ψ - U)
  pos : 0 ≤ U
  site : b.Q.site = Yoneda.spectators B
  obeys : Robustness.Along.Obeys b.R j ψ ⊤
  bases (i) : Z i ∈ 𝓞 ∧ ∀ t > (0 : ℝ), b.IsAlong 𝓑 (t • Z i)
  kills (i c m) ⦃p q : Deg H⦄ : Cvx p → Cvx q → ∀ s ∈ 𝕏.self.all.sec ↑(q - p - (β * (m + 1)) • K i), b.R.on c m p q (fun _ => s) = 0

def Bundle.IsThin (b : Bundle N W H A h f) (𝓞 : AddSubmonoid (Deg H)) (Ψ : P → ℝ) (C V θ ε : ℝ) : Prop := ∀ r > (0 : ℕ), ∀ 𝓨 : Set (Deg H), (∀ Z ∈ 𝓨, Z ∈ 𝓞 ∧ 𝕏.Effective (r • (Ψ - Z.1))) →
  ∀ ⦃G e : Deg H⦄ (cv : Limit.IsConvex e.1), Cvx G → Cvx (C • b.Θ.𝔹.h + b.S.o - (G + e)) → ∃ L, (b.R.twist cv).IsThin h f G 𝓨 V θ ε L

set_option maxHeartbeats 1600000 in
theorem exists_setting {b : ν → Bundle N W H A h f} (l₀ : ν) {V : ν → Tuple A} {𝓞 U : ν → _} {pull S 𝓒 𝓕 Ψ Z K β C} {low : 𝕏₀.Lower 𝕏 pull} {j : F → _} {ψ} {w q : Deg H}
    (each : ∀ l, (b l).IsSet (V l) (𝓞 l) (Robustness.Along.exps low 𝓒) j ψ Ψ (U l) Z K β) (thin : ∃ V > 0, ∀ ε > 0, ∃ θ > 0, ∀ l, (b l).IsThin (𝓞 l) Ψ C V θ ε)
    (nef : 𝕏.IsBig H ∧ Cvx q ∧ Cvx (w - q) ∧ 0 < β) (pos : 0 ≤ w.1) (consts : ∀ x, f x ∈ B.consts) (splits : B.Splits)
    (sites : letI T := (Yoneda.spectators B).1 ⁻¹' B.sites; T.Infinite ∧ T ⊆ Robustness.Degrees.taken)
    (base : ∀ i, (∀ t > (0 : ℝ), Robustness.Along.IsBase (Y := 𝕏.self) (t • Z i) low S 𝓒) ∧ 0 ≤ (K i).1)
    (value : ∀ y ∈ S, Lies ((Yoneda.spectators B).1 ⁻¹' B.sites)ᶜ y → ∃ x, j x = y ∧ Lies B.sitesᶜ (ψ x)) (ring : ∀ x ∈ 𝓕, Transport.ground 𝕏.self x ∈ S)
    (above : ∀ᶠ γ : ℝ in 𝓝[>] 0, ∀ l, Rays.IsLow (b l).Θ.𝔹.h (w + γ • Tests.Space.polar H) 1) :
    ∃ 𝓨 𝓩, Setting b .univ 𝓨 𝓩 V (b l₀).Q 𝓞 𝓕 w q Z K β C ∧ ∀ Y ∈ 𝓩, ∀ x : ℝ, Below 𝕏 Ψ (x • Y).1 := by
  choose r r0 eff using fun l => (each l).own.2
  have Φ0 (l) : 0 ≤ U l := (each l).pos
  have z (l) : (0 : ℝ) < 2 * r l := mul_pos two_pos (Nat.cast_pos.2 (r0 l))
  let part l := (2 * r l : ℝ)⁻¹ • U l
  have part0 (l) : 0 ≤ part l := smul_nonneg (inv_pos.2 (z l)).le (Φ0 l)
  have scale {l e} (m : e ∈ 𝓞 l) : ∃ t > (0 : ℝ), (t⁻¹ • e).1 ≤ part l := let ⟨c, c0, le⟩ := ((each l).cone e m).2
    ⟨_, mul_pos c0 (z l), (inv_smul_le_iff_of_pos (mul_pos c0 (z l))).2 (by rwa [smul_smul, mul_inv_cancel_right₀ (z l).ne'])⟩
  have site := (each l₀).site
  refine ⟨fun l => {Z | Z ∈ 𝓞 l ∧ Z.1 ≤ part l₀ + part l}, {Y | ∃ i, ∃ t > (0 : ℝ), t • Z i = Y}, ⟨nef, pos, consts,
    fun _ _ 𝒰 π e => splits.at (f := Prod.fst ∘ π) ((tendsto_stage.mono_right Nat.hyperfilter_le_atTop).comp (congrArg Ultrafilter.toFilter e).le), site ▸ sites, (each · |>.tuple),
    ⟨P₀, F, _, d₀, 𝕏₀, pull, low, S, 𝓒, j, ψ, ?_, site ▸ value, ring⟩, fun l _ e m => ?_, fun i => ?_, fun l _ m => ?_,
    fun l _ => ⟨_, add_nonneg (part0 l₀) (part0 l), fun _ m k => ⟨m, k.2⟩, fun i => ?_⟩, above.mono fun _ k l _ => k l, ?_, fun i => ⟨(base i).2, fun l _ c => .of_forall ((each l).kills i c)⟩⟩, ?_⟩
  · rintro _ ⟨i, t, t0, rfl⟩
    have k := (base i).1 t t0
    simp only [smul_smul]
    refine ⟨⟨k.cvx, k.bounded.choose_spec.2.1⟩, fun x x0 => have k := (base i).1 _ (mul_pos x0 t0); ⟨k, k.isFilled⟩, fun l _ => ?_⟩
    have k := each l
    exact ⟨⟨k.site.trans site.symm, fun x x0 => mul_smul x t (Z i) ▸ (k.bases i).2 _ (mul_pos x0 t0), k.obeys⟩, fun x x0 => (k.cone _ ((k.cone _ (k.bases i).1).1.1 _ (mul_nonneg x0 t0.le))).1.2⟩
  · obtain ⟨t, t0, le⟩ := scale m
    have k := ((each l).cone e m).1; have mem := k.1 _ (inv_pos.2 t0).le
    exact ⟨k, _, ⟨mem, le_add_of_nonneg_of_le (part0 _) le⟩, (b l).p.isConvex ((each l).cone _ mem).1.2.choose_spec, t, t0, smul_inv_smul₀ t0.ne' e⟩
  · obtain ⟨t, t0, le⟩ := scale ((each l₀).bases i).1
    exact ⟨_, ⟨i, _, inv_pos.2 t0, rfl⟩, t, t0, smul_inv_smul₀ t0.ne' _, fun l _ => have m := ((each l).bases i).1
      ⟨⟨((each l).cone _ m).1.1 _ (inv_pos.2 t0).le, le_add_of_le_of_nonneg le (part0 _)⟩, m⟩⟩
  · rw [(b l).Θ.on.degree, add_sub_cancel_left]; exact nsmul_mem (each l).own.1 _
  · obtain ⟨c, c0, le⟩ := ((each l).cone _ ((each l).bases i).1).2
    obtain ⟨e, e0, less⟩ := ((each l).cone _ (each l).own.1).2
    refine ⟨2 * (N * (b l).Θ.β * e + β * c) * (2 * r l), by positivity, fun m m0 p => ?_⟩
    have one : (m + 1 : ℝ) ≤ 2 * m := by norm_cast; omega
    have x : 0 ≤ U l p := Φ0 l p; have y : 0 ≤ part l₀ p := part0 l₀ p; replace le : (Z i).1 p ≤ c * U l p := le p; replace less : (b l).Θ.Φ.1 p ≤ e * U l p := less p
    rw [(b l).Θ.on.degree, add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℝ]
    change _ * (b l).Θ.Φ.1 p + _ * (Z i).1 p ≤ _ * (part l₀ p + (2 * r l : ℝ)⁻¹ * U l p)
    push_cast; grw [le, less, one, ← y]; have := r0 l; exact le_of_eq (by field_simp; ring)
  · refine thin.imp fun _ => .imp_right fun k ε ε0 => (k ε ε0).imp fun _ => .imp_right fun k l _ G e cv cG _ =>
      k l (2 * r l₀ * r l) (by have := r0 l; have := r0 l₀; positivity) _ (fun Z m => ⟨m.1, ((Cancel.effective_nsmul (eff l₀) (r l)).add (Cancel.effective_nsmul (eff l) (r l₀))).mono ?_⟩) cv cG
    grw [m.2]; have := r0 l; have := r0 l₀; exact le_of_eq (by simp only [part]; match_scalars <;> field_simp; ring)
  rintro _ ⟨i, t, t0, rfl⟩ x
  obtain ⟨c, -, le⟩ := ((each l₀).cone _ (((each l₀).cone _ ((each l₀).bases i).1).1.1 t t0.le)).2
  exact (Below.mono ⟨_, eff l₀⟩ (Φ0 l₀) c le).mono ((base i).1 t t0).bounded.choose_spec.2.1 x le_rfl

theorem _root_.FormsAsCovers.Summit.Prime.Decide.weaken {B : Ground} {A : B.Tame tripleUltrafilter} {ι : Type} {V : ν → Tuple A} {t η η' α β k s r} {a : ν → ι → Op A.L} (h : Decide A V t a η α k s r) (x : η' ≤ η)
    (y : α ≤ β) : Decide A V t a η' β k s r := by
  rintro I κ _ _ e 𝒰 c π on X Y Z Z' R T U m few mem ⟨within, big, (le : m ≤ η')⟩ good cT dT above pos size reg cU sub rel
  have more := mul_le_mul_of_nonneg_right x pos.le
  exact (h e c π on X Y Z Z' R T U m few mem ⟨within, big, le.trans x⟩ good cT dT above pos size (by linarith only [reg, more]) cU sub
    { low := rel.low, high := rel.high, total := rel.total.trans more, onto := rel.onto.trans more, injective := rel.injective.trans more, single := rel.single.trans more,
      commutes := fun i => (rel.commutes i).imp fun _ => .imp_left more.trans' }).trans (by grw [y])

end FormsAsCovers.Summit.Prime.Inner.Folding
