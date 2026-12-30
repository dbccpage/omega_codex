import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.SheetSideData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ShortLattice.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Middle
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Summit.Robustness.Join
open Set (Icc)
open scoped ENNReal NNReal Grand.Volume
variable {P : Type} [Divisors P] {d N ν r : ℕ} {X X₁ : Summit.Model P d} {H : (convex P).Convex} {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n]
  [NeZero (2 * frank n - 2)] {c : Blur.ModuleRanks.Setup Ω n} [Variety.Consts (Legs c) X.self.Fn] {far : Bool} {E : Scene c X N far} {T a w τ e e₀ : ℚ} {m K B δ Λ η ε : ℝ≥0}
  (D : Input E T m) (O : E.Over X₁ H) (𝓑 : Set E.β) (level : E.β → ℚ)

def Scene.Over.Copies (k ν : ℕ) (δ : ℝ≥0) (A : ∀ q, Side X₁ H (E.R q)) (M : ∀ q, (E.L q).Mod) : Prop := ∃ W : ∀ q, (E.L q).Mod,
  (∀ q, (A q).Restricts (E.ρ q).val O.hom (O.deg q) (W q)) ∧ Ranks.IsFit E.T.𝒰 k W ∧ ∀ σ, Ranks.IsRank E.T.𝒰 k σ → |σ W - ν * σ M| ≤ k * (k * δ)

theorem gap_rows {I : Type} {𝒰 : Ultrafilter I} {R V : I → Type} [∀ q, Ring (R q)] [∀ q, RamanujanBound.BigLength (R q)] [∀ q, Gauged (R q)] [∀ q, AddCommGroup (V q)] [∀ q, Module (R q) (V q)]
    {U A C U' A' C' : ∀ q, Submodule (R q) (V q)} (u : ∀ q, U q = U' q) (a : ∀ q, A q = A' q) (c : ∀ q, C q = C' q) (h : gap 𝒰 U' A' = 0 ∧ ν * gap 𝒰 A' (U' ⊔ C') ≤ .ofReal δ) :
    gap 𝒰 U A = 0 ∧ ν * gap 𝒰 A (fun q => U q ⊔ C q) ≤ δ := by
  rwa [funext u, funext a, funext c, ← ENNReal.ofReal_coe_nnreal]

namespace Input

def HasSide (r : ℕ) (j : Bool) (a e : ℚ) (η : ℝ≥0) (p : X₁.self.Fn →+* X.self.Fn) (v : ℚ → X.self.Fn) (deg : ℚ → E.I × ℕ → Deg H) (Good : (∀ q, Side X₁ H (E.R q)) → Prop) : Prop :=
  ∃ G C : ∀ q, Join.Lattice H ((D.acts q).comp p), C ≤ G ∧ Good (D.trueSide p G C) ∧ ∀ b ∈ 𝓑, (level b : ℝ) ∈ Icc (1 / 8 : ℝ) (r + 1) →
    letI row (G : ∀ q, Join.Lattice H ((D.acts q).comp p)) q := ((G q).row (deg (level b) q)).map (D.acts q (v (level b)))
    D.Shows j a (level b - e) b η (row G) (row C)

variable {D O 𝓑 level} {S : D.Sheet} {M : Formal (Robustness.Bridge.Terms E.f) S.k} {θ : ℝ} {k : ℕ} {h : E.I × ℕ → Deg H} {Tame Good : (∀ q, Side X₁ H (E.R q)) → Prop}

variable (D O 𝓑 level h r k θ Λ) in
structure IsRuled : Prop where
  grid : D.IsGrid O 𝓑 level r θ Λ
  steps : D.HasSteps O 𝓑 level
  pos (q) : 0 ≤ (O.ray q).1
  wide : 2 * r + d + 3 ≤ N
  short : k ≤ r
  window : ∀ t ∈ Finset.Icc 1 k, (E.index t).1 ∈ 𝓑
  flat (q) (t : ℝ) : IsConvex (t • (O.h q - h q)).1

variable (ruled : D.IsRuled r Λ O 𝓑 level θ k h) (built : S.IsBuilt)
include ruled built
set_option maxHeartbeats 1600000

theorem IsRuled.exists_sides {j g ξ 𝓐 p} {deg : ℚ → E.I × ℕ → Deg H} {𝓠 : Finset ℚ}
    (alike : S.Alike M ν j g a w τ δ K ξ 𝓐) (step : Sheet.IsStep c w τ e₀ m K B δ) (a0 : 0 ≤ a) (le : e₀ ≤ ξ)
    (twist : e ∈ Icc 0 (1 / 16)) (window : w ≤ 1 / 32 ∧ r + 1 + a ≤ τ) (sub : ∀ t ∈ 𝓠, (t : ℝ) ∈ Icc (1 / 8 : ℝ) (r + 1)) (small : 8 * δ < ε ∧ δ < η) (u v : ℚ → X.self.Fnˣ)
    (orders : ∀ (t : ℚ) q, (u t).1 ∈ X.self.secs ↑((t : ℝ) • O.h q - deg t q) ∧ (u t)⁻¹.1 ∈ X.self.secs ↑(deg t q - (t : ℝ) • O.h q))
    (has : D.HasSide 𝓑 level r j a e (η / 2) p (v ·) deg Good)
    (tame : ∀ M x, S.IsSlim O 𝓑 M x ν h r θ K Λ → E.terms.Good {x} → Tame (S.side O 𝓑 M x ν)) :
    ∃ A A', Tame A ∧ Good A' ∧ O.Copies k ν δ A (Whole.read S ⟨e - a, M.gen, M.rel⟩) ∧ ∃ (φ : ∀ q, X.self.Fn × X.self.Fn →+* Module.End (E.R q) ((A q).V × (A' q).V)) (W : _),
      IsJoined E.Z E.Q E.f E.T.𝒰 (E.clock.term ·.1) (E.S ·.1) O.ray 𝓑 level g 𝓐 𝓠 e₀ Λ B ε φ W ∧ (∀ q s, (A q).both (A' q) s = φ q (O.hom s, p s)) ∧
      ∀ b ∈ 𝓑, letI t := level b; t ∈ 𝓠 → ∀ᶠ q in E.T.𝒰,
        Compare.IsNearIsoToQuotients (((A q).top (A' q)).row (deg t q)) ((W t b q).map (φ q (↑(u t)⁻¹, ↑(v t)⁻¹))) ((A q).ker (A' q) · |>.row (deg t q)) (12 * η) := by
  refine alike.exists_short.elim fun x short => has.elim fun G has => has.elim fun C has => short.out.elim fun _ out => ?_
  have le' := has.1; have good := has.2.1; have shows := has.2.2; have deg' := out.2.1
  have r0 : (0 : ℚ) ≤ r := r.cast_nonneg
  refine ⟨S.side O 𝓑 ⟨e - a, M.gen, M.rel⟩ x ν, D.trueSide p G C, tame ⟨e - a, M.gen, M.rel⟩ x ⟨built, short.formed, short.hasSize built ?_, ?_, ⟨_, ruled.grid⟩, ruled.wide, ruled.flat⟩
    short.good, good, ?_, ?_⟩
  · constructor <;> linarith only [window.1, window.2, r0, a0]
  · change e - a + x.deg ∈ _; constructor <;> linarith only [twist.1, twist.2, deg']
  · refine built.exists_module (M := ⟨e - a, M.gen, M.rel⟩) O (by linarith only [ruled.short, ruled.wide, r.zero_le, d.zero_le]) ruled.window alike.gen.1.1 fun t m b => ?_
    obtain ⟨low, high⟩ : (1 : ℚ) ≤ t ∧ (t : ℚ) ≤ r := mod_cast (Finset.mem_Icc.1 m).imp_right (·.trans ruled.short)
    have eq {z : ℚ} (zero : z = 0) (A R q) := (S.carrier q).row_twist (J := M.Ω) (E.ω q) (E.base b q) A R (show t - (e - a) = t - e + a - z by linarith only [zero])
    have near := (out.2.2.2 b (t - e) ⟨by linarith only [low, twist.2, window.1], by linarith only [high, twist.1, window.2, a0]⟩).2
    exact gap_rows (eq rfl {x} ∅ · |>.1) (eq out.2.2.1 M.gen M.rel · |>.1) (eq out.2.2.1 M.gen M.rel · |>.2) near
  have := alike.exists_joined (O := O) (e := e) (𝓠 := 𝓠) short step a0 built le (fun t m => by
    obtain ⟨x, y⟩ : 1 / 8 ≤ t ∧ t ≤ r + 1 := by rify; exact sub t m
    refine ⟨?_, ?_, ?_⟩ <;> linarith only [x, y, twist.1, twist.2, window.1, window.2]) ruled.grid ruled.steps ruled.pos small p G C le' u v deg orders fun b i m => shows b i (sub _ m)
  exact this

end Input
end FormsAsCovers.Summit.Robustness.Middle
