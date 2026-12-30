import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Square
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.ThetaOrder
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flows.Square
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.Square.Main

namespace FormsAsCovers.Blur.Diagonal
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology
open Grand.Variety (late)
open FormsAsCovers.Blur.True (HodgeModel HodgeSquare thetas ground)
open scoped FormsAsCovers.Blur.True

variable {L : Lin} [World L] [Arith L] {n : ℕ} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)} {γ : ℕ → V}

theorem settles (m : ∀ N, (γ N).1 ∈ thetas n) (tail : ∀ k : ℕ, ∀ᶠ N in atTop, ∀ i ≥ N, (k + 1) • (γ i).1 - k • (γ N).1 ∈ thetas n) : NearlyContainsFixedTheta γ := fun η p => by
  obtain ⟨k, l⟩ := exists_nat_one_div_lt p
  obtain ⟨N, tail⟩ := (tail k).exists
  refine ⟨γ N, m N, Eventually.mono (Nat.hyperfilter_le_atTop (eventually_ge_atTop N)) fun i le => ?_⟩
  refine ⟨(1 / (k + 1) / η) • ((k + 1) • γ i - k • γ N) + (1 - 1 / (k + 1) / η) • γ N,
    FormsAsCovers.Blur.True.convex_thetas (tail i le) (m N) (by positivity) (sub_nonneg.2 ((div_le_one p).2 l.le)) (add_sub_cancel ..), ?_⟩
  match_scalars <;> field_simp; ring

variable [HasField n] [NeZero n] {𝓖 : Setting L n} {a : Equation.Size n}

theorem ae_within {S : Square L n} {K : Type} [OpField K] [Variety.Consts K S.F] {X : AddChar V S.F₁} (M : Equation.IsModular a 𝓖 X γ) (h : Skoda.Facts S 𝓖 K)
    (hodge : ∀ {P : Skoda.Places S 𝓖} {j c}, j ∈ [S.y, S.x] → Equation.IsChainAt P j c → ∀ᵐ x ∂P.μ, Hodge.IsGeneric (c x)) (y) (P : Skoda.Places S 𝓖) :
    ∃ c : P.Index → Chain n, ∀ u : V, u.1 ∈ thetas n → ∀ t > (0 : ℚ), ∀ᵐ ω ∂P.μ, Hodge.IsGeneric (c ω) ∧
      letI s := t * (Hodge.divisor (c ω) u - a (c ω))
      QuaternionForms.Within s s (P.val ω (S.side y (S.Θ (-t) * .mk late fun _ => X (t • u)))) := by
  obtain ⟨j, side, e⟩ : ∃ j ∈ [S.y, S.x], S.side y = UltraPower.map late j := by cases y; exacts [⟨S.x, by simp, rfl⟩, ⟨S.y, by simp, rfl⟩]
  have chain := Equation.isChainAt h P j side
  refine ⟨Equation.chain h P j side, fun u m t p => ?_⟩
  have q : (0 : ℝ) ≤ t := by positivity
  filter_upwards [hodge side chain, M.ae_theta h side chain (hodge side chain) m q, (M.scalar_ratio side (fun _ => m) q).1.ae_within h P] with ω x eq within
  rw [e, ← Equation.power_rat (φ := fun _ => u), ← eq]; exact ⟨x, within⟩

variable {𝔾 : Subgroup (GL (Fin n) 𝔸)} {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A}
  [NeZero (2 * frank n - 2)] (Q : HodgeSquare M) (mem : ∀ i, (γ i).1 ∈ thetas n)

set_option maxHeartbeats 800000 in
theorem hasMonomials_of_modular (rows : HasRows V a) (modular : Equation.IsModular (S := Q.square mem) a 𝓖 M.x γ) (h : Skoda.Facts (Q.square mem) 𝓖 (Op (ground 𝓖).k.lin))
    (hodge : ∀ {P : Skoda.Places (Q.square mem) 𝓖} {j c}, j ∈ [(Q.square mem).y, (Q.square mem).x] → Equation.IsChainAt P j c → ∀ᵐ x ∂P.μ, Hodge.IsGeneric (c x)) :
    (Q.square mem).HasMonomials :=
  hasMonomials Q mem (settles mem modular.tail) rows (ae_within modular h hodge) h.decides

theorem true_layers (h : (Q.square mem).HasMonomials) : ∃ N, (Q.square mem).IsGeneric N ∧ (Q.square mem).IsLeast N ∧ ∃ β ∈ 𝓝 (1 : Label n), ∀ B ⊆ β,
    (Q.square mem).HasThinLayers N B ∧ ∀ᶠ t₁ in atTop, (Q.square mem).LayersAt B t₁ ∧ (Q.square mem).IsReduced B t₁ :=
  let ⟨N, generic, least, layers⟩ := exists_generic Q mem
  let ⟨β, m, trade⟩ := h.hasTrade
  ⟨N, generic, least, β, m, fun B l => layers B (trade B l) (Q.square_hasVolumes mem B)⟩

end FormsAsCovers.Blur.Diagonal
