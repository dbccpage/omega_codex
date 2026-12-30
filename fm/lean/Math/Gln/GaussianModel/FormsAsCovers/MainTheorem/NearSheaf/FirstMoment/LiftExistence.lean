import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FirstMoment.Cone
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FirstMoment.LiftedNorm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.AmpleDegree

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Near

open Grand Grand.Limit Filter Topology Finset NumberField Second
open FormsAsCovers.Graph (IsGauss)
open FormsAsCovers.Near.Lift (convolve)
open Fibres (polars polars_mem hilbertTest)
open Exact (IsBase place moved point)

variable {Q I : Type} [Divisors Q] [Fintype I] [DecidableEq I] {n d : ℕ} {M : Summit.Model Q d}

theorem sum_signs [NeZero d] {H h h' : (convex Q).Convex} (Y Y' : M.Over) (e : Deg h = Deg H) (e' : Deg h' = Deg H) (t t' χ g R) :
    ∑ a ∈ ({1, -1} : Finset ℝ), ∑ b ∈ ({1, -1} : Finset ℝ), (a * b) • ⇑(convolve (euler Y' e' (regradedTest e' (b • t'))) (convolve (euler Y e (regradedTest e (a • t))) (cut χ g R))) =
      (4 : ℝ) • lifted t' (lifted t (cut χ (g + polar e + polar e') R)) := by
  have eq {h} (Y : M.Over) (e : Deg h = Deg H) (a : ℝ) (t χ) : ⇑(convolve (euler Y e (regradedTest e (a • t))) χ) = ⇑(convolve (euler Y e (regradedTest e 0)) χ) + a • lifted t (χ <| · + polar e) :=
    funext fun g => (euler_regradedTest ..).trans (congr($((add_zero _).symm.trans (euler_regradedTest Y e 0 _).symm) + a * t $(funext fun u => congrArg χ (add_right_comm u (polar e) g))))
  have ne : (1 : ℝ) ≠ -1 := by norm_num
  have k : lifted t (cut χ (g + polar e + polar e') R) = (lifted t (cut χ g R <| · + polar e) <| · + polar e') :=
    funext fun _ => congrArg t (funext fun _ => by simp [cut]; congr 2 <;> abel)
  have split (f f' : Deg H → ℝ) (a : ℝ) : (fun u => (f + a • f') (u + polar e')) = (f <| · + polar e') + a • (f' <| · + polar e') := rfl
  simp only [sum_pair ne, eq, split, (lifted t').map_add, (lifted t').map_smul, k]; module

variable [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)]

omit [IsGauss (Fld n)] in
theorem suite_hasNorm [NeZero d] {P J : Type} [Divisors P] {pr : P → Graph.Pair n} {N k ε V F o κ} [NeZero N] {A : Exact.TubeFamily N (moved k pr) ε} (S : Exact.Suite (J := J) A V F o κ)
    (le : Exact.modelConstantsCost d ≤ κ) {σ : Q → P × ℝ} (s : Exact.Pulls σ) (a) : letI τ q := Prod.map (place k 0) id (σ q)
    ∀ᶠ H in Exact.polarisations Q, ∃ γ : Deg H, 0 ≤ γ.1 ∧ ∀ ⦃h : (convex Q).Convex⦄ (e : Deg h = Deg H), ∀ R ≥ (1 : ℝ), IsConvex (R • h.1 - S.H ∘ τ) → ∀ N ≥ (1 : ℝ),
      IsConvex (h.1 - N • S.Z ∘ τ) → ∀ c : ℝ, |c| * (S.B * R ^ (frank n - 1 + 1) / N) ≤ slack d → ∀ {X : Summit.Model Q d} (Y : X.Over), HasNorm Y (Submodule.inclusion e.ge γ)
        (regradedTest e (c • hilbertTest H d ((S.ζ a).pull (τ · |>.1)) (point (V ∘ Prod.fst) Prod.snd ∘ τ))) (slack d) :=
  eventually_hasNorm (S.exact a) le (fun _ c => s ((Exact.pulls_place 0).map c)) S.convex (S.dominates _ (.inl rfl)).convex

end FormsAsCovers.Summit.Near
