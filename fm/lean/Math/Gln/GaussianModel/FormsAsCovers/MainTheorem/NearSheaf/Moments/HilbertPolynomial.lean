import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Moments.SecondMoment
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.HilbertPolynomial
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.Main

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves Fibres Filter Topology
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {H : (convex P).Convex} (d : ℕ) [NeZero d] {T : Sheaves P} {χ : T.Ob → ℝ} {D U U' : P → ℝ} {M : T.Ob} {x : ℝ}

def Agrees (ζ : Exact.Class P) (D : P → ℝ) (ν : (Deg H → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ ⦃F x⦄, Tendsto (fun j => derive H (Cox.const d 0) (ζ.poly D j) F 0) atTop (𝓝 x) → ν F = x

theorem agrees_hilbertTest (ζ D) : Agrees d ζ D (hilbertTest H d ζ D) := fun _ _ t => exists_linearLimit.choose_spec (t.mono_left Nat.hyperfilter_le_atTop)

def lifted (ν : (Deg H → ℝ) →ₗ[ℝ] ℝ) : Module.End ℝ (Deg H → ℝ) := .pi fun g => ν ∘ₗ .funLeft ℝ ℝ (· + g)

variable (H) in
def hilbertOf (χ : T.Ob → ℝ) (M : T.Ob) (g : Deg H) : ℝ := χ (T.twist g M)

variable {d} (div : T.Div = Deg H)
include div

omit [NeZero d] in
theorem lifted_eq (ν : (Deg H → ℝ) →ₗ[ℝ] ℝ) : lifted ν (hilbertOf H χ M) = hilbertOf H (fun M => ν (hilbertOf H χ M)) M :=
  funext fun g => congrArg ν (funext fun u => congrArg χ (T.twist_add (div.ge u.2) (div.ge g.2) M))

variable (const : T.C = Cox.const d 0)
include const

theorem Agrees.isLimit {ζ} {ν : (Deg H → ℝ) →ₗ[ℝ] ℝ} (h : Agrees d ζ D ν) (add : T.Additive (fun _ => True) χ) : IsLimit D ζ T χ fun M => ν (hilbertOf H χ M) :=
  ⟨fun _ _ _ e _ _ _ => (congrArg ν (funext fun _ => add (T.ext_twist _ e) trivial trivial trivial)).trans (map_add ν ..),
    fun {M _} t => h (t.congr fun j => .symm <| const ▸ (congrFun (derive_eq div _ χ M) 0).trans (congrArg _ (T.twist_zero M)))⟩

theorem Agrees.lifted_eq {ζ ξ} {ν τ : (Deg H → ℝ) →ₗ[ℝ] ℝ} (near : Agrees d ζ U ν) (far : Agrees d ξ D τ) (add : T.Additive (fun _ => True) χ)
    (h : ∀ t, IsLimit U ζ T χ t → ∃ v, |v| ≤ x ∧ Tendsto (fun j => T.op (ξ.poly D j) t M) atTop (𝓝 v)) : |τ (lifted ν (hilbertOf H χ M))| ≤ x := by
  have k := near.isLimit div const add
  obtain ⟨v, le, t⟩ := h _ k
  rwa [Near.lifted_eq div, (far.isLimit div const k.1).eq t]

theorem HasMoment.hilbert {ζ ξ} {R : Deg H} (h : HasMoment T ζ ξ U U' D R χ M x) (add : T.Additive (fun _ => True) χ) (pos : 0 ≤ R.1)
    {ν ν' : ℂ → (Deg H → ℝ) →ₗ[ℝ] ℝ} {τ : ℂ → ℂ → (Deg H → ℝ) →ₗ[ℝ] ℝ} (first : ∀ a, Agrees d (ζ 0 a) U (ν a)) (second : ∀ b, Agrees d (ζ 1 b) U' (ν' b))
    (far : ∀ a b, Agrees d (ξ 0 a * ξ 1 b) D (τ a b)) {K : ℝ} (hK : 0 ≤ K) (g : Deg H) : letI F a b := lifted (ν a) (lifted (ν' b) (hilbertOf H χ M))
    ∑ a ∈ {1, .I}, ∑ b ∈ {1, .I}, τ a b (fun u => F a b (u + g) - F a b (u + g - K • R)) = K * x := by
  have inner b := (second b).isLimit div const add
  have outer a b := (first a).isLimit div const (inner b).1
  obtain ⟨y, sum, lim⟩ := h inner outer K hK g (div.ge g.2)
  refine (Finset.sum_congr rfl fun a p => Finset.sum_congr rfl fun b q => (congrArg _ (funext fun u => ?_)).trans
    (((far a b).isLimit div const (outer a b).1).eq (lim a p b q))).trans sum
  have m := div.ge (K • R).2
  have := (outer a b).1 (T.ext_twist (u + g).1 (T.ext_cone ⟨m, smul_nonneg hK pos⟩ M)) trivial trivial trivial
  rw [← T.twist_add (div.ge (u + g).2) (neg_mem m)] at this
  beta_reduce
  rw [Near.lifted_eq div, Near.lifted_eq div, hilbertOf, hilbertOf, hilbertOf, ← T.twist_add (div.ge u.2) (div.ge g.2), sub_eq_iff_eq_add', sub_eq_add_neg]
  exact this

omit div const in
theorem hasVolume_lines {P β : Type} {e m d : ℕ} [Graph.Meets e P] {b : P → β} {S : Square b m} {X : Model (Twin b) d} (vol : ∀ u, X.vol u = Tests.volume (S.ext u))
    {T : Sheaves ((Twin b × ℝ) × ℝ)} {χ : T.Ob → ℝ} {O κ} (x : FormsAsCovers.Near.Line.pt ∘ Prod.fst ∈ T.Div) (y : FormsAsCovers.Near.Line.pt ∈ T.Div)
    (h : ∀ u ∈ T.Div, IsConvex u → χ (T.twist u O) = κ * X.line.line.vol u) : HasVolume (·.1.1) S (·.1.2) (·.2) χ O κ := fun A c div i j => by
  have step {P : Type} [Divisors P] {A : P → ℝ} (c : IsConvex A) (i : ℕ) : IsConvex (A ∘ Prod.fst + (i : ℝ) • FormsAsCovers.Near.Line.pt) :=
    Divisors.add_mem (Line.isConvex_fst c) (Divisors.smul_mem i.cast_nonneg Line.isConvex_pt)
  have := h _ (T.Div.add_mem (T.Div.add_mem div (T.Div.smul_mem (i : ℝ) x)) (T.Div.smul_mem (j : ℝ) y)) (step (step c i) j)
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ j]
  refine this.trans ((congrArg _ (X.line.vol_line_pt (step c i) j.cast_nonneg)).trans ?_)
  rw [X.vol_line_pt c i.cast_nonneg, vol]; ring

end FormsAsCovers.Summit.Near
