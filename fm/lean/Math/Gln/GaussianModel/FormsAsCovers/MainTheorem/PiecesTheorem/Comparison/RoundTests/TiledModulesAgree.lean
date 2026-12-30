import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerCovers.CommonMultiple
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Tilings.TightEquations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.AllCovers.CommonRounding

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Grand.GradedComplexes Filter Topology Products Products.Rough Prime.Yoneda Finset
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat)
open Transport (Dom IsAmple)

variable {P P' A' F K : Type} [OpField F] [Divisors P] [Divisors P'] [Ring A'] [Ring K] [Algebra ℚ K] [BigLength K] {d d' : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over}
  {H : (convex P).Convex} {J : Site ↪ Site} {a b h o Φ z z' : Deg H} {e ε l l' : ℝ} {E : Y.Sheaf H} {L : Flat fun _ => E.M} [Consts Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {near} {Z ρ}
  {F' : Tests.Filtration (convex P') d' A'} {w w' : P' → ℝ} {O : Finer.Over (Y.all.deg H)} {V : GrMod O.deg (GenericFibreTheory.Rational.Spaces K)} {y y' : Deg H}
  {Q : Subquotient L J near} {α : Acts F' w w' O (Y.all.cox H) y y'} {φ : O.B' →+* ℕ → Y.flat.Fn} {A : Language.Rich (O.axes (Y.all.axes H))}

local notation "𝐭" => twists Φ z z'

variable {k ι ι' : Type} [Field k] [NumberField k] {W : GaussianFoundations.Flow} {𝓑 : Period.Boxes k W ι'} {𝒯} {𝓡} {ψ : W → ℝ} {m : ι → ℕ} {u : ℝ × ℝ} {s : ℝ} (C : Finer.Cover K α A 𝓡 𝓑 𝒯)
  (D : Summit.Generic.Scale ι (Y.all.rich H)) (j : ι') (ξ σ : ℝ) (𝒮 : Submodule ℝ (W → ℝ))

def HasDensity : Prop := letI T := (Y.all.cox H).sheaves (Y.all.rich H).regular K
  letI Z := (Y.all.cox H).ord (C.spot (𝓑.prime j)).leg ⊓ (Y.all.cox H).ord (C.spot (𝓑.prime j)).leg'
  ∃ a δ, T.IsTest (T.LiesOn Z) a δ ∧ (∀ i (Q : (Y.all.axes H).Mod K), (D.κ i).Has (D.h i) Q → T.LiesOn Z (Tests.Cox.ob Q) → D.t Q = δ (Tests.Cox.ob Q)) ∧
    ∀ V tied, ∃ g ∈ 𝒮, ∀ φ ∈ 𝒯, Period.Window ξ σ φ → (C.system (V := V) tied).Has (Y.all.rich H).regular j φ δ (∫ y, φ y * g y)

variable (K α A 𝓡 h Φ z z' l' m u s k W) in
structure Covered where
  {κ : Type} {boxes : Period.Boxes k W κ} {supply : AddSubmonoid (W → ℝ)}
  C : Finer.Cover K α A 𝓡 boxes supply
  j : κ
  ψ : W → ℝ
  corner (p : P') : w p = 0 → 0 < w' p → zeros C.Ω p = 0
  window : Period.Window ξ σ ψ
  levels : AreLevels h Φ z z' l' ψ m u s C D j
  suits (i : ι) : C.Suits ψ (m i) (rowCount d (Summit.Generic.reach d)) (D.κ i) (D.h i) (sections α) j

variable {D ξ σ}

set_option maxHeartbeats 800000 in
theorem eventually_agree [Summit.Generic.HasStandard (Y.all.axes H)] {W : ℕ → GaussianFoundations.Flow} (C : ∀ n, Covered (K := K) (α := α) (A := A) (𝓡 := 𝓡) (h := h) (Φ := Φ) (z := z) (z' := z') (l' := l')
      (m := m) (u := u) (s := s) (k := k) (W := W n) (D := D) (ξ := ξ) (σ := σ)) (f : Q.Feeds z z' l l' α φ)
    (mod : Q.IsModule O φ V) (t : Q.IsTrue a o T Z ρ) (slant : Slant X Φ.1 z.1 z'.1 e) (legs : AreLegs z z' T) (inside : IsInside (b - a)) (nef : ∀ {g}, g ∈ A.nef ↔ IsConvex g.1)
    (small : e ≤ 2) (ties : ∀ ρ ∈ 𝓡, φ ρ.x = 0 ∧ Dom A ((roundCount d (twistCount d) : ℝ)⁻¹ • h) ρ.g) {x I} (div : Lat.Divides Y x h (d • h.1))
    (flaws : ∀ n ≤ roundingFlawIndex d (twistCount d), ρ x h (b + n • h) ≤ I) (I0 : 0 ≤ I) {𝒮 : ∀ n, Submodule ℝ (W n → ℝ)} (dense : ∀ n, HasDensity (C n).C D (C n).j ξ σ (𝒮 n))
    (cont : ∀ n, ∀ g ∈ 𝒮 n, Continuous g) {μ : ∀ n, Bool → ι → (W n → ℝ) → ℝ} (linear : ∀ n c i (t : ℝ) g, μ n c i (t • g) = t * μ n c i g)
    (equal : ∀ᶠ i in D.𝒰, ∃ᶠ n in atTop, ∀ g ∈ 𝒮 n, μ n true i g = μ n false i g)
    {R : Bool → ι → Type} [∀ c i, Ring (R c i)] [∀ c i, Algebra ℚ (R c i)] [∀ c i, BigLength (R c i)] {V₀ : ∀ c i, GrMod (Y.all.deg H) (ModuleCat.{0} (R c i))} {r η : ℝ} (r0 : 0 < r)
    (tiles : ∀ c i 𝓕, ∀ γ > 0, ∀ᶠ n in atTop,
      (C n).C.TilesTo ((GrMod.twistF O.deg _ (b + o)).obj V) (Summit.Generic.window (D.κ i) (D.h i) (Summit.Generic.reach d)) r (C n).ψ (m i) (V₀ c i) (μ n c i) 𝓕 γ)
    (large : boxSumErrorCostConstant d (Summit.Generic.reach d) * (r * (flawCostConstant d (twistCount d) * I * (4 * l * s))) < η) {ω} (modulus : Robustness.Ranks.IsModulus D.𝒰 ω)
    {Q₀ : ∀ c i, (Y.all.axes H).Mod (R c i)} (reads : ∀ c, ∀ᶠ i in D.𝒰, IsRead (D.κ i) (D.h i) (ω i) (V₀ c i) (Q₀ c i) η) (pos : 0 < ε) :
    ∀ᶠ i in D.𝒰, |D.t (Q₀ true i) - D.t (Q₀ false i)| ≤ 2 * Summit.Generic.Scale.slack d * η + ε := by
  have levels := (C 0).levels
  have l0 := f.legs.1.1; have s0 := (levels.bounds f).2.1; have := flawCostConstant_pos (d := d) (twistCount d)
  have := Transport.cost_twist_constant_pos d (Summit.Generic.reach d); have := Transport.cost_twist_constant_pos d 1; have := splitCostConstant_nonneg (r := d)
  have e0 : 0 < boxSumErrorCostConstant d (Summit.Generic.reach d) := by unfold boxSumErrorCostConstant; positivity
  have : 0 ≤ boxSumConstantCost d := by unfold boxSumConstantCost; positivity
  obtain ⟨I', rfl⟩ : ∃ I', boxSumErrorCostConstant d (Summit.Generic.reach d) * (r * (flawCostConstant d (twistCount d) * I' * (4 * l * s))) = η :=
    ⟨η / boxSumErrorCostConstant d (Summit.Generic.reach d) / r / flawCostConstant d (twistCount d) / (4 * l * s), by field_simp⟩
  obtain ⟨M, M0, ν, E, lim, le, light, main⟩ := levels.exists_roundingsTo f mod t slant legs inside nef small ties div flaws I0 (I' := I') (lt_of_not_ge fun _ => large.not_ge (by gcongr))
  have zero : Tendsto (ν · * (boxSumConstantCost d * r * M)) (𝓝[>] 0) (𝓝 0) := by simpa using lim.mul_const (boxSumConstantCost d * r * M)
  have more {θ : ℝ} (o : θ ∈ Set.Icc 0 1) : 0 ≤ ν θ * (boxSumConstantCost d * r * M) := mul_nonneg (o.1.trans (le θ)) (by positivity)
  filter_upwards [light, equal, eventually_all.2 reads,
    main (ω := fun i θ => ω i θ + ν θ * (boxSumConstantCost d * r * M)) (ε := ε / 6) r0 (by positivity) ⟨fun i θ o => add_nonneg (modulus.1 i θ o) (more o), fun ε p =>
      ((modulus.2 _ (half_pos p)).and (zero.eventually_le_const (half_pos p))).mono fun _ k => k.1.mono fun _ l => (add_le_add l k.2).trans_eq (add_halves ε)⟩
    fun i θ o => le_add_of_nonneg_left (modulus.1 i θ o)] with i light equal reads main
  choose 𝓕 γ γ0 main using fun c =>
    main (Q₀ := Q₀ c i) ⟨(reads c).1, (reads c).2, fun θ o => ((reads c).3 θ o).trans (le_add_of_nonneg_right (more o)), by simpa using (reads c).4.add zero⟩
  obtain ⟨n, equal, tiles⟩ := (equal.and_eventually (eventually_all.2 fun c => tiles c i (𝓕 c) _ (γ0 c))).exists
  obtain ⟨a, δ, test, same, solve⟩ := dense n
  choose B B0 near using fun c => main c (C n).levels (C n).corner ((C n).suits i) (tiles c) (C n).window test (same i)
  obtain ⟨p, ⟨light, -⟩, near⟩ := (light.and (eventually_all.2 near)).exists
  obtain ⟨g, mem, has⟩ := solve _ light.tied
  replace near (c) := (near c light.tied (cont n g mem) has).2
  simp only [linear, mul_inv_cancel_left₀ (B0 _).ne', abs_le] at near
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [near true, near false, equal g mem]

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
