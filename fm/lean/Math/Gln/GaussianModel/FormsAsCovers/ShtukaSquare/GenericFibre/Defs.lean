import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.LimitClassTower
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Geometry

noncomputable section
namespace FormsAsCovers.Blur.Bridge
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True
open Submodule (span)
open Grand.Volume (vol)
open Toric (points)

structure Total (d : ℕ) where
  {K F E J : Type}
  [field₀ : OpField K]
  [field : OpField F]
  [consts : Consts K F]
  [serves : Serves K F]
  [group : AddCommGroup E]
  [module : Module ℚ E]
  {D : ℕ}
  {Y : Numbers E D}
  {U : Ultrafilter J}
  B : Bases K F Y U
  narrow : Tendsto B.base U B.narrow
  fine : Filter J
  [countable : fine.IsCountablyGenerated]
  le_fine : U ≤ fine
  Θ : AddChar ℚ F
  scalar (t : ℚ) : IsScalar (Θ t)
  body : Set E
  convex : Convex ℚ body
  base : Val E → ℝ
  polytope : IsPolytope base
  nonneg : 0 ≤ base
  volume : ∃ S : Finset E, 0 ∈ S ∧ ↑S ⊆ body ∧ ∀ Q, IsPolytope Q → ↑S ⊆ points Q → ∃ c > 0, ∀ t : ℚ, 0 < t →
    Tendsto (fun M : ℕ => vol Y ((t : ℝ) • Q + (M : ℝ) • base) / M ^ 2) atTop (𝓝 (c * t ^ d))

attribute [instance] Total.field₀ Total.field Total.consts Total.serves Total.group Total.module Total.countable

namespace Total
variable {d : ℕ} (T : Total d)

def pad (Q : Val T.E → ℝ) (M : ℕ) (t : ℚ) (j : T.J) : Set T.F := (T.Θ t * ·) '' T.B.pad ((t : ℝ) • Q + (M : ℝ) • T.base) j

structure Inside (Q : Val T.E → ℝ) : Prop where
  polytope : IsPolytope Q
  nonneg : 0 ≤ Q
  subset : points Q ⊆ T.body

def IsSection (t : ℚ) (s : ℕ → T.F) : Prop := ∃ Q M f, T.Inside Q ∧ Tendsto f late T.fine ∧
  ∀ᶠ i in late, ∃ g : 𝔖, s i ∈ span T.Kᵐᵒᵖ ((g • ·) '' T.pad Q M t (f i) ∪ {T.Θ t})

end Total

variable {K : Type} [OpField K] {d : ℕ}

def Tame {F J : Type} [OpField F] [Consts K F] {U : Ultrafilter J} (X : Tower K F U Unit d) (t : ℚ) (s : UltraPower F late) : Prop :=
  ∃ a, .mk late a = s ∧ X.Terms late (fun _ => t) fun i => {a i}

structure Link (T : Total d) (X : Polarised K Unit d) (𝔾 : Type) [Group 𝔾] [A : X.Acts 𝔾] (N : ℕ) where
  {J : Type}
  {U : Ultrafilter J}
  large : Tower K X.F U Unit d
  above : large.Above X.tower
  v_eq : large.v = X.tower.v
  scalars_eq : large.scalars = X.tower.scalars
  countable (a : Unit → ℚ) : (X.tower.scalars a).Countable
  into : ℕ → T.F →ₒ X.F
  const {k : ℕ} (a : T.K) : 0 < k → into k (emb _ _ a) ∈ range (emb K X.F)
  scalars {k : ℕ} {a : ℚ} {c : X.F} : 0 < k → 0 < a → c ∈ X.tower.scalars (fun _ => k * a) → ∃ ψ ∈ T.body, into k (T.Θ a * T.B.x (a • ψ)) = c
  narrow {t : ℚ} : 0 < t → ∀ᶠ i in late, ∀ a ∈ span Kᵐᵒᵖ (X.tower.pad (fun _ => t) i), ∀ 𝒩 ∈ T.B.narrow, ∀ᶠ k : ℕ in atTop,
    ∃ S ∈ 𝒩, ∃ b ∈ span T.Kᵐᵒᵖ S, into k (T.Θ (t / k) * b) = a
  terms {k : ℕ} {Q : Val T.E → ℝ} (M : ℕ) {t : ℚ} : 0 < k → T.Inside Q → 0 < t → large.Terms T.U (fun _ => k * t) (into k '' T.pad Q M t ·)
  moved {k : ℕ} {t : ℚ} {s : ℕ → T.F} (g : 𝔾) : 0 < k → 0 < t → T.IsSection t s →
    Tame large (k * t) (UltraPower.map late (A.hom g) (UltraPower.map late (into k) (.mk late s)))
  generates {k : ℕ} {w t e : ℚ} {ε : ℝ} {s : ℕ → T.F} : 0 < k → 0 < w → 0 < e → e ≤ t → N * w < w + t → 0 < ε → T.IsSection (w / k) s →
    IsUnit (UltraPower.mk late s) → ∃ g : Fin N → 𝔾, ∀ c ∈ X.tower.scalars fun _ => w + t - e, ∃ (τ : _) (b : Fin N → _), Tame large e τ ∧ 1 - ε ≤ ‖τ‖ ∧
      (∀ i, Tame large t (b i)) ∧ ‖UltraPower.diag late c * τ - ∑ i, UltraPower.map late (A.hom (g i)) (UltraPower.map late (into k) (.mk late s)) * b i‖ ≤ ε

end FormsAsCovers.Blur.Bridge
