import Gln.Reciprocity.FontaineMazur.LinearSystem.Defs

noncomputable section

open Filter Topology MetricLattice ValuedModule

namespace FontaineMazurTheory.System

variable {Λ : DepthSpace} {ι κ : Type} [Fintype ι] [Fintype κ]

structure Bound (M : System Λ) (γ γ' : κ → Λ) (c w : ℝ) (Z : M.Sub κ) : Prop where
  finDeg : M.FinDeg Z
  independent : M.Independent Z
  le : ∀ ⦃ι : Type⦄ [Fintype ι] (δ : ι → Λ) ⦃T' T : M.Sub ι⦄, M.FinDeg T' → M.FinDeg T → T' ≤ T →
    (val T - val T') * c ≤ M.degOn δ γ T' T Z
  eq : ∀ ⦃ι : Type⦄ [Fintype ι] (δ : ι → Λ) ⦃T' T : M.Sub ι⦄, M.FinDeg T' → M.FinDeg T → T' ≤ T →
    M.degOn δ γ' T' T Z = M.degOn δ γ T' T Z + (val T - val T') * w

structure Limit {J : Type 1} (U : Ultrafilter J) (M : J → System Λ) (N : System Λ) where
  lim : ∀ {ι : Type} [Fintype ι], (∀ j, (M j).Sub ι) → N.Sub ι
  tendsto_val : ∀ {ι : Type} [Fintype ι] (A : ∀ j, (M j).Sub ι), Tendsto (fun j => val (A j)) U (𝓝 (val (lim A)))
  lim_mapSup : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : ∀ j, (M j).Sub ι) (t : Matrix κ ι ℚ)
    (B : ∀ j, (M j).Sub κ), lim (fun j => (A j).mapSup t (B j)) = (lim A).mapSup t (lim B)
  mem_hom : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {A : ∀ j, (M j).Sub ι} {t : Matrix κ ι ℚ}
    {B : ∀ j, (M j).Sub κ}, (∀ᶠ j in U, t ∈ (A j).hom (B j)) → t ∈ (lim A).hom (lim B)
  lim_act : ∀ {ι : Type} [Fintype ι] (m) (A : ∀ j, (M j).Sub ι),
    lim (fun j => ((M j).act m).app (A j)) = (N.act m).app (lim A)
  le_deg : ∀ {ι : Type} [Fintype ι] {δ : ι → Λ} {A : ∀ j, (M j).Sub ι} {c},
    (∀ᶠ j in U, (M j).FinDeg (A j) ∧ c ≤ (M j).deg δ (A j)) → N.FinDeg (lim A) ∧ c ≤ N.deg δ (lim A)
  independent : ∀ {κ : Type} [Fintype κ] {Z : ∀ j, (M j).Sub κ},
    (∀ᶠ j in U, (M j).Independent (Z j)) → N.Independent (lim Z)
  bound : ∀ {κ : Type} [Fintype κ] {γ γ' : κ → Λ} {c w} {Z : ∀ j, (M j).Sub κ},
    (∀ᶠ j in U, (M j).Bound γ γ' c w (Z j)) → N.Bound γ γ' c w (lim Z)

structure Piece (M : System Λ) (δ : ι → Λ) (T' T : M.Sub ι) (s : ℝ) (N : System Λ) where
  down : ∀ {κ : Type} [Fintype κ], M.Sub (ι × κ) → N.Sub κ
  down_mono : ∀ {κ : Type} [Fintype κ], Monotone (down (κ := κ))
  val_down : ∀ {κ : Type} [Fintype κ] {V}, M.left κ T' ≤ V → V ≤ M.left κ T →
    (val T - val T') * val (down V) = val V - val (M.left κ T')
  finDeg_down : ∀ {κ : Type} [Fintype κ] {V : M.Sub (ι × κ)}, M.FinDeg V → N.FinDeg (down V)
  deg_down : ∀ {κ : Type} [Fintype κ] (γ : κ → Λ) {V}, M.FinDeg V → M.left κ T' ≤ V → V ≤ M.left κ T →
    (val T - val T') * N.deg γ (down V) =
      M.deg (prodTwist δ γ) V - M.deg (prodTwist δ γ) (M.left κ T') - s * (val V - val (M.left κ T'))
  deg_top : (val T - val T') * N.deg 0 (⊤ : N.Sub Unit) = M.deg δ T - M.deg δ T' - s * (val T - val T')
  mem_hom : ∀ {κ μ : Type} [Fintype κ] [Fintype μ] {A : M.Sub κ} {B : M.Sub μ} {t}, t ∈ A.hom B →
    t ∈ (down (M.between T' T A)).hom (down (M.between T' T B))
  down_act : ∀ {κ : Type} [Fintype κ] (m) (A : M.Sub κ),
    down (M.between T' T ((M.act m).app A)) = (N.act m).app (down (M.between T' T A))
  independent : ∀ {κ : Type} [Fintype κ] {Z : M.Sub κ}, M.Independent Z → N.Independent (down (M.between T' T Z))
  bound : ∀ {κ : Type} [Fintype κ] {γ γ' : κ → Λ} {c w Z}, M.Bound γ γ' c w Z →
    N.Bound γ γ' c w (down (M.between T' T Z))
  down_operations : ∀ {κ μ : Type} [Fintype κ] [Fintype μ] {A : M.Sub κ} {B : M.Sub μ} {t}, M.Independent A →
    M.Independent B → M.Independent (A.mapSup t B) → M.Independent (A.infComap t B) →
    (down (M.between T' T A)).mapSup t (down (M.between T' T B)) = down (M.between T' T (A.mapSup t B)) ∧
    (down (M.between T' T A)).infComap t (down (M.between T' T B)) = down (M.between T' T (A.infComap t B))

end FontaineMazurTheory.System
