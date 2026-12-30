import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.GlobalMinimisers
import Gln.GaussianModel.SteinbergForms.Frames.LeftFractions

noncomputable section

namespace SteinbergForms

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology SteinbergRankThree.Flags Finset

@[simp] theorem excess_top_embedding {K L : Lin} [Tensor K] [Tensor L] (j : SitedFieldEmbedding K L) (A : K.Sub Unit) : exc ⊤ (j A) = exc ⊤ A := by simp [exc]

namespace Functions

variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn]
  {𝓕 : Functions G Φ E Fn} {A B C N Y : Fn.Sub Unit} {U : Set Site} {ψ : Cell G}

namespace Realisation

variable (ρ : 𝓕.Realisation)

theorem image_const : 𝓕.const.range.image ρ.emb = ρ.rational := by ext; simp

theorem swaps : ρ.rational.Swaps ρ.emb.range := ρ.image_const ▸ 𝓕.swaps.image ρ.emb

theorem floor_emb (τ A) : ρ.v.floor τ (ρ.emb A) = ρ.emb ((excess 𝓕.const.range).shade τ A) := by
  rw [ρ.v.floor_eq_of_hull ρ.rational_le fun _ => ρ.rawHull_rational (Class.top _) (ρ.emb.range_self A)]
  obtain ⟨X, -, x⟩ := (excess ρ.rational).mem (A := ρ.emb A) trivial τ
  obtain ⟨Y, -, y⟩ := (excess 𝓕.const.range).mem (A := A) trivial τ
  have a := (excess ρ.rational).max (A := ρ.emb A) trivial (SitedFieldEmbedding.range_self _ Y) τ
  have b := (excess 𝓕.const.range).max (A := A) trivial (SitedFieldEmbedding.range_self _ X) τ
  have c := (excess ρ.rational).le_shade (A := ρ.emb A) (τ := τ) trivial (SitedFieldEmbedding.range_self _ Y)
  have d := (excess 𝓕.const.range).le_shade (A := A) (τ := τ) trivial (SitedFieldEmbedding.range_self _ X)
  replace x : ρ.emb (𝓕.const X) = _ := x
  replace y : 𝓕.const Y = _ := y
  rw [← x] at a c ⊢
  rw [← y] at b d ⊢
  exact (ρ.emb.mono (d (by simpa [excess] using a))).antisymm (c (by simpa [excess] using b))

theorem range_floor {A} : ρ.emb.range A → ∀ τ, ρ.emb.range (ρ.v.floor τ A) := fun ⟨A, _, e⟩ τ => e ▸ ⟨_, trivial, (ρ.floor_emb τ A).symm⟩

end Realisation

variable (𝓕) in
structure Family where
  {I : Type}
  [fintype : Fintype I]
  [nonempty : Nonempty I]
  ρ : I → 𝓕.Realisation
  τ : I → Scaling G

namespace Family

attribute [instance] fintype nonempty

variable (R : 𝓕.Family)

abbrev v (i) := (R.ρ i).v
abbrev emb (i) := (R.ρ i).emb

def Matched : Prop := ∃ σ : G ≃ₜ* G, ∀ i g, (R.ρ i).aut (σ g) = (R.τ i).aut g

def Cells (ψ : Cell G) : Prop := ∀ i, (R.ρ i).S.IsCell ((R.τ i).app ψ)

def weight (ψ : Cell G) {ι : Type} [Finite ι] (Y A : Fn.Sub ι) : ℝ := univ.expect fun i => (R.v i).acts ((R.τ i).app ψ) (R.emb i Y) (R.emb i A)

@[irreducible] def shade (ψ : Cell G) (τ : ℝ) (A : Fn.Sub Unit) : Fn.Sub Unit := flag ⊤ (R.weight ψ · A) ⊤ τ

def HasEquations (t : Width) : Prop := ∀ Ψ : Cell G, (∀ i, ((R.τ i).app Ψ).supp ⊆ (R.ρ i).S.nhd) → ∀ δ > 0, ∀ᶠ ψ in G.plateau t, ∃ Y A,
  ∀ i, (R.v i).IsEquation δ ((R.τ i).app ψ) ((R.τ i).app Ψ) (R.emb i Y) (R.emb i A)

def HasIsolation (t : Width) : Prop := ∀ δ > 0, ∀ᶠ ψ in G.plateau t, ∃ Y A, 0 < exc ⊤ A ∧ R.weight ψ Y A ≤ δ * exc ⊤ A ∧
  ∀ i, ∃ w, ∀ᶠ β in G.thin, (R.v i).Isolates δ w ((R.τ i).app ψ) β (R.emb i Y) (R.emb i A)

def Imitated (ψ : Cell G) (ε : ℝ) (A : Fn.Sub Unit) : Prop := ∀ U : Set Site, U.Countable → On U A → ∃ B, ∃ b ≥ (0 : ℝ),
  ∀ i Y, On U Y → |(R.v i).acts ((R.τ i).app ψ) Y (R.emb i A) - b * exc Y (R.emb i B)| ≤ ε

def HasApproximations (t : Width) : Prop := ∀ A, ∀ ε > 0, ∀ᶠ ψ in G.plateau t, R.Imitated ψ ε A

theorem plateau_cells {t : Width} (p : t.Pos) : ∀ᶠ ψ in G.plateau t, R.Cells ψ :=
  eventually_all.2 fun i => (R.τ i).tendsto_app_plateau.eventually ((R.ρ i).S.plateau_isCell ((R.τ i).scale_pos.mul p))

theorem thin_cells : ∀ᶠ α in G.thin, R.Cells α := eventually_all.2 fun i => (R.τ i).tendsto_app_thin.eventually (R.ρ i).S.thin_isCell

namespace Cells

variable {R} (e : R.Cells ψ)

def cost : Cost 𝓕.const.range ⊤ ⊤ where
  toFun := R.weight ψ
  source := le_top
  kernel := le_top
  le_add {_ _ A B Y Z} _ _ _ _ := by
    rw [weight, weight, ← Fintype.expect_const (ι := R.I) (exc Y Z), ← Fintype.expect_const (ι := R.I) (exc B A), ← expect_add_distrib, ← expect_add_distrib]
    exact expect_le_expect fun i _ => by simpa using (R.v i).acts_le_add (e i) ((R.ρ i).mem A) ((R.ρ i).mem B) (R.emb i Y) (R.emb i Z)
  sup_add_inf _ _ _ _ := by
    simp only [weight, ← expect_add_distrib, Hom.map_sup, Hom.map_inf]
    exact expect_le_expect fun i _ => (R.v i).acts_sup_add_inf (e i) ((R.ρ i).mem _) ((R.ρ i).mem _) ..
  const_left _ y := by simp [weight, fun i A => (R.v i).acts_const_left (e i) ((R.ρ i).mem A) ((R.ρ i).rational_le ((R.ρ i).image_const.le ⟨_, y, rfl⟩) : (R.v i).const (R.emb i _))]
  const_right a _ := by simp [weight, fun i => (R.v i).acts_const_right (e i) ((R.ρ i).rational_le ((R.ρ i).image_const.le ⟨_, a, rfl⟩) : (R.v i).const (R.emb i _))]
  perm_eq {_ _ A _} _ _ g := by simp [weight, fun i => (R.v i).acts_perm (e i) ((R.ρ i).mem A)]
  relImage_le := by
    rintro _ _ _ _ _ A Y ⟨Θ, -, rfl⟩ - -
    exact expect_le_expect fun i _ => by simpa using (R.v i).acts_relImage_le (e i) ((R.ρ i).mem A) ((R.ρ i).const_mem Θ) (R.emb i Y)

theorem shade_eq : R.shade ψ = e.cost.shade := by unfold shade; rfl

include e

theorem weight_perm (g) (Y A : Fn.Sub Unit) : R.weight ψ (perm g Y) (perm g A) = R.weight ψ Y A := e.cost.perm_eq trivial trivial g

theorem weight_mul (n : 𝓕.const.range N) (oY : On U Y) (oA : On U A) (oN : On Uᶜ N) (oC : On Uᶜ C) :
    R.weight ψ (Y ⊓ N) (A ⊔ C) = R.weight ψ Y A * exc N C := by
  obtain ⟨N, -, rfl⟩ := n
  rw [weight, weight, expect_mul, expect_congr rfl fun i _ => ?_]
  simpa using (R.v i).acts_mul (e i) ((R.ρ i).mem A) ((R.ρ i).const_mem N) ((R.ρ i).mem C) ((R.emb i).on oY) ((R.emb i).on oA) ((R.emb i).on oN) ((R.emb i).on oC)

theorem on_shade (o : On U A) (τ) : On U (R.shade ψ τ A) := e.shade_eq ▸ e.cost.on trivial o τ

theorem shade_mono (l : A ≤ B) (τ) : R.shade ψ τ A ≤ R.shade ψ τ B := e.shade_eq ▸ e.cost.shade_mono trivial trivial l le_rfl

theorem monotone_shade (A) : Monotone (R.shade ψ · A) := e.shade_eq ▸ e.cost.monotone trivial

theorem integral_excess_top_shade (A) : ∫ τ in 0..1, exc ⊤ (R.shade ψ τ A) = exc ⊤ A := e.shade_eq ▸ e.cost.integral_excess_top_weightShade trivial

theorem integral_excess_shade_le (Y A) : ∫ τ in 0..1, exc Y (R.shade ψ τ A) ≤ R.weight ψ Y A := e.shade_eq ▸ e.cost.integral_excess_le trivial trivial

theorem integral_excess_shade_shade_le (A B) : ∫ τ in 0..1, exc (R.shade ψ τ A) (R.shade ψ τ B) ≤ exc A B := e.shade_eq ▸ e.cost.integral_excess_weightShade_le trivial trivial

theorem isShade (A i) : (R.v i).IsShade (R.emb i).range ((R.τ i).app ψ) (1 / Fintype.card R.I) (R.emb i A) fun τ => R.emb i (R.shade ψ τ A) where
  mem _ := SitedFieldEmbedding.range_self ..
  on o τ := (R.emb i).on (e.on_shade (by simpa using o) τ)
  mono _ _ l := (R.emb i).mono (e.monotone_shade A l)
  integral := by simpa using e.integral_excess_top_shade A
  stable := by
    rintro τ _ - ⟨Y, -, rfl⟩
    have h : R.weight ψ (R.shade ψ τ A ⊔ Y) A - R.weight ψ Y A ≤ τ * exc (R.shade ψ τ A) Y :=
      e.shade_eq ▸ (e.cost.isWeight trivial).sub_le_mul_excess trivial ⊤ τ
    refine le_trans ?_ (h.trans (by simp))
    rw [weight, weight, ← expect_sub_distrib, Fintype.expect_eq_sum_div_card, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (le_trans' (single_le_sum (fun i _ => sub_nonneg.2
      ((R.v i).acts_mono (e i) ((R.ρ i).mem _) ((R.ρ i).mem _) ((R.emb i).mono le_sup_right) le_rfl)) (mem_univ i)) (by simp)) (by simp)

theorem integral_excess_emb_le_mul_excess_top {i Y'} (oY : On U Y) (oY' : On U Y') (oA : On U A) (oC : On Uᶜ C) :
    ∫ τ in 0..1, exc Y' (R.emb i (R.shade ψ τ (A ⊔ C))) ≤ (R.weight ψ Y A + exc Y' (R.emb i Y)) * exc ⊤ C := by
  have k := integrable (monotone_const (c := Y)) (e.monotone_shade (A ⊔ C)) 0 1
  have j := (integrable (monotone_const (c := ⊤)) (e.isShade C i).mono 0 1).const_mul (exc Y' (R.emb i Y))
  refine (intervalIntegral.integral_mono zero_le_one (integrable monotone_const (e.isShade _ i).mono 0 1) (k.add j) fun τ => ?_).trans ?_
  · have l := (R.emb i).mono (e.shade_mono (le_sup_right (a := A) (b := C)) τ)
    dsimp only
    rw [← (R.emb i).excess_hom_eq Y, ← excess_inf_sup_of_on_compl₂ oY' ((R.emb i).on oY) (Class.top _) ((R.emb i).on (e.on_shade oC τ)), inf_top_eq]
    generalize R.emb i (R.shade ψ τ (A ⊔ C)) = Z at l
    grw [← excess_mono₃ le_rfl (sup_le_sup_left l (R.emb i Y))]
    simp only [exc]; linarith [rk_mono (sup_le_sup_left (le_sup_right (a := R.emb i Y) (b := Z)) Y')]
  · grw [intervalIntegral.integral_add k j, intervalIntegral.integral_const_mul, (e.isShade C i).integral, e.integral_excess_shade_le, add_mul,
      ← e.weight_mul (Class.top _) oY oA (Class.top _) oC, inf_top_eq, excess_top_embedding]

end Cells

end Family

end Functions

end SteinbergForms
