import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.MonogenicCotangent
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.IwahoriMatrices
import Gln.Reciprocity.RegularWeight.ModuliSpaces.IwahoriModel.LieFrames
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.PointsBaseChange
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
namespace FrameDeterminantsIsogenyFactors
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w}

structure ThRest (M : Model T E₀ K ψ) (ν : Over k w → Qb → ℝ) (val : Over k w → T.Pt → TorsionPointQuotient k w N → ℝ) {A : Type}
    (U : A → M.X.Opens) (g : ∀ a b, Γ(M.X, U a ⊓ U b)ˣ) : Type 1 where
  frame : T.Pt → A → Qb
  isog : T.Pt → UnitarySimilitudeGroupType B C → Qb
  eps : Over k w → T.Pt → ℝ
  frame_ne : ∀ p a, ⊤ ≤ ((T.pt K p).1 ≫ M.j) ⁻¹ᵁ U a → frame p a ≠ 0
  frame_K : ∀ p a, ∀ x ∈ K, frame (T.act p x) a = frame p a
  frame_chg : ∀ p a b h, frame p b * evQ ((T.pt K p).1 ≫ M.j) h (g a b : Γ(M.X, U a ⊓ U b)) = frame p a
  frame_val : ∀ v p a, ⊤ ≤ (M.red v p).1 ⁻¹ᵁ U a → ν v (frame p a) = eps v p
  isog_ne : ∀ p δ, isog p δ ≠ 0
  isog_mul : ∀ p δ δ', isog p (δ * δ') = isog p δ * isog (T.act p δ) δ'
  isog_K : ∀ p x, x ∈ K → isog p x = 1
  isog_val : ∀ v p δ, IsIntegralLocalMatrix₂ (cw ψ δ⁻¹) → ν v (isog p δ) = N * ∑ᶠ x ∈ kerS ψ δ, val v p x + eps v (T.act p δ) - eps v p
  isog_pi : ∀ v p δ (c : Ew k w) (n : ℤ), 0 ≤ n → cw ψ δ⁻¹ = c • (1 : Matrix (Fin N) (Fin N) (Ew k w)) →
    Valued.v c = WithZero.exp (-n) → ν v (isog p δ) = N * n + eps v (T.act p δ) - eps v p
  reg : ∀ δ K' (s : T.sm K') (s₀ : T.sm K) h₁ h₂ a a', ∃ Θ : Γ(T.S K', (T.t 1 K' K s s₀ h₁ ≫ M.j) ⁻¹ᵁ U a ⊓
    (T.t δ K' K s s₀ h₂ ≫ M.j) ⁻¹ᵁ U a'), ∀ p h, evQ (T.pt K' p).1 h Θ = isog p δ * frame p a / frame (T.act p δ) a'

variable {M : Model T E₀ K ψ} {ν : Over k w → Qb → ℝ} {val : Over k w → T.Pt → TorsionPointQuotient k w N → ℝ}

def ThRest.toThDat {A : Type} {U : A → M.X.Opens} {g : ∀ a b, Γ(M.X, U a ⊓ U b)ˣ} (R : ThRest M ν val U g)
    (aff : ∀ a, IsAffineOpen (U a)) (cov : ∀ x, ∃ a, x ∈ U a) : ThDat M ν val where
  A := A
  U := U
  aff := aff
  cov := cov
  g := g
  frame := R.frame
  isog := R.isog
  eps := R.eps
  frame_ne := R.frame_ne
  frame_K := R.frame_K
  frame_chg := R.frame_chg
  frame_val := R.frame_val
  isog_ne := R.isog_ne
  isog_mul := R.isog_mul
  isog_K := R.isog_K
  isog_val := R.isog_val
  isog_pi := R.isog_pi
  reg := R.reg

end FrameDeterminantsIsogenyFactors
namespace FrameDeterminantsIsogenyFactors
variable {X Y : SmallScheme₃} (e : X ≅ Y) (ω : UnitaryShimuraModels.Coc Y)

def trU (a : ω.I) : X.Opens := e.hom ⁻¹ᵁ ω.U a

theorem transportedChart_inf_le (a b : ω.I) : trU e ω a ⊓ trU e ω b ≤ e.hom ⁻¹ᵁ (ω.U a ⊓ ω.U b) :=
  le_of_eq (Scheme.Hom.preimage_inf e.hom).symm

def trG (a b : ω.I) : Γ(X, trU e ω a ⊓ trU e ω b)ˣ := Units.map (e.hom.appLE _ _ (transportedChart_inf_le e ω a b)).hom (ω.c a b)

theorem isAffineOpen_transportedChart (a : ω.I) : IsAffineOpen (trU e ω a) := (ω.aff a).preimage e.hom

theorem exists_mem_transportedChart (x : X) : ∃ a, x ∈ trU e ω a := by
  have hx : e.hom.base x ∈ (⨆ a, ω.U a) := by rw [ω.cov]; trivial
  obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
  exact ⟨a, ha⟩
end FrameDeterminantsIsogenyFactors
end IwahoriModel.IwahoriLevelModel₂

namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
namespace FrameDeterminantsIsogenyFactors

theorem appLE_top_top {X Y : SmallScheme₃} (f : X ⟶ Y) (e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤) : f.appLE ⊤ ⊤ e = f.appTop := by
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  rfl

theorem evalAtPoint_spec_map_comp {A : Type} [CommRing A] (φ : A →+* Qb) {Y : SmallScheme₃} (y : Sp A ⟶ Y) {U : Y.Opens}
    (h : ⊤ ≤ (spectrumMap₂ φ ≫ y) ⁻¹ᵁ U) (h' : ⊤ ≤ y ⁻¹ᵁ U) (s : Γ(Y, U)) :
    evQ (spectrumMap₂ φ ≫ y) h s = φ ((Scheme.ΓSpecIso (.of A)).hom (y.appLE U ⊤ h' s)) := by
  unfold evQ
  rw [← Scheme.Hom.appLE_comp_appLE (spectrumMap₂ φ) y U ⊤ ⊤ h' (by simp)]
  have e1 := appLE_top_top (spectrumMap₂ φ) (by simp)
  have := congrArg (fun q => q.hom (y.appLE U ⊤ h' s)) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ))
  rw [← e1] at this
  simpa using this

variable {k : Fld} [NumberField k] {w : Pl k}

theorem nu_toQ_unit {ν : Over k w → Qb → ℝ} (hν : NuAx ν) (v : Over k w) (a : ClosureValuationRing v.P) (ha : IsUnit a) :
    ν v (ClosureValuationRing.toQ v.P a) = 0 := by
  obtain ⟨b, hb⟩ := ha.exists_right_inv
  have hab : ClosureValuationRing.toQ v.P a * ClosureValuationRing.toQ v.P b = 1 := by rw [← map_mul, hb, map_one]
  have hA : ClosureValuationRing.toQ v.P a ≠ 0 := left_ne_zero_of_mul_eq_one hab
  have hB : ClosureValuationRing.toQ v.P b ≠ 0 := right_ne_zero_of_mul_eq_one hab
  have h1 : ν v 1 = 0 := by
    have := hν.mul v 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at this
    linarith
  have hm := hν.mul v _ _ hA hB
  rw [hab, h1] at hm
  have pa := (hν.int v _ hA).2 ⟨a, rfl⟩
  have pb := (hν.int v _ hB).2 ⟨b, rfl⟩
  linarith

theorem valuation_evalAtPoint_unit_of_extends {ν : Over k w → Qb → ℝ} (hν : NuAx ν) (v : Over k w) {Y : SmallScheme₃} (y : Sp (ClosureValuationRing v.P) ⟶ Y)
    {U : Y.Opens} (h' : ⊤ ≤ y ⁻¹ᵁ U) (x : Sp Qb ⟶ Y) (hxy : spectrumMap₂ (ClosureValuationRing.toQ v.P) ≫ y = x) (h : ⊤ ≤ x ⁻¹ᵁ U)
    (u : Γ(Y, U)ˣ) : ν v (evQ x h (u : Γ(Y, U))) = 0 := by
  subst hxy
  rw [evalAtPoint_spec_map_comp _ y h h']
  exact nu_toQ_unit hν v _ ((u.isUnit.map (y.appLE U ⊤ h').hom).map (Scheme.ΓSpecIso (.of (ClosureValuationRing v.P))).hom.hom)

variable {E₀ : Fld} [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {ψ : Spl B N w}

theorem valuation_evalAtPoint_unit_of_red_mem {M : Model T E₀ K ψ} {ν : Over k w → Qb → ℝ} (hν : NuAx ν) (v : Over k w) (p : T.Pt)
    (U : M.X.Opens) (hr : ⊤ ≤ (M.red v p).1 ⁻¹ᵁ U) (h : ⊤ ≤ ((T.pt K p).1 ≫ M.j) ⁻¹ᵁ U) (u : Γ(M.X, U)ˣ) :
    ν v (evQ ((T.pt K p).1 ≫ M.j) h (u : Γ(M.X, U))) = 0 := by
  have hx : ((T.pt K p).1 ≫ M.j) ≫ M.f = spectrumMap₂ (LocalizedIntegers.toQ w) := by
    rw [Category.assoc, M.pb.w, ← Category.assoc, (T.pt K p).2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  obtain ⟨y, hy₁, hy₂⟩ := M.red_spec v p ⟨_, hx⟩ rfl
  exact valuation_evalAtPoint_unit_of_extends hν v y.1 (top_le_of_res y.1 U (by rw [hy₂]; exact hr)) _ hy₁ h u

variable {M : Model T E₀ K ψ} {ν : Over k w → Qb → ℝ} {val : Over k w → T.Pt → TorsionPointQuotient k w N → ℝ}

theorem red_chart {A : Type} {U : A → M.X.Opens} (cov : ∀ x, ∃ a, x ∈ U a) (v : Over k w) (p : T.Pt) :
    ∃ a, ⊤ ≤ (M.red v p).1 ⁻¹ᵁ U a := by
  obtain ⟨a, ha⟩ := cov ((M.red v p).1 (IsLocalRing.closedPoint (primeResidueField v.P)))
  exact ⟨a, (IsLocalRing.closed_point_mem_iff.mp ha).ge⟩

structure ThRestN (M : Model T E₀ K ψ) (ν : Over k w → Qb → ℝ) (val : Over k w → T.Pt → TorsionPointQuotient k w N → ℝ) {A : Type}
    (U : A → M.X.Opens) (g : ∀ a b, Γ(M.X, U a ⊓ U b)ˣ) : Type 1 where
  frame : T.Pt → A → Qb
  isog : T.Pt → UnitarySimilitudeGroupType B C → Qb
  frame_ne : ∀ p a, ⊤ ≤ ((T.pt K p).1 ≫ M.j) ⁻¹ᵁ U a → frame p a ≠ 0
  frame_K : ∀ p a, ∀ x ∈ K, frame (T.act p x) a = frame p a
  frame_chg : ∀ p a b h, frame p b * evQ ((T.pt K p).1 ≫ M.j) h (g a b : Γ(M.X, U a ⊓ U b)) = frame p a
  isog_ne : ∀ p δ, isog p δ ≠ 0
  isog_mul : ∀ p δ δ', isog p (δ * δ') = isog p δ * isog (T.act p δ) δ'
  isog_K : ∀ p x, x ∈ K → isog p x = 1
  isog_val : ∀ v p δ a a', IsIntegralLocalMatrix₂ (cw ψ δ⁻¹) → ⊤ ≤ (M.red v p).1 ⁻¹ᵁ U a → ⊤ ≤ (M.red v (T.act p δ)).1 ⁻¹ᵁ U a' →
    ν v (isog p δ) = N * ∑ᶠ x ∈ kerS ψ δ, val v p x + ν v (frame (T.act p δ) a') - ν v (frame p a)
  isog_pi : ∀ v p δ a a' (c : Ew k w) (n : ℤ), 0 ≤ n → cw ψ δ⁻¹ = c • (1 : Matrix (Fin N) (Fin N) (Ew k w)) →
    Valued.v c = WithZero.exp (-n) → ⊤ ≤ (M.red v p).1 ⁻¹ᵁ U a → ⊤ ≤ (M.red v (T.act p δ)).1 ⁻¹ᵁ U a' →
    ν v (isog p δ) = N * n + ν v (frame (T.act p δ) a') - ν v (frame p a)
  reg : ∀ δ K' (s : T.sm K') (s₀ : T.sm K) h₁ h₂ a a', ∃ Θ : Γ(T.S K', (T.t 1 K' K s s₀ h₁ ≫ M.j) ⁻¹ᵁ U a ⊓
    (T.t δ K' K s s₀ h₂ ≫ M.j) ⁻¹ᵁ U a'), ∀ p h, evQ (T.pt K' p).1 h Θ = isog p δ * frame p a / frame (T.act p δ) a'

theorem top_le_inf {X Y : SmallScheme₃} (x : X ⟶ Y) {U V : Y.Opens} (hU : ⊤ ≤ x ⁻¹ᵁ U) (hV : ⊤ ≤ x ⁻¹ᵁ V) :
    ⊤ ≤ x ⁻¹ᵁ (U ⊓ V) := by
  rw [Scheme.Hom.preimage_inf]; exact le_inf hU hV

def ThRestN.toThRest {A : Type} {U : A → M.X.Opens} {g : ∀ a b, Γ(M.X, U a ⊓ U b)ˣ} (R : ThRestN M ν val U g)
    (hν : NuAx ν) (cov : ∀ x, ∃ a, x ∈ U a) : ThRest M ν val U g where
  frame := R.frame
  isog := R.isog
  eps v p := ν v (R.frame p (red_chart cov v p).choose)
  frame_ne := R.frame_ne
  frame_K := R.frame_K
  frame_chg := R.frame_chg
  frame_val v p a ha := by
    have hb := (red_chart cov v p).choose_spec
    set b := (red_chart cov v p).choose
    have hr := top_le_inf _ ha hb
    have hx := gen_top v p _ hr
    rw [← R.frame_chg p a b hx, hν.mul v _ _ (R.frame_ne p b (gen_top v p _ hb)) (FrameDeterminantsIsogenyFactors.evalAtPoint_unit_ne_zero _ hx (g a b)),
      valuation_evalAtPoint_unit_of_red_mem hν v p _ hr hx (g a b), add_zero]
  isog_ne := R.isog_ne
  isog_mul := R.isog_mul
  isog_K := R.isog_K
  isog_val v p δ hi := R.isog_val v p δ _ _ hi (red_chart cov v p).choose_spec (red_chart cov v _).choose_spec
  isog_pi v p δ c n hn hc hv := R.isog_pi v p δ _ _ c n hn hc hv (red_chart cov v p).choose_spec
    (red_chart cov v _).choose_spec
  reg := R.reg
end FrameDeterminantsIsogenyFactors
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
namespace FrameDeterminantsIsogenyFactors

theorem evalAtPoint_map_mul {Y : SmallScheme₃} (x : Sp Qb ⟶ Y) {U : Y.Opens} (h : ⊤ ≤ x ⁻¹ᵁ U) (s t : Γ(Y, U)) :
    evQ x h (s * t) = evQ x h s * evQ x h t := by
  unfold evQ; simp only [map_mul]

theorem evalAtPoint_map_homOfLE {Y : SmallScheme₃} (x : Sp Qb ⟶ Y) {U V : Y.Opens} {hVU : V ≤ U} (h : ⊤ ≤ x ⁻¹ᵁ V) (h' : ⊤ ≤ x ⁻¹ᵁ U)
    (s : Γ(Y, U)) : evQ x h (Y.presheaf.map (homOfLE hVU).op s) = evQ x h' s :=
  congrArg (fun q => (Scheme.ΓSpecIso (.of Qb)).hom (q.hom s)) (Scheme.Hom.map_appLE x h (homOfLE hVU).op)

theorem top_le_left {X Y : SmallScheme₃} (x : X ⟶ Y) {U V : Y.Opens} (h : ⊤ ≤ x ⁻¹ᵁ (U ⊓ V)) : ⊤ ≤ x ⁻¹ᵁ U :=
  h.trans (Scheme.Hom.preimage_mono x inf_le_left)

theorem top_le_right {X Y : SmallScheme₃} (x : X ⟶ Y) {U V : Y.Opens} (h : ⊤ ≤ x ⁻¹ᵁ (U ⊓ V)) : ⊤ ≤ x ⁻¹ᵁ V :=
  h.trans (Scheme.Hom.preimage_mono x inf_le_right)

theorem evalAtPoint_cocycle_mul {Y : SmallScheme₃} (ω : UnitaryShimuraModels.Coc Y) (y : Sp Qb ⟶ Y) (a b l : ω.I) (h1 : ⊤ ≤ y ⁻¹ᵁ (ω.U a ⊓ ω.U b))
    (h2 : ⊤ ≤ y ⁻¹ᵁ (ω.U b ⊓ ω.U l)) (h3 : ⊤ ≤ y ⁻¹ᵁ (ω.U a ⊓ ω.U l)) :
    evQ y h1 (ω.c a b : Γ(Y, ω.U a ⊓ ω.U b)) * evQ y h2 (ω.c b l : Γ(Y, ω.U b ⊓ ω.U l)) =
      evQ y h3 (ω.c a l : Γ(Y, ω.U a ⊓ ω.U l)) := by
  have h0 : ⊤ ≤ y ⁻¹ᵁ ((ω.U a ⊓ ω.U b) ⊓ ω.U l) := top_le_inf y h1 (top_le_right y h2)
  have := congrArg (evQ y h0) (ω.coc a b l)
  rwa [evalAtPoint_map_mul, evalAtPoint_map_homOfLE y h0 h1, evalAtPoint_map_homOfLE y h0 h2, evalAtPoint_map_homOfLE y h0 h3] at this

variable {X Y : SmallScheme₃} (e : X ≅ Y) (ω : UnitaryShimuraModels.Coc Y)

theorem top_le_preimage_of_transportedChart {x : Sp Qb ⟶ X} {a b : ω.I} (h : ⊤ ≤ x ⁻¹ᵁ (trU e ω a ⊓ trU e ω b)) :
    ⊤ ≤ (x ≫ e.hom) ⁻¹ᵁ (ω.U a ⊓ ω.U b) :=
  h.trans (Scheme.Hom.preimage_mono x (transportedChart_inf_le e ω a b))

theorem evalAtPoint_transportedCocycle (x : Sp Qb ⟶ X) (a b : ω.I) (h : ⊤ ≤ x ⁻¹ᵁ (trU e ω a ⊓ trU e ω b)) :
    evQ x h (trG e ω a b : Γ(X, trU e ω a ⊓ trU e ω b)) =
      evQ (x ≫ e.hom) (top_le_preimage_of_transportedChart e ω h) (ω.c a b : Γ(Y, ω.U a ⊓ ω.U b)) := by
  unfold evQ trG
  rw [← Scheme.Hom.appLE_comp_appLE x e.hom _ _ ⊤ (transportedChart_inf_le e ω a b) h]
  rfl

theorem trG_cocycle_evQ (x : Sp Qb ⟶ X) (a b l : ω.I) (h1 : ⊤ ≤ x ⁻¹ᵁ (trU e ω a ⊓ trU e ω b))
    (h2 : ⊤ ≤ x ⁻¹ᵁ (trU e ω b ⊓ trU e ω l)) (h3 : ⊤ ≤ x ⁻¹ᵁ (trU e ω a ⊓ trU e ω l)) :
    evQ x h1 (trG e ω a b : Γ(X, trU e ω a ⊓ trU e ω b)) * evQ x h2 (trG e ω b l : Γ(X, trU e ω b ⊓ trU e ω l)) =
      evQ x h3 (trG e ω a l : Γ(X, trU e ω a ⊓ trU e ω l)) := by
  rw [evalAtPoint_transportedCocycle, evalAtPoint_transportedCocycle, evalAtPoint_transportedCocycle]
  exact evalAtPoint_cocycle_mul ω _ a b l _ _ _
end FrameDeterminantsIsogenyFactors
end IwahoriModel.IwahoriLevelModel₂

namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
namespace FrameDeterminantsIsogenyFactors

section
variable {X : SmallScheme₃} {A : Type} {U : A → X.Opens} (g : ∀ a b, Γ(X, U a ⊓ U b)ˣ) (a0 : (Sp Qb ⟶ X) → A)
  (ha0 : ∀ x, ⊤ ≤ x ⁻¹ᵁ U (a0 x))

def frFam (x : Sp Qb ⟶ X) (a : A) : Qb :=
  if h : ⊤ ≤ x ⁻¹ᵁ U a then evQ x (top_le_inf x h (ha0 x)) (g a (a0 x) : Γ(X, U a ⊓ U (a0 x))) else 1

theorem frFam_ne (x : Sp Qb ⟶ X) (a : A) (h : ⊤ ≤ x ⁻¹ᵁ U a) : frFam g a0 ha0 x a ≠ 0 := by
  rw [frFam, dif_pos h]; exact evalAtPoint_unit_ne_zero _ _ _

theorem frFam_chg (hcoc : ∀ (x : Sp Qb ⟶ X) a b l (h1 : ⊤ ≤ x ⁻¹ᵁ (U a ⊓ U b)) (h2 : ⊤ ≤ x ⁻¹ᵁ (U b ⊓ U l))
      (h3 : ⊤ ≤ x ⁻¹ᵁ (U a ⊓ U l)), evQ x h1 (g a b : Γ(X, U a ⊓ U b)) * evQ x h2 (g b l : Γ(X, U b ⊓ U l)) =
        evQ x h3 (g a l : Γ(X, U a ⊓ U l)))
    (x : Sp Qb ⟶ X) (a b : A) (h : ⊤ ≤ x ⁻¹ᵁ (U a ⊓ U b)) :
    frFam g a0 ha0 x b * evQ x h (g a b : Γ(X, U a ⊓ U b)) = frFam g a0 ha0 x a := by
  rw [frFam, dif_pos (top_le_right x h), frFam, dif_pos (top_le_left x h), mul_comm]
  exact hcoc x a b (a0 x) h _ _
end

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w}

structure ThIsog (M : Model T E₀ K ψ) (ν : Over k w → Qb → ℝ) (val : Over k w → T.Pt → TorsionPointQuotient k w N → ℝ) {A : Type}
    (U : A → M.X.Opens) (frame : T.Pt → A → Qb) : Type 1 where
  isog : T.Pt → UnitarySimilitudeGroupType B C → Qb
  isog_ne : ∀ p δ, isog p δ ≠ 0
  isog_mul : ∀ p δ δ', isog p (δ * δ') = isog p δ * isog (T.act p δ) δ'
  isog_K : ∀ p x, x ∈ K → isog p x = 1
  isog_val : ∀ v p δ a a', IsIntegralLocalMatrix₂ (cw ψ δ⁻¹) → ⊤ ≤ (M.red v p).1 ⁻¹ᵁ U a → ⊤ ≤ (M.red v (T.act p δ)).1 ⁻¹ᵁ U a' →
    ν v (isog p δ) = N * ∑ᶠ x ∈ kerS ψ δ, val v p x + ν v (frame (T.act p δ) a') - ν v (frame p a)
  isog_pi : ∀ v p δ a a' (c : Ew k w) (n : ℤ), 0 ≤ n → cw ψ δ⁻¹ = c • (1 : Matrix (Fin N) (Fin N) (Ew k w)) →
    Valued.v c = WithZero.exp (-n) → ⊤ ≤ (M.red v p).1 ⁻¹ᵁ U a → ⊤ ≤ (M.red v (T.act p δ)).1 ⁻¹ᵁ U a' →
    ν v (isog p δ) = N * n + ν v (frame (T.act p δ) a') - ν v (frame p a)
  reg : ∀ δ K' (s : T.sm K') (s₀ : T.sm K) h₁ h₂ a a', ∃ Θ : Γ(T.S K', (T.t 1 K' K s s₀ h₁ ≫ M.j) ⁻¹ᵁ U a ⊓
    (T.t δ K' K s s₀ h₂ ≫ M.j) ⁻¹ᵁ U a'), ∀ p h, evQ (T.pt K' p).1 h Θ = isog p δ * frame p a / frame (T.act p δ) a'

variable {M : Model T E₀ K ψ} {ν : Over k w → Qb → ℝ} {val : Over k w → T.Pt → TorsionPointQuotient k w N → ℝ}

def ThIsog.toThRestN {A : Type} {U : A → M.X.Opens} {g : ∀ a b, Γ(M.X, U a ⊓ U b)ˣ} (a0 : (Sp Qb ⟶ M.X) → A)
    (ha0 : ∀ x, ⊤ ≤ x ⁻¹ᵁ U (a0 x)) (hK : T.sm K)
    (hcoc : ∀ (x : Sp Qb ⟶ M.X) a b l (h1 : ⊤ ≤ x ⁻¹ᵁ (U a ⊓ U b)) (h2 : ⊤ ≤ x ⁻¹ᵁ (U b ⊓ U l))
      (h3 : ⊤ ≤ x ⁻¹ᵁ (U a ⊓ U l)), evQ x h1 (g a b : Γ(M.X, U a ⊓ U b)) * evQ x h2 (g b l : Γ(M.X, U b ⊓ U l)) =
        evQ x h3 (g a l : Γ(M.X, U a ⊓ U l)))
    (R : ThIsog M ν val U (fun p a => frFam g a0 ha0 ((T.pt K p).1 ≫ M.j) a)) : ThRestN M ν val U g where
  frame p a := frFam g a0 ha0 ((T.pt K p).1 ≫ M.j) a
  isog := R.isog
  frame_ne p a h := frFam_ne g a0 ha0 _ a h
  frame_K p a x hx := by
    rw [← (T.pt_eq K p (T.act p x) hK).2 ⟨x, hx, rfl⟩]
  frame_chg p a b h := frFam_chg g a0 ha0 hcoc _ a b h
  isog_ne := R.isog_ne
  isog_mul := R.isog_mul
  isog_K := R.isog_K
  isog_val := R.isog_val
  isog_pi := R.isog_pi
  reg := R.reg

theorem chart_ex {X : SmallScheme₃} {A : Type} {U : A → X.Opens} (cov : ∀ x, ∃ a, x ∈ U a) (x : Sp Qb ⟶ X) :
    ∃ a, ⊤ ≤ x ⁻¹ᵁ U a := by
  obtain ⟨a, ha⟩ := cov (x (IsLocalRing.closedPoint Qb))
  exact ⟨a, (IsLocalRing.closed_point_mem_iff.mp ha).ge⟩
end FrameDeterminantsIsogenyFactors
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PointsWithModels Crystallinity Crystallinity.ShimuraVarietyDatum

def FamThD : Prop := AllFam fun c T L w l ψ i hi S hp X H hN M =>
  ∀ ν : Over c.k w → Qb → ℝ, NuAx ν → ValAx M (torsionPointValuation L hi S hp X H hN ν) →
    Nonempty (FrameDeterminantsIsogenyFactors.ThDat M ν (torsionPointValuation L hi S hp X H hN ν))

theorem familyFrameDeterminants_of (h : FamThD) : FamilyFrameDeterminants := by
  intro c T L w l ψ i hi S hp X H hN M hl hs hpr hf ν hν hv
  exact ⟨((h c T L w l ψ i hi S hp X H hN M hl hs hpr hf ν hν hv).some.toXTh0 hν).toFrameDeterminantData hν⟩
def FamThG : Prop := AllFam fun c T L w l ψ i hi S hp X H hN M =>
  ∀ e : M.X ≅ S.X, M.f = e.hom ≫ S.f →
    (∀ (p : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k)) (u : UnitaryShimuraModels.NaiveModuliObject₂ i Qb), UnitaryShimuraModels.IsImageAtLevel₂ i p u →
      (T.pt (c.b.K i) (L.cls p)).1 ≫ M.j ≫ e.hom ≫ S.c = S.pt (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) u) →
    (∀ v p, (M.red v p).1 ≫ e.hom = (Cx.red (X v) hi S hp L H hN p).1) →
    ∀ ω : UnitaryShimuraModels.Coc S.X, Nonempty (UnitaryShimuraModels.HodgeBundleData S ω) →
    ∀ (a0 : (UnitarySimilitudeShimura.Sp Qb ⟶ M.X) → ω.I) (ha0 : ∀ x, ⊤ ≤ x ⁻¹ᵁ FrameDeterminantsIsogenyFactors.trU e ω (a0 x)) (ν : Over c.k w → Qb → ℝ), NuAx ν →
    ValAx M (torsionPointValuation L hi S hp X H hN ν) →
    Nonempty (FrameDeterminantsIsogenyFactors.ThIsog M ν (torsionPointValuation L hi S hp X H hN ν) (FrameDeterminantsIsogenyFactors.trU e ω)
      (fun p a => FrameDeterminantsIsogenyFactors.frFam (FrameDeterminantsIsogenyFactors.trG e ω) a0 ha0 ((T.pt (c.b.K i) p).1 ≫ M.j) a))

theorem famThD_of (om : UnitaryShimuraModels.HodgeBundleExists₂) (h : FamThG) : FamThD := by
  intro c T L w l ψ i hi S hp X H hN M hl hs hpr hf ν hν hv
  obtain ⟨e, h1, h2, h3⟩ := hf.iso
  obtain ⟨ω, hω⟩ := om c.k c.D i (LocalizedIntegers w) (sW w) S (UnitaryShimuraModels.GenericFibreUniqueness.injective_toLocalRing w) (UnitaryShimuraModels.ModelsAtPlaces.admissible_of_good c l hi)
  choose a0 ha0 using FrameDeterminantsIsogenyFactors.chart_ex (FrameDeterminantsIsogenyFactors.exists_mem_transportedChart e ω)
  obtain ⟨R⟩ := h c T L w l ψ i hi S hp X H hN M hl hs hpr hf e h1 h2 h3 ω hω a0 ha0 ν hν hv
  exact ⟨((R.toThRestN a0 ha0 (UnitaryShimuraModels.ModelsAtPlaces.sm_level_of_shimuraTowerIdentification c L i) (FrameDeterminantsIsogenyFactors.trG_cocycle_evQ e ω)).toThRest hν
    (FrameDeterminantsIsogenyFactors.exists_mem_transportedChart e ω)).toThDat (FrameDeterminantsIsogenyFactors.isAffineOpen_transportedChart e ω) (FrameDeterminantsIsogenyFactors.exists_mem_transportedChart e ω)⟩

theorem familyFrameDeterminants_of_G (om : UnitaryShimuraModels.HodgeBundleExists₂) (h : FamThG) : FamilyFrameDeterminants := familyFrameDeterminants_of (famThD_of om h)
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura UnitaryShimuraModels
namespace FrameDeterminantsIsogenyFactors

variable {c : UnitaryAlgebraSetting} {T : UnitarySimilitudeShimura.Tower c.C c.I}

theorem lift_rel (L : ShimuraTowerIdentification₂ c T) (q : InfiniteLevelPoint₂ c.D (sQ c.k)) (δ : UnitarySimilitudeShimura.UnitarySimilitudeGroupType c.B c.C) :
    ∃ q' : InfiniteLevelPoint₂ c.D (sQ c.k), L.cls q' = T.act (L.cls q) δ ∧ Rel (c.b.eG.symm δ) q q' := by
  obtain ⟨q', h⟩ := L.surj (T.act (L.cls q) δ)
  exact ⟨q', h, (L.rel q q' _).1 (by rw [h, MulEquiv.apply_symm_apply])⟩

theorem rel_inv (L : ShimuraTowerIdentification₂ c T) {q q' : InfiniteLevelPoint₂ c.D (sQ c.k)} {δ : c.D.G} (h : Rel δ q q') : Rel δ⁻¹ q' q := by
  have h1 := (L.rel q q' δ).2 h
  refine (L.rel q' q δ⁻¹).1 ?_
  rw [h1, ← T.act_mul, map_inv, mul_inv_cancel, T.act_one]

theorem rel_mul (L : ShimuraTowerIdentification₂ c T) {q q' q'' : InfiniteLevelPoint₂ c.D (sQ c.k)} {δ δ' : c.D.G} (h : Rel δ q q') (h' : Rel δ' q' q'') :
    Rel (δ * δ') q q'' := by
  refine (L.rel q q'' _).1 ?_
  rw [(L.rel q' q'' δ').2 h', (L.rel q q' δ).2 h, ← T.act_mul, map_mul]

theorem rel_cls (L : ShimuraTowerIdentification₂ c T) {q q' : InfiniteLevelPoint₂ c.D (sQ c.k)} {δ : c.D.G} (h : Rel δ q q') :
    L.cls q' = T.act (L.cls q) (c.b.eG δ) := (L.rel q q' δ).2 h
end FrameDeterminantsIsogenyFactors
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura UnitaryShimuraModels
namespace FrameDeterminantsIsogenyFactors

theorem toQbar_comp_localizationMap {k : Fld} [NumberField k] (w : HeightOneSpectrum (𝓞 k)) : (UnitarySimilitudeShimura.LocalizedIntegers.toQ w).comp (sW w) = sQ k := by
  ext x
  show (algebraMap k Qb) (UnitarySimilitudeShimura.LocalizedIntegers.toK w (algebraMap (𝓞 k) (UnitarySimilitudeShimura.LocalizedIntegers w) x)) = (algebraMap k Qb) (algebraMap (𝓞 k) k x)
  rw [UnitarySimilitudeShimura.LocalizedIntegers.toK, IsLocalization.lift_eq]

section
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  {s s' : 𝓞 k →+* Ω} {g : ℕ} {X : AbS Ω g} {i : D.O →+* AbS.End X}

def LieFr.castFrame (h : s = s') (F : LieFr D s X i) : LieFr D s' X i := h ▸ F

theorem frameRatio_castFrame (h : s = s') (F G : LieFr D s X i) : frR (F.castFrame h) (G.castFrame h) = frR F G := by
  subst h; rfl
end

variable {c : UnitaryAlgebraSetting} {T : UnitarySimilitudeShimura.Tower c.C c.I}

theorem relBy_lift (L : ShimuraTowerIdentification₂ c T) (q : T.Pt → InfiniteLevelPoint₂ c.D (sQ c.k)) (hq : ∀ p, L.cls (q p) = p) (p : T.Pt)
    (δ : UnitarySimilitudeShimura.UnitarySimilitudeGroupType c.B c.C) : Rel (c.b.eG.symm δ) (q p) (q (T.act p δ)) :=
  (L.rel _ _ _).1 (by rw [hq, hq, MulEquiv.apply_symm_apply])

def isogOf (L : ShimuraTowerIdentification₂ c T) (q : T.Pt → InfiniteLevelPoint₂ c.D (sQ c.k)) (G : ∀ p, LieFr c.D (sQ c.k) (q p).X (q p).i) (p : T.Pt)
    (δ : UnitarySimilitudeShimura.UnitarySimilitudeGroupType c.B c.C) : Qb :=
  isogenyFactor (G p) (G (T.act p δ)) (c.b.eG.symm δ)

theorem isogOf_ne (L : ShimuraTowerIdentification₂ c T) (q : T.Pt → InfiniteLevelPoint₂ c.D (sQ c.k)) (hq : ∀ p, L.cls (q p) = p)
    (G : ∀ p, LieFr c.D (sQ c.k) (q p).X (q p).i) (p : T.Pt) (δ : UnitarySimilitudeShimura.UnitarySimilitudeGroupType c.B c.C) : isogOf L q G p δ ≠ 0 :=
  isogenyFactor_ne_zero _ _ (relBy_of (relBy_lift L q hq p δ)) (relBy_of (rel_inv L (relBy_lift L q hq p δ)))

theorem isogOf_mul (L : ShimuraTowerIdentification₂ c T) (q : T.Pt → InfiniteLevelPoint₂ c.D (sQ c.k)) (hq : ∀ p, L.cls (q p) = p)
    (G : ∀ p, LieFr c.D (sQ c.k) (q p).X (q p).i) (p : T.Pt) (δ δ' : UnitarySimilitudeShimura.UnitarySimilitudeGroupType c.B c.C) :
    isogOf L q G p (δ * δ') = isogOf L q G p δ * isogOf L q G (T.act p δ) δ' := by
  unfold isogOf
  rw [map_mul, T.act_mul]
  exact isogenyFactor_mul _ _ _ (relBy_of (relBy_lift L q hq p δ)) (relBy_of (relBy_lift L q hq (T.act p δ) δ'))
end FrameDeterminantsIsogenyFactors
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura UnitaryShimuraModels
namespace FrameDeterminantsIsogenyFactors

theorem localizationMap_liesOver {k : Fld} [NumberField k] {D : UnitaryShimuraModels.Dat k} {w : HeightOneSpectrum (𝓞 k)} (l : Loc D w) : l.LiesOverPlace₃ (sW w) :=
  fun x hx => (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime w.asIdeal) w.asIdeal x).2 hx

variable {c : UnitaryAlgebraSetting} {T : UnitarySimilitudeShimura.Tower c.C c.I} (L : ShimuraTowerIdentification₂ c T) {w : Pl c.k} {ψ : Spl c.B c.D.N w} {i : Lev c.D}
  {S : Sh i (sW w)} {M : UnitarySimilitudeShimura.Model T c.E₀ (c.b.K i) ψ} (e : M.X ≅ S.X) (ω : UnitaryShimuraModels.Coc S.X)
  (en : ∀ q : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k), ∃ u, UnitaryShimuraModels.IsImageAtLevel₂ i q u)

def liftOf (p : T.Pt) : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k) := (L.surj p).choose

theorem liftOf_cls (p : T.Pt) : L.cls (liftOf L p) = p := (L.surj p).choose_spec

def objOf (p : T.Pt) : UnitaryShimuraModels.NaiveModuliObject₂ i Qb := (en (liftOf L p)).choose

theorem isLevel_liftOf_objOf (p : T.Pt) : UnitaryShimuraModels.IsImageAtLevel₂ i (liftOf L p) (objOf L en p) := (en (liftOf L p)).choose_spec

def levelIsoOfLift (p : T.Pt) : AbS.Hom (liftOf L p).X (objOf L en p).X := (isLevel_liftOf_objOf L en p).choose

instance levelIsoOfLift_iso (p : T.Pt) : IsIso (AbS.Hom.m (levelIsoOfLift L en p)) := (isLevel_liftOf_objOf L en p).choose_spec.1

theorem levelIsoOfLift_lin (p : T.Pt) : IsOrderLinearHom (liftOf L p).i (objOf L en p).ι (levelIsoOfLift L en p) := (isLevel_liftOf_objOf L en p).choose_spec.2.1

def ptOf (p : T.Pt) : UnitarySimilitudeShimura.Sp Qb ⟶ S.X := (T.pt (c.b.K i) p).1 ≫ M.j ≫ e.hom

variable {L e en}

theorem ptOf_pt (hLv : ∀ (p : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k)) (u : UnitaryShimuraModels.NaiveModuliObject₂ i Qb), UnitaryShimuraModels.IsImageAtLevel₂ i p u →
      (T.pt (c.b.K i) (L.cls p)).1 ≫ M.j ≫ e.hom ≫ S.c = S.pt (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) u) (p : T.Pt) :
    ptOf e p ≫ S.c = S.pt (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (objOf L en p) := by
  have := hLv _ _ (isLevel_liftOf_objOf L en p)
  rw [liftOf_cls] at this
  simpa only [ptOf, Category.assoc] using this

theorem ptOf_top (a0 : (UnitarySimilitudeShimura.Sp Qb ⟶ M.X) → ω.I) (ha0 : ∀ x, ⊤ ≤ x ⁻¹ᵁ trU e ω (a0 x)) (p : T.Pt) :
    ⊤ ≤ ptOf e p ⁻¹ᵁ ω.U (a0 ((T.pt (c.b.K i) p).1 ≫ M.j)) := by
  have := ha0 ((T.pt (c.b.K i) p).1 ≫ M.j)
  rw [show ptOf e p = ((T.pt (c.b.K i) p).1 ≫ M.j) ≫ e.hom by simp [ptOf], Scheme.Hom.comp_preimage]
  exact this

variable (L e en)

def frameOf (hLv : ∀ (p : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k)) (u : UnitaryShimuraModels.NaiveModuliObject₂ i Qb), UnitaryShimuraModels.IsImageAtLevel₂ i p u →
      (T.pt (c.b.K i) (L.cls p)).1 ≫ M.j ≫ e.hom ≫ S.c = S.pt (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) u)
    (l : Loc c.D w) (ob : UnitaryShimuraModels.ModuliObjectBaseChange) (om : UnitaryShimuraModels.HodgeBundleData S ω) (a0 : (UnitarySimilitudeShimura.Sp Qb ⟶ M.X) → ω.I)
    (ha0 : ∀ x, ⊤ ≤ x ⁻¹ᵁ trU e ω (a0 x)) (p : T.Pt) : LieFr c.D (UnitaryShimuraModels.sQ c.k) (liftOf L p).X (liftOf L p).i :=
  (frLift ob (UnitaryShimuraModels.IntegralPointsContraction.isUnit_dis_of_ov l (localizationMap_liesOver l)) om (a0 ((T.pt (c.b.K i) p).1 ≫ M.j)) (ptOf e p) (ptOf_top ω a0 ha0 p)
    (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) (objOf L en p) (ptOf_pt hLv p) (lieEx_holds Qb _ (objOf L en p).X).1.some (levelIsoOfLift L en p)
    (levelIsoOfLift_lin L en p) (lieEx_holds Qb _ (liftOf L p).X).1.some).castFrame (toQbar_comp_localizationMap w)

def isogFam (hLv : ∀ (p : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k)) (u : UnitaryShimuraModels.NaiveModuliObject₂ i Qb), UnitaryShimuraModels.IsImageAtLevel₂ i p u →
      (T.pt (c.b.K i) (L.cls p)).1 ≫ M.j ≫ e.hom ≫ S.c = S.pt (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) u)
    (l : Loc c.D w) (ob : UnitaryShimuraModels.ModuliObjectBaseChange) (om : UnitaryShimuraModels.HodgeBundleData S ω) (a0 : (UnitarySimilitudeShimura.Sp Qb ⟶ M.X) → ω.I)
    (ha0 : ∀ x, ⊤ ≤ x ⁻¹ᵁ trU e ω (a0 x)) : T.Pt → UnitarySimilitudeShimura.UnitarySimilitudeGroupType c.B c.C → Qb :=
  isogOf L (liftOf L) (frameOf L e ω en hLv l ob om a0 ha0)
end FrameDeterminantsIsogenyFactors
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura
namespace FrameDeterminantsIsogenyFactors

variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} [NeZero N] {C : AdConj k} {I : Inf k B N} {T : Tower C I} {K : Subgroup (UnitarySimilitudeGroupType B C)}
  {w : Pl k} {ψ : Spl B N w}

structure ThIsogR (M : Model T E₀ K ψ) (ν : Over k w → Qb → ℝ) (val : Over k w → T.Pt → TorsionPointQuotient k w N → ℝ) {A : Type}
    (U : A → M.X.Opens) (frame : T.Pt → A → Qb) (isog : T.Pt → UnitarySimilitudeGroupType B C → Qb) : Prop where
  isog_K : ∀ p x, x ∈ K → isog p x = 1
  isog_val : ∀ v p δ a a', IsIntegralLocalMatrix₂ (cw ψ δ⁻¹) → ⊤ ≤ (M.red v p).1 ⁻¹ᵁ U a → ⊤ ≤ (M.red v (T.act p δ)).1 ⁻¹ᵁ U a' →
    ν v (isog p δ) = N * ∑ᶠ x ∈ kerS ψ δ, val v p x + ν v (frame (T.act p δ) a') - ν v (frame p a)
  isog_pi : ∀ v p δ a a' (c : Ew k w) (n : ℤ), 0 ≤ n → cw ψ δ⁻¹ = c • (1 : Matrix (Fin N) (Fin N) (Ew k w)) →
    Valued.v c = WithZero.exp (-n) → ⊤ ≤ (M.red v p).1 ⁻¹ᵁ U a → ⊤ ≤ (M.red v (T.act p δ)).1 ⁻¹ᵁ U a' →
    ν v (isog p δ) = N * n + ν v (frame (T.act p δ) a') - ν v (frame p a)
  reg : ∀ δ K' (s : T.sm K') (s₀ : T.sm K) h₁ h₂ a a', ∃ Θ : Γ(T.S K', (T.t 1 K' K s s₀ h₁ ≫ M.j) ⁻¹ᵁ U a ⊓
    (T.t δ K' K s s₀ h₂ ≫ M.j) ⁻¹ᵁ U a'), ∀ p h, evQ (T.pt K' p).1 h Θ = isog p δ * frame p a / frame (T.act p δ) a'

variable {M : Model T E₀ K ψ} {ν : Over k w → Qb → ℝ} {val : Over k w → T.Pt → TorsionPointQuotient k w N → ℝ}

def ThIsogR.toThIsog {A : Type} {U : A → M.X.Opens} {frame : T.Pt → A → Qb} {isog : T.Pt → UnitarySimilitudeGroupType B C → Qb}
    (R : ThIsogR M ν val U frame isog) (hne : ∀ p δ, isog p δ ≠ 0)
    (hmul : ∀ p δ δ', isog p (δ * δ') = isog p δ * isog (T.act p δ) δ') : ThIsog M ν val U frame where
  isog := isog
  isog_ne := hne
  isog_mul := hmul
  isog_K := R.isog_K
  isog_val := R.isog_val
  isog_pi := R.isog_pi
  reg := R.reg
end FrameDeterminantsIsogenyFactors
end IwahoriModel.IwahoriLevelModel₂
end
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace IwahoriModel.IwahoriLevelModel₂
open UnitarySimilitudeShimura UnitaryShimuraModels UnitaryShimuraModels.AbS UnitaryShimuraModels.PointsWithModels Crystallinity Crystallinity.ShimuraVarietyDatum

def IsogRest : Prop := AllFam fun c T L w l ψ i hi S hp X H hN M =>
  ∀ (ob : UnitaryShimuraModels.ModuliObjectBaseChange) (en : ∀ q : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k), ∃ u, UnitaryShimuraModels.IsImageAtLevel₂ i q u) (e : M.X ≅ S.X), M.f = e.hom ≫ S.f →
    ∀ (hLv : ∀ (p : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k)) (u : UnitaryShimuraModels.NaiveModuliObject₂ i Qb), UnitaryShimuraModels.IsImageAtLevel₂ i p u →
      (T.pt (c.b.K i) (L.cls p)).1 ≫ M.j ≫ e.hom ≫ S.c = S.pt (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) u),
    (∀ v p, (M.red v p).1 ≫ e.hom = (Cx.red (X v) hi S hp L H hN p).1) →
    ∀ (ω : UnitaryShimuraModels.Coc S.X) (om : UnitaryShimuraModels.HodgeBundleData S ω) (a0 : (UnitarySimilitudeShimura.Sp Qb ⟶ M.X) → ω.I)
      (ha0 : ∀ x, ⊤ ≤ x ⁻¹ᵁ FrameDeterminantsIsogenyFactors.trU e ω (a0 x)) (ν : Over c.k w → Qb → ℝ), NuAx ν →
    ValAx M (torsionPointValuation L hi S hp X H hN ν) →
    FrameDeterminantsIsogenyFactors.ThIsogR M ν (torsionPointValuation L hi S hp X H hN ν) (FrameDeterminantsIsogenyFactors.trU e ω)
      (fun p a => FrameDeterminantsIsogenyFactors.frFam (FrameDeterminantsIsogenyFactors.trG e ω) a0 ha0 ((T.pt (c.b.K i) p).1 ≫ M.j) a)
      (FrameDeterminantsIsogenyFactors.isogFam L e ω en hLv l ob om a0 ha0)

theorem famThG_of_rest (ob : UnitaryShimuraModels.ModuliObjectBaseChange) (en : UnitaryShimuraModels.Entry) (h : IsogRest) : FamThG := by
  intro c T L w l ψ i hi S hp X H hN M hl hs hpr hf e h1 h2 h3 ω hω a0 ha0 ν hν hv
  have en' : ∀ q : UnitaryShimuraModels.InfiniteLevelPoint₂ c.D (UnitaryShimuraModels.sQ c.k), ∃ u, UnitaryShimuraModels.IsImageAtLevel₂ i q u := fun q => en c.k c.D Qb (UnitaryShimuraModels.sQ c.k) i q
  have R := h c T L w l ψ i hi S hp X H hN M hl hs hpr hf ob en' e h1 h2 h3 ω hω.some a0 ha0 ν hν hv
  exact ⟨R.toThIsog (FrameDeterminantsIsogenyFactors.isogOf_ne L _ (FrameDeterminantsIsogenyFactors.liftOf_cls L) _) (FrameDeterminantsIsogenyFactors.isogOf_mul L _ (FrameDeterminantsIsogenyFactors.liftOf_cls L) _)⟩

theorem familyFrameDeterminants_of_rest (om : UnitaryShimuraModels.HodgeBundleExists₂) (ob : UnitaryShimuraModels.ModuliObjectBaseChange) (en : UnitaryShimuraModels.Entry) (h : IsogRest) : FamilyFrameDeterminants :=
  familyFrameDeterminants_of_G om (famThG_of_rest ob en h)
end IwahoriModel.IwahoriLevelModel₂
end
end
