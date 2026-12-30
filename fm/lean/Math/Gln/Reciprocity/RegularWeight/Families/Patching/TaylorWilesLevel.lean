import Gln.Reciprocity.RegularWeight.Statements.WeightChange.EulerLengths
import Gln.Reciprocity.RegularWeight.Algebra.Patching.Ultrapatching
section

open NormFunctor (ratioNormIdeal diamondAugmentationIdeal diamondEliminationIdeal)

noncomputable section
namespace ChangeOfWeight

section
variable {A : Type} [CommRing A] {Δ K : Type} [Monoid Δ] [Monoid K]
def FiniteCoefficientModule.res (κ : K →* Δ) (X : FiniteCoefficientModule A Δ) : FiniteCoefficientModule A K where
  X := X.X
  fin := X.fin
  act := X.act.comp κ
def FiniteCoefficientModule.Hom.res (κ : K →* Δ) {X Y : FiniteCoefficientModule A Δ} (f : FiniteCoefficientModule.Hom X Y) : FiniteCoefficientModule.Hom (X.res κ) (Y.res κ) :=
  ⟨f.1, fun d v => f.2 (κ d) v⟩
def FiniteCoefficientModule.sub (X : FiniteCoefficientModule A Δ) (N : Submodule A X.X) (hN : ∀ d, ∀ v ∈ N, X.act d v ∈ N) : FiniteCoefficientModule A Δ where
  X := N
  fin := by haveI := X.fin; exact Subtype.finite
  act := { toFun := fun d => (X.act d).restrict (hN d), map_one' := by ext; simp, map_mul' := fun d d' => by ext; simp }
def FiniteCoefficientModule.incl (X : FiniteCoefficientModule A Δ) (N : Submodule A X.X) (hN : ∀ d, ∀ v ∈ N, X.act d v ∈ N) :
    FiniteCoefficientModule.Hom (X.sub N hN) X := ⟨N.subtype, fun d v => rfl⟩
end

def FiniteCoefficientModule.Fr {A : Type} [CommRing A] {K : Type} [Monoid K] (𝔟 : Ideal A) (X : FiniteCoefficientModule A K) : Prop :=
  Nonempty (Σ ι' : Type, X.X ≃ₗ[A] (ι' →₀ A ⧸ 𝔟))

structure FunctorialTaylorWilesLevel (A R 𝕋 ι W K Δ Tp Gp : Type) [CommRing A] [CommRing R] [CommRing 𝕋] [Fintype ι] [Group W] [Fintype W]
    [MulAction W ι] [MulSemiringAction W R] [Monoid K] [Monoid Δ] [One Tp] [Group Gp] [DecidableEq ι] (κ : K →* Δ) (a : A →+* 𝕋)
    (α : 𝕋 →+* R) (M : ℕ) (δ : ι → Rˣ) : Type 2 where
  tr : Ideal A
  tr_a : ∀ x ∈ tr, a x = 0
  C₁ : FiniteCoefficientModule A K → NonnegCochainComplex R
  C₀ : FiniteCoefficientModule A K → NonnegCochainComplex 𝕋
  map₁ : ∀ {X Y : FiniteCoefficientModule A K}, FiniteCoefficientModule.Hom X Y → NonnegCochainMap (C₁ X) (C₁ Y)
  map₀ : ∀ {X Y : FiniteCoefficientModule A K}, FiniteCoefficientModule.Hom X Y → NonnegCochainMap (C₀ X) (C₀ Y)
  comp₁ : ∀ {X Y Z : FiniteCoefficientModule A K} (f : FiniteCoefficientModule.Hom X Y) (g : FiniteCoefficientModule.Hom Y Z) j v,
    (map₁ ⟨g.1.comp f.1, fun d v => by simp [f.2, g.2]⟩).f j v = (map₁ g).f j ((map₁ f).f j v)
  comp₀ : ∀ {X Y Z : FiniteCoefficientModule A K} (f : FiniteCoefficientModule.Hom X Y) (g : FiniteCoefficientModule.Hom Y Z) j v,
    (map₀ ⟨g.1.comp f.1, fun d v => by simp [f.2, g.2]⟩).f j v = (map₀ g).f j ((map₀ f).f j v)
  smul₁ : ∀ (X : FiniteCoefficientModule A K) (x : A) j v, (map₁ (X := X) ⟨x • LinearMap.id, fun d v => by simp⟩).f j v = α (a x) • v
  smul₀ : ∀ (X : FiniteCoefficientModule A K) (x : A) j v, (map₀ (X := X) ⟨x • LinearMap.id, fun d v => by simp⟩).f j v = a x • v
  add₁ : ∀ {X Y : FiniteCoefficientModule A K} (f g : FiniteCoefficientModule.Hom X Y) j v,
    (map₁ ⟨f.1 + g.1, fun d v => by simp [f.2, g.2]⟩).f j v = (map₁ f).f j v + (map₁ g).f j v
  exact₁ : ∀ {X Y Z : FiniteCoefficientModule A K} (f : FiniteCoefficientModule.Hom X Y) (g : FiniteCoefficientModule.Hom Y Z), FiniteCoefficientModule.IsShortExact₂ f g →
    (∀ x ∈ tr, ∀ u : Y.X, x • u = 0) → ∀ j,
    Function.Injective ((map₁ f).f j) ∧ Function.Surjective ((map₁ g).f j) ∧
    LinearMap.range ((map₁ f).f j) = LinearMap.ker ((map₁ g).f j)
  exact₀ : ∀ {X Y Z : FiniteCoefficientModule A K} (f : FiniteCoefficientModule.Hom X Y) (g : FiniteCoefficientModule.Hom Y Z), FiniteCoefficientModule.IsShortExact₂ f g →
    (∀ x ∈ tr, ∀ u : Y.X, x • u = 0) → ∀ j,
    Function.Injective ((map₀ f).f j) ∧ Function.Surjective ((map₀ g).f j) ∧
    LinearMap.range ((map₀ f).f j) = LinearMap.ker ((map₀ g).f j)
  s : W → ∀ X j, (C₁ X).X j →+ (C₁ X).X j
  inc : ∀ X j, (C₀ X).X j →+ (C₁ X).X j ⧸ (diamondAugmentationIdeal δ • ⊤ : Submodule R ((C₁ X).X j))
  pr : ∀ X j, (C₁ X).X j →+ (C₀ X).X j
  fix : ∀ (w : W) f, w • α f = α f
  perm : ∀ (w : W) l, w • (δ l : R) = δ (w • l)
  s_d : ∀ w X j v, s w X (j + 1) ((C₁ X).d j v) = (C₁ X).d j (s w X j v)
  s_nat : ∀ w {X Y : FiniteCoefficientModule A K} (f : FiniteCoefficientModule.Hom X Y) j v, s w Y j ((map₁ f).f j v) = (map₁ f).f j (s w X j v)
  s_smul : ∀ w X j (r : R) v, s w X j (r • v) - (w • r) • s w X j v ∈ (ratioNormIdeal M δ • ⊤ : Submodule R ((C₁ X).X j))
  s_one : ∀ X j v, s 1 X j v = v
  s_mul : ∀ w w' X j v, s w X j (s w' X j v) - s (w * w') X j v ∈ (ratioNormIdeal M δ • ⊤ : Submodule R ((C₁ X).X j))
  projDifferential : ∀ X j v, pr X (j + 1) ((C₁ X).d j v) = (C₀ X).d j (pr X j v)
  auxiliary_compatibility : ∀ {X Y : FiniteCoefficientModule A K} (f : FiniteCoefficientModule.Hom X Y) j v, pr Y j ((map₁ f).f j v) = (map₀ f).f j (pr X j v)
  projSmul : ∀ X j (f : 𝕋) v, pr X j (α f • v) = f • pr X j v
  projSurjective : ∀ X j, Function.Surjective (pr X j)
  inclusionProj : ∀ X j v, inc X j (pr X j v) = Submodule.Quotient.mk (∑ w, s w X j v)
  inc_inj : ∀ X j (𝔠 : Ideal A) y, inc X j y ∈ (𝔠.map (α.comp a) • ⊤ : Submodule R _) →
    y ∈ (𝔠.map a • ⊤ : Submodule 𝕋 ((C₀ X).X j))
  coind : ∀ X j, ∃ (Y : Type) (_ : AddCommGroup Y) (i : (C₁ X).X j →+ ((ι → ZMod M) → Y))
    (r : ((ι → ZMod M) → Y) →+ (C₁ X).X j), (∀ v, r (i v) = v) ∧
    (∀ l v e, i ((δ l : R) • v) e = i v (e - Pi.single l 1)) ∧
    ∀ l (y : (ι → ZMod M) → Y), r (fun e => y (e - Pi.single l 1)) = (δ l : R) • r y
  cls : Δ → Tp
  cls_k : ∀ k, cls (κ k) = 1
  emb : Δ →* Gp
  IwG : Subgroup Gp
  iwahori_emb_mem : ∀ k, cls k = 1 → emb k ∈ IwG
  iwahori_surjective : ∀ g ∈ IwG, ∃ k, cls k = 1 ∧ emb k = g
  R0 : Subring R
  R0_a : ∀ x, α (a x) ∈ R0
  R0_δ : ∀ l, (δ l : R) ∈ R0
  hk : ∀ (X Y : FiniteCoefficientModule A Δ) (ψ : Gp → (X.X →ₗ[A] Y.X)), (∀ k k' g, cls k = 1 → cls k' = 1 →
    ψ (emb k * g * emb k') = (Y.act k).comp ((ψ g).comp (X.act k'))) →
    {x : Gp ⧸ IwG | ψ x.out ≠ 0}.Finite → ∀ j, (C₁ (X.res κ)).X j →+ (C₁ (Y.res κ)).X j
  hk₀ : ∀ (X Y : FiniteCoefficientModule A Δ) (ψ : Gp → (X.X →ₗ[A] Y.X)), (∀ k k' g, cls k = 1 → cls k' = 1 →
    ψ (emb k * g * emb k') = (Y.act k).comp ((ψ g).comp (X.act k'))) →
    {x : Gp ⧸ IwG | ψ x.out ≠ 0}.Finite → ∀ j, (C₀ (X.res κ)).X j →+ (C₀ (Y.res κ)).X j
  hecke_comm_differential : ∀ X Y ψ h hf j v, hk X Y ψ h hf (j + 1) ((C₁ (X.res κ)).d j v) = (C₁ (Y.res κ)).d j (hk X Y ψ h hf j v)
  hk_lin : ∀ X Y ψ h hf j (x : R0) v, hk X Y ψ h hf j ((x : R) • v) = (x : R) • hk X Y ψ h hf j v
  hk_add : ∀ X Y (ψ ψ' : Gp → (X.X →ₗ[A] Y.X)) h hf h' hf' h'' hf'' j v,
    hk X Y (ψ + ψ') h'' hf'' j v = hk X Y ψ h hf j v + hk X Y ψ' h' hf' j v
  hk_smul : ∀ X Y (ψ : Gp → (X.X →ₗ[A] Y.X)) h hf (c : A) h' hf' j v,
    hk X Y (c • ψ) h' hf' j v = α (a c) • hk X Y ψ h hf j v
  hecke_natural : ∀ X Y Z (f : FiniteCoefficientModule.Hom Y Z) (ψ : Gp → (X.X →ₗ[A] Y.X)) h hf h' hf' j v,
    hk X Z (fun g => f.1.comp (ψ g)) h' hf' j v = (map₁ (f.res κ)).f j (hk X Y ψ h hf j v)
  hecke_naturality_source : ∀ X Y Z (f : FiniteCoefficientModule.Hom X Y) (ψ : Gp → (Y.X →ₗ[A] Z.X)) h hf h' hf' j v,
    hk X Z (fun g => (ψ g).comp f.1) h' hf' j v = hk Y Z ψ h hf j ((map₁ (f.res κ)).f j v)
  hk_conv : ∀ (X Y Z : FiniteCoefficientModule A Δ) (ψ₁ : Gp → (Y.X →ₗ[A] Z.X)) (ψ₂ : Gp → (X.X →ₗ[A] Y.X))
    (χ : Gp → (X.X →ₗ[A] Z.X)) h₁ f₁ h₂ f₂ h₃ f₃,
    (∀ g, χ g = ∑ᶠ x : Gp ⧸ IwG, (ψ₁ x.out).comp (ψ₂ (x.out⁻¹ * g))) → ∀ j v,
    hk X Z χ h₃ f₃ j v = hk Y Z ψ₁ h₁ f₁ j (hk X Y ψ₂ h₂ f₂ j v)
  hk_s : ∀ X Y ψ h hf w j v, hk X Y ψ h hf j (s w (X.res κ) j v) = s w (Y.res κ) j (hk X Y ψ h hf j v)
  hecke_comm_projection : ∀ X Y ψ h hf j v, pr (Y.res κ) j (hk X Y ψ h hf j v) = hk₀ X Y ψ h hf j (pr (X.res κ) j v)
  freeD : ∀ (𝔟 : Ideal A), Finite (A ⧸ 𝔟) → tr ≤ 𝔟 → ∀ X : FiniteCoefficientModule A K, X.Fr 𝔟 → ∀ j, ∃ (κ' : Type)
    (u : (C₁ X).X j ≃+ (κ' →₀ AddMonoidAlgebra (A ⧸ 𝔟) (ι → ZMod M))),
    (∀ (x : A) v, u (α (a x) • v) =
      (AddMonoidAlgebra.single (0 : ι → ZMod M) (Ideal.Quotient.mk 𝔟 x) : AddMonoidAlgebra (A ⧸ 𝔟) (ι → ZMod M)) • u v) ∧
    ∀ l v, u ((δ l : R) • v) =
      (AddMonoidAlgebra.single (Pi.single l (1 : ZMod M)) (1 : A ⧸ 𝔟) : AddMonoidAlgebra (A ⧸ 𝔟) (ι → ZMod M)) • u v
  inv : ∀ (𝔟 : Ideal A), Finite (A ⧸ 𝔟) → tr ≤ 𝔟 → ∀ X : FiniteCoefficientModule A K, X.Fr 𝔟 → ∀ j (𝔠 𝔠' : Ideal A), 𝔟 ≤ 𝔠 →
    (∀ x, 2 * x ∈ 𝔠 → x ∈ 𝔠') → ∀ x : (C₁ X).X j,
    (∀ w, s w X j x - x ∈ ((diamondAugmentationIdeal δ ⊔ 𝔠.map (α.comp a)) • ⊤ : Submodule R ((C₁ X).X j))) →
    ∃ y, Submodule.Quotient.mk x - inc X j y ∈ (𝔠'.map (α.comp a) • ⊤ : Submodule R _)


section
variable {A R 𝕋 ι W K Δ Tp Gp : Type} [CommRing A] [CommRing R] [CommRing 𝕋] [Fintype ι] [Group W] [Fintype W]
  [MulAction W ι] [MulSemiringAction W R] [Monoid K] [Monoid Δ] [One Tp] [Group Gp] [DecidableEq ι] {κ : K →* Δ} {a : A →+* 𝕋} {α : 𝕋 →+* R} {M : ℕ}
  {δ : ι → Rˣ} (L : FunctorialTaylorWilesLevel A R 𝕋 ι W K Δ Tp Gp κ a α M δ)
def FunctorialTaylorWilesLevel.nrm (X : FiniteCoefficientModule A K) (j : ℕ) : (L.C₁ X).X j →+ (L.C₁ X).X j := ∑ w, L.s w X j
def FunctorialTaylorWilesLevel.InE (P : ι → R) {X : FiniteCoefficientModule A K} {j : ℕ} (v : (L.C₁ X).X j) : Prop :=
  v ∈ (diamondEliminationIdeal δ P • ⊤ : Submodule R ((L.C₁ X).X j))
def FunctorialTaylorWilesLevel.ActsThroughNilpotentCoefficients (_L : FunctorialTaylorWilesLevel A R 𝕋 ι W K Δ Tp Gp κ a α M δ) (P : ι → R) : Prop := ∃ (h : ℕ) (η : Fin h → A) (c : ι → Fin h → R),
  (∀ i, P i = ∑ b, c i b * α (a (η b))) ∧ ∀ X : FiniteCoefficientModule A K, ∃ k, ∀ v : X.X, ∀ x ∈ Ideal.span (Set.range η) ^ k, x • v = 0
end

namespace T
def Eex : Prop := ∀ (A R 𝕋 ι W K Δ Tp Gp : Type) [CommRing A] [CommRing R] [CommRing 𝕋] [Fintype ι] [Group W]
  [Fintype W] [MulAction W ι] [MulSemiringAction W R] [Monoid K] [Monoid Δ] [One Tp] [Group Gp] [DecidableEq ι] (κ : K →* Δ) (a : A →+* 𝕋)
  (α : 𝕋 →+* R) (l n : ℕ) (δ : ι → Rˣ) (L : FunctorialTaylorWilesLevel A R 𝕋 ι W K Δ Tp Gp κ a α (l ^ n) δ) (P : ι → R) (𝔞 : Ideal A),
  l.Prime → L.tr ≤ 𝔞 → (∀ i, (δ i : R) ^ l ^ n = 1) → L.ActsThroughNilpotentCoefficients P →
  (∀ X : FiniteCoefficientModule A K, (∀ x ∈ 𝔞, ∀ v : X.X, x • v = 0) → ∀ i j (v : (L.C₁ X).X j), (1 + P i) ^ l ^ n • v = v) →
  ∀ {X Y Z : FiniteCoefficientModule A K} (f : FiniteCoefficientModule.Hom X Y) (g : FiniteCoefficientModule.Hom Y Z), FiniteCoefficientModule.IsShortExact₂ f g → (∀ x ∈ 𝔞, ∀ v : Y.X, x • v = 0) → ∀ j,
    (∀ v, L.InE P ((L.map₁ f).f j v) → L.InE P v) ∧
    ∀ v, L.InE P ((L.map₁ g).f j v) → ∃ u, L.InE P (v - (L.map₁ f).f j u)
def FreeCoefficientInvariantsAreNorms : Prop := ∀ (A R 𝕋 ι W K Δ Tp Gp : Type) [CommRing A] [IsLocalRing A] [CommRing R] [CommRing 𝕋]
  [Fintype ι] [Group W] [Fintype W] [MulAction W ι] [MulSemiringAction W R] [Monoid K] [Monoid Δ] [One Tp] [Group Gp] [DecidableEq ι]
  (κ : K →* Δ) (a : A →+* 𝕋) (α : 𝕋 →+* R) (l n : ℕ) (δ : ι → Rˣ) (L : FunctorialTaylorWilesLevel A R 𝕋 ι W K Δ Tp Gp κ a α (l ^ n) δ)
  (P : ι → R) (𝔫 𝔟 : Ideal A) (ϖ : A) (v r b c : ℕ), l.Prime → Finite (A ⧸ 𝔟) → 𝔟 ≤ IsLocalRing.maximalIdeal A →
  L.tr ≤ 𝔟 →
  Nonempty (NormFunctor.Filt (𝔫.map (Ideal.Quotient.mk 𝔟)) (Ideal.Quotient.mk 𝔟 ϖ) v r b) → c + r * v ≤ b →
  𝔫 ≤ IsLocalRing.maximalIdeal A → (∀ i, P i ∈ 𝔫.map (α.comp a)) → (∀ (w : W) i, w • P i = P (w • i)) →
  ratioNormIdeal (l ^ n) δ ≤ diamondEliminationIdeal δ P → (∀ i, (δ i : R) ^ l ^ n = 1) →
  ∀ (X : FiniteCoefficientModule A K), X.Fr 𝔟 → (∀ i j (u : (L.C₁ X).X j), (1 + P i) ^ l ^ n • u = u) →
    ∀ (N : Submodule A X.X) (hN : ∀ d, ∀ u ∈ N, X.act d u ∈ N),
    N = 𝔫 • ⊤ → ∀ j (x : (L.C₁ (X.sub N hN)).X j),
      (∀ w, L.InE P (L.s w X j ((L.map₁ (X.incl N hN)).f j x) - (L.map₁ (X.incl N hN)).f j x)) →
      ∃ y : (L.C₁ (X.sub N hN)).X j,
        (L.map₁ (X.incl N hN)).f j x - (L.map₁ (X.incl N hN)).f j (L.nrm _ j y) ∈
          ((diamondEliminationIdeal δ P ⊔ Ideal.span {α (a ϖ) ^ c}) • ⊤ : Submodule R _)
def Dex : Prop := ∀ (A R 𝕋 ι W K Δ Tp Gp : Type) [CommRing A] [IsLocalRing A] [CommRing R] [CommRing 𝕋]
  [Fintype ι] [Group W] [Fintype W] [MulAction W ι] [MulSemiringAction W R] [Group K] [Monoid Δ] [One Tp] [Group Gp] [DecidableEq ι]
  (κ : K →* Δ) (a : A →+* 𝕋) (α : 𝕋 →+* R) (l n : ℕ) (δ : ι → Rˣ) (L : FunctorialTaylorWilesLevel A R 𝕋 ι W K Δ Tp Gp κ a α (l ^ n) δ)
  (P : ι → R) (𝔞 𝔫 𝔟 : Ideal A) (ϖ : A) (v r b c : ℕ),
  l.Prime → Eex → FreeCoefficientInvariantsAreNorms → L.tr ≤ 𝔞 → (∀ i, (δ i : R) ^ l ^ n = 1) → L.ActsThroughNilpotentCoefficients P →
  (∀ X : FiniteCoefficientModule A K, (∀ x ∈ 𝔞, ∀ u : X.X, x • u = 0) → ∀ i j (u : (L.C₁ X).X j), (1 + P i) ^ l ^ n • u = u) →
  (∀ (w : W) i, w • P i = P (w • i)) → ratioNormIdeal (l ^ n) δ ≤ diamondEliminationIdeal δ P →
  Finite (A ⧸ 𝔟) → 𝔞 ≤ 𝔟 → 𝔟 ≤ IsLocalRing.maximalIdeal A → 𝔫 ≤ IsLocalRing.maximalIdeal A →
  Nonempty (NormFunctor.Filt (𝔫.map (Ideal.Quotient.mk 𝔟)) (Ideal.Quotient.mk 𝔟 ϖ) v r b) → c + r * v ≤ b →
  (∀ i, P i ∈ 𝔫.map (α.comp a)) →
  ∀ {X Y Z : FiniteCoefficientModule A K} (f : FiniteCoefficientModule.Hom X Y) (g : FiniteCoefficientModule.Hom Y Z), FiniteCoefficientModule.IsShortExact₂ f g → (∀ x ∈ 𝔟, ∀ u : Y.X, x • u = 0) →
    (∀ u : Y.X, ϖ ^ c • u = 0) → ∀ j (u : (L.C₁ Y).X j),
    L.InE P ((L.map₁ g).f j (L.nrm Y j u)) → ∃ u', L.InE P (L.nrm Y j u - (L.map₁ f).f j (L.nrm X j u'))
end T

end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight.DimensionShifting₂

variable {A K : Type} [CommRing A] [Monoid K]

abbrev ActionOperatorRange (Y : FiniteCoefficientModule A K) : Type := Set.range (fun k : K => Y.act k)

abbrev CovIdx (Y : FiniteCoefficientModule A K) : Type := ActionOperatorRange Y × Y.X

instance idx_finite (Y : FiniteCoefficientModule A K) : Finite (CovIdx Y) := by
  have := Y.fin
  have : Finite (Module.End A Y.X) := Finite.of_injective _ DFunLike.coe_injective
  infer_instance

def shift (Y : FiniteCoefficientModule A K) (k : K) (p : CovIdx Y) : CovIdx Y :=
  (⟨Y.act k * p.1.1, by obtain ⟨k', hk'⟩ := p.1.2; exact ⟨k * k', by simp only at hk' ⊢; rw [map_mul, hk']⟩⟩, p.2)

theorem shift_one (Y : FiniteCoefficientModule A K) : shift Y 1 = id := by
  funext p; simp [shift]

theorem shift_mul (Y : FiniteCoefficientModule A K) (k k' : K) : shift Y (k * k') = shift Y k ∘ shift Y k' := by
  funext p; simp [shift, mul_assoc]

def cover (Y : FiniteCoefficientModule A K) (𝔟 : Ideal A) [Finite (A ⧸ 𝔟)] : FiniteCoefficientModule A K where
  X := CovIdx Y →₀ A ⧸ 𝔟
  fin := Finite.of_injective _ DFunLike.coe_injective
  act := { toFun := fun k => Finsupp.lmapDomain (A ⧸ 𝔟) A (shift Y k),
           map_one' := by rw [shift_one]; exact Finsupp.lmapDomain_id _ _,
           map_mul' := fun k k' => by rw [shift_mul]; exact Finsupp.lmapDomain_comp _ _ _ _ }

theorem cover_fr (Y : FiniteCoefficientModule A K) (𝔟 : Ideal A) [Finite (A ⧸ 𝔟)] : (cover Y 𝔟).Fr 𝔟 :=
  ⟨⟨CovIdx Y, LinearEquiv.refl A _⟩⟩

theorem cover_kill (Y : FiniteCoefficientModule A K) (𝔟 : Ideal A) [Finite (A ⧸ 𝔟)] :
    ∀ x ∈ 𝔟, ∀ u : (cover Y 𝔟).X, x • u = 0 := by
  intro x hx
  show ∀ u : CovIdx Y →₀ A ⧸ 𝔟, x • u = 0
  intro u
  ext p
  rw [Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, (Ideal.Quotient.eq_zero_iff_mem).2 hx, zero_mul]


def coverPt (Y : FiniteCoefficientModule A K) (𝔟 : Ideal A) (h𝔟 : ∀ x ∈ 𝔟, ∀ u : Y.X, x • u = 0) (p : CovIdx Y) : (A ⧸ 𝔟) →ₗ[A] Y.X :=
  Submodule.liftQ 𝔟 (LinearMap.toSpanSingleton A Y.X (p.1.1 p.2)) (fun x hx => by
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]; exact h𝔟 x hx (p.1.1 p.2))

theorem pt_mk (Y : FiniteCoefficientModule A K) (𝔟 : Ideal A) (h𝔟 : ∀ x ∈ 𝔟, ∀ u : Y.X, x • u = 0) (p : CovIdx Y) (x : A) :
    coverPt Y 𝔟 h𝔟 p (Submodule.Quotient.mk x) = x • p.1.1 p.2 := by
  rw [coverPt, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply]

def coverMap (Y : FiniteCoefficientModule A K) (𝔟 : Ideal A) [Finite (A ⧸ 𝔟)] (h𝔟 : ∀ x ∈ 𝔟, ∀ u : Y.X, x • u = 0) :
    FiniteCoefficientModule.Hom (cover Y 𝔟) Y :=
  ⟨Finsupp.lsum ℕ (coverPt Y 𝔟 h𝔟), fun d u => by
    show Finsupp.lsum ℕ (coverPt Y 𝔟 h𝔟) (Finsupp.lmapDomain (A ⧸ 𝔟) A (shift Y d) u) =
      Y.act d (Finsupp.lsum ℕ (coverPt Y 𝔟 h𝔟) u)
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add u u' hu hu' => rw [map_add, map_add, hu, hu', map_add, map_add]
    | single p t =>
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective 𝔟 t
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.lsum_single, Finsupp.lsum_single,
        pt_mk, pt_mk, map_smul]
      rfl⟩

theorem coverMap_surj (Y : FiniteCoefficientModule A K) (𝔟 : Ideal A) [Finite (A ⧸ 𝔟)] (h𝔟 : ∀ x ∈ 𝔟, ∀ u : Y.X, x • u = 0) :
    Function.Surjective (coverMap Y 𝔟 h𝔟).1 := by
  intro y
  refine ⟨Finsupp.single (⟨Y.act 1, 1, rfl⟩, y) (Submodule.Quotient.mk 1), ?_⟩
  show Finsupp.lsum ℕ (coverPt Y 𝔟 h𝔟) _ = y
  rw [Finsupp.lsum_single, pt_mk, one_smul]
  simp

end ChangeOfWeight.DimensionShifting₂
end
end
section

noncomputable section
namespace ChangeOfWeight.DimensionShifting₂

variable {A K : Type} [CommRing A] [Monoid K]

def quotMod (Y : FiniteCoefficientModule A K) (S : Submodule A Y.X) (hS : ∀ d, ∀ u ∈ S, Y.act d u ∈ S) : FiniteCoefficientModule A K where
  X := Y.X ⧸ S
  fin := by have := Y.fin; exact Finite.of_surjective _ (Submodule.mkQ_surjective S)
  act := { toFun := fun d => S.mapQ S (Y.act d) (fun u hu => hS d u hu),
           map_one' := by ext u; simp,
           map_mul' := fun d d' => by ext u; simp }

def quoHom (Y : FiniteCoefficientModule A K) (S : Submodule A Y.X) (hS : ∀ d, ∀ u ∈ S, Y.act d u ∈ S) :
    FiniteCoefficientModule.Hom Y (quotMod Y S hS) := ⟨S.mkQ, fun _ _ => rfl⟩

theorem ses_incl_quoHom (Y : FiniteCoefficientModule A K) (S : Submodule A Y.X) (hS : ∀ d, ∀ u ∈ S, Y.act d u ∈ S) :
    FiniteCoefficientModule.IsShortExact₂ (Y.incl S hS) (quoHom Y S hS) :=
  ⟨Subtype.val_injective, Submodule.mkQ_surjective S, by
    show LinearMap.range S.subtype = LinearMap.ker S.mkQ
    rw [Submodule.range_subtype, Submodule.ker_mkQ]⟩

theorem ker_stable {X Y : FiniteCoefficientModule A K} (f : FiniteCoefficientModule.Hom X Y) : ∀ d, ∀ u ∈ LinearMap.ker f.1, X.act d u ∈ LinearMap.ker f.1 := by
  intro d u hu
  rw [LinearMap.mem_ker] at *
  rw [f.2, hu, map_zero]

theorem ses_incl_ker_of_surjective {X Y : FiniteCoefficientModule A K} (f : FiniteCoefficientModule.Hom X Y) (hf : Function.Surjective f.1) :
    FiniteCoefficientModule.IsShortExact₂ (X.incl _ (ker_stable f)) f :=
  ⟨Subtype.val_injective, hf, by
    show LinearMap.range (LinearMap.ker f.1).subtype = LinearMap.ker f.1
    rw [Submodule.range_subtype]⟩

theorem smul_stable (X : FiniteCoefficientModule A K) (I : Ideal A) : ∀ d, ∀ u ∈ (I • ⊤ : Submodule A X.X), X.act d u ∈ (I • ⊤ : Submodule A X.X) := by
  intro d u hu
  refine Submodule.smul_induction_on hu (fun r hr n _ => ?_) (fun x y hx hy => ?_)
  · rw [map_smul]; exact Submodule.smul_mem_smul hr trivial
  · rw [map_add]; exact add_mem hx hy

end ChangeOfWeight.DimensionShifting₂
end
end
section

open NormFunctor (ratioNormIdeal diamondAugmentationIdeal diamondEliminationIdeal)

noncomputable section
namespace ChangeOfWeight.DimensionShifting₂

variable {A R 𝕋 ι W K Δ Tp Gp : Type} [CommRing A] [CommRing R] [CommRing 𝕋] [Fintype ι] [Group W] [Fintype W]
  [MulAction W ι] [MulSemiringAction W R] [Monoid K] [Monoid Δ] [One Tp] [Group Gp] [DecidableEq ι] {κ : K →* Δ} {a : A →+* 𝕋}
  {α : 𝕋 →+* R} {M : ℕ} {δ : ι → Rˣ} (L : FunctorialTaylorWilesLevel A R 𝕋 ι W K Δ Tp Gp κ a α M δ)

theorem map_congr {X Y : FiniteCoefficientModule A K} (f g : FiniteCoefficientModule.Hom X Y) (h : f.1 = g.1) (j : ℕ) (v : (L.C₁ X).X j) :
    (L.map₁ f).f j v = (L.map₁ g).f j v := by
  have : f = g := Subtype.ext h
  subst this; rfl

theorem map_zero' {X Y : FiniteCoefficientModule A K} (f : FiniteCoefficientModule.Hom X Y) (h : f.1 = 0) (j : ℕ) (v : (L.C₁ X).X j) :
    (L.map₁ f).f j v = 0 := by
  have h2 := L.add₁ f f j v
  have h3 := map_congr L ⟨f.1 + f.1, fun d v => by simp [f.2]⟩ f (by simp [h]) j v
  rw [h3] at h2
  simpa using h2

theorem smul_kill {Z : FiniteCoefficientModule A K} (x : A) (hx : ∀ z : Z.X, x • z = 0) (j : ℕ) (v : (L.C₁ Z).X j) :
    α (a x) • v = 0 := by
  rw [← L.smul₁ Z x j v]
  exact map_zero' L _ (by ext z; simp [hx]) j v


theorem map_ideal {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (φ : M →ₗ[R] N)
    (I : Ideal R) {v : M} (hv : v ∈ (I • ⊤ : Submodule R M)) : φ v ∈ (I • ⊤ : Submodule R N) := by
  refine Submodule.smul_induction_on hv (fun r hr n _ => ?_) (fun x y hx hy => ?_)
  · rw [map_smul]; exact Submodule.smul_mem_smul hr trivial
  · rw [map_add]; exact add_mem hx hy

omit [Fintype ι] [DecidableEq ι] [Fintype W] in
theorem act_elim {P : ι → R} (hP : ∀ (w : W) i, w • P i = P (w • i)) (hp : ∀ (w : W) l, w • (δ l : R) = δ (w • l))
    (w : W) {r : R} (hr : r ∈ diamondEliminationIdeal δ P) : w • r ∈ diamondEliminationIdeal δ P := by
  have : Ideal.map (MulSemiringAction.toRingHom W R w) (diamondEliminationIdeal δ P) ≤ diamondEliminationIdeal δ P := by
    rw [diamondEliminationIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
    apply Ideal.subset_span
    refine ⟨w • l, ?_⟩
    simp [MulSemiringAction.toRingHom_apply, smul_sub, hp, hP]
  exact this (Ideal.mem_map_of_mem _ hr)

theorem s_elim {P : ι → R} (hP : ∀ (w : W) i, w • P i = P (w • i)) (hN : ratioNormIdeal M δ ≤ diamondEliminationIdeal δ P) (w : W)
    {X : FiniteCoefficientModule A K} {j : ℕ} {v : (L.C₁ X).X j} (hv : L.InE P v) : L.InE P (L.s w X j v) := by
  unfold FunctorialTaylorWilesLevel.InE at *
  refine Submodule.smul_induction_on hv (fun r hr n _ => ?_) (fun x y hx hy => ?_)
  · have h1 := Submodule.smul_mono_left hN (L.s_smul w X j r n)
    have h2 : (w • r) • L.s w X j n ∈ (diamondEliminationIdeal δ P • ⊤ : Submodule R _) :=
      Submodule.smul_mem_smul (act_elim hP L.perm w hr) trivial
    simpa using add_mem h1 h2
  · rw [map_add]; exact add_mem hx hy

theorem nrm_inv {P : ι → R} (hN : ratioNormIdeal M δ ≤ diamondEliminationIdeal δ P) (w : W) (X : FiniteCoefficientModule A K) (j : ℕ) (v : (L.C₁ X).X j) :
    L.InE P (L.s w X j (L.nrm X j v) - L.nrm X j v) := by
  have e1 : L.s w X j (L.nrm X j v) = ∑ w', L.s w X j (L.s w' X j v) := by
    simp [FunctorialTaylorWilesLevel.nrm, map_sum]
  have e2 : L.nrm X j v = ∑ w', L.s (w * w') X j v := by
    rw [FunctorialTaylorWilesLevel.nrm, AddMonoidHom.finsetSum_apply]
    exact (Fintype.sum_equiv (Equiv.mulLeft w) _ _ (fun _ => rfl)).symm
  rw [e1, e2, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ (fun w' _ => Submodule.smul_mono_left hN (L.s_mul w w' X j v))


theorem kill_map {Z : FiniteCoefficientModule A K} {𝔫 : Ideal A} (hZ : ∀ x ∈ 𝔫, ∀ z : Z.X, x • z = 0) {r : R}
    (hr : r ∈ 𝔫.map (α.comp a)) (j : ℕ) (v : (L.C₁ Z).X j) : r • v = 0 := by
  induction hr using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, hn, rfl⟩ := hx
    exact smul_kill L n (hZ n hn) j v
  | zero => simp
  | add x y _ _ hx hy => rw [add_smul, hx, hy, add_zero]
  | smul s x _ hx => rw [smul_eq_mul, mul_smul, hx, smul_zero]

theorem mem_diamondAugmentationIdeal_smul_of_inE {Z : FiniteCoefficientModule A K} {𝔫 : Ideal A} (hZ : ∀ x ∈ 𝔫, ∀ z : Z.X, x • z = 0) {P : ι → R}
    (hP : ∀ i, P i ∈ 𝔫.map (α.comp a)) {j : ℕ} {v : (L.C₁ Z).X j} (hv : L.InE P v) :
    v ∈ (diamondAugmentationIdeal δ • ⊤ : Submodule R ((L.C₁ Z).X j)) := by
  refine Submodule.smul_induction_on hv (fun r hr n _ => ?_) (fun x y hx hy => add_mem hx hy)
  induction hr using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    rw [sub_smul, kill_map L hZ (hP l) j n, sub_zero]
    exact Submodule.smul_mem_smul (Ideal.subset_span ⟨l, rfl⟩) trivial
  | zero => simp
  | add x y _ _ hx hy => rw [add_smul]; exact add_mem hx hy
  | smul s x _ hx => rw [smul_eq_mul, mul_smul]; exact Submodule.smul_mem _ s hx

def smulInto (X : FiniteCoefficientModule A K) (N : Submodule A X.X) (hN : ∀ d, ∀ u ∈ N, X.act d u ∈ N) (n : A)
    (h : ∀ u : X.X, n • u ∈ N) : FiniteCoefficientModule.Hom X (X.sub N hN) :=
  ⟨LinearMap.codRestrict N (n • LinearMap.id) (fun u => h u), fun d u => by
    apply Subtype.ext
    show n • X.act d u = X.act d (n • u)
    rw [map_smul]⟩

theorem smul_range (X : FiniteCoefficientModule A K) (N : Submodule A X.X) (hN : ∀ d, ∀ u ∈ N, X.act d u ∈ N) {𝔫 : Ideal A}
    (h𝔫 : ∀ n ∈ 𝔫, ∀ u : X.X, n • u ∈ N) {r : R} (hr : r ∈ 𝔫.map (α.comp a)) (j : ℕ) (y : (L.C₁ X).X j) :
    r • y ∈ LinearMap.range ((L.map₁ (X.incl N hN)).f j) := by
  induction hr using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, hn, rfl⟩ := hx
    refine ⟨(L.map₁ (smulInto X N hN n (h𝔫 n hn))).f j y, ?_⟩
    rw [← L.comp₁, RingHom.comp_apply, ← L.smul₁ X n j y]
    exact map_congr L _ _ (by ext u; rfl) j y
  | zero => simp
  | add x y' _ _ hx hy => rw [add_smul]; exact add_mem hx hy
  | smul s x _ hx => rw [smul_eq_mul, mul_smul]; exact Submodule.smul_mem _ s hx

end ChangeOfWeight.DimensionShifting₂
end
end
section

open NormFunctor (ratioNormIdeal diamondAugmentationIdeal diamondEliminationIdeal)

noncomputable section
namespace ChangeOfWeight.DimensionShifting₂

section
variable {A K : Type} [CommRing A] [Monoid K]

def factorThroughInjection {X Y F : FiniteCoefficientModule A K} (f : FiniteCoefficientModule.Hom X Y) (hf : Function.Injective f.1) (π : FiniteCoefficientModule.Hom F Y)
    (S : Submodule A F.X) (h : ∀ m ∈ S, π.1 m ∈ LinearMap.range f.1) : S →ₗ[A] X.X :=
  (LinearEquiv.ofInjective f.1 hf).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (LinearMap.range f.1) (π.1 ∘ₗ S.subtype) (fun m => h m.1 m.2)

theorem factorThroughInjection_spec {X Y F : FiniteCoefficientModule A K} (f : FiniteCoefficientModule.Hom X Y) (hf : Function.Injective f.1) (π : FiniteCoefficientModule.Hom F Y)
    (S : Submodule A F.X) (h : ∀ m ∈ S, π.1 m ∈ LinearMap.range f.1) (m : S) :
    f.1 (factorThroughInjection f hf π S h m) = π.1 m.1 := by
  simp only [factorThroughInjection, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  exact congrArg Subtype.val ((LinearEquiv.ofInjective f.1 hf).apply_symm_apply _)

def factorHom {X Y F : FiniteCoefficientModule A K} (f : FiniteCoefficientModule.Hom X Y) (hf : Function.Injective f.1) (π : FiniteCoefficientModule.Hom F Y)
    (S : Submodule A F.X) (hS : ∀ d, ∀ u ∈ S, F.act d u ∈ S) (h : ∀ m ∈ S, π.1 m ∈ LinearMap.range f.1) :
    FiniteCoefficientModule.Hom (F.sub S hS) X :=
  ⟨factorThroughInjection f hf π S h, fun d m => hf (by
    have e1 := factorThroughInjection_spec f hf π S h ((F.sub S hS).act d m)
    have e2 := factorThroughInjection_spec f hf π S h m
    rw [f.2]
    erw [e1, e2, π.2]
    rfl)⟩

theorem fac_comp {X Y F : FiniteCoefficientModule A K} (f : FiniteCoefficientModule.Hom X Y) (hf : Function.Injective f.1) (π : FiniteCoefficientModule.Hom F Y)
    (S : Submodule A F.X) (hS : ∀ d, ∀ u ∈ S, F.act d u ∈ S) (h : ∀ m ∈ S, π.1 m ∈ LinearMap.range f.1) :
    f.1.comp (factorHom f hf π S hS h).1 = π.1.comp (F.incl S hS).1 := by
  ext m
  exact factorThroughInjection_spec f hf π S h m

end

end ChangeOfWeight.DimensionShifting₂
end
end
section

open NormFunctor (ratioNormIdeal diamondAugmentationIdeal diamondEliminationIdeal)

noncomputable section
namespace ChangeOfWeight.DimensionShifting₂

variable {A R 𝕋 ι W K Δ Tp Gp : Type} [CommRing A] [CommRing R] [CommRing 𝕋] [Fintype ι] [Group W] [Fintype W]
  [MulAction W ι] [MulSemiringAction W R] [Monoid K] [Monoid Δ] [One Tp] [Group Gp] [DecidableEq ι] {κ : K →* Δ} {a : A →+* 𝕋}
  {α : 𝕋 →+* R} {M : ℕ} {δ : ι → Rˣ} (L : FunctorialTaylorWilesLevel A R 𝕋 ι W K Δ Tp Gp κ a α M δ)

theorem nrm_nat {X Y : FiniteCoefficientModule A K} (f : FiniteCoefficientModule.Hom X Y) (j : ℕ) (v : (L.C₁ X).X j) :
    (L.map₁ f).f j (L.nrm X j v) = L.nrm Y j ((L.map₁ f).f j v) := by
  simp only [FunctorialTaylorWilesLevel.nrm, AddMonoidHom.finsetSum_apply, map_sum, L.s_nat]

theorem diamond_smul_top_le_elimI_sup_range {P : ι → R} {𝔫 : Ideal A} (hP : ∀ i, P i ∈ 𝔫.map (α.comp a)) (X : FiniteCoefficientModule A K)
    (N : Submodule A X.X) (hN : ∀ d, ∀ u ∈ N, X.act d u ∈ N) (h𝔫 : ∀ n ∈ 𝔫, ∀ u : X.X, n • u ∈ N) (j : ℕ) :
    (diamondAugmentationIdeal δ • ⊤ : Submodule R ((L.C₁ X).X j)) ≤
      (diamondEliminationIdeal δ P • ⊤ : Submodule R ((L.C₁ X).X j)) ⊔ LinearMap.range ((L.map₁ (X.incl N hN)).f j) := by
  have hd : diamondAugmentationIdeal δ ≤ diamondEliminationIdeal δ P ⊔ 𝔫.map (α.comp a) := by
    rw [diamondAugmentationIdeal, Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    have e : (δ l : R) - 1 = ((δ l : R) - 1 - P l) + P l := by ring
    show (δ l : R) - 1 ∈ _
    rw [e]
    exact add_mem (Ideal.mem_sup_left (Ideal.subset_span ⟨l, rfl⟩)) (Ideal.mem_sup_right (hP l))
  refine Submodule.smul_le.2 fun r hr n _ => ?_
  obtain ⟨e, he, p, hp, rfl⟩ := Submodule.mem_sup.1 (hd hr)
  rw [add_smul]
  exact add_mem (Submodule.mem_sup_left (Submodule.smul_mem_smul he trivial))
    (Submodule.mem_sup_right (smul_range L X N hN h𝔫 hp j n))

theorem kill_sup {P : ι → R} {Y : FiniteCoefficientModule A K} (ϖ : A) (c : ℕ) (hY : ∀ u : Y.X, ϖ ^ c • u = 0) (j : ℕ) :
    ((diamondEliminationIdeal δ P ⊔ Ideal.span {α (a ϖ) ^ c}) • ⊤ : Submodule R ((L.C₁ Y).X j)) ≤
      (diamondEliminationIdeal δ P • ⊤ : Submodule R ((L.C₁ Y).X j)) := by
  rw [Submodule.sup_smul]
  refine sup_le le_rfl (Submodule.smul_le.2 fun r hr n _ => ?_)
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hr
  have e : α (a ϖ) ^ c = α (a (ϖ ^ c)) := by simp [map_pow]
  rw [mul_smul, e, smul_kill L (ϖ ^ c) hY j n, smul_zero]
  exact zero_mem _

theorem map_fac {X Y F : FiniteCoefficientModule A K} (f : FiniteCoefficientModule.Hom X Y) (hf : Function.Injective f.1) (π : FiniteCoefficientModule.Hom F Y)
    (S : Submodule A F.X) (hS : ∀ d, ∀ u ∈ S, F.act d u ∈ S) (h : ∀ m ∈ S, π.1 m ∈ LinearMap.range f.1)
    (j : ℕ) (z : (L.C₁ (F.sub S hS)).X j) :
    (L.map₁ π).f j ((L.map₁ (F.incl S hS)).f j z) = (L.map₁ f).f j ((L.map₁ (factorHom f hf π S hS h)).f j z) := by
  rw [← L.comp₁, ← L.comp₁]
  exact map_congr L _ _ (fac_comp f hf π S hS h).symm j z

end ChangeOfWeight.DimensionShifting₂
end
end
section

open NormFunctor (ratioNormIdeal diamondAugmentationIdeal diamondEliminationIdeal)

noncomputable section
namespace ChangeOfWeight.DimensionShifting₂

section
variable {A R 𝕋 ι W K Δ Tp Gp : Type} [CommRing A] [CommRing R] [CommRing 𝕋] [Fintype ι] [Group W] [Fintype W]
  [MulAction W ι] [MulSemiringAction W R] [Monoid K] [Monoid Δ] [One Tp] [Group Gp] [DecidableEq ι] {κ : K →* Δ} {a : A →+* 𝕋}
  {α : 𝕋 →+* R} {M : ℕ} {δ : ι → Rˣ} (L : FunctorialTaylorWilesLevel A R 𝕋 ι W K Δ Tp Gp κ a α M δ)

theorem exists_pr_sub_map_eq_zero_of_norm {P : ι → R} {𝔫 : Ideal A} (hP : ∀ i, P i ∈ 𝔫.map (α.comp a)) {X Y Z : FiniteCoefficientModule A K}
    (f : FiniteCoefficientModule.Hom X Y) (g : FiniteCoefficientModule.Hom Y Z) (hs : FiniteCoefficientModule.IsShortExact₂ f g) (hYtr : ∀ x ∈ L.tr, ∀ u : Y.X, x • u = 0) (hZ : ∀ x ∈ 𝔫, ∀ z : Z.X, x • z = 0) (j : ℕ)
    (u : (L.C₁ Y).X j) (hu : L.InE P ((L.map₁ g).f j (L.nrm Y j u))) :
    ∃ u₀, L.pr Y j (u - (L.map₁ f).f j u₀) = 0 := by
  rw [nrm_nat] at hu
  have h1 := mem_diamondAugmentationIdeal_smul_of_inE L hZ hP hu
  have h2 : L.inc Z j (L.pr Z j ((L.map₁ g).f j u)) = 0 := by
    rw [L.inclusionProj, Submodule.Quotient.mk_eq_zero]
    simpa [FunctorialTaylorWilesLevel.nrm] using h1
  have h3 := L.inc_inj Z j ⊥ _ (by rw [h2]; exact zero_mem _)
  rw [Ideal.map_bot, Submodule.bot_smul, Submodule.mem_bot, L.auxiliary_compatibility] at h3
  have h4 : L.pr Y j u ∈ LinearMap.range ((L.map₀ f).f j) := by
    rw [(L.exact₀ f g hs hYtr j).2.2]; exact h3
  obtain ⟨t, ht⟩ := h4
  obtain ⟨u₀, rfl⟩ := L.projSurjective X j t
  refine ⟨u₀, ?_⟩
  rw [map_sub, L.auxiliary_compatibility, ht, sub_self]

theorem exists_lift_pr_eq_zero {Y F : FiniteCoefficientModule A K} (π : FiniteCoefficientModule.Hom F Y) (hπ : Function.Surjective π.1)
    (hFtr : ∀ x ∈ L.tr, ∀ u : F.X, x • u = 0) (j : ℕ) (u₁ : (L.C₁ Y).X j)
    (hpr : L.pr Y j u₁ = 0) : ∃ ũ, (L.map₁ π).f j ũ = u₁ ∧ L.pr F j ũ = 0 := by
  have ks := ses_incl_ker_of_surjective π hπ
  obtain ⟨ũ₀, hũ₀⟩ := (L.exact₁ _ π ks hFtr j).2.1 u₁
  have hk : L.pr F j ũ₀ ∈ LinearMap.range ((L.map₀ (F.incl _ (ker_stable π))).f j) := by
    rw [(L.exact₀ _ π ks hFtr j).2.2, LinearMap.mem_ker, ← L.auxiliary_compatibility, hũ₀, hpr]
  obtain ⟨t, ht⟩ := hk
  obtain ⟨t', rfl⟩ := L.projSurjective _ j t
  refine ⟨ũ₀ - (L.map₁ (F.incl _ (ker_stable π))).f j t', ?_, ?_⟩
  · have h0 : (L.map₁ π).f j ((L.map₁ (F.incl _ (ker_stable π))).f j t') = 0 := by
      rw [← LinearMap.mem_ker, ← (L.exact₁ _ π ks hFtr j).2.2]; exact ⟨t', rfl⟩
    rw [map_sub, h0, sub_zero, hũ₀]
  · rw [map_sub, L.auxiliary_compatibility, ht, sub_self]
end

end ChangeOfWeight.DimensionShifting₂
end
end
section

open NormFunctor (ratioNormIdeal diamondAugmentationIdeal diamondEliminationIdeal)

noncomputable section
namespace ChangeOfWeight.DimensionShifting₂

theorem stepB (hInv : T.FreeCoefficientInvariantsAreNorms) {A R 𝕋 ι W K Δ Tp Gp : Type} [CommRing A] [IsLocalRing A] [CommRing R] [CommRing 𝕋]
    [Fintype ι] [Group W] [Fintype W] [MulAction W ι] [MulSemiringAction W R] [Monoid K] [Monoid Δ] [One Tp] [Group Gp]
    [DecidableEq ι] {κ : K →* Δ} {a : A →+* 𝕋} {α : 𝕋 →+* R} {l n : ℕ} {δ : ι → Rˣ}
    (L : FunctorialTaylorWilesLevel A R 𝕋 ι W K Δ Tp Gp κ a α (l ^ n) δ) {P : ι → R} {𝔫 𝔟 : Ideal A} {ϖ : A} {v r b c : ℕ}
    (hl : l.Prime) (hδ : ∀ i, (δ i : R) ^ l ^ n = 1) (hPw : ∀ (w : W) i, w • P i = P (w • i))
    (hN : ratioNormIdeal (l ^ n) δ ≤ diamondEliminationIdeal δ P) (hfin : Finite (A ⧸ 𝔟)) (h𝔟m : 𝔟 ≤ IsLocalRing.maximalIdeal A)
    (htr : L.tr ≤ 𝔟)
    (h𝔫m : 𝔫 ≤ IsLocalRing.maximalIdeal A)
    (hFilt : Nonempty (NormFunctor.Filt (𝔫.map (Ideal.Quotient.mk 𝔟)) (Ideal.Quotient.mk 𝔟 ϖ) v r b)) (hc : c + r * v ≤ b)
    (hP : ∀ i, P i ∈ 𝔫.map (α.comp a)) {X Y F : FiniteCoefficientModule A K} (f : FiniteCoefficientModule.Hom X Y) (hf : Function.Injective f.1)
    (hYϖ : ∀ u : Y.X, ϖ ^ c • u = 0) (h𝔫Y : ∀ x ∈ 𝔫, ∀ y : Y.X, x • y ∈ LinearMap.range f.1)
    (π : FiniteCoefficientModule.Hom F Y) (hπ : Function.Surjective π.1) (hFr : F.Fr 𝔟) (hF𝔟 : ∀ x ∈ 𝔟, ∀ u : F.X, x • u = 0)
    (hP1 : ∀ i j (u : (L.C₁ F).X j), (1 + P i) ^ l ^ n • u = u)
    (j : ℕ) (u₁ : (L.C₁ Y).X j) (hpr : L.pr Y j u₁ = 0) :
    ∃ y', L.InE P (L.nrm Y j u₁ - (L.map₁ f).f j (L.nrm X j y')) := by
  obtain ⟨ũ, hũπ, hũpr⟩ := exists_lift_pr_eq_zero L π hπ (fun x hx => hF𝔟 x (htr hx)) j u₁ hpr
  have hdia : L.nrm F j ũ ∈ (diamondAugmentationIdeal δ • ⊤ : Submodule R _) := by
    rw [← Submodule.Quotient.mk_eq_zero]
    have e := L.inclusionProj F j ũ
    rw [hũpr, map_zero] at e
    simpa [FunctorialTaylorWilesLevel.nrm] using e.symm
  have hN' := smul_stable F 𝔫
  have h𝔫N : ∀ x ∈ 𝔫, ∀ u : F.X, x • u ∈ (𝔫 • ⊤ : Submodule A F.X) :=
    fun x hx u => Submodule.smul_mem_smul hx trivial
  obtain ⟨e, he, m, ⟨x, rfl⟩, hem⟩ := Submodule.mem_sup.1 (diamond_smul_top_le_elimI_sup_range L hP F _ hN' h𝔫N j hdia)
  have hinv : ∀ w, L.InE P (L.s w F j ((L.map₁ (F.incl _ hN')).f j x) - (L.map₁ (F.incl _ hN')).f j x) := by
    intro w
    have ex : (L.map₁ (F.incl _ hN')).f j x = L.nrm F j ũ - e := by rw [← hem]; abel
    rw [ex, map_sub]
    have h1 := nrm_inv L hN w F j ũ
    have h2 := s_elim L hPw hN w he
    unfold FunctorialTaylorWilesLevel.InE at *
    have ey : L.s w F j (L.nrm F j ũ) - L.s w F j e - (L.nrm F j ũ - e) =
        (L.s w F j (L.nrm F j ũ) - L.nrm F j ũ) - L.s w F j e + e := by abel
    rw [ey]
    exact add_mem (sub_mem h1 h2) he
  obtain ⟨y, hy⟩ := hInv A R 𝕋 ι W K Δ Tp Gp κ a α l n δ L P 𝔫 𝔟 ϖ v r b c hl hfin h𝔟m htr hFilt hc h𝔫m hP hPw hN hδ
    F hFr hP1 _ hN' rfl j x hinv
  have hfac : ∀ m ∈ (𝔫 • ⊤ : Submodule A F.X), π.1 m ∈ LinearMap.range f.1 := by
    intro m hm
    refine Submodule.smul_induction_on hm (fun r hr n _ => ?_) (fun x y hx hy => ?_)
    · rw [map_smul]; exact h𝔫Y r hr _
    · rw [map_add]; exact add_mem hx hy
  refine ⟨(L.map₁ (factorHom f hf π _ hN' hfac)).f j y, ?_⟩
  have hmap := kill_sup L ϖ c hYϖ j (map_ideal ((L.map₁ π).f j) _ hy)
  rw [map_sub, map_fac L f hf π _ hN' hfac j (L.nrm _ j y), nrm_nat L (factorHom f hf π _ hN' hfac)] at hmap
  have hπN : L.nrm Y j u₁ = (L.map₁ π).f j e + (L.map₁ π).f j ((L.map₁ (F.incl _ hN')).f j x) := by
    rw [← map_add, hem, nrm_nat, hũπ]
  unfold FunctorialTaylorWilesLevel.InE
  rw [hπN, add_sub_assoc]
  exact add_mem (map_ideal _ _ he) hmap

end ChangeOfWeight.DimensionShifting₂
end
end
