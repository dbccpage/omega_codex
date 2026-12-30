import Gln.Results.AllFields.RestrictedTensorProducts.Statement

set_option autoImplicit false

open NumberField Filter Matrix PiTensorProduct Module
open scoped TensorProduct Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.FlathDecomposition
open RamanujanSelberg AutomorphicRepresentation
open LocalCorrespondence (lf)
open LanglandsQuotient (IsGKSubmodule)

section
variable {O X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
def Simple (a : O → End ℂ X) : Prop := Nontrivial X ∧ ∀ U : Submodule ℂ X, (∀ o, ∀ x ∈ U, a o x ∈ U) → U = ⊥ ∨ U = ⊤
def IsEquivariant₂ (b : O → End ℂ Y) (a : O → End ℂ X) (f : Y →ₗ[ℂ] X) : Prop := ∀ o y, f (b o y) = a o (f y)
def Schur (b : O → End ℂ Y) : Prop := ∀ f, IsEquivariant₂ b b f → ∃ c : ℂ, ∀ y, f y = c • y
def Occurs (b : O → End ℂ Y) (a : O → End ℂ X) : Prop := ∃ f, f ≠ 0 ∧ IsEquivariant₂ b a f
def Joint {ι : Type} {O : ι → Type} (a : ∀ i, O i → End ℂ X) : Prop :=
  (∀ i j, i ≠ j → ∀ o o', Commute (a i o) (a j o')) ∧ Simple fun p : Σ i, O i => a p.1 p.2
abbrev Subquotient₂ (W V : Submodule ℂ X) := V ⧸ W.submoduleOf V
def Induces (W V : Submodule ℂ X) (D : O → X → X) (A : O → End ℂ (Subquotient₂ W V)) : Prop :=
  ∀ o (f : V), ∃ h : D o f.1 ∈ V, A o (Submodule.mkQ _ f) = Submodule.mkQ _ ⟨D o f.1, h⟩
end
def AllOne (P : ∀ (O Y : Type) [AddCommGroup Y] [Module ℂ Y], (O → End ℂ Y) → Prop) : Prop :=
  ∀ (O Y : Type) [AddCommGroup Y] [Module ℂ Y] b, P O Y b
def AllFam (P : ∀ (ι X : Type) (O Y : ι → Type) [AddCommGroup X] [Module ℂ X] [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)],
    (∀ i, O i → End ℂ X) → (∀ i, O i → End ℂ (Y i)) → (∀ i, Y i) → Prop) : Prop :=
  ∀ (ι X : Type) (O Y : ι → Type) [AddCommGroup X] [Module ℂ X] [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)] a b e,
    Joint a → (∀ i, Simple (b i) ∧ Schur (b i)) → P ι X O Y a b e
def Density : Prop := AllOne fun O Y _ _ b => Simple b → Schur b → ∀ (s : Finset Y) (f : End ℂ Y),
  ∃ α : FreeAlgebra ℂ O, ∀ y ∈ s, FreeAlgebra.lift ℂ b α y = f y
def DixmierSchurLemma : Prop := AllOne fun _ Y _ _ b => Simple b → Module.rank ℂ Y ≤ Cardinal.aleph0 → Schur b
def Isotypic : Prop := ∀ (ι X Y : Type) (O : ι → Type) [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  (a : ∀ i, O i → End ℂ X) (i : ι) (b : O i → End ℂ Y), Joint a → Simple b → Occurs b (a i) →
  ∃ (J : Type) (E : X ≃ₗ[ℂ] (J →₀ Y)), ∀ o x j, E (a i o x) j = b o (E x j)
def PureVector : Prop := AllFam fun _ X O Y _ _ _ _ a b e => (∀ i, Occurs (b i) (a i)) → ∀ K : ∀ i, Set (O i),
  (∀ᶠ i in cofinite, ∀ y, (∀ k ∈ K i, b i k y = y) → ∃ c : ℂ, y = c • e i) → (∀ x, ∀ᶠ i in cofinite, ∀ k ∈ K i, a i k x = x) →
  ∃ (x : X) (e' : ∀ i, Y i), x ≠ 0 ∧ (∀ᶠ i in cofinite, e' i = e i) ∧ ∀ i, ∃ f, IsEquivariant₂ (b i) (a i) f ∧ f (e' i) = x
def Build : Prop := AllFam fun _ X _ Y _ _ _ _ a b e => ∀ x : X, x ≠ 0 → (∀ i, ∃ f, IsEquivariant₂ (b i) (a i) f ∧ f (e i) = x) →
  ∃ m : MultilinearMap ℂ Y X, m e = x ∧ ∀ y i o, m (Function.update y i (b i o (y i))) = a i o (m y)
def Bijective : Prop := AllFam fun _ X _ Y _ _ _ _ a b e => ∀ m : MultilinearMap ℂ Y X, m e ≠ 0 →
  (∀ y i o, m (Function.update y i (b i o (y i))) = a i o (m y)) →
  (restricted e).map (lift m) = ⊤ ∧ ∀ t ∈ restricted e, lift m t = 0 → t = 0

def ForAllArchimedeanLocalFields (P : ∀ (𝕜 : Type) [RCLike 𝕜] (_ : ℕ), Prop) : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ), P 𝕜 n
def IsMod {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (Q : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)) : Prop := IsGKSubmodule Q ∧
  ∀ f ∈ Q, SmoothAt (.id _) f ∧ FiniteDimensional ℂ (Submodule.span ℂ {f' | ∃ k ∈ UnitaryMatrices n 𝕜, f' = rt k f})
def LocalInf : Prop := ForAllArchimedeanLocalFields fun 𝕜 _ n => (∀ N Q : Submodule ℂ (GL (Fin n) 𝕜 → ℂ), IsMod Q → IsGKSubmodule N → N ≤ Q →
    ∃ b, Induces N Q (act (.id _)) b) ∧
  ∀ (c : IrreducibleGKModule 𝕜 n) b, Induces c.N c.Q (act (.id _)) b → Simple b ∧ Module.rank ℂ (Subquotient₂ c.N c.Q) ≤ Cardinal.aleph0
def Lift : Prop := ForAllArchimedeanLocalFields fun 𝕜 _ n => ∀ (H : Type) [Group H] (j : GL (Fin n) 𝕜 →* H) W V N Q a b, W ≤ V → N ≤ Q →
  Induces W V (act j) a → Induces N Q (act (.id _)) b → (HasNonzeroGKModuleMap j W V N Q ↔ Occurs b a)
def Compose : Prop := ForAllArchimedeanLocalFields fun 𝕜 _ n => ∀ (H : Type) [Group H] (j : GL (Fin n) 𝕜 →* H) (W V : Submodule ℂ (H → ℂ)) N M (c : IrreducibleGKModule 𝕜 n),
  (∀ o, ∀ φ ∈ W, act j o φ ∈ W) → HasNonzeroGKModuleMap (.id _) c.N c.Q N M → HasNonzeroGKModuleMap j W V c.N c.Q → HasNonzeroGKModuleMap j W V N M
def Symmetric : Prop := ForAllArchimedeanLocalFields fun 𝕜 _ n => ∀ c c' : IrreducibleGKModule 𝕜 n, HasNonzeroGKModuleMap (.id _) c'.N c'.Q c.N c.Q → HasNonzeroGKModuleMap (.id _) c.N c.Q c'.N c'.Q
def IrreducibleQuotientUnique : Prop := ForAllArchimedeanLocalFields fun 𝕜 _ n => ∀ (c c' : IrreducibleGKModule 𝕜 n) (M : Set (GL (Fin n) 𝕜 → ℂ)) (P : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)), IsMod P →
  LanglandsQuotient.OneQuot (P : Set (GL (Fin n) 𝕜 → ℂ)) → LanglandsQuotient.IsQuot (P : Set (GL (Fin n) 𝕜 → ℂ)) M → HasNonzeroGKModuleMap (.id _) c.N c.Q ⊥ M → HasNonzeroGKModuleMap (.id _) c'.N c'.Q ⊥ P → HasNonzeroGKModuleMap (.id _) c.N c.Q c'.N c'.Q

def ForAllNumberFields (P : ∀ (F : Type) [Field F] [NumberField F] (_ : ℕ), Prop) : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), P F n
section
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
variable (n) in
def Op : Place F → Type
  | .inl v => GL (Fin n) (v.adicCompletion F)
  | .inr (.inl _) => UnitaryMatrices n ℝ ⊕ Matrix (Fin n) (Fin n) ℝ
  | .inr (.inr _) => UnitaryMatrices n ℂ ⊕ Matrix (Fin n) (Fin n) ℂ
def globalOperatorAction : ∀ p : Place F, Op n p → AdelicFunction F n → AdelicFunction F n
  | .inl v => fun g => rt (finitePlaceEmbedding v g)
  | .inr (.inl w) => act (realPlaceEmbedding₂ w)
  | .inr (.inr w) => act (complexPlaceAdelicEmbedding w)
def Parts (h : GL (Fin n) (FiniteAdeleRingOf F)) (g : ∀ v : Pl F, GL (Fin n) (v.adicCompletion F)) : Prop := ∀ v a b, (g v).val a b = h.val a b v
end
def LocalFin : Prop := ForAllNumberFields fun F _ _ n => ∀ (v : Pl F) (σ : LocalCorrespondence.Irr (lf v) n), Simple (fun g => σ.π g) ∧ Schur (fun g => σ.π g) ∧
  ∀ y y' : σ.V, (∀ k ∈ KO v n, σ.π k y = y) → (∀ k ∈ KO v n, σ.π k y' = y') → y ≠ 0 → ∃ a : ℂ, y' = a • y
def Approx : Prop := ForAllNumberFields fun F _ _ n => (∀ φ : AdelicFunction F n, SmFin φ → ∀ᶠ v in cofinite, ∀ k ∈ KO v n, rt (finitePlaceEmbedding v k) φ = φ) ∧
  ∀ h : GL (Fin n) (FiniteAdeleRingOf F), (∃ g, Parts h g) ∧ ∀ g, Parts h g → (∀ᶠ v in cofinite, g v ∈ KO v n) ∧ ∀ φ : AdelicFunction F n, SmFin φ →
    ∃ S : Finset (Pl F), ∀ l : List (Pl F), l.Nodup → (∀ v ∈ S, v ∈ l) → rt (finiteAdelicInclusion h) φ = rt (l.map fun v => finitePlaceEmbedding v (g v)).prod φ
def Restrict : Prop := ForAllNumberFields fun F _ _ n => (∀ (v : Pl F) g, ∃ h : GL (Fin n) (FiniteAdeleRingOf F), finiteAdelicInclusion h = finitePlaceEmbedding v g ∧ Parts h (Pi.mulSingle v g)) ∧
  (AtInf (F := F) (n := n) fun 𝕜 _ j => ∀ k ∈ UnitaryMatrices n 𝕜, ∃ κ ∈ UnitaryMatrices n (InfiniteAdeleSpace F), j k = jArch κ) ∧
  (∀ P, AtInf (F := F) (n := n) P → (∀ w, P ℝ (realPlaceEmbedding₂ w)) ∧ ∀ w, P ℂ (complexPlaceAdelicEmbedding w)) ∧
  ∀ U : Submodule ℂ (AdelicFunction F n), Stable U → ∀ p o, ∀ φ ∈ U, globalOperatorAction p o φ ∈ U
def Generate : Prop := ForAllNumberFields fun F _ _ n => ∀ R : AdelicFunction F n → AdelicFunction F n → Prop, (∀ φ ψ, R φ ψ → SmFin φ ∧ SmFin ψ ∧ ∀ p o, R (globalOperatorAction p o φ) (globalOperatorAction p o ψ)) →
  ∀ φ ψ, R φ ψ → (AtInf fun _ _ j => ∀ X, R (lie j X φ) (lie j X ψ)) ∧ (∀ k ∈ UnitaryMatrices n (InfiniteAdeleSpace F), R (rt (jArch k) φ) (rt (jArch k) ψ)) ∧
    ∀ h, R (rt (finiteAdelicInclusion h) φ) (rt (finiteAdelicInclusion h) ψ)
def Global : Prop := ForAllNumberFields fun F _ _ n => ∀ π : Rep F n, ∃ a : ∀ p, Op n p → End ℂ (Subquotient₂ π.W π.V), (∀ p, Induces π.W π.V (globalOperatorAction p) (a p)) ∧ Joint a
def Transport : Prop := ForAllNumberFields fun F _ _ n => ∀ π π' : Rep F n, π'.IsoTo π.W π.V → (∀ v (σ : LocalCorrespondence.Irr (lf v) n), π.Loc v σ.π → π'.Loc v σ.π) ∧
  AtInf fun _ _ j => (∀ M, π.Receives j M → π'.Receives j M) ∧ ∀ N Q, IsGKSubmodule Q → N ≤ Q → HasNonzeroGKModuleMap j π.W π.V N Q → HasNonzeroGKModuleMap j π'.W π'.V N Q
def OfProduct : Prop := ForAllNumberFields fun F _ _ n => ∀ (π : Rep F n) (c : Components F n) e T, c.IsProduct π e T → c.HasLocalComponents π
def Standard : Prop := ForAllNumberFields fun F _ _ n =>
  (∀ (w : RealPlace F) (a : Representation ℂ (ArchimedeanLanglandsParameter.W w.1.embedding) (Fin n → ℂ)) M, ArchimedeanLanglandsParameter.IsRealParameterOf (· = M) a → (∃ P : Submodule ℂ (GL (Fin n) ℝ → ℂ), IsMod P ∧ M = P) ∧
    ∀ π : Rep F n, π.Receives (realPlaceEmbedding₂ w) M → ∃ c : IrreducibleGKModule ℝ n, HasNonzeroGKModuleMap (realPlaceEmbedding₂ w) π.W π.V c.N c.Q) ∧
  ∀ (w : ComplexPlace F) (a : Representation ℂ (ArchimedeanLanglandsParameter.W w.1.embedding) (Fin n → ℂ)) M, ArchimedeanLanglandsParameter.IsComplexParameterOf (· = M) a → (∃ P : Submodule ℂ (GL (Fin n) ℂ → ℂ), IsMod P ∧ M = P) ∧
    ∀ π : Rep F n, π.Receives (complexPlaceAdelicEmbedding w) M → ∃ c : IrreducibleGKModule ℂ n, HasNonzeroGKModuleMap (complexPlaceAdelicEmbedding w) π.W π.V c.N c.Q
def RecIso : Prop := ForAllNumberFields fun F _ _ n => ∀ rec (π : Rep F n) φ, π.Rec rec φ → (∀ φ', φ.Iso φ' → π.Rec rec φ') ∧
  (∀ w : RealPlace F, ArchimedeanLanglandsParameter.IsRealParameterOf (π.Receives (realPlaceEmbedding₂ w)) (φ.inf w.1.embedding)) ∧ ∀ w : ComplexPlace F, ArchimedeanLanglandsParameter.IsComplexParameterOf (π.Receives (complexPlaceAdelicEmbedding w)) (φ.inf w.1.embedding)
def Project : Prop := ForAllNumberFields fun F _ _ n => ∀ π : Rep F n,
  (∀ w (c : IrreducibleGKModule ℝ n) N Q, IsMod Q → IsGKSubmodule N → N ≤ Q → HasNonzeroGKModuleMap (realPlaceEmbedding₂ w) π.W π.V c.N c.Q → HasNonzeroGKModuleMap (realPlaceEmbedding₂ w) π.W π.V N Q → HasNonzeroGKModuleMap (.id _) c.N c.Q N Q) ∧
  ∀ w (c : IrreducibleGKModule ℂ n) N Q, IsMod Q → IsGKSubmodule N → N ≤ Q → HasNonzeroGKModuleMap (complexPlaceAdelicEmbedding w) π.W π.V c.N c.Q → HasNonzeroGKModuleMap (complexPlaceAdelicEmbedding w) π.W π.V N Q → HasNonzeroGKModuleMap (.id _) c.N c.Q N Q
def Product : Prop := ForAllNumberFields fun F _ _ n => ∀ (π : Rep F n) (c : Components F n), c.HasLocalComponents π →
  (∃ e, c.Spherical e) ∧ ∀ e, c.Spherical e → ∃ T, c.IsProduct π e T
def Determined : Prop := ForAllNumberFields fun F _ _ n => ∀ (π π' : Rep F n) (c : Components F n) e T T', c.IsProduct π e T → c.IsProduct π' e T' →
  π'.IsoTo π.W π.V

def AsPure : Prop := Density → Isotypic → PureVector
def AsBijective : Prop := Density → Bijective
def AsGlobal : Prop := Restrict → Generate → Global
def AsTransport : Prop := Restrict → Transport ∧ OfProduct
def AsQuotient : Prop := LocalInf → Lift → Compose ∧ Symmetric ∧ IrreducibleQuotientUnique
def AsProject : Prop := Isotypic → LocalInf → Lift → Global → Project
def AsProduct : Prop := DixmierSchurLemma → Isotypic → PureVector → Build → Bijective → LocalInf → Lift → LocalFin → Approx → Global → Product
def AsDetermined : Prop := LocalInf → Restrict → Generate → Global → Determined

end MainClauses.ArithmeticGeometry.FlathDecomposition
