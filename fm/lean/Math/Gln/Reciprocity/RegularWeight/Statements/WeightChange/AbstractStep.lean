import Gln.Reciprocity.RegularWeight.Statements.WeightChange.EulerLengths
section

noncomputable section
namespace ChangeOfWeight

section
variable {T : Type} [CommRing T] {Ob : Type 1}
def DeltaFunctor.Sup (𝒦 : DeltaFunctor T Ob) (P : Ideal T) [P.IsPrime] (a : Ob) : Prop := ∃ j, lgP P (𝒦.K j a) ≠ 0
def Good (𝒦 : DeltaFunctor T Ob) (V : Ob) (m : Ideal T) (δ : ℕ) : Prop :=
  ∃ (ξ : Ideal T) (_ : ξ.IsPrime), ξ ≤ m ∧ (δ : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ ξ) ∧ 𝒦.Fin ξ V ∧ 𝒦.chi ξ V ≠ 0
def ClAt (𝒦 : DeltaFunctor T Ob) (Di V : Ob) (m : Ideal T) : Prop :=
  ∀ (ξ : Ideal T) (_ : ξ.IsPrime), ξ ≤ m → ∀ j, lgP ξ (𝒦.K j Di) = lgP ξ (𝒦.K j V)
def IsFiniteKilledBy (𝒦 : DeltaFunctor T Ob) (I : Ideal T) (a : Ob) : Prop :=
  IsNoetherianRing (T ⧸ I) ∧ ∀ j, Module.Finite T (𝒦.K j a) ∧ ∀ f ∈ I, ∀ v : 𝒦.K j a, f • v = 0
def Kills (𝒦 : DeltaFunctor T Ob) (x : T) (a : Ob) : Prop := ∀ j (v : 𝒦.K j a), x • v = 0
end

namespace T
def WeightStepPrimeLift : Prop := ∀ (T : Type) [CommRing T] (Ob : Type 1) (𝒦 : DeltaFunctor T Ob) (I : Ideal T) (D D₀ V₀ : Ob) (x₀ : T)
  (m₀ : Ideal T) [m₀.IsPrime] (δ : ℕ), IsFiniteKilledBy 𝒦 I D → 𝒦.SesX x₀ D D₀ → Kills 𝒦 x₀ D₀ → ClAt 𝒦 D₀ V₀ m₀ →
  Good 𝒦 V₀ m₀ δ → ∃ (Z : Ideal T) (_ : Z.IsPrime), Z ≤ m₀ ∧ x₀ ∉ Z ∧ 𝒦.Fin Z D ∧ 𝒦.chi Z D ≠ 0 ∧
    ((δ + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ Z)
def WeightStepSpecialization : Prop := ∀ (T : Type) [CommRing T] (Ob : Type 1) (𝒦 : DeltaFunctor T Ob) (I : Ideal T) (D D₁ V₁ : Ob) (x₁ : T)
  (m₁ : Ideal T) [m₁.IsPrime] (δ : ℕ) (Z : Ideal T) [Z.IsPrime], IsFiniteKilledBy 𝒦 I D → IsFiniteKilledBy 𝒦 I D₁ → 𝒦.SesX x₁ D D₁ →
  Kills 𝒦 x₁ D₁ → ClAt 𝒦 D₁ V₁ m₁ → Z ≤ m₁ → x₁ ∈ m₁ → x₁ ∉ Z → 𝒦.Fin Z D → 𝒦.chi Z D ≠ 0 →
  ((δ + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ Z) →
  (∀ (Q : Ideal T) (_ : Q.IsPrime), Z ≤ Q → Q ≤ m₁ → x₁ ∈ Q →
    (∀ Q' : Ideal T, Q'.IsPrime → Z ⊔ Ideal.span {x₁} ≤ Q' → Q' ≤ Q → Q' = Q) →
    ringKrullDim (T ⧸ Q) + 1 = ringKrullDim (T ⧸ Z)) →
  (∀ (P : Ideal T) (_ : P.IsPrime), I ≤ P → P ≤ m₁ → x₁ ∉ P → 𝒦.Fin P D → 𝒦.chi P D ≠ 0 →
    ((δ + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (T ⧸ P) → P = Z) →
  (∀ (P : Ideal T) (_ : P.IsPrime), P ≤ m₁ → x₁ ∈ P → 𝒦.Sup P V₁ → ringKrullDim (T ⧸ P) ≤ (δ : WithBot ℕ∞)) →
  Good 𝒦 V₁ m₁ δ
end T
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ]
inductive Gen (S : ProfiniteCoefficientModule A Δ → Prop) : ProfiniteCoefficientModule A Δ → Prop
  | base {M : ProfiniteCoefficientModule A Δ} : S M → Gen S M
  | mid {M N P : ProfiniteCoefficientModule A Δ} : ProfiniteCoefficientModule.ShortExactExists M N P → Gen S M → Gen S P → Gen S N
  | left {M N P : ProfiniteCoefficientModule A Δ} : ProfiniteCoefficientModule.ShortExactExists M N P → Gen S N → Gen S P → Gen S M
  | right {M N P : ProfiniteCoefficientModule A Δ} : ProfiniteCoefficientModule.ShortExactExists M N P → Gen S M → Gen S N → Gen S P
end

def FinDat {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
    (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (p : ℕ) (N : ProfiniteCoefficientModule A Δ) : Prop :=
  ∃ (F Q : ProfiniteCoefficientModule A Δ) (ι : ProfiniteCoefficientModule.Hom F N) (π : ProfiniteCoefficientModule.Hom N Q) (ϖ : A) (a h e : ℕ) (ψ : 𝔇.Gp → (F.X →ₗ[A] N.X)),
    ProfiniteCoefficientModule.Ses ι π ∧ Module.Finite A Q.X ∧ h < a ∧ 0 < e ∧ (∃ v : Aˣ, u = ϖ ^ h * v) ∧
    (∀ x : N.X, ϖ • x = 0 → x = 0) ∧
    (∃ w : Aˣ, ((p : ℕ) : A) = ϖ ^ e * w) ∧
    (∀ k k' g, 𝔇.cls k = 1 → 𝔇.cls k' = 1 →
      ψ (𝔇.emb k * g * 𝔇.emb k') = (N.act k).comp ((ψ g).comp (F.act k'))) ∧
    {x : 𝔇.Gp ⧸ 𝔇.IwG | ψ x.out ≠ 0}.Finite ∧
    (∀ g, (∀ δ, 𝔇.cls δ = t → 𝔇.emb δ ≠ g) → ψ g = 0) ∧
    (∀ δ, 𝔇.cls δ = t → (N.act δ).comp ι.1 = ϖ ^ a • ψ (𝔇.emb δ)) ∧
    (∀ i, ∃ k, ∀ g, ∀ x ∈ F.F k, ψ g x ∈ N.F i)

structure LocFam (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] (Tp : Type) [One Tp] (U : Ultrafilter ℕ)
    (𝔇 : PatchedFunctor A Δ Tp U) (t₀ : Tp) (u : A) (p : ℕ) : Type 2 where
  D : ProfiniteCoefficientModule A Δ
  σ : ℕ → A
  x₀ : A
  x₁ : A
  D₀ : ProfiniteCoefficientModule A Δ
  D₁ : ProfiniteCoefficientModule A Δ
  V₀ : ProfiniteCoefficientModule A Δ
  V₁ : ProfiniteCoefficientModule A Δ
  ι : Type
  Bad : ι → ProfiniteCoefficientModule A Δ
  bad₀ : ι → Prop
  bad₁ : ι → Prop
  Dk : ℕ → ProfiniteCoefficientModule A Δ
  Vc : ℕ → ProfiniteCoefficientModule A Δ
  fib₀ : ProfiniteCoefficientModule.IsCokernelOfSmul x₀ D D₀
  fib₁ : ProfiniteCoefficientModule.IsCokernelOfSmul x₁ D D₁
  fibre_cokernel : ∀ k, ProfiniteCoefficientModule.IsCokernelOfSmul (σ k) D (Dk k)
  finD : FinDat 𝔇 t₀ u p D
  cl₀ : ∃ K, ProfiniteCoefficientModule.ShortExactExists K D₀ V₀ ∧ Gen (fun M => SmallSl 𝔇 t₀ u p M ∨ ∃ i, bad₀ i ∧ M = Bad i) K
  cl₁ : ∃ K, ProfiniteCoefficientModule.ShortExactExists K D₁ V₁ ∧ Gen (fun M => SmallSl 𝔇 t₀ u p M ∨ ∃ i, bad₁ i ∧ M = Bad i) K
  classicality₃ : ∀ k, ∃ K, ProfiniteCoefficientModule.ShortExactExists K (Dk k) (Vc k) ∧ Gen (fun M => SmallSl 𝔇 t₀ u p M) K

structure LocFamR (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] (Tp : Type) [One Tp] (U : Ultrafilter ℕ)
    (𝔇 : PatchedFunctor A Δ Tp U) (t₀ : Tp) (u : A) (p : ℕ) (r : ℕ) : Type 2 where
  σ : Fin r → A
  Adm : Set A
  Dp : ∀ k : ℕ, (Fin k → A) → ProfiniteCoefficientModule A Δ
  fibR : ∀ (k : ℕ) (hk : k < r) (a : Fin (k + 1) → A), (∀ i, a i ∈ Adm) →
    ProfiniteCoefficientModule.IsCokernelOfSmul (σ ⟨k, hk⟩ - a (Fin.last k)) (Dp k (Fin.init a)) (Dp (k + 1) a)
  finD : ∀ k (a : Fin k → A), (∀ i, a i ∈ Adm) → FinDat 𝔇 t₀ u p (Dp k a)
  e₀ : Fin r → A
  e₁ : Fin r → A
  adm₀ : ∀ i, e₀ i ∈ Adm
  adm₁ : ∀ i, e₁ i ∈ Adm
  V₀ : ProfiniteCoefficientModule A Δ
  V₁ : ProfiniteCoefficientModule A Δ
  ι : Type
  Bad : ι → ProfiniteCoefficientModule A Δ
  bad₀ : ι → Prop
  bad₁ : ι → Prop
  finB : ∀ i, FinDat 𝔇 t₀ u p (Bad i)
  cl₀ : ∃ K, ProfiniteCoefficientModule.ShortExactExists K (Dp r e₀) V₀ ∧ Gen (fun M => SmallSl 𝔇 t₀ u p M ∨ ∃ i, bad₀ i ∧ M = Bad i) K
  cl₁ : ∃ K, ProfiniteCoefficientModule.ShortExactExists K (Dp r e₁) V₁ ∧ Gen (fun M => SmallSl 𝔇 t₀ u p M ∨ ∃ i, bad₁ i ∧ M = Bad i) K
  Cls : Set (Fin r → A)
  admC : ∀ e ∈ Cls, ∀ i, e i ∈ Adm
  Vc : (Fin r → A) → ProfiniteCoefficientModule A Δ
  classicality₃ : ∀ e ∈ Cls, ∃ K, ProfiniteCoefficientModule.ShortExactExists K (Dp r e) (Vc e) ∧ Gen (fun M => SmallSl 𝔇 t₀ u p M) K
  Itop : Ideal A
  mix : ∀ (b : Bool) (t : ℕ), t < r → ∃ sq : ℕ → Fin r → A, (∀ n, sq n ∈ Cls) ∧
    (∀ n (i : Fin r), (i : ℕ) < t → sq n i = (bif b then e₁ else e₀) i) ∧
    ∀ (i : Fin r) (k : ℕ), ∀ᶠ n in Filter.atTop, sq n i - (bif b then e₁ else e₀) i ∈ Itop ^ k

namespace T
def GenVan : Prop := ∀ (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] (T : Type) [CommRing T]
  (𝒦 : DeltaFunctor T (ProfiniteCoefficientModule A Δ)) (m : Ideal T) [m.IsPrime] (S : ProfiniteCoefficientModule A Δ → Prop),
  (∀ a b c, 𝒦.Ses a b c ↔ ProfiniteCoefficientModule.ShortExactExists a b c) → (∀ M, S M → 𝒦.Van m M) → ∀ M, Gen S M → 𝒦.Van m M
def ClLoc : Prop := ∀ (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] (Tp : Type) [One Tp] (U : Ultrafilter ℕ)
  (𝔇 : PatchedFunctor A Δ Tp U) (t₀ : Tp) (u : A) (p : ℕ) (L : LocFam A Δ Tp U 𝔇 t₀ u p) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ))
  (m : Ideal (𝔇.Tr p)) [m.IsPrime], (∀ a b c, 𝒦.Ses a b c ↔ ProfiniteCoefficientModule.ShortExactExists a b c) →
  (∀ N, SmallSl 𝔇 t₀ u p N → ∀ j, Subsingleton (𝒦.K j N)) →
  ((∀ i, L.bad₀ i → 𝒦.Van m (L.Bad i)) → ClAt 𝒦 L.D₀ L.V₀ m) ∧
  ((∀ i, L.bad₁ i → 𝒦.Van m (L.Bad i)) → ClAt 𝒦 L.D₁ L.V₁ m) ∧
  ∀ k, ClAt 𝒦 (L.Dk k) (L.Vc k) ⊤
def FinLoc : Prop := ∀ (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] (Tp : Type) [One Tp] (U : Ultrafilter ℕ)
  (𝔇 : PatchedFunctor A Δ Tp U) (t₀ : Tp) (u : A) (p : ℕ) (L : LocFam A Δ Tp U 𝔇 t₀ u p) (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)),
  IsNoetherianRing A → (∀ a b c, 𝒦.Ses a b c ↔ ProfiniteCoefficientModule.ShortExactExists a b c) →
  (∀ N, FinDat 𝔇 t₀ u p N → ∀ j, IsFiniteAfterInvertingP (𝔇.alg p) p (𝒦.K j N)) →
  ∃ I : Ideal (𝔇.Tr p), IsFiniteKilledBy 𝒦 I L.D
def ClLocR : Prop := ∀ (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] (Tp : Type) [One Tp] (U : Ultrafilter ℕ)
  (𝔇 : PatchedFunctor A Δ Tp U) (t₀ : Tp) (u : A) (p r : ℕ) (L : LocFamR A Δ Tp U 𝔇 t₀ u p r)
  (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)) (m : Ideal (𝔇.Tr p)) [m.IsPrime], (∀ a b c, 𝒦.Ses a b c ↔ ProfiniteCoefficientModule.ShortExactExists a b c) →
  (∀ N, SmallSl 𝔇 t₀ u p N → ∀ j, Subsingleton (𝒦.K j N)) →
  ((∀ i, L.bad₀ i → 𝒦.Van m (L.Bad i)) → ClAt 𝒦 (L.Dp r L.e₀) L.V₀ m) ∧
  ((∀ i, L.bad₁ i → 𝒦.Van m (L.Bad i)) → ClAt 𝒦 (L.Dp r L.e₁) L.V₁ m) ∧
  ∀ e ∈ L.Cls, ClAt 𝒦 (L.Dp r e) (L.Vc e) ⊤
def FinLocR : Prop := ∀ (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] (Tp : Type) [One Tp] (U : Ultrafilter ℕ)
  (𝔇 : PatchedFunctor A Δ Tp U) (t₀ : Tp) (u : A) (p r : ℕ) (L : LocFamR A Δ Tp U 𝔇 t₀ u p r)
  (𝒦 : DeltaFunctor (𝔇.Tr p) (ProfiniteCoefficientModule A Δ)), IsNoetherianRing A → (∀ a b c, 𝒦.Ses a b c ↔ ProfiniteCoefficientModule.ShortExactExists a b c) →
  (∀ N, FinDat 𝔇 t₀ u p N → ∀ j, IsFiniteAfterInvertingP (𝔇.alg p) p (𝒦.K j N)) →
  ∀ k (a : Fin k → A), (∀ i, a i ∈ L.Adm) → ∃ I : Ideal (𝔇.Tr p), IsFiniteKilledBy 𝒦 I (L.Dp k a)
end T

namespace T
def FinCrit : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (Δ : Type) [Monoid Δ]
  (Tp : Type) [One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (p : ℕ), p.Prime →
  Finite (A ⧸ IsLocalRing.maximalIdeal A) → IsAdicComplete (IsLocalRing.maximalIdeal A) A →
  ((p : ℕ) : A) ∈ IsLocalRing.maximalIdeal A → Function.Injective 𝔇.emb → (∀ k δ k', 𝔇.cls k = 1 → 𝔇.cls k' = 1 → 𝔇.cls (k * δ * k') = 𝔇.cls δ) →
  {x : 𝔇.Gp ⧸ 𝔇.IwG | ∃ δ, 𝔇.cls δ = t ∧ ((𝔇.emb δ : 𝔇.Gp) : 𝔇.Gp ⧸ 𝔇.IwG) = x}.Finite →
  ∀ N : ProfiniteCoefficientModule A Δ, FinDat 𝔇 t u p N → ∀ j,
  ∃ (s : Finset (Pk.FiniteSlopeCohomologyLimit 𝔇 t u N j)) (c : ℕ), ∀ x : Pk.FiniteSlopeCohomologyLimit 𝔇 t u N j, ∃ coef : Pk.FiniteSlopeCohomologyLimit 𝔇 t u N j → A,
    (((p : ℕ) : ∀ n, 𝔇.H n) ^ c) • x = ∑ y ∈ s, (Pi.ringHom fun n => 𝔇.s n) (coef y) • y
end T
end ChangeOfWeight
end
end
