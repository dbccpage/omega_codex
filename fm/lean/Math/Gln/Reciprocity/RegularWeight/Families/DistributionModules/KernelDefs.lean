import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AbstractStep
import Gln.Reciprocity.RegularWeight.RigidGeometry.TateSeries.IdentityTheorem
section

noncomputable section
namespace PhiModuleTheory.D
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries

structure Ker (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] (ϖ : A) (𝔪 : Ideal A) (B : Type) [CommRing B]
    [Algebra A B] (J : Type) (deg : J → ℕ) (K : Δ → J → J → B) : Prop where
  lev : ∀ n, {j | deg j ≤ n}.Finite
  cpl : IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B
  mem : ϖ ∈ 𝔪
  fin : ∀ i, Finite (B ⧸ (𝔪 ^ i).map (algebraMap A B))
  wt : ∀ δ j l, K δ j l ∈ Ideal.span {algebraMap A B ϖ ^ (deg l - deg j)}
  one : ∀ j l, (j = l → K 1 j l = 1) ∧ (j ≠ l → K 1 j l = 0)
  mul : ∀ δ δ' j l, IsLimSum (Ideal.span {algebraMap A B ϖ}) (fun k => K δ j k * K δ' k l) (K (δ * δ') j l)

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] (ϖ : A) (𝔪 : Ideal A) {B : Type} [CommRing B]
  [Algebra A B] {J : Type} (deg : J → ℕ)
def pair (f μ : J → B) : B := adicSum₂ (Ideal.span {algebraMap A B ϖ}) fun l => f l * μ l
structure IsDistributionModule (K : Δ → J → J → B) (M : ProfiniteCoefficientModule A Δ) (e : M.X ≃ₗ[A] (J → B)) : Prop where
  act : ∀ δ x j, e (M.act δ x) j = pair ϖ (K δ j) (e x)
  fil : ∀ i x, x ∈ M.F i ↔ ∀ j, e x j ∈
    Ideal.span {algebraMap A B ϖ ^ (i - deg j)} ⊔ (𝔪 ^ i).map (algebraMap A B)
end

def DcH {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
    (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (t₀ : Δ) : Prop :=
  Function.Injective 𝔇.emb ∧ (∀ δ, 𝔇.cls δ = t ↔ ∃ k k', 𝔇.cls k = 1 ∧ 𝔇.cls k' = 1 ∧ δ = k * t₀ * k') ∧
  ∃ s : Finset Δ, ∀ δ, 𝔇.cls δ = t → ∃ d ∈ s, ∃ k, 𝔇.cls k = 1 ∧ δ = d * k
def DistributionModuleExists : Prop := ∀ (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] (ϖ : A) (𝔪 : Ideal A) (B : Type) [CommRing B]
  [Algebra A B] (J : Type) (deg : J → ℕ) (K : Δ → J → J → B), Ker A Δ ϖ 𝔪 B J deg K →
  ∃ (M : ProfiniteCoefficientModule A Δ) (e : M.X ≃ₗ[A] (J → B)), IsDistributionModule ϖ 𝔪 deg K M e
def KernelFinitenessDatum : Prop := ∀ (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] (Tp : Type) [One Tp] (U : Ultrafilter ℕ)
  (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (p h e : ℕ) (ϖ : A) (𝔪 : Ideal A) (B : Type) [CommRing B]
  [Algebra A B] (J : Type) (deg : J → ℕ) (K : Δ → J → J → B) (M : ProfiniteCoefficientModule A Δ) (ε : M.X ≃ₗ[A] (J → B)),
  Ker A Δ ϖ 𝔪 B J deg K → IsDistributionModule ϖ 𝔪 deg K M ε → IsNoetherianRing A → Module.Finite A B →
  (∀ b : B, algebraMap A B ϖ * b = 0 → b = 0) → (∃ v : Aˣ, u = ϖ ^ h * v) → 0 < e →
  (∃ w : Aˣ, ((p : ℕ) : A) = ϖ ^ e * w) →
  (t₀ : Δ) → DcH 𝔇 t t₀ → (∀ j l, K t₀ j l ∈ Ideal.span {algebraMap A B ϖ ^ deg l}) → FinDat 𝔇 t u p M
def KernelFibres : Prop := ∀ (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] (ϖ : A) (𝔪 : Ideal A) (B B' : Type) [CommRing B]
  [Algebra A B] [CommRing B'] [Algebra A B'] (φ : B →ₐ[A] B') (x : A) (J : Type) (deg : J → ℕ)
  (K : Δ → J → J → B) (M M' : ProfiniteCoefficientModule A Δ) (ε : M.X ≃ₗ[A] (J → B)) (ε' : M'.X ≃ₗ[A] (J → B')),
  Ker A Δ ϖ 𝔪 B J deg K → IsNoetherianRing B → Function.Surjective φ →
  (∀ b, φ b = 0 ↔ algebraMap A B x ∣ b) → (∀ b : B, algebraMap A B x * b = 0 → b = 0) →
  IsAdicComplete (Ideal.span {algebraMap A B' ϖ}) B' →
  IsDistributionModule ϖ 𝔪 deg K M ε → IsDistributionModule ϖ 𝔪 deg (fun δ j l => φ (K δ j l)) M' ε' → ProfiniteCoefficientModule.IsCokernelOfSmul x M M'
def KernelChangeOfCoefficients : Prop := ∀ (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] (ϖ : A) (𝔪 : Ideal A) (B B' : Type) [CommRing B]
  [Algebra A B] [CommRing B'] [Algebra A B'] (φ : B →ₐ[A] B') (J : Type) (deg : J → ℕ) (K : Δ → J → J → B),
  Ker A Δ ϖ 𝔪 B J deg K → IsAdicComplete (Ideal.span {algebraMap A B' ϖ}) B' →
  (∀ i, Finite (B' ⧸ (𝔪 ^ i).map (algebraMap A B'))) → Ker A Δ ϖ 𝔪 B' J deg fun δ j l => φ (K δ j l)
def KernelEquivariantMap : Prop := ∀ (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] (ϖ : A) (𝔪 : Ideal A) (B : Type) [CommRing B]
  [Algebra A B] (J J' : Type) (deg : J → ℕ) (deg' : J' → ℕ) (K : Δ → J → J → B) (K' : Δ → J' → J' → B)
  (M M' : ProfiniteCoefficientModule A Δ) (ε : M.X ≃ₗ[A] (J → B)) (ε' : M'.X ≃ₗ[A] (J' → B)) (T : J' → J → B),
  Ker A Δ ϖ 𝔪 B J deg K → Ker A Δ ϖ 𝔪 B J' deg' K' → IsDistributionModule ϖ 𝔪 deg K M ε → IsDistributionModule ϖ 𝔪 deg' K' M' ε' →
  (∀ j', IsNull (Ideal.span {algebraMap A B ϖ}) (T j')) →
  (∀ δ j' l, pair ϖ (K' δ j') (fun k => T k l) = pair ϖ (T j') fun k => K δ k l) →
  ∃ g : ProfiniteCoefficientModule.Hom M M', ∀ x j', ε' (g.1 x) j' = pair ϖ (T j') (ε x)
section
variable {A Δ : Type} [CommRing A] [Monoid Δ]
def IsStableSubmodule₅ (M : ProfiniteCoefficientModule A Δ) (S : Submodule A M.X) : Prop := ∀ δ, ∀ v ∈ S, M.act δ v ∈ S
def stableSubmoduleFiltered (M : ProfiniteCoefficientModule A Δ) (S : Submodule A M.X) (h : IsStableSubmodule₅ M S) : ProfiniteCoefficientModule A Δ where
  X := S
  act := { toFun := fun δ => (M.act δ).restrict (h δ), map_one' := by ext; simp, map_mul' := fun d d' => by ext; simp }
  F i := (M.F i).comap S.subtype
  anti i j hij := Submodule.comap_mono (M.anti hij)
  stab i δ v hv := M.stab i δ v hv
  fin i := by
    have := M.fin i
    refine Finite.of_injective (Submodule.mapQ ((M.F i).comap S.subtype) (M.F i) S.subtype le_rfl) ?_
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, Submodule.mkQ_map_self]
def stableQuotientFiltered (M : ProfiniteCoefficientModule A Δ) (S : Submodule A M.X) (h : IsStableSubmodule₅ M S) : ProfiniteCoefficientModule A Δ where
  X := M.X ⧸ S
  act := { toFun := fun δ => Submodule.mapQ _ _ (M.act δ) (h δ), map_one' := by ext; simp, map_mul' := fun d d' => by ext; simp }
  F i := (M.F i).map S.mkQ
  anti i j hij := Submodule.map_mono (M.anti hij)
  stab i δ := by rintro _ ⟨v, hv, rfl⟩; exact ⟨M.act δ v, M.stab i δ v hv, rfl⟩
  fin i := by
    have := M.fin i
    refine Finite.of_surjective (Submodule.mapQ (M.F i) ((M.F i).map S.mkQ) S.mkQ (Submodule.le_comap_map _ _)) fun y => ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact ⟨Submodule.Quotient.mk y, rfl⟩
end
def SubQ : Prop := ∀ (A Δ : Type) [CommRing A] [Monoid Δ] (M : ProfiniteCoefficientModule A Δ) (S : Submodule A M.X) (h : IsStableSubmodule₅ M S),
  ProfiniteCoefficientModule.ShortExactExists (stableSubmoduleFiltered M S h) M (stableQuotientFiltered M S h)
def SmK : Prop := ∀ (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] (ϖ : A) (𝔪 : Ideal A) (B : Type) [CommRing B]
  [Algebra A B] (J : Type) (deg : J → ℕ) (K : Δ → J → J → B) (M : ProfiniteCoefficientModule A Δ) (ε : M.X ≃ₗ[A] (J → B))
  (N : Submodule A M.X) (hN : IsStableSubmodule₅ M N) (Tp : Type) [One Tp] (U : Ultrafilter ℕ) (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp)
  (t₀ : Δ) (u : A) (p a h e : ℕ), Ker A Δ ϖ 𝔪 B J deg K → IsDistributionModule ϖ 𝔪 deg K M ε →
  DcH 𝔇 t t₀ →
  (∀ b : B, algebraMap A B ϖ * b = 0 → b = 0) → h < a → (∃ v : Aˣ, u = ϖ ^ h * v) → 0 < e →
  (∃ w : Aˣ, ((p : ℕ) : A) = ϖ ^ e * w) →
  (∀ j l, K t₀ j l ∈ Ideal.span {algebraMap A B ϖ ^ deg l} ∧ (deg j < deg l → K t₀ j l = 0)) →
  (∀ x, ϖ • x ∈ N → x ∈ N) → (∀ x ∈ N, ∀ j, deg j < a → ε x j = 0) → SmallSl 𝔇 t u p (stableSubmoduleFiltered M N hN)
def ChainK : Prop := ∀ (A Δ : Type) [CommRing A] [Monoid Δ] (Tp : Type) [One Tp] (U : Ultrafilter ℕ)
  (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u ϖ : A) (p h e s : ℕ) (M : ProfiniteCoefficientModule A Δ) (N : ℕ → Submodule A M.X)
  (hN : ∀ r, IsStableSubmodule₅ M (N r)) (S : ProfiniteCoefficientModule A Δ → Prop), (∃ v : Aˣ, u = ϖ ^ h * v) → 0 < e →
  (∃ w : Aˣ, ((p : ℕ) : A) = ϖ ^ e * w) → (∀ r < s, N (r + 1) ≤ N r) →
  (∀ r < s, ∀ δ, 𝔇.cls δ = t → ∀ x ∈ N r, M.act δ x ∈ N (r + 1)) →
  (∀ P, SmallSl 𝔇 t u p P → S P) → Gen S (stableSubmoduleFiltered M (N s) (hN s)) → Gen S (stableSubmoduleFiltered M (N 0) (hN 0))
def ImK : Prop := ∀ (A Δ : Type) [CommRing A] [Monoid Δ] (Tp : Type) [One Tp] (U : Ultrafilter ℕ)
  (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u ϖ : A) (𝔪 : Ideal A) (p h e c : ℕ) (M V : ProfiniteCoefficientModule A Δ) (g : ProfiniteCoefficientModule.Hom M V)
  (hN : IsStableSubmodule₅ M (LinearMap.ker g.1)), IsNoetherianRing A → Module.Finite A V.X →
  (∀ i, V.F i = 𝔪 ^ i • ⊤) → (∀ i, 𝔪 ^ i • (⊤ : Submodule A M.X) ≤ M.F i) →
  (∃ v : Aˣ, u = ϖ ^ h * v) → 0 < e → (∃ w : Aˣ, ((p : ℕ) : A) = ϖ ^ e * w) →
  (∀ y : V.X, ((p : ℕ) : A) ^ c • y ∈ LinearMap.range g.1) →
  ∃ C, ProfiniteCoefficientModule.ShortExactExists (stableQuotientFiltered M _ hN) V C ∧ SmallSl 𝔇 t u p C
def DoubleCosetContraction₂ : Prop := ∀ (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] (ϖ : A) (𝔪 : Ideal A) (B : Type) [CommRing B]
  [Algebra A B] (J : Type) (deg : J → ℕ) (K : Δ → J → J → B) (t₀ k k' : Δ), Ker A Δ ϖ 𝔪 B J deg K →
  (∀ j l, K t₀ j l ∈ Ideal.span {algebraMap A B ϖ ^ deg l}) →
  ∀ j l, K (k * t₀ * k') j l ∈ Ideal.span {algebraMap A B ϖ ^ deg l}

section
variable {B : Type} [CommRing B] (ϖ : B) {J P β : Type} (ev : J → P → B)
def Repr (a : P → P) (W : P → β → β → B) (K : J × β → J × β → B) : Prop := ∀ p j b b',
  IsLimSum (Ideal.span {ϖ}) (fun l => K (j, b) (l, b') * ev l p) (W p b' b * ev j (a p))
end
def PtK : Prop := ∀ (A : Type) [CommRing A] (G : Type) [Monoid G] (S : Set G) (ϖ : A) (𝔪 : Ideal A) (B : Type)
  [CommRing B] [Algebra A B] (J P β : Type) [Fintype β] [DecidableEq β] (deg : J × β → ℕ) (ev : J → P → B)
  (a : G → P → P) (W : G → P → Matrix β β B),
  (∀ n, {j | deg j ≤ n}.Finite) → IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B → ϖ ∈ 𝔪 →
  (∀ i, Finite (B ⧸ (𝔪 ^ i).map (algebraMap A B))) →
  (∀ c : J → B, IsNull (Ideal.span {algebraMap A B ϖ}) c →
    (∀ p, IsLimSum (Ideal.span {algebraMap A B ϖ}) (fun l => c l * ev l p) 0) → c = 0) →
  (∀ p, a 1 p = p ∧ W 1 p = 1) →
  (∀ γ ∈ Submonoid.closure S, ∀ γ' ∈ Submonoid.closure S, ∀ p,
    a (γ * γ') p = a γ (a γ' p) ∧ W (γ * γ') p = W γ' p * W γ (a γ' p)) →
  (∀ γ ∈ S, ∃ K₀ : J × β → J × β → B,
    (∀ j l, K₀ j l ∈ Ideal.span {algebraMap A B ϖ ^ (deg l - deg j)}) ∧
      Repr (algebraMap A B ϖ) ev (a γ) (W γ) K₀) →
  ∃ K : Submonoid.closure S → J × β → J × β → B, Ker A (Submonoid.closure S) ϖ 𝔪 B (J × β) deg K ∧
    (∀ γ, Repr (algebraMap A B ϖ) ev (a γ.1) (W γ.1) (K γ)) ∧
    ∀ γ K₀, (∀ j, IsNull (Ideal.span {algebraMap A B ϖ}) (K₀ j)) →
      Repr (algebraMap A B ϖ) ev (a γ.1) (W γ.1) K₀ → K γ = K₀

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] (ϖ : A) {B : Type} [CommRing B] [Algebra A B]
  {J P β : Type} (ev : J → P → B)
def Rows (f : P → β → B) (T : J × β → B) : Prop := IsNull (Ideal.span {algebraMap A B ϖ}) T ∧
  ∀ p b, IsLimSum (Ideal.span {algebraMap A B ϖ}) (fun l => T (l, b) * ev l p) (f p b)
def AnnihilatorDistributions (M : ProfiniteCoefficientModule A Δ) (ε : M.X ≃ₗ[A] (J × β → B)) (𝒱 : Set (P → β → B)) : Set M.X :=
  {x | ∀ f ∈ 𝒱, ∀ T, Rows ϖ ev f T → pair ϖ T (ε x) = 0}
end
def AnnihilatorProperties : Prop := ∀ (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] (ϖ : A) (𝔪 : Ideal A) (B : Type) [CommRing B]
  [IsDomain B] [Algebra A B] (J P β : Type) [Fintype β] (deg : J × β → ℕ) (ev : J → P → B)
  (K : Δ → J × β → J × β → B) (M : ProfiniteCoefficientModule A Δ) (ε : M.X ≃ₗ[A] (J × β → B)),
  Ker A Δ ϖ 𝔪 B (J × β) deg K → IsDistributionModule ϖ 𝔪 deg K M ε →
  (∀ c : J → B, IsNull (Ideal.span {algebraMap A B ϖ}) c →
    (∀ p, IsLimSum (Ideal.span {algebraMap A B ϖ}) (fun l => c l * ev l p) 0) → c = 0) →
  (∀ 𝒱 : Set (P → β → B), ∃ N : Submodule A M.X, (N : Set M.X) = AnnihilatorDistributions ϖ ev M ε 𝒱 ∧
    ∀ (r : A) x, algebraMap A B r ≠ 0 → r • x ∈ N → x ∈ N) ∧
  (∀ 𝒱 : Set (P → β → B), (∀ f ∈ 𝒱, ∃ T, Rows ϖ ev f T) → ∀ x ∈ AnnihilatorDistributions ϖ ev M ε 𝒱,
    ∀ (f : P → β → B) (r : B), r ≠ 0 → r • f ∈ Submodule.span B 𝒱 → ∀ T, Rows ϖ ev f T → pair ϖ T (ε x) = 0) ∧
  ∀ (δ : Δ) (a : P → P) (W : P → β → β → B), Repr (algebraMap A B ϖ) ev a W (K δ) →
    ∀ 𝒱 𝒱' : Set (P → β → B), (∀ f ∈ 𝒱, ∃ T, Rows ϖ ev f T) →
      (∀ f ∈ 𝒱', ∃ r : B, r ≠ 0 ∧ (r • fun p b' => ∑ b, W p b' b * f (a p) b) ∈ Submodule.span B 𝒱) →
      ∀ x ∈ AnnihilatorDistributions ϖ ev M ε 𝒱, M.act δ x ∈ AnnihilatorDistributions ϖ ev M ε 𝒱'

end PhiModuleTheory.D
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
def IsUniformizerNormalization (u : A) (p : ℕ) : Prop :=
  ∃ (ϖ : A) (h e : ℕ), (h = 0 ∨ 0 < e) ∧ (∃ v : Aˣ, u = ϖ ^ h * v) ∧ (∃ w : Aˣ, ((p : ℕ) : A) = ϖ ^ e * w)
def TorsOn (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (p c : ℕ) (M : ProfiniteCoefficientModule A Δ) (S R : Submodule A M.X) : Prop :=
  ∀ δ, 𝔇.cls δ = t → ∀ x ∈ S, ((p : ℕ) : A) ^ c • M.act δ x ∈ R
end

def GenIso : Prop := ∀ (A Δ : Type) [CommRing A] [Monoid Δ] (S : ProfiniteCoefficientModule A Δ → Prop),
  (∀ M : ProfiniteCoefficientModule A Δ, Subsingleton M.X → S M) → ∀ (M N : ProfiniteCoefficientModule A Δ) (f : ProfiniteCoefficientModule.Hom M N) (g : ProfiniteCoefficientModule.Hom N M),
  (∀ x, g.1 (f.1 x) = x) → (∀ y, f.1 (g.1 y) = y) → Gen S M → Gen S N

def GenChain : Prop := ∀ (A Δ : Type) [CommRing A] [Monoid Δ] (S : ProfiniteCoefficientModule A Δ → Prop) (n : ℕ)
  (M G : ℕ → ProfiniteCoefficientModule A Δ),
  (∀ k < n, ProfiniteCoefficientModule.ShortExactExists (M (k + 1)) (M k) (G k) ∨ ProfiniteCoefficientModule.ShortExactExists (G k) (M k) (M (k + 1))) →
  Gen S (M n) → (∀ k < n, Gen S (G k)) → Gen S (M 0)

def ResolutionSplicing : Prop := ∀ (A Δ : Type) [CommRing A] [Monoid Δ] (Tp : Type) [One Tp] (U : Ultrafilter ℕ)
  (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (p c N : ℕ) (S : ProfiniteCoefficientModule A Δ → Prop)
  (D : ℕ → ProfiniteCoefficientModule A Δ) (bd : ∀ k, ProfiniteCoefficientModule.Hom (D (k + 1)) (D k)) (K₀ : Submodule A (D 0).X)
  (hK₀ : IsStableSubmodule₅ (D 0) K₀),
  IsUniformizerNormalization u p → (∀ P, SmallSl 𝔇 t u p P → S P) →
  (∀ k x, (bd k).1 ((bd (k + 1)).1 x) = 0) → (∀ k, N < k → Subsingleton (D k).X) →
  LinearMap.range (bd 0).1 ≤ K₀ →
  (∀ k (hk : IsStableSubmodule₅ (D (k + 1)) (LinearMap.ker (bd k).1)) (hr : IsStableSubmodule₅ (D k) (LinearMap.range (bd k).1)),
    ProfiniteCoefficientModule.ShortExactExists (stableSubmoduleFiltered (D (k + 1)) _ hk) (D (k + 1)) (stableSubmoduleFiltered (D k) _ hr)) →
  TorsOn 𝔇 t p c (D 0) K₀ (LinearMap.range (bd 0).1) →
  (∀ k, TorsOn 𝔇 t p c (D (k + 1)) (LinearMap.ker (bd k).1) (LinearMap.range (bd (k + 1)).1)) →
  (∀ k, 1 ≤ k → Gen S (D k)) → Gen S (stableSubmoduleFiltered (D 0) K₀ hK₀)

def DegreePreservingMapStrict : Prop := ∀ (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] (ϖ : A) (𝔪 : Ideal A) (B : Type)
  [CommRing B] [Algebra A B] (J J' : Type) (deg : J → ℕ) (deg' : J' → ℕ) (K : Δ → J → J → B)
  (K' : Δ → J' → J' → B) (M M' : ProfiniteCoefficientModule A Δ) (ε : M.X ≃ₗ[A] (J → B)) (ε' : M'.X ≃ₗ[A] (J' → B))
  (T : J' → J → B) (g : ProfiniteCoefficientModule.Hom M M'),
  Ker A Δ ϖ 𝔪 B J deg K → Ker A Δ ϖ 𝔪 B J' deg' K' → IsDistributionModule ϖ 𝔪 deg K M ε → IsDistributionModule ϖ 𝔪 deg' K' M' ε' →
  IsNoetherianRing B → (∀ j' j, deg' j' ≠ deg j → T j' j = 0) →
  (∀ x j', ε' (g.1 x) j' = pair ϖ (T j') (ε x)) →
  ∀ (hk : IsStableSubmodule₅ M (LinearMap.ker g.1)) (hr : IsStableSubmodule₅ M' (LinearMap.range g.1)),
    ProfiniteCoefficientModule.ShortExactExists (stableSubmoduleFiltered M _ hk) M (stableSubmoduleFiltered M' _ hr)

def TriangularKernels : Prop := ∀ (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] (ϖ : A) (𝔪 : Ideal A) (B : Type)
  [CommRing B] [Algebra A B] (J : Type) (deg : J → ℕ) (K : Δ → J → J → B) (M : ProfiniteCoefficientModule A Δ)
  (ε : M.X ≃ₗ[A] (J → B)) (P : J → Prop),
  Ker A Δ ϖ 𝔪 B J deg K → IsDistributionModule ϖ 𝔪 deg K M ε → (∀ δ j l, P j → ¬ P l → K δ j l = 0) →
  ∃ (M₁ M₂ : ProfiniteCoefficientModule A Δ) (ε₁ : M₁.X ≃ₗ[A] ({j // P j} → B)) (ε₂ : M₂.X ≃ₗ[A] ({j // ¬ P j} → B)),
    IsDistributionModule ϖ 𝔪 (fun j => deg j.1) (fun δ j l => K δ j.1 l.1) M₁ ε₁ ∧
    IsDistributionModule ϖ 𝔪 (fun j => deg j.1) (fun δ j l => K δ j.1 l.1) M₂ ε₂ ∧ ProfiniteCoefficientModule.ShortExactExists M₂ M M₁

def ClAsm : Prop := ∀ (A Δ : Type) [CommRing A] [Monoid Δ] (Tp : Type) [One Tp] (U : Ultrafilter ℕ)
  (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (p c : ℕ) (𝔪 : Ideal A) (S : ProfiniteCoefficientModule A Δ → Prop)
  (Dl D0 Q W V : ProfiniteCoefficientModule A Δ) (ι : ProfiniteCoefficientModule.Hom Dl D0) (q : ProfiniteCoefficientModule.Hom D0 Q) (φ : ProfiniteCoefficientModule.Hom D0 W)
  (r : ProfiniteCoefficientModule.Hom W V) (ψ : ProfiniteCoefficientModule.Hom Dl V) (hK : IsStableSubmodule₅ Dl (LinearMap.ker ψ.1))
  (hφ : IsStableSubmodule₅ D0 (LinearMap.ker φ.1)),
  IsNoetherianRing A → Module.Finite A W.X → (∀ i, W.F i = 𝔪 ^ i • ⊤) →
  (∀ i, 𝔪 ^ i • (⊤ : Submodule A Dl.X) ≤ Dl.F i) →
  IsUniformizerNormalization u p → (∀ P, SmallSl 𝔇 t u p P → S P) →
  ProfiniteCoefficientModule.Ses ι q → Gen S Q → Gen S (stableSubmoduleFiltered D0 _ hφ) → (∀ x, ψ.1 x = r.1 (φ.1 (ι.1 x))) →
  (∀ w : W.X, ((p : ℕ) : A) ^ c • w ∈ LinearMap.range (φ.1.comp ι.1)) →
  (∀ δ, 𝔇.cls δ = t → ∀ w ∈ LinearMap.ker r.1, ((p : ℕ) : A) ^ c • W.act δ w = 0) →
  Gen S (stableSubmoduleFiltered Dl _ hK)

end PhiModuleTheory.O
end
end
section

noncomputable section
namespace PhiModuleTheory.O
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D

def ClAsmC : Prop := ∀ (A Δ : Type) [CommRing A] [Monoid Δ] (Tp : Type) [One Tp] (U : Ultrafilter ℕ)
  (𝔇 : PatchedFunctor A Δ Tp U) (t : Tp) (u : A) (p c n : ℕ) (𝔪 : Ideal A) (S : ProfiniteCoefficientModule A Δ → Prop)
  (Dl D0 Q W : ProfiniteCoefficientModule A Δ) (ι : ProfiniteCoefficientModule.Hom Dl D0) (q : ProfiniteCoefficientModule.Hom D0 Q) (φ : ProfiniteCoefficientModule.Hom D0 W)
  (N : ℕ → Submodule A Dl.X) (hN : ∀ j, IsStableSubmodule₅ Dl (N j)) (hφ : IsStableSubmodule₅ D0 (LinearMap.ker φ.1)),
  IsNoetherianRing A → Module.Finite A W.X → (∀ i, W.F i = 𝔪 ^ i • ⊤) →
  (∀ i, 𝔪 ^ i • (⊤ : Submodule A Dl.X) ≤ Dl.F i) →
  IsUniformizerNormalization u p → (∀ P, SmallSl 𝔇 t u p P → S P) →
  ProfiniteCoefficientModule.Ses ι q → Gen S Q → Gen S (stableSubmoduleFiltered D0 _ hφ) →
  (∀ w : W.X, ((p : ℕ) : A) ^ c • w ∈ LinearMap.range (φ.1.comp ι.1)) →
  (∀ j < n, N (j + 1) ≤ N j) → N n = LinearMap.ker (φ.1.comp ι.1) →
  (∀ j < n, ∀ δ, 𝔇.cls δ = t → ∀ x ∈ N j, Dl.act δ x ∈ N (j + 1)) →
  Gen S (stableSubmoduleFiltered Dl (N 0) (hN 0))

def TriKer : Prop := ∀ (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] (ϖ : A) (𝔪 : Ideal A) (B : Type)
  [CommRing B] [Algebra A B] (J : Type) (deg : J → ℕ) (K : Δ → J → J → B) (P : J → Prop),
  Ker A Δ ϖ 𝔪 B J deg K → (∀ δ j l, P j → ¬ P l → K δ j l = 0) →
  Ker A Δ ϖ 𝔪 B {j // P j} (fun j => deg j.1) (fun δ j l => K δ j.1 l.1) ∧
  Ker A Δ ϖ 𝔪 B {j // ¬ P j} (fun j => deg j.1) (fun δ j l => K δ j.1 l.1)

def DistributionModuleReindexing : Prop := ∀ (A : Type) [CommRing A] (Δ : Type) [Monoid Δ] (ϖ : A) (𝔪 : Ideal A) (B : Type)
  [CommRing B] [Algebra A B] (J J' : Type) (deg : J → ℕ) (deg' : J' → ℕ) (K : Δ → J → J → B)
  (K' : Δ → J' → J' → B) (e : J ≃ J') (M M' : ProfiniteCoefficientModule A Δ) (ε : M.X ≃ₗ[A] (J → B))
  (ε' : M'.X ≃ₗ[A] (J' → B)),
  Ker A Δ ϖ 𝔪 B J deg K → (∀ j, deg' (e j) = deg j) → (∀ δ j l, K' δ (e j) (e l) = K δ j l) →
  IsDistributionModule ϖ 𝔪 deg K M ε → IsDistributionModule ϖ 𝔪 deg' K' M' ε' →
  ∃ (f : ProfiniteCoefficientModule.Hom M M') (g : ProfiniteCoefficientModule.Hom M' M), (∀ x, g.1 (f.1 x) = x) ∧ (∀ y, f.1 (g.1 y) = y) ∧
    ∀ x j, ε' (f.1 x) (e j) = ε x j

end PhiModuleTheory.O
end
end
