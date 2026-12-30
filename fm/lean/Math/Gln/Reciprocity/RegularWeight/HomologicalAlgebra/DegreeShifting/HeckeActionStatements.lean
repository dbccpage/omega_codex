import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Gln.Reciprocity.RegularWeight.Statements.ArithmeticCohomology.FormalProperties
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.MultilinearCocycle
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.Defs
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.WeightedShifting.CoefficientAnnihilator
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.CocyclesAsFunctions
section
open CategoryTheory
open scoped Classical
open ArithmeticGroupCohomology (Level IsCoc IsCob IsLatticeSubgroup headProd Induces Fn)
open AutomorphicCohomology (coefficientCohomology coefficientModule)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
def Kills {T : Type} [CommRing T] (I : Ideal T) (M : Type) [AddCommGroup M] [Module T M] : Prop := ∀ t ∈ I, ∀ x : M, t • x = 0
def HasLatticeOfIndexPrimeTo {Γ : Type} [Group Γ] (p : ℕ) (Λ : Type) {Y : Type} [CommRing Λ] [AddCommGroup Y] [Module Λ Y] (N : Subgroup Γ)
    (y : Γ → Y) : Prop := (∀ a ∈ N, ∀ b ∈ N, a * b = b * a ∧ y (a * b) = y a + y b) ∧
  (∀ a ∈ N, ∀ e : ℕ, 0 < e → a ^ e = 1 → a = 1) ∧
  ∃ N₀ ≤ N, IsLatticeSubgroup Λ N₀ y ∧ ∀ a ∈ N, ∃ e : ℕ, e.Coprime p ∧ a ^ e ∈ N₀
def mono {Γ Λ : Type} [CommRing Λ] {R b : ℕ} (y : Γ → Fin R → Λ) (e : Fin b → Fin R) (γ : Fin b → Γ) : Λ := ∏ j, y (γ j) (e j)
def HasMonomialCohomologyBasis {Γ : Type} [Group Γ] (Λ : Type) [CommRing Λ] {R : ℕ} (N : Subgroup Γ) (y : Γ → Fin R → Λ) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module Λ M] (b : ℕ),
    (∀ f : (Fin b → Fin R) → M, IsCob (Rep.trivial Λ N M) b
      (fun γ => ∑ e ∈ Finset.univ.filter (fun e : Fin b → Fin R => StrictMono e), mono y e (fun i => (γ i).1) • f e) →
      ∀ e, StrictMono e → f e = 0) ∧
    ∀ z, IsCoc (Rep.trivial Λ N M) b z → ∃ f : (Fin b → Fin R) → M,
      IsCob (Rep.trivial Λ N M) b
        (z - fun γ => ∑ e ∈ Finset.univ.filter (fun e : Fin b → Fin R => StrictMono e), mono y e (fun i => (γ i).1) • f e)
def AltCoh : Prop := ∀ (Γ Λ : Type) [Group Γ] [CommRing Λ] (p k R : ℕ) (N : Subgroup Γ) (y : Γ → Fin R → Λ), p.Prime →
  (p : Λ) ^ k = 0 → HasLatticeOfIndexPrimeTo p Λ N y → HasMonomialCohomologyBasis Λ N y
def IsCupProductAlong {T T' Γ Γ' : Type} [CommRing T] [CommRing T'] [Group Γ] [Group Γ'] (π : Γ →* Γ') (M' : Rep T' Γ') (M : Rep T Γ)
    (b q : ℕ) (ω : (Fin b → Γ) → M'.V →+ M.V) (α : groupCohomology M' q →+ groupCohomology M (b + q)) : Prop :=
  ∀ z : groupCohomology.cocycles M' q, ∃ z' : groupCohomology.cocycles M (b + q),
    (∀ γ, (groupCohomology.iCocycles M (b + q) z' : (Fin (b + q) → Γ) → M.V) γ =
      ω (fun j => γ (Fin.castAdd q j)) (M'.ρ (π (headProd γ b))
        ((groupCohomology.iCocycles M' q z : (Fin q → Γ') → M'.V) fun i => π (γ (Fin.natAdd b i))))) ∧
    α (groupCohomology.π _ _ z) = groupCohomology.π _ _ z'
def scalarMulAddHom {T Λ : Type} [CommRing T] [CommRing Λ] (φ : Λ → T) (V : Type) [AddCommGroup V] [Module T V] (c : Λ) : V →+ V :=
  DistribSMul.toAddMonoidHom V (φ c)
def Via {T Λ : Type} [CommRing T] [CommRing Λ] (φ : Λ → T) (V : Type) [AddCommGroup V] [Module T V] : Prop :=
  (∀ x : V, φ 1 • x = x) ∧ ∀ a b (x : V), φ (a + b) • x = φ a • x + φ b • x ∧ φ (a * b) • x = φ a • φ b • x
def CupInj : Prop := ∀ (T Λ Γ Q : Type) [CommRing T] [CommRing Λ] [Group Γ] [Group Q] (π : Γ →* Q) (R b q : ℕ)
  (y : Γ → Fin R → Λ) (e : Fin b → Fin R) (φ : Λ → T) (M : Rep T Q), Function.Surjective π →
  StrictMono e → (∀ g h, y (g * h) = y g + y h) → HasMonomialCohomologyBasis Λ π.ker y → Via φ M.V →
  ∃ α : groupCohomology M q →ₗ[T] groupCohomology (Rep.res π M) (b + q), Function.Injective α ∧
    IsCupProductAlong π M (Rep.res π M) b q (fun γ => scalarMulAddHom φ M.V (mono y e γ)) α.toAddMonoidHom
def HochschildSerreIdealPower : Prop := ∀ (T Γ : Type) [CommRing T] [Group Γ] (N : Subgroup Γ) [N.Normal] (M : Rep T Γ) (I : Ideal T) (n : ℕ),
  (∀ b ≤ n, Kills I (groupCohomology (Rep.res N.subtype M) b)) → Kills (I ^ (n + 1)) (groupCohomology M n)
def ExtensionCohomologyNilpotence : Prop := ∀ (T Λ Γ Q : Type) [CommRing T] [CommRing Λ] [Group Γ] [Group Q] (π : Γ →* Q) (R n : ℕ)
  (y : Γ → Fin R → Λ) (φ : Λ → T) (M : Rep T Q) (I : Ideal T), Function.Surjective π →
  (∀ g h, y (g * h) = y g + y h) → HasMonomialCohomologyBasis Λ π.ker y → Via φ M.V →
  (∀ j ≤ n, Kills I (groupCohomology M j)) → Kills (I ^ (n + 1)) (groupCohomology (Rep.res π M) n)
section par
variable {S T ΓP ΓM 𝔊 𝔐 : Type} [CommRing S] [CommRing T] [Algebra S T] [Group ΓP] [Group ΓM] [Group 𝔊] [Group 𝔐]
structure ParabolicLeviDatum (ιP : ΓP →* 𝔊) (ιM : ΓM →* 𝔐) (π : ΓP →* ΓM) (pr : 𝔊 →* 𝔐) (K : Subgroup 𝔊) (p : ℕ) {Λ : Type} [CommRing Λ]
    {R : ℕ} (y : ΓP → Fin R → Λ) : Prop where
  cmp : ∀ γ, pr (ιP γ) = ιM (π γ)
  surj : Function.Surjective π ∧ Function.Surjective pr
  hasLatticeOfIndexPrimeTo₂ : HasLatticeOfIndexPrimeTo p Λ π.ker y
  lat : ∀ g, HasLatticeOfIndexPrimeTo p Λ (π.ker ⊓ ArithmeticGroupCohomology.stabAt ιP K g) y
  dense : ∀ g, ∀ x ∈ pr.ker, ∃ γ ∈ π.ker, g⁻¹ * ((ιP γ)⁻¹ * x) * g ∈ K
end par
def Cmp : Prop := ∀ (S T Λ ΓP ΓM 𝔊 𝔐 N : Type) [CommRing S] [CommRing T] [Algebra S T] [CommRing Λ] [Group ΓP] [Group ΓM]
  [Group 𝔊] [Group 𝔐] [AddCommGroup N] [Module S N] (ιP : ΓP →* 𝔊) (ιM : ΓM →* 𝔐) (π : ΓP →* ΓM) (pr : 𝔊 →* 𝔐)
  (K : Subgroup 𝔊) (p k R : ℕ) (y : ΓP → Fin R → Λ) (φ : Λ → S) (aP : (Level.triv S K).Act T)
  (aM : (Level.triv S (K.map pr)).Act T) (ρ : Representation S ΓM N), p.Prime → (p : Λ) ^ k = 0 → Via φ N →
  ParabolicLeviDatum ιP ιM π pr K p y → (∀ t, aM.op t - MonoidAlgebra.mapDomain pr (aP.op t) ∈ (Level.triv S (K.map pr)).ideal) →
  ∃ u : Rep.res π (coefficientModule aM ρ ιM) ⟶ coefficientModule aP (ρ.comp π) ιP,
    (∀ (f : Fn aM N) g, Fn.val (a := aP) (N := N) (u.hom f) g = f.val (pr g)) ∧
    ∀ n, ∃ e : groupCohomology (Rep.res π (coefficientModule aM ρ ιM)) n ≃ₗ[T] groupCohomology (coefficientModule aP (ρ.comp π) ιP) n,
      Induces (MonoidHom.id ΓP) (Rep.res π (coefficientModule aM ρ ιM)) (coefficientModule aP (ρ.comp π) ιP) u.hom.toLinearMap.toAddMonoidHom n
        e.toLinearMap.toAddMonoidHom
def ResSec : Prop := ∀ (S T Γ 𝒢 H : Type) [CommRing S] [CommRing T] [Algebra S T] [Group Γ] [Group 𝒢] [Group H]
  (K : Subgroup 𝒢) (a : (Level.triv S K).Act T) (j : H →* 𝒢) (ι : Γ →* H) (o : T → MonoidAlgebra S H), Function.Injective j →
  (∀ t, a.op t - MonoidAlgebra.mapDomain j (o t) ∈ (Level.triv S K).ideal) →
  ∃ a' : (Level.triv S (K.comap j)).Act T, a'.op = o ∧ ∀ (N : Type) [AddCommGroup N] [Module S N] (ρ : Representation S Γ N),
    ∃ (r : coefficientModule a ρ (j.comp ι) ⟶ coefficientModule a' ρ ι) (e : Fn a' N →+ Fn a N),
      (∀ (f : Fn a N) h, Fn.val (a := a') (N := N) (r.hom f) h = f.val (j h)) ∧ (∀ f, r.hom (e f) = f) ∧
      (∀ γ f, e ((coefficientModule a' ρ ι).ρ γ f) = (coefficientModule a ρ (j.comp ι)).ρ γ (e f)) ∧
      ((∀ g, ∃ h, (j h)⁻¹ * g ∈ K) → Function.Bijective r.hom)
def ProductFactorOperators : Prop := ∀ (S T₁ T₂ T 𝒢₁ 𝒢₂ Γ₁ Γ₂ N : Type) [CommRing S] [CommRing T₁] [Algebra S T₁] [CommRing T₂] [Algebra S T₂]
  [CommRing T] [Algebra S T] [Group 𝒢₁] [Group 𝒢₂] [Group Γ₁] [Group Γ₂] [AddCommGroup N] [Module S N] (K₁ : Subgroup 𝒢₁)
  (K₂ : Subgroup 𝒢₂) (ι₁ : Γ₁ →* 𝒢₁) (ι₂ : Γ₂ →* 𝒢₂) (a₁ : (Level.triv S K₁).Act T₁) (a₂ : (Level.triv S K₂).Act T₂)
  (b : (Level.triv S (K₁.prod K₂)).Act T) (f₁ : T₁ →+* T) (f₂ : T₂ →+* T) (I₁ : Ideal T₁) (I₂ : Ideal T₂) (n : ℕ),
  (∀ t, b.op (f₁ t) - MonoidAlgebra.mapDomain (MonoidHom.inl 𝒢₁ 𝒢₂) (a₁.op t) ∈ (Level.triv S (K₁.prod K₂)).ideal) →
  (∀ t, b.op (f₂ t) - MonoidAlgebra.mapDomain (MonoidHom.inr 𝒢₁ 𝒢₂) (a₂.op t) ∈ (Level.triv S (K₁.prod K₂)).ideal) →
  (∀ j ≤ n, ∀ X : Type, Kills I₁ (coefficientCohomology a₁ (1 : Representation S Γ₁ (X → N)) ι₁ j)) →
  (∀ j ≤ n, ∀ X : Type, Kills I₂ (coefficientCohomology a₂ (1 : Representation S Γ₂ (X → N)) ι₂ j)) →
  Kills ((I₁.map f₁ ⊔ I₂.map f₂) ^ (2 * n + 2)) (coefficientCohomology b (1 : Representation S (Γ₁ × Γ₂) N) (ι₁.prodMap ι₂) n)
def PiKill : Prop := ∀ (S T 𝒢 Γ N : Type) [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] [AddCommGroup N]
  [Module S N] (L : Level S 𝒢) (a : L.Act T) (ι : Γ →* 𝒢) (I : Ideal T) (j : ℕ), Kills I (coefficientCohomology a (1 : Representation S Γ N) ι j) →
  ∀ (X N' : Type) [AddCommGroup N'] [Module S N'] (s : N' →ₗ[S] (X → N)) (r : (X → N) →ₗ[S] N'), (∀ x, r (s x) = x) →
    Kills I (coefficientCohomology a (1 : Representation S Γ N') ι j)
end WeightedShifting
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (Level IsCoc IsCob IsLatticeSubgroup headProd Induces Fn)
open AutomorphicCohomology (coefficientCohomology coefficientModule)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
def IsARep {S Γ : Type} [CommRing S] [Group Γ] (p k : ℕ) (lam : Γ →* Multiplicative (ZMod (p ^ k)))
    (ρ : Representation S Γ (ArithmeticGroupCohomology.GeometricSumRing S (p ^ k))) : Prop :=
  ∀ γ x, ρ γ x = AdjoinRoot.root _ ^ (Multiplicative.toAdd (lam γ)).val * x
def ARepEx : Prop := ∀ (S Γ : Type) [CommRing S] [Group Γ] (p k : ℕ) (lam : Γ →* Multiplicative (ZMod (p ^ k))),
  0 < p → ∃ ρ : Representation S Γ (ArithmeticGroupCohomology.GeometricSumRing S (p ^ k)), IsARep p k lam ρ
abbrev quotientByPow (S : Type) [CommRing S] (p k : ℕ) : Type := S ⧸ Ideal.span {(p : S) ^ k}
def lamCup {T Γ : Type} [CommRing T] [Group Γ] (M : Rep T Γ) (p k : ℕ) (lam : Γ →* Multiplicative (ZMod (p ^ k))) :
    (Fin 1 → Γ) → M.V →+ M.V := fun γ => (Multiplicative.toAdd (lam (γ 0))).val • AddMonoidHom.id M.V
def BocksteinConnectingMap : Prop := ∀ (S T 𝒢 Γ Y : Type) [CommRing S] [IsDomain S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] [MulAction Γ Y]
  (K : Subgroup 𝒢) (a : (Level.triv S K).Act T) (ι : Γ →* 𝒢) (p k : ℕ) (lam : Γ →* Multiplicative (ZMod (p ^ k)))
  (ρA : Representation S Γ (ArithmeticGroupCohomology.GeometricSumRing S (p ^ k))) (𝒜 : IntegralDuality.InvariantDownwardFamily Γ Y) (n : ℕ), p.Prime → 0 < k → (p : S) ≠ 0 → IsARep p k lam ρA →
  ∃ (β : coefficientCohomology a (1 : Representation S Γ (quotientByPow S p k)) ι n →ₗ[T] coefficientCohomology a ρA ι (1 + n))
    (red : coefficientCohomology a ρA ι (1 + n) →ₗ[T] coefficientCohomology a (1 : Representation S Γ (quotientByPow S p k)) ι (1 + n))
    (α : coefficientCohomology a (1 : Representation S Γ (quotientByPow S p k)) ι n →+ coefficientCohomology a (1 : Representation S Γ (quotientByPow S p k)) ι (1 + n)),
    (∀ x ∈ IntegralDuality.InteriorCohomology 𝒜 _ n, β x ∈ IntegralDuality.InteriorCohomology 𝒜 _ (1 + n)) ∧
    IsCupProductAlong (MonoidHom.id Γ) (coefficientModule a (1 : Representation S Γ (quotientByPow S p k)) ι) (coefficientModule a (1 : Representation S Γ (quotientByPow S p k)) ι)
      1 n (lamCup _ p k lam) α ∧
    ∀ x, (2 : T) • red (β x) = (2 : T) • α x
def InteriorDegreeShifting : Prop := ∀ (S T Γu ΓP ΓM 𝔊 𝔓 𝔐 YP YM : Type) [CommRing S] [IsDomain S] [CommRing T] [Algebra S T] [Group Γu]
  [Group ΓP] [Group ΓM] [Group 𝔊] [Group 𝔓] [Group 𝔐] [MulAction ΓP YP] [MulAction ΓM YM]
  (i : ΓP →* Γu) (π : ΓP →* ΓM) (ιu : Γu →* 𝔊) (ιP : ΓP →* 𝔓) (ιM : ΓM →* 𝔐) (j : 𝔓 →* 𝔊) (pr : 𝔓 →* 𝔐) (K : Subgroup 𝔊)
  (au : (Level.triv S K).Act T) (o : T → MonoidAlgebra S 𝔓) (aM : (Level.triv S ((K.comap j).map pr)).Act T)
  (p k R D : ℕ) (y : ΓP → Fin R → ZMod (p ^ k)) (lam : Γu →* Multiplicative (ZMod (p ^ k)))
  (ρA : Representation S Γu (ArithmeticGroupCohomology.GeometricSumRing S (p ^ k))) (𝒜P : IntegralDuality.InvariantDownwardFamily ΓP YP) (𝒜M : IntegralDuality.InvariantDownwardFamily ΓM YM)
  (m : IntegralDuality.Mor 𝒜P IntegralDuality.InvariantDownwardFamily.emp 𝒜M IntegralDuality.InvariantDownwardFamily.emp) (gS gL Q : T),
  p.Prime → 0 < k → (p : S) ≠ 0 → Function.Injective i → Function.Injective j → (∀ γ, j (ιP γ) = ιu (i γ)) →
  (∀ t, au.op t - MonoidAlgebra.mapDomain j (o t) ∈ (Level.triv S K).ideal) →
  (∀ t, aM.op t - MonoidAlgebra.mapDomain pr (o t) ∈ (Level.triv S ((K.comap j).map pr)).ideal) →
  (∀ g h, y (g * h) = y g + y h) → ParabolicLeviDatum ιP ιM π pr (K.comap j) p y → (hR : 0 < R) →
  (∀ γ, Multiplicative.toAdd (lam (i γ)) = y γ ⟨0, hR⟩) → IsARep p k lam ρA → m.φ = π →
  (∀ z ∈ IntegralDuality.InteriorCohomology 𝒜P (Rep.res i (coefficientModule au ρA ιu)) D, ∃ Y : coefficientCohomology au ρA ιu D, gS • z = groupCohomology.map i (𝟙 _) D Y) →
  (∀ Y : coefficientCohomology au ρA ιu D, (gL * Q) • Y = 0) →
  ∀ q b, 1 ≤ b → b ≤ R → q + b = D → ∀ x ∈ IntegralDuality.InteriorCohomology 𝒜M (coefficientModule aM (1 : Representation S ΓM (quotientByPow S p k)) ιM) q,
    ((2 : T) * gS * gL * Q) • x = 0
def FaceKill : Prop := ∀ (S T Λ ΓP ΓM 𝔊 𝔓 𝔐 N : Type) [CommRing S] [CommRing T] [Algebra S T] [CommRing Λ] [Group ΓP] [Group ΓM]
  [Group 𝔊] [Group 𝔓] [Group 𝔐] [AddCommGroup N] [Module S N] (π : ΓP →* ΓM) (ιP : ΓP →* 𝔓) (ιM : ΓM →* 𝔐) (j : 𝔓 →* 𝔊)
  (pr : 𝔓 →* 𝔐) (K : Subgroup 𝔊) (a : (Level.triv S K).Act T) (o : T → MonoidAlgebra S 𝔓)
  (aM : (Level.triv S ((K.comap j).map pr)).Act T) (p k R : ℕ) (y : ΓP → Fin R → Λ) (φ : Λ → S) (I : Ideal T) (n : ℕ),
  p.Prime → (p : Λ) ^ k = 0 → Via φ N → Function.Injective j → (∀ g, ∃ h, (j h)⁻¹ * g ∈ K) →
  (∀ t, a.op t - MonoidAlgebra.mapDomain j (o t) ∈ (Level.triv S K).ideal) →
  (∀ t, aM.op t - MonoidAlgebra.mapDomain pr (o t) ∈ (Level.triv S ((K.comap j).map pr)).ideal) →
  (∀ g h, y (g * h) = y g + y h) → ParabolicLeviDatum ιP ιM π pr (K.comap j) p y →
  (∀ i ≤ n, Kills I (coefficientCohomology aM (1 : Representation S ΓM N) ιM i)) →
  Kills (I ^ (n + 1)) (coefficientCohomology a (1 : Representation S ΓP N) (j.comp ιP) n)
end WeightedShifting
end
end
section
open scoped Classical
open ArithmeticGroupCohomology (IsLatticeSubgroup)
noncomputable section
namespace WeightedShifting.MonomialBasisStatements
def LatticeMonomialBasis : Prop := ∀ (Γ Λ : Type) [Group Γ] [CommRing Λ] (R : ℕ) (H : Subgroup Γ) (y : Γ → Fin R → Λ),
  (∀ a ∈ H, ∀ b ∈ H, y (a * b) = y a + y b) → IsLatticeSubgroup Λ H y → HasMonomialCohomologyBasis Λ H y
def Exhaust : Prop := ∀ (Γ Λ : Type) [Group Γ] [CommRing Λ] (p k R : ℕ) (N : Subgroup Γ) (y : Γ → Fin R → Λ), p.Prime →
  (p : Λ) ^ k = 0 → HasLatticeOfIndexPrimeTo p Λ N y → ∃ Nc : ℕ → Subgroup Γ, Monotone Nc ∧ (∀ i, Nc i ≤ N) ∧ (∀ a ∈ N, ∃ i, a ∈ Nc i) ∧
    ∀ i, IsLatticeSubgroup Λ (Nc i) y
def UnionMon : Prop := ∀ (Γ Λ : Type) [Group Γ] [CommRing Λ] (R : ℕ) (N : Subgroup Γ) (y : Γ → Fin R → Λ)
  (Nc : ℕ → Subgroup Γ), (∀ a ∈ N, ∀ b ∈ N, y (a * b) = y a + y b) → Monotone Nc → (∀ i, Nc i ≤ N) →
  (∀ a ∈ N, ∃ i, a ∈ Nc i) → (∀ i, HasMonomialCohomologyBasis Λ (Nc i) y) → HasMonomialCohomologyBasis Λ N y
theorem assemble (h1 : LatticeMonomialBasis) (h2 : Exhaust) (h3 : UnionMon) : AltCoh := by
  intro Γ Λ _ _ p k R N y hp hk hN
  obtain ⟨Nc, hm, hle, hcov, hL⟩ := h2 Γ Λ p k R N y hp hk hN
  have hadd : ∀ a ∈ N, ∀ b ∈ N, y (a * b) = y a + y b := fun a ha b hb => (hN.1 a ha b hb).2
  exact h3 Γ Λ R N y Nc hadd hm hle hcov fun i => h1 Γ Λ R (Nc i) y
    (fun a ha b hb => hadd a (hle i ha) b (hle i hb)) (hL i)
end WeightedShifting.MonomialBasisStatements
end
end
section
open ArithmeticGroupCohomology (IsCoc IsCob)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace IncreasingSequenceExpansion
variable {Λ Γ Q : Type} [CommRing Λ] [Group Γ] [Group Q] {R : ℕ}

abbrev StrictMonoSeq (R b : ℕ) := {e : Fin b → Fin R // StrictMono e}

abbrev wRep (Λ Q : Type) [CommRing Λ] [Group Q] (R b : ℕ) : Rep.{0} Λ Q := Rep.trivial Λ Q (StrictMonoSeq R b → Λ)

def omegaM (y : Γ → Fin R → Λ) (b : ℕ) (γ : Fin b → Γ) : StrictMonoSeq R b → Λ := fun e => mono y e.1 γ

def strictMonoBasisVector {b : ℕ} (s : StrictMonoSeq R b) : StrictMonoSeq R b → Λ := fun j => if s = j then 1 else 0

theorem proj_W (b : ℕ) : Module.Projective Λ (StrictMonoSeq R b → Λ) := inferInstance

def monoMul (Λ : Type) [CommRing Λ] (R b : ℕ) : MultilinearMap Λ (fun _ : Fin b => Fin R → Λ) (StrictMonoSeq R b → Λ) :=
  MultilinearMap.pi fun e : StrictMonoSeq R b =>
    (MultilinearMap.mkPiAlgebra Λ (Fin b) Λ).compLinearMap fun j => LinearMap.proj (e.1 j)

theorem monoMul_apply (b : ℕ) (v : Fin b → Fin R → Λ) (e : StrictMonoSeq R b) : monoMul Λ R b v e = ∏ j, v j (e.1 j) := by
  simp [monoMul]

theorem isCocycle_omegaM (π : Γ →* Q) (y : Γ → Fin R → Λ) (hy : ∀ g h, y (g * h) = y g + y h) (b : ℕ) :
    IsCoc (Rep.res π (wRep Λ Q R b)) b (omegaM y b) := by
  have h := ArithmeticGroupCohomology.InitialProductCocycle.isCocycle_multilinear_translates (Rep.res π (wRep Λ Q R b)) (Representation.trivial Λ Γ (Fin R → Λ)) y
    (fun g h => by simp [hy]) (monoMul Λ R b) (fun g v => by simp)
  have e : (fun γ : Fin b → Γ => monoMul Λ R b fun j =>
      Representation.trivial Λ Γ (Fin R → Λ) (ArithmeticGroupCohomology.headProd γ j) (y (γ j))) = omegaM y b := by
    funext γ s
    simp [monoMul_apply, omegaM, mono]
  rwa [e] at h

theorem expand {b : ℕ} {M : Type} [AddCommGroup M] [Module Λ M] (f : (StrictMonoSeq R b → Λ) →ₗ[Λ] M) (x : StrictMonoSeq R b → Λ) :
    f x = ∑ s, x s • f (strictMonoBasisVector s) := by
  rw [LinearMap.pi_apply_eq_sum_univ f x]; rfl

theorem sum_sub {b : ℕ} {M : Type} [AddCommGroup M] (g : (Fin b → Fin R) → M) :
    ∑ e ∈ Finset.univ.filter (fun e : Fin b → Fin R => StrictMono e), g e = ∑ s : StrictMonoSeq R b, g s.1 :=
  Finset.sum_subtype _ (fun e => by simp) g

end IncreasingSequenceExpansion
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (IsCoc IsCob)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace LerayHypothesisLinearForm
open IncreasingSequenceExpansion
variable {Λ Γ Q : Type} [CommRing Λ] [Group Γ] [Group Q] {R : ℕ}

def linearMapOfBasisValues {b : ℕ} {M : Type} [AddCommGroup M] [Module Λ M] (F : (Fin b → Fin R) → M) : (StrictMonoSeq R b → Λ) →ₗ[Λ] M where
  toFun v := ∑ s, v s • F s.1
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, mul_smul]

theorem leray_hyp (π : Γ →* Q) (y : Γ → Fin R → Λ) (hm : HasMonomialCohomologyBasis Λ π.ker y) (M : Type) [AddCommGroup M] [Module Λ M]
    (b : ℕ) :
    (∀ f : (wRep Λ Q R b).V →ₗ[Λ] M,
      IsCob (Rep.trivial Λ π.ker M) b (fun γ => f (omegaM y b fun i => (γ i).1)) → f = 0) ∧
    ∀ z, IsCoc (Rep.trivial Λ π.ker M) b z → ∃ f : (wRep Λ Q R b).V →ₗ[Λ] M,
      IsCob (Rep.trivial Λ π.ker M) b (z - fun γ => f (omegaM y b fun i => (γ i).1)) := by
  refine ⟨fun f hf => ?_, fun z hz => ?_⟩
  · let F : (Fin b → Fin R) → M := fun e => if h : StrictMono e then f (strictMonoBasisVector ⟨e, h⟩) else 0
    have key : (fun γ : Fin b → π.ker => f (omegaM y b fun i => (γ i).1)) = fun γ =>
        ∑ e ∈ Finset.univ.filter (fun e : Fin b → Fin R => StrictMono e), mono y e (fun i => (γ i).1) • F e := by
      funext γ
      rw [sum_sub, expand f]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [F, s.2, omegaM]
    rw [key] at hf
    have h0 := (hm M b).1 F hf
    have hb : ∀ s : StrictMonoSeq R b, f (strictMonoBasisVector s) = 0 := fun s => by
      have := h0 s.1 s.2
      simpa [F, s.2] using this
    apply LinearMap.ext
    intro x
    rw [expand f x]
    simp [hb]
  · obtain ⟨F, hF⟩ := (hm M b).2 z hz
    refine ⟨linearMapOfBasisValues F, ?_⟩
    have key : (fun γ : Fin b → π.ker => linearMapOfBasisValues F (omegaM y b fun i => (γ i).1)) = fun γ =>
        ∑ e ∈ Finset.univ.filter (fun e : Fin b → Fin R => StrictMono e), mono y e (fun i => (γ i).1) • F e := by
      funext γ
      rw [sum_sub]
      rfl
    rw [key]
    exact hF

end LerayHypothesisLinearForm
end WeightedShifting
end
end
section
open CategoryTheory
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace MonomialCocycleStatements
def FinitePowerAlongGroupIso : Prop := ∀ (T G Q E : Type) [CommRing T] [Group G] [Group Q] [Fintype E] (ψ : G ≃* Q) (B : Rep.{0} T G)
  (M : Rep.{0} T Q) (L : B.V ≃ₗ[T] (E → M.V)) (I : Ideal T) (a : ℕ), (∀ g v e, L (B.ρ g v) e = M.ρ (ψ g) (L v e)) →
  Kills I (groupCohomology M a) → Kills I (groupCohomology B a)
def MonomialIsCocycle : Prop := ∀ (T Λ N : Type) [CommRing T] [CommRing Λ] [Group N] (A : Rep.{0} T N) (R b : ℕ)
  (y : N → Fin R → Λ) (φ : Λ → T) (e : Fin b → Fin R) (v : A.V), Via φ A.V → (∀ g x, A.ρ g x = x) →
  (∀ g h, y (g * h) = y g + y h) → ArithmeticGroupCohomology.IsCoc A b (fun γ => φ (mono y e γ) • v)
def Ident : Prop := ∀ (T Λ Γ Q : Type) [CommRing T] [CommRing Λ] [Group Γ] [Group Q] (π : Γ →* Q) (R b : ℕ)
  (y : Γ → Fin R → Λ) (φ : Λ → T) (M : Rep T Q) (B : Rep.{0} T (Γ ⧸ π.ker))
  (e : B.V ≃ₗ[T] groupCohomology (Rep.res π.ker.subtype (Rep.res π M)) b), Function.Surjective π →
  (∀ g h, y (g * h) = y g + y h) → HasMonomialCohomologyBasis Λ π.ker y → Via φ M.V → ArithmeticGroupCohomology.IsConjugationCohomology π.ker (Rep.res π M) b B e →
  ∃ L : B.V ≃ₗ[T] ({e : Fin b → Fin R // StrictMono e} → M.V), ∀ (γ : Γ) v e', L (B.ρ (γ : Γ ⧸ π.ker) v) e' = M.ρ (π γ) (L v e')
end MonomialCocycleStatements
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeightedShifting
namespace GroupKillingAssembly
open MonomialCocycleStatements ArithmeticGroupCohomology.HochschildSerrePairMaps
theorem gKill_of (hp : FinitePowerAlongGroupIso) (hi : Ident) : ExtensionCohomologyNilpotence := by
  intro T Λ Γ Q _ _ _ _ π R n y φ M I hsurj hy hmb hv hk
  have hq : ∀ b ≤ n, Kills I (groupCohomology (cohomologyQuotientRep π.ker (Rep.res π M) b) (n - b)) := by
    intro b hb
    obtain ⟨L, hL⟩ := hi T Λ Γ Q π R b y φ M (cohomologyQuotientRep π.ker (Rep.res π M) b) (LinearEquiv.refl T _) hsurj hy hmb hv
      (cohomologyQuotientRep_isConjugationCohomology π.ker (Rep.res π M) b)
    refine hp T (Γ ⧸ π.ker) Q _ (QuotientGroup.quotientKerEquivOfSurjective π hsurj) _ M L I (n - b) ?_
      (hk _ (by omega))
    intro g v e'
    induction g using QuotientGroup.induction_on with
    | H γ => exact hL γ v e'
  intro t ht x
  rw [pow_succ] at ht
  refine Submodule.mul_induction_on (C := fun t => t • x = 0) ht (fun r hr s hs => ?_) (fun u v hu hv => ?_)
  · obtain ⟨a, ha⟩ := IdealAnnihilatesCohomology.step π.ker I n (Rep.res π M) (fun b c e u hu z => by
      obtain rfl : c = n - (b + 1) := by omega
      exact hq (b + 1) (by omega) u hu z) r hr x
    have h0 : s • a = 0 := by
      have h1 := hq 0 (Nat.zero_le _)
      rw [Nat.sub_zero] at h1
      exact h1 s hs a
    rw [mul_comm, mul_smul, ← ha, ← map_smul, h0, map_zero]
  · rw [add_smul, hu, hv, add_zero]
end GroupKillingAssembly
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace ProductKillingPullback
variable {T G H : Type} [CommRing T] [Group G] [Group H]

theorem contract_comp (χ : H →* G) {n : ℕ} (q : Fin (n + 1) → H) (j : Fin (n + 1)) :
    χ ∘ Fin.contractNth j (· * ·) q = Fin.contractNth j (· * ·) (χ ∘ q) := by
  funext k
  simp only [Function.comp_apply, Fin.contractNth]
  split_ifs <;> simp [map_mul]

theorem d_pull (χ : H →* G) (A : Rep.{0} T G) (B : Rep.{0} T H) (ℓ : A.V →+ B.V)
    (hℓ : ∀ h v, ℓ (A.ρ (χ h) v) = B.ρ h (ℓ v)) (n : ℕ) (c : (Fin n → G) → A.V) :
    (inhomogeneousCochains.d B n).hom (fun q => ℓ (c (χ ∘ q))) =
      fun q => ℓ ((inhomogeneousCochains.d A n).hom c (χ ∘ q)) := by
  funext q
  rw [ArithmeticGroupCohomology.CocyclesAsFunctions.d_int, ArithmeticGroupCohomology.CocyclesAsFunctions.d_int, map_add, map_sum]
  congr 1
  · exact (hℓ (q 0) _).symm
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, contract_comp]

theorem isCocycle_pullback (χ : H →* G) (A : Rep.{0} T G) (B : Rep.{0} T H) (ℓ : A.V →+ B.V)
    (hℓ : ∀ h v, ℓ (A.ρ (χ h) v) = B.ρ h (ℓ v)) (n : ℕ) (c : (Fin n → G) → A.V) (hc : ArithmeticGroupCohomology.IsCoc A n c) :
    ArithmeticGroupCohomology.IsCoc B n (fun q => ℓ (c (χ ∘ q))) := by
  show (inhomogeneousCochains.d B n).hom _ = 0
  rw [d_pull χ A B ℓ hℓ, show (inhomogeneousCochains.d A n).hom c = 0 from hc]
  funext q
  exact map_zero ℓ

theorem kills_iff (A : Rep.{0} T G) (I : Ideal T) (n : ℕ) :
    Kills I (groupCohomology A n) ↔ ∀ t ∈ I, ∀ c, ArithmeticGroupCohomology.IsCoc A n c → ArithmeticGroupCohomology.IsCob A n (t • c) := by
  constructor
  · intro h t ht c hc
    have e := iCocycles_mk (A := A) c hc
    have h1 := (ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff A n (t • cocyclesMk c hc)).1 (by rw [map_smul, h t ht])
    rwa [map_smul, e] at h1
  · intro h t ht x
    obtain ⟨z, rfl⟩ := ArithmeticGroupCohomology.CupProductInjectivity₂.pi_surj A n x
    rw [← map_smul, ArithmeticGroupCohomology.CupProductInjectivity₂.pi_zero_iff, map_smul]
    exact h t ht _ (ArithmeticGroupCohomology.CocyclesAsFunctions.d_hom_iCocycles_eq_zero A n z)

theorem finitePowerAlongGroupIso_holds : MonomialCocycleStatements.FinitePowerAlongGroupIso := by
  intro T G Q E _ _ _ _ ψ B M L I a hL hk
  classical
  rw [kills_iff] at hk ⊢
  intro t ht c hc
  let ℓ : E → B.V →+ M.V := fun e => (LinearMap.proj e ∘ₗ L.toLinearMap).toAddMonoidHom
  have hℓ : ∀ e h v, ℓ e (B.ρ (ψ.symm.toMonoidHom h) v) = M.ρ h (ℓ e v) := by
    intro e h v
    show L _ e = _
    rw [hL]
    simp [ℓ]
  have hw : ∀ e, ArithmeticGroupCohomology.IsCob M a (t • fun q => ℓ e (c (ψ.symm.toMonoidHom ∘ q))) :=
    fun e => hk t ht _ (isCocycle_pullback _ B M (ℓ e) (hℓ e) a c hc)
  have hback : ∀ (e : E) (γ : Fin a → G), ℓ e (c (ψ.symm.toMonoidHom ∘ (ψ.toMonoidHom ∘ γ))) = L (c γ) e := by
    intro e γ
    have : ψ.symm.toMonoidHom ∘ (ψ.toMonoidHom ∘ γ) = γ := by funext i; simp
    rw [this]; rfl
  cases a with
  | zero =>
    show t • c = 0
    funext γ
    apply L.injective
    funext e
    have h0 : (t • fun q => ℓ e (c (ψ.symm.toMonoidHom ∘ q))) = 0 := hw e
    have h1 := congrFun h0 (ψ.toMonoidHom ∘ γ)
    simp only [Pi.smul_apply, Pi.zero_apply] at h1
    rw [hback] at h1
    simp [h1]
  | succ a =>
    choose g hg using hw
    let ℓ' : E → M.V →+ B.V := fun e => (L.symm.toLinearMap ∘ₗ LinearMap.single T (fun _ => M.V) e).toAddMonoidHom
    have hℓ' : ∀ e h v, ℓ' e (M.ρ (ψ.toMonoidHom h) v) = B.ρ h (ℓ' e v) := by
      intro e h v
      apply L.injective
      funext e'
      show L (L.symm (Pi.single e _)) e' = L (B.ρ h (L.symm (Pi.single e v))) e'
      rw [hL, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      rcases eq_or_ne e' e with rfl | hne
      · simp
      · simp [hne]
    refine ⟨∑ e, fun γ => ℓ' e (g e (ψ.toMonoidHom ∘ γ)), ?_⟩
    have hd : ∀ e, (inhomogeneousCochains.d B a).hom (fun γ => ℓ' e (g e (ψ.toMonoidHom ∘ γ))) =
        fun γ => ℓ' e ((t • fun q => ℓ e (c (ψ.symm.toMonoidHom ∘ q))) (ψ.toMonoidHom ∘ γ)) := by
      intro e
      rw [d_pull _ M B (ℓ' e) (hℓ' e), hg]
    rw [map_sum, Finset.sum_congr rfl fun e _ => hd e]
    funext γ
    rw [Finset.sum_apply]
    apply L.injective
    funext e'
    simp only [Pi.smul_apply, hback, map_sum, ℓ', AddMonoidHom.coe_coe, LinearMap.toAddMonoidHom_coe,
      LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, map_smul]
    rw [Finset.sum_apply, Finset.sum_eq_single e']
    · simp
    · intro b _ hb; simp [hb.symm]
    · simp

end ProductKillingPullback
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace MonomialCocycleProof
variable {Λ N : Type} [CommRing Λ] [Group N]

theorem contract_zero_succ {b : ℕ} (γ : Fin (b + 2) → N) (k : Fin b) :
    Fin.contractNth 0 (· * ·) γ k.succ = γ k.succ.succ := by
  simp [Fin.contractNth, Fin.lt_def, Fin.ext_iff]

theorem contract_zero_zero {b : ℕ} (γ : Fin (b + 2) → N) :
    Fin.contractNth 0 (· * ·) γ 0 = γ 0 * γ 1 := by
  simp [Fin.contractNth]

theorem contract_succ_zero {b : ℕ} (γ : Fin (b + 2) → N) (j : Fin (b + 1)) :
    Fin.contractNth j.succ (· * ·) γ 0 = γ 0 := by
  simp [Fin.contractNth]

theorem contract_succ_succ {b : ℕ} (γ : Fin (b + 2) → N) (j : Fin (b + 1)) (k : Fin b) :
    Fin.contractNth j.succ (· * ·) γ k.succ = Fin.contractNth j (· * ·) (Fin.tail γ) k := by
  simp only [Fin.contractNth, Fin.tail, Fin.lt_def, Fin.val_succ]
  split_ifs <;> first | omega | rfl

theorem prod_contractNth_telescoping : ∀ (b : ℕ) (Y : Fin b → N → Λ), (∀ i g h, Y i (g * h) = Y i g + Y i h) → ∀ γ : Fin (b + 1) → N,
    (∏ i, Y i (γ i.succ)) + ∑ j : Fin (b + 1), ((-1 : ℤ) ^ ((j : ℕ) + 1)) • ∏ i, Y i (Fin.contractNth j (· * ·) γ i) = 0 := by
  intro b
  induction b with
  | zero => intro Y _ γ; simp
  | succ b ih =>
    intro Y hY γ
    have h := ih (fun i => Y i.succ) (fun i g h => hY i.succ g h) (Fin.tail γ)
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.prod_univ_succ (fun i => Y i (Fin.contractNth _ (· * ·) γ i)), contract_zero_zero, contract_zero_succ,
      contract_succ_zero, contract_succ_succ, hY]
    have e1 : (∑ x : Fin (b + 1), ((-1 : ℤ) ^ ((x.succ : ℕ) + 1)) •
        (Y 0 (γ 0) * ∏ i : Fin b, Y i.succ (Fin.contractNth x (· * ·) (Fin.tail γ) i))) =
        -(Y 0 (γ 0) * ∑ x : Fin (b + 1), ((-1 : ℤ) ^ ((x : ℕ) + 1)) •
          ∏ i : Fin b, Y i.succ (Fin.contractNth x (· * ·) (Fin.tail γ) i)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, mul_smul_comm]
    rw [e1]
    have e2 : (∑ x : Fin (b + 1), ((-1 : ℤ) ^ ((x : ℕ) + 1)) •
        ∏ i : Fin b, Y i.succ (Fin.contractNth x (· * ·) (Fin.tail γ) i)) =
        -∏ i : Fin b, Y i.succ (Fin.tail γ i.succ) := eq_neg_of_add_eq_zero_right h
    rw [e2]
    simp only [Fin.tail, Fin.val_zero, zero_add, pow_one, neg_smul, one_smul, Fin.succ_zero_eq_one]
    ring

def viaAdd {T V : Type} [CommRing T] [AddCommGroup V] [Module T V] (φ : Λ → T) (h : Via φ V) (v : V) : Λ →+ V where
  toFun a := φ a • v
  map_zero' := by
    have h0 := (h.2 0 0 v).1
    rw [add_zero] at h0
    exact add_left_cancel (h0.symm.trans (add_zero _).symm)
  map_add' a b := (h.2 a b v).1

theorem monoCoc : MonomialCocycleStatements.MonomialIsCocycle := by
  intro T Λ N _ _ _ A R b y φ e v hv hA hy
  show (inhomogeneousCochains.d A b).hom _ = 0
  funext γ
  rw [ArithmeticGroupCohomology.CocyclesAsFunctions.d_int, hA]
  have ht := prod_contractNth_telescoping b (fun i g => y g (e i)) (fun i g h => by rw [hy]; rfl) γ
  have h1 := congrArg (viaAdd φ hv v) ht
  rw [map_add, map_sum, map_zero] at h1
  simp only [map_zsmul] at h1
  exact h1

end MonomialCocycleProof
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace SameCocyclesChangeOfRing
variable {T Λ N : Type} [CommRing T] [CommRing Λ] [Group N]

def viaMod {V : Type} [AddCommGroup V] [Module T V] (φ : Λ → T) (h : Via φ V) : Module Λ V where
  smul a x := φ a • x
  one_smul := h.1
  mul_smul a b x := (h.2 a b x).2
  smul_zero a := smul_zero _
  smul_add a x y := smul_add _ _ _
  add_smul a b x := (h.2 a b x).1
  zero_smul x := map_zero (MonomialCocycleProof.viaAdd φ h x)

theorem d_same (A : Rep.{0} T N) (hA : ∀ g x, A.ρ g x = x) [Module Λ A.V] (b : ℕ) (c : (Fin b → N) → A.V)
    (γ : Fin (b + 1) → N) :
    (inhomogeneousCochains.d (Rep.trivial Λ N A.V) b).hom c γ = (inhomogeneousCochains.d A b).hom c γ := by
  rw [ArithmeticGroupCohomology.CocyclesAsFunctions.d_int, ArithmeticGroupCohomology.CocyclesAsFunctions.d_int, hA]
  rfl

theorem isCocycle_trivial_iff_of_trivial_action (A : Rep.{0} T N) (hA : ∀ g x, A.ρ g x = x) [Module Λ A.V] (b : ℕ) (c : (Fin b → N) → A.V) :
    ArithmeticGroupCohomology.IsCoc (Rep.trivial Λ N A.V) b c ↔ ArithmeticGroupCohomology.IsCoc A b c := by
  constructor
  · intro h
    show (inhomogeneousCochains.d A b).hom c = 0
    funext γ
    rw [← d_same (Λ := Λ) A hA b c γ]
    exact congrFun h γ
  · intro h
    show (inhomogeneousCochains.d (Rep.trivial Λ N A.V) b).hom c = 0
    funext γ
    rw [d_same (Λ := Λ) A hA b c γ]
    exact congrFun h γ

theorem cob_same (A : Rep.{0} T N) (hA : ∀ g x, A.ρ g x = x) [Module Λ A.V] (b : ℕ) (c : (Fin b → N) → A.V) :
    ArithmeticGroupCohomology.IsCob (Rep.trivial Λ N A.V) b c ↔ ArithmeticGroupCohomology.IsCob A b c := by
  cases b with
  | zero => exact Iff.rfl
  | succ b =>
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨g, ?_⟩
      funext γ
      rw [← d_same (Λ := Λ) A hA b g γ]
      exact congrFun hg γ
    · rintro ⟨g, hg⟩
      refine ⟨g, ?_⟩
      funext γ
      rw [d_same (Λ := Λ) A hA b g γ]
      exact congrFun hg γ

end SameCocyclesChangeOfRing
end WeightedShifting
end
end
section
open CategoryTheory groupCohomology
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace MonomialCochainCohomologyMap
variable {T Λ Γ Q : Type} [CommRing T] [CommRing Λ] [Group Γ] [Group Q] (π : Γ →* Q) {R b : ℕ}
  (y : Γ → Fin R → Λ) (φ : Λ → T) (M : Rep.{0} T Q)

theorem triv_ker (g : π.ker) (x : M.V) : (Rep.res π.ker.subtype (Rep.res π M)).ρ g x = x := by
  show M.ρ (π (g : Γ)) x = x
  rw [MonoidHom.mem_ker.1 g.2, map_one]
  rfl

def cE (g : {e : Fin b → Fin R // StrictMono e} → M.V) : (Fin b → π.ker) → M.V :=
  fun γ => ∑ e, φ (mono y e.1 (fun i => (γ i : Γ))) • g e

theorem isCocycle_cE (hy : ∀ g h, y (g * h) = y g + y h) (hv : Via φ M.V) (g : {e : Fin b → Fin R // StrictMono e} → M.V) :
    ArithmeticGroupCohomology.IsCoc (Rep.res π.ker.subtype (Rep.res π M)) b (cE π y φ M g) := by
  have e1 : cE π y φ M g = ∑ e, fun γ : Fin b → π.ker => φ (mono y e.1 (fun i => (γ i : Γ))) • g e := by
    funext γ
    simp [cE, Finset.sum_apply]
  show (inhomogeneousCochains.d _ b).hom _ = 0
  rw [e1, map_sum]
  refine Finset.sum_eq_zero fun e _ => ?_
  exact MonomialCocycleProof.monoCoc T Λ π.ker (Rep.res π.ker.subtype (Rep.res π M)) R b (fun n => y n) φ e.1 (g e) hv
    (triv_ker π M) (fun g h => hy g h)

theorem mk_eq {G : Type} [Group G] (A : Rep.{0} T G) (c : (Fin b → G) → A.V) (h : ArithmeticGroupCohomology.IsCoc A b c) (z : cocycles A b)
    (hz : (iCocycles A b z : (Fin b → G) → A.V) = c) : cocyclesMk c h = z := by
  apply (ModuleCat.mono_iff_injective (iCocycles A b)).1 inferInstance
  rw [iCocycles_mk (A := A) c h, hz]

def monomialToCohomology (hy : ∀ g h, y (g * h) = y g + y h) (hv : Via φ M.V) :
    ({e : Fin b → Fin R // StrictMono e} → M.V) →ₗ[T] groupCohomology (Rep.res π.ker.subtype (Rep.res π M)) b where
  toFun g := groupCohomology.π _ b (cocyclesMk (cE π y φ M g) (isCocycle_cE π y φ M hy hv g))
  map_add' g₁ g₂ := by
    rw [← map_add]
    congr 1
    apply mk_eq
    rw [map_add, iCocycles_mk _ (isCocycle_cE π y φ M hy hv g₁), iCocycles_mk _ (isCocycle_cE π y φ M hy hv g₂)]
    funext γ
    simp [cE, Finset.sum_add_distrib, smul_add]
  map_smul' t g := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    apply mk_eq
    rw [map_smul, iCocycles_mk _ (isCocycle_cE π y φ M hy hv g)]
    funext γ
    simp [cE, Finset.smul_sum, smul_comm t]

end MonomialCochainCohomologyMap
end WeightedShifting
end
end
section
open ArithmeticGroupCohomology (IsCoc IsCob)
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace StrictMonoExpansion
variable {Λ Γ Q : Type} [CommRing Λ] [Group Γ] [Group Q] {R : ℕ}

abbrev StrictMonoTuple (R b : ℕ) := {e : Fin b → Fin R // StrictMono e}

abbrev wRep (Λ Q : Type) [CommRing Λ] [Group Q] (R b : ℕ) : Rep.{0} Λ Q := Rep.trivial Λ Q (StrictMonoTuple R b → Λ)

def omegaM (y : Γ → Fin R → Λ) (b : ℕ) (γ : Fin b → Γ) : StrictMonoTuple R b → Λ := fun e => mono y e.1 γ

def strictMonoTupleBasisVector {b : ℕ} (s : StrictMonoTuple R b) : StrictMonoTuple R b → Λ := fun j => if s = j then 1 else 0

theorem proj_W (b : ℕ) : Module.Projective Λ (StrictMonoTuple R b → Λ) := inferInstance

def monoMul (Λ : Type) [CommRing Λ] (R b : ℕ) : MultilinearMap Λ (fun _ : Fin b => Fin R → Λ) (StrictMonoTuple R b → Λ) :=
  MultilinearMap.pi fun e : StrictMonoTuple R b =>
    (MultilinearMap.mkPiAlgebra Λ (Fin b) Λ).compLinearMap fun j => LinearMap.proj (e.1 j)

theorem monoMul_apply (b : ℕ) (v : Fin b → Fin R → Λ) (e : StrictMonoTuple R b) : monoMul Λ R b v e = ∏ j, v j (e.1 j) := by
  simp [monoMul]

theorem isCocycle_res_omegaM (π : Γ →* Q) (y : Γ → Fin R → Λ) (hy : ∀ g h, y (g * h) = y g + y h) (b : ℕ) :
    IsCoc (Rep.res π (wRep Λ Q R b)) b (omegaM y b) := by
  have h := ArithmeticGroupCohomology.InitialProductCocycle.isCocycle_multilinear_translates (Rep.res π (wRep Λ Q R b)) (Representation.trivial Λ Γ (Fin R → Λ)) y
    (fun g h => by simp [hy]) (monoMul Λ R b) (fun g v => by simp)
  have e : (fun γ : Fin b → Γ => monoMul Λ R b fun j =>
      Representation.trivial Λ Γ (Fin R → Λ) (ArithmeticGroupCohomology.headProd γ j) (y (γ j))) = omegaM y b := by
    funext γ s
    simp [monoMul_apply, omegaM, mono]
  rwa [e] at h

theorem expand {b : ℕ} {M : Type} [AddCommGroup M] [Module Λ M] (f : (StrictMonoTuple R b → Λ) →ₗ[Λ] M) (x : StrictMonoTuple R b → Λ) :
    f x = ∑ s, x s • f (strictMonoTupleBasisVector s) := by
  rw [LinearMap.pi_apply_eq_sum_univ f x]; rfl

theorem sum_sub {b : ℕ} {M : Type} [AddCommGroup M] (g : (Fin b → Fin R) → M) :
    ∑ e ∈ Finset.univ.filter (fun e : Fin b → Fin R => StrictMono e), g e = ∑ s : StrictMonoTuple R b, g s.1 :=
  Finset.sum_subtype _ (fun e => by simp) g

end StrictMonoExpansion
end WeightedShifting
end
end
