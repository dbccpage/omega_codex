import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.TraceCharacterisation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.DiagonalPermutation
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.BruhatDecomposition
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.LevelIdeal
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.FunctionSpaces
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace DoubleCosetSystemLemmas
open T
def IsDoubleCosetTransversal {G : Type} [Group G] (J : Subgroup G) (g : G) (Z : Finset G) : Prop :=
  (∀ z ∈ Z, ∃ c ∈ J, ∃ c' ∈ J, z = c * g * c') ∧ ∀ c ∈ J, ∃! z, z ∈ Z ∧ z⁻¹ * (c * g) ∈ J
def Supp {F : Type} [Field F] [NumberField F] {p : ℕ} {w : Fin p → IsDedekindDomain.HeightOneSpectrum (𝓞 F)} {m : ℕ}
    (S : Set (Fin p)) (x : GQ w m) : Prop := ∀ i, i ∉ S → x i = 1
def Cnt : Prop := ∀ (F : Type) [Field F] [NumberField F] (q m M : ℕ) (w : Fin q → IsDedekindDomain.HeightOneSpectrum (𝓞 F))
  (π u : ∀ i, (TameTaylorWilesSystems.Fv (w i))ˣ), (∀ i, NormFunctor.TaylorWilesLocalData₂ M (π i) (u i)) → ∀ (s : NormFunctor.WQ q m) (Zs : Finset (GQ w m)),
  IsDoubleCosetTransversal (IwahoriPowerSubgroupPi w m M) (NormFunctor.permElementPi s) Zs → (Zs.card : ZMod M) = 1
def Ext : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (m l q : ℕ) (U : Ultrafilter ℕ) (Λ : AuxiliaryLocalData L l q U)
  (Λ₂ : AuxiliaryLocalData L l (q + q) U) (𝒬 : GlobalLevelData Λ m (GLa L m)) (𝒬₂ : GlobalLevelData Λ₂ m (GLa L m)) (Jl : LvJ L m) ix ix₂,
  GeneralLinearGlobalData 𝒬 Jl ix → GeneralLinearGlobalData 𝒬₂ Jl ix₂ → IsDbl Λ Λ₂ → ∀ n M, ∃ e : GQ (Λ.w n) m →* GQ (Λ₂.w n) m,
    (∀ z, (𝒬₂.D n).j (e z) = (𝒬.D n).j z) ∧ (∀ z i, e z (Fin.natAdd q i) = 1) ∧
    (∀ x : GQ (Λ₂.w n) m, ∃ z, ∀ i, e z (Fin.castAdd q i) = x (Fin.castAdd q i)) ∧
    (∀ z, z ∈ IwahoriPowerSubgroupPi (Λ.w n) m M ↔ e z ∈ IwahoriPowerSubgroupPi (Λ₂.w n) m M) ∧ ∀ s, e (NormFunctor.permElementPi s) = NormFunctor.permElementPi (Fin.append s 1)
def Prod : Prop := ∀ (F : Type) [Field F] [NumberField F] (p m M : ℕ) (w : Fin p → IsDedekindDomain.HeightOneSpectrum (𝓞 F))
  (S : Set (Fin p)) (ga gb : GQ w m) (Za Zb : Finset (GQ w m)), Supp S ga → Supp Sᶜ gb → (∀ z ∈ Za, Supp S z) →
  (∀ z ∈ Zb, Supp Sᶜ z) → IsDoubleCosetTransversal (IwahoriPowerSubgroupPi w m M) ga Za → IsDoubleCosetTransversal (IwahoriPowerSubgroupPi w m M) gb Zb → IsDoubleCosetTransversal (IwahoriPowerSubgroupPi w m M) (ga * gb) (Finset.image₂ (· * ·) Za Zb)
def TraceAbsorbsTransversal : Prop := ∀ (F : Type) [Field F] [NumberField F] (p m M : ℕ) (w : Fin p → IsDedekindDomain.HeightOneSpectrum (𝓞 F))
  (S : Set (Fin p)) (g : GQ w m) (Zb Y : Finset (GQ w m)) (V : Type) [AddCommMonoid V] (φ : GQ w m → V),
  g ∈ MaximalCompactAtQ w m → Supp S g → (∀ z ∈ Zb, Supp S z) → IsDoubleCosetTransversal (IwahoriPowerSubgroupPi w m M) g Zb → (∀ y ∈ Y, y ∈ MaximalCompactAtQ w m ∧ Supp S y) →
  (∀ k ∈ MaximalCompactAtQ w m, Supp S k → ∃! y, y ∈ Y ∧ y⁻¹ * k ∈ IwahoriPowerSubgroupPi w m M) → (∀ u, ∀ k ∈ IwahoriPowerSubgroupPi w m M, φ (u * k) = φ u) →
  ∃ N : GQ w m → ℕ, (∀ u, ∃ Z', IsDoubleCosetTransversal (IwahoriPowerSubgroupPi w m M) g⁻¹ Z' ∧ Z'.card = N u) ∧
    ∑ y ∈ Y, ∑ z ∈ Zb, φ (y * z) = ∑ y ∈ Y, N y • φ y
def Trim : Prop := ∀ (F : Type) [Field F] [NumberField F] (p m M : ℕ) (w : Fin p → IsDedekindDomain.HeightOneSpectrum (𝓞 F))
  (S : Set (Fin p)) (g : GQ w m) (Z : Finset (GQ w m)), Supp S g → IsDoubleCosetTransversal (IwahoriPowerSubgroupPi w m M) g Z →
  ∃ Z' : Finset (GQ w m), (∀ z ∈ Z', Supp S z) ∧ IsDoubleCosetTransversal (IwahoriPowerSubgroupPi w m M) g Z'
end DoubleCosetSystemLemmas
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CastAndMultiples
open T
section
variable {A : Type} [CommRing A] (J : Ideal A) (X : ModuleCat.{0} A)
theorem castHom {k k' : ℕ} (h : k = k') : ∃ f : ((moduleReductionFunctor (J ^ k)).obj X : Type) →+ ((moduleReductionFunctor (J ^ k')).obj X : Type),
    ∀ a, f a = cast (congrArg (fun k => ((moduleReductionFunctor (J ^ k)).obj X : Type)) h) a := by
  subst h; exact ⟨AddMonoidHom.id _, fun a => rfl⟩
theorem nsmul_eq_zero_of_natCast_mem_pow (c : ℕ) (k : ℕ) (h : k = 0 ∨ (c : A) ∈ J ^ k) (v : ((moduleReductionFunctor (J ^ k)).obj X : Type)) : c • v = 0 := by
  obtain ⟨x, rfl⟩ : ∃ x : X, (Submodule.Quotient.mk x : X ⧸ (J ^ k • ⊤ : Submodule A X)) = v :=
    Submodule.Quotient.mk_surjective _ v
  refine (show (c • (Submodule.Quotient.mk x : X ⧸ (J ^ k • ⊤ : Submodule A X))) = 0 from ?_)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  rcases h with h | h
  · subst h; rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]; trivial
  · rw [← Nat.cast_smul_eq_nsmul A]; exact Submodule.smul_mem_smul h trivial
theorem nsmulMod {V : Type} [AddCommMonoid V] {c : ℕ} (hk : ∀ v : V, c • v = 0) (N : ℕ) (v : V) : N • v = (N % c) • v := by
  conv_lhs => rw [← Nat.div_add_mod N c]
  rw [add_nsmul, mul_comm, mul_nsmul, hk, zero_add]
theorem nsmulOne {V : Type} [AddCommMonoid V] {c : ℕ} (hk : ∀ v : V, c • v = 0) (N : ℕ) (hN : (N : ZMod c) = 1) (v : V) :
    N • v = v := by
  have h1 : N % c = 1 % c := by
    have := (ZMod.natCast_eq_natCast_iff' N 1 c).1 (by rw [hN, Nat.cast_one]); exact this
  rw [nsmulMod hk, h1, ← nsmulMod hk, one_nsmul]
end
end CastAndMultiples
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace SupportCommutation
open T DoubleCosetSystemLemmas
section
variable {F : Type} [Field F] [NumberField F] {p m : ℕ} {w : Fin p → IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
theorem mul_comm_of_supp_compl {S : Set (Fin p)} {a b : GQ w m} (ha : Supp S a) (hb : Supp Sᶜ b) : a * b = b * a := by
  funext i
  show a i * b i = b i * a i
  by_cases h : i ∈ S
  · rw [hb i (fun h' => h' h), mul_one, one_mul]
  · rw [ha i h, mul_one, one_mul]
theorem permElementPi_inv (t : NormFunctor.WQ p m) : (NormFunctor.permElementPi (w := w) t)⁻¹ = NormFunctor.permElementPi t⁻¹ := by
  rw [inv_eq_iff_mul_eq_one, ← NormFunctor.DiagonalPermutationIdentities.permElementPi_mul, mul_inv_cancel, NormFunctor.DiagonalPermutationIdentities.permElementPi_one]
end
section
variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin (q + q) → IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
def sQ (q : ℕ) : Set (Fin (q + q)) := Set.range (Fin.castAdd q)
theorem nat_not (i : Fin q) : Fin.natAdd q i ∉ sQ q := by
  rintro ⟨j, hj⟩; have := congrArg Fin.val hj; simp at this; omega
theorem app_mul (s₁ s' : NormFunctor.WQ q m) : (Fin.append s₁ 1 : NormFunctor.WQ (q + q) m) * Fin.append 1 s' = Fin.append s₁ s' := by
  funext i
  induction i using Fin.addCases with
  | left j => simp only [Pi.mul_apply, Fin.append_left]; exact mul_one _
  | right j => simp only [Pi.mul_apply, Fin.append_right]; exact one_mul _
theorem permElementPi_mul_append (s₁ s' : NormFunctor.WQ q m) :
    NormFunctor.permElementPi (w := w) (Fin.append s₁ 1) * NormFunctor.permElementPi (Fin.append 1 s') = NormFunctor.permElementPi (Fin.append s₁ s') := by
  rw [← NormFunctor.DiagonalPermutationIdentities.permElementPi_mul, app_mul]
theorem supp_l (s₁ : NormFunctor.WQ q m) : Supp (sQ q) (NormFunctor.permElementPi (w := w) (Fin.append s₁ 1)) := by
  intro i hi
  induction i using Fin.addCases with
  | left j => exact absurd ⟨j, rfl⟩ hi
  | right j => show NormFunctor.permutationElement₂ _ _ = 1; rw [Fin.append_right]; exact NormFunctor.DiagonalPermutationIdentities.permutationElement_one
theorem supp_r (s' : NormFunctor.WQ q m) : Supp (sQ q)ᶜ (NormFunctor.permElementPi (w := w) (Fin.append 1 s')) := by
  intro i hi
  induction i using Fin.addCases with
  | left j => show NormFunctor.permutationElement₂ _ _ = 1; rw [Fin.append_left]; exact NormFunctor.DiagonalPermutationIdentities.permutationElement_one
  | right j => exact absurd (nat_not j) hi
theorem supp_c {x : GQ w m} : Supp (sQ q)ᶜ x ↔ ∀ i, x (Fin.castAdd q i) = 1 := by
  constructor
  · intro h i; exact h _ (fun h' => h' ⟨i, rfl⟩)
  · intro h i hi
    obtain ⟨j, rfl⟩ := not_not.1 hi
    exact h j
end
end SupportCommutation
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace EmbeddedDoubleCosetSum
open T DoubleCosetSystemLemmas SupportCommutation
section
variable {F : Type} [Field F] [NumberField F] {q m M : ℕ} {w₁ : Fin q → IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
  {w : Fin (q + q) → IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
theorem mem_iwahoriPowerSubgroupPi_iff_mem {c c' : GQ w m} (h1 : ∀ i, c (Fin.castAdd q i) = c' (Fin.castAdd q i))
    (h2 : ∀ i, c (Fin.natAdd q i) ∈ NormFunctor.IwahoriPowerSubgroup (w (Fin.natAdd q i)) m M ∧ c' (Fin.natAdd q i) ∈ NormFunctor.IwahoriPowerSubgroup (w (Fin.natAdd q i)) m M) :
    c ∈ IwahoriPowerSubgroupPi w m M ↔ c' ∈ IwahoriPowerSubgroupPi w m M := by
  simp only [Subgroup.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro h i
    induction i using Fin.addCases with
    | left j => rw [← h1]; exact h _
    | right j => exact (h2 j).2
  · intro h i
    induction i using Fin.addCases with
    | left j => rw [h1]; exact h _
    | right j => exact (h2 j).1
variable (e : GQ w₁ m →* GQ w m) (hnat : ∀ z i, e z (Fin.natAdd q i) = 1)
  (honto : ∀ x : GQ w m, ∃ z, ∀ i, e z (Fin.castAdd q i) = x (Fin.castAdd q i))
  (hK : ∀ z, z ∈ IwahoriPowerSubgroupPi w₁ m M ↔ e z ∈ IwahoriPowerSubgroupPi w m M)
include hnat in
theorem supp_e (z : GQ w₁ m) : Supp (sQ q) (e z) := by
  intro i hi
  induction i using Fin.addCases with
  | left j => exact absurd ⟨j, rfl⟩ hi
  | right j => exact hnat z j
include hnat honto hK in
theorem eDc {g : GQ w₁ m} {Z : Finset (GQ w₁ m)} (hZ : IsDoubleCosetTransversal (IwahoriPowerSubgroupPi w₁ m M) g Z) : IsDoubleCosetTransversal (IwahoriPowerSubgroupPi w m M) (e g) (Z.image e) := by
  refine ⟨fun x hx => ?_, fun c hc => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hZ.1 z hz
    exact ⟨e a, (hK a).1 ha, e b, (hK b).1 hb, by rw [map_mul, map_mul]⟩
  obtain ⟨z₀, hz₀⟩ := honto c
  have hcn : ∀ i, c (Fin.natAdd q i) ∈ NormFunctor.IwahoriPowerSubgroup (w (Fin.natAdd q i)) m M := fun i =>
    (Subgroup.mem_pi _).1 hc _ (Set.mem_univ _)
  have hz₀K : z₀ ∈ IwahoriPowerSubgroupPi w₁ m M := by
    rw [hK, mem_iwahoriPowerSubgroupPi_iff_mem (c' := c) hz₀ (fun i => ⟨by rw [hnat]; exact one_mem _, hcn i⟩)]; exact hc
  have key : ∀ z, (e z)⁻¹ * (c * e g) ∈ IwahoriPowerSubgroupPi w m M ↔ z⁻¹ * (z₀ * g) ∈ IwahoriPowerSubgroupPi w₁ m M := by
    intro z
    rw [hK, map_mul, map_mul, map_inv]
    refine mem_iwahoriPowerSubgroupPi_iff_mem (fun i => ?_) (fun i => ⟨?_, ?_⟩)
    · simp only [Pi.mul_apply, Pi.inv_apply, hz₀]
    · simp only [Pi.mul_apply, Pi.inv_apply, hnat, inv_one, one_mul, mul_one]; exact hcn i
    · simp only [Pi.mul_apply, Pi.inv_apply, hnat, inv_one, mul_one]; exact one_mem _
  obtain ⟨z, ⟨hzZ, hz⟩, hu⟩ := hZ.2 z₀ hz₀K
  refine ⟨e z, ⟨Finset.mem_image_of_mem _ hzZ, (key z).2 hz⟩, fun x ⟨hx, hx'⟩ => ?_⟩
  obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hx
  rw [hu z' ⟨hz', (key z').1 hx'⟩]
end
section
variable {G : Type} [Group G]
theorem sum_img₂ [DecidableEq G] {V : Type} [AddCommMonoid V] (Za Zb : Finset G) (hi : Set.InjOn (fun p : G × G => p.1 * p.2) (Za ×ˢ Zb))
    (f : G → V) : ∑ x ∈ Finset.image₂ (· * ·) Za Zb, f x = ∑ a ∈ Za, ∑ b ∈ Zb, f (a * b) := by
  rw [← Finset.image_uncurry_product, Finset.sum_image (g := Function.uncurry fun x1 x2 : G => x1 * x2)
    (fun x hx y hy h => hi (by rw [← Finset.coe_product]; exact hx) (by rw [← Finset.coe_product]; exact hy) h), Finset.sum_product]
  rfl
end
end EmbeddedDoubleCosetSum
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LevelEmbeddingSums
open T DoubleCosetSystemLemmas SupportCommutation
theorem sum_app {q m : ℕ} {V : Type} [AddCommMonoid V] (G : NormFunctor.WQ (q + q) m → V) :
    ∑ s, G s = ∑ s₁ : NormFunctor.WQ q m, ∑ s' : NormFunctor.WQ q m, G (Fin.append s₁ s') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv q q) _ _ (fun p => rfl)).symm
theorem card_weylProduct_eq_factorial_pow (q m : ℕ) : Fintype.card (NormFunctor.WQ q m) = m.factorial ^ q := by
  simp [NormFunctor.WQ, Fintype.card_perm]
theorem sum_map_map_val_eq_sum {α β V : Type} [AddCommMonoid V] (Z : Finset α) (j : α → β) (f : β → V) :
    ((Z.val.map j).map f).sum = ∑ a ∈ Z, f (j a) := by
  rw [Multiset.map_map]; rfl
section
variable {F : Type} [Field F] [NumberField F] {p m M : ℕ} {w : Fin p → IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
theorem iwahoriPowerSubgroupPi_le₂ : IwahoriPowerSubgroupPi w m M ≤ MaximalCompactAtQ w m := fun g hg => NormFunctor.DiagonalPermutationIdentities.iwahori_le_maximalCompactAtQ (fun i hi => (hg i hi).1)
theorem supp_inj {S : Set (Fin p)} {a a' b b' : GQ w m} (ha : Supp S a) (ha' : Supp S a') (hb : Supp Sᶜ b)
    (hb' : Supp Sᶜ b') (h : a * b = a' * b') : a = a' ∧ b = b' := by
  constructor <;> funext i <;> have hi := congrFun h i <;> simp only [Pi.mul_apply] at hi <;> by_cases hS : i ∈ S
  · rwa [hb i (fun h' => h' hS), hb' i (fun h' => h' hS), mul_one, mul_one] at hi
  · rw [ha i hS, ha' i hS]
  · rw [hb i (fun h' => h' hS), hb' i (fun h' => h' hS)]
  · rwa [ha i hS, ha' i hS, one_mul, one_mul] at hi
variable {𝒢 : Type} [Group 𝒢] {K : Subgroup 𝒢} (D : NormFunctor.HyperspecialFactorData w m 𝒢 K)
theorem j_lev {c : GQ w m} (hc : c ∈ IwahoriPowerSubgroupPi w m M) : D.j c ∈ D.lev (IwahoriPowerSubgroupPi w m M) :=
  ⟨D.jK c (iwahoriPowerSubgroupPi_le₂ hc), by show D.p (D.j c) ∈ IwahoriPowerSubgroupPi w m M; rw [D.pj]; exact hc⟩
theorem j_inj : Function.Injective D.j := fun a b h => by rw [← D.pj a, h, D.pj]
end
end LevelEmbeddingSums
end Classicality
end
end
section

open ChangeOfWeight Filter NumberField MvPolynomial CategoryTheory
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq)
open NormFunctor (LvJ IsHyperspecialOutsideLevel MaximalCompactAtQ IwahoriPowerSubgroupPi GQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TraceHeckeAssembly
open T DoubleCosetSystemLemmas SupportCommutation LevelEmbeddingSums
theorem asm (hE : Ext) (hP : DoubleCosetSystemLemmas.Prod) (hA : TraceAbsorbsTransversal) (hT : Trim) (hC : Cnt) : TraceHeckeCompatibility.TraceHeckeIdentity := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hG hJ hA' hη hl Λ₂ 𝒬₂ ix₂ c₂ Pk₂ hD hG₂ hκ hix hcp hc
    n Y hY
  obtain ⟨e, hej, hnat, honto, hK, hprm⟩ := hE L m l q U Λ Λ₂ 𝒬 𝒬₂ Jl ix ix₂ hG hG₂ hD n (l ^ n)
  have hZ1 : ∀ s₁ : NormFunctor.WQ q m, ∃ Z : Finset (GQ (Λ.w n) m), IsDoubleCosetTransversal (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (NormFunctor.permElementPi s₁) Z := fun s₁ => by
    obtain ⟨X, Z, -, h1, h2⟩ := NormFunctor.SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬.D n) (IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) (NormFunctor.permElementPi s₁) (NormFunctor.AntitoneHeckeRelation.finite_heckeQuotient_iwahoriPowerSubgroupPi _)
    exact ⟨Z, h1, h2⟩
  choose Z₁ hZ₁ using hZ1
  have hZ2 : ∀ s' : NormFunctor.WQ q m, ∃ Z : Finset (GQ (Λ₂.w n) m), (∀ z ∈ Z, Supp (sQ q)ᶜ z) ∧
      IsDoubleCosetTransversal (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) (NormFunctor.permElementPi (Fin.append 1 s')) Z := fun s' => by
    obtain ⟨X, Z, -, h1, h2⟩ := NormFunctor.SphericalDoubleCosets₂.exists_doubleCoset_reps_of_finite (𝒬₂.D n) (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) (NormFunctor.permElementPi (Fin.append 1 s'))
      (NormFunctor.AntitoneHeckeRelation.finite_heckeQuotient_iwahoriPowerSubgroupPi _)
    exact hT _ _ _ _ _ _ _ _ (supp_r s') ⟨h1, h2⟩
  choose Zc hZc hZcD using hZ2
  let Zp : NormFunctor.WQ q m → NormFunctor.WQ q m → Finset (GQ (Λ₂.w n) m) := fun s₁ s' =>
    Finset.image₂ (· * ·) ((Z₁ s₁).image e) (Zc s')
  have hZp : ∀ s₁ s', IsDoubleCosetTransversal (IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n)) (NormFunctor.permElementPi (Fin.append s₁ s')) (Zp s₁ s') := fun s₁ s' => by
    have := hP _ _ _ _ _ (sQ q) _ _ _ _ (supp_l s₁) (supp_r s') (fun z hz => by
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hz; exact EmbeddedDoubleCosetSum.supp_e e hnat z) (hZc s')
      (by rw [← hprm]; exact EmbeddedDoubleCosetSum.eDc e hnat honto hK (hZ₁ s₁)) (hZcD s')
    rwa [permElementPi_mul_append] at this
  let Zq : NormFunctor.WQ (q + q) m → Finset (GQ (Λ₂.w n) m) := fun s =>
    Zp (fun i => s (Fin.castAdd q i)) (fun i => s (Fin.natAdd q i))
  have hZq : ∀ s₁ s', Zq (Fin.append s₁ s') = Zp s₁ s' := fun s₁ s' => by
    simp only [Zq, Fin.append_left, Fin.append_right]
  refine ⟨fun s => (Zq s).val.map (𝒬₂.D n).j, fun s₁ => (Z₁ s₁).val.map (𝒬.D n).j, fun s => ?_,
    fun s₁ => ⟨Z₁ s₁, rfl, (hZ₁ s₁).1, (hZ₁ s₁).2⟩, ?_⟩
  · have := hZp (fun i => s (Fin.castAdd q i)) (fun i => s (Fin.natAdd q i))
    rw [Fin.append_castAdd_natAdd] at this
    exact ⟨Zq s, rfl, this.1, this.2⟩
  intro X f₂ hf z
  obtain ⟨xh, hxh⟩ := CastAndMultiples.castHom J X (congrFun hD.κ n)
  have hx : ∀ a, TraceMapCharacterisation.xc hD J n X a = xh a := fun a => by rw [hxh]; rfl
  have hk : ∀ v : CoefficientReduction Λ₂ J n X, (l ^ n) • v = 0 :=
    CastAndMultiples.nsmul_eq_zero_of_natCast_mem_pow J X (l ^ n) (Λ₂.κ n) (by rw [hD.κ, Nat.cast_pow]; exact hκ n)
  have hYs : ∀ y ∈ Y, y ∈ MaximalCompactAtQ (Λ₂.w n) m ∧ Supp (sQ q)ᶜ y := fun y hy => ⟨(hY.1 y hy).1, supp_c.2 (hY.1 y hy).2⟩
  have hYu : ∀ k ∈ MaximalCompactAtQ (Λ₂.w n) m, Supp (sQ q)ᶜ k → ∃! y, y ∈ Y ∧ y⁻¹ * k ∈ IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n) :=
    fun k hk' hs => hY.2 k hk' (supp_c.1 hs)
  have hterm : ∀ (a : GQ (Λ.w n) m) (b y : GQ (Λ₂.w n) m), Supp (sQ q)ᶜ y →
      ((𝒬₂.D n).j (e a * b))⁻¹ • ((𝒬₂.D n).j y)⁻¹ • z = ((𝒬₂.D n).j (y * b))⁻¹ • ((𝒬.D n).j a)⁻¹ • z := by
    intro a b y hy
    have e1 : ((𝒬₂.D n).j (e a * b))⁻¹ • ((𝒬₂.D n).j y)⁻¹ • z = ((𝒬₂.D n).j (y * (e a * b)))⁻¹ • z := by
      rw [smul_smul, ← mul_inv_rev, ← map_mul]
    have e2 : ((𝒬₂.D n).j (y * b))⁻¹ • ((𝒬.D n).j a)⁻¹ • z = ((𝒬₂.D n).j (e a * (y * b)))⁻¹ • z := by
      rw [smul_smul, ← mul_inv_rev, ← hej a, ← map_mul]
    rw [e1, e2, show y * (e a * b) = e a * (y * b) by
      rw [← mul_assoc, ← mul_assoc, ← mul_comm_of_supp_compl (EmbeddedDoubleCosetSum.supp_e e hnat a) hy]]
  have hinj : ∀ s₁ s', Set.InjOn (fun p : GQ (Λ₂.w n) m × GQ (Λ₂.w n) m => p.1 * p.2) ((Z₁ s₁).image e ×ˢ Zc s') := by
    rintro s₁ s' ⟨a, b⟩ hab ⟨a', b'⟩ hab' hm'
    simp only [Set.mem_prod, Finset.mem_coe] at hab hab'
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hab.1
    obtain ⟨x', -, rfl⟩ := Finset.mem_image.1 hab'.1
    obtain ⟨h1, h2⟩ := supp_inj (EmbeddedDoubleCosetSum.supp_e e hnat x) (EmbeddedDoubleCosetSum.supp_e e hnat x') (hZc s' b hab.2) (hZc s' b' hab'.2) hm'
    rw [h1, h2]
  have heinj : ∀ s₁, Set.InjOn e ↑(Z₁ s₁) := fun s₁ a _ b _ hab => j_inj (𝒬.D n) (by rw [← hej, ← hej, hab])
  have step1 : ∀ y ∈ Y, ∑ s, ∑ x ∈ Zq s, f₂ (((𝒬₂.D n).j x)⁻¹ • ((𝒬₂.D n).j y)⁻¹ • z) =
      ∑ s₁, ∑ s', ∑ a ∈ Z₁ s₁, ∑ b ∈ Zc s', f₂ (((𝒬₂.D n).j (y * b))⁻¹ • ((𝒬.D n).j a)⁻¹ • z) := by
    intro y hy
    rw [sum_app]
    refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s' _ => ?_
    rw [hZq]
    simp only [Zp]
    rw [EmbeddedDoubleCosetSum.sum_img₂ _ _ (hinj s₁ s'), Finset.sum_image (heinj s₁)]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hterm a b y (hYs y hy).2]
  have step3 : ∀ (a : GQ (Λ.w n) m) (s' : NormFunctor.WQ q m), ∑ y ∈ Y, ∑ b ∈ Zc s', f₂ (((𝒬₂.D n).j (y * b))⁻¹ • ((𝒬.D n).j a)⁻¹ • z) =
      TraceMapCharacterisation.trZ 𝒬₂ n Y f₂ (((𝒬.D n).j a)⁻¹ • z) := by
    intro a s'
    have hφ : ∀ u, ∀ k ∈ IwahoriPowerSubgroupPi (Λ₂.w n) m (l ^ n), f₂ (((𝒬₂.D n).j (u * k))⁻¹ • ((𝒬.D n).j a)⁻¹ • z) =
        f₂ (((𝒬₂.D n).j u)⁻¹ • ((𝒬.D n).j a)⁻¹ • z) := by
      intro u k hk'
      rw [map_mul, mul_inv_rev, mul_smul]
      exact hf _ (inv_mem (j_lev _ hk')) _
    obtain ⟨N, hN, hs⟩ := hA _ _ _ _ _ (sQ q)ᶜ _ (Zc s') Y (CoefficientReduction Λ₂ J n X)
      (fun u => f₂ (((𝒬₂.D n).j u)⁻¹ • ((𝒬.D n).j a)⁻¹ • z)) (NormFunctor.PermutationDoubleCosets.permElementPi_mem _) (supp_r s') (hZc s') (hZcD s') hYs hYu hφ
    rw [hs]
    refine Finset.sum_congr rfl fun y _ => ?_
    obtain ⟨Z', hZ', hc'⟩ := hN y
    rw [permElementPi_inv] at hZ'
    have h1 := hC _ _ _ _ _ (Λ₂.π n) (Λ₂.u n) (Λ₂.tw n) _ Z' hZ'
    rw [hc'] at h1
    exact CastAndMultiples.nsmulOne hk _ h1 _
  have key : TraceMapCharacterisation.trZ 𝒬₂ n Y (fun z' => ∑ s, (((Zq s).val.map (𝒬₂.D n).j).map fun g => f₂ (g⁻¹ • z')).sum) z =
      ∑ s₁, ∑ a ∈ Z₁ s₁, (m.factorial ^ q) • TraceMapCharacterisation.trZ 𝒬₂ n Y f₂ (((𝒬.D n).j a)⁻¹ • z) := by
    unfold TraceMapCharacterisation.trZ
    simp only [sum_map_map_val_eq_sum]
    rw [Finset.sum_congr rfl step1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun s' _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl fun s' _ => step3 a s', Finset.sum_const, Finset.card_univ, card_weylProduct_eq_factorial_pow]
    rfl
  rw [hx, key, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s₁ _ => ?_
  rw [sum_map_map_val_eq_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_nsmul, hx]
end TraceHeckeAssembly
end Classicality
end
end
section

open NumberField
open NormFunctor (IwahoriPowerSubgroupPi GQ MaximalCompactAtQ IwQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace IwahoriRepresentativeSystems
def IwahoriRepresentativesExist : Prop := ∀ (F : Type) [Field F] [NumberField F] (q m M : ℕ) (w : Fin (q + q) → IsDedekindDomain.HeightOneSpectrum (𝓞 F)),
  ∃ Y' : Finset (GQ w m), (∀ y ∈ Y', y ∈ IwQ w m ∧ ∀ i, y (Fin.castAdd q i) = 1) ∧
    ∀ k ∈ IwQ w m, (∀ i, k (Fin.castAdd q i) = 1) → ∃! y, y ∈ Y' ∧ y⁻¹ * k ∈ IwahoriPowerSubgroupPi w m M
def BruhatTransversalProduct : Prop := ∀ (F : Type) [Field F] [NumberField F] (q m M : ℕ) (w : Fin (q + q) → IsDedekindDomain.HeightOneSpectrum (𝓞 F))
  (Y Y' : Finset (GQ w m)) (Zb : NormFunctor.WQ q m → Finset (GQ w m)) (V : Type) [AddCommMonoid V] (φ : GQ w m → V),
  ((∀ y ∈ Y, y ∈ MaximalCompactAtQ w m ∧ ∀ i, y (Fin.castAdd q i) = 1) ∧
    ∀ k ∈ MaximalCompactAtQ w m, (∀ i, k (Fin.castAdd q i) = 1) → ∃! y, y ∈ Y ∧ y⁻¹ * k ∈ IwahoriPowerSubgroupPi w m M) →
  ((∀ y ∈ Y', y ∈ IwQ w m ∧ ∀ i, y (Fin.castAdd q i) = 1) ∧
    ∀ k ∈ IwQ w m, (∀ i, k (Fin.castAdd q i) = 1) → ∃! y, y ∈ Y' ∧ y⁻¹ * k ∈ IwahoriPowerSubgroupPi w m M) →
  (∀ s, ∀ z ∈ Zb s, ∀ i, z (Fin.castAdd q i) = 1) →
  (∀ s, DoubleCosetSystemLemmas.IsDoubleCosetTransversal (IwahoriPowerSubgroupPi w m M) (NormFunctor.permElementPi (Fin.append (1 : NormFunctor.WQ q m) s)) (Zb s)) →
  (∀ u, ∀ k ∈ IwahoriPowerSubgroupPi w m M, φ (u * k) = φ u) →
  ∑ s, ∑ y ∈ Y', ∑ b ∈ Zb s, φ (y * b) = ∑ y ∈ Y, φ y
def EmbeddingMapsTransversals : Prop := ∀ (F : Type) [Field F] [NumberField F] (q m M : ℕ) (w : Fin q → IsDedekindDomain.HeightOneSpectrum (𝓞 F))
  (w₂ : Fin (q + q) → IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (e : GQ w m →* GQ w₂ m),
  (∀ z i, e z (Fin.natAdd q i) = 1) → (∀ x : GQ w₂ m, ∃ z, ∀ i, e z (Fin.castAdd q i) = x (Fin.castAdd q i)) →
  (∀ z, z ∈ IwahoriPowerSubgroupPi w m M ↔ e z ∈ IwahoriPowerSubgroupPi w₂ m M) →
  ∀ g Z, DoubleCosetSystemLemmas.IsDoubleCosetTransversal (IwahoriPowerSubgroupPi w m M) g Z → DoubleCosetSystemLemmas.IsDoubleCosetTransversal (IwahoriPowerSubgroupPi w₂ m M) (e g) (Z.image e)
end IwahoriRepresentativeSystems
end Classicality
end
end
section

open NumberField
open NormFunctor (IwahoriPowerSubgroupPi GQ MaximalCompactAtQ IwQ)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace IwahoriRepresentativeCut
section
variable {F : Type} [Field F] [NumberField F] {q m : ℕ} {w : Fin (q + q) → IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
def cut (x : GQ w m) : GQ w m := fun i => if (i : ℕ) < q then 1 else x i
theorem cut_mul (x y : GQ w m) : cut (x * y) = cut x * cut y := by
  funext i; simp only [cut, Pi.mul_apply]; split_ifs <;> simp
theorem cut_inv (x : GQ w m) : cut x⁻¹ = (cut x)⁻¹ := by
  funext i; simp only [cut, Pi.inv_apply]; split_ifs <;> simp
theorem cut_mem {U : ∀ i, Subgroup (TameTaylorWilesSystems.Gv (w i) m)} {x : GQ w m} (hx : x ∈ Subgroup.pi Set.univ U) :
    cut x ∈ Subgroup.pi Set.univ U := by
  intro i _
  simp only [cut]; split_ifs
  · exact (U i).one_mem
  · exact hx i trivial
theorem cut_one (x : GQ w m) (j : Fin q) : cut x (Fin.castAdd q j) = 1 := by
  simp [cut]
theorem cut_eq {x : GQ w m} (hx : ∀ j, x (Fin.castAdd q j) = 1) : cut x = x := by
  funext i; simp only [cut]; split_ifs with h
  · exact (hx ⟨i, h⟩).symm
  · rfl
end
theorem iwahoriRepresentativesExist_holds : IwahoriRepresentativeSystems.IwahoriRepresentativesExist := by
  intro F _ _ q m M w
  have hKI : IwahoriPowerSubgroupPi w m M ≤ IwQ w m := NormFunctor.PermutationDoubleCosets.iwahoriPowerSubgroupPi_le_iwahoriPi _
  have : Finite (IwQ w m ⧸ TameTaylorWilesSystems.cap (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1) := NormFunctor.AntitoneHeckeRelation.finite_heckeQuotient_of_mem_levels (M := M) (by simp) (by simp) 1
  haveI := Fintype.ofFinite (IwQ w m ⧸ TameTaylorWilesSystems.cap (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1)
  let ρ : GQ w m → GQ w m := fun t => cut ((QuotientGroup.mk t : GQ w m ⧸ IwahoriPowerSubgroupPi w m M).out)
  have hρ : ∀ t t', (QuotientGroup.mk t : GQ w m ⧸ IwahoriPowerSubgroupPi w m M) = QuotientGroup.mk t' → ρ t = ρ t' := by
    intro t t' h; simp only [ρ]; rw [h]
  have hH : ∀ t ∈ IwQ w m, (∀ j, t (Fin.castAdd q j) = 1) → ρ t ∈ IwQ w m ∧ (∀ j, ρ t (Fin.castAdd q j) = 1) ∧
      (ρ t)⁻¹ * t ∈ IwahoriPowerSubgroupPi w m M := by
    intro t ht ht1
    have ho : ((QuotientGroup.mk t : GQ w m ⧸ IwahoriPowerSubgroupPi w m M).out)⁻¹ * t ∈ IwahoriPowerSubgroupPi w m M :=
      QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
    have hoI : (QuotientGroup.mk t : GQ w m ⧸ IwahoriPowerSubgroupPi w m M).out ∈ IwQ w m := by
      have e : (QuotientGroup.mk t : GQ w m ⧸ IwahoriPowerSubgroupPi w m M).out =
          t * (((QuotientGroup.mk t : GQ w m ⧸ IwahoriPowerSubgroupPi w m M).out)⁻¹ * t)⁻¹ := by group
      rw [e]; exact mul_mem ht (inv_mem (hKI ho))
    refine ⟨cut_mem hoI, cut_one _, ?_⟩
    show (cut _)⁻¹ * t ∈ IwahoriPowerSubgroupPi w m M
    have e : (cut (QuotientGroup.mk t : GQ w m ⧸ IwahoriPowerSubgroupPi w m M).out)⁻¹ * t =
        cut (((QuotientGroup.mk t : GQ w m ⧸ IwahoriPowerSubgroupPi w m M).out)⁻¹ * t) := by
      rw [cut_mul, cut_inv, cut_eq ht1]
    rw [e]
    exact cut_mem ho
  refine ⟨(Finset.univ : Finset (IwQ w m ⧸ TameTaylorWilesSystems.cap (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1)).image fun c => ρ (cut (c.out : GQ w m)),
    fun y hy => ?_, fun k hk hk1 => ?_⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
    have := hH (cut c.out) (cut_mem c.out.2) (cut_one _)
    exact ⟨this.1, this.2.1⟩
  · set c : IwQ w m ⧸ TameTaylorWilesSystems.cap (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1 := QuotientGroup.mk ⟨k, hk⟩ with hc
    have h1 : (c.out)⁻¹ * ⟨k, hk⟩ ∈ TameTaylorWilesSystems.cap (IwQ w m) (IwahoriPowerSubgroupPi w m M) 1 := QuotientGroup.eq.1 (QuotientGroup.out_eq' c)
    have h2 : ((c.out : GQ w m))⁻¹ * k ∈ IwahoriPowerSubgroupPi w m M := by
      obtain ⟨x, hx, hx'⟩ := Subgroup.mem_map.1 (Subgroup.mem_subgroupOf.1 h1)
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, one_mul, inv_one, mul_one, Subgroup.coe_mul,
        InvMemClass.coe_inv] at hx'
      rw [← hx']
      exact hx
    have hmk : ∀ t, (∀ j, t (Fin.castAdd q j) = 1) → t⁻¹ * k ∈ IwahoriPowerSubgroupPi w m M →
        (QuotientGroup.mk t : GQ w m ⧸ IwahoriPowerSubgroupPi w m M) = QuotientGroup.mk k := fun t _ h => QuotientGroup.eq.2 h
    have ht : (cut (c.out : GQ w m))⁻¹ * k ∈ IwahoriPowerSubgroupPi w m M := by
      have e : (cut (c.out : GQ w m))⁻¹ * k = cut ((c.out : GQ w m)⁻¹ * k) := by rw [cut_mul, cut_inv, cut_eq hk1]
      rw [e]; exact cut_mem h2
    refine ⟨ρ (cut (c.out : GQ w m)), ⟨Finset.mem_image.2 ⟨c, Finset.mem_univ _, rfl⟩, ?_⟩, ?_⟩
    · rw [hρ _ _ (hmk _ (cut_one _) ht)]; exact (hH k hk hk1).2.2
    · rintro y ⟨hy, hyk⟩
      obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 hy
      have hc' := hH (cut c'.out) (cut_mem c'.out.2) (cut_one _)
      have e1 : (QuotientGroup.mk (cut (c'.out : GQ w m)) : GQ w m ⧸ IwahoriPowerSubgroupPi w m M) =
          QuotientGroup.mk (ρ (cut (c'.out : GQ w m))) := (QuotientGroup.eq.2 hc'.2.2).symm
      have e2 : (QuotientGroup.mk (ρ (cut (c'.out : GQ w m))) : GQ w m ⧸ IwahoriPowerSubgroupPi w m M) = QuotientGroup.mk k :=
        QuotientGroup.eq.2 hyk
      rw [hρ _ _ (e1.trans e2), hρ _ _ (hmk _ (cut_one _) ht)]
end IwahoriRepresentativeCut
end Classicality
end
end
