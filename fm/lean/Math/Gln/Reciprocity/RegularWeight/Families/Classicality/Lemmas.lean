import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMapsAndIsogenies
import Gln.ForMathlib.Compatibility.ShortNames
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Localization.Integer
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Gln.Reciprocity.RegularWeight.Families.Classicality.Statements
import Gln.Reciprocity.RegularWeight.PadicGroups.Iwahori.LocalDatum
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.VandermondeInterpolationDigits
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CellAssemblyLemmas

section calcL
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ}

theorem neg_mid (hC : T.Calc) {θ b : ∀ n, R n} {T₁ T₂ T₃ : ComplexTower₂ R} (h : HasStrictShortExact U T₁ T₂ T₃) (b₁ : T₁.Bdd U)
    (b₃ : T₃.Bdd U) (n₁ : ConeCohomologyPowerTorsion U θ b T₁) (n₃ : ConeCohomologyPowerTorsion U θ b T₃) : ConeCohomologyPowerTorsion U θ b T₂ :=
  (((hC R U θ b).1 T₁ T₂ T₃ h).2.2.2.2 b₁ b₃).2.2.1 n₁ n₃
theorem bdd_mid (hC : T.Calc) {T₁ T₂ T₃ : ComplexTower₂ R} (h : HasStrictShortExact U T₁ T₂ T₃) (b₁ : T₁.Bdd U) (b₃ : T₃.Bdd U) : T₂.Bdd U :=
  ((hC R U 0 0).1 T₁ T₂ T₃ h).1 b₁ b₃
theorem rel_of_neg₁ (hC : T.Calc) {θ b : ∀ n, R n} {T₁ T₂ T₃ : ComplexTower₂ R} (h : HasStrictShortExact U T₁ T₂ T₃) (b₁ : T₁.Bdd U)
    (b₃ : T₃.Bdd U) (n₁ : ConeCohomologyPowerTorsion U θ b T₁) : ConeIsogenousShift U θ b T₂ T₃ 0 :=
  (((hC R U θ b).1 T₁ T₂ T₃ h).2.2.2.2 b₁ b₃).1 n₁
theorem rel_of_neg₃ (hC : T.Calc) {θ b : ∀ n, R n} {T₁ T₂ T₃ : ComplexTower₂ R} (h : HasStrictShortExact U T₁ T₂ T₃) (b₁ : T₁.Bdd U)
    (b₃ : T₃.Bdd U) (n₃ : ConeCohomologyPowerTorsion U θ b T₃) : ConeIsogenousShift U θ b T₂ T₁ 0 :=
  (((hC R U θ b).1 T₁ T₂ T₃ h).2.2.2.2 b₁ b₃).2.1 n₃
theorem rel_trans (hC : T.Calc) {θ b : ∀ n, R n} {T₁ T₂ T₃ : ComplexTower₂ R} {k l : ℕ} (h₁ : ConeIsogenousShift U θ b T₁ T₂ k)
    (h₂ : ConeIsogenousShift U θ b T₂ T₃ l) : ConeIsogenousShift U θ b T₁ T₃ (k + l) := (hC R U θ b).2.1 T₁ T₂ T₃ k l h₁ h₂
theorem rel_trans₀ (hC : T.Calc) {θ b : ∀ n, R n} {T₁ T₂ T₃ : ComplexTower₂ R} {k : ℕ} (h₁ : ConeIsogenousShift U θ b T₁ T₂ 0)
    (h₂ : ConeIsogenousShift U θ b T₂ T₃ k) : ConeIsogenousShift U θ b T₁ T₃ k := by
  have := rel_trans hC h₁ h₂
  rwa [zero_add] at this
theorem neg_of_rel (hC : T.Calc) {θ b : ∀ n, R n} {T₁ T₂ : ComplexTower₂ R} {k : ℕ} (h : ConeIsogenousShift U θ b T₁ T₂ k)
    (n : ConeCohomologyPowerTorsion U θ b T₂) : ConeCohomologyPowerTorsion U θ b T₁ := ((hC R U θ b).2.2.1 T₁ T₂ k h).1 n
theorem negT_of_forall_kil (hC : T.Calc) {θ b : ∀ n, R n} {T : ComplexTower₂ R} (h : ∀ j, T.KillsCohomology₂ U j b) : ConeCohomologyPowerTorsion U θ b T :=
  ((hC R U θ b).2.2.2.1 T).2.1 fun j => ⟨1, by rw [pow_one]; exact h j⟩
theorem cone_torsion_of_pow_annihilates (hC : T.Calc) {θ b : ∀ n, R n} {T : ComplexTower₂ R} (h : ∀ j, ∃ e : ℕ, (T.cone θ).KillsCohomology₂ U j (b ^ e)) :
    ConeCohomologyPowerTorsion U θ b T := ((hC R U θ b).2.2.2.1 T).2.2.1 h
theorem neg_dvd (hC : T.Calc) {θ b b' : ∀ n, R n} {T : ComplexTower₂ R} (h : ConeCohomologyPowerTorsion U θ b T) (hd : b ∣ b') : ConeCohomologyPowerTorsion U θ b' T := by
  obtain ⟨c, rfl⟩ := hd
  exact ((hC R U θ b).2.2.2.1 T).2.2.2.1 c h
theorem relT_zero_of_qis (hC : T.Calc) {θ b : ∀ n, R n} {T T' : ComplexTower₂ R} (f : StrictTowerHom T T') (hf : f.hom.IsEventualQuasiIso U) :
    ConeIsogenousShift U θ b T T' 0 := (hC R U θ b).2.2.2.2 T T' f hf
theorem tower_kil_of_acyclic {T : ComplexTower₂ R} (h : Acyc U T) (j : ℕ) (b : ∀ n, R n) : T.KillsCohomology₂ U j b := fun i =>
  (h i j).mono fun n hn x => Subsingleton.elim _ _
end calcL

section pm
variable {A Γ 𝒢 σ : Type} [CommRing A] [Group Γ] [Group 𝒢] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]

theorem sees_of_nilpotent (𝒳 : PrimeToPFunctor A Γ U R) {Δ : Type} [Monoid Δ] {M : ProfiniteCoefficientModule A Δ} (h : IsTopologicallyNilpotentOn 𝒳.I M) : 𝒳.Sees M := fun i => by
  obtain ⟨k, hk⟩ := h i
  exact ⟨k, fun x hx v => hk (Submodule.smul_mem_smul hx trivial)⟩

theorem bare_eq {σ' : Type} (P : HeckeMonoidDatum Γ 𝒢 σ) (P' : HeckeMonoidDatum Γ 𝒢 σ') (hι : P'.ι = P.ι) (hK : P'.K = P.K) :
    P'.bare = P.bare := by
  obtain ⟨ι, K, Δ, le, t, rep, dc, uniq, comm⟩ := P
  obtain ⟨ι', K', Δ', le', t', rep', dc', uniq', comm'⟩ := P'
  simp only at hι hK
  subst hι hK
  rfl

theorem finAll_of {σ' Y : Type} [MulAction Γ Y] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (P' : HeckeMonoidDatum Γ 𝒢 σ')
    (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (D : ℕ) (hι : P'.ι = P.ι) (hK : P'.K = P.K) (h : FinAll 𝒳 P 𝒜 ℬ D) : FinAll 𝒳 P' 𝒜 ℬ D := by
  unfold FinAll
  rw [bare_eq P P' hι hK]
  exact h

theorem centralSequence_of_level_eq {p : ℕ} [Fact p.Prime] {Y σ' : Type} [MulAction Γ Y] {𝒳 : PrimeToPFunctor A Γ U R} {P : HeckeMonoidDatum Γ 𝒢 σ}
    (P' : HeckeMonoidDatum Γ 𝒢 σ') {γ : ℕ → Γ} {c : ∀ n, R n} (h : CentralAdjointLimitData p Y 𝒳 P γ c) (hι : P'.ι = P.ι) (hK : P'.K = P.K) :
    CentralAdjointLimitData p Y 𝒳 P' γ c where
  cen := h.cen
  commute_inclusion n g := by rw [hι]; exact h.commute_inclusion n g
  mem n := by rw [hι, hK]; exact h.mem n
  fix := h.fix
  op := h.op

theorem centralDiagonal_of_tendsto_adjoint {p : ℕ} [Fact p.Prime] {Y : Type} [MulAction Γ Y] {𝒳 : PrimeToPFunctor A Γ U R} {P : HeckeMonoidDatum Γ 𝒢 σ} {γ : ℕ → Γ}
    {c : ∀ n, R n} {ρ : ℕ} {Ad : 𝒢 →* Matrix (Fin ρ) (Fin ρ) ℚ_[p]} {ζ : Fin ρ → ℤ_[p]ˣ} (h : CentralAdjointLimitData p Y 𝒳 P γ c)
    (hl : MatrixUltralimit₂ U (fun n => Ad (P.ι (γ n))) (Matrix.diagonal fun l => (ζ l : ℤ_[p]))) : CentralElementData (Y := Y) p 𝒳 P γ c Ad ζ where
  cen := h.cen
  commute_inclusion := h.commute_inclusion
  mem := h.mem
  fix := h.fix
  op := h.op
  lim k := (hl k).mono fun n hn i l => by
    have := hn i l
    by_cases hil : i = l
    · subst hil; simpa [Matrix.sub_apply] using this
    · simpa [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hil] using this

theorem unipotentData_of_level_eq {p : ℕ} [Fact p.Prime] {Γ' 𝔓 σ' σ'' : Type} [Group Γ'] [Group 𝔓] {π : Γ →* Γ'} {s : Γ' →* Γ}
    {Q : HeckeMonoidDatum Γ 𝔓 σ'} {P : HeckeMonoidDatum Γ' 𝒢 σ} (P' : HeckeMonoidDatum Γ' 𝒢 σ'') {pr : 𝔓 →* 𝒢} {sc : 𝒢 →* 𝔓} {ρ : ℕ}
    {y : Multiplicative (Fin ρ → ℚ_[p]) →* 𝔓} {Ad : 𝒢 →* Matrix (Fin ρ) (Fin ρ) ℚ_[p]}
    (h : UnipotentRadicalData p π s Q P pr sc y Ad) (hι : P'.ι = P.ι) (hK : P'.K = P.K) : UnipotentRadicalData p π s Q P' pr sc y Ad where
  sec := h.sec
  y_injective := h.y_injective
  ker := h.ker
  ad := h.ad
  iot γ := by rw [hι]; exact h.iot γ
  iota_section γ := by rw [hι]; exact h.iota_section γ
  injU := h.injU
  dense := h.dense
  lat := h.lat
  lev x g := by rw [hK]; exact h.lev x g

theorem scal_of_pIso {P : HeckeMonoidDatum Γ 𝒢 σ} {g : ℕ → 𝒢} {e : A} {M M' : ProfiniteCoefficientModule A P.Δ} (h : FilteredModuleIsomorphic M M')
    (hs : Scal P U g e M) : Scal P U g e M' := by
  obtain ⟨E, hact, hF⟩ := h
  intro i
  filter_upwards [hs i] with n hn hmem v
  have := hn hmem (E.symm v)
  rw [← hF i]
  refine ⟨_, this, ?_⟩
  simp [hact]

theorem scal_res {Γ'' 𝔓 σ' : Type} [Group Γ''] [Group 𝔓] {Q : HeckeMonoidDatum Γ'' 𝔓 σ'} {P : HeckeMonoidDatum Γ 𝒢 σ} {φ : Q.Δ →* P.Δ} {g : ℕ → Q.Δ}
    {h : ℕ → 𝒢} {e : A} {M : ProfiniteCoefficientModule A P.Δ} (hs : Scal Q U (fun n => (g n : 𝔓)) e (resP φ M))
    (hv : ∀ n, (φ (g n) : 𝒢) = h n) : Scal P U h e M := by
  intro i
  filter_upwards [hs i] with n hn hmem v
  have := hn (g n).2 v
  have e1 : (⟨h n, hmem⟩ : P.Δ) = φ (g n) := Subtype.ext (hv n).symm
  rw [e1]
  exact this
end pm

section mono
variable {A Γ 𝒢 σ : Type} [CommRing A] [Group Γ] [Group 𝒢] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]

theorem scal_of_mono {B₀ B Mo : Type} [CommRing B₀] [CommRing B] [IsLocalRing B] {ϖ : B₀} {deg : Mo → ℕ} {C : ℕ}
    {P : HeckeMonoidDatum Γ 𝒢 σ} (𝔠 : MonoidActionMatrices B₀ P.Δ Mo ϖ deg C) (f : B₀ →+* B) (S : Set Mo) (N : ProfiniteCoefficientModule B P.Δ)
    (hN : IsMono 𝔠 f S N) (hϖ : f ϖ ∈ maximalIdeal B) (g : ℕ → P.Δ) (e : B₀)
    (hg : ∀ r : ℕ, ∀ᶠ n in (U : Filter ℕ), ∀ j l, j ∈ S → l ∈ S → ϖ ^ r ∣ 𝔠.a (g n) j l - if j = l then e else 0) :
    Scal P U (fun n => (g n : 𝒢)) (f e) N := by
  obtain ⟨E, hF, hact⟩ := hN
  intro i
  filter_upwards [hg i] with n hn hmem v
  rw [hF]
  intro j
  have hfin : {l : S | deg l ≤ deg j + C * i}.Finite :=
    (𝔠.fin (deg j + C * i)).preimage Subtype.val_injective.injOn
  have hT : ∀ l : S, deg l ≤ deg j + C * i → l ∈ hfin.toFinset := fun l hl => hfin.mem_toFinset.2 hl
  have h1 := hact ⟨g n, hmem⟩ v j i hfin.toFinset hT
  have hjT : j ∈ hfin.toFinset := hT j (Nat.le_add_right _ _)
  have hs : ∑ l ∈ hfin.toFinset, f (if (j : Mo) = l then e else 0) * E v l = f e * E v j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      rw [if_neg (fun h => hb (Subtype.ext h).symm)]
      simp
    · intro h
      exact absurd hjT h
  have h2 : f ϖ ^ i ∣ ∑ l ∈ hfin.toFinset, f (𝔠.a ⟨g n, hmem⟩ j l) * E v l - f e * E v j := by
    rw [← hs, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun l _ => ?_
    rw [← sub_mul, ← map_sub, ← map_pow]
    exact Dvd.dvd.mul_right (map_dvd f (hn j l j.2 l.2)) _
  obtain ⟨c, hc⟩ := dvd_add h1 h2
  have h3 : E (N.act ⟨g n, hmem⟩ v - f e • v) j = f ϖ ^ i * c := by
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← hc]
    ring
  rw [h3]
  refine Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right ?_ (Ideal.pow_mem_pow hϖ i))
  exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _)

theorem centralPolynomialValue_mul {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] A] [Nontrivial A] (𝒳 : PrimeToPFunctor A Γ U R) (σ' : Type) (c : ∀ n, R n)
    {Ψ₁ Ψ₂ : Polynomial ℤ_[p]} (h₁ : Ψ₁.Monic) (h₂ : Ψ₂.Monic) (e : A) :
    homogenizedCentralPolynomial 𝒳 σ' c (Ψ₁ * Ψ₂) e = homogenizedCentralPolynomial 𝒳 σ' c Ψ₁ e * homogenizedCentralPolynomial 𝒳 σ' c Ψ₂ e := by
  funext n
  simp only [homogenizedCentralPolynomial, Pi.mul_apply, Polynomial.map_mul]
  rw [Polynomial.mul_scaleRoots', Polynomial.eval₂_mul, C_mul]
  rw [(h₁.map _).leadingCoeff, (h₂.map _).leadingCoeff, one_mul]
  exact one_ne_zero

theorem centralPolynomialValue_one {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] A] (𝒳 : PrimeToPFunctor A Γ U R) (σ' : Type) (c : ∀ n, R n) (e : A) :
    homogenizedCentralPolynomial 𝒳 σ' c (1 : Polynomial ℤ_[p]) e = 1 := by
  funext n
  simp [homogenizedCentralPolynomial, Polynomial.one_scaleRoots]

theorem centralPolynomialValue_prod {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] A] [Nontrivial A] (𝒳 : PrimeToPFunctor A Γ U R) (σ' : Type) (c : ∀ n, R n)
    {ι : Type} (s : Finset ι) (Ψ : ι → Polynomial ℤ_[p]) (h : ∀ i, (Ψ i).Monic) (e : A) :
    homogenizedCentralPolynomial 𝒳 σ' c (∏ i ∈ s, Ψ i) e = ∏ i ∈ s, homogenizedCentralPolynomial 𝒳 σ' c (Ψ i) e := by
  induction s using Finset.induction_on with
  | empty => simpa using centralPolynomialValue_one (p := p) 𝒳 σ' c e
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      centralPolynomialValue_mul 𝒳 σ' c (h a) (Polynomial.monic_prod_of_monic _ _ fun i _ => h i), ih]
end mono

end CellAssemblyLemmas
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace MonicPolynomialTwist
open CellAssemblyLemmas

def annihilatingPolynomial (hUGG : T.UnipotentCohomologyGeneralLimit) (p : ℕ) [Fact p.Prime] (ρ b : ℕ) (Z : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) (hZ : IsUnit Z.det) :
    Polynomial ℤ_[p] := Classical.choose (hUGG p ρ b Z hZ)
theorem annihilatingPolynomial_monic (hUGG : T.UnipotentCohomologyGeneralLimit) (p : ℕ) [Fact p.Prime] (ρ b : ℕ) (Z : Matrix (Fin ρ) (Fin ρ) ℤ_[p])
    (hZ : IsUnit Z.det) : (annihilatingPolynomial hUGG p ρ b Z hZ).Monic := (Classical.choose_spec (hUGG p ρ b Z hZ)).1
theorem isUnit_annihilatingPolynomial_coeff_zero (hUGG : T.UnipotentCohomologyGeneralLimit) (p : ℕ) [Fact p.Prime] (ρ b : ℕ) (Z : Matrix (Fin ρ) (Fin ρ) ℤ_[p])
    (hZ : IsUnit Z.det) : IsUnit ((annihilatingPolynomial hUGG p ρ b Z hZ).coeff 0) := (Classical.choose_spec (hUGG p ρ b Z hZ)).2.1

section cell
variable {p : ℕ} [Fact p.Prime] {B Γ Γ' 𝔓 𝒢 σ σ' Y Y' : Type} [CommRing B] [IsLocalRing B] [Algebra ℤ_[p] B]
  [Group Γ] [Group Γ'] [Group 𝔓] [Group 𝒢] [MulAction Γ Y'] [MulAction Γ' Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] {𝒳 : PrimeToPFunctor B Γ' U R} {π : Γ →* Γ'} {s : Γ' →* Γ} {Q : HeckeMonoidDatum Γ 𝔓 σ'} {PG : HeckeMonoidDatum Γ' 𝒢 σ}
  {pr : 𝔓 →* 𝒢} {sc : 𝒢 →* 𝔓} {ρ : ℕ} {y : Multiplicative (Fin ρ → ℚ_[p]) →* 𝔓}
  {Ad : 𝒢 →* Matrix (Fin ρ) (Fin ρ) ℚ_[p]} {𝒜' ℬ' : IntegralDuality.InvariantDownwardFamily Γ Y'} {𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ' Y} {D : ℕ}

theorem inflated_tower_cy_bdd_and_top (hUF : T.UnipotentBoundedCohomology) (hCo : T.Coef) (hun : UnipotentRadicalData p π s Q PG pr sc y Ad) (hinf : Infl π s 𝒜' ℬ' 𝒜 ℬ)
    (hfin : FinAll 𝒳 PG 𝒜 ℬ D) (hp : (p : B) ∈ 𝒳.I) (N : ProfiniteCoefficientModule B Q.Δ) (hN : 𝒳.Sees N) :
    (((𝒳.inf π).tw Q N).cy 𝒜' ℬ').Bdd U ∧ (((𝒳.inf π).tw Q N).cy 𝒜' ℬ').Top U (D + ρ) :=
  (hCo B Γ 𝔓 σ' Y' U R (𝒳.inf π) Q 𝒜' ℬ').2.2.2 (D + ρ)
    (hUF p B Γ Γ' 𝔓 𝒢 σ σ' Y Y' U R 𝒳 π s Q PG pr sc ρ y Ad 𝒜' ℬ' 𝒜 ℬ D hun hinf hfin hp) N hN

theorem hs_neg (hHS : T.HS) (hUG : T.UnipotentCohomologyGroups) (hun : UnipotentRadicalData p π s Q PG pr sc y Ad) (hinf : Infl π s 𝒜' ℬ' 𝒜 ℬ)
    (hfin : FinAll 𝒳 PG 𝒜 ℬ D) (hp : (p : B) ∈ 𝒳.I) (N : ProfiniteCoefficientModule B Q.Δ) (hN : 𝒳.Sees N) (htr : Triv Q pr N)
    {θ β : ∀ n, MvPolynomial σ' (R n)} (hb : ∀ b, ConeCohomologyPowerTorsion U θ β ((((𝒳.inf π).tw Q N).uH π s b).cy 𝒜 ℬ)) :
    ConeCohomologyPowerTorsion U θ β (((𝒳.inf π).tw Q N).cy 𝒜' ℬ') :=
  ((hHS _ U Γ Γ' Y Y' π s 𝒜' ℬ' 𝒜 ℬ ((𝒳.inf π).tw Q N) hinf (fun b =>
    (hUG p B Γ Γ' 𝔓 𝒢 σ σ' Y Y' U R 𝒳 π s Q PG pr sc ρ y Ad 𝒜' ℬ' 𝒜 ℬ D hun hinf hfin hp N b hN htr).1.1)).2.2 θ β).1 hb

theorem hs_rel (hHS : T.HS) (hUG : T.UnipotentCohomologyGroups) (hun : UnipotentRadicalData p π s Q PG pr sc y Ad) (hinf : Infl π s 𝒜' ℬ' 𝒜 ℬ)
    (hfin : FinAll 𝒳 PG 𝒜 ℬ D) (hp : (p : B) ∈ 𝒳.I) (N : ProfiniteCoefficientModule B Q.Δ) (hN : 𝒳.Sees N) (htr : Triv Q pr N)
    {θ β : ∀ n, MvPolynomial σ' (R n)} (b₀ : ℕ) (hb : ∀ b ≠ b₀, ConeCohomologyPowerTorsion U θ β ((((𝒳.inf π).tw Q N).uH π s b).cy 𝒜 ℬ)) :
    ConeIsogenousShift U θ β (((𝒳.inf π).tw Q N).cy 𝒜' ℬ') ((((𝒳.inf π).tw Q N).uH π s b₀).cy 𝒜 ℬ) b₀ :=
  ((hHS _ U Γ Γ' Y Y' π s 𝒜' ℬ' 𝒜 ℬ ((𝒳.inf π).tw Q N) hinf (fun b =>
    (hUG p B Γ Γ' 𝔓 𝒢 σ σ' Y Y' U R 𝒳 π s Q PG pr sc ρ y Ad 𝒜' ℬ' 𝒜 ℬ D hun hinf hfin hp N b hN htr).1.1)).2.2 θ β).2 b₀ hb

theorem cone_torsion_of_annihilatingPolynomial_dvd (hC : T.Calc) (hHS : T.HS) (hUG : T.UnipotentCohomologyGroups) (hUGG : T.UnipotentCohomologyGeneralLimit) (hun : UnipotentRadicalData p π s Q PG pr sc y Ad)
    (hinf : Infl π s 𝒜' ℬ' 𝒜 ℬ) (hfin : FinAll 𝒳 PG 𝒜 ℬ D) (hp : (p : B) ∈ 𝒳.I)
    (Z : Matrix (Fin ρ) (Fin ρ) ℤ_[p]) (hZ : IsUnit Z.det) {γ : ℕ → Γ'} {c : ∀ n, R n} (hcz : CentralAdjointLimitData p Y 𝒳 PG γ c)
    (hl : MatrixUltralimit₂ U (fun n => Ad (PG.ι (γ n))) Z) (N : ProfiniteCoefficientModule B Q.Δ) (hN : 𝒳.Sees N) (htr : Triv Q pr N) {e : B}
    (hsc : Scal Q U (fun n => Q.ι (s (γ n))) e N) {θ β : ∀ n, MvPolynomial σ' (R n)}
    (hβ : ∀ b ≤ ρ, homogenizedCentralPolynomial 𝒳 σ' c (annihilatingPolynomial hUGG p ρ b Z hZ) e ∣ β) : ConeCohomologyPowerTorsion U θ β (((𝒳.inf π).tw Q N).cy 𝒜' ℬ') :=
  hs_neg hHS hUG hun hinf hfin hp N hN htr fun b => by
    by_cases hb : b ≤ ρ
    · exact neg_dvd hC (negT_of_forall_kil hC fun j => (Classical.choose_spec (hUGG p ρ b Z hZ)).2.2 p B Γ Γ' 𝔓 𝒢 σ σ' Y Y'
        U R 𝒳 π s Q PG pr sc ρ y Ad 𝒜' ℬ' 𝒜 ℬ D hun hinf hfin hp rfl rfl N γ c e hN htr hcz hl hsc j) (hβ b hb)
    · exact negT_of_forall_kil hC fun j => tower_kil_of_acyclic
        ((hUG p B Γ Γ' 𝔓 𝒢 σ σ' Y Y' U R 𝒳 π s Q PG pr sc ρ y Ad 𝒜' ℬ' 𝒜 ℬ D hun hinf hfin hp N b hN htr).1.2.2
          (by omega)) j β

theorem uH_neg_zeta (hC : T.Calc) (hUG : T.UnipotentCohomologyGroups) (hun : UnipotentRadicalData p π s Q PG pr sc y Ad)
    (hinf : Infl π s 𝒜' ℬ' 𝒜 ℬ) (hfin : FinAll 𝒳 PG 𝒜 ℬ D) (hp : (p : B) ∈ 𝒳.I) {γ : ℕ → Γ'} {c : ∀ n, R n}
    {ζ : Fin ρ → ℤ_[p]ˣ} (hcd : CentralElementData (Y := Y) p 𝒳 PG γ c Ad ζ) (N : ProfiniteCoefficientModule B Q.Δ) (hN : 𝒳.Sees N) (htr : Triv Q pr N)
    {e : B} (hsc : Scal Q U (fun n => Q.ι (s (γ n))) e N) {θ β : ∀ n, MvPolynomial σ' (R n)} (b : ℕ)
    (hβ : centralAnnihilatorProduct 𝒳 σ' c ζ e (Finset.univ.powersetCard b) ∣ β) : ConeCohomologyPowerTorsion U θ β ((((𝒳.inf π).tw Q N).uH π s b).cy 𝒜 ℬ) :=
  neg_dvd hC (negT_of_forall_kil hC fun j =>
    (hUG p B Γ Γ' 𝔓 𝒢 σ σ' Y Y' U R 𝒳 π s Q PG pr sc ρ y Ad 𝒜' ℬ' 𝒜 ℬ D hun hinf hfin hp N b hN htr).2 γ c ζ e hcd hsc j) hβ

theorem cone_torsion_of_uniformizer_dvd (hC : T.Calc) (hCo : T.Coef) {a : σ'} {ϖ : B} {v : Bˣ} {k h : ℕ} (hhk : h < k) (N : ProfiniteCoefficientModule B Q.Δ)
    (hsm : SmP Q a ϖ k N) (hnil : NilpotentOnQuotients ϖ N) {β : ∀ n, MvPolynomial σ' (R n)} (hβ : 𝒳.cA σ' ϖ ∣ β) :
    ConeCohomologyPowerTorsion U (uX R a - 𝒳.cA σ' (ϖ ^ h * v)) β (((𝒳.inf π).tw Q N).cy 𝒜' ℬ') :=
  neg_dvd hC (cone_torsion_of_pow_annihilates hC fun j =>
    ⟨2 * h, (hCo B Γ 𝔓 σ' Y' U R (𝒳.inf π) Q 𝒜' ℬ').2.2.1 N a ϖ v k h hhk hsm hnil j⟩) hβ
theorem ext_neg (hC : T.Calc) (hCo : T.Coef)
    (hB : ∀ N : ProfiniteCoefficientModule B Q.Δ, 𝒳.Sees N → (((𝒳.inf π).tw Q N).cy 𝒜' ℬ').Bdd U) {S : ProfiniteCoefficientModule B Q.Δ → Prop}
    {θ β : ∀ n, MvPolynomial σ' (R n)} (hS : ∀ N, S N → 𝒳.Sees N → ConeCohomologyPowerTorsion U θ β (((𝒳.inf π).tw Q N).cy 𝒜' ℬ'))
    {M : ProfiniteCoefficientModule B Q.Δ} (hM : SuccessiveExtension S M) (hs : 𝒳.Sees M) : ConeCohomologyPowerTorsion U θ β (((𝒳.inf π).tw Q M).cy 𝒜' ℬ') := by
  induction hM with
  | base h => exact hS _ h hs
  | mid hses _ _ ih₁ ih₃ =>
    obtain ⟨s₁, s₃, hex⟩ := (hCo B Γ 𝔓 σ' Y' U R (𝒳.inf π) Q 𝒜' ℬ').1 _ _ _ hs hses
    exact neg_mid hC hex (hB _ s₁) (hB _ s₃) (ih₁ s₁) (ih₃ s₃)

theorem red_rel (hC : T.Calc) (hCo : T.Coef)
    (hB : ∀ N : ProfiniteCoefficientModule B Q.Δ, 𝒳.Sees N → (((𝒳.inf π).tw Q N).cy 𝒜' ℬ').Bdd U) {S : ProfiniteCoefficientModule B Q.Δ → Prop}
    {θ β : ∀ n, MvPolynomial σ' (R n)} (hS : ∀ N, S N → 𝒳.Sees N → ConeCohomologyPowerTorsion U θ β (((𝒳.inf π).tw Q N).cy 𝒜' ℬ'))
    {M₀ M : ProfiniteCoefficientModule B Q.Δ} (hM : SubquotientModulo S M₀ M) (hs : 𝒳.Sees M) :
    ConeIsogenousShift U θ β (((𝒳.inf π).tw Q M).cy 𝒜' ℬ') (((𝒳.inf π).tw Q M₀).cy 𝒜' ℬ') 0 := by
  induction hM with
  | base h =>
    obtain ⟨f, hf⟩ := ((hCo B Γ 𝔓 σ' Y' U R (𝒳.inf π) Q 𝒜' ℬ').2.1 _ _ h).2
    exact relT_zero_of_qis hC f hf
  | sub hses he _ ih₃ =>
    obtain ⟨s₁, s₃, hex⟩ := (hCo B Γ 𝔓 σ' Y' U R (𝒳.inf π) Q 𝒜' ℬ').1 _ _ _ hs hses
    exact rel_trans₀ hC (rel_of_neg₁ hC hex (hB _ s₁) (hB _ s₃) (ext_neg hC hCo hB hS he s₁)) (ih₃ s₃)
  | quo hses _ he ih₁ =>
    obtain ⟨s₁, s₃, hex⟩ := (hCo B Γ 𝔓 σ' Y' U R (𝒳.inf π) Q 𝒜' ℬ').1 _ _ _ hs hses
    exact rel_trans₀ hC (rel_of_neg₃ hC hex (hB _ s₁) (hB _ s₃) (ext_neg hC hCo hB hS he s₃)) (ih₁ s₁)
end cell


def isWeightFiltrationPiece {B Γ 𝔓 𝒢 σ : Type} [CommRing B] [Group Γ] [Group 𝔓] [Group 𝒢] {V : Type} (Q : HeckeMonoidDatum Γ 𝔓 σ) (pr : 𝔓 →* 𝒢) (a₀ : σ)
    (ϖ : B) (k : ℕ) (U : Ultrafilter ℕ) (g : ℕ → Q.Δ) (ε : (V → ℤ) → B) (W : Finset (V → ℤ)) (N : ProfiniteCoefficientModule B Q.Δ) : Prop :=
  (SmP Q a₀ ϖ k N ∧ NilpotentOnQuotients ϖ N) ∨ ∃ e ∈ W, Triv Q pr N ∧ Scal Q U (fun n => (g n : 𝔓)) (ε e) N

theorem cell_fil (hMo : T.MonomialModuleProperties) (hWF : T.WtFil) {B₀ B Γ 𝔓 𝒢 𝒢t σt Mo V : Type} [CommRing B₀] [CommRing B]
    [IsLocalRing B] [Group Γ] [Group 𝔓] [Group 𝒢] [Group 𝒢t] [Fintype V] {Pt : HeckeMonoidDatum Γ 𝒢t σt} {ϖ : B₀} {deg : Mo → ℕ}
    {C : ℕ} (𝔞 : MonoidActionMatrices B₀ Pt.Δ Mo ϖ deg C) (f : B₀ →+* B) (hB : CompleteLocalCoefficient B (f ϖ)) (Q : HeckeMonoidDatum Γ 𝔓 σt) (pr : 𝔓 →* 𝒢)
    (φ : Q.Δ →* Pt.Δ) (wt : Mo → V → ℤ) (a₀ : σt) (hwd : CellWeightGrading Q pr 𝔞 φ wt a₀) (U : Ultrafilter ℕ) (g : ℕ → Q.Δ)
    (ε : (V → ℤ) → B₀) (hws : ActsByWeightInLimit 𝔞 U (fun n => φ (g n)) wt ε) (k : ℕ) (Mt : ProfiniteCoefficientModule B Pt.Δ)
    (hMt : IsMono 𝔞 f Set.univ Mt) :
    ∃ 𝔠 : MonoidActionMatrices B₀ Q.Δ Mo ϖ deg C, (∀ δ, 𝔠.a δ = 𝔞.a (φ δ)) ∧
      SuccessiveExtension (isWeightFiltrationPiece Q pr a₀ (f ϖ) k U g (fun e => f (ε e)) (weightBox V k)) (resP φ Mt) ∧
      ∃ M₀, IsMono 𝔠 f {j | wt j = 0} M₀ ∧ SubquotientModulo (isWeightFiltrationPiece Q pr a₀ (f ϖ) k U g (fun e => f (ε e)) ((weightBox V k).erase 0)) M₀ (resP φ Mt) ∧
        IsTopologicallyNilpotentOn (maximalIdeal B) M₀ ∧ Scal Q U (fun n => (g n : 𝔓)) (f (ε 0)) M₀ := by
  obtain ⟨𝔠, h𝔠, hres⟩ := (hMo B₀ B Pt.Δ Mo ϖ deg C 𝔞 f hB).2.2.2.2.1 Q.Δ φ
  have hM := hres Set.univ Mt hMt
  have hwd' : CellWeightGrading Q pr 𝔠 (MonoidHom.id _) wt a₀ :=
    { up := fun δ j l h => hwd.up δ j l (by rw [← h𝔠]; exact h)
      unip := fun x hx hpr j l hs => by rw [MonoidHom.id_apply, h𝔠]; exact hwd.unip x hx hpr j l hs
      levi := fun δ j l h1 h2 => by rw [MonoidHom.id_apply, h𝔠]; exact hwd.levi δ j l h1 h2
      diag := fun j l h => by rw [MonoidHom.id_apply, h𝔠]; exact hwd.diag j l h
      div := fun j => by rw [MonoidHom.id_apply, h𝔠]; exact hwd.div j
      sz := hwd.sz }
  have hws' : ActsByWeightInLimit 𝔠 U g wt ε := fun r => (hws r).mono fun n hn j l h => by rw [h𝔠]; exact hn j l h
  obtain ⟨h1, M₀, h2, h3⟩ := hWF B₀ B Γ 𝔓 𝒢 σt Mo V Q pr ϖ deg C 𝔠 f wt a₀ U g ε k (resP φ Mt) hB hwd' hws' hM
  refine ⟨𝔠, h𝔠, h1, M₀, h2, h3, ((hMo B₀ B Q.Δ Mo ϖ deg C 𝔠 f hB).2.2.1 _ _ h2).1, ?_⟩
  refine scal_of_mono 𝔠 f _ M₀ h2 hB.mem g (ε 0) fun r => (hws' r).mono fun n hn j l hj hl => ?_
  have := hn j l (hj.trans hl.symm)
  rwa [show wt j = 0 from hj] at this

theorem triv_tw {B Γ Γ' 𝔓 𝒢 σ σ' : Type} [CommRing B] [Group Γ] [Group Γ'] [Group 𝔓] [Group 𝒢] {Q : HeckeMonoidDatum Γ 𝔓 σ}
    {P : HeckeMonoidDatum Γ' 𝒢 σ'} {Δ' : Type} [Monoid Δ'] (pr : 𝔓 →* 𝒢) (φ : Q.Δ →* P.Δ) (hφ : ∀ δ, (φ δ : 𝒢) = pr δ)
    (χ : P.Δ →* B) (ψ : P.Δ →* Δ') (M : ProfiniteCoefficientModule B Δ') : Triv Q pr (resP φ (twP χ (resP ψ M))) := by
  intro x hx hpr v
  have h1 : φ ⟨x, Q.le x hx⟩ = 1 := Subtype.ext (by rw [hφ]; exact hpr)
  show χ (φ _) • M.act (ψ (φ _)) v = v
  rw [h1, map_one, map_one, map_one, one_smul]
  rfl

theorem pIso_twP_twP_mul {p : ℕ} [Fact p.Prime] {B₀ B Δ Δ' : Type} [CommRing B₀] [CommRing B] [Algebra ℤ_[p] B₀] [Algebra ℤ_[p] B]
    [Monoid Δ] [Monoid Δ'] (f : B₀ →ₐ[ℤ_[p]] B) (χ : Δ →* ℤ_[p]ˣ) (χa : Δ →* B₀) (ψ : Δ →* Δ') (M : ProfiniteCoefficientModule B Δ') :
    FilteredModuleIsomorphic (twP (characterToAlgebra B χ) (twP (((f : B₀ →+* B) : B₀ →* B).comp χa) (resP ψ M)))
      (twP (((f : B₀ →+* B) : B₀ →* B).comp (characterToAlgebra B₀ χ * χa)) (resP ψ M)) := by
  refine ⟨LinearEquiv.refl B _, fun δ v => ?_, fun i => Submodule.ext fun x => ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩⟩
  show characterToAlgebra B χ δ • (f (χa δ) • M.act (ψ δ) v) = f (characterToAlgebra B₀ χ δ * χa δ) • M.act (ψ δ) v
  rw [smul_smul, map_mul]
  congr 2
  simp [characterToAlgebra]

theorem phiC_dvd_of_subset {p : ℕ} [Fact p.Prime] {A Γ : Type} [CommRing A] [Group Γ] [Algebra ℤ_[p] A] {U : Ultrafilter ℕ}
    {R : ℕ → Type} [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (σ : Type) (c : ∀ n, R n) {ρ : ℕ} (ζ : Fin ρ → ℤ_[p]ˣ) (e : A)
    {𝒮 𝒮' : Finset (Finset (Fin ρ))} (h : 𝒮 ⊆ 𝒮') : centralAnnihilatorProduct 𝒳 σ c ζ e 𝒮 ∣ centralAnnihilatorProduct 𝒳 σ c ζ e 𝒮' :=
  Finset.prod_dvd_prod_of_subset _ _ _ h

end MonicPolynomialTwist
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CellAssembly
open CellAssemblyLemmas MonicPolynomialTwist

theorem abstractClassicality_of_parts (hC : T.Calc) (hHS : T.HS) (hCo : T.Coef) (hCA : T.CellDecomposition) (hUG : T.UnipotentCohomologyGroups) (hUGG : T.UnipotentCohomologyGeneralLimit)
    (hUT : T.UnipotentTopCohomology) (hUF : T.UnipotentBoundedCohomology) (hMo : T.MonomialModuleProperties) (hWF : T.WtFil) (hRe : T.ReindexAndUnramifiedTwist) : T.AbstractClassicality := by
  intro p _ B₀ B Γ Γ' 𝒢t 𝔓 𝒢 σt σ Mo Mo' V Y Y' _ _ _ _ _ _ _ _ _ _ _ _ _ π s Pt PG ϖ deg deg' C 𝔞 𝔟 a₀ r ρ d f U R _
    𝒳 𝒜' ℬ' 𝒜 ℬ D k h v Mt M hB hI hp hinf hfin hhk hMt hM TP θ
  have hsMt : 𝒳.Sees Mt := sees_of_nilpotent 𝒳 (by rw [hI]; exact ((hMo B₀ B Pt.Δ Mo ϖ deg C 𝔞 f hB).2.2.1 _ _ hMt).1)
  have hsM : 𝒳.Sees M := sees_of_nilpotent 𝒳 (by rw [hI]; exact ((hMo B₀ B PG.Δ Mo' ϖ deg' C 𝔟 f hB).2.2.1 _ _ hM).1)
  have hbnd : ∀ i (N : ProfiniteCoefficientModule B (d.Q i).Δ), 𝒳.Sees N → (((𝒳.inf π).tw (d.Q i) N).cy 𝒜' ℬ').Bdd U ∧
      (((𝒳.inf π).tw (d.Q i) N).cy 𝒜' ℬ').Top U (D + ρ) := fun i N hN => inflated_tower_cy_bdd_and_top hUF hCo (d.un i) hinf hfin hp N hN
  have hCell := hCA B Γ 𝒢t σt Y' U R (𝒳.inf π) Pt 𝒜' ℬ' 𝔓 d.j r d.ℓ d.w d.Q d.φ Mt d.cells (fun i => (hbnd i _ hsMt).1)
  refine ⟨hCell.1, hCell.2.1 _ (fun i => (hbnd i _ hsMt).2), ?_⟩
  intro γ c g ε hcz hg hws
  have hgι : ∀ i, (fun n => (d.Q i).ι (s (γ n))) = fun n => (g i n : 𝔓) := fun i =>
    funext fun n => ((d.un i).iota_section (γ n)).trans (hg i n).symm
  have hfil := fun i => cell_fil hMo hWF 𝔞 (f : B₀ →+* B) hB (d.Q i) d.pr (d.φ i) (d.wt i) a₀ (d.wd i) U (g i) (ε i)
    (hws i) k Mt hMt
  refine ⟨fun Z hZ => ?_, fun ζ hζ => ?_⟩
  · have hmon : ∀ i, (∏ b ∈ Finset.range (ρ + 1), annihilatingPolynomial hUGG p ρ b (Z i) (hZ i).1).Monic := fun i =>
      Polynomial.monic_prod_of_monic _ _ fun b _ => annihilatingPolynomial_monic hUGG p ρ b (Z i) (hZ i).1
    refine ⟨∏ i, ∏ b ∈ Finset.range (ρ + 1), annihilatingPolynomial hUGG p ρ b (Z i) (hZ i).1,
      Polynomial.monic_prod_of_monic _ _ fun i _ => hmon i, ?_, ?_⟩
    · rw [Polynomial.coeff_zero_prod]
      refine Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one fun i _ => ?_
      rw [Polynomial.coeff_zero_prod]
      exact Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one fun b _ =>
        isUnit_annihilatingPolynomial_coeff_zero hUGG p ρ b (Z i) (hZ i).1
    have hdv : ∀ i, ∀ e ∈ weightBox V k, ∀ b ≤ ρ, homogenizedCentralPolynomial 𝒳 σt c (annihilatingPolynomial hUGG p ρ b (Z i) (hZ i).1) (f (ε i e)) ∣
        𝒳.cA σt (f ϖ) * ∏ i, ∏ e ∈ weightBox V k,
          homogenizedCentralPolynomial 𝒳 σt c (∏ i, ∏ b ∈ Finset.range (ρ + 1), annihilatingPolynomial hUGG p ρ b (Z i) (hZ i).1) (f (ε i e)) := by
      intro i e he b hb
      refine Dvd.dvd.mul_left (dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))) _
      refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ he)
      rw [centralPolynomialValue_prod 𝒳 σt c _ _ hmon]
      refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      rw [centralPolynomialValue_prod 𝒳 σt c _ _ (fun b => annihilatingPolynomial_monic hUGG p ρ b (Z i) (hZ i).1)]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_range.2 (by omega))
    have hneg : ∀ i, ConeCohomologyPowerTorsion U θ (𝒳.cA σt (f ϖ) * ∏ i, ∏ e ∈ weightBox V k,
        homogenizedCentralPolynomial 𝒳 σt c (∏ i, ∏ b ∈ Finset.range (ρ + 1), annihilatingPolynomial hUGG p ρ b (Z i) (hZ i).1) (f (ε i e)))
        (((𝒳.inf π).tw (d.Q i) (resP (d.φ i) Mt)).cy 𝒜' ℬ') := by
      intro i
      obtain ⟨𝔠, h𝔠, hext, -⟩ := hfil i
      refine ext_neg hC hCo (fun N hN => (hbnd i N hN).1) (fun N hS hN => ?_) hext hsMt
      rcases hS with ⟨hsm, hpn⟩ | ⟨e, he, htr, hsc⟩
      · exact cone_torsion_of_uniformizer_dvd hC hCo hhk N hsm hpn (dvd_mul_right _ _)
      · exact cone_torsion_of_annihilatingPolynomial_dvd hC hHS hUG hUGG (d.un i) hinf hfin hp (Z i) (hZ i).1 hcz (hZ i).2 N hN htr
          (by rw [hgι i]; exact hsc) (fun b hb => hdv i e he b hb)
    exact neg_of_rel hC (hCell.2.2 θ _ d.c₀ fun i _ => hneg i) (hneg d.c₀)
  · have hcd : ∀ i, CentralElementData (Y := Y) p 𝒳 PG γ c (d.Ad i) ζ := fun i => centralDiagonal_of_tendsto_adjoint hcz (hζ i)
    have d1 : 𝒳.cA σt (f ϖ) ∣ 𝒳.cA σt (f ϖ) * (∏ x ∈ (Finset.univ ×ˢ weightBox V k).erase (d.c₀, 0),
        centralAnnihilatorProduct 𝒳 σt c ζ (f (ε x.1 x.2)) Finset.univ) * centralAnnihilatorProduct 𝒳 σt c ζ (f (ε d.c₀ 0)) (Finset.univ.erase d.I₀) :=
      (dvd_mul_right _ _).mul_right _
    have d2 : ∀ i e, e ∈ weightBox V k → (i, e) ≠ (d.c₀, 0) → centralAnnihilatorProduct 𝒳 σt c ζ (f (ε i e)) Finset.univ ∣
        𝒳.cA σt (f ϖ) * (∏ x ∈ (Finset.univ ×ˢ weightBox V k).erase (d.c₀, 0),
        centralAnnihilatorProduct 𝒳 σt c ζ (f (ε x.1 x.2)) Finset.univ) * centralAnnihilatorProduct 𝒳 σt c ζ (f (ε d.c₀ 0)) (Finset.univ.erase d.I₀) :=
      fun i e he hne => ((Finset.dvd_prod_of_mem (fun x : Fin r × (V → ℤ) => centralAnnihilatorProduct 𝒳 σt c ζ (f (ε x.1 x.2)) Finset.univ)
        (Finset.mem_erase.2 ⟨hne, Finset.mem_product.2 ⟨Finset.mem_univ _, he⟩⟩)).mul_left _).mul_right _
    have d3 : centralAnnihilatorProduct 𝒳 σt c ζ (f (ε d.c₀ 0)) (Finset.univ.erase d.I₀) ∣
        𝒳.cA σt (f ϖ) * (∏ x ∈ (Finset.univ ×ˢ weightBox V k).erase (d.c₀, 0),
        centralAnnihilatorProduct 𝒳 σt c ζ (f (ε x.1 x.2)) Finset.univ) * centralAnnihilatorProduct 𝒳 σt c ζ (f (ε d.c₀ 0)) (Finset.univ.erase d.I₀) :=
      dvd_mul_left _ _
    generalize 𝒳.cA σt (f ϖ) * (∏ x ∈ (Finset.univ ×ˢ weightBox V k).erase (d.c₀, 0),
        centralAnnihilatorProduct 𝒳 σt c ζ (f (ε x.1 x.2)) Finset.univ) * centralAnnihilatorProduct 𝒳 σt c ζ (f (ε d.c₀ 0)) (Finset.univ.erase d.I₀) = β'
      at d1 d2 d3 ⊢
    have hpc : ∀ i (W : Finset (V → ℤ)), (∀ e ∈ W, ∀ b, centralAnnihilatorProduct 𝒳 σt c ζ (f (ε i e)) (Finset.univ.powersetCard b) ∣ β') →
        ∀ N, isWeightFiltrationPiece (d.Q i) d.pr a₀ ((f : B₀ →+* B) ϖ) k U (g i) (fun e => (f : B₀ →+* B) (ε i e)) W N → 𝒳.Sees N →
          ConeCohomologyPowerTorsion U θ β' (((𝒳.inf π).tw (d.Q i) N).cy 𝒜' ℬ') := by
      intro i W hW N hS hN
      rcases hS with ⟨hsm, hpn⟩ | ⟨e, he, htr, hsc⟩
      · exact cone_torsion_of_uniformizer_dvd hC hCo hhk N hsm hpn d1
      · exact hs_neg hHS hUG (d.un i) hinf hfin hp N hN htr fun b =>
          uH_neg_zeta hC hUG (d.un i) hinf hfin hp (hcd i) N hN htr (by rw [hgι i]; exact hsc) b (hW e he b)
    have hnon : ∀ i ≠ d.c₀, ConeCohomologyPowerTorsion U θ β' (((𝒳.inf π).tw (d.Q i) (resP (d.φ i) Mt)).cy 𝒜' ℬ') := by
      intro i hi
      obtain ⟨𝔠, h𝔠, hext, -⟩ := hfil i
      exact ext_neg hC hCo (fun N hN => (hbnd i N hN).1) (hpc i _ fun e he b =>
        dvd_trans (phiC_dvd_of_subset 𝒳 σt c ζ _ (Finset.subset_univ _)) (d2 i e he fun h => hi (congrArg Prod.fst h))) hext hsMt
    have hrel0 := hCell.2.2 θ β' d.c₀ hnon
    obtain ⟨𝔠, h𝔠, -, M₀, hM₀, hred, hnil₀, hsc₀⟩ := hfil d.c₀
    have hr1 := red_rel hC hCo (fun N hN => (hbnd _ N hN).1) (hpc d.c₀ _ fun e he b =>
      dvd_trans (phiC_dvd_of_subset 𝒳 σt c ζ _ (Finset.subset_univ _))
        (d2 d.c₀ e (Finset.mem_of_mem_erase he) fun h => Finset.ne_of_mem_erase he (congrArg Prod.snd h))) hred hsMt
    have hiso := (hMo B₀ B Pt.Δ Mo ϖ deg C 𝔞 f hB).2.2.2.1 PG.Δ Mo' (d.Q d.c₀).Δ deg' 𝔟 𝔠 (d.φ d.c₀)
      (d.ψ.comp d.φ₀) d.ι (d.χa.comp d.φ₀) M₀ M h𝔠 d.res (by rw [d.rng]; exact hM₀) hM
    have hiso' : FilteredModuleIsomorphic M₀ (resP d.φ₀ (twP (((f : B₀ →+* B) : B₀ →* B).comp d.χa) (resP d.ψ M))) := hiso
    have hr2 : ConeIsogenousShift U θ β' (((𝒳.inf π).tw (d.Q d.c₀) M₀).cy 𝒜' ℬ')
        (((𝒳.inf π).tw (d.Q d.c₀) (resP d.φ₀ (twP (((f : B₀ →+* B) : B₀ →* B).comp d.χa) (resP d.ψ M)))).cy 𝒜' ℬ') 0 := by
      obtain ⟨F, hF⟩ := ((hCo B Γ 𝔓 σt Y' U R (𝒳.inf π) (d.Q d.c₀) 𝒜' ℬ').2.1 _ _ hiso').2
      exact relT_zero_of_qis hC F hF
    have htr := triv_tw (Q := d.Q d.c₀) (P := d.Pw) d.pr d.φ₀ d.ext.phi (((f : B₀ →+* B) : B₀ →* B).comp d.χa) d.ψ M
    have hscQ := scal_of_pIso hiso' hsc₀
    have hr3 := hs_rel hHS hUG (d.un d.c₀) hinf hfin hp _ hsM htr (θ := θ) (β := β') d.I₀.card fun b hb =>
      uH_neg_zeta hC hUG (d.un d.c₀) hinf hfin hp (hcd d.c₀) _ hsM htr (by rw [hgι]; exact hscQ) b
        (dvd_trans (phiC_dvd_of_subset 𝒳 σt c ζ _ fun I hI => Finset.mem_erase.2 ⟨fun h =>
          hb ((Finset.mem_powersetCard.1 hI).2.symm.trans (congrArg Finset.card h)), Finset.mem_univ _⟩) d3)
    have hv : ∀ n, (d.φ₀ (g d.c₀ n) : 𝒢) = d.Pw.ι (γ n) := fun n => by
      rw [d.ext.phi, hg, (d.un d.c₀).sec, d.pw.1]
    have hscP := scal_res (h := fun n => d.Pw.ι (γ n)) hscQ hv
    have hfinW := finAll_of 𝒳 PG d.Pw 𝒜 ℬ D d.pw.1 d.pw.2 hfin
    obtain ⟨T₁, hT₁, hK₁, hex⟩ := hUT p B Γ Γ' 𝔓 𝒢 σt Y U R 𝒳 π s (d.Q d.c₀) d.Pw d.pr d.sc ρ (d.y d.c₀) (d.Ad d.c₀)
      𝒜 ℬ D d.I₀ d.φ₀ d.χ (unipotentData_of_level_eq d.Pw (d.un d.c₀) d.pw.1 d.pw.2) d.ext hinf.sec hfinW hp _ γ c ζ _ hsM
      (centralDiagonal_of_tendsto_adjoint (centralSequence_of_level_eq d.Pw hcz d.pw.1 d.pw.2) (by rw [d.pw.1]; exact hζ d.c₀)) hscP
    have hB3 := ((hCo B Γ' 𝒢 σt Y U R 𝒳 d.Pw 𝒜 ℬ).2.2.2 D hfinW
      (twP (characterToAlgebra B d.χ) (twP (((f : B₀ →+* B) : B₀ →* B).comp d.χa) (resP d.ψ M))) hsM).1
    have hr4 := rel_of_neg₁ (θ := θ) hC hex hT₁ hB3 (neg_dvd hC (negT_of_forall_kil hC hK₁)
      (dvd_trans (phiC_dvd_of_subset 𝒳 σt c ζ _ (Finset.erase_subset_erase _ (Finset.subset_univ _))) d3))
    obtain ⟨F5, hF5⟩ := ((hCo B Γ' 𝒢 σt Y U R 𝒳 d.Pw 𝒜 ℬ).2.1 _ _ (pIso_twP_twP_mul f d.χ d.χa d.ψ M)).2
    have hr5 := relT_zero_of_qis hC (θ := θ) (b := β') F5 hF5
    obtain ⟨F6, hF6⟩ := hRe B Γ' 𝒢 σ Y U R 𝒳 PG 𝒜 ℬ σt d.Pw d.Kp d.Km d.Tp d.ψ
        (((f : B₀ →+* B) : B₀ →* B).comp (characterToAlgebra B₀ d.χ * d.χa)) d.m M d.pw.1 d.pw.2 d.iw d.tp d.hψ
      (fun δ hδ => by show f (characterToAlgebra B₀ d.χ δ * d.χa δ) = 1; rw [d.triv δ hδ, map_one]) d.hm
    have hr6 := relT_zero_of_qis hC (θ := θ) (b := β') F6 hF6
    have hr56 := rel_trans₀ hC hr5 hr6
    have hr46 := rel_trans₀ hC hr4 hr56
    have hr36 := rel_trans hC hr3 hr46
    have hr26 := rel_trans₀ hC hr2 hr36
    have hr16 := rel_trans₀ hC hr1 hr26
    have hr06 := rel_trans₀ hC hrel0 hr16
    exact hr06

end CellAssembly
end Classicality
end
end
section

namespace Classicality
theorem abstractClassicalityOfInputs_holds : T.AbstractClassicalityOfInputs := fun hC hHS hCo hCA hUG hUGG hUT hUF hMo hWF hRe =>
  CellAssembly.abstractClassicality_of_parts hC hHS hCo hCA hUG hUGG hUT hUF hMo hWF hRe
end Classicality

end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace BruhatCellStatements
section defs
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E) (m : ℕ)

abbrev Sub (m : ℕ) : Type := {I : Finset (Fin (2 * m)) // I.card = m}
abbrev Cx : Type := L.V → Sub m

def sub0 : Sub m := ⟨(Finset.univ : Finset (Fin m)).map (Fin.castLEEmb (by omega)), by simp⟩

instance : Nonempty (Cx L m) := ⟨fun _ => sub0 m⟩

def perm (I : Sub m) : Fin (2 * m) ≃ Fin (2 * m) :=
  (finCongr (two_mul m)).trans (finSumFinEquiv.symm.trans ((Equiv.sumCongr (I.1.orderIsoOfFin I.2).toEquiv
    (((I.1ᶜ).orderIsoOfFin (by rw [Finset.card_compl, I.2, Fintype.card_fin]; omega)).toEquiv.trans
      (Equiv.subtypeEquivRight fun x => by simp))).trans (Equiv.sumCompl (· ∈ I.1))))

def pm {K : Type} [Field K] {n : ℕ} (τ : Fin n ≃ Fin n) : GL (Fin n) K :=
  ⟨τ.symm.toPEquiv.toMatrix, τ.toPEquiv.toMatrix, by rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]; simp, by rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]; simp⟩

def wm (c : Cx L m) : L.G (2 * m) := fun v => pm (perm m (c v)).symm

def InC (g : L.G (2 * m)) (c : Cx L m) : Prop := ∃ x ∈ L.Par m, ∃ k ∈ L.SemilocalIwahoriSubgroup (2 * m), g = x * wm L m c * k

def key (c : Cx L m) : ℕ := ∑ v, ∑ i ∈ (c v).1, (i : ℕ)

def cxEnumeration : Fin (Fintype.card (Cx L m)) ≃ Cx L m := (Fintype.equivFin _).symm
def en : Fin (Fintype.card (Cx L m)) ≃ Cx L m := (Tuple.sort (key L m ∘ cxEnumeration L m)).trans (cxEnumeration L m)

def ell (g : L.G (2 * m)) : Fin (Fintype.card (Cx L m)) := (en L m).symm (Classical.epsilon (InC L m g))

def cj (c : Cx L m) : L.Par m →* L.G (2 * m) := (MulAut.conj (wm L m c)⁻¹).toMonoidHom.comp (L.Par m).subtype
def CellIwahoriSubgroup (c : Cx L m) : Subgroup (L.Par m) := (L.SemilocalIwahoriSubgroup (2 * m)).comap (cj L m c)
def CellDominantMonoid (c : Cx L m) : Submonoid (L.Par m) := (L.IwahoriDominantMonoid (2 * m)).comap (cj L m c)

def sgn (I : Finset (Fin (2 * m))) (a b : Fin (2 * m)) : ℤ := if a ∈ I ∧ b ∉ I then -1 else if a ∉ I ∧ b ∈ I then 1 else 0
def weightAux (c : Cx L m) (j : L.MonomialExponent (2 * m)) (e : L.Emb) : ℤ :=
  j.sum fun x k => if x.1 = e then (k : ℤ) * sgn m (c (L.pl e)).1 x.2.1.1 x.2.1.2 else 0

theorem monotone_key_comp_en : Monotone (key L m ∘ en L m) := fun a b h => Tuple.monotone_sort (key L m ∘ cxEnumeration L m) h
end defs

section cz
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E) (m : ℕ)
theorem blockPosition_injective₂ (o b : Bool) : Function.Injective (cellBlockPosition m o b) := by
  intro i j h; unfold cellBlockPosition posB at h; split_ifs at h <;> simp [Fin.ext_iff] at h <;> exact Fin.ext h
def cO (o : L.V → Bool) : Cx L m := fun v => ⟨Finset.univ.image (cellBlockPosition m (o v) false), by
  rw [Finset.card_image_of_injective _ (blockPosition_injective₂ m _ _), Finset.card_univ, Fintype.card_fin]⟩
end cz
end BruhatCellStatements
namespace T
open BruhatCellStatements
def BruhatCellCover : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ m : ℕ, 0 < m → ∀ g, ∃ c, InC L m g c
def BruhatCellsDisjoint : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ m : ℕ, 0 < m → ∀ g c c', InC L m g c → InC L m g c' → c = c'
def CellPositionSumDecreasesOrStays : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ m : ℕ, 0 < m → ∀ g c c', ∀ t ∈ L.IwahoriDominantMonoid (2 * m),
  InC L m g c → InC L m (g * t) c' → c' = c ∨ key L m c' < key L m c
def CellStabilityCriterion : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ m : ℕ, 0 < m → ∀ (c : Cx L m) (a : L.V → Fin (2 * m) → ℤ),
  (∀ v, Antitone (a v)) → ∀ k ∈ L.SemilocalIwahoriSubgroup (2 * m), InC L m (wm L m c * (k * L.tor a)) c →
    ∃ k' ∈ CellIwahoriSubgroup L m c, (cj L m c k' * L.tor a)⁻¹ * (k * L.tor a) ∈ L.SemilocalIwahoriSubgroup (2 * m)
def CellIwahoriFactorisation : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ m : ℕ, 0 < m → ∀ c : Cx L m,
  ∃ (Kp Km : Subgroup (L.Par m)) (Tp : Submonoid (L.Par m)), IwahoriFactorization (CellIwahoriSubgroup L m c) Kp Km Tp ∧ Tp ≤ CellDominantMonoid L m c ∧
    ∀ a : L.V → Fin (2 * m) → ℤ, (∀ v, Antitone (a v)) → ∃ t ∈ Tp, cj L m c t = L.tor a
def BlockProjectionSectionExist : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ m : ℕ, 0 < m →
  (∃ pr : L.Par m →* L.dbl.G m, IsPr pr) ∧ ∃ sc : L.dbl.G m →* L.Par m, IsSc sc
def BlockSectionMapsIwahori : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ m : ℕ, 0 < m → ∀ (sc : L.dbl.G m →* L.Par m), IsSc sc →
  ∀ c : Cx L m, ∀ k ∈ L.dbl.SemilocalIwahoriSubgroup m, sc k ∈ CellIwahoriSubgroup L m c
def BlockProjectionMainCell : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ m : ℕ, 0 < m → ∀ (o : L.V → Bool) (pr : L.Par m →* L.dbl.G m), IsPr pr →
  (∀ x ∈ CellDominantMonoid L m (cO L m o), pr x ∈ L.dbl.IwahoriDominantMonoid m) ∧ ∀ (x : L.Par m) (a : L.V → Fin (2 * m) → ℤ), cj L m (cO L m o) x = L.tor a →
    pr x = L.dbl.tor (fun v i => a v.1 (cellBlockPosition m (o v.1) v.2 i))
def CellUnipotentRadicals : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ (m ρ : ℕ) (Γ Γ' σt σ : Type) [Group Γ] [Group Γ'] (π : Γ →* Γ') (s : Γ' →* Γ)
  (ιP : Γ →* L.Par m) (Pt : HeckeMonoidDatum Γ (L.G (2 * m)) σt) (PG : HeckeMonoidDatum Γ' (L.dbl.G m) σ) (ex : σt → L.V → Fin (2 * m) → ℤ) (a₀ : σt)
  (o : L.V → Bool) (mm : σt → σ →₀ ℕ), CeS L m ρ π s ιP Pt PG ex a₀ o mm → ∀ c₀ : Cx L m, c₀ = cO L m o →
  ∀ (pr : L.Par m →* L.dbl.G m) (sc : L.dbl.G m →* L.Par m), IsPr pr → IsSc sc →
  ∀ (Q : Cx L m → HeckeMonoidDatum Γ (L.Par m) σt), (∀ c, (Q c).ι = ιP ∧ (Q c).K = CellIwahoriSubgroup L m c ∧ (Q c).Δ = CellDominantMonoid L m c ∧
    ∀ a, cj L m c ((Q c).t a) = L.tor (ex a)) → ∀ (Pw : HeckeMonoidDatum Γ' (L.dbl.G m) σt), Pw.ι = PG.ι → Pw.K = PG.K → Pw.Δ = (CellDominantMonoid L m (c₀)).map pr →
  (∀ a, (Pw.t a : L.dbl.G m) = L.dbl.tor (fun v i => ex a v.1 (cellBlockPosition m (o v.1) v.2 i))) →
  ∃ (y : Cx L m → Multiplicative (Fin ρ → ℚ_[p]) →* L.Par m) (Ad : Cx L m → L.dbl.G m →* Matrix (Fin ρ) (Fin ρ) ℚ_[p])
    (pc : Fin ρ → L.V) (φ₀ : (Q (c₀)).Δ →* Pw.Δ) (χ : Pw.Δ →* ℤ_[p]ˣ),
    (∀ c, UnipotentRadicalData p π s (Q c) PG pr sc (y c) (Ad c)) ∧ (∀ v, (Finset.univ.filter (pc · = v)).card = m ^ 2 * L.d v) ∧
    Unip p (Q (c₀)) Pw pr sc (Ad (c₀)) (Finset.univ.filter (fun l => o (pc l))) φ₀ χ ∧
    (∀ a, ∃ k : ℕ, ((χ (Pw.t a) : ℤ_[p]) : ℚ_[p]) * ∏ v ∈ Finset.univ.filter (fun v => o v),
      Algebra.norm ℚ_[p] (L.ϖ v : L.K v) ^ ((m : ℤ) * ∑ i, (ex a v (posB m false i) - ex a v (posB m true i))) = (p : ℚ_[p]) ^ k) ∧
    (∀ δ : Pw.Δ, (δ : L.dbl.G m) ∈ PG.K → ((χ δ : ℤ_[p]) : ℚ_[p]) * ∏ v ∈ Finset.univ.filter (fun v => o v),
      (Algebra.norm ℚ_[p] ((δ : L.dbl.G m) (v, false)).val.det ^ m * (Algebra.norm ℚ_[p] ((δ : L.dbl.G m) (v, true)).val.det)⁻¹ ^ m) = 1) ∧
    ∀ (U : Ultrafilter ℕ) (γ : ℕ → Γ') (z : ∀ v : L.dbl.V, (L.dbl.K v)ˣ), (∀ n, PG.ι (γ n) ∈ PG.K) →
      ScLim U (fun n => PG.ι (γ n)) z → (∀ c, ∃ Z : Matrix (Fin ρ) (Fin ρ) ℤ_[p], IsUnit Z.det ∧ MatrixUltralimit₂ U (fun n => Ad c (PG.ι (γ n))) Z) ∧
      ∀ ζ : L.V → ℤ_[p]ˣ, (∀ v, (z (v, false)).val = algebraMap ℚ_[p] (L.K v) (ζ v : ℤ_[p]) * (z (v, true)).val) →
        ∀ c, MatrixUltralimit₂ U (fun n => Ad c (PG.ι (γ n))) (Matrix.diagonal fun l => (ζ (pc l) : ℤ_[p]))
def CellWeightDecomposition : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ (m ρ : ℕ) (Γ Γ' σt σ : Type) [Group Γ] [Group Γ'] (π : Γ →* Γ') (s : Γ' →* Γ)
  (ιP : Γ →* L.Par m) (Pt : HeckeMonoidDatum Γ (L.G (2 * m)) σt) (PG : HeckeMonoidDatum Γ' (L.dbl.G m) σ) (ex : σt → L.V → Fin (2 * m) → ℤ) (a₀ : σt)
  (o : L.V → Bool) (mm : σt → σ →₀ ℕ), CeS L m ρ π s ιP Pt PG ex a₀ o mm →
  ∀ (C : ℕ) (β η : L.Emb → Fin (2 * m) → ℤ) (𝔞 : MonoidActionMatrices (PowerSeries O) Pt.Δ (L.MonomialExponent (2 * m)) (PowerSeries.C ϖ) LocalDataAtPrime.deg C),
  LocalDataAtPrime.Pts β η 𝔞 → T.PtsId → T.LocalIwahoriFactorisation → ∀ (pr : L.Par m →* L.dbl.G m), IsPr pr → ∀ c : Cx L m, ∀ (Q : HeckeMonoidDatum Γ (L.Par m) σt), Q.ι = ιP → Q.K = CellIwahoriSubgroup L m c → Q.Δ = CellDominantMonoid L m c → (∀ a, cj L m c (Q.t a) = L.tor (ex a)) →
  ∀ φ : Q.Δ →* Pt.Δ, (∀ δ, (φ δ : L.G (2 * m)) = cj L m c δ) →
  CellWeightGrading Q pr 𝔞 φ (weightAux L m c) a₀
def MainCellWeightZeroRestriction : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ (m ρ : ℕ) (Γ Γ' σt σ : Type) [Group Γ] [Group Γ'] (π : Γ →* Γ') (s : Γ' →* Γ)
  (ιP : Γ →* L.Par m) (Pt : HeckeMonoidDatum Γ (L.G (2 * m)) σt) (PG : HeckeMonoidDatum Γ' (L.dbl.G m) σ) (ex : σt → L.V → Fin (2 * m) → ℤ) (a₀ : σt)
  (o : L.V → Bool) (mm : σt → σ →₀ ℕ), CeS L m ρ π s ιP Pt PG ex a₀ o mm → ∀ c₀ : Cx L m, c₀ = cO L m o →
  ∀ (C : ℕ) (β η : L.Emb → Fin (2 * m) → ℤ) (𝔞 : MonoidActionMatrices (PowerSeries O) Pt.Δ (L.MonomialExponent (2 * m)) (PowerSeries.C ϖ) LocalDataAtPrime.deg C),
  LocalDataAtPrime.Pts β η 𝔞 → T.PtsId → T.LocalIwahoriFactorisation → ∀ (𝔟 : MonoidActionMatrices (PowerSeries O) PG.Δ (L.dbl.MonomialExponent m) (PowerSeries.C ϖ) LocalDataAtPrime.deg C), LocalDataAtPrime.Pts (wtG o β m) (wtG o η 0) 𝔟 →
  ∀ (pr : L.Par m →* L.dbl.G m), IsPr pr → ∀ (Q : HeckeMonoidDatum Γ (L.Par m) σt), Q.ι = ιP → Q.K = CellIwahoriSubgroup L m (c₀) → Q.Δ = CellDominantMonoid L m (c₀) → (∀ a, cj L m (c₀) (Q.t a) = L.tor (ex a)) →
  ∀ φ : Q.Δ →* Pt.Δ, (∀ δ, (φ δ : L.G (2 * m)) = cj L m (c₀) δ) → ∀ (Pw : HeckeMonoidDatum Γ' (L.dbl.G m) σt), Pw.ι = PG.ι → Pw.K = PG.K → Pw.Δ = (CellDominantMonoid L m (c₀)).map pr →
  (∀ a, (Pw.t a : L.dbl.G m) = L.dbl.tor (fun v i => ex a v.1 (cellBlockPosition m (o v.1) v.2 i))) →
  ∀ (φ₀ : Q.Δ →* Pw.Δ), (∀ δ, (φ₀ δ : L.dbl.G m) = pr δ) → ∀ (χ : Pw.Δ →* ℤ_[p]ˣ), (∀ δ : Pw.Δ, (δ : L.dbl.G m) ∈ PG.K → ((χ δ : ℤ_[p]) : ℚ_[p]) * ∏ v ∈ Finset.univ.filter (fun v => o v),
      (Algebra.norm ℚ_[p] ((δ : L.dbl.G m) (v, false)).val.det ^ m * (Algebra.norm ℚ_[p] ((δ : L.dbl.G m) (v, true)).val.det)⁻¹ ^ m) = 1) →
  ∀ (ψ : Pw.Δ →* PG.Δ), (∀ δ, (ψ δ : L.dbl.G m) = δ) →
  ∃ (ι : L.dbl.MonomialExponent m → L.MonomialExponent (2 * m)) (χa : Pw.Δ →* PowerSeries O), Set.range ι = {l | weightAux L m (c₀) l = 0} ∧
    (∀ δ : Pw.Δ, (δ : L.dbl.G m) ∈ PG.K → characterToAlgebra (PowerSeries O) χ δ * χa δ = 1) ∧ (∀ a, χa (Pw.t a) = 1) ∧
    𝔞.Res 𝔟 φ (fun δ => ψ (φ₀ δ)) ι fun δ => χa (φ₀ δ)
def WeightPieceLimits : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ (m ρ : ℕ) (Γ Γ' σt σ : Type) [Group Γ] [Group Γ'] (π : Γ →* Γ') (s : Γ' →* Γ)
  (ιP : Γ →* L.Par m) (Pt : HeckeMonoidDatum Γ (L.G (2 * m)) σt) (PG : HeckeMonoidDatum Γ' (L.dbl.G m) σ) (ex : σt → L.V → Fin (2 * m) → ℤ) (a₀ : σt)
  (o : L.V → Bool) (mm : σt → σ →₀ ℕ), CeS L m ρ π s ιP Pt PG ex a₀ o mm →
  ∀ (C : ℕ) (β η : L.Emb → Fin (2 * m) → ℤ) (𝔞 : MonoidActionMatrices (PowerSeries O) Pt.Δ (L.MonomialExponent (2 * m)) (PowerSeries.C ϖ) LocalDataAtPrime.deg C),
  LocalDataAtPrime.Pts β η 𝔞 → T.PtsId → T.LocalIwahoriFactorisation → ∀ (sc : L.dbl.G m →* L.Par m), IsSc sc → ∀ c : Cx L m, ∀ (Q : HeckeMonoidDatum Γ (L.Par m) σt), Q.ι = ιP → Q.K = CellIwahoriSubgroup L m c → Q.Δ = CellDominantMonoid L m c → (∀ a, cj L m c (Q.t a) = L.tor (ex a)) →
  ∀ φ : Q.Δ →* Pt.Δ, (∀ δ, (φ δ : L.G (2 * m)) = cj L m c δ) →
  ∀ (U : Ultrafilter ℕ) (γ : ℕ → Γ') (z : ∀ v : L.dbl.V, (L.dbl.K v)ˣ) (u : L.dbl.Emb → Oˣ), (∀ n, PG.ι (γ n) ∈ PG.K) →
    ScLim U (fun n => PG.ι (γ n)) z → (∀ e, algebraMap O E (u e) = L.dbl.τ e (z (L.dbl.pl e) : L.dbl.K (L.dbl.pl e))) →
    ∀ g : ℕ → Q.Δ, (∀ n, (g n : L.Par m) = sc (PG.ι (γ n))) → ∃ ε : (L.Emb → ℤ) → PowerSeries O,
      ActsByWeightInLimit 𝔞 U (fun n => φ (g n)) (weightAux L m c) ε ∧ ∀ e, InterpolatesPowers p (ε e)
        (∏ τ, u (τ, false) ^ (∑ x ∈ (c (L.pl τ)).1, β τ x - e τ) * u (τ, true) ^ (∑ x ∈ (c (L.pl τ)).1ᶜ, β τ x + e τ) : Oˣ)
        (∏ τ, u (τ, false) ^ (∑ x ∈ (c (L.pl τ)).1, η τ x) * u (τ, true) ^ (∑ x ∈ (c (L.pl τ)).1ᶜ, η τ x) : Oˣ)
end T
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CellWeightAssembly
open BruhatCellStatements

theorem posB_mono (m : ℕ) (b : Bool) : Monotone (posB m b) := by
  intro i j h
  have h' : (i : ℕ) ≤ j := h
  rw [Fin.le_iff_val_le_val]; cases b <;> simp only [posB, Bool.false_eq_true, if_false, if_true] <;> simp <;> omega

theorem blockPosition_monotone (m : ℕ) (o b : Bool) : Monotone (cellBlockPosition m o b) := posB_mono m _

theorem iwFac_mono {𝒢 : Type} [Group 𝒢] {K Kp Km : Subgroup 𝒢} {Tp Tp' : Submonoid 𝒢} (h : IwahoriFactorization K Kp Km Tp)
    (hle : Tp' ≤ Tp) : IwahoriFactorization K Kp Km Tp' :=
  ⟨h.lp, h.lm, h.fac, fun t ht t' ht' => h.com t (hle ht) t' (hle ht'), fun t ht => h.cp t (hle ht),
    fun t ht => h.cm t (hle ht), fun t ht => h.cap t (hle ht), fun t ht => h.fin t (hle ht)⟩

theorem blockProjection_section {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
    {m : ℕ} {pr : L.Par m →* L.dbl.G m} {sc : L.dbl.G m →* L.Par m} (hpr : IsPr pr) (hsc : IsSc sc) (g : L.dbl.G m) :
    pr (sc g) = g := by
  funext v; apply Matrix.GeneralLinearGroup.ext; intro i j; rw [hpr, hsc]; simp

theorem mem_blockSubset_iff {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
    (m : ℕ) (o : L.V → Bool) (v : L.V) (a : Fin (2 * m)) :
    a ∈ (cO L m o v).1 ↔ (o v = true ∧ (a : ℕ) < m) ∨ (o v = false ∧ m ≤ (a : ℕ)) := by
  simp only [cO, Finset.mem_image, Finset.mem_univ, true_and, cellBlockPosition, posB]
  cases h : o v
  · simp only [Bool.not_false, if_true, if_false, Bool.false_eq_true, false_and, true_and, false_or]
    constructor
    · rintro ⟨i, rfl⟩; simp
    · intro ha; exact ⟨⟨a - m, by omega⟩, Fin.ext (by simp; omega)⟩
  · simp only [if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, true_and, false_and, or_false]
    constructor
    · rintro ⟨i, rfl⟩; simp
    · intro ha; exact ⟨⟨a, ha⟩, Fin.ext rfl⟩

theorem sgn_le {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
    (m : ℕ) (o : L.V → Bool) (v : L.V) (a b : Fin (2 * m)) (hab : a < b) :
    if o v then sgn m (cO L m o v).1 a b ≤ 0 else 0 ≤ sgn m (cO L m o v).1 a b := by
  have ha := mem_blockSubset_iff L m o v a; have hb := mem_blockSubset_iff L m o v b; have hab' : (a : ℕ) < b := hab
  unfold sgn; cases h : o v <;> simp only [h] at ha hb ⊢ <;> split_ifs <;> simp_all <;> omega

theorem wt_sign {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E)
    (m : ℕ) (o : L.V → Bool) (j : L.MonomialExponent (2 * m)) (e : L.Emb) :
    if o (L.pl e) then weightAux L m (cO L m o) j e ≤ 0 else 0 ≤ weightAux L m (cO L m o) j e := by
  have key := fun x : L.Var (2 * m) => sgn_le L m o (L.pl e) x.2.1.1 x.2.1.2 x.2.2
  unfold weightAux Finsupp.sum
  by_cases h : o (L.pl e) = true
  · rw [if_pos h]; apply Finset.sum_nonpos; intro x _; dsimp only; split_ifs with hx
    · have := key x; rw [if_pos h] at this; exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) this
    · exact le_refl 0
  · rw [if_neg h]; apply Finset.sum_nonneg; intro x _; dsimp only; split_ifs with hx
    · have := key x; rw [if_neg h] at this; exact mul_nonneg (Nat.cast_nonneg _) this
    · exact le_refl 0

theorem concreteClassicalityData_of_cell_weights (hMk : T.MkP) (hPI : T.PtsId) (hLI : T.LocalIwahoriFactorisation) (hBru : T.BruhatCellCover) (hDsj : T.BruhatCellsDisjoint) (hDwn : T.CellPositionSumDecreasesOrStays)
    (hSty : T.CellStabilityCriterion) (hKcF : T.CellIwahoriFactorisation) (hPrSc : T.BlockProjectionSectionExist) (hScK : T.BlockSectionMapsIwahori) (hPrD : T.BlockProjectionMainCell) (hUn : T.CellUnipotentRadicals) (hWd : T.CellWeightDecomposition) (hRs : T.MainCellWeightZeroRestriction)
    (hWs : T.WeightPieceLimits) : T.ConcreteClassicalityData := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO m ρ Γ Γ' σt σ _ _ π s ιP Pt PG ex a₀ o mm C β η 𝔞 𝔟 hS h𝔞 h𝔟
  have hm0 := hS.mpos
  obtain ⟨hIw, hTp, hDl, -, -⟩ := hLI p O E ϖ L hO (2 * m)
  obtain ⟨-, hTp', -, ⟨Kp', Km', hIF', -⟩, -⟩ := hLI p O E ϖ L.dbl hO m
  have hQ : ∀ c : Cx L m, ∃ Q : HeckeMonoidDatum Γ (L.Par m) σt, Q.ι = ιP ∧ Q.K = CellIwahoriSubgroup L m c ∧ Q.Δ = CellDominantMonoid L m c ∧
      ∀ a, cj L m c (Q.t a) = L.tor (ex a) := by
    intro c
    obtain ⟨Kp, Km, Tp, hF, hTD, ht⟩ := hKcF p O E ϖ L hO m hm0 c
    choose t htT htc using fun a => ht (ex a) (hS.tt a).2
    obtain ⟨Q, h1, h2, h3, h4⟩ := hMk Γ (L.Par m) σt ιP (CellIwahoriSubgroup L m c) Kp Km Tp (CellDominantMonoid L m c) t hF htT
      (fun k hk => by
        show cj L m c k ∈ L.IwahoriDominantMonoid (2 * m)
        exact (le_sup_left : (L.SemilocalIwahoriSubgroup (2 * m)).toSubmonoid ≤ L.IwahoriDominantMonoid (2 * m)) hk) hTD
    exact ⟨Q, h1, h2, h3, fun a => by rw [h4]; exact htc a⟩
  choose Q hQ using hQ
  have hPwt : ∀ a, L.dbl.tor (fun v i => ex a v.1 (cellBlockPosition m (o v.1) v.2 i)) ∈ L.dbl.Tp m := fun a =>
    (hTp' _).2 ⟨_, fun v i j hij => (hS.tt a).2 v.1 (blockPosition_monotone m (o v.1) v.2 hij), rfl⟩
  obtain ⟨⟨pr, hpr⟩, ⟨sc, hsc⟩⟩ := hPrSc p O E ϖ L hO m hm0
  have hScK := hScK p O E ϖ L hO m hm0 sc hsc
  obtain ⟨hPrD, hPrT⟩ := hPrD p O E ϖ L hO m hm0 o pr hpr
  have hKD : ∀ c : Cx L m, ∀ k ∈ CellIwahoriSubgroup L m c, k ∈ CellDominantMonoid L m c := fun c k hk =>
    (le_sup_left : (L.SemilocalIwahoriSubgroup (2 * m)).toSubmonoid ≤ L.IwahoriDominantMonoid (2 * m)) hk
  have hPwt2 : ∀ a, L.dbl.tor (fun v i => ex a v.1 (cellBlockPosition m (o v.1) v.2 i)) ∈ (CellDominantMonoid L m (cO L m o)).map pr := fun a =>
    ⟨(Q (cO L m o)).t a, (SetLike.ext_iff.1 (hQ _).2.2.1 _).1 ((Q (cO L m o)).t a).2, hPrT _ _ ((hQ _).2.2.2 a)⟩
  obtain ⟨Pw, hPwι, hPwK, hPwΔ, hPwt'⟩ := hMk Γ' (L.dbl.G m) σt PG.ι PG.K Kp' Km' (L.dbl.Tp m ⊓ (CellDominantMonoid L m (cO L m o)).map pr)
    ((CellDominantMonoid L m (cO L m o)).map pr) (fun a => L.dbl.tor (fun v i => ex a v.1 (cellBlockPosition m (o v.1) v.2 i)))
    (iwFac_mono (by rw [hS.kg.1]; exact hIF') inf_le_left) (fun a => ⟨hPwt a, hPwt2 a⟩)
    (fun k hk => ⟨sc k, hKD _ _ (hScK _ k (by rw [← hS.kg.1]; exact hk)), blockProjection_section L hpr hsc k⟩) inf_le_right
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, en L m c₀ = cO L m o := ⟨_, Equiv.apply_symm_apply _ _⟩
  have hPwΔ' : Pw.Δ = (CellDominantMonoid L m (en L m c₀)).map pr := by rw [hc₀]; exact hPwΔ
  obtain ⟨y, Ad, pc, φ₀, χ, hU0, hpc, hUn, hχt, hχK, hlim⟩ := hUn p O E ϖ L hO m ρ Γ Γ' σt σ π s ιP Pt PG ex a₀ o mm hS
    (en L m c₀) hc₀ pr sc hpr hsc Q hQ Pw hPwι hPwK hPwΔ' hPwt'
  let φ : ∀ c : Cx L m, (Q c).Δ →* Pt.Δ := fun c =>
    { toFun := fun δ => ⟨cj L m c δ, by rw [hS.kt.2]; exact (SetLike.ext_iff.1 (hQ c).2.2.1 _).1 δ.2⟩
      map_one' := by ext; simp
      map_mul' := by intro a b; ext; simp }
  have hφ : ∀ c δ, (φ c δ : L.G (2 * m)) = cj L m c δ := fun c δ => rfl
  let ψ : Pw.Δ →* PG.Δ :=
    { toFun := fun δ => ⟨δ, by
        have h := (SetLike.ext_iff.1 hPwΔ _).1 δ.2; obtain ⟨x, hx, hxe⟩ := h; rw [hS.kg.2, ← hxe]; exact hPrD x hx⟩
      map_one' := by ext; simp
      map_mul' := by intro a b; ext; simp }
  obtain ⟨ι, χa, hrng, htriv, hχa1, hres⟩ := hRs p O E ϖ L hO m ρ Γ Γ' σt σ π s ιP Pt PG ex a₀ o mm hS (en L m c₀) hc₀ C β η 𝔞 h𝔞 hPI hLI
    𝔟 h𝔟 pr hpr (Q (en L m c₀)) (hQ _).1 (hQ _).2.1 (hQ _).2.2.1 (hQ _).2.2.2 (φ (en L m c₀)) (fun δ => rfl) Pw hPwι hPwK hPwΔ'
    hPwt' φ₀ hUn.phi χ hχK ψ (fun δ => rfl)
  have hWd' := fun c => hWd p O E ϖ L hO m ρ Γ Γ' σt σ π s ιP Pt PG ex a₀ o mm hS C β η 𝔞 h𝔞 hPI hLI pr hpr c (Q c)
    (hQ c).1 (hQ c).2.1 (hQ c).2.2.1 (hQ c).2.2.2 (φ c) (fun δ => rfl)
  have hgK : ∀ (c : Cx L m) (γ : ℕ → Γ'), (∀ n, PG.ι (γ n) ∈ PG.K) → ∀ n, sc (PG.ι (γ n)) ∈ (Q c).Δ := fun c γ hγ n => by
    rw [(hQ c).2.2.1]; exact hKD c _ (hScK c _ (by rw [← hS.kg.1]; exact hγ n))
  have hBru' := hBru p O E ϖ L hO m hm0
  have hDsj' := hDsj p O E ϖ L hO m hm0
  have hep : ∀ g, InC L m g (Classical.epsilon (InC L m g)) := fun g => Classical.epsilon_spec (hBru' g)
  have hell : ∀ g c, ell L m g = c ↔ InC L m g (en L m c) := by
    intro g c; constructor
    · intro h; have := hep g; rw [← h]; unfold ell; rwa [Equiv.apply_symm_apply]
    · intro h; unfold ell; rw [hDsj' g _ _ (hep g) h, Equiv.symm_apply_apply]
  have hcells : Cells Pt (L.Par m).subtype (ell L m) (fun c => wm L m (en L m c)) (fun c => Q (en L m c))
      (fun c => φ (en L m c)) := {
    inj := Subtype.val_injective
    iot := fun c γ => by simp [(hQ _).1, hS.iot]
    cell := fun g c => by
      rw [hell]; constructor
      · rintro ⟨x, hx, k, hk, rfl⟩; exact ⟨⟨x, hx⟩, k, by rw [hS.kt.1]; exact hk, rfl⟩
      · rintro ⟨x, k, hk, rfl⟩; exact ⟨x, x.2, k, by rw [← hS.kt.1]; exact hk, rfl⟩
    down := fun g x hx => by
      rw [hS.kt.2] at hx
      rcases hDwn p O E ϖ L hO m hm0 g _ _ x hx (hep g) (hep (g * x)) with h | h
      · unfold ell; rw [h]
      · unfold ell; by_contra hlt; rw [not_le] at hlt
        have := monotone_key_comp_en L m hlt.le; simp only [Function.comp, Equiv.apply_symm_apply] at this; omega
    conj := fun c δ => by simp [hφ, cj]
    lev := fun c x => by rw [(hQ _).2.1, hS.kt.1]; simp [CellIwahoriSubgroup, cj]
    tt := fun c a => Subtype.ext (by rw [hφ, (hQ _).2.2.2, (hS.tt a).1])
    stay := fun c a k hk h => by
      rw [hS.kt.1] at hk ⊢; rw [(hS.tt a).1] at h ⊢
      obtain ⟨k', hk', h'⟩ := hSty p O E ϖ L hO m hm0 (en L m c) (ex a) (hS.tt a).2 k hk ((hell _ _).1 h)
      exact ⟨k', by rw [(hQ _).2.1]; exact hk', h'⟩ }
  refine ⟨Fintype.card (Cx L m), ClassicalityData.mk (L.Par m).subtype (ell L m) (fun c => wm L m (en L m c))
    (fun c => Q (en L m c)) (fun c => φ (en L m c)) hcells pr sc (fun c => y (en L m c)) (fun c => Ad (en L m c)) (fun c => hU0 _)
    (fun c => weightAux L m (en L m c)) (fun c => hWd' _) c₀ Pw ⟨hPwι, hPwK⟩ (Finset.univ.filter (fun l => o (pc l))) φ₀ χ hUn ψ
    (fun δ => rfl) χa htriv ι hrng hres mm Kp' Km' (L.dbl.Tp m) (by rw [hS.kg.1]; exact hIF') hS.tg
    (fun a => by obtain ⟨l, h1, h2⟩ := hS.hm a; exact ⟨l, h1, by rw [hPwt']; exact h2⟩),
    fun c v => (en L m c v).1, pc, rfl, ?_, fun c v => (en L m c v).2, fun v => by show (en L m c₀ v).1 = _; rw [hc₀]; rfl,
    fun j e => by simp only [hc₀]; exact wt_sign L m o j e, hpc, rfl,
    fun a => ⟨hχa1 a, hχt a⟩, ?_⟩
  · intro c c' h; apply (en L m).injective; funext v; exact Subtype.ext (congrFun h v)
  · intro U γ z u hγ hz hu
    choose ε hε1 hε2 using fun c : Fin (Fintype.card (Cx L m)) => hWs p O E ϖ L hO m ρ Γ Γ' σt σ π s ιP Pt PG ex a₀ o mm hS
      C β η 𝔞 h𝔞 hPI hLI sc hsc (en L m c) (Q _) (hQ _).1 (hQ _).2.1 (hQ _).2.2.1 (hQ _).2.2.2 (φ _) (fun δ => rfl)
      U γ z u hγ hz hu (fun n => ⟨_, hgK (en L m c) γ hγ n⟩) (fun n => rfl)
    obtain ⟨hZ, hζ⟩ := hlim U γ z hγ hz
    choose Z hZ using hZ
    exact ⟨fun i n => ⟨_, hgK (en L m i) γ hγ n⟩, ε, fun i n => rfl, hε1, hε2, ⟨fun i => Z (en L m i), fun i => hZ _⟩,
      fun ζ hζ' i => hζ ζ hζ' _⟩
end CellWeightAssembly
end Classicality
end
end
section

open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace BlockProjectionSection
open BruhatCellStatements

section blk
variable {K : Type} [Field K] (m : ℕ)

def eB : Fin m ⊕ Fin m ≃ Fin (2 * m) := finSumFinEquiv.trans (finCongr (two_mul m).symm)

theorem blockEquiv_inl₂ (i : Fin m) : eB m (Sum.inl i) = posB m false i := by ext; simp [eB, posB]
theorem blockEquiv_inr₂ (i : Fin m) : eB m (Sum.inr i) = posB m true i := by ext; simp [eB, posB, add_comm]

theorem posB_inj (b : Bool) : Function.Injective (posB m b) := by
  intro i j h; cases b <;> simp [posB, Fin.ext_iff] at h <;> exact Fin.ext h

theorem posB_ne (i j : Fin m) : posB m true i ≠ posB m false j := by
  simp only [posB, if_true, Bool.false_eq_true, if_false, ne_eq, Fin.ext_iff]; omega

def LL (M : Matrix (Fin (2 * m)) (Fin (2 * m)) K) : Prop := ∀ i j, M (posB m true i) (posB m false j) = 0

def blk (b : Bool) (M : Matrix (Fin (2 * m)) (Fin (2 * m)) K) : Matrix (Fin m) (Fin m) K := M.submatrix (posB m b) (posB m b)

theorem sum_split (f : Fin (2 * m) → K) : ∑ k, f k = ∑ l, f (posB m false l) + ∑ l, f (posB m true l) := by
  rw [← (eB m).sum_comp, Fintype.sum_sum_type]; simp [blockEquiv_inl₂, blockEquiv_inr₂]

theorem mul_entry (M N : Matrix (Fin (2 * m)) (Fin (2 * m)) K) (x y : Fin (2 * m)) : (M * N) x y =
    ∑ l, M x (posB m false l) * N (posB m false l) y + ∑ l, M x (posB m true l) * N (posB m true l) y := by
  rw [Matrix.mul_apply, sum_split]

theorem blockCondition_mul {M N : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (hM : LL m M) (hN : LL m N) : LL m (M * N) := by
  intro i j; rw [mul_entry]; simp [hM i, hN _ j]

theorem blk_mul {M N : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (hM : LL m M) (hN : LL m N) (b : Bool) :
    blk m b (M * N) = blk m b M * blk m b N := by
  ext i j; simp only [blk, Matrix.submatrix_apply, Matrix.mul_apply]; rw [← Matrix.mul_apply, mul_entry]
  cases b
  · simp [hN _ j]
  · simp [hM i]

theorem blk_one (b : Bool) : blk m b (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) K) = 1 := by
  ext i j; simp only [blk, Matrix.submatrix_apply, Matrix.one_apply, (posB_inj m b).eq_iff]

theorem LL_of_mul_eq_one {M N : Matrix (Fin (2 * m)) (Fin (2 * m)) K} (hM : LL m M) (h1 : N * M = 1) : LL m N := by
  have hM' : ∀ i j, M (posB m true i) (posB m false j) = 0 := hM
  have hA : blk m false N * blk m false M = 1 := by
    ext i j
    have := congrFun (congrFun h1 (posB m false i)) (posB m false j)
    rw [mul_entry] at this; simp only [hM', mul_zero, Finset.sum_const_zero, add_zero] at this
    simp only [blk, Matrix.submatrix_apply, Matrix.mul_apply]; rw [this]
    simp only [Matrix.one_apply, (posB_inj m false).eq_iff]
  have hC : N.submatrix (posB m true) (posB m false) * blk m false M = 0 := by
    ext i j
    have := congrFun (congrFun h1 (posB m true i)) (posB m false j)
    rw [mul_entry] at this; simp only [hM', mul_zero, Finset.sum_const_zero, add_zero] at this
    simp only [blk, Matrix.submatrix_apply, Matrix.mul_apply]; rw [this]
    simp [posB_ne]
  have hA' := mul_eq_one_comm.1 hA
  intro i j
  have : N.submatrix (posB m true) (posB m false) = 0 := by
    rw [← Matrix.mul_one (N.submatrix _ _), ← hA', ← Matrix.mul_assoc, hC, Matrix.zero_mul]
  exact congrFun (congrFun this i) j

def bd (A D : Matrix (Fin m) (Fin m) K) : Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
  (Matrix.fromBlocks A 0 0 D).submatrix (eB m).symm (eB m).symm

theorem bd_mul (A D A' D' : Matrix (Fin m) (Fin m) K) : bd m A D * bd m A' D' = bd m (A * A') (D * D') := by
  unfold bd; rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]; simp

theorem bd_one : bd m (1 : Matrix (Fin m) (Fin m) K) 1 = 1 := by
  unfold bd; rw [Matrix.fromBlocks_one]; exact Matrix.submatrix_one_equiv _

theorem bd_apply (A D : Matrix (Fin m) (Fin m) K) (b b' : Bool) (i j : Fin m) :
    bd m A D (posB m b i) (posB m b' j) = if b = b' then (if b then D else A) i j else 0 := by
  unfold bd
  cases b <;> cases b' <;> simp only [← blockEquiv_inl₂, ← blockEquiv_inr₂, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂] <;> simp
end blk
section grp
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E) (m : ℕ)

def PS : Subgroup (L.G (2 * m)) where
  carrier := {g | ∀ v, LL m (g v).val}
  mul_mem' := fun {a b} ha hb v => by
    show LL m ((a v).val * (b v).val); exact blockCondition_mul m (ha v) (hb v)
  one_mem' := fun v i j => by
    show (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) (L.K v)) _ _ = 0; rw [Matrix.one_apply_ne (posB_ne m i j)]
  inv_mem' := fun {a} ha v => LL_of_mul_eq_one m (ha v) (by show ((a v)⁻¹).val * (a v).val = 1; exact Units.inv_mul _)

theorem par_le : L.Par m ≤ PS L m := (Subgroup.closure_le _).2 fun g hg v i j => hg v i j

theorem LL_val_of_par (g : L.Par m) (v : L.V) : LL m (g.1 v).val := par_le L m g.2 v
theorem LL_inv_val_of_par (g : L.Par m) (v : L.V) : LL m (g.1 v)⁻¹.val := par_le L m ((L.Par m).inv_mem g.2) v

def prF (g : L.Par m) (v : L.dbl.V) : GL (Fin m) (L.dbl.K v) :=
  ⟨blk m v.2 (g.1 v.1).val, blk m v.2 (g.1 v.1)⁻¹.val,
    by rw [← blk_mul m (LL_val_of_par L m g v.1) (LL_inv_val_of_par L m g v.1), Units.mul_inv, blk_one],
    by rw [← blk_mul m (LL_inv_val_of_par L m g v.1) (LL_val_of_par L m g v.1), Units.inv_mul, blk_one]⟩

def pr : L.Par m →* L.dbl.G m where
  toFun g := prF L m g
  map_one' := by
    funext v; apply Units.ext; show blk m v.2 (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) (L.K v.1)) = 1; exact blk_one m v.2
  map_mul' g h := by
    funext v; apply Units.ext
    show blk m v.2 ((g.1 v.1).val * (h.1 v.1).val) = blk m v.2 (g.1 v.1).val * blk m v.2 (h.1 v.1).val
    exact blk_mul m (LL_val_of_par L m g v.1) (LL_val_of_par L m h v.1) v.2

def scF (g : L.dbl.G m) : L.G (2 * m) := fun v =>
  ⟨bd m (g (v, false)).val (g (v, true)).val, bd m (g (v, false))⁻¹.val (g (v, true))⁻¹.val,
    by rw [bd_mul]; simp [bd_one], by rw [bd_mul]; simp [bd_one]⟩

theorem leviSection_mem_parabolic (g : L.dbl.G m) : scF L m g ∈ L.Par m := Subgroup.subset_closure fun v i j => by
  show bd m _ _ (posB m true i) (posB m false j) = 0; rw [bd_apply]; simp

def sc : L.dbl.G m →* L.Par m where
  toFun g := ⟨scF L m g, leviSection_mem_parabolic L m g⟩
  map_one' := by
    apply Subtype.ext; funext v; apply Units.ext; show bd m 1 1 = 1; exact bd_one m
  map_mul' g h := by
    apply Subtype.ext; funext v; apply Units.ext
    show bd m _ _ = bd m _ _ * bd m _ _; rw [bd_mul]; rfl
end grp
end BlockProjectionSection

theorem blockProjectionSectionExist_holds : T.BlockProjectionSectionExist := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO m hm
  exact ⟨⟨BlockProjectionSection.pr L m, fun g v i j => rfl⟩, ⟨BlockProjectionSection.sc L m, fun g v b b' i j => by
    show BlockProjectionSection.bd m _ _ _ _ = _; rw [BlockProjectionSection.bd_apply]; cases b <;> cases b' <;> rfl⟩⟩
end Classicality
end
end
section

open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace BlockSectionIwahori
open BruhatCellStatements BlockProjectionSection

theorem posB_surj (m : ℕ) (x : Fin (2 * m)) : ∃ b i, x = posB m b i := by
  rcases h : (eB m).symm x with i | i
  · exact ⟨false, i, by rw [← blockEquiv_inl₂, ← h, Equiv.apply_symm_apply]⟩
  · exact ⟨true, i, by rw [← blockEquiv_inr₂, ← h, Equiv.apply_symm_apply]⟩

theorem perm_f (m : ℕ) (I : Sub m) (i : Fin m) :
    perm m I (posB m false i) = ((I.1.orderIsoOfFin I.2 i : I.1) : Fin (2 * m)) := by
  rw [← blockEquiv_inl₂]; simp [perm, eB]

theorem perm_t (m : ℕ) (I : Sub m) (i : Fin m) : perm m I (posB m true i) =
    (((I.1ᶜ).orderIsoOfFin (by rw [Finset.card_compl, I.2, Fintype.card_fin]; omega) i : (I.1ᶜ : Finset (Fin (2 * m)))) :
      Fin (2 * m)) := by
  rw [← blockEquiv_inr₂]; simp [perm, eB]
  rw [show Fin.addNat i m = Fin.natAdd m i from Fin.ext (by simp [add_comm]), finSumFinEquiv_symm_apply_natAdd]; simp

theorem perm_lt (m : ℕ) (I : Sub m) (b : Bool) (i j : Fin m) :
    perm m I (posB m b j) < perm m I (posB m b i) ↔ j < i := by
  cases b
  · rw [perm_f, perm_f, Subtype.coe_lt_coe, OrderIso.lt_iff_lt]
  · rw [perm_t, perm_t, Subtype.coe_lt_coe, OrderIso.lt_iff_lt]

theorem conj_entry {K : Type} [Field K] {n : ℕ} (τ : Fin n ≃ Fin n) (X : GL (Fin n) K) (a b : Fin n) :
    ((pm τ)⁻¹ * X * pm τ).val a b = X.val (τ a) (τ b) := by
  show ((τ.toPEquiv.toMatrix * X.val * τ.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) K)) a b = _
  rw [PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul]; simp

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E) (m : ℕ)

theorem cellConj_apply (c : Cx L m) (x : L.Par m) (v : L.V) (a b : Fin (2 * m)) :
    ((cj L m c x) v).val a b = (x.1 v).val ((perm m (c v)).symm a) ((perm m (c v)).symm b) := by
  show (((wm L m c v)⁻¹ * x.1 v * (wm L m c v)⁻¹⁻¹ : GL (Fin (2 * m)) (L.K v))).val a b = _
  rw [inv_inv]; exact conj_entry _ _ _ _

theorem scK (sc : L.dbl.G m →* L.Par m) (hsc : IsSc sc) (c : Cx L m) : ∀ k ∈ L.dbl.SemilocalIwahoriSubgroup m, sc k ∈ CellIwahoriSubgroup L m c := by
  intro k hk
  have hle : L.dbl.SemilocalIwahoriSubgroup m ≤ (CellIwahoriSubgroup L m c).comap sc := by
    refine (Subgroup.closure_le _).2 fun g hg => ?_
    show cj L m c (sc g) ∈ L.SemilocalIwahoriSubgroup (2 * m)
    apply Subgroup.subset_closure
    intro v a b
    obtain ⟨b1, i, hi⟩ := posB_surj m ((perm m (c v)).symm a)
    obtain ⟨b2, j, hj⟩ := posB_surj m ((perm m (c v)).symm b)
    have hinv : (cj L m c (sc g) v)⁻¹ = cj L m c (sc g⁻¹) v := by rw [map_inv, map_inv]; rfl
    rw [hinv, cellConj_apply, cellConj_apply, hi, hj, hsc, hsc]
    refine ⟨?_, ?_, ?_⟩
    · split_ifs with h
      · subst h; exact (hg (v, b1) i j).1
      · exact zero_mem _
    · split_ifs with h
      · subst h; exact (hg (v, b1) i j).2.1
      · exact zero_mem _
    · intro hab; split_ifs with h
      · subst h; refine (hg (v, b1) i j).2.2 ?_
        have ha : a = perm m (c v) (posB m b1 i) := by rw [← hi, Equiv.apply_symm_apply]
        have hb : b = perm m (c v) (posB m b1 j) := by rw [← hj, Equiv.apply_symm_apply]
        rw [ha, hb] at hab; exact (perm_lt m (c v) b1 i j).1 hab
      · rw [zero_mul]; exact zero_mem _
  exact hle hk
end
end BlockSectionIwahori

theorem blockSectionMapsIwahori_holds : T.BlockSectionMapsIwahori := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO m hm sc hsc c
  exact BlockSectionIwahori.scK L m sc hsc c
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace T
def DiagonalUnitsOnMonomials : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ (N C : ℕ) (Δ : Submonoid (L.G N)) (β η : L.Emb → Fin N → ℤ)
  (𝔞 : MonoidActionMatrices (PowerSeries O) Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C), LocalDataAtPrime.Pts β η 𝔞 → T.PtsId →
  ∀ (D : Δ) (dd : ∀ v, Fin N → L.K v) (u : L.Emb → Fin N → Oˣ),
    (∀ v i j, ((D : L.G N) v).val i j = if i = j then dd v i else 0) →
    (∀ e i, algebraMap O E (u e i) = L.τ e (dd (L.pl e) i)) →
    (∀ j l, 𝔞.a D j l = if j = l then
      PowerSeries.C ((j.prod fun x k => ((u x.1 x.2.1.1 * (u x.1 x.2.1.2)⁻¹ : Oˣ) : O) ^ k)) * 𝔞.a D 0 0 else 0) ∧
    InterpolatesPowers p (𝔞.a D 0 0) (∏ e, ∏ i, u e i ^ β e i : Oˣ) (∏ e, ∏ i, u e i ^ η e i : Oˣ)
def InterpolatingSeriesCloseToOne : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => T.PtsId → ∃ k₀ : ℕ, ∀ (k : ℕ) (κ : PowerSeries O) (A Z : O),
  ϖ ^ (k + k₀) ∣ A - 1 → ϖ ^ (k + k₀) ∣ Z - 1 → InterpolatesPowers p κ A Z → PowerSeries.C ϖ ^ k ∣ κ - 1
end T
end Classicality
end
end
section

open Filter IsLocalRing
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CongruenceLimitExistence
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}

def CongruenceUnits (ϖ : O) (k : ℕ) : Subgroup Oˣ where
  carrier := {a | ϖ ^ k ∣ (a : O) - 1}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    show ϖ ^ k ∣ ((a * b : Oˣ) : O) - 1
    have e : ((a * b : Oˣ) : O) - 1 = (a : O) * ((b : O) - 1) + ((a : O) - 1) := by push_cast; ring
    rw [e]; exact dvd_add (dvd_mul_of_dvd_right hb _) ha
  inv_mem' := fun {a} ha => by
    show ϖ ^ k ∣ ((a⁻¹ : Oˣ) : O) - 1
    have e : ((a⁻¹ : Oˣ) : O) - 1 = -((a⁻¹ : Oˣ) : O) * ((a : O) - 1) := by
      have h := a.inv_mul; linear_combination h
    rw [e]; exact dvd_mul_of_dvd_right ha _

theorem mem_Cg {k : ℕ} {a : Oˣ} : a ∈ CongruenceUnits ϖ k ↔ ϖ ^ k ∣ (a : O) - 1 := Iff.rfl

theorem cg_iff {k : ℕ} (a b : Oˣ) : ϖ ^ k ∣ (a : O) - b ↔ a * b⁻¹ ∈ CongruenceUnits ϖ k := by
  rw [mem_Cg]
  have e : (a : O) - b = (((a * b⁻¹ : Oˣ) : O) - 1) * b := by
    have h := b.inv_mul; push_cast; linear_combination (-(a : O)) * h
  rw [e, Units.dvd_mul_right]

theorem eq_zero_of_dvd (hϖ : Irreducible ϖ) {a : O} (h : ∀ r, ϖ ^ r ∣ a) : a = 0 := by
  by_contra ha
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  obtain ⟨c, hc⟩ := h (n + 1)
  have hne : ϖ ^ n ≠ 0 := pow_ne_zero _ hϖ.ne_zero
  have e : (u : O) = ϖ * c := by apply mul_right_cancel₀ hne; rw [hc]; ring
  exact hϖ.not_isUnit (isUnit_of_mul_isUnit_left (e ▸ u.isUnit))

theorem C_dvd_iff {r : ℕ} {f : PowerSeries O} :
    PowerSeries.C ϖ ^ r ∣ f ↔ ∀ k, ϖ ^ r ∣ PowerSeries.coeff k f := by
  constructor
  · rintro ⟨g, rfl⟩ k; rw [← map_pow, PowerSeries.coeff_C_mul]; exact dvd_mul_right _ _
  · intro h; choose g hg using h
    refine ⟨PowerSeries.mk g, ?_⟩
    ext k; rw [← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hg k]

theorem ev_C (ev : PowerSeries O →ₐ[O] O) (a : O) : ev (PowerSeries.C a) = a := by
  simpa using ev.commutes a

theorem ev_dvd (ev : PowerSeries O →ₐ[O] O) {r : ℕ} {f : PowerSeries O} (h : PowerSeries.C ϖ ^ r ∣ f) : ϖ ^ r ∣ ev f := by
  obtain ⟨g, rfl⟩ := h; rw [map_mul, map_pow, ev_C]; exact dvd_mul_right _ _

theorem smod_iff (hϖ : Irreducible ϖ) (x y : O) (m : ℕ) :
    x ≡ y [SMOD ((maximalIdeal O) ^ m • ⊤ : Submodule O O)] ↔ ϖ ^ m ∣ x - y := by
  rw [SModEq.sub_mem, (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ, Ideal.span_singleton_pow,
    smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton]

theorem exists_limit_of_pow_dvd_sub (hϖ : Irreducible ϖ) (hc : IsAdicComplete (maximalIdeal O) O) (c : ℕ → O)
    (h : ∀ r r', r ≤ r' → ϖ ^ r ∣ c r - c r') : ∃ L, ∀ r, ϖ ^ r ∣ c r - L := by
  obtain ⟨L, hL⟩ := hc.toIsPrecomplete.prec' c (fun {m n} hmn => (smod_iff hϖ _ _ _).2 (h m n hmn))
  exact ⟨L, fun r => (smod_iff hϖ _ _ _).1 (hL r)⟩

theorem lim_ex (hϖ : Irreducible ϖ) (hc : IsAdicComplete (maximalIdeal O) O) (U : Ultrafilter ℕ) (f : ℕ → PowerSeries O)
    (h : ∀ r, ∀ᶠ n in (U : Filter ℕ), ∀ᶠ n' in (U : Filter ℕ), PowerSeries.C ϖ ^ r ∣ f n - f n') :
    ∃ F, ∀ r, ∀ᶠ n in (U : Filter ℕ), PowerSeries.C ϖ ^ r ∣ f n - F := by
  have hW : ∀ r, ∃ n, ∀ᶠ n' in (U : Filter ℕ), PowerSeries.C ϖ ^ r ∣ f n - f n' := fun r => (h r).exists
  choose nr hnr using hW
  have hcs : ∀ r r', r ≤ r' → PowerSeries.C ϖ ^ r ∣ f (nr r) - f (nr r') := by
    intro r r' hrr'
    obtain ⟨n'', h1, h2⟩ := ((hnr r).and (hnr r')).exists
    have h3 : PowerSeries.C ϖ ^ r ∣ f (nr r') - f n'' := (pow_dvd_pow _ hrr').trans h2
    have e : f (nr r) - f (nr r') = (f (nr r) - f n'') - (f (nr r') - f n'') := by ring
    rw [e]; exact dvd_sub h1 h3
  choose L hL using fun k => exists_limit_of_pow_dvd_sub hϖ hc (fun r => PowerSeries.coeff k (f (nr r)))
    (fun r r' h => by rw [← map_sub]; exact (C_dvd_iff.1 (hcs r r' h)) k)
  refine ⟨PowerSeries.mk L, fun r => (hnr r).mono fun n hn => ?_⟩
  rw [C_dvd_iff]; intro k
  have h1 := C_dvd_iff.1 hn k; rw [map_sub] at h1
  have h2 := hL k r
  rw [map_sub, PowerSeries.coeff_mk]
  have e : PowerSeries.coeff k (f n) - L k =
      (PowerSeries.coeff k (f (nr r)) - L k) - (PowerSeries.coeff k (f (nr r)) - PowerSeries.coeff k (f n)) := by ring
  rw [e]; exact dvd_sub h2 h1
end CongruenceLimitExistence
end Classicality
end
end
section

open Filter IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TorusUnitCloseness
open BruhatCellStatements BlockProjectionSection BlockSectionIwahori

def ix (m : ℕ) (I : Sub m) (a : Fin (2 * m)) : Fin m ⊕ Fin m := (eB m).symm ((perm m I).symm a)
def sd (m : ℕ) (I : Sub m) (a : Fin (2 * m)) : Bool := (ix m I a).isRight

theorem sd_false_iff (m : ℕ) (I : Sub m) (a : Fin (2 * m)) : sd m I a = false ↔ a ∈ I.1 := by
  have ha : a = perm m I (eB m (ix m I a)) := by simp [ix]
  unfold sd
  rcases h : ix m I a with i | i
  · rw [h, blockEquiv_inl₂, perm_f] at ha; simp only [Sum.isRight_inl, true_iff]; rw [ha]; exact Finset.coe_mem _
  · rw [h, blockEquiv_inr₂, perm_t] at ha; simp only [Sum.isRight_inr, Bool.true_eq_false, false_iff]; rw [ha]
    exact Finset.mem_compl.1 (Finset.coe_mem _)

theorem scal_inv {K : Type} [Field K] {N : ℕ} (g : GL (Fin N) K) (x : K) (hg : g.val = Matrix.scalar _ x) (i : Fin N) :
    g⁻¹.val i i * x = 1 := by
  have h := congrFun (congrFun g.inv_mul i) i
  rw [hg, Matrix.scalar_apply, Matrix.mul_diagonal] at h; simpa using h

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E] [Algebra O E]
  [Algebra ℚ_[p] E] [Algebra ℤ_[p] O] {ϖ : O} (L : LocalDataAtPrime p O E) (hO : CoefficientRingConditions p O E ϖ)
include hO

theorem alg_inj : Function.Injective (algebraMap O E) := by
  haveI := hO.frac; exact IsFractionRing.injective O E

theorem tau_unit (e : L.Emb) (x : L.K (L.pl e)) (hx : x ∈ L.Ov _) (hx' : x⁻¹ ∈ L.Ov _) (hx0 : x ≠ 0) :
    ∃ u : Oˣ, algebraMap O E u = L.τ e x := by
  obtain ⟨a, ha⟩ := L.τint e x hx
  obtain ⟨b, hb⟩ := L.τint e x⁻¹ hx'
  have hab : a * b = 1 := alg_inj hO (by rw [map_mul, ha, hb, ← map_mul, mul_inv_cancel₀ hx0, map_one, map_one])
  exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ha⟩

theorem tau_close (e : L.Emb) (x x' : L.K (L.pl e)) (k : ℕ)
    (h : (x - x') * (((L.ϖ (L.pl e))⁻¹ ^ k : (L.K (L.pl e))ˣ) : L.K (L.pl e)) ∈ L.Ov _) (u u' : Oˣ)
    (hu : algebraMap O E u = L.τ e x) (hu' : algebraMap O E u' = L.τ e x') : ϖ ^ k ∣ (u : O) - u' := by
  obtain ⟨t, ht⟩ := L.τint e _ (L.mem (L.pl e)).1
  obtain ⟨s, hs⟩ := L.τint e _ h
  have htm : t ∈ maximalIdeal O := fun hu => L.τϖ e t ht hu
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hO.irr, Ideal.mem_span_singleton] at htm
  have hxx : x - x' = ((L.ϖ (L.pl e) : L.K (L.pl e))) ^ k *
      ((x - x') * (((L.ϖ (L.pl e))⁻¹ ^ k : (L.K (L.pl e))ˣ) : L.K (L.pl e))) := by
    rw [mul_comm, mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one, mul_one]
  have e1 : (u : O) - u' = t ^ k * s := by
    apply alg_inj hO
    rw [map_sub, hu, hu', ← map_sub, hxx, map_mul, map_pow, ← ht, ← hs, map_mul, map_pow]
  rw [e1]; exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd htm k) _
end
end TorusUnitCloseness
end Classicality
end
end
section

open Filter IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ConjugateSectionScalar
open BruhatCellStatements BlockProjectionSection BlockSectionIwahori TorusUnitCloseness

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] (L : LocalDataAtPrime p O E) (m : ℕ)

theorem cj_sc_apply_of_scalar (c : Cx L m) (sc : L.dbl.G m →* L.Par m) (hsc : IsSc sc) (X : L.dbl.G m) (x : ∀ v : L.dbl.V, L.dbl.K v)
    (hX : ∀ v, (X v).val = Matrix.scalar _ (x v)) (v : L.V) (a b : Fin (2 * m)) :
    ((cj L m c (sc X)) v).val a b = if a = b then x (v, sd m (c v) a) else 0 := by
  have hsc' : ∀ g v b b' i j, ((sc g).1 v).val (posB m b i) (posB m b' j) = if b = b' then (g (v, b)).val i j else 0 := hsc
  rw [cellConj_apply]
  have hs : (perm m (c v)).symm a = eB m (ix m (c v) a) := by simp [ix]
  have ht : (perm m (c v)).symm b = eB m (ix m (c v) b) := by simp [ix]
  have hab : a = b ↔ ix m (c v) a = ix m (c v) b :=
    ⟨fun h => h ▸ rfl, fun h => (perm m (c v)).symm.injective ((eB m).symm.injective h)⟩
  rw [hs, ht]; simp only [hab]; unfold sd
  generalize ix m (c v) a = s; generalize ix m (c v) b = t
  rcases s with i | i <;> rcases t with j | j <;> simp [blockEquiv_inl₂, blockEquiv_inr₂, hsc', hX, Matrix.scalar_apply, Matrix.diagonal_apply]

variable {L m}
theorem zpow_sum' {G : Type} [CommGroup G] (a : G) {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i :=
  Finset.induction_on s (by simp) (fun i s hi ih => by rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add, ih])

theorem hv (c : Cx L m) {G : Type} [CommGroup G] (U : L.dbl.Emb → G) (τ : L.Emb) (a b : Fin (2 * m)) :
    U (τ, sd m (c (L.pl τ)) a) * (U (τ, sd m (c (L.pl τ)) b))⁻¹ =
      (U (τ, false) * (U (τ, true))⁻¹) ^ (-sgn m (c (L.pl τ)).1 a b) := by
  have ha := sd_false_iff m (c (L.pl τ)) a; have hb := sd_false_iff m (c (L.pl τ)) b
  unfold sgn
  cases h1 : sd m (c (L.pl τ)) a <;> cases h2 : sd m (c (L.pl τ)) b <;> simp only [h1, h2, true_iff, Bool.true_eq_false, false_iff] at ha hb <;>
    simp [ha, hb, mul_comm]

theorem rho_eq (c : Cx L m) {G : Type} [CommGroup G] (U : L.dbl.Emb → G) (j : L.MonomialExponent (2 * m)) :
    (j.prod fun x k => (U (x.1, sd m (c (L.pl x.1)) x.2.1.1) * (U (x.1, sd m (c (L.pl x.1)) x.2.1.2))⁻¹) ^ k) =
      ∏ τ, (U (τ, false) * (U (τ, true))⁻¹) ^ (-weightAux L m c j τ) := by
  unfold weightAux Finsupp.sum Finsupp.prod
  simp_rw [hv c U]
  symm
  rw [Finset.prod_congr rfl (fun τ _ => by rw [← Finset.sum_neg_distrib, zpow_sum']), Finset.prod_comm]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [Finset.prod_eq_single x.1 (fun τ _ hτ => by rw [if_neg (Ne.symm hτ)]; simp) (by simp), if_pos rfl,
    ← zpow_natCast, ← zpow_mul]
  congr 1; ring

theorem regroup (c : Cx L m) {G : Type} [CommGroup G] (U : L.dbl.Emb → G) (β : L.Emb → Fin (2 * m) → ℤ) :
    ∏ e, ∏ a, U (e, sd m (c (L.pl e)) a) ^ β e a =
      ∏ τ, U (τ, false) ^ (∑ a ∈ (c (L.pl τ)).1, β τ a) * U (τ, true) ^ (∑ a ∈ (c (L.pl τ)).1ᶜ, β τ a) := by
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← Finset.prod_mul_prod_compl (c (L.pl e)).1, zpow_sum', zpow_sum']
  congr 1
  · exact Finset.prod_congr rfl fun a ha => by rw [(sd_false_iff m _ a).2 ha]
  · refine Finset.prod_congr rfl fun a ha => ?_
    have : sd m (c (L.pl e)) a = true := by
      by_contra h; rw [Bool.not_eq_true] at h; exact Finset.mem_compl.1 ha ((sd_false_iff m _ a).1 h)
    rw [this]

theorem xform {G : Type} [CommGroup G] (F T : G) (S S' e : ℤ) :
    F ^ (S - e) * T ^ (S' + e) = (F * T⁻¹) ^ (-e) * (F ^ S * T ^ S') := by
  rw [zpow_sub, zpow_add, zpow_neg, mul_zpow, mul_inv, inv_zpow', zpow_neg T e, inv_inv]
  simp only [mul_comm, mul_assoc, mul_left_comm]
end
end ConjugateSectionScalar
end Classicality
end
end
section

open Filter IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CongruenceProductLimit
open BruhatCellStatements BlockProjectionSection BlockSectionIwahori CongruenceLimitExistence TorusUnitCloseness ConjugateSectionScalar

theorem prod_cg {G : Type} [CommGroup G] (H : Subgroup G) {ι : Type} (s : Finset ι) (f g : ι → G)
    (h : ∀ i, f i * (g i)⁻¹ ∈ H) : (∏ i ∈ s, f i) * (∏ i ∈ s, g i)⁻¹ ∈ H := by
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]; exact H.prod_mem fun i _ => h i

theorem zpow_cg {G : Type} [CommGroup G] (H : Subgroup G) (f g : G) (k : ℤ) (h : f * g⁻¹ ∈ H) :
    f ^ k * (g ^ k)⁻¹ ∈ H := by
  rw [← inv_zpow, ← mul_zpow]; exact H.zpow_mem h k

theorem diag_inv {K : Type} [Field K] {N : ℕ} (G : GL (Fin N) K) (d : Fin N → K) (hd : ∀ i, d i ≠ 0)
    (hG : G.val = Matrix.diagonal d) : G⁻¹.val = Matrix.diagonal d⁻¹ := by
  have h1 : G.val * Matrix.diagonal d⁻¹ = 1 := by
    rw [hG, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; simp [hd i]
  calc G⁻¹.val = G⁻¹.val * (G.val * Matrix.diagonal d⁻¹) := by rw [h1, Matrix.mul_one]
    _ = Matrix.diagonal d⁻¹ := by rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

theorem unit_coe_prod {O : Type} [CommRing O] {ι : Type} (j : ι →₀ ℕ) (f : ι → Oˣ) :
    (j.prod fun x k => ((f x : Oˣ) : O) ^ k) = ((j.prod fun x k => f x ^ k : Oˣ) : O) := by
  simp only [Finsupp.prod, Units.coe_prod, Units.val_pow_eq_pow_val]
theorem ratio_cg {G : Type} [CommGroup G] (H : Subgroup G) (a b c d : G) (h1 : a * c⁻¹ ∈ H) (h2 : b * d⁻¹ ∈ H) :
    (a * b⁻¹) * (c * d⁻¹)⁻¹ ∈ H := by
  have h := H.mul_mem h1 (H.inv_mem h2)
  have e : (a * b⁻¹) * (c * d⁻¹)⁻¹ = a * c⁻¹ * (b * d⁻¹)⁻¹ := by
    simp only [mul_inv, inv_inv]; simp only [mul_comm, mul_assoc, mul_left_comm]
  rw [e]; exact h

theorem dprod_cg {G : Type} [CommGroup G] (H : Subgroup G) {ι κ : Type} [Fintype ι] [Fintype κ] (f g : ι → κ → G)
    (b : ι → κ → ℤ) (h : ∀ i j, f i j * (g i j)⁻¹ ∈ H) :
    (∏ i, ∏ j, f i j ^ b i j) * (∏ i, ∏ j, g i j ^ b i j)⁻¹ ∈ H :=
  prod_cg H _ _ _ fun i => prod_cg H _ _ _ fun j => zpow_cg H _ _ _ (h i j)

section
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}

theorem close_prod {R : ℕ} {A A' Z Z' : Oˣ} (hA : A * A'⁻¹ ∈ CongruenceUnits ϖ R) (hZ : Z * Z'⁻¹ ∈ CongruenceUnits ϖ R) (k : ℕ) :
    ϖ ^ R ∣ (A : O) * (Z : O) ^ k - (A' : O) * (Z' : O) ^ k := by
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul, cg_iff]
  have h := (CongruenceUnits ϖ R).mul_mem hA ((CongruenceUnits ϖ R).pow_mem hZ k)
  have e : A * Z ^ k * (A' * Z' ^ k)⁻¹ = A * A'⁻¹ * (Z * Z'⁻¹) ^ k := by
    rw [mul_inv, mul_pow, inv_pow]; simp only [mul_assoc, mul_left_comm]
  rw [e]; exact h

theorem lim_val (hϖ : Irreducible ϖ) (F : PowerSeries O) (ev : PowerSeries O →ₐ[O] O) (c : O)
    (h : ∀ R : ℕ, ∃ κ : PowerSeries O, PowerSeries.C ϖ ^ R ∣ κ - F ∧ ϖ ^ R ∣ ev κ - c) : ev F = c := by
  rw [← sub_eq_zero]; apply eq_zero_of_dvd hϖ; intro R
  obtain ⟨κ, h1, h2⟩ := h R
  have h3 := ev_dvd ev h1; rw [map_sub] at h3
  have e : ev F - c = -(ev κ - ev F) + (ev κ - c) := by ring
  rw [e]; exact dvd_add (dvd_neg.2 h3) h2

end

theorem fin_eq {O : Type} [CommRing O] (ρ A Z X : Oˣ) (hX : ρ * A = X) (k : ℕ) :
    (ρ : O) * ((A : O) * (Z : O) ^ k) = (X : O) * (Z : O) ^ k := by
  rw [← hX, Units.val_mul, mul_assoc]
end CongruenceProductLimit
end Classicality
end
end
section

open Filter IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace WeightPieceCauchy
open BruhatCellStatements BlockProjectionSection BlockSectionIwahori CongruenceLimitExistence TorusUnitCloseness ConjugateSectionScalar CongruenceProductLimit

theorem cauchy {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E]
    [Algebra O E] [Algebra ℚ_[p] E] [Algebra ℤ_[p] O] {ϖ : O} (L : LocalDataAtPrime p O E) (hO : CoefficientRingConditions p O E ϖ) (hD : T.DiagonalUnitsOnMonomials)
    (hPI : T.PtsId) {N C k₀ : ℕ} {Δ : Submonoid (L.G N)} (hIΔ : ∀ g ∈ L.SemilocalIwahoriSubgroup N, g ∈ Δ) {β η : L.Emb → Fin N → ℤ}
    (𝔞 : MonoidActionMatrices (PowerSeries O) Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C) (h𝔞 : LocalDataAtPrime.Pts β η 𝔞)
    (hk₀ : ∀ (k : ℕ) (κ : PowerSeries O) (A Z : O), ϖ ^ (k + k₀) ∣ A - 1 → ϖ ^ (k + k₀) ∣ Z - 1 → InterpolatesPowers p κ A Z →
      PowerSeries.C ϖ ^ k ∣ κ - 1)
    (U : Ultrafilter ℕ) (D : ℕ → Δ) (dd : ℕ → ∀ v, Fin N → L.K v) (hdd : ∀ n v a, dd n v a ≠ 0)
    (hDent : ∀ n v a b, ((D n : L.G N) v).val a b = if a = b then dd n v a else 0) (hDin : ∀ n, (D n : L.G N) ∈ L.SemilocalIwahoriSubgroup N)
    (uu : ℕ → L.Emb → Fin N → Oˣ) (huu : ∀ n e a, algebraMap O E (uu n e a) = L.τ e (dd n (L.pl e) a))
    (w : L.Emb → Fin N → Oˣ) (hcl : ∀ k, ∀ᶠ n in (U : Filter ℕ), ∀ e a, uu n e a * (w e a)⁻¹ ∈ CongruenceUnits ϖ k) :
    ∀ r, ∀ᶠ n in (U : Filter ℕ), ∀ᶠ n' in (U : Filter ℕ), PowerSeries.C ϖ ^ r ∣ 𝔞.a (D n) 0 0 - 𝔞.a (D n') 0 0 := by
  have hDd := fun n => hD p O E ϖ L hO N C Δ β η 𝔞 h𝔞 hPI (D n) (dd n) (uu n) (hDent n) (huu n)
  intro r
  refine (hcl (r + k₀)).mono fun n hn => (hcl (r + k₀)).mono fun n' hn' => ?_
  have hEm : ((D n' : Δ) : L.G N)⁻¹ * (D n : L.G N) ∈ Δ :=
    hIΔ _ ((L.SemilocalIwahoriSubgroup N).mul_mem ((L.SemilocalIwahoriSubgroup N).inv_mem (hDin n')) (hDin n))
  have hsplit : D n = D n' * ⟨_, hEm⟩ := Subtype.ext (by simp)
  have hEent : ∀ v a b, ((((⟨_, hEm⟩ : Δ) : L.G N)) v).val a b = if a = b then dd n v a * (dd n' v a)⁻¹ else 0 := by
    intro v a b
    have h1 : (((D n' : Δ) : L.G N) v).val = Matrix.diagonal (dd n' v) := by
      ext a b; rw [hDent, Matrix.diagonal_apply]
    have h2 : (((D n : Δ) : L.G N) v).val = Matrix.diagonal (dd n v) := by
      ext a b; rw [hDent, Matrix.diagonal_apply]
    have h3 := diag_inv _ _ (hdd n' v) h1
    have hmat : ((((⟨_, hEm⟩ : Δ) : L.G N)) v).val = Matrix.diagonal (fun a => dd n v a * (dd n' v a)⁻¹) := by
      show ((((D n' : Δ) : L.G N) v)⁻¹ * ((D n : Δ) : L.G N) v).val = _
      rw [Units.val_mul, h3, h2, Matrix.diagonal_mul_diagonal]; congr 1; funext a; simp [mul_comm]
    rw [hmat, Matrix.diagonal_apply]
  have hEd := hD p O E ϖ L hO N C Δ β η 𝔞 h𝔞 hPI ⟨_, hEm⟩ (fun v a => dd n v a * (dd n' v a)⁻¹)
    (fun e a => uu n e a * (uu n' e a)⁻¹) hEent
    (fun e a => by rw [Units.val_mul, map_mul, map_units_inv, huu, huu, map_mul, map_inv₀])
  beta_reduce at hEd
  have hmemE : ∀ e a, uu n e a * (uu n' e a)⁻¹ ∈ CongruenceUnits ϖ (r + k₀) := fun e a => by
    have h := (CongruenceUnits ϖ (r + k₀)).mul_mem (hn e a) ((CongruenceUnits ϖ (r + k₀)).inv_mem (hn' e a))
    convert h using 1; group
  have hAE : ϖ ^ (r + k₀) ∣ ((∏ e, ∏ a, (uu n e a * (uu n' e a)⁻¹) ^ β e a : Oˣ) : O) - 1 :=
    (CongruenceUnits ϖ (r + k₀)).prod_mem fun e _ => (CongruenceUnits ϖ (r + k₀)).prod_mem fun a _ => (CongruenceUnits ϖ (r + k₀)).zpow_mem (hmemE _ _) _
  have hZE : ϖ ^ (r + k₀) ∣ ((∏ e, ∏ a, (uu n e a * (uu n' e a)⁻¹) ^ η e a : Oˣ) : O) - 1 :=
    (CongruenceUnits ϖ (r + k₀)).prod_mem fun e _ => (CongruenceUnits ϖ (r + k₀)).prod_mem fun a _ => (CongruenceUnits ϖ (r + k₀)).zpow_mem (hmemE _ _) _
  have hκE := hk₀ r _ _ _ hAE hZE hEd.2
  have hmul := 𝔞.mul (D n') ⟨_, hEm⟩ 0 0 r ((𝔞.fin (LocalDataAtPrime.deg (0 : L.MonomialExponent N) + C * r)).toFinset)
    (fun l hl => (Set.Finite.mem_toFinset _).2 hl)
  rw [← hsplit] at hmul
  have hsum : ∑ l ∈ (𝔞.fin (LocalDataAtPrime.deg (0 : L.MonomialExponent N) + C * r)).toFinset, 𝔞.a (D n') 0 l * 𝔞.a ⟨_, hEm⟩ l 0 =
      𝔞.a (D n') 0 0 * 𝔞.a ⟨_, hEm⟩ 0 0 := by
    refine Finset.sum_eq_single 0 (fun l _ hl => ?_) (fun h => (h ((Set.Finite.mem_toFinset _).2 (by simp [LocalDataAtPrime.deg]))).elim)
    rw [(hDd n').1 0 l, if_neg (Ne.symm hl), zero_mul]
  rw [hsum] at hmul
  have e1 : 𝔞.a (D n) 0 0 - 𝔞.a (D n') 0 0 = (𝔞.a (D n) 0 0 - 𝔞.a (D n') 0 0 * 𝔞.a ⟨_, hEm⟩ 0 0) +
      𝔞.a (D n') 0 0 * (𝔞.a ⟨_, hEm⟩ 0 0 - 1) := by ring
  rw [e1]; exact dvd_add hmul (dvd_mul_of_dvd_right hκE _)
end WeightPieceCauchy
end Classicality
end
end
section

open Filter IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace WeightInterpolationPart
open BruhatCellStatements BlockProjectionSection BlockSectionIwahori CongruenceLimitExistence TorusUnitCloseness ConjugateSectionScalar CongruenceProductLimit

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E] [Algebra O E]
  [Algebra ℚ_[p] E] {ϖ : O} (L : LocalDataAtPrime p O E) (m : ℕ) (c : Cx L m) {Δ : Type} [Monoid Δ] {C : ℕ}
  (𝔞 : MonoidActionMatrices (PowerSeries O) Δ (L.MonomialExponent (2 * m)) (PowerSeries.C ϖ) LocalDataAtPrime.deg C) (U : Ultrafilter ℕ) (D : ℕ → Δ)
  (Un : ℕ → L.dbl.Emb → Oˣ) (u : L.dbl.Emb → Oˣ) (F : PowerSeries O)

theorem actsByWeightInLimit_cell (hF : ∀ r, ∀ᶠ n in (U : Filter ℕ), PowerSeries.C ϖ ^ r ∣ 𝔞.a (D n) 0 0 - F)
    (hcl : ∀ k, ∀ᶠ n in (U : Filter ℕ), ∀ e, Un n e * (u e)⁻¹ ∈ CongruenceUnits ϖ k)
    (hDd : ∀ n j l, 𝔞.a (D n) j l = if j = l then PowerSeries.C (j.prod fun x k =>
      ((Un n (x.1, sd m (c (L.pl x.1)) x.2.1.1) * (Un n (x.1, sd m (c (L.pl x.1)) x.2.1.2))⁻¹ : Oˣ) : O) ^ k) *
        𝔞.a (D n) 0 0 else 0) :
    ActsByWeightInLimit 𝔞 U D (weightAux L m c) (fun e => PowerSeries.C ((∏ τ, (u (τ, false) * (u (τ, true))⁻¹) ^ (-e τ) : Oˣ) : O) * F) := by
  intro r
  refine ((hF r).and (hcl r)).mono fun n hn j l hjl => ?_
  obtain ⟨hn1, hn2⟩ := hn
  rw [hDd n j l]
  split_ifs with h
  · subst h
    beta_reduce
    rw [unit_coe_prod j (fun x => Un n (x.1, sd m (c (L.pl x.1)) x.2.1.1) * (Un n (x.1, sd m (c (L.pl x.1)) x.2.1.2))⁻¹),
      rho_eq c (Un n) j]
    have hρ : ϖ ^ r ∣ ((∏ τ, (Un n (τ, false) * (Un n (τ, true))⁻¹) ^ (-weightAux L m c j τ) : Oˣ) : O) -
        ((∏ τ, (u (τ, false) * (u (τ, true))⁻¹) ^ (-weightAux L m c j τ) : Oˣ) : O) := by
      rw [cg_iff]; apply prod_cg; intro τ; apply zpow_cg
      exact ratio_cg _ _ _ _ _ (hn2 (τ, false)) (hn2 (τ, true))
    obtain ⟨t, ht⟩ := hρ
    generalize ((∏ τ, (Un n (τ, false) * (Un n (τ, true))⁻¹) ^ (-weightAux L m c j τ) : Oˣ) : O) = a at ht ⊢
    generalize ((∏ τ, (u (τ, false) * (u (τ, true))⁻¹) ^ (-weightAux L m c j τ) : Oˣ) : O) = b at ht ⊢
    have e1 : PowerSeries.C a * 𝔞.a (D n) 0 0 - PowerSeries.C b * F =
        PowerSeries.C a * (𝔞.a (D n) 0 0 - F) + PowerSeries.C ϖ ^ r * (PowerSeries.C t * F) := by
      rw [← map_pow, ← mul_assoc, ← map_mul, ← ht, map_sub]; ring
    rw [e1]; exact dvd_add (dvd_mul_of_dvd_right hn1 _) (dvd_mul_right _ _)
  · rw [sub_zero]; exact dvd_zero _

theorem torusCharacter_part (hϖ : Irreducible ϖ) (β η : L.Emb → Fin (2 * m) → ℤ)
    (hF : ∀ r, ∀ᶠ n in (U : Filter ℕ), PowerSeries.C ϖ ^ r ∣ 𝔞.a (D n) 0 0 - F)
    (hcl : ∀ k, ∀ᶠ n in (U : Filter ℕ), ∀ e, Un n e * (u e)⁻¹ ∈ CongruenceUnits ϖ k)
    (hDi : ∀ n, InterpolatesPowers p (𝔞.a (D n) 0 0) (∏ e, ∏ a, Un n (e, sd m (c (L.pl e)) a) ^ β e a : Oˣ)
      (∏ e, ∏ a, Un n (e, sd m (c (L.pl e)) a) ^ η e a : Oˣ)) (e : L.Emb → ℤ) :
    InterpolatesPowers p (PowerSeries.C ((∏ τ, (u (τ, false) * (u (τ, true))⁻¹) ^ (-e τ) : Oˣ) : O) * F)
      (∏ τ, u (τ, false) ^ (∑ x ∈ (c (L.pl τ)).1, β τ x - e τ) * u (τ, true) ^ (∑ x ∈ (c (L.pl τ)).1ᶜ, β τ x + e τ) : Oˣ)
      (∏ τ, u (τ, false) ^ (∑ x ∈ (c (L.pl τ)).1, η τ x) * u (τ, true) ^ (∑ x ∈ (c (L.pl τ)).1ᶜ, η τ x) : Oˣ) := by
  intro ev r hev
  have hAu := lim_val hϖ F ev _ fun R' => by
    obtain ⟨n, hn1, hn2⟩ := ((hF R').and (hcl R')).exists
    refine ⟨_, hn1, ?_⟩
    rw [hDi n ev r hev]
    exact close_prod (dprod_cg _ _ (fun e a => u (e, sd m (c (L.pl e)) a)) β fun e a => hn2 _)
      (dprod_cg _ _ (fun e a => u (e, sd m (c (L.pl e)) a)) η fun e a => hn2 _) (p * r)
  have hX : (∏ τ, (u (τ, false) * (u (τ, true))⁻¹) ^ (-e τ)) * (∏ e, ∏ a, u (e, sd m (c (L.pl e)) a) ^ β e a) =
      ∏ τ, u (τ, false) ^ (∑ x ∈ (c (L.pl τ)).1, β τ x - e τ) * u (τ, true) ^ (∑ x ∈ (c (L.pl τ)).1ᶜ, β τ x + e τ) := by
    rw [regroup c u β, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun τ _ => (xform _ _ _ _ _).symm
  rw [map_mul, ev_C, hAu, fin_eq _ _ _ _ hX, regroup c u η]
end
end WeightInterpolationPart
end Classicality
end
end
section

open Filter IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace WeightPieceLimitAssembly
open BruhatCellStatements BlockProjectionSection BlockSectionIwahori CongruenceLimitExistence TorusUnitCloseness ConjugateSectionScalar CongruenceProductLimit

theorem weightPieceLimits_of (hD : T.DiagonalUnitsOnMonomials) (hI : T.InterpolatingSeriesCloseToOne) : T.WeightPieceLimits := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO m ρ Γ Γ' σt σ _ _ π s ιP Pt PG ex a₀ o mm hS C β η 𝔞 h𝔞 hPI hLI sc hsc c Q hQι hQK
    hQΔ hQt φ hφ U γ z u hγ hz hu g hg
  obtain ⟨x, hx, hlim⟩ := hz
  have hϖ := hO.irr
  have hIwd := (hLI p O E ϖ L.dbl hO m).1
  have hmem : ∀ n, PG.ι (γ n) ∈ L.dbl.SemilocalIwahoriSubgroup m := fun n => hS.kg.1 ▸ hγ n
  have i0 : Fin m := ⟨0, hS.mpos⟩
  have hxu : ∀ n (v : L.dbl.V), x n v ∈ L.Ov v.1 ∧ (x n v)⁻¹ ∈ L.Ov v.1 ∧ x n v ≠ 0 := by
    intro n v
    have h := (hIwd _).1 (hmem n) v i0 i0
    have h1 := scal_inv (PG.ι (γ n) v) (x n v) (hx n v) i0
    rw [hx n v, Matrix.scalar_apply, Matrix.diagonal_apply_eq] at h
    have h0 : x n v ≠ 0 := fun h0 => by rw [h0, mul_zero] at h1; exact zero_ne_one h1
    refine ⟨h.1, ?_, h0⟩
    rw [← eq_inv_of_mul_eq_one_left h1]; exact h.2.1
  choose Un hUn using fun n (e : L.dbl.Emb) =>
    tau_unit L hO e.1 (x n (L.pl e.1, e.2)) (hxu n (L.pl e.1, e.2)).1 (hxu n (L.pl e.1, e.2)).2.1 (hxu n (L.pl e.1, e.2)).2.2
  have hcl : ∀ k, ∀ᶠ n in (U : Filter ℕ), ∀ e, Un n e * (u e)⁻¹ ∈ CongruenceUnits ϖ k := fun k =>
    (hlim k).mono fun n hn e => (cg_iff _ _).1 (tau_close L hO e.1 _ _ k (hn (L.pl e.1, e.2)) _ _ (hUn n e) (hu e))
  have hD_ent : ∀ n v a b, (((φ (g n) : Pt.Δ) : L.G (2 * m)) v).val a b =
      if a = b then x n (v, sd m (c v) a) else 0 := by
    intro n v a b; rw [hφ, hg]; exact cj_sc_apply_of_scalar L m c sc hsc (PG.ι (γ n)) (x n) (hx n) v a b
  have hDin : ∀ n, ((φ (g n) : Pt.Δ) : L.G (2 * m)) ∈ L.SemilocalIwahoriSubgroup (2 * m) := by
    intro n; rw [hφ, hg]; exact scK L m sc hsc c _ (hmem n)
  have hDd := fun n => hD p O E ϖ L hO (2 * m) C Pt.Δ β η 𝔞 h𝔞 hPI (φ (g n)) (fun v a => x n (v, sd m (c v) a))
    (fun e a => Un n (e, sd m (c (L.pl e)) a)) (hD_ent n) (fun e a => hUn n _)
  beta_reduce at hDd
  obtain ⟨k₀, hk₀⟩ := hI p O E ϖ L hO hPI
  have hcau := WeightPieceCauchy.cauchy L hO hD hPI
    (fun g hg => (SetLike.ext_iff.1 hS.kt.2 _).2 ((le_sup_left : (L.SemilocalIwahoriSubgroup (2 * m)).toSubmonoid ≤ L.IwahoriDominantMonoid (2 * m)) hg))
    𝔞 h𝔞 hk₀ U (fun n => φ (g n)) (fun n v a => x n (v, sd m (c v) a)) (fun n v a => (hxu n _).2.2) hD_ent hDin
    (fun n e a => Un n (e, sd m (c (L.pl e)) a)) (fun n e a => hUn n _) (fun e a => u (e, sd m (c (L.pl e)) a))
    (fun k => (hcl k).mono fun n hn e a => hn _)
  obtain ⟨F, hF⟩ := lim_ex hϖ hO.cpl U (fun n => 𝔞.a (φ (g n)) 0 0) hcau
  exact ⟨_, WeightInterpolationPart.actsByWeightInLimit_cell L m c 𝔞 U (fun n => φ (g n)) Un u F hF hcl (fun n => (hDd n).1),
    fun e => WeightInterpolationPart.torusCharacter_part L m c 𝔞 U (fun n => φ (g n)) Un u F hϖ β η hF hcl (fun n => (hDd n).2) e⟩
end WeightPieceLimitAssembly
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace UpperLowerDecomposition
section ul
variable {E : Type} [Field E] {N : ℕ}
theorem upper_lower_decomposition_unique (n n' b b' : Matrix (Fin N) (Fin N) E) (hn : ∀ i j, j < i → n i j = 0) (hn1 : ∀ i, n i i = 1)
    (hn' : ∀ i j, j < i → n' i j = 0) (hn1' : ∀ i, n' i i = 1) (hb : ∀ i j, i < j → b i j = 0) (hb' : ∀ i j, i < j → b' i j = 0)
    (hb0 : ∀ i, b i i ≠ 0) (h : n * b = n' * b') : n = n' ∧ b = b' := by
  have t1 : n.BlockTriangular id := fun i j hij => hn i j hij
  have t2 : n'.BlockTriangular id := fun i j hij => hn' i j hij
  have t3 : b.BlockTriangular OrderDual.toDual := fun i j hij => hb i j hij
  have t4 : b'.BlockTriangular OrderDual.toDual := fun i j hij => hb' i j hij
  have d2 : IsUnit n'.det := by rw [Matrix.det_of_upperTriangular t2]; simp [hn1']
  have d3 : IsUnit b.det := by
    rw [Matrix.det_of_lowerTriangular b t3]; exact (Finset.prod_ne_zero_iff.2 fun i _ => hb0 i).isUnit
  let := n'.invertibleOfIsUnitDet d2
  let := b.invertibleOfIsUnitDet d3
  have e : n'⁻¹ * n = b' * b⁻¹ := by
    calc n'⁻¹ * n = n'⁻¹ * (n * b) * b⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ d3, Matrix.mul_one]
      _ = _ := by rw [h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ d2, Matrix.one_mul]
  have u1 : (n'⁻¹ * n).BlockTriangular id := (Matrix.blockTriangular_inv_of_blockTriangular t2).mul t1
  have u2 : (n'⁻¹ * n).BlockTriangular OrderDual.toDual := e ▸ t4.mul (Matrix.blockTriangular_inv_of_blockTriangular t3)
  have e2 : n = n' * (n'⁻¹ * n) := by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ d2, Matrix.one_mul]
  generalize n'⁻¹ * n = D at u1 u2 e2
  have off : ∀ i j, i ≠ j → D i j = 0 := fun i j hij => by
    rcases lt_or_gt_of_ne hij with h | h
    · exact u2 h
    · exact u1 h
  have ent : ∀ i j, n i j = n' i j * D j j := fun i j => by
    rw [e2, Matrix.mul_apply, Finset.sum_eq_single j (fun k _ hk => by rw [off k j hk, mul_zero]) (by simp)]
  have hD : ∀ i, D i i = 1 := fun i => by have := ent i i; rw [hn1, hn1', one_mul] at this; exact this.symm
  have e3 : n = n' := by ext i j; rw [ent, hD, mul_one]
  refine ⟨e3, ?_⟩
  rw [e3] at h
  calc b = n'⁻¹ * (n' * b) := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ d2, Matrix.one_mul]
    _ = b' := by rw [h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ d2, Matrix.one_mul]

theorem upper_lower_decomposition_diagonal_conj (lam : Fin N → E) (hl : ∀ i, lam i ≠ 0) (n n' b b' : Matrix (Fin N) (Fin N) E) (hn : ∀ i j, j < i → n i j = 0)
    (hn1 : ∀ i, n i i = 1) (hn' : ∀ i j, j < i → n' i j = 0) (hn1' : ∀ i, n' i i = 1) (hb : ∀ i j, i < j → b i j = 0)
    (hb' : ∀ i j, i < j → b' i j = 0) (hb0 : ∀ i, b i i ≠ 0)
    (h : Matrix.diagonal lam * (n * b) = n' * b' * Matrix.diagonal lam) :
    (∀ i j, lam i * n i j = n' i j * lam j) ∧ ∀ i, b i i = b' i i := by
  have k : (Matrix.of fun i j => lam i * n i j * (lam j)⁻¹) * Matrix.diagonal lam = Matrix.diagonal lam * n := by
    ext i j; simp [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_assoc, hl]
  obtain ⟨e1, e2⟩ := upper_lower_decomposition_unique (Matrix.of fun i j => lam i * n i j * (lam j)⁻¹) n' (Matrix.diagonal lam * b) (b' * Matrix.diagonal lam)
    (fun i j hij => by simp [hn i j hij]) (fun i => by simp [hn1, hl]) hn' hn1'
    (fun i j hij => by simp [Matrix.diagonal_mul, hb i j hij]) (fun i j hij => by simp [Matrix.mul_diagonal, hb' i j hij])
    (fun i => by simp [Matrix.diagonal_mul, hl, hb0]) (by rw [← Matrix.mul_assoc, k, Matrix.mul_assoc, h, Matrix.mul_assoc])
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · rw [← e1]; simp [mul_assoc, hl]
  · have := congrFun (congrFun e2 i) i
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm] at this
    exact mul_right_cancel₀ (hl i) this

theorem unitUniq {O : Type} [CommRing O] [Algebra O E] (hi : Function.Injective (algebraMap O E)) (y : O) (hy : ¬ IsUnit y)
    (h0 : algebraMap O E y ≠ 0) (k k' : ℤ) (u u' : Oˣ)
    (h : algebraMap O E y ^ k * algebraMap O E u = algebraMap O E y ^ k' * algebraMap O E u') : u = u' := by
  wlog hk : k ≤ k' generalizing k k' u u'
  · exact (this k' k u' u h.symm (by omega)).symm
  obtain ⟨d, rfl⟩ := Int.le.dest hk
  rw [zpow_add₀ h0, mul_assoc, zpow_natCast] at h
  have h1 := mul_left_cancel₀ (zpow_ne_zero k h0) h
  rw [← map_pow, ← map_mul] at h1
  have h2 := hi h1
  cases d with
  | zero => exact Units.ext (by simpa using h2)
  | succ d =>
    exfalso; apply hy
    have : IsUnit (y ^ (d + 1) * u') := h2 ▸ u.isUnit
    rw [pow_succ', mul_assoc] at this
    exact isUnit_of_mul_isUnit_left this

theorem uni_low {S : Type} [CommRing S] (f : S →+* E) (y : {x : Fin N × Fin N // x.1 < x.2} → S) (i j : Fin N) (h : j < i) :
    (upperUnipotentMatrix y).map f i j = 0 := by
  simp [upperUnipotentMatrix, not_lt.2 h.le, h.ne']
theorem uni_one {S : Type} [CommRing S] (f : S →+* E) (y : {x : Fin N × Fin N // x.1 < x.2} → S) (i : Fin N) :
    (upperUnipotentMatrix y).map f i i = 1 := by
  simp [upperUnipotentMatrix]
theorem uni_up {S : Type} [CommRing S] (f : S →+* E) (y : {x : Fin N × Fin N // x.1 < x.2} → S) (x) :
    (upperUnipotentMatrix y).map f x.1.1 x.1.2 = f (y x) := by
  simp [upperUnipotentMatrix, x.2]
end ul

def mono {J S : Type} [CommRing S] (y : J → S) (l : J →₀ ℕ) : S := l.prod fun x k => y x ^ k
theorem mono_mul {J S : Type} [CommRing S] (y z : J → S) (l : J →₀ ℕ) : mono (fun x => y x * z x) l = mono y l * mono z l := by
  unfold mono; rw [← Finsupp.prod_mul]; simp only [mul_pow]

section sc
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E} {N : ℕ}
theorem decRel (hi : Function.Injective (algebraMap O E)) (δ δ' : L.G N) (lam : L.Emb → Fin N → E) (hl : ∀ e i, lam e i ≠ 0)
    (hδ : ∀ e a b, L.τ e ((δ' (L.pl e)).val a b) * lam e b = lam e a * L.τ e ((δ (L.pl e)).val a b))
    (y z y' z' : L.Var N → O) (u u' : L.Emb → Fin N → Oˣ)
    (hy : ∀ x, algebraMap O E (z x) * lam x.1 x.2.1.2 = lam x.1 x.2.1.1 * algebraMap O E (y x))
    (h : LocalDataAtPrime.Dec δ y y' u) (h' : LocalDataAtPrime.Dec δ' z z' u') :
    u = u' ∧ ∀ x, algebraMap O E (z' x) * lam x.1 x.2.1.2 = lam x.1 x.2.1.1 * algebraMap O E (y' x) := by
  have key : ∀ e, (∀ i, u e i = u' e i) ∧ ∀ x, algebraMap O E (z' (e, x)) * lam e x.1.2 = lam e x.1.1 * algebraMap O E (y' (e, x)) := by
    intro e
    obtain ⟨b, k, hb, hd, he⟩ := h e
    obtain ⟨b', k', hb', hd', he'⟩ := h' e
    obtain ⟨w, hw⟩ := L.τint e _ (L.mem (L.pl e)).1
    have hw0 : algebraMap O E w ≠ 0 := by rw [hw]; exact (map_ne_zero _).2 (L.ϖ _).ne_zero
    have hu0 : ∀ v : Oˣ, algebraMap O E v ≠ 0 := fun v => (v.isUnit.map _).ne_zero
    have c1 : (δ' (L.pl e)).val.map (L.τ e) * Matrix.diagonal (lam e) = Matrix.diagonal (lam e) * (δ (L.pl e)).val.map (L.τ e) := by
      ext a b; simp [Matrix.mul_diagonal, Matrix.diagonal_mul, hδ]
    have c2 : (upperUnipotentMatrix fun x => z (e, x)).map (algebraMap O E) * Matrix.diagonal (lam e) =
        Matrix.diagonal (lam e) * (upperUnipotentMatrix fun x => y (e, x)).map (algebraMap O E) := by
      ext a b
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      rcases lt_trichotomy a b with hab | rfl | hab
      · have e1 := uni_up (algebraMap O E) (fun x => z (e, x)) ⟨(a, b), hab⟩
        have e2 := uni_up (algebraMap O E) (fun x => y (e, x)) ⟨(a, b), hab⟩
        exact (congrArg (· * lam e b) e1).trans ((hy (e, ⟨(a, b), hab⟩)).trans (congrArg (lam e a * ·) e2.symm))
      · rw [uni_one, uni_one, mul_comm]
      · rw [uni_low _ _ _ _ hab, uni_low _ _ _ _ hab, zero_mul, mul_zero]
    obtain ⟨r1, r2⟩ := upper_lower_decomposition_diagonal_conj (lam e) (hl e) _ _ b b' (uni_low (algebraMap O E) fun x => y' (e, x)) (uni_one _ _)
      (uni_low (algebraMap O E) fun x => z' (e, x)) (uni_one _ _) hb hb'
      (fun i => by rw [hd, ← hw]; exact mul_ne_zero (zpow_ne_zero _ hw0) (hu0 _))
      (by rw [← he, ← he', ← Matrix.mul_assoc, ← c1, Matrix.mul_assoc, Matrix.mul_assoc, c2])
    refine ⟨fun i => unitUniq hi w (L.τϖ e w hw) hw0 (k i) (k' i) _ _ ?_, fun x => ?_⟩
    · rw [hw, ← hd, ← hd', r2]
    · have := r1 x.1.1 x.1.2
      rw [uni_up, uni_up] at this
      exact this.symm
  exact ⟨funext fun e => funext (key e).1, fun x => (key x.1).2 x.2⟩

def IdAt (p : ℕ) {O : Type} [CommRing O] (ϖ : O) : Prop := ∀ (J : Type) [Fintype J] (c : (J →₀ ℕ) → PowerSeries O),
  (∀ R : ℕ, {l | ¬ PowerSeries.C ϖ ^ R ∣ c l}.Finite) →
  (∀ (y : J → O) (ev : PowerSeries O →ₐ[O] O) (r : ℕ), ev PowerSeries.X = p * r → ∀ R : ℕ, ∃ S₀ : Finset (J →₀ ℕ), ∀ S ⊇ S₀,
    ϖ ^ R ∣ ∑ l ∈ S, ev (c l) * l.prod fun x k => y x ^ k) → ∀ l, c l = 0

theorem scale (hi : Function.Injective (algebraMap O E)) {Δ : Submonoid (L.G N)} {ϖ : O} {C : ℕ} {β η : L.Emb → Fin N → ℤ}
    {𝔞 : MonoidActionMatrices (PowerSeries O) Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C} (hP : LocalDataAtPrime.Pts β η 𝔞) (hI : IdAt p ϖ)
    (δ δ' : Δ) (lam : L.Emb → Fin N → E) (hl : ∀ e i, lam e i ≠ 0)
    (hδ : ∀ e a b, L.τ e (((δ' : L.G N) (L.pl e)).val a b) * lam e b = lam e a * L.τ e (((δ : L.G N) (L.pl e)).val a b))
    (μ ν : L.Var N → O) (hμ : ∀ x, algebraMap O E (ν x) * lam x.1 x.2.1.2 = lam x.1 x.2.1.1 * algebraMap O E (μ x)) (j l : L.MonomialExponent N) :
    PowerSeries.C (mono μ j * mono ν l) * 𝔞.a δ' j l = PowerSeries.C (mono ν j * mono μ l) * 𝔞.a δ j l := by
  refine sub_eq_zero.1 (hI (L.Var N) (fun l => PowerSeries.C (mono μ j * mono ν l) * 𝔞.a δ' j l -
    PowerSeries.C (mono ν j * mono μ l) * 𝔞.a δ j l) (fun R => ?_) (fun x ev r hr R => ?_) l)
  · refine (𝔞.fin (LocalDataAtPrime.deg j + C * R)).subset fun l hl => ?_
    by_contra hc
    have hc' : LocalDataAtPrime.deg j + C * R ≤ LocalDataAtPrime.deg l + (C - 1) := by
      simp only [Set.mem_setOf_eq] at hc; omega
    exact hl (dvd_sub ((𝔞.bnd δ' j l R hc').mul_left _) ((𝔞.bnd δ j l R hc').mul_left _))
  · refine ⟨(𝔞.fin (LocalDataAtPrime.deg j + C * R)).toFinset, fun S hS => ?_⟩
    have hS' : ∀ l, LocalDataAtPrime.deg l ≤ LocalDataAtPrime.deg j + C * R → l ∈ S := fun l hl => hS (by simpa using hl)
    obtain ⟨y', u, d1, f1⟩ := hP δ (fun v => μ v * x v)
    obtain ⟨z', u', d2, f2⟩ := hP δ' (fun v => ν v * x v)
    obtain ⟨rfl, hz⟩ := decRel hi _ _ lam hl hδ _ _ _ _ _ _
      (fun v => by rw [map_mul, map_mul, mul_right_comm, hμ, mul_assoc]) d1 d2
    have g1 := f1 ev r hr j R S hS'
    have g2 := f2 ev r hr j R S hS'
    have hz' : (fun v => μ v * z' v) = fun v => ν v * y' v := funext fun v => hi (by
      apply mul_left_cancel₀ (hl v.1 v.2.1.1)
      rw [map_mul, map_mul, ← mul_assoc, ← hμ, mul_left_comm _ (algebraMap O E (ν v)), ← hz]; ring)
    have hm : mono μ j * mono z' j = mono ν j * mono y' j := by rw [← mono_mul, ← mono_mul, hz']
    have evC : ∀ a : O, ev (PowerSeries.C a) = a := fun a => ev.commutes a
    generalize ((∏ e, ∏ i, u e i ^ (β e i + p * r * η e i) : Oˣ) : O) = κ at g1 g2
    change ϖ ^ R ∣ ∑ l ∈ S, ev (𝔞.a δ j l) * mono _ l - κ * mono y' j at g1
    change ϖ ^ R ∣ ∑ l ∈ S, ev (𝔞.a δ' j l) * mono _ l - κ * mono z' j at g2
    convert dvd_sub (g2.mul_left (mono μ j)) (g1.mul_left (mono ν j)) using 1
    rw [mul_sub, mul_sub, mul_left_comm _ κ, mul_left_comm _ κ, hm, sub_sub_sub_cancel_right, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    change _ * mono x l = _
    rw [map_sub, map_mul ev, map_mul ev, evC, evC, mono_mul, mono_mul]; ring
end sc
end UpperLowerDecomposition
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace WeightRelationMultiplicative
open BruhatCellStatements UpperLowerDecomposition
theorem haus {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} (h : ¬ IsUnit ϖ) (x : PowerSeries O)
    (hx : ∀ n : ℕ, PowerSeries.C ϖ ^ n ∣ x) : x = 0 := by
  ext k
  by_contra hc
  obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit h hc
  obtain ⟨y, rfl⟩ := hx (n + 1)
  apply hn
  rw [← map_pow, PowerSeries.coeff_C_mul]
  exact dvd_mul_right _ _

theorem mono_ite {J S : Type} [CommRing S] (q : S) (P : J → Prop) [DecidablePred P] (l : J →₀ ℕ) :
    mono (fun x => if P x then q else 1) l = q ^ ∑ x ∈ l.support, if P x then l x else 0 := by
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun x _ => ?_
  by_cases h : P x <;> simp [h]

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E} {m : ℕ}
  (c : Cx L m)
theorem wt_sum (T : Finset L.Emb) (l : L.MonomialExponent (2 * m)) : ∑ e ∈ T, weightAux L m c l e =
    ((∑ x ∈ l.support, if (x.1 ∈ T ∧ x.2.1.1 ∉ (c (L.pl x.1)).1 ∧ x.2.1.2 ∈ (c (L.pl x.1)).1) then l x else 0 : ℕ) : ℤ) -
    ((∑ x ∈ l.support, if (x.1 ∈ T ∧ x.2.1.1 ∈ (c (L.pl x.1)).1 ∧ x.2.1.2 ∉ (c (L.pl x.1)).1) then l x else 0 : ℕ) : ℤ) := by
  unfold weightAux Finsupp.sum
  rw [Finset.sum_comm]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq]
  unfold sgn
  by_cases h0 : x.1 ∈ T <;> by_cases h1 : x.2.1.1 ∈ (c (L.pl x.1)).1 <;> by_cases h2 : x.2.1.2 ∈ (c (L.pl x.1)).1 <;> simp [h0, h1, h2]

theorem wt_sz (j : L.MonomialExponent (2 * m)) : ∑ e, |weightAux L m c j e| ≤ LocalDataAtPrime.deg j := by
  unfold weightAux LocalDataAtPrime.deg Finsupp.sum
  refine (Finset.sum_le_sum fun e _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_comm]
  push_cast
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.sum_eq_single x.1 (fun e _ he => by simp [Ne.symm he]) (by simp), if_pos rfl, abs_mul, Nat.abs_cast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h : x.2.1.1.val < x.2.1.2.val := x.2.2
  have h1 : (1 : ℤ) ≤ ((x.2.1.2.val - x.2.1.1.val : ℕ) : ℤ) := by omega
  refine le_trans ?_ h1
  unfold sgn
  split_ifs <;> simp

def Bdg (g : L.G (2 * m)) : Prop := ∀ v a b, ¬ (a ∈ (c v).1 ↔ b ∈ (c v).1) → (g v).val a b = 0
def Unp (g : L.G (2 * m)) : Prop := ∀ v a b, ¬ (a ∈ (c v).1 ∧ b ∉ (c v).1) → (g v).val a b = (1 : Matrix _ _ (L.K v)) a b
def IsScaledUnipotent {N : ℕ} (u : L.G N) (q : ℤ) (g : L.G N) : Prop := ∀ v, (g v).val = 1 + (q : L.K v) • ((u v).val - 1)
variable {c}
theorem unipotent_sub_one_mul_self {u : L.G (2 * m)} (h : Unp c u) (v) : ((u v).val - 1) * ((u v).val - 1) = 0 := by
  ext a b
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k ∈ (c v).1
  · rw [Matrix.sub_apply, h v a k (fun h => h.2 hk), sub_self, zero_mul]
  · rw [Matrix.sub_apply _ _ k b, h v k b (fun h => hk h.1), sub_self, mul_zero]
theorem isScaledUnipotent_mul {u g g' : L.G (2 * m)} (h : Unp c u) {a b : ℤ} (h1 : IsScaledUnipotent u a g) (h2 : IsScaledUnipotent u b g') : IsScaledUnipotent u (a + b) (g * g') := fun v => by
  rw [Pi.mul_apply, Units.val_mul, h1 v, h2 v, add_mul, mul_add, mul_add, smul_mul_smul_comm, unipotent_sub_one_mul_self h v]
  simp [add_smul]; abel
theorem isScaledUnipotent_one (u : L.G (2 * m)) : IsScaledUnipotent u 1 u := fun v => by simp
theorem isScaledUnipotent_inv {u : L.G (2 * m)} (h : Unp c u) : IsScaledUnipotent u (-1) u⁻¹ := fun v => by
  have e : (1 + ((-1 : ℤ) : L.K v) • ((u v).val - 1)) * (u v).val = 1 := by
    have := unipotent_sub_one_mul_self h v
    generalize (u v).val = M at this
    have e2 : (1 + ((-1 : ℤ) : L.K v) • (M - 1)) * M = 1 - (M - 1) * (M - 1) := by simp [mul_sub, sub_mul, add_mul]; abel
    rw [e2, this, sub_zero]
  exact Units.inv_eq_of_mul_eq_one_left e
theorem isScaledUnipotent_pow {u : L.G (2 * m)} (h : Unp c u) (n : ℕ) : IsScaledUnipotent u n (u ^ n) := by
  induction n with
  | zero => intro v; simp
  | succ n ih => rw [pow_succ, Nat.cast_succ]; exact isScaledUnipotent_mul h ih (isScaledUnipotent_one u)
end

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E] [Algebra O E]
  [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E} {m : ℕ} {c : Cx L m} {Δ : Submonoid (L.G (2 * m))} {ϖ : O} {C : ℕ} {β η : L.Emb → Fin (2 * m) → ℤ}
  {𝔞 : MonoidActionMatrices (PowerSeries O) Δ (L.MonomialExponent (2 * m)) (PowerSeries.C ϖ) LocalDataAtPrime.deg C}
structure Hyp (β η : L.Emb → Fin (2 * m) → ℤ) (𝔞 : MonoidActionMatrices (PowerSeries O) Δ (L.MonomialExponent (2 * m)) (PowerSeries.C ϖ) LocalDataAtPrime.deg C) : Prop where
  inj : Function.Injective (algebraMap O E)
  pts : LocalDataAtPrime.Pts β η 𝔞
  idt : IdAt p ϖ
  uniformizer_not_isUnit₂ : ¬ IsUnit ϖ
  dvp : ϖ ∣ (p : O)

theorem Hyp.ne (H : Hyp β η 𝔞) {q : ℤ} (hq : q ≠ 0) : (q : O) ≠ 0 := fun h => by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ_[p] E).injective
  have h1 := congrArg (algebraMap O E) h
  rw [map_intCast, map_zero] at h1
  exact hq (Int.cast_eq_zero.1 h1)

theorem scaleW (H : Hyp β η 𝔞) (δ δ' : Δ) (T : Finset L.Emb) (q : ℤ) (hq : q ≠ 0)
    (hδ : ∀ e a b, L.τ e (((δ' : L.G _) (L.pl e)).val a b) * (if e ∈ T ∧ b ∈ (c (L.pl e)).1 then (q : E) else 1) =
      (if e ∈ T ∧ a ∈ (c (L.pl e)).1 then (q : E) else 1) * L.τ e (((δ : L.G _) (L.pl e)).val a b)) (j l : L.MonomialExponent (2 * m)) :
    ∃ A B : ℕ, (A : ℤ) - B = ∑ e ∈ T, weightAux L m c j e - ∑ e ∈ T, weightAux L m c l e ∧
      PowerSeries.C (q : O) ^ A * 𝔞.a δ' j l = PowerSeries.C (q : O) ^ B * 𝔞.a δ j l := by
  have hq' : (q : E) ≠ 0 := by
    rw [← map_intCast (algebraMap O E)]; exact (map_ne_zero_iff _ H.inj).2 (H.ne hq)
  have k := scale H.inj H.pts H.idt δ δ' (fun e a => if e ∈ T ∧ a ∈ (c (L.pl e)).1 then (q : E) else 1)
    (fun e a => by split_ifs; exacts [hq', one_ne_zero]) hδ
    (fun x => if (x.1 ∈ T ∧ x.2.1.1 ∉ (c (L.pl x.1)).1 ∧ x.2.1.2 ∈ (c (L.pl x.1)).1) then (q : O) else 1)
    (fun x => if (x.1 ∈ T ∧ x.2.1.1 ∈ (c (L.pl x.1)).1 ∧ x.2.1.2 ∉ (c (L.pl x.1)).1) then (q : O) else 1)
    (fun x => by
      by_cases h0 : x.1 ∈ T <;> by_cases h1 : x.2.1.1 ∈ (c (L.pl x.1)).1 <;> by_cases h2 : x.2.1.2 ∈ (c (L.pl x.1)).1 <;>
        simp [h0, h1, h2]) j l
  have m1 := fun l => mono_ite (q : O) (fun x : L.Var (2 * m) => x.1 ∈ T ∧ x.2.1.1 ∉ (c (L.pl x.1)).1 ∧ x.2.1.2 ∈ (c (L.pl x.1)).1) l
  have m2 := fun l => mono_ite (q : O) (fun x : L.Var (2 * m) => x.1 ∈ T ∧ x.2.1.1 ∈ (c (L.pl x.1)).1 ∧ x.2.1.2 ∉ (c (L.pl x.1)).1) l
  rw [m1 j, m1 l, m2 j, m2 l, ← pow_add, ← pow_add, map_pow, map_pow] at k
  refine ⟨_, _, ?_, k⟩
  rw [wt_sum, wt_sum, Nat.cast_add, Nat.cast_add]
  ring

theorem weight_eq_of_blockDiagonal (H : Hyp β η 𝔞) (δ : Δ) (h : Bdg c δ) (j l : L.MonomialExponent (2 * m)) (hne : 𝔞.a δ j l ≠ 0) : weightAux L m c j = weightAux L m c l := by
  funext e
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  obtain ⟨A, B, hAB, k⟩ := scaleW (c := c) H δ δ {e} p hp (fun e' a b => by
    by_cases hab : a ∈ (c (L.pl e')).1 ↔ b ∈ (c (L.pl e')).1
    · simp only [hab]; exact mul_comm _ _
    · rw [h _ a b hab]; simp) j l
  have k1 := mul_right_cancel₀ hne k
  rw [← map_pow, ← map_pow] at k1
  have k2 := pow_injective_of_not_isUnit (q := ((p : ℤ) : O))
    (fun hu => H.uniformizer_not_isUnit₂ (isUnit_of_dvd_unit H.dvp (by simpa using hu))) (H.ne hp) (PowerSeries.C_injective k1)
  simp only [Finset.sum_singleton] at hAB
  omega

theorem scaledUnipotent_coeff_scaling (H : Hyp β η 𝔞) (u g : Δ) (h : Unp c u) (q : ℤ) (hq : q ≠ 0) (hg : IsScaledUnipotent u.1 q g.1) (j l : L.MonomialExponent (2 * m)) :
    ∃ A B : ℕ, (A : ℤ) - B = ∑ e, weightAux L m c j e - ∑ e, weightAux L m c l e ∧
      PowerSeries.C (q : O) ^ A * 𝔞.a g j l = PowerSeries.C (q : O) ^ B * 𝔞.a u j l :=
  scaleW H u g Finset.univ q hq (fun e a b => by
    rw [hg, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply]
    by_cases hab : a ∈ (c (L.pl e)).1 ∧ b ∉ (c (L.pl e)).1
    · have : a ≠ b := fun h => hab.2 (h ▸ hab.1)
      simp [hab.1, hab.2, Matrix.one_apply_ne this]
    · rw [h _ a b hab]
      by_cases h2 : a = b
      · subst h2; simp
      · simp [Matrix.one_apply_ne h2]) j l

theorem unipotent_coeff_eq_zero_of_weight_lt (H : Hyp β η 𝔞) (u : Δ) (h : Unp c u) (j l : L.MonomialExponent (2 * m)) (hlt : ∑ e, weightAux L m c l e < ∑ e, weightAux L m c j e) :
    𝔞.a u j l = 0 := by
  refine haus H.uniformizer_not_isUnit₂ _ fun n => ?_
  have hp : ((p ^ n : ℕ) : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero n (Fact.out : p.Prime).ne_zero
  obtain ⟨A, B, hAB, k⟩ := scaledUnipotent_coeff_scaling H u (u ^ (p ^ n)) h _ hp (isScaledUnipotent_pow h _) j l
  obtain ⟨d, rfl⟩ : ∃ d, A = B + (d + 1) := ⟨A - B - 1, by omega⟩
  rw [pow_add, mul_assoc] at k
  have k1 := mul_left_cancel₀ (pow_ne_zero B ((map_ne_zero_iff _ PowerSeries.C_injective).2 (H.ne hp))) k
  rw [← k1, pow_succ', mul_assoc]
  refine Dvd.dvd.mul_right ?_ _
  rw [← map_pow]
  refine map_dvd _ ?_
  push_cast
  exact pow_dvd_pow_of_dvd H.dvp n

theorem scaledUnipotent_coeff_eq_of_weight_le (H : Hyp β η 𝔞) (u g : Δ) (h : Unp c u) (q : ℤ) (hq : q ≠ 0) (hg : IsScaledUnipotent u.1 q g.1) (j l : L.MonomialExponent (2 * m))
    (hle : ∑ e, weightAux L m c l e ≤ ∑ e, weightAux L m c j e) : 𝔞.a g j l = 𝔞.a u j l := by
  obtain ⟨A, B, hAB, k⟩ := scaledUnipotent_coeff_scaling H u g h q hq hg j l
  have h0 := (map_ne_zero_iff _ PowerSeries.C_injective).2 (H.ne hq)
  rcases hle.eq_or_lt with he | hlt
  · obtain rfl : A = B := by omega
    exact mul_left_cancel₀ (pow_ne_zero _ h0) k
  · rw [unipotent_coeff_eq_zero_of_weight_lt H u h j l hlt] at k ⊢
    rw [mul_zero] at k
    exact (mul_eq_zero.1 k).resolve_left (pow_ne_zero _ h0)

theorem unipotent_entry_eq_entry_one_of_weight_eq (H : Hyp β η 𝔞) (u : Δ) (h : Unp c u) (hi : (u : L.G _)⁻¹ ∈ Δ) (j l : L.MonomialExponent (2 * m))
    (he : ∑ e, weightAux L m c j e = ∑ e, weightAux L m c l e) : 𝔞.a u j l = 𝔞.a 1 j l := by
  rw [← scaledUnipotent_coeff_eq_of_weight_le H u (u * u) h (1 + 1) (by norm_num) (isScaledUnipotent_mul h (isScaledUnipotent_one _) (isScaledUnipotent_one _)) j l he.ge]
  refine sub_eq_zero.1 (haus H.uniformizer_not_isUnit₂ _ fun r => ?_)
  have e1 : u * ⟨_, hi⟩ = 1 := Subtype.ext (mul_inv_cancel _)
  have hS : ∀ i : L.MonomialExponent (2 * m), LocalDataAtPrime.deg i ≤ LocalDataAtPrime.deg j + C * r → i ∈ (𝔞.fin (LocalDataAtPrime.deg j + C * r)).toFinset := fun i hi => by simpa using hi
  have k1 := 𝔞.mul u u j l r _ hS
  have k2 := 𝔞.mul u ⟨_, hi⟩ j l r _ hS
  rw [e1] at k2
  convert dvd_sub k1 k2 using 1
  rw [Finset.sum_congr rfl (g := fun i => 𝔞.a u j i * 𝔞.a ⟨_, hi⟩ i l) fun i _ => ?_, sub_sub_sub_cancel_right]
  rcases le_or_gt (∑ e, weightAux L m c l e) (∑ e, weightAux L m c i e) with h1 | h1
  · rw [scaledUnipotent_coeff_eq_of_weight_le H u ⟨_, hi⟩ h (-1) (by norm_num) (isScaledUnipotent_inv h) i l h1]
  · rw [unipotent_coeff_eq_zero_of_weight_lt H u h j i (he ▸ h1), zero_mul, zero_mul]

variable (c 𝔞) in
def Rls (δ : Δ) : Prop := ∀ j l, 𝔞.a δ j l ≠ 0 → ∑ e, weightAux L m c j e < ∑ e, weightAux L m c l e ∨ weightAux L m c j = weightAux L m c l
theorem weightRelation_of_blockDiagonal (H : Hyp β η 𝔞) (δ : Δ) (h : Bdg c δ) : Rls c 𝔞 δ := fun j l hne => Or.inr (weight_eq_of_blockDiagonal H δ h j l hne)
theorem weightRelation_of_unipotent (H : Hyp β η 𝔞) (u : Δ) (h : Unp c u) (hi : (u : L.G _)⁻¹ ∈ Δ) : Rls c 𝔞 u := fun j l hne => by
  rcases lt_trichotomy (∑ e, weightAux L m c j e) (∑ e, weightAux L m c l e) with h1 | h1 | h1
  · exact Or.inl h1
  · rw [unipotent_entry_eq_entry_one_of_weight_eq H u h hi j l h1, 𝔞.one] at hne
    by_cases h2 : j = l
    · rw [h2]; exact Or.inr rfl
    · exact absurd (if_neg h2) hne
  · exact absurd (unipotent_coeff_eq_zero_of_weight_lt H u h j l h1) hne
theorem weightRelation_mul (H : Hyp β η 𝔞) {δ δ' : Δ} (h : Rls c 𝔞 δ) (h' : Rls c 𝔞 δ') : Rls c 𝔞 (δ * δ') := fun j l hne => by
  by_contra hc
  refine hne (haus H.uniformizer_not_isUnit₂ _ fun r => ?_)
  have k := 𝔞.mul δ δ' j l r (𝔞.fin (LocalDataAtPrime.deg j + C * r)).toFinset fun i hi => by simpa using hi
  rwa [Finset.sum_eq_zero fun i _ => ?_, sub_zero] at k
  by_contra h0
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
  rcases h j i h1 with a | a <;> rcases h' i l h2 with b | b
  · exact hc (Or.inl (a.trans b))
  · exact hc (Or.inl (b ▸ a))
  · exact hc (Or.inl (a ▸ b))
  · exact hc (Or.inr (a.trans b))
end
end WeightRelationMultiplicative
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace LeviBlockDecomposition
open BruhatCellStatements UpperLowerDecomposition WeightRelationMultiplicative
section mat
variable {K : Type} [Field K] {n : ℕ} (I : Finset (Fin n))
def Zpt (M : Matrix (Fin n) (Fin n) K) : Prop := ∀ a b, a ∉ I → b ∈ I → M a b = 0
def blockDiagonalPart (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K := Matrix.of fun a b => if (a ∈ I ↔ b ∈ I) then M a b else 0
variable {I}
theorem zeroPattern_iff_blockTriangular (M : Matrix (Fin n) (Fin n) K) : Zpt I M ↔ M.BlockTriangular (fun a => if a ∈ I then 0 else 1 : Fin n → ℕ) := by
  constructor
  · intro h a b hab
    by_cases ha : a ∈ I <;> by_cases hb : b ∈ I <;> simp [ha, hb] at hab
    exact h a b ha hb
  · intro h a b ha hb
    exact h (by simp [ha, hb])
theorem zeroPattern_mul {M M' : Matrix (Fin n) (Fin n) K} (h : Zpt I M) (h' : Zpt I M') : Zpt I (M * M') :=
  (zeroPattern_iff_blockTriangular _).2 (((zeroPattern_iff_blockTriangular _).1 h).mul ((zeroPattern_iff_blockTriangular _).1 h'))
theorem zeroPattern_inv {g : GL (Fin n) K} (h : Zpt I g.val) : Zpt I (g⁻¹).val := by
  rw [Matrix.coe_units_inv]
  let := g.invertible
  exact (zeroPattern_iff_blockTriangular _).2 (Matrix.blockTriangular_inv_of_blockTriangular ((zeroPattern_iff_blockTriangular _).1 h))
theorem blockDiagonalPart_mul {M M' : Matrix (Fin n) (Fin n) K} (h : Zpt I M) (h' : Zpt I M') : blockDiagonalPart I (M * M') = blockDiagonalPart I M * blockDiagonalPart I M' := by
  ext a b
  simp only [blockDiagonalPart, Matrix.of_apply, Matrix.mul_apply]
  split_ifs with hab
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases ha : a ∈ I <;> by_cases hk : k ∈ I <;> by_cases hb : b ∈ I <;> simp [ha, hb] at hab <;> simp [ha, hb, hk]
    · exact Or.inr (h' k b hk hb)
    · exact Or.inl (h a k ha hk)
  · refine (Finset.sum_eq_zero fun k _ => ?_).symm
    by_cases ha : a ∈ I <;> by_cases hk : k ∈ I <;> by_cases hb : b ∈ I <;> simp [ha, hb] at hab <;> simp [ha, hb, hk]
theorem blockDiagPart_one : blockDiagonalPart I (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  ext a b
  simp only [blockDiagonalPart, Matrix.of_apply]
  split_ifs with hab
  · rfl
  · exact (Matrix.one_apply_ne fun h : a = b => hab (h ▸ Iff.rfl)).symm
theorem blockDiagPart_blockDiagPart (M : Matrix (Fin n) (Fin n) K) : blockDiagonalPart I (blockDiagonalPart I M) = blockDiagonalPart I M := by
  ext a b
  simp only [blockDiagonalPart, Matrix.of_apply]
  split_ifs <;> rfl
theorem zeroPattern_blockDiagPart (M : Matrix (Fin n) (Fin n) K) : Zpt I (blockDiagonalPart I M) := fun a b ha hb => by simp [blockDiagonalPart, ha, hb]
def lev (g : GL (Fin n) K) (h : Zpt I g.val) : GL (Fin n) K :=
  ⟨blockDiagonalPart I g.val, blockDiagonalPart I (g⁻¹).val, by rw [← blockDiagonalPart_mul h (zeroPattern_inv h), Units.mul_inv, blockDiagPart_one],
    by rw [← blockDiagonalPart_mul (zeroPattern_inv h) h, Units.inv_mul, blockDiagPart_one]⟩
theorem permMatrix_conj_apply (τ : Fin n ≃ Fin n) (g : GL (Fin n) K) (a b : Fin n) : ((pm τ)⁻¹ * g * pm τ : GL (Fin n) K).val a b = g.val (τ a) (τ b) := by
  show (τ.toPEquiv.toMatrix * g.val * τ.symm.toPEquiv.toMatrix : Matrix _ _ K) a b = _
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  simp
end mat

theorem posB_ex (m : ℕ) (x : Fin (2 * m)) : ∃ b i, x = posB m b i := by
  by_cases h : x.val < m
  · exact ⟨false, ⟨x, h⟩, Fin.ext (by simp [posB])⟩
  · exact ⟨true, ⟨x - m, by omega⟩, Fin.ext (by simp [posB]; omega)⟩
theorem perm_fst (m : ℕ) (I : Sub m) (i : Fin m) : perm m I (posB m false i) ∈ I.1 := by
  have e : finSumFinEquiv.symm (finCongr (two_mul m) (posB m false i)) = Sum.inl i := by
    rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp [posB])
  unfold perm
  simp only [Equiv.trans_apply, e, Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
  exact Subtype.property _
theorem perm_snd (m : ℕ) (I : Sub m) (i : Fin m) : perm m I (posB m true i) ∉ I.1 := by
  have e : finSumFinEquiv.symm (finCongr (two_mul m) (posB m true i)) = Sum.inr i := by
    rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp [posB, add_comm])
  unfold perm
  simp only [Equiv.trans_apply, e, Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr]
  exact Subtype.property (p := fun x => ¬ x ∈ I.1) _
theorem perm_ex (m : ℕ) (I : Sub m) (a : Fin (2 * m)) : ∃ i, (perm m I).symm a = posB m (decide (a ∉ I.1)) i := by
  obtain ⟨b, i, h⟩ := posB_ex m ((perm m I).symm a)
  refine ⟨i, ?_⟩
  have e := (Equiv.symm_apply_eq _).1 h
  cases b
  · rw [h, decide_eq_false (not_not.2 (e ▸ perm_fst m I i))]
  · rw [h, decide_eq_true (e ▸ perm_snd m I i)]

section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E} {m : ℕ}
  (c : Cx L m)
def ConjugateParabolic : Subgroup (L.G (2 * m)) where
  carrier := {g | ∀ v, Zpt (c v).1 (g v).val}
  mul_mem' ha hb v := zeroPattern_mul (ha v) (hb v)
  one_mem' v := by have := zeroPattern_blockDiagPart (I := (c v).1) (1 : Matrix _ _ (L.K v)); rwa [blockDiagPart_one] at this
  inv_mem' ha v := zeroPattern_inv (ha v)
theorem conj_val (g : L.G (2 * m)) (v a b) :
    (MulAut.conj (wm L m c)⁻¹ g v).val a b = (g v).val ((perm m (c v)).symm a) ((perm m (c v)).symm b) := by
  rw [MulAut.conj_apply, inv_inv]; exact permMatrix_conj_apply _ _ a b
theorem cellConj_mem_conjugateParabolic (x : L.Par m) : cj L m c x ∈ ConjugateParabolic c := by
  have : L.Par m ≤ (ConjugateParabolic c).comap (MulAut.conj (wm L m c)⁻¹).toMonoidHom := (Subgroup.closure_le _).2 fun g hg v a b ha hb => by
    refine (conj_val c g v a b).trans ?_
    obtain ⟨i, hi⟩ := perm_ex m (c v) a
    obtain ⟨j, hj⟩ := perm_ex m (c v) b
    rw [hi, hj, decide_eq_true ha, decide_eq_false (not_not.2 hb)]
    exact hg v i j
  exact this x.2
variable {c}
theorem unipotent_of_blockDiagPart_eq_one {g : L.G (2 * m)} (h : g ∈ ConjugateParabolic c) (h1 : ∀ v, blockDiagonalPart (c v).1 (g v).val = 1) : Unp c g := fun v a b hab => by
  by_cases h2 : a ∈ (c v).1 ↔ b ∈ (c v).1
  · rw [← h1 v]; simp only [blockDiagonalPart, Matrix.of_apply, if_pos h2]
  · have : a ≠ b := fun e => h2 (e ▸ Iff.rfl)
    rw [Matrix.one_apply_ne this]
    exact h v a b (by tauto) (by tauto)
theorem unp_cj_of_pr_eq_one {pr : L.Par m →* L.dbl.G m} (hp : IsPr pr) (x : L.Par m) (hx : pr x = 1) : Unp c (cj L m c x) :=
  unipotent_of_blockDiagPart_eq_one (cellConj_mem_conjugateParabolic c x) fun v => by
    ext a b
    simp only [blockDiagonalPart, Matrix.of_apply]
    split_ifs with hab
    · refine (conj_val c x.1 v a b).trans ?_
      obtain ⟨i, hi⟩ := perm_ex m (c v) a
      obtain ⟨j, hj⟩ := perm_ex m (c v) b
      rw [show decide (b ∉ (c v).1) = decide (a ∉ (c v).1) by simp [hab]] at hj
      have k := hp x (v, decide (a ∉ (c v).1)) i j
      rw [hx] at k
      rw [hi, hj]
      refine k.symm.trans ?_
      show (1 : Matrix _ _ (L.K v)) i j = _
      have : i = j ↔ a = b := by
        rw [← (perm m (c v)).symm.injective.eq_iff, hi, hj]
        refine ⟨fun h => h ▸ rfl, fun h => ?_⟩
        unfold posB at h
        split_ifs at h <;> simp [Fin.ext_iff] at h <;> exact Fin.ext h
      simp only [Matrix.one_apply, this]
    · exact (Matrix.one_apply_ne fun h : a = b => hab (h ▸ Iff.rfl)).symm
theorem blockDiagonal_torus₂ (a : L.V → Fin (2 * m) → ℤ) : Bdg c (L.tor a) := fun v i j h =>
  Matrix.diagonal_apply_ne _ fun e => h (e ▸ Iff.rfl)
theorem mem_conjugateParabolic_of_blockDiagonal {g : L.G (2 * m)} (h : Bdg c g) : g ∈ ConjugateParabolic c := fun v a b ha hb => h v a b (by tauto)
theorem levi_dec (hIw : ∀ g, g ∈ L.SemilocalIwahoriSubgroup (2 * m) ↔ ∀ v i j, (g v).val i j ∈ L.Ov v ∧ (g v)⁻¹.val i j ∈ L.Ov v ∧
    (j < i → (g v).val i j * ((L.ϖ v)⁻¹ : (L.K v)ˣ) ∈ L.Ov v)) {k : L.G (2 * m)} (hk : k ∈ L.SemilocalIwahoriSubgroup (2 * m)) (hz : k ∈ ConjugateParabolic c) :
    ∃ k₀ ∈ L.SemilocalIwahoriSubgroup (2 * m), ∃ u ∈ L.SemilocalIwahoriSubgroup (2 * m), Bdg c k₀ ∧ Unp c u ∧ k = k₀ * u := by
  let k₀ : L.G (2 * m) := fun v => lev (k v) (hz v)
  have hb : Bdg c k₀ := fun v a b h => if_neg h
  have h0 : k₀ ∈ L.SemilocalIwahoriSubgroup (2 * m) := (hIw _).2 fun v i j => by
    obtain ⟨h1, h2, h3⟩ := (hIw _).1 hk v i j
    show blockDiagonalPart _ _ i j ∈ _ ∧ blockDiagonalPart _ _ i j ∈ _ ∧ (_ → blockDiagonalPart _ _ i j * _ ∈ _)
    simp only [blockDiagonalPart, Matrix.of_apply]
    split_ifs
    · exact ⟨h1, h2, h3⟩
    · exact ⟨zero_mem _, zero_mem _, fun _ => by rw [zero_mul]; exact zero_mem _⟩
  refine ⟨k₀, h0, k₀⁻¹ * k, mul_mem (inv_mem h0) hk, hb, unipotent_of_blockDiagPart_eq_one (mul_mem (inv_mem (mem_conjugateParabolic_of_blockDiagonal hb)) hz) fun v => ?_, by group⟩
  show blockDiagonalPart _ (blockDiagonalPart _ ((k v)⁻¹).val * (k v).val) = 1
  rw [blockDiagonalPart_mul (zeroPattern_blockDiagPart _) (hz v), blockDiagPart_blockDiagPart, ← blockDiagonalPart_mul (zeroPattern_inv (hz v)) (hz v), Units.inv_mul, blockDiagPart_one]
theorem exists_iwahori_torus_decomp_conjugateParabolic (hS : ∀ (a : L.V → Fin (2 * m) → ℤ), (∀ v, Antitone (a v)) → ∀ k ∈ L.SemilocalIwahoriSubgroup (2 * m), InC L m (wm L m c * (k * L.tor a)) c →
      ∃ k' ∈ CellIwahoriSubgroup L m c, (cj L m c k' * L.tor a)⁻¹ * (k * L.tor a) ∈ L.SemilocalIwahoriSubgroup (2 * m)) (x : L.Par m) {k k' : L.G (2 * m)}
    (hk : k ∈ L.SemilocalIwahoriSubgroup (2 * m)) (hk' : k' ∈ L.SemilocalIwahoriSubgroup (2 * m)) (a : L.V → Fin (2 * m) → ℤ) (ha : ∀ v, Antitone (a v))
    (e : cj L m c x = k * L.tor a * k') :
    ∃ k₁ ∈ L.SemilocalIwahoriSubgroup (2 * m), ∃ k₂ ∈ L.SemilocalIwahoriSubgroup (2 * m), k₁ ∈ ConjugateParabolic c ∧ k₂ ∈ ConjugateParabolic c ∧ cj L m c x = k₁ * L.tor a * k₂ := by
  have e' : cj L m c x = (wm L m c)⁻¹ * x * wm L m c := by simp [cj]
  obtain ⟨y, hy, h⟩ := hS a ha k hk ⟨x, x.2, k'⁻¹, inv_mem hk', by
    rw [show k * L.tor a = cj L m c x * k'⁻¹ by rw [e]; group, e']; group⟩
  refine ⟨cj L m c y, hy, _, mul_mem h hk', cellConj_mem_conjugateParabolic c y, ?_, by rw [e]; group⟩
  rw [mul_assoc, ← e]
  exact mul_mem (inv_mem (mul_mem (cellConj_mem_conjugateParabolic c y) (mem_conjugateParabolic_of_blockDiagonal (blockDiagonal_torus₂ a)))) (cellConj_mem_conjugateParabolic c x)
end
end LeviBlockDecomposition
end Classicality
end
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace IwahoriTorusDiagonal
open BruhatCellStatements UpperLowerDecomposition WeightRelationMultiplicative LeviBlockDecomposition
section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E] [Algebra O E]
  [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E} {m : ℕ} {c : Cx L m} {Δ : Submonoid (L.G (2 * m))} {ϖ : O} {C : ℕ} {β η : L.Emb → Fin (2 * m) → ℤ}
  {𝔞 : MonoidActionMatrices (PowerSeries O) Δ (L.MonomialExponent (2 * m)) (PowerSeries.C ϖ) LocalDataAtPrime.deg C}
theorem rls_of_mem_iw_of_mem_zPar (H : Hyp β η 𝔞) (hle : ∀ k ∈ L.SemilocalIwahoriSubgroup (2 * m), k ∈ Δ)
    (hIw : ∀ g, g ∈ L.SemilocalIwahoriSubgroup (2 * m) ↔ ∀ v i j, (g v).val i j ∈ L.Ov v ∧ (g v)⁻¹.val i j ∈ L.Ov v ∧
      (j < i → (g v).val i j * ((L.ϖ v)⁻¹ : (L.K v)ˣ) ∈ L.Ov v)) {k : L.G (2 * m)} (hk : k ∈ L.SemilocalIwahoriSubgroup (2 * m)) (hz : k ∈ ConjugateParabolic c) :
    Rls c 𝔞 ⟨k, hle k hk⟩ := by
  obtain ⟨k₀, h0, u, hu, hb, hn, e⟩ := levi_dec hIw hk hz
  rw [show (⟨k, hle k hk⟩ : Δ) = ⟨k₀, hle _ h0⟩ * ⟨u, hle _ hu⟩ from Subtype.ext e]
  exact weightRelation_mul H (weightRelation_of_blockDiagonal H _ hb) (weightRelation_of_unipotent H _ hn (hle _ (inv_mem hu)))
theorem tor_diag {N : ℕ} {Δ : Submonoid (L.G N)} (hΔ : Δ = L.IwahoriDominantMonoid N) {β η : L.Emb → Fin N → ℤ}
    {𝔞 : MonoidActionMatrices (PowerSeries O) Δ (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C} (hP : LocalDataAtPrime.Pts β η 𝔞)
    (h : ∀ (𝔞 : MonoidActionMatrices (PowerSeries O) (L.IwahoriDominantMonoid N) (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C), LocalDataAtPrime.Pts β η 𝔞 →
      ∀ (a : L.V → Fin N → ℤ) (h : L.tor a ∈ L.IwahoriDominantMonoid N), (∀ v, StrictAnti (a v)) →
      (∀ j l, j ≠ l → 𝔞.a ⟨_, h⟩ j l = 0) ∧ ∀ j, PowerSeries.C ϖ ^ LocalDataAtPrime.deg j ∣ 𝔞.a ⟨_, h⟩ j j)
    (a : L.V → Fin N → ℤ) (ha : ∀ v, StrictAnti (a v)) (δ : Δ) (e : δ.1 = L.tor a) :
    (∀ j l, j ≠ l → 𝔞.a δ j l = 0) ∧ ∀ j, PowerSeries.C ϖ ^ LocalDataAtPrime.deg j ∣ 𝔞.a δ j j := by
  subst hΔ
  obtain ⟨δ, hδ⟩ := δ
  obtain rfl : δ = L.tor a := e
  exact h 𝔞 hP a hδ ha
end
end IwahoriTorusDiagonal
open BruhatCellStatements UpperLowerDecomposition WeightRelationMultiplicative LeviBlockDecomposition IwahoriTorusDiagonal in
theorem cellWeightDecomposition_holds (hSty : T.CellStabilityCriterion) : T.CellWeightDecomposition := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L ok m ρ Γ Γ' σt σ _ _ π s ιP Pt PG ex a₀ o mm hC C β η 𝔞 hP hId hLo pr hpr c Q hι hK hΔ ht φ hφ
  have := ok.frac
  obtain ⟨hIw, hTp, hDl, -, hD⟩ := hLo p O E ϖ L ok (2 * m)
  have H : Hyp β η 𝔞 := ⟨IsFractionRing.injective O E, hP, hId p O E ϖ L ok, ok.irr.not_isUnit, by
    have := ok.pm
    rwa [ok.irr.maximalIdeal_eq, Ideal.mem_span_singleton] at this⟩
  have hle : ∀ k ∈ L.SemilocalIwahoriSubgroup (2 * m), k ∈ Pt.Δ := fun k hk => Pt.le k (hC.kt.1 ▸ hk)
  have hR : ∀ δ, Rls c 𝔞 (φ δ) := fun δ => by
    have h1 : cj L m c δ ∈ L.IwahoriDominantMonoid (2 * m) := by rw [← hφ, ← hC.kt.2]; exact (φ δ).2
    obtain ⟨k, hk, t, htt, k', hk', e⟩ := (hDl _).1 h1
    obtain ⟨a, ha, rfl⟩ := (hTp t).1 htt
    obtain ⟨k₁, h₁, k₂, h₂, z₁, z₂, e'⟩ := exists_iwahori_torus_decomp_conjugateParabolic (hSty p O E ϖ L ok m hC.mpos c) δ hk hk' a ha e
    have h2 : L.tor a ∈ Pt.Δ := by rw [hC.kt.2]; exact Submonoid.mem_sup_right htt
    rw [show φ δ = ⟨k₁, hle _ h₁⟩ * ⟨_, h2⟩ * ⟨k₂, hle _ h₂⟩ from Subtype.ext ((hφ δ).trans e')]
    exact weightRelation_mul H (weightRelation_mul H (rls_of_mem_iw_of_mem_zPar H hle hIw h₁ z₁) (weightRelation_of_blockDiagonal H _ (blockDiagonal_torus₂ a))) (rls_of_mem_iw_of_mem_zPar H hle hIw h₂ z₂)
  have hT := tor_diag hC.kt.2 hP (fun 𝔞 h => hD C β η 𝔞 h hId) (ex a₀) hC.st (φ (Q.t a₀)) ((hφ _).trans (ht a₀))
  refine ⟨fun δ j l h => ?_, fun x hx h1 j l h => ?_, fun δ j l h hne => ?_, hT.1, hT.2, wt_sz c⟩
  · rcases hR δ j l h with h | h
    · exact h.le
    · rw [h]
  · have hx' : cj L m c x ∈ L.SemilocalIwahoriSubgroup (2 * m) := by rw [hK] at hx; exact hx
    have e := hφ ⟨x, Q.le x hx⟩
    rw [unipotent_entry_eq_entry_one_of_weight_eq (c := c) H _ (by rw [e]; exact unp_cj_of_pr_eq_one hpr x h1) (by rw [e]; exact hle _ (inv_mem hx')) j l h, 𝔞.one]
  · by_contra h0
    rcases hR δ j l h0 with h1 | h1
    · exact h1.ne h
    · exact hne h1
end Classicality
end
end
section

open Matrix

namespace Classicality
namespace MatrixRightInverseUpToScalar

theorem exists_mul_eq_smul_one_of_linearIndependent {O U : Type} [CommRing O] [IsDomain O] [Fintype U] [DecidableEq U] {d : ℕ}
    (A : Matrix (Fin d) U O) (hA : LinearIndependent O A) :
    ∃ (Z : Matrix U (Fin d) O) (D : O), D ≠ 0 ∧ A * Z = D • (1 : Matrix (Fin d) (Fin d) O) := by
  classical
  let K := FractionRing O
  have hinj : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
  let AK : Matrix (Fin d) U K := A.map (algebraMap O K)
  let φ : (U → O) →ₗ[O] (U → K) := (Algebra.linearMap O K).compLeft U
  have hφ : LinearMap.ker φ = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y hxy
    funext u
    exact hinj (congrFun hxy u)
  have hK0 : LinearIndependent O AK := by
    exact hA.map' φ hφ
  have hK : LinearIndependent K AK := (LinearIndependent.iff_fractionRing O K).1 hK0
  let f : (Fin d → K) →ₗ[K] (U → K) := Matrix.toLin' AKᵀ
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h2 := (Fintype.linearIndependent_iff.1 hK) x
    apply funext
    refine h2 ?_
    rw [← hx]
    funext u
    simp [f, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f hf
  let G : Matrix (Fin d) U K := LinearMap.toMatrix' g
  have hG : AK * Gᵀ = 1 := by
    have := congrArg LinearMap.toMatrix' hg
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id, LinearMap.toMatrix'_toLin'] at this
    rw [← Matrix.transpose_transpose AK, ← Matrix.transpose_mul, this, Matrix.transpose_one]
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O) (fun x : U × Fin d => G x.2 x.1)
  choose Z hZ using hb
  refine ⟨Matrix.of fun u c => Z (u, c), b, nonZeroDivisors.ne_zero b.2, ?_⟩
  apply Matrix.map_injective hinj
  show (A * Matrix.of fun u c => Z (u, c)).map (algebraMap O K) = ((b : O) • (1 : Matrix (Fin d) (Fin d) O)).map (algebraMap O K)
  rw [Matrix.map_mul]
  have e1 : (Matrix.of fun u c => Z (u, c)).map (algebraMap O K) = (b : O) • Gᵀ := by
    ext u c
    simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.transpose_apply]
    rw [hZ (u, c)]
  change AK * (Matrix.of fun u c => Z (u, c)).map (algebraMap O K) = _
  rw [e1, Matrix.mul_smul, hG]
  ext c c'
  simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.map_apply]
  split_ifs <;> simp [Algebra.smul_def]
end MatrixRightInverseUpToScalar
end Classicality
end
section

open ChangeOfWeight IsLocalRing
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace DeepTriangularDecomposition
section
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E} {N : ℕ}
def dualUnitriangularPoint (T : Set L.V) (y : L.Var N → O) : L.Var N → O := fun x =>
  if L.pl x.1 ∈ T then (upperUnipotentMatrix fun z => y (x.1, z))⁻¹ x.2.1.2.rev x.2.1.1.rev else y x
def dualUnits (T : Set L.V) (u : L.Emb → Fin N → Oˣ) : L.Emb → Fin N → Oˣ := fun e i =>
  if L.pl e ∈ T then (u e i.rev)⁻¹ else u e i
end
def Grp : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => Classicality.T.LocalIwahoriFactorisation → ∀ (N : ℕ) (T : Set L.V), ∃ θ : L.G N ≃* L.G N, IsOut T θ ∧
  (∀ g, θ (θ g) = g) ∧ (∀ g, θ g ∈ L.SemilocalIwahoriSubgroup N ↔ g ∈ L.SemilocalIwahoriSubgroup N) ∧ (∀ a, θ (L.tor a) = L.tor fun v i => if v ∈ T then -a v i.rev else a v i) ∧
  ∃ φ : L.IwahoriDominantMonoid N →* L.IwahoriDominantMonoid N, ∀ δ, (φ δ : L.G N) = θ δ
def Sub : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ (N : ℕ) (T : Set L.V), ∃ s : L.MonomialExponent N → L.MonomialExponent N →₀ O,
  (∀ j l, s j l ≠ 0 → LocalDataAtPrime.deg l = LocalDataAtPrime.deg j) ∧ (∀ j m, ((s j).sum fun l c => c * s l m) = if j = m then 1 else 0) ∧
  ∀ j (y : L.Var N → O), ((s j).sum fun l c => c * l.prod fun x k => y x ^ k) = j.prod fun x k => dualUnitriangularPoint T y x ^ k
def DecompositionDuality : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ (N : ℕ) (T : Set L.V) (θ : L.G N ≃* L.G N) δ y y' u, IsOut T θ →
  LocalDataAtPrime.Dec δ y y' u → LocalDataAtPrime.Dec (θ δ) (dualUnitriangularPoint T y) (dualUnitriangularPoint T y') (dualUnits T u)
def DecompositionUniqueness₃ : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ (N : ℕ) (δ : L.G N) y y₁ y₂ u₁ u₂, LocalDataAtPrime.Dec δ y y₁ u₁ → LocalDataAtPrime.Dec δ y y₂ u₂ →
  y₁ = y₂ ∧ u₁ = u₂
def Conj : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => Classicality.T.PtsId → ∀ (N : ℕ) (T : Set L.V) (θ : L.G N ≃* L.G N)
  (φ : L.IwahoriDominantMonoid N →* L.IwahoriDominantMonoid N) (s : L.MonomialExponent N → L.MonomialExponent N →₀ O), IsOut T θ → (∀ δ, (φ δ : L.G N) = θ δ) →
  (∀ j l, s j l ≠ 0 → LocalDataAtPrime.deg l = LocalDataAtPrime.deg j) →
  (∀ j (y : L.Var N → O), ((s j).sum fun l c => c * l.prod fun x k => y x ^ k) = j.prod fun x k => dualUnitriangularPoint T y x ^ k) →
  ∀ (C : ℕ) β η (𝔞 𝔟 : MonoidActionMatrices (PowerSeries O) (L.IwahoriDominantMonoid N) (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C), LocalDataAtPrime.Pts β η 𝔞 →
  LocalDataAtPrime.Pts (dualWeightOn T β) (dualWeightOn T η) 𝔟 → ∀ δ j m (S : Finset (L.MonomialExponent N)), (∀ l, LocalDataAtPrime.deg l = LocalDataAtPrime.deg m → l ∈ S) →
    ∑ l ∈ S, 𝔞.a (φ δ) j l * PowerSeries.C (s l m) = (s j).sum fun l c => PowerSeries.C c * 𝔟.a δ l m
def Mod : Prop := ∀ (B₀ B Δ Δ' Mo : Type) [CommRing B₀] [CommRing B] [IsLocalRing B] [Monoid Δ] [Monoid Δ'] (ϖ : B₀)
  (deg : Mo → ℕ) (C : ℕ) (𝔞 : MonoidActionMatrices B₀ Δ Mo ϖ deg C) (𝔟 : MonoidActionMatrices B₀ Δ' Mo ϖ deg C) (f : B₀ →+* B) (φ : Δ' →* Δ)
  (s : Mo → Mo →₀ B₀) (M : ProfiniteCoefficientModule B Δ) (M' : ProfiniteCoefficientModule B Δ'), CompleteLocalCoefficient B (f ϖ) → (∀ j l, s j l ≠ 0 → deg l = deg j) →
  (∀ j m, ((s j).sum fun l c => c * s l m) = if j = m then 1 else 0) →
  (∀ δ j m (S : Finset Mo), (∀ l, deg l = deg m → l ∈ S) → ∑ l ∈ S, 𝔞.a (φ δ) j l * s l m = (s j).sum fun l c => c * 𝔟.a δ l m) →
  IsMono 𝔞 f Set.univ M → IsMono 𝔟 f Set.univ M' → FilteredModuleIsomorphic M' (resP φ M)
def Deep : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ (N k : ℕ) (δ : L.G N) y y' u, LocalDataAtPrime.Deep Set.univ k δ →
  LocalDataAtPrime.Dec δ y y' u → (∀ x, ϖ ^ k ∣ y' x - y x) ∧ ∀ e i, ϖ ^ k ∣ (u e i : O) - 1
def Idt : Prop := ForallLocalData fun p _ O E _ _ _ _ _ _ _ ϖ L => ∀ (J : Type) [Fintype J] (D i : ℕ), ∃ K : ℕ,
  ∀ c : (J →₀ ℕ) →₀ PowerSeries O, (∀ (y : J → O) (ev : PowerSeries O →ₐ[O] O) (r : ℕ), ev PowerSeries.X = p * r →
    ϖ ^ K ∣ c.sum fun l a => ev a * l.prod fun x k => y x ^ k) →
  ∀ l, (l.sum fun _ k => k) ≤ D → c l ∈ Ideal.span {PowerSeries.C ϖ, PowerSeries.X} ^ i
end DeepTriangularDecomposition
end Classicality
end
end
section

open ChangeOfWeight IsLocalRing
open scoped Classical

noncomputable section
namespace Classicality
namespace MonomialDegreeFiltration

theorem map_X_mem_maximalIdeal_of_finite {O B : Type} [CommRing O] [CommRing B] [IsLocalRing B] (hfin : Finite (ResidueField B))
    (f : PowerSeries O →+* B) : f PowerSeries.X ∈ maximalIdeal B := by
  by_contra h
  letI := Fintype.ofFinite (ResidueField B)
  have hne : residue B (f PowerSeries.X) ≠ 0 := by
    rwa [Ne, residue_eq_zero_iff]
  have hq := FiniteField.pow_card_sub_one_eq_one _ hne
  have h1 : 1 ≤ Fintype.card (ResidueField B) - 1 := by
    have := Fintype.one_lt_card (α := ResidueField B)
    omega
  have hu : IsUnit (PowerSeries.X ^ (Fintype.card (ResidueField B) - 1) - 1 : PowerSeries O) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [zero_pow (by omega : Fintype.card (ResidueField B) - 1 ≠ 0)]
  have hm : f (PowerSeries.X ^ (Fintype.card (ResidueField B) - 1) - 1) ∈ maximalIdeal B := by
    rw [← residue_eq_zero_iff, map_sub, map_pow, map_one, map_sub, map_pow, hq, map_one, sub_self]
  exact (mem_maximalIdeal _).1 hm (hu.map f)

theorem map_mem_pow {O B : Type} [CommRing O] [CommRing B] [IsLocalRing B] (hfin : Finite (ResidueField B))
    (f : PowerSeries O →+* B) {ϖ : O} (hϖ : f (PowerSeries.C ϖ) ∈ maximalIdeal B) {a : PowerSeries O} {i : ℕ}
    (ha : a ∈ Ideal.span {PowerSeries.C ϖ, PowerSeries.X} ^ i) : f a ∈ maximalIdeal B ^ i := by
  have h1 : Ideal.map f (Ideal.span {PowerSeries.C ϖ, PowerSeries.X}) ≤ maximalIdeal B := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with rfl | rfl
    · exact hϖ
    · exact map_X_mem_maximalIdeal_of_finite hfin f
  have : Ideal.map f (Ideal.span {PowerSeries.C ϖ, PowerSeries.X} ^ i) ≤ maximalIdeal B ^ i := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono h1 i
  exact this (Ideal.mem_map_of_mem f ha)

theorem dvd_iff_mk {O : Type} [CommRing O] (q a b : O) :
    q ∣ a - b ↔ Ideal.Quotient.mk (Ideal.span {q}) a = Ideal.Quotient.mk (Ideal.span {q}) b := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]

theorem dvd_prod_sub {O J : Type} [CommRing O] {q : O} (y y' : J → O) (h : ∀ x, q ∣ y' x - y x) (l : J →₀ ℕ) :
    q ∣ (l.prod fun x k => y' x ^ k) - l.prod fun x k => y x ^ k := by
  rw [dvd_iff_mk]
  simp only [Finsupp.prod, map_prod, map_pow]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [(dvd_iff_mk _ _ _).1 (h x)]

theorem dvd_units_sub {O J₁ J₂ : Type} [CommRing O] [Fintype J₁] [Fintype J₂] {q : O} (u : J₁ → J₂ → Oˣ)
    (w : J₁ → J₂ → ℤ) (h : ∀ a b, q ∣ (u a b : O) - 1) : q ∣ ((∏ a, ∏ b, u a b ^ w a b : Oˣ) : O) - 1 := by
  set g := Units.map (Ideal.Quotient.mk (Ideal.span {q})).toMonoidHom
  have h1 : ∀ a b, g (u a b) = 1 := fun a b => Units.ext (by
    simpa [g, dvd_iff_mk] using h a b)
  have h2 : g (∏ a, ∏ b, u a b ^ w a b) = 1 := by simp [map_prod, map_zpow, h1]
  rw [dvd_iff_mk, map_one]
  have e : Ideal.Quotient.mk (Ideal.span {q}) ((∏ a, ∏ b, u a b ^ w a b : Oˣ) : O) =
      ((g (∏ a, ∏ b, u a b ^ w a b) : (O ⧸ Ideal.span {q})ˣ) : O ⧸ Ideal.span {q}) := rfl
  rw [e, h2, Units.val_one]

theorem tot_le_deg {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E]
    {L : LocalDataAtPrime p O E} {N : ℕ} (l : L.MonomialExponent N) : (l.sum fun _ k => k) ≤ LocalDataAtPrime.deg l := by
  unfold LocalDataAtPrime.deg Finsupp.sum
  refine Finset.sum_le_sum fun x _ => Nat.le_mul_of_pos_right _ ?_
  have := x.2.2
  omega

theorem monoC_of (hD : DeepTriangularDecomposition.Deep) (hI : DeepTriangularDecomposition.Idt) : T.MonomialModuleContinuity := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO N C Δ β η 𝔞 B _ _ f M hPts hB hM i
  obtain ⟨K, hK⟩ := hI p O E ϖ L hO (L.Var N) (i + C * i) i
  refine ⟨K + i, fun δ hδ x => ?_⟩
  have key : ∀ j l, LocalDataAtPrime.deg l ≤ LocalDataAtPrime.deg j + C * i → LocalDataAtPrime.deg j < i →
      𝔞.a δ j l - (if j = l then 1 else 0) ∈ Ideal.span {PowerSeries.C ϖ, PowerSeries.X} ^ i := by
    intro j l hl hj
    set S0 : Finset (L.MonomialExponent N) := (𝔞.fin (LocalDataAtPrime.deg j + C * (K + i))).toFinset with hS0
    have hmem : ∀ l, l ∈ S0 ↔ LocalDataAtPrime.deg l ≤ LocalDataAtPrime.deg j + C * (K + i) := by intro l; simp [hS0]
    let c : L.MonomialExponent N →₀ PowerSeries O := Finsupp.onFinset S0
      (fun l => if l ∈ S0 then 𝔞.a δ j l - (if j = l then 1 else 0) else 0)
      (by intro l hl; by_contra h; exact hl (if_neg h))
    have hlS : l ∈ S0 := (hmem l).2 (le_trans hl (by nlinarith))
    have hcl : c l = 𝔞.a δ j l - (if j = l then 1 else 0) := by simp [c, hlS]
    rw [← hcl]
    refine hK c ?_ l (le_trans (tot_le_deg l) (by nlinarith))
    intro y ev r hr
    obtain ⟨y', u, hdec, hpt⟩ := hPts δ y
    have h1 := hpt ev r hr j (K + i) S0 (fun l hl => (hmem l).2 hl)
    obtain ⟨hy, hu⟩ := hD p O E ϖ L hO N (K + i) δ y y' u hδ hdec
    have h2 := dvd_prod_sub y y' hy j
    have h3 := dvd_units_sub u (fun e i => β e i + p * r * η e i) hu
    have hjS : j ∈ S0 := (hmem j).2 (Nat.le_add_right _ _)
    have e1 : (c.sum fun l a => ev a * l.prod fun x k => y x ^ k) =
        (∑ l ∈ S0, ev (𝔞.a δ j l) * l.prod fun x k => y x ^ k) - j.prod fun x k => y x ^ k := by
      rw [Finsupp.onFinset_sum _ (fun l => by simp)]
      have ej : (j.prod fun x k => y x ^ k) = ∑ l ∈ S0, if j = l then l.prod (fun x k => y x ^ k) else 0 := by
        rw [Finset.sum_ite_eq S0 j, if_pos hjS]
      rw [ej, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [if_pos hl, map_sub]
      split_ifs <;> simp [sub_mul]
    have h4 : ϖ ^ (K + i) ∣ c.sum fun l a => ev a * l.prod fun x k => y x ^ k := by
      rw [e1]
      have := dvd_add (dvd_add h1 (dvd_mul_of_dvd_right h2 ((∏ e, ∏ i, u e i ^ (β e i + p * r * η e i) : Oˣ) : O)))
        (dvd_mul_of_dvd_left h3 (j.prod fun x k => y x ^ k))
      convert this using 1
      ring
    exact (pow_dvd_pow ϖ (Nat.le_add_right K i)).trans h4
  rw [PhiModuleTheory.AdicSeparatedExtensionality.mem_F hM]
  intro j
  by_cases hj : i ≤ LocalDataAtPrime.deg (j : L.MonomialExponent N)
  · have : (i - LocalDataAtPrime.deg (j : L.MonomialExponent N)) / C = 0 := by rw [Nat.sub_eq_zero_of_le hj]; simp
    rw [this, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  · push Not at hj
    have hle : maximalIdeal B ^ i ≤ maximalIdeal B ^ ((i - LocalDataAtPrime.deg (j : L.MonomialExponent N)) / C) :=
      Ideal.pow_le_pow_right (le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _))
    apply hle
    obtain ⟨c, hc⟩ := PhiModuleTheory.AdicSeparatedExtensionality.act_dvd_ball hM δ x j i
    set T := PhiModuleTheory.AdicSeparatedExtensionality.ball 𝔞 Set.univ (LocalDataAtPrime.deg (j : L.MonomialExponent N) + C * i)
    have hjT : j ∈ T := (PhiModuleTheory.AdicSeparatedExtensionality.mem_ball 𝔞).2 (Nat.le_add_right _ _)
    have hsum : PhiModuleTheory.AdicSeparatedExtensionality.coord hM x j =
        ∑ l ∈ T, f (if (j : L.MonomialExponent N) = l then 1 else 0) * PhiModuleTheory.AdicSeparatedExtensionality.coord hM x l := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj
        rw [if_neg (fun h => hlj (Subtype.ext h).symm), map_zero, zero_mul]
      · intro h; exact absurd hjT h
    have e2 : ∑ l ∈ T, f (𝔞.a δ j l - if (j : L.MonomialExponent N) = l then 1 else 0) * PhiModuleTheory.AdicSeparatedExtensionality.coord hM x l =
        ∑ l ∈ T, f (𝔞.a δ j l) * PhiModuleTheory.AdicSeparatedExtensionality.coord hM x l - PhiModuleTheory.AdicSeparatedExtensionality.coord hM x j := by
      rw [hsum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_sub, sub_mul]
    have e3 : PhiModuleTheory.AdicSeparatedExtensionality.coord hM (M.act δ x - x) j = f (PowerSeries.C ϖ) ^ i * c +
        ∑ l ∈ T, f (𝔞.a δ j l - if (j : L.MonomialExponent N) = l then 1 else 0) * PhiModuleTheory.AdicSeparatedExtensionality.coord hM x l := by
      rw [map_sub, Pi.sub_apply]
      linear_combination hc - e2
    rw [e3]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hB.mem i))
      (Ideal.sum_mem _ fun l hl => Ideal.mul_mem_right _ _ (map_mem_pow hB.fin f hB.mem ?_))
    exact key _ _ ((PhiModuleTheory.AdicSeparatedExtensionality.mem_ball 𝔞).1 hl) hj
end MonomialDegreeFiltration
end Classicality
end
end
section

open ChangeOfWeight IsLocalRing
open scoped Classical

noncomputable section
namespace Classicality
namespace DualCoefficientAssembly
theorem dualC_of (hG : DeepTriangularDecomposition.Grp) (hS : DeepTriangularDecomposition.Sub) (hC : DeepTriangularDecomposition.Conj) (hM : DeepTriangularDecomposition.Mod) (hLI : T.LocalIwahoriFactorisation)
    (hPI : T.PtsId) : T.DualC := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO N T
  obtain ⟨θ, hout, hinv, hiw, htor, φ, hφ⟩ := hG p O E ϖ L hO hLI N T
  obtain ⟨s, hdeg, hinv2, hval⟩ := hS p O E ϖ L hO N T
  refine ⟨θ, hout, hinv, hiw, htor, φ, hφ, ?_⟩
  intro C β η 𝔞 𝔟 B _ _ f M M' hB h𝔞 h𝔟 hM1 hM2
  have hcj := hC p O E ϖ L hO hPI N T θ φ s hout hφ hdeg hval C β η 𝔞 𝔟 h𝔞 h𝔟
  refine hM (PowerSeries O) B (L.IwahoriDominantMonoid N) (L.IwahoriDominantMonoid N) (L.MonomialExponent N) (PowerSeries.C ϖ) LocalDataAtPrime.deg C 𝔞 𝔟 f φ
    (fun j => (s j).mapRange PowerSeries.C (map_zero _)) M M' hB ?_ ?_ ?_ hM1 hM2
  · intro j l h
    apply hdeg
    intro h0
    apply h
    simp [h0]
  · intro j m
    rw [Finsupp.sum_mapRange_index (fun l => by simp)]
    simp only [Finsupp.mapRange_apply]
    have := congrArg (PowerSeries.C (R := O)) (hinv2 j m)
    rw [map_finsuppSum] at this
    simp only [map_mul] at this
    rw [this]
    split_ifs <;> simp
  · intro δ j m S hS
    simp only [Finsupp.mapRange_apply]
    rw [hcj δ j m S hS, Finsupp.sum_mapRange_index (fun l => by simp)]
end DualCoefficientAssembly
end Classicality
end
end
section

open scoped Matrix

noncomputable section
namespace Classicality
namespace UnipotentLowerTriangularUniqueness
variable {R : Type} [CommRing R] {N : ℕ}

theorem up_mul_diag {A B : Matrix (Fin N) (Fin N) R} (hA : A.BlockTriangular id) (hB : B.BlockTriangular id) (i : Fin N) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with h | h
    · rw [hA h, zero_mul]
    · rw [hB h, mul_zero]
  · simp

theorem uniM_blockTriangular (y : {x : Fin N × Fin N // x.1 < x.2} → R) : (upperUnipotentMatrix y).BlockTriangular id := by
  intro i j h
  simp only [id] at h
  simp [upperUnipotentMatrix, not_lt.2 h.le, h.ne']

theorem uniM_apply_diag (y : {x : Fin N × Fin N // x.1 < x.2} → R) (i : Fin N) : upperUnipotentMatrix y i i = 1 := by
  simp [upperUnipotentMatrix]

theorem uniM_apply_upper (y : {x : Fin N × Fin N // x.1 < x.2} → R) (x : {x : Fin N × Fin N // x.1 < x.2}) :
    upperUnipotentMatrix y x.1.1 x.1.2 = y x := by
  simp [upperUnipotentMatrix, x.2]

theorem eq_one_of {n n' b : Matrix (Fin N) (Fin N) R} (hn : n.BlockTriangular id) (hn1 : ∀ i, n i i = 1)
    (hn' : n'.BlockTriangular id) (hn'1 : ∀ i, n' i i = 1) (hb : ∀ i j, i < j → b i j = 0) (h : n = n' * b) :
    b = 1 ∧ n = n' := by
  have hdet : IsUnit n'.det := by
    rw [Matrix.det_of_upperTriangular hn']
    simp [hn'1]
  set M := n'⁻¹
  letI := n'.invertibleOfIsUnitDet hdet
  have hM : M * n' = 1 := Matrix.nonsing_inv_mul _ hdet
  have hMu : M.BlockTriangular id := Matrix.blockTriangular_inv_of_blockTriangular hn'
  have hMd : ∀ i, M i i = 1 := fun i => by
    have := congrFun (congrFun hM i) i
    rw [up_mul_diag hMu hn' i, hn'1, mul_one] at this
    simpa using this
  have hbe : b = M * n := by rw [h, ← Matrix.mul_assoc, hM, Matrix.one_mul]
  have hbu : b.BlockTriangular id := hbe ▸ Matrix.BlockTriangular.mul hMu hn
  have hb1 : b = 1 := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [hb i j hij, Matrix.one_apply_ne hij.ne]
    · rw [Matrix.one_apply_eq, hbe, up_mul_diag hMu hn, hMd, hn1, one_mul]
    · rw [hbu hij, Matrix.one_apply_ne hij.ne']
  exact ⟨hb1, by rw [h, hb1, Matrix.mul_one]⟩
end UnipotentLowerTriangularUniqueness
end Classicality
end
end
section

open IsLocalRing
open scoped Matrix

noncomputable section
namespace Classicality
namespace UniformizerDeepEntries
theorem dvd_iff_mk {O : Type} [CommRing O] (q a b : O) :
    q ∣ a - b ↔ Ideal.Quotient.mk (Ideal.span {q}) a = Ideal.Quotient.mk (Ideal.span {q}) b := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]

variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E]
  [Algebra O E] [Algebra ℚ_[p] E] [Algebra ℤ_[p] O] {ϖ : O} {L : LocalDataAtPrime p O E}

theorem unif (hO : CoefficientRingConditions p O E ϖ) (e : L.Emb) : ∃ y0 : O, algebraMap O E y0 = L.τ e (L.ϖ (L.pl e) : L.K (L.pl e)) ∧
    ϖ ∣ y0 ∧ y0 ≠ 0 := by
  obtain ⟨y0, hy0⟩ := L.τint e _ (L.mem (L.pl e)).1
  refine ⟨y0, hy0, ?_, ?_⟩
  · have h1 : y0 ∈ maximalIdeal O := (mem_maximalIdeal _).2 (L.τϖ e y0 hy0)
    rw [hO.irr.maximalIdeal_eq, Ideal.mem_span_singleton] at h1
    exact h1
  · rintro rfl
    rw [map_zero] at hy0
    exact (L.ϖ (L.pl e)).ne_zero ((map_eq_zero_iff (L.τ e) (L.τ e).toRingHom.injective).1 hy0.symm)

theorem deep_ent (hO : CoefficientRingConditions p O E ϖ) {N k : ℕ} {δ : L.G N} (hδ : LocalDataAtPrime.Deep Set.univ k δ) (e : L.Emb) (i j : Fin N) :
    ∃ z : O, algebraMap O E z = L.τ e ((δ (L.pl e)).val i j) ∧ ϖ ^ k ∣ z - (if i = j then 1 else 0) := by
  obtain ⟨y0, hy0, hdv, -⟩ := unif hO e
  have hw := hδ (L.pl e) trivial i j
  obtain ⟨w0, hw0⟩ := L.τint e _ hw
  refine ⟨w0 * y0 ^ k + (if i = j then 1 else 0), ?_, ?_⟩
  · have hu : (((L.ϖ (L.pl e))⁻¹ ^ k : (L.K (L.pl e))ˣ) : L.K (L.pl e)) * ((L.ϖ (L.pl e) : L.K (L.pl e))) ^ k = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, inv_mul_cancel, one_pow, Units.val_one]
    have hent : (δ (L.pl e)).val i j = ((δ (L.pl e)).val - 1) i j * (((L.ϖ (L.pl e))⁻¹ ^ k : (L.K (L.pl e))ˣ) : L.K (L.pl e)) *
        (L.ϖ (L.pl e) : L.K (L.pl e)) ^ k +
        (if i = j then 1 else 0) := by
      rw [mul_assoc, hu, mul_one, Matrix.sub_apply, Matrix.one_apply, sub_add_cancel]
    conv_rhs => rw [hent, map_add, map_mul, map_pow, ← hw0, ← hy0]
    rw [map_add, map_mul, map_pow]
    split_ifs <;> simp
  · rw [add_sub_cancel_right]
    exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hdv k) _
end UniformizerDeepEntries
end Classicality
end
end
section

open IsLocalRing
open scoped Matrix

noncomputable section
namespace Classicality
namespace DeepElements
open UnipotentLowerTriangularUniqueness UniformizerDeepEntries

theorem deep : DeepTriangularDecomposition.Deep := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO N k δ y y' u hδ hdec
  have := hO.frac
  have hA : Function.Injective (algebraMap O E) := IsFractionRing.injective O E
  set π := Ideal.Quotient.mk (Ideal.span {ϖ ^ k})
  have key : ∀ e, (∀ z : {x : Fin N × Fin N // x.1 < x.2}, ϖ ^ k ∣ y' (e, z) - y (e, z)) ∧
      ∀ i, ϖ ^ k ∣ (u e i : O) - 1 := by
    intro e
    obtain ⟨b, kk, hbl, hbd, heq⟩ := hdec e
    choose D₀ hD₀ hD₀d using deep_ent hO hδ e
    set n₀ := upperUnipotentMatrix fun x => y (e, x)
    set n'₀ := upperUnipotentMatrix fun x => y' (e, x)
    have hD : (δ (L.pl e)).val.map (L.τ e) = (Matrix.of D₀).map (algebraMap O E) := by
      ext i j
      simp [hD₀]
    have hdet : IsUnit n'₀.det := by
      rw [Matrix.det_of_upperTriangular (uniM_blockTriangular _)]
      simp [uniM_apply_diag]
    set N₀ := n'₀⁻¹
    have h1 : N₀ * n'₀ = 1 := Matrix.nonsing_inv_mul _ hdet
    have h2 : n'₀ * N₀ = 1 := Matrix.mul_nonsing_inv _ hdet
    set b₀ := N₀ * Matrix.of D₀ * n₀
    have hb : b = b₀.map (algebraMap O E) := by
      have h3 : (N₀.map (algebraMap O E)) * (n'₀.map (algebraMap O E)) = 1 := by
        rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)]
      calc b = (N₀.map (algebraMap O E) * n'₀.map (algebraMap O E)) * b := by rw [h3, Matrix.one_mul]
        _ = N₀.map (algebraMap O E) * ((δ (L.pl e)).val.map (L.τ e) * n₀.map (algebraMap O E)) := by
          rw [Matrix.mul_assoc, ← heq]
        _ = b₀.map (algebraMap O E) := by rw [hD, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.mul_assoc]
    have hD1 : (Matrix.of D₀).map π = 1 := by
      ext i j
      rw [Matrix.map_apply, Matrix.of_apply, (dvd_iff_mk _ _ _).1 (hD₀d i j), Matrix.one_apply]
      split_ifs <;> simp
    have hrel : n₀.map π = n'₀.map π * b₀.map π := by
      rw [← Matrix.map_mul]
      have : n'₀ * b₀ = Matrix.of D₀ * n₀ := by
        simp only [b₀, ← Matrix.mul_assoc, h2, Matrix.one_mul]
      rw [this, Matrix.map_mul, hD1, Matrix.one_mul]
    obtain ⟨hb1, hnn⟩ := eq_one_of (n := n₀.map π) (n' := n'₀.map π) (b := b₀.map π)
      (fun i j h => by simp [n₀, Matrix.map_apply, uniM_blockTriangular _ h]) (fun i => by simp [n₀, uniM_apply_diag])
      (fun i j h => by simp [n'₀, Matrix.map_apply, uniM_blockTriangular _ h]) (fun i => by simp [n'₀, uniM_apply_diag])
      (fun i j h => by
        have := hbl i j h
        rw [hb, Matrix.map_apply] at this
        rw [Matrix.map_apply, hA (this.trans (map_zero _).symm), map_zero]) hrel
    refine ⟨fun z => ?_, fun i => ?_⟩
    · rw [dvd_iff_mk]
      have := congrFun (congrFun hnn z.1.1) z.1.2
      simp only [Matrix.map_apply, n₀, n'₀, uniM_apply_upper] at this
      exact this.symm
    · by_cases hk : k = 0
      · simp [hk]
      have hbi : π (b₀ i i) = 1 := by
        have := congrFun (congrFun hb1 i) i
        simpa using this
      have hdv : ϖ ∣ b₀ i i - 1 := (dvd_pow_self ϖ hk).trans ((dvd_iff_mk _ _ _).2 (by rw [hbi, map_one]))
      have hmax : ∀ x : O, ϖ ∣ x → ¬ IsUnit x := fun x hx hu =>
        (mem_maximalIdeal _).1 (by rw [hO.irr.maximalIdeal_eq, Ideal.mem_span_singleton]; exact hx) hu
      have hunit : IsUnit (b₀ i i) := by
        by_contra hn
        have hm : b₀ i i ∈ maximalIdeal O := (mem_maximalIdeal _).2 hn
        have h1m : b₀ i i - 1 ∈ maximalIdeal O := by
          rw [hO.irr.maximalIdeal_eq, Ideal.mem_span_singleton]; exact hdv
        have := Ideal.sub_mem _ hm h1m
        rw [sub_sub_cancel] at this
        exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 this)
      obtain ⟨y0, hy0, hy0d, hy0z⟩ := unif hO e
      have hAy0 : algebraMap O E y0 ≠ 0 := fun h => hy0z (hA (h.trans (map_zero _).symm))
      have hbd' := hbd i
      rw [hb, Matrix.map_apply, ← hy0] at hbd'
      have hbu : b₀ i i = u e i := by
        rcases hki : kk i with n | n
        · rw [hki, Int.ofNat_eq_natCast, zpow_natCast, ← map_pow, ← map_mul] at hbd'
          have he := hA hbd'
          rcases n with _ | n
          · simpa using he
          · exfalso
            exact hmax _ (by rw [he, pow_succ]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hy0d _) _) hunit
        · exfalso
          rw [hki, zpow_negSucc] at hbd'
          have h5 : algebraMap O E (u e i) = algebraMap O E (y0 ^ (n + 1) * b₀ i i) := by
            rw [map_mul, map_pow, hbd', ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hAy0), one_mul]
          have he := hA h5
          exact hmax _ (by rw [he, pow_succ]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left hy0d _) _) (u e i).isUnit
      rw [← hbu, dvd_iff_mk, hbi, map_one]
  exact ⟨fun x => (key x.1).1 x.2, fun e i => (key e).2 i⟩
end DeepElements
end Classicality
end
end
section

open scoped Classical

noncomputable section
namespace Classicality
namespace MatrixInvolutionTorus
open DualReversal
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E} {N : ℕ}

def thetaF (T : Set L.V) (g : L.G N) : L.G N := fun v => if v ∈ T then dual (g v) else g v

theorem thetaF_thetaF (T : Set L.V) (g : L.G N) : thetaF T (thetaF T g) = g :=
  funext fun v => by by_cases h : v ∈ T <;> simp [thetaF, h, dual_dual]

def theta (T : Set L.V) : L.G N ≃* L.G N where
  toFun := thetaF T
  invFun := thetaF T
  left_inv := thetaF_thetaF T
  right_inv := thetaF_thetaF T
  map_mul' g h := funext fun v => by by_cases hv : v ∈ T <;> simp [thetaF, hv, dual_mul]

theorem theta_apply (T : Set L.V) (g : L.G N) (v : L.V) : theta T g v = if v ∈ T then dual (g v) else g v := rfl

theorem isOut (T : Set L.V) : IsOut T (theta (L := L) (N := N) T) := by
  intro g v i j
  by_cases hv : v ∈ T <;> simp [theta_apply, hv, dual_val]

theorem anti_dual (T : Set L.V) (a : L.V → Fin N → ℤ) (ha : ∀ v, Antitone (a v)) (v : L.V) :
    Antitone fun i => if v ∈ T then -a v i.rev else a v i := by
  intro i j hij
  by_cases hv : v ∈ T
  · simp only [hv, if_true]
    exact neg_le_neg (ha v (Fin.rev_le_rev.2 hij))
  · simp only [hv, if_false]
    exact ha v hij

theorem theta_tor (T : Set L.V) (a : L.V → Fin N → ℤ) :
    theta T (L.tor a) = L.tor fun v i => if v ∈ T then -a v i.rev else a v i := by
  funext v
  apply Units.ext
  ext i j
  by_cases hv : v ∈ T
  · rw [theta_apply, if_pos hv, dual_val]
    simp [LocalDataAtPrime.tor, Matrix.diagonal_apply, hv, Fin.rev_inj, eq_comm]
    split_ifs with h
    · rw [h]
    · rfl
  · rw [theta_apply, if_neg hv]
    simp [LocalDataAtPrime.tor, hv]

theorem grp : DeepTriangularDecomposition.Grp := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO hLI N T
  obtain ⟨hIw, -⟩ := hLI p O E ϖ L hO N
  have key : ∀ g, g ∈ L.SemilocalIwahoriSubgroup N → theta T g ∈ L.SemilocalIwahoriSubgroup N := by
    intro g hg
    have hg' := inv_mem hg
    rw [hIw] at hg hg' ⊢
    intro v i j
    by_cases hv : v ∈ T
    · have h1 := hg' v j.rev i.rev
      have h2 := hg v j.rev i.rev
      simp only [Pi.inv_apply, inv_inv] at h1
      rw [theta_apply, if_pos hv, dual_val, dual_inv_val]
      exact ⟨h1.1, h2.1, fun hji => h1.2.2 (Fin.rev_lt_rev.2 hji)⟩
    · rw [theta_apply, if_neg hv]
      exact hg v i j
  have hDl : ∀ δ ∈ L.IwahoriDominantMonoid N, theta T δ ∈ L.IwahoriDominantMonoid N := by
    intro δ hδ
    have : L.IwahoriDominantMonoid N ≤ (L.IwahoriDominantMonoid N).comap (theta T).toMonoidHom := by
      unfold LocalDataAtPrime.IwahoriDominantMonoid
      refine sup_le (fun x hx => ?_) ?_
      · exact (le_sup_left : (L.SemilocalIwahoriSubgroup N).toSubmonoid ≤ (L.SemilocalIwahoriSubgroup N).toSubmonoid ⊔ L.Tp N) (key x hx)
      · rw [LocalDataAtPrime.Tp, Submonoid.closure_le]
        rintro t ⟨a, ha, rfl⟩
        show theta T (L.tor a) ∈ (L.SemilocalIwahoriSubgroup N).toSubmonoid ⊔ L.Tp N
        rw [theta_tor]
        exact (le_sup_right : L.Tp N ≤ (L.SemilocalIwahoriSubgroup N).toSubmonoid ⊔ L.Tp N)
          (Submonoid.subset_closure ⟨_, anti_dual T a ha, rfl⟩)
    exact this hδ
  refine ⟨theta T, isOut T, thetaF_thetaF T, fun g => ⟨fun h => ?_, key g⟩, theta_tor T, ?_⟩
  · have := key _ h
    rwa [show theta T (theta T g) = g from thetaF_thetaF T g] at this
  · exact ⟨{ toFun := fun δ => ⟨theta T δ, hDl δ δ.2⟩
             map_one' := Subtype.ext (map_one (theta T))
             map_mul' := fun a b => Subtype.ext (map_mul (theta T) (a : L.G N) b) }, fun δ => rfl⟩
end MatrixInvolutionTorus
end Classicality
end
end
section

open scoped Matrix

noncomputable section
namespace Classicality
namespace UnipotentMatrixInverse
variable {R S : Type} [CommRing R] [CommRing S] {N : ℕ}

def oneSubUnipotent (y : {x : Fin N × Fin N // x.1 < x.2} → R) : Matrix (Fin N) (Fin N) R := 1 - upperUnipotentMatrix y

theorem oneSubUnipotent_apply (y : {x : Fin N × Fin N // x.1 < x.2} → R) (a b : Fin N) :
    oneSubUnipotent y a b = if h : a < b then -y ⟨(a, b), h⟩ else 0 := by
  simp only [oneSubUnipotent, upperUnipotentMatrix, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
  by_cases h : a < b
  · simp [h, h.ne]
  · by_cases h' : a = b <;> simp [h, h']

theorem pow_apply_zero (y : {x : Fin N × Fin N // x.1 < x.2} → R) :
    ∀ (k : ℕ) (a b : Fin N), b.val < a.val + k → (oneSubUnipotent y ^ k) a b = 0 := by
  intro k
  induction k with
  | zero =>
    intro a b h
    rw [pow_zero, Matrix.one_apply_ne]
    intro hab
    subst hab
    omega
  | succ k ih =>
    intro a b h
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [oneSubUnipotent_apply]
    split_ifs with hcb
    · rw [ih a c (by have := Fin.lt_def.1 hcb; omega), zero_mul]
    · rw [mul_zero]

theorem pow_N (y : {x : Fin N × Fin N // x.1 < x.2} → R) : oneSubUnipotent y ^ N = 0 := by
  ext a b
  rw [pow_apply_zero y N a b (by have := b.2; omega)]
  rfl

def unipotentInverse (y : {x : Fin N × Fin N // x.1 < x.2} → R) : Matrix (Fin N) (Fin N) R :=
  ∑ k ∈ Finset.range N, oneSubUnipotent y ^ k

theorem ninv_mul_uniM_eq_one (y : {x : Fin N × Fin N // x.1 < x.2} → R) : unipotentInverse y * upperUnipotentMatrix y = 1 := by
  have : upperUnipotentMatrix y = 1 - oneSubUnipotent y := by simp [oneSubUnipotent]
  rw [this, unipotentInverse, geom_sum_mul_neg, pow_N, sub_zero]

theorem inv_eq (y : {x : Fin N × Fin N // x.1 < x.2} → R) : (upperUnipotentMatrix y)⁻¹ = unipotentInverse y :=
  Matrix.inv_eq_left_inv (ninv_mul_uniM_eq_one y)

theorem uniM_map (f : R →+* S) (y : {x : Fin N × Fin N // x.1 < x.2} → R) : (upperUnipotentMatrix y).map f = upperUnipotentMatrix (f ∘ y) := by
  ext a b
  simp only [upperUnipotentMatrix, Matrix.map_apply, Matrix.of_apply, Function.comp_apply]
  split_ifs <;> simp

theorem ninv_map_ringHom (f : R →+* S) (y : {x : Fin N × Fin N // x.1 < x.2} → R) : (unipotentInverse y).map f = unipotentInverse (f ∘ y) := by
  have h : ∀ M : Matrix (Fin N) (Fin N) R, M.map f = f.mapMatrix M := fun _ => rfl
  rw [h, unipotentInverse, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_pow, oneSubUnipotent, map_sub, map_one, ← h, uniM_map, oneSubUnipotent]

theorem ninv_apply_diag_eq_one (y : {x : Fin N × Fin N // x.1 < x.2} → R) (a : Fin N) : unipotentInverse y a a = 1 := by
  rw [unipotentInverse, Matrix.sum_apply, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    exact pow_apply_zero y k a a (by omega)
  · intro h
    exact absurd (Finset.mem_range.2 (by have := a.2; omega)) h

theorem ninv_apply_eq_zero_of_lt (y : {x : Fin N × Fin N // x.1 < x.2} → R) {a b : Fin N} (h : b < a) : unipotentInverse y a b = 0 := by
  rw [unipotentInverse, Matrix.sum_apply]
  exact Finset.sum_eq_zero fun k _ => pow_apply_zero y k a b (by have := Fin.lt_def.1 h; omega)
end UnipotentMatrixInverse
end Classicality
end
end
section

open MvPolynomial

noncomputable section
namespace Classicality
namespace UnipotentInverseHomogeneous
open UnipotentMatrixInverse
variable {O V : Type} [CommRing O] {N : ℕ} (w : V → ℕ)

theorem zero_hom (m : ℕ) : IsWeightedHomogeneous w (0 : MvPolynomial V O) m := isWeightedHomogeneous_zero _ _ _

theorem pow_hom (y : {x : Fin N × Fin N // x.1 < x.2} → MvPolynomial V O)
    (hy : ∀ z, IsWeightedHomogeneous w (y z) (z.1.2.val - z.1.1.val)) :
    ∀ (k : ℕ) (a b : Fin N), IsWeightedHomogeneous w ((oneSubUnipotent y ^ k) a b) (b.val - a.val) := by
  intro k
  induction k with
  | zero =>
    intro a b
    rw [pow_zero, Matrix.one_apply]
    split_ifs with h
    · subst h
      simpa using isWeightedHomogeneous_one O w
    · exact zero_hom w _
  | succ k ih =>
    intro a b
    rw [pow_succ, Matrix.mul_apply]
    have hs : ∀ c ∈ (Finset.univ : Finset (Fin N)),
        (oneSubUnipotent y ^ k) a c * oneSubUnipotent y c b ∈ weightedHomogeneousSubmodule O w (b.val - a.val) := by
      intro c _
      rw [mem_weightedHomogeneousSubmodule]
      rw [oneSubUnipotent_apply]
      split_ifs with hcb
      · by_cases hca : c.val < a.val
        · rw [pow_apply_zero y k a c (by omega), zero_mul]
          exact zero_hom w _
        · have h1 := (ih a c).mul ((hy ⟨(c, b), hcb⟩).neg)
          have hcb' := Fin.lt_def.1 hcb
          convert h1 using 1
          simp only
          omega
      · rw [mul_zero]
        exact zero_hom w _
    exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 (Submodule.sum_mem _ hs)

theorem isWeightedHomogeneous_ninv_apply (y : {x : Fin N × Fin N // x.1 < x.2} → MvPolynomial V O)
    (hy : ∀ z, IsWeightedHomogeneous w (y z) (z.1.2.val - z.1.1.val)) (a b : Fin N) :
    IsWeightedHomogeneous w (unipotentInverse y a b) (b.val - a.val) := by
  rw [unipotentInverse, Matrix.sum_apply]
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 (Submodule.sum_mem _ fun k _ =>
    (mem_weightedHomogeneousSubmodule _ _ _ _).2 (pow_hom w y hy k a b))
end UnipotentInverseHomogeneous
end Classicality
end
end
section

open MvPolynomial
open scoped Classical

noncomputable section
namespace Classicality
namespace WeightSubstitutionPolynomial
open UnipotentMatrixInverse UnipotentInverseHomogeneous DualReversal
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E} {N : ℕ}

def wt (x : L.Var N) : ℕ := x.2.1.2.val - x.2.1.1.val

def subPol (T : Set L.V) (x : L.Var N) : MvPolynomial (L.Var N) O :=
  if L.pl x.1 ∈ T then unipotentInverse (fun z => X (x.1, z)) x.2.1.2.rev x.2.1.1.rev else X x

def sig (T : Set L.V) : MvPolynomial (L.Var N) O →ₐ[O] MvPolynomial (L.Var N) O := aeval (subPol T)

theorem subPol_isWeightedHomogeneous (T : Set L.V) (x : L.Var N) : IsWeightedHomogeneous wt (subPol (O := O) T x) (wt x) := by
  unfold subPol
  split_ifs with h
  · have := isWeightedHomogeneous_ninv_apply (O := O) wt (fun z => X (x.1, z)) (fun z => isWeightedHomogeneous_X O wt (x.1, z))
      x.2.1.2.rev x.2.1.1.rev
    convert this using 1
    have h1 := x.2.2
    have h2 := x.2.1.2.2
    simp only [wt, Fin.val_rev]
    omega
  · exact isWeightedHomogeneous_X O wt x

theorem deg_eq (l : L.MonomialExponent N) : LocalDataAtPrime.deg l = Finsupp.weight wt l := by
  simp [LocalDataAtPrime.deg, Finsupp.weight_apply, wt, smul_eq_mul]

theorem sig_mono_hom (T : Set L.V) (j : L.MonomialExponent N) :
    IsWeightedHomogeneous wt (sig (O := O) T (monomial j 1)) (LocalDataAtPrime.deg j) := by
  rw [sig, aeval_monomial, map_one, one_mul, deg_eq, Finsupp.weight_apply]
  exact IsWeightedHomogeneous.prod _ _ _ fun x _ => (subPol_isWeightedHomogeneous T x).pow _

theorem eval_subPol_eq_dualY (T : Set L.V) (y : L.Var N → O) (x : L.Var N) : eval y (subPol T x) = DeepTriangularDecomposition.dualUnitriangularPoint T y x := by
  unfold subPol DeepTriangularDecomposition.dualUnitriangularPoint
  split_ifs with h
  · have := congrFun (congrFun (ninv_map_ringHom (eval y) (fun z => X (x.1, z))) x.2.1.2.rev) x.2.1.1.rev
    rw [Matrix.map_apply] at this
    have e : (⇑(eval y) ∘ fun z => (X (x.1, z) : MvPolynomial (L.Var N) O)) = fun z => y (x.1, z) := by
      funext z
      simp
    rw [this, inv_eq, e]
  · exact eval_X _

end WeightSubstitutionPolynomial
end Classicality
end
end
section

open MvPolynomial
open scoped Classical

noncomputable section
namespace Classicality
namespace SubstitutionComposition
open UnipotentMatrixInverse UnipotentInverseHomogeneous DualReversal WeightSubstitutionPolynomial
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E} {N : ℕ}

theorem sig_subPol_of_mem (T : Set L.V) (x : L.Var N) (h : L.pl x.1 ∈ T) : sig (O := O) T (subPol T x) = X x := by
  set Nm := unipotentInverse (fun z => (X (x.1, z) : MvPolynomial (L.Var N) O))
  have h1 := congrFun (congrFun (ninv_map_ringHom (sig (O := O) T).toRingHom (fun z => X (x.1, z))) x.2.1.2.rev) x.2.1.1.rev
  rw [Matrix.map_apply] at h1
  have e1 : ((sig (O := O) T).toRingHom ∘ fun z => (X (x.1, z) : MvPolynomial (L.Var N) O)) =
      fun z => Nm z.1.2.rev z.1.1.rev := by
    funext z
    simp [sig, subPol, h, Nm]
  have e2 : upperUnipotentMatrix (fun z => Nm z.1.2.rev z.1.1.rev) = jt Nm := by
    refine Matrix.ext fun i j => ?_
    simp only [upperUnipotentMatrix, jt, Matrix.of_apply]
    split_ifs with hij hij'
    · rfl
    · subst hij'
      simp [Nm, ninv_apply_diag_eq_one]
    · exact (ninv_apply_eq_zero_of_lt (R := MvPolynomial (L.Var N) O) _ (Fin.rev_lt_rev.2 (lt_of_le_of_ne (not_lt.1 hij) (Ne.symm hij')))).symm
  have e3 : unipotentInverse (fun z => Nm z.1.2.rev z.1.1.rev) = jt (upperUnipotentMatrix fun z => (X (x.1, z) : MvPolynomial (L.Var N) O)) := by
    rw [← inv_eq, e2]
    refine Matrix.inv_eq_left_inv ?_
    rw [← antiTranspose_mul₃, ninv_mul_uniM_eq_one, antiTranspose_one]
  have e4 : subPol (O := O) T x = Nm x.2.1.2.rev x.2.1.1.rev := by simp [subPol, h, Nm]
  rw [e4]
  change (sig (O := O) T).toRingHom (Nm _ _) = _
  rw [h1, e1, e3]
  simp [jt, Fin.rev_rev, UnipotentLowerTriangularUniqueness.uniM_apply_upper]

theorem sig_sig (T : Set L.V) (φ : MvPolynomial (L.Var N) O) : sig T (sig T φ) = φ := by
  have : (sig (O := O) (N := N) T).comp (sig T) = AlgHom.id O _ := by
    refine MvPolynomial.algHom_ext fun x => ?_
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    rw [show sig (O := O) T (X x) = subPol T x from aeval_X _ _]
    by_cases h : L.pl x.1 ∈ T
    · exact sig_subPol_of_mem T x h
    · rw [show subPol (O := O) T x = X x by simp [subPol, h], show sig (O := O) T (X x) = subPol T x from aeval_X _ _]
      simp [subPol, h]
  exact congrFun (congrArg DFunLike.coe this) φ

theorem sub : DeepTriangularDecomposition.Sub := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO N T
  refine ⟨fun j => ⟨(sig T (monomial j (1 : O))).support, fun l => coeff l (sig T (monomial j (1 : O))),
    fun l => CompatibilityTheory.MvPolynomial.mem_support_iff⟩, fun j l hl => ?_, fun j m => ?_,
    fun j y => ?_⟩
  · rw [deg_eq]
    exact sig_mono_hom T j hl
  · have hs := congrArg (coeff m) (sig_sig T (monomial j (1 : O)))
    rw [CompatibilityTheory.MvPolynomial.coeff_monomial] at hs
    rw [← hs]
    have hm : ∀ (l : L.MonomialExponent N) (c : O), sig (O := O) T (monomial l c) = c • sig T (monomial l 1) := by
      intro l c
      rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
    conv_rhs => rw [CompatibilityTheory.MvPolynomial.as_sum (sig (O := O) T (monomial j 1)), map_sum, CompatibilityTheory.MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hm, CompatibilityTheory.MvPolynomial.coeff_smul, smul_eq_mul]
    rfl
  · have := (CompatibilityTheory.MvPolynomial.eval_eq y (sig (O := O) T (monomial j 1))).symm
    refine this.trans ?_
    rw [sig, aeval_monomial, map_one, one_mul, Finsupp.prod, map_prod]
    exact Finset.prod_congr rfl fun x _ => by rw [map_pow, eval_subPol_eq_dualY]
end SubstitutionComposition
end Classicality
end
end
section

open IsLocalRing
open scoped Classical

noncomputable section
namespace Classicality
namespace CoefficientModuleStructure
open InvolutionClasses PhiModuleTheory.AdicSeparatedExtensionality

theorem mod : DeepTriangularDecomposition.Mod := by
  intro B₀ B Δ Δ' Mo _ _ _ _ _ ϖ deg C 𝔞 𝔟 f φ s M M' hB hs hinv hconj hM hM'
  set Φ := substitutionLinearMap deg 𝔞.fin f s
  have hΦ : Function.Involutive Φ := substitutionLinearMap_involutive hs hinv
  set e : M'.X ≃ₗ[B] M.X := (coord hM').trans ((LinearEquiv.ofInvolutive Φ hΦ).trans (coord hM).symm)
  have he : ∀ v, coord hM (e v) = Φ (coord hM' v) := fun v => by
    simp [e, LinearEquiv.ofInvolutive]
  have emb : Function.Injective (fun l : Mo => (⟨l, trivial⟩ : ↥(Set.univ : Set Mo))) :=
    fun a b h => congrArg Subtype.val h
  refine ⟨e, fun δ v => ?_, fun i => ?_⟩
  · show e (M'.act δ v) = M.act (φ δ) (e v)
    symm
    refine act_eq' hB hM fun j r => ?_
    set Fn := (𝔞.fin (deg (j : Mo) + C * r)).toFinset
    have hFn : ∀ l, l ∈ Fn ↔ deg l ≤ deg (j : Mo) + C * r := fun l => by simp [Fn]
    refine ⟨Fn.image fun l => ⟨l, trivial⟩, fun l hl => Finset.mem_image.2 ⟨l, (hFn l).2 hl, rfl⟩, ?_⟩
    rw [Finset.sum_image (fun a _ b _ h => emb h), he, he]
    have hT : ∀ l ∈ cls deg 𝔞.fin (deg (j : Mo)), ∀ m : ↥(Set.univ : Set Mo),
        deg (m : Mo) ≤ deg l + C * r → m ∈ Fn.image fun l => ⟨l, trivial⟩ := fun l hl m hm =>
      Finset.mem_image.2 ⟨m, (hFn m).2 (by rw [(mem_cls deg 𝔞.fin).1 hl] at hm; exact hm), rfl⟩
    have hex : ∀ l, ∃ t : B, l ∈ cls deg 𝔞.fin (deg (j : Mo)) → coord hM' (M'.act δ v) ⟨l, trivial⟩ -
        ∑ m ∈ Fn, f (𝔟.a δ l m) * coord hM' v ⟨m, trivial⟩ = f ϖ ^ r * t := by
      intro l
      by_cases hl : l ∈ cls deg 𝔞.fin (deg (j : Mo))
      · obtain ⟨t, ht⟩ := act_dvd hM' δ v ⟨l, trivial⟩ r _ (hT l hl)
        rw [Finset.sum_image (fun a _ b _ h => emb h)] at ht
        exact ⟨t, fun _ => ht⟩
      · exact ⟨0, fun h => absurd h hl⟩
    choose t ht using hex
    simp only [Φ, substitutionLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    have e1 : ∑ l ∈ cls deg 𝔞.fin (deg (j : Mo)), f (s j l) * coord hM' (M'.act δ v) ⟨l, trivial⟩ =
        ∑ l ∈ cls deg 𝔞.fin (deg (j : Mo)), f (s j l) * ∑ m ∈ Fn, f (𝔟.a δ l m) * coord hM' v ⟨m, trivial⟩ +
        f ϖ ^ r * ∑ l ∈ cls deg 𝔞.fin (deg (j : Mo)), f (s j l) * t l := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl => ?_
      linear_combination f (s j l) * ht l hl
    rw [e1]
    have e2 : ∀ m ∈ Fn, ∑ l ∈ cls deg 𝔞.fin (deg (j : Mo)), f (s j l) * (f (𝔟.a δ l m) * coord hM' v ⟨m, trivial⟩) =
        ∑ l ∈ cls deg 𝔞.fin (deg m), f (𝔞.a (φ δ) j l) * (f (s l m) * coord hM' v ⟨m, trivial⟩) := by
      intro m _
      have h1 := hconj δ j m (cls deg 𝔞.fin (deg m)) (fun l hl => (mem_cls deg 𝔞.fin).2 hl)
      rw [sum_cls hs j (fun l c => c * 𝔟.a δ l m) (fun l => zero_mul _)] at h1
      have h2 := congrArg (fun x => f x * coord hM' v ⟨m, trivial⟩) h1
      simp only [map_sum, map_mul, Finset.sum_mul] at h2
      rw [Finset.sum_congr rfl (fun l _ => (mul_assoc _ _ _).symm),
        Finset.sum_congr rfl (fun l _ => (mul_assoc (f (𝔞.a (φ δ) j l)) _ _).symm)]
      exact h2.symm
    have hA : ∑ l ∈ cls deg 𝔞.fin (deg (j : Mo)), f (s j l) * ∑ m ∈ Fn, f (𝔟.a δ l m) * coord hM' v ⟨m, trivial⟩ =
        ∑ x ∈ Fn, f (𝔞.a (φ δ) j x) * ∑ x1 ∈ cls deg 𝔞.fin (deg x), f (s x x1) * coord hM' v ⟨x1, trivial⟩ := by
      calc _ = ∑ l ∈ cls deg 𝔞.fin (deg (j : Mo)), ∑ m ∈ Fn, f (s j l) * (f (𝔟.a δ l m) * coord hM' v ⟨m, trivial⟩) := by
            simp only [Finset.mul_sum]
        _ = ∑ m ∈ Fn, ∑ l ∈ cls deg 𝔞.fin (deg (j : Mo)), f (s j l) * (f (𝔟.a δ l m) * coord hM' v ⟨m, trivial⟩) :=
            Finset.sum_comm
        _ = ∑ m ∈ Fn, ∑ l ∈ cls deg 𝔞.fin (deg m), f (𝔞.a (φ δ) j l) * (f (s l m) * coord hM' v ⟨m, trivial⟩) :=
            Finset.sum_congr rfl e2
        _ = ∑ l ∈ Fn, ∑ m ∈ cls deg 𝔞.fin (deg l), f (𝔞.a (φ δ) j l) * (f (s l m) * coord hM' v ⟨m, trivial⟩) :=
            Finset.sum_comm' (fun m l => by rw [hFn, hFn, mem_cls, mem_cls]; omega)
        _ = _ := by simp only [Finset.mul_sum]
    rw [hA, add_sub_cancel_left]
    exact dvd_mul_right _ _
  · ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      show e v ∈ M.F i
      rw [mem_F hM]
      intro j
      rw [he]
      exact substitutionLinearMap_mem_pow hs ((mem_F hM').1 hv) j
    · intro hx
      refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
      show e.symm x ∈ M'.F i
      rw [mem_F hM']
      intro j
      have h1 := he (e.symm x)
      erw [e.apply_symm_apply] at h1
      have h2 : coord hM' (e.symm x) = Φ (coord hM x) := by rw [h1, hΦ]
      rw [h2]
      exact substitutionLinearMap_mem_pow hs ((mem_F hM).1 hx) j
end CoefficientModuleStructure
end Classicality
end
end
