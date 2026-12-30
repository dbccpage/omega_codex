import Gln.Reciprocity.RegularWeight.Families.BoundaryCohomology.SplitPrime
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.TrivialCharacter
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.IntermediateStatements
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.SplitPlaces
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LocalParameters
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Reciprocity.RegularWeight.LocalFields.Units.PrincipalUnits
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb Zb Ine Dec GalOver)
open AutomorphyLiftingStatement (Ql Ol)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.GaloisConjugationLemmas
open FramedDeformation.ReSt
theorem mem_gal_bot (g : G) : g ∈ Gal ⊥ := by
  show g ∈ (⊥ : Fld).fixingSubgroup
  rw [IntermediateField.fixingSubgroup_bot]; trivial
theorem gal_anti {M N : Fld} (h : M ≤ N) : Gal N ≤ Gal M := IntermediateField.fixingSubgroup_antitone h
section
variable {Q : Type} [CommGroup Q] {H : Subgroup G} {f : G → Q}
theorem hom_one (hf : AutomorphyLiftingStatement.IsHom H f) : f 1 = 1 := by
  have := hf 1 H.one_mem 1 H.one_mem
  rw [one_mul] at this
  exact mul_left_cancel (a := f 1) (by rw [mul_one]; exact this.symm)
theorem hom_inv (hf : AutomorphyLiftingStatement.IsHom H f) {g : G} (hg : g ∈ H) : f g⁻¹ = (f g)⁻¹ := by
  have := hf g hg g⁻¹ (H.inv_mem hg)
  rw [mul_inv_cancel, hom_one hf] at this
  exact eq_inv_of_mul_eq_one_right this.symm
theorem hom_conj (hf : AutomorphyLiftingStatement.IsHom H f) {t c : G} (ht : t ∈ H) (hc : c ∈ H) : f (t * c * t⁻¹) = f c := by
  rw [hf _ (H.mul_mem ht hc) _ (H.inv_mem ht), hf _ ht _ hc, hom_inv hf ht, mul_comm (f t), mul_assoc,
    mul_inv_cancel, mul_one]
end
section
variable {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] {U : Ultrafilter ℕ} {Sn : ℕ → Set (Pl L)} {N : ℕ}
  {r : (ℕ → G) → GL (Fin N) (Ql l)}
theorem r_one (h : Classicality.IsInternalSequenceRep L U Sn r) : r 1 = 1 := by
  have := h.mul 1 1 (fun n => (Gal L).one_mem) (fun n => (Gal L).one_mem)
  rw [one_mul] at this
  exact mul_left_cancel (a := r 1) (by rw [mul_one]; exact this.symm)
theorem r_conj (h : Classicality.IsInternalSequenceRep L U Sn r) {t c : ℕ → G} (ht : Classicality.IsGaloisSequence L t) (hc : Classicality.IsGaloisSequence L c) :
    r (t * c * t⁻¹) = r t * r c * (r t)⁻¹ := by
  have hti : Classicality.IsGaloisSequence L t⁻¹ := fun n => (Gal L).inv_mem (ht n)
  have h1 := h.mul t t⁻¹ ht hti
  rw [mul_inv_cancel, r_one h] at h1
  rw [h.mul (t * c) t⁻¹ (fun n => (Gal L).mul_mem (ht n) (hc n)) hti, h.mul t c ht hc, eq_inv_of_mul_eq_one_right h1.symm]
end
theorem ultra_const {α : Type} (U : Ultrafilter ℕ) (R : Finset α) (s : ℕ → α) (hs : ∀ n, s n ∈ R) :
    ∃ a ∈ R, ∀ᶠ n in (U : Filter ℕ), s n = a := by
  by_contra hc
  have : ∀ a ∈ R, ∀ᶠ n in (U : Filter ℕ), s n ≠ a := fun a ha =>
    Ultrafilter.eventually_not.2 fun h' => hc ⟨a, ha, h'⟩
  obtain ⟨n, hn⟩ := ((Filter.eventually_all_finset R).2 this).exists
  exact hn (s n) (hs n) rfl
theorem inertiaClosure_le (L : Fld) [NumberField L] (W : Finset (Pl L)) : InertiaClosure L W ≤ Gal L := by
  refine (Subgroup.closure_le _).2 ?_
  rintro h ⟨w, -, P, -, hh⟩
  exact hh.2
theorem conj_split (σ g x : G) : σ * g * x * σ⁻¹ = (σ * g * σ⁻¹) * (σ * x * σ⁻¹) := by group
theorem ultra_norm {l : ℕ} [Fact l.Prime] (a b : Ql l) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := IsUltrametricDist.norm_add_le_max a b
end FramedDeformation.GaloisConjugationLemmas
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb Zb Ine Dec GalOver)
open AutomorphyLiftingStatement (Ql Ol)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.ConjugateFrobeniusValues
open FramedDeformation.ReSt FramedDeformation.GaloisConjugationLemmas
variable {l : ℕ} [Fact l.Prime] {L : Fld} [NumberField L] {U : Ultrafilter ℕ} {Sn : ℕ → Set (Pl L)} {N : ℕ}
  {r : (ℕ → G) → GL (Fin N) (Ql l)} {W : Finset (Pl L)}

theorem conj_mem {g₀ x : G} (hg : ∀ σ : G, σ * g₀ * σ⁻¹ ∈ Gal L) (hx : ∀ σ : G, σ * x * σ⁻¹ ∈ InertiaClosure L W) (σ : G) :
    σ * g₀ * x * σ⁻¹ ∈ Gal L := by
  rw [conj_split]; exact (Gal L).mul_mem (hg _) (inertiaClosure_le L W (hx _))

theorem key_r (h : Classicality.IsInternalSequenceRep L U Sn r) (Mρ Nf : ℕ → Fld) (hN : ∀ n, Gal (Nf n) ≤ Gal (Mρ n))
    (hlim : ∀ a b : ℕ → G, Classicality.IsGaloisSequence L a → Classicality.IsGaloisSequence L b → (∀ᶠ n in (U : Filter ℕ), (a n)⁻¹ * b n ∈ Gal (Mρ n)) → r a = r b)
    (hine : ∀ a h : ℕ → G, Classicality.IsGaloisSequence L a → (∀ n, h n ∈ InertiaClosure L W) → r (a * h) = r a)
    {g₀ x s : G} (hg : ∀ σ : G, σ * g₀ * σ⁻¹ ∈ Gal L) (hx : ∀ σ : G, σ * x * σ⁻¹ ∈ InertiaClosure L W)
    {σ t ψ : ℕ → G} (ht : Classicality.IsGaloisSequence L t) (hσ : ∀ᶠ n in (U : Filter ℕ), σ n = t n * s) (hψ : Classicality.IsGaloisSequence L ψ)
    (hk : ∀ n, (σ n * g₀ * x * (σ n)⁻¹)⁻¹ * ψ n ∈ Gal (Nf n)) :
    r ψ = r t * r (fun _ => s * g₀ * s⁻¹) * (r t)⁻¹ := by
  have ha : Classicality.IsGaloisSequence L fun n => σ n * g₀ * x * (σ n)⁻¹ := fun n => conj_mem hg hx _
  have hc0 : Classicality.IsGaloisSequence L fun _ => s * g₀ * s⁻¹ := fun _ => hg s
  have hc : Classicality.IsGaloisSequence L fun _ => s * g₀ * x * s⁻¹ := fun _ => conj_mem hg hx s
  have e1 : r ψ = r fun n => σ n * g₀ * x * (σ n)⁻¹ :=
    (hlim _ _ ha hψ (Filter.Eventually.of_forall fun n => hN n (hk n))).symm
  have e2 : (r fun n => σ n * g₀ * x * (σ n)⁻¹) = r (t * (fun _ => s * g₀ * x * s⁻¹) * t⁻¹) := by
    refine hlim _ _ ha (fun n => ?_) (hσ.mono fun n hn => ?_)
    · exact (Gal L).mul_mem ((Gal L).mul_mem (ht n) (hc n)) ((Gal L).inv_mem (ht n))
    · show (σ n * g₀ * x * (σ n)⁻¹)⁻¹ * (t n * (s * g₀ * x * s⁻¹) * (t n)⁻¹) ∈ Gal (Mρ n)
      have e : (t n * s * g₀ * x * (t n * s)⁻¹)⁻¹ * (t n * (s * g₀ * x * s⁻¹) * (t n)⁻¹) = 1 := by group
      rw [hn, e]; exact (Gal (Mρ n)).one_mem
  have e4 : (r fun _ => s * g₀ * x * s⁻¹) = r fun _ => s * g₀ * s⁻¹ := by
    have : (fun _ : ℕ => s * g₀ * x * s⁻¹) = (fun _ => s * g₀ * s⁻¹) * (fun _ => s * x * s⁻¹) :=
      funext fun _ => conj_split s g₀ x
    rw [this]; exact hine _ _ hc0 (fun _ => hx s)
  rw [e1, e2, r_conj h ht hc, e4]

theorem key_θ {θ : G → (Ol l)ˣ} (hθ : AutomorphyLiftingStatement.IsHom (Gal L) θ) {Nθ : Fld} (hθN : ∀ g ∈ Gal L, g ∈ Gal Nθ → θ g = 1)
    (Nf : ℕ → Fld) (hN : ∀ n, Gal (Nf n) ≤ Gal Nθ)
    {g₀ x s : G} (hg : ∀ σ : G, σ * g₀ * σ⁻¹ ∈ Gal L) (hx : ∀ σ : G, σ * x * σ⁻¹ ∈ InertiaClosure L W)
    {σ t ψ : ℕ → G} (ht : Classicality.IsGaloisSequence L t) (hσ : ∀ᶠ n in (U : Filter ℕ), σ n = t n * s) (hψ : Classicality.IsGaloisSequence L ψ)
    (hk : ∀ n, (σ n * g₀ * x * (σ n)⁻¹)⁻¹ * ψ n ∈ Gal (Nf n)) :
    ∀ᶠ n in (U : Filter ℕ), θ (ψ n) = θ (s * g₀ * x * s⁻¹) := by
  refine hσ.mono fun n hn => ?_
  have ha := conj_mem hg hx (σ n)
  have hkL : (σ n * g₀ * x * (σ n)⁻¹)⁻¹ * ψ n ∈ Gal L := (Gal L).mul_mem ((Gal L).inv_mem ha) (hψ n)
  have e : ψ n = (σ n * g₀ * x * (σ n)⁻¹) * ((σ n * g₀ * x * (σ n)⁻¹)⁻¹ * ψ n) := by group
  rw [e, hθ _ ha _ hkL, hθN _ hkL (hN n (hk n)), mul_one, hn]
  have e' : t n * s * g₀ * x * (t n * s)⁻¹ = t n * (s * g₀ * x * s⁻¹) * (t n)⁻¹ := by group
  rw [e', hom_conj hθ (ht n) (conj_mem hg hx s)]

theorem key_χ {χ : G → (Ol l)ˣ} (hχ : AutomorphyLiftingStatement.IsHom (Gal ⊥) χ) (hχW : ∀ h ∈ InertiaClosure L W, χ h = 1)
    {e : ℕ → ℕ} {Mχ : ℕ → Fld}
    (hMχ : ∀ n, ∀ h ∈ Gal (Mχ n), ‖(((χ h : (Ol l)ˣ) : Ol l) : Ql l) - 1‖ ≤ ‖(l : Ql l)‖ ^ e n)
    (Nf : ℕ → Fld) (hN : ∀ n, Gal (Nf n) ≤ Gal (Mχ n)) (hOl : IntegerNormLeOne) {g₀ x : G}
    (hx : ∀ σ : G, σ * x * σ⁻¹ ∈ InertiaClosure L W) {σ ψ : ℕ → G}
    (hk : ∀ n, (σ n * g₀ * x * (σ n)⁻¹)⁻¹ * ψ n ∈ Gal (Nf n)) (n : ℕ) :
    ‖(((χ (ψ n) : (Ol l)ˣ) : Ol l) : Ql l) - ((χ g₀ : (Ol l)ˣ) : Ol l)‖ ≤ ‖(l : Ql l)‖ ^ e n := by
  have hk' := hN n (hk n)
  have e1 : ψ n = (σ n * (g₀ * x) * (σ n)⁻¹) * ((σ n * g₀ * x * (σ n)⁻¹)⁻¹ * ψ n) := by group
  have hx1 : x ∈ InertiaClosure L W := by simpa using hx 1
  rw [e1, hχ _ (mem_gal_bot _) _ (mem_gal_bot _), hom_conj hχ (mem_gal_bot _) (mem_gal_bot _),
    hχ _ (mem_gal_bot _) _ (mem_gal_bot _), hχW x hx1, mul_one]
  generalize (σ n * g₀ * x * (σ n)⁻¹)⁻¹ * ψ n = k at hk'
  have h1 : (((χ g₀ * χ k : (Ol l)ˣ) : Ol l) : Ql l) - ((χ g₀ : (Ol l)ˣ) : Ol l) =
      ((χ g₀ : (Ol l)ˣ) : Ol l) * ((((χ k : (Ol l)ˣ) : Ol l) : Ql l) - 1) := by push_cast; ring
  rw [h1, norm_mul]
  calc _ ≤ 1 * ‖(l : Ql l)‖ ^ e n := mul_le_mul (hOl l _) (hMχ n _ hk') (norm_nonneg _) zero_le_one
    _ = _ := one_mul _
end FramedDeformation.ConjugateFrobeniusValues
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb Zb Ine Dec GalOver)
open AutomorphyLiftingStatement (Ql Ol)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.ReC
open FramedDeformation.ReSt FramedDeformation.GaloisConjugationLemmas FramedDeformation.ConjugateFrobeniusValues

theorem unit_ne {l : ℕ} [Fact l.Prime] (u : (Ol l)ˣ) : ((u : Ol l) : Ql l) ≠ 0 := by
  intro h
  exact u.ne_zero (by exact_mod_cast h)

theorem unit_inj {l : ℕ} [Fact l.Prime] {u v : (Ol l)ˣ} (h : ((u : Ol l) : Ql l) = ((v : Ol l) : Ql l)) : u = v :=
  Units.ext (Subtype.ext h)

theorem gen_norm {l : ℕ} [Fact l.Prime] {m : ℕ} (hOl : IntegerNormLeOne) (R : AutomorphyLiftingStatement.Rep m (Ol l)) (g : G) (i j : Fin m) :
    ‖(AutomorphyLiftingStatement.gen R g).val i j‖ ≤ 1 := by
  simpa [AutomorphyLiftingStatement.gen, Matrix.GeneralLinearGroup.map] using hOl l ((R g).val i j)

theorem eig_tw (hES : EigSmul) (hEC : EigConj) {l : ℕ} [Fact l.Prime] {m : ℕ} {A' A C : GL (Fin m) (Ql l)}
    (P : GL (Fin m) (Ql l)) {c : Ql l} (hc : c ≠ 0) (h1 : A'.val = c • A.val) (h2 : A = P * C * P⁻¹) :
    Classicality.eig A'.val = (Classicality.eig C.val).map (c * ·) := by
  rw [h1, hES _ _ c _ hc, h2]; simp only [Units.val_mul]; rw [hEC]

theorem pow_near (hPN : PowNear) (hOl : IntegerNormLeOne) {l : ℕ} [Fact l.Prime] {m N₀ : ℕ} (A : Matrix (Fin m) (Fin m) (Ql l))
    (R : AutomorphyLiftingStatement.Rep m (Ol l)) (g : G) (hA : ∀ a b, ‖A a b - (AutomorphyLiftingStatement.gen R g).val a b‖ < 1)
    (hB : ∀ y ∈ Classicality.eig (AutomorphyLiftingStatement.gen R g).val, ‖y ^ N₀ - 1‖ < 1) : ∀ a ∈ Classicality.eig A, ‖a ^ N₀ - 1‖ < 1 := by
  refine hPN l m N₀ A _ (fun i j => ?_) hA hB
  have e : A i j = (A i j - (AutomorphyLiftingStatement.gen R g).val i j) + (AutomorphyLiftingStatement.gen R g).val i j := by ring
  rw [e]
  exact (ultra_norm _ _).trans (max_le (hA i j).le (gen_norm hOl R g i j))
end FramedDeformation.ReC
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb Zb Ine Dec GalOver)
open AutomorphyLiftingStatement (Ql Ol)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
open ArithmeticGroupCohomology (GLa)
open IwahoriModel (Rank)
namespace FramedDeformation.AuxiliaryPrimeProperties
open FramedDeformation.ReSt FramedDeformation.GaloisConjugationLemmas FramedDeformation.ConjugateFrobeniusValues FramedDeformation.ReC

theorem part2 (hCo : CosetFin) (hCx : ComplexConjNormalizesGalois) (hES : EigSmul) (hEC : EigConj) (hPN : PowNear) (hCr : Cross)
    (hOl : IntegerNormLeOne) [Rank] {l : ℕ} [Fact l.Prime] {E : LocalLiftingRing.Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
    {U : Ultrafilter ℕ} {Λ : Classicality.AuxiliaryLocalData L l q U} {𝒬 : Classicality.GlobalLevelData Λ Rank.r (GLa L Rank.r)} {X : Classicality.GLmLevelInput l E L Λ 𝒬}
    (𝒢 : Classicality.GaloisInput X) {S : Finset (Pl L)} {ix : ∀ n, 𝒬.I n → Pl L × ℕ × Bool} (Θ : Classicality.ThD l L Rank.r) {N₀ : ℕ} {M : Fld}
    {j : ℤ} {ρ' : (ℕ → G) → GL (Fin Rank.r) (Ql l)} (hl : 0 < ‖(l : Ql l)‖ ∧ ‖(l : Ql l)‖ < 1)
    (hU : (U : Filter ℕ) ≤ cofinite) (hG : 𝒢.Ok S ix Θ N₀) (hΘ : Θ.Ok S N₀ M 𝒢.E₀ 𝒢.cx) (hT : Classicality.IsCharacterTwistOnSequences 𝒢 Θ j ρ')
    {x : G} {W : Finset (Pl L)} (hx : ∀ σ : G, σ * x * σ⁻¹ ∈ InertiaClosure L W)
    (hxθ : ∀ σ : G, Θ.θ (σ * 𝒢.g₀ * x * σ⁻¹) * Θ.θ (𝒢.cx * (σ * 𝒢.g₀ * x * σ⁻¹) * 𝒢.cx⁻¹) ≠ 1)
    (hχW : ∀ h ∈ InertiaClosure L W, 𝒢.χ h = 1) {Mρ : ℕ → Fld}
    (hlim : ∀ a b : ℕ → G, Classicality.IsGaloisSequence L a → Classicality.IsGaloisSequence L b → (∀ᶠ n in (U : Filter ℕ), (a n)⁻¹ * b n ∈ Gal (Mρ n)) → 𝒢.ρ a = 𝒢.ρ b)
    (hine : ∀ a h : ℕ → G, Classicality.IsGaloisSequence L a → (∀ n, h n ∈ InertiaClosure L W) → 𝒢.ρ (a * h) = 𝒢.ρ a)
    {Nθ : Fld} (hθN : ∀ g ∈ Gal L, g ∈ Gal Nθ → Θ.θ g = 1) {Mχ : ℕ → Fld}
    (hMχ : ∀ K : ℕ, ∀ h ∈ Gal (Mχ K), ‖(((𝒢.χ h : (Ol l)ˣ) : Ol l) : Ql l) - 1‖ ≤ ‖(l : Ql l)‖ ^ K)
    (Nf : ℕ → Fld) (hNρ : ∀ n, Gal (Nf n) ≤ Gal (Mρ n)) (hNθ : ∀ n, Gal (Nf n) ≤ Gal Nθ)
    (hNχ : ∀ n, Gal (Nf n) ≤ Gal (Mχ (max n (𝒢.c + 1))))
    (hnorm : ∀ n, ∀ g' : G, ∀ h ∈ Gal (Nf n), g' * h * g'⁻¹ ∈ Gal (Nf n))
    (ℓ : ℕ → ℕ) (hℓF : ∀ n (w : Pl L) (φ : G), (ℓ n : 𝓞 L) ∈ w.asIdeal → Classicality.FrAt w φ →
      ∃ σ : G, (σ * (𝒢.g₀ * x)⁻¹ * σ⁻¹)⁻¹ * φ ∈ Gal (Nf n))
    (conv : ∀ n (σ φ : G), (σ * (𝒢.g₀ * x)⁻¹ * σ⁻¹)⁻¹ * φ ∈ Gal (Nf n) →
      (σ * 𝒢.g₀ * x * σ⁻¹)⁻¹ * φ⁻¹ ∈ Gal (Nf n))
    (w : ℕ → Pl L) (φ : ℕ → G) (hwφ : ∀ n, (ℓ n : 𝓞 L) ∈ (w n).asIdeal ∧ Classicality.FrAt (w n) (φ n)) :
    (∀ i, 1 ≤ i → i ≤ 2 * Rank.r → 𝒢.χU (fun n => (φ n)⁻¹) ^ i ≠ 1) ∧ ∀ z ∈ Classicality.eig (ρ' fun n => (φ n)⁻¹).val,
      (∀ y ∈ Classicality.eig (ρ' fun n => (φ n)⁻¹).val, z ≠ 𝒢.χU (fun n => (φ n)⁻¹) * y) ∧
      ∀ y ∈ Classicality.eig (ρ' fun n => 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹).val, ∀ e : ℤ, z * y ≠ (𝒢.χU (fun n => (φ n)⁻¹) ^ e : (Ql l)ˣ) := by
  have hφL : ∀ n, φ n ∈ Gal L := fun n => by obtain ⟨P, -, hP⟩ := (hwφ n).2; exact hP.1
  choose σ hσ using fun n => hℓF n (w n) (φ n) (hwφ n).1 (hwφ n).2
  obtain ⟨R, hR⟩ := hCo L
  choose sf hsR tf htf hst using hR
  obtain ⟨s0, -, hs0⟩ := ultra_const U R (fun n => sf (σ n)) (fun n => hsR _)
  have cxL : ∀ g ∈ Gal L, 𝒢.cx * g * 𝒢.cx⁻¹ ∈ Gal L := hCx L 𝒢.cx hG.base.2.2.2
  have hψ : Classicality.IsGaloisSequence L fun n => (φ n)⁻¹ := fun n => (Gal L).inv_mem (hφL n)
  have hψc : Classicality.IsGaloisSequence L fun n => 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹ := fun n => cxL _ (hψ n)
  have htt : Classicality.IsGaloisSequence L fun n => tf (σ n) := fun n => htf _
  have httc : Classicality.IsGaloisSequence L fun n => 𝒢.cx * tf (σ n) * 𝒢.cx⁻¹ := fun n => cxL _ (htt n)
  have hσ1 : ∀ᶠ n in (U : Filter ℕ), σ n = tf (σ n) * s0 := hs0.mono fun n hn => by rw [← hn]; exact hst _
  have hσ2 : ∀ᶠ n in (U : Filter ℕ), 𝒢.cx * σ n = (𝒢.cx * tf (σ n) * 𝒢.cx⁻¹) * (𝒢.cx * s0) :=
    hσ1.mono fun n hn => by conv_lhs => rw [hn]
                            group
  have hk1 : ∀ n, (σ n * 𝒢.g₀ * x * (σ n)⁻¹)⁻¹ * (φ n)⁻¹ ∈ Gal (Nf n) := fun n => conv n _ _ (hσ n)
  have hk2 : ∀ n, (𝒢.cx * σ n * 𝒢.g₀ * x * (𝒢.cx * σ n)⁻¹)⁻¹ * (𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹) ∈ Gal (Nf n) := fun n => by
    have e : (𝒢.cx * σ n * 𝒢.g₀ * x * (𝒢.cx * σ n)⁻¹)⁻¹ * (𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹) =
      𝒢.cx * ((σ n * 𝒢.g₀ * x * (σ n)⁻¹)⁻¹ * (φ n)⁻¹) * 𝒢.cx⁻¹ := by group
    rw [e]; exact hnorm n _ _ (hk1 n)
  have eρ1 := key_r (ψ := fun n => (φ n)⁻¹) hG.seq Mρ Nf hNρ hlim hine hG.gen.1 hx htt hσ1 hψ hk1
  have eρ2 := key_r (σ := fun n => 𝒢.cx * σ n) (ψ := fun n => 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹) hG.seq Mρ Nf hNρ hlim hine
    hG.gen.1 hx httc hσ2 hψc hk2
  have eθ1 := key_θ (ψ := fun n => (φ n)⁻¹) hΘ.hom.1 hθN Nf hNθ hG.gen.1 hx htt hσ1 hψ hk1
  have eθ2 := key_θ (σ := fun n => 𝒢.cx * σ n) (ψ := fun n => 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹) hΘ.hom.1 hθN Nf hNθ
    hG.gen.1 hx httc hσ2 hψc hk2
  have eχ1 := key_χ (ψ := fun n => (φ n)⁻¹) (e := fun n => max n (𝒢.c + 1)) (Mχ := fun n => Mχ (max n (𝒢.c + 1)))
    hG.chi.1 hχW (fun n => hMχ _) Nf hNχ hOl hx hk1
  have eχ2 := key_χ (σ := fun n => 𝒢.cx * σ n) (ψ := fun n => 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹)
    (e := fun n => max n (𝒢.c + 1)) (Mχ := fun n => Mχ (max n (𝒢.c + 1))) hG.chi.1 hχW (fun n => hMχ _) Nf hNχ hOl hx hk2
  have lim : ∀ ψ' : ℕ → G, Classicality.IsGaloisSequence L ψ' → (∀ n, ‖(((𝒢.χ (ψ' n) : (Ol l)ˣ) : Ol l) : Ql l) -
      ((𝒢.χ 𝒢.g₀ : (Ol l)ˣ) : Ol l)‖ ≤ ‖(l : Ql l)‖ ^ max n (𝒢.c + 1)) →
      ((𝒢.χU ψ' : (Ql l)ˣ) : Ql l) = ((𝒢.χ 𝒢.g₀ : (Ol l)ˣ) : Ol l) := by
    intro ψ' hψ' he
    refine tendsto_nhds_unique (hG.chU ψ' hψ') ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _)
      (fun n => (he n).trans (pow_le_pow_of_le_one (norm_nonneg _) hl.2.le (le_max_left n _))) ?_
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hl.2).mono_left (hU.trans Nat.cofinite_eq_atTop.le)
  have hu1 := lim _ hψ eχ1
  have hu2 := lim _ hψc eχ2
  obtain ⟨n1, hT1, hθ1⟩ := ((hT _ hψ).and eθ1).exists
  obtain ⟨n2, hT2, hθ2⟩ := ((hT _ hψc).and eθ2).exists
  rw [hθ1] at hT1
  rw [hθ2] at hT2
  have hv0 : (((𝒢.χ 𝒢.g₀ : (Ol l)ˣ) : Ol l) : Ql l) ≠ 0 := unit_ne _
  have hc1 := mul_ne_zero (unit_ne (Θ.θ (s0 * 𝒢.g₀ * x * s0⁻¹))) (Units.ne_zero (𝒢.χU (fun n => (φ n)⁻¹) ^ j))
  have hc2 := mul_ne_zero (unit_ne (Θ.θ (𝒢.cx * s0 * 𝒢.g₀ * x * (𝒢.cx * s0)⁻¹)))
    (Units.ne_zero (𝒢.χU (fun n => 𝒢.cx * (φ n)⁻¹ * 𝒢.cx⁻¹) ^ j))
  have E1 := eig_tw hES hEC _ hc1 hT1 eρ1
  have E2 := eig_tw hES hEC _ hc2 hT2 eρ2
  refine ⟨fun i hi1 hi2 he => hG.gen.2.2.1 i hi1 hi2 (unit_inj ?_), fun a ha => ⟨fun b hb hab => ?_, fun b hb e he => ?_⟩⟩
  · have := congrArg Units.val he
    push_cast at this ⊢
    rw [hu1] at this; exact this
  · rw [E1] at ha hb
    obtain ⟨a', ha', rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨b', hb', rfl⟩ := Multiset.mem_map.1 hb
    apply hG.gen.2.2.2 s0 a' ha' b' hb'
    rw [hu1] at hab
    exact mul_left_cancel₀ hc1 (by rw [hab]; ring)
  · rw [E1] at ha
    rw [E2] at hb
    obtain ⟨a', ha', rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨b', hb', rfl⟩ := Multiset.mem_map.1 hb
    have hA := pow_near hPN hOl (𝒢.ρ fun _ => s0 * 𝒢.g₀ * s0⁻¹).val 𝒢.R' (s0 * 𝒢.g₀ * s0⁻¹)
      (by obtain ⟨n0, hn0⟩ := (hG.res.2.2 _ (fun _ => hG.gen.1 s0)).exists; exact hn0)
      (hG.fld _ (hG.gen.1 s0)).1 a' ha'
    have hB := pow_near hPN hOl (𝒢.ρ fun _ => 𝒢.cx * s0 * 𝒢.g₀ * (𝒢.cx * s0)⁻¹).val 𝒢.R' (𝒢.cx * s0 * 𝒢.g₀ * (𝒢.cx * s0)⁻¹)
      (by obtain ⟨n0, hn0⟩ := (hG.res.2.2 _ (fun _ => hG.gen.1 (𝒢.cx * s0))).exists; exact hn0)
      (hG.fld _ (hG.gen.1 (𝒢.cx * s0))).1 b' hb'
    have hV : ‖(((𝒢.χ 𝒢.g₀ : (Ol l)ˣ) : Ol l) : Ql l) ^ N₀ - 1‖ < 1 := by
      have := (hG.fld 𝒢.g₀ (by simpa using hG.gen.1 1)).2; push_cast at this; exact this
    have p1 := congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) (hΘ.hom.2.2 _ (conj_mem hG.gen.1 hx s0))
    have p2 := congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) (hΘ.hom.2.2 _ (conj_mem hG.gen.1 hx (𝒢.cx * s0)))
    push_cast at p1 p2
    have ecx : 𝒢.cx * (s0 * 𝒢.g₀ * x * s0⁻¹) * 𝒢.cx⁻¹ = 𝒢.cx * s0 * 𝒢.g₀ * x * (𝒢.cx * s0)⁻¹ := by group
    have hz1 : ((Θ.θ (s0 * 𝒢.g₀ * x * s0⁻¹) : (Ol l)ˣ) : Ol l) * (((Θ.θ (𝒢.cx * s0 * 𝒢.g₀ * x * (𝒢.cx * s0)⁻¹) :
        (Ol l)ˣ) : Ol l) : Ql l) ≠ 1 := by
      intro h; apply hxθ s0; apply unit_inj; push_cast; rw [ecx]; exact h
    refine hCr l Θ.l₂ N₀ _ a' b' _ (e - 2 * j) hΘ.pr.1 hΘ.pr.2.2.1 hΘ.pr.2.2.2 (by rw [mul_pow, p1, p2, one_mul]) hz1
      hA hB hV hv0 ?_
    rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, hu1, hu2] at he
    have hvj := mul_ne_zero (zpow_ne_zero j hv0) (zpow_ne_zero j hv0)
    apply mul_right_cancel₀ hvj
    rw [← zpow_add₀ hv0, ← zpow_add₀ hv0, show e - 2 * j + (j + j) = e by ring, ← he, zpow_add₀ hv0]
    ring
end FramedDeformation.AuxiliaryPrimeProperties
end
end
section

open ChangeOfWeight Filter NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld G Gal Qb Zb Ine Dec GalOver)
open AutomorphyLiftingStatement (Ql Ol)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.ReD
open FramedDeformation.ReSt FramedDeformation.GaloisConjugationLemmas FramedDeformation.ConjugateFrobeniusValues FramedDeformation.ReC FramedDeformation.AuxiliaryPrimeProperties

theorem asm (hConeSelectionStatement : Pick) (hX : XEx) (hCI : CharacterUnramifiedAwayFromEll) (hOff : PlaceNotOverOtherPrime) (hFr : FrobEx) (hCF : ContFin) (hNE : NormEx)
    (hCo : CosetFin) (hCx : ComplexConjNormalizesGalois) (hSW : PlacesOverSplitPrimeInCM) (hSL : SeqLim) (hES : EigSmul) (hEC : EigConj) (hPN : PowNear)
    (hCr : Cross) (hWN : PowNotDvdSqSubOneOfCongr) (hOl : IntegerNormLeOne) (hLN : PrimeNormMemIoo) (hPU : PrimeUnder) : Classicality.T.EllEx := by
  intro _ l _ E L _ _ q U Λ 𝒬 X 𝒢 S ix Θ N₀ M Sn j ρ' hU hΛ hS hG hΘ hT bad
  have hl := hLN l
  obtain ⟨hcq, hOv, -, hr⟩ := hΘ.pl
  obtain ⟨r, hrp, hrq⟩ := hPU L Θ.q₂
  obtain ⟨hrl, hrs, hrS, hrI⟩ := hr r hrp hrq
  obtain ⟨x, W, hWr, hx, hxθ⟩ := hX l L Θ.l₂ Θ.θ Θ.q₂ Θ.Q₂ 𝒢.g₀ 𝒢.cx r hΘ.pr.1 hG.base.2.2.2 hcq hOv hrp hrq hrs
    (fun P hP hrP => (hrI P hP hrP).trans inf_le_left) hΘ.hom.1 hΘ.hom.2.2 hΘ.unr hΘ.ram hG.gen.1
  have hχW : ∀ h ∈ InertiaClosure L W, 𝒢.χ h = 1 := by
    intro h hh
    unfold InertiaClosure at hh
    refine Subgroup.closure_induction (p := fun h _ => 𝒢.χ h = 1) ?_ ?_ ?_ ?_ hh
    · rintro g ⟨w, hw, P, hP, hg⟩
      exact hCI l L 𝒢.χ r w P hG.chi.1 hG.chi.2.2 hrp hrl (hWr w hw) hP g hg
    · exact hom_one hG.chi.1
    · intro a b _ _ ha hb; rw [hG.chi.1 a (mem_gal_bot a) b (mem_gal_bot b), ha, hb, one_mul]
    · intro a _ ha; rw [hom_inv hG.chi.1 (mem_gal_bot a), ha, inv_one]
  have hWS : ∀ w ∈ W, ∀ᶠ n in (U : Filter ℕ), w ∉ ({w | w ∈ S ∨ ∃ i, w = Λ.w n i} : Set (Pl L)) := by
    intro w hw
    have h1 : w ∉ S := fun h => hrS w h (hWr w hw)
    have h2 : ∀ᶠ n in (U : Filter ℕ), ∀ i, Λ.w n i ≠ w := Filter.eventually_all.2 fun i => hΛ i w
    refine h2.mono fun n hn h => ?_
    rcases h with h | ⟨i, hi⟩
    · exact h1 h
    · exact hn i hi.symm
  obtain ⟨Mρ, hMfd, hlim, hine⟩ := hSL l L U _ _ 𝒢.ρ W hU hG.seq hWS
  obtain ⟨Nθ, hNθfd, hθN⟩ := hΘ.hom.2.1
  choose Mχ hMχfd hMχ using hCF l 𝒢.χ hG.chi.1 hG.chi.2.1
  have hFfd : ∀ n, FiniteDimensional ℚ ((Mρ n ⊔ L ⊔ Nθ ⊔ Mχ (max n (𝒢.c + 1)) : Fld)) := fun n => by
    haveI := hMfd n; haveI := hMχfd (max n (𝒢.c + 1)); haveI := hNθfd; infer_instance
  choose Nf hNffd hNfG hNfle using fun n => hNE _ (hFfd n)
  have hNρ : ∀ n, Gal (Nf n) ≤ Gal (Mρ n) := fun n => gal_anti ((le_sup_left.trans (le_sup_left.trans le_sup_left)).trans (hNfle n))
  have hNL : ∀ n, L ≤ Nf n := fun n => (le_sup_right.trans (le_sup_left.trans le_sup_left)).trans (hNfle n)
  have hNθ : ∀ n, Gal (Nf n) ≤ Gal Nθ := fun n => gal_anti ((le_sup_right.trans le_sup_left).trans (hNfle n))
  have hNχ : ∀ n, Gal (Nf n) ≤ Gal (Mχ (max n (𝒢.c + 1))) := fun n => gal_anti (le_sup_right.trans (hNfle n))
  have hnorm : ∀ n, ∀ g' : G, ∀ h ∈ Gal (Nf n), g' * h * g'⁻¹ ∈ Gal (Nf n) :=
    fun n g' h hh => (hNfG n).2 g' (mem_gal_bot g') h hh
  have hg : ∀ σ : G, σ * (𝒢.g₀ * x)⁻¹ * σ⁻¹ ∈ Gal L := fun σ => by
    have e : σ * (𝒢.g₀ * x)⁻¹ * σ⁻¹ = (σ * 𝒢.g₀ * x * σ⁻¹)⁻¹ := by group
    rw [e]; exact (Gal L).inv_mem (conj_mem hG.gen.1 hx σ)
  have conv : ∀ n (σ φ : G), (σ * (𝒢.g₀ * x)⁻¹ * σ⁻¹)⁻¹ * φ ∈ Gal (Nf n) →
      (σ * 𝒢.g₀ * x * σ⁻¹)⁻¹ * φ⁻¹ ∈ Gal (Nf n) := by
    intro n σ φ h
    have e : (σ * 𝒢.g₀ * x * σ⁻¹)⁻¹ * φ⁻¹ = (σ * (𝒢.g₀ * x)⁻¹ * σ⁻¹) * ((σ * (𝒢.g₀ * x)⁻¹ * σ⁻¹)⁻¹ * φ)⁻¹ *
        (σ * (𝒢.g₀ * x)⁻¹ * σ⁻¹)⁻¹ := by group
    rw [e]; exact hnorm n _ _ ((Gal (Nf n)).inv_mem h)
  choose ℓ hℓp hℓT hℓs hℓS hℓF using fun n => hConeSelectionStatement L (Nf n) (𝒢.g₀ * x)⁻¹ (insert l (bad n)) (Sn n) (hNffd n) (hNfG n) (hNL n) hg
  have hℓl : ∀ n, ℓ n ≠ l := fun n h => hℓT n (h ▸ Finset.mem_insert_self _ _)
  have hv1 : ‖(((𝒢.χ 𝒢.g₀ : (Ol l)ˣ) : Ol l) : Ql l)‖ ≤ 1 := hOl l _
  refine ⟨ℓ, fun n => ⟨hℓp n, fun h => hℓT n (Finset.mem_insert_of_mem h), hℓs n, fun w hw => ?_⟩, fun w φ hwφ => ?_⟩
  · obtain ⟨hcw, hsw, hnw⟩ := hSW L 𝒢.E₀ (ℓ n) w hG.base.1 (hℓp n) (hℓs n) hw
    refine ⟨fun h => hℓS n w h hw, hcw, hsw, ?_⟩
    rw [hnw]
    obtain ⟨φ, hφ⟩ := hFr L w
    obtain ⟨σ, hσ⟩ := hℓF n w φ hw hφ
    have hφχ := hG.chi.2.2 w φ (hOff L l (ℓ n) w (Fact.out) (hℓp n) (hℓl n) hw) hφ
    rw [hnw] at hφχ
    have hk := key_χ (W := W) (ψ := fun _ => φ⁻¹) (σ := fun _ => σ) (e := fun _ => max n (𝒢.c + 1))
      (Mχ := fun _ => Mχ (max n (𝒢.c + 1))) hG.chi.1 hχW (fun _ => hMχ _) (fun _ => Nf n) (fun _ => hNχ n) hOl hx
      (fun _ => conv n σ φ hσ) 0
    have hφχ' : (((𝒢.χ φ⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = (ℓ n : Ql l) := by rw [hφχ]; push_cast; rfl
    rw [hφχ'] at hk
    have hv2 : ‖(l : Ql l)‖ ^ (𝒢.c + 1) < ‖(((𝒢.χ 𝒢.g₀ : (Ol l)ˣ) : Ol l) : Ql l) ^ 2 - 1‖ := by
      have := hG.gen.2.1; push_cast at this; exact this
    refine hWN l 𝒢.c (ℓ n) _ (hℓp n).pos hv2 hv1 ?_
    rw [norm_sub_rev]
    exact hk.trans (pow_le_pow_of_le_one (norm_nonneg _) hl.2.le (le_max_right _ _))
  · exact part2 hCo hCx hES hEC hPN hCr hOl 𝒢 Θ hl hU hG hΘ hT hx hxθ hχW hlim hine hθN hMχ Nf hNρ hNθ hNχ hnorm ℓ
      (fun n => hℓF n) conv w φ hwφ
end FramedDeformation.ReD
end
end
section
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Pointwise
noncomputable section
namespace FramedDeformation
namespace ChebotarevSplitPrimeChoice

theorem conj_frob {N : Fld} (hn : IsGaloisOverRat₂ N) {g φ₀ : G} {p : ℕ} {P : Ideal Zb} [hP : P.IsMaximal]
    (hp : p.Prime) (hpP : (p : Zb) ∈ P) (hF : ∀ x : Zb, φ₀ • x - x ^ p ∈ P) (hg : φ₀⁻¹ * g ∈ Gal N)
    (hI : Ine P ≤ Gal N) (P' : Ideal Zb) [hP' : P'.IsMaximal] (hpP' : (p : Zb) ∈ P') (φ : G)
    (hφ : ∀ x : Zb, φ • x - x ^ p ∈ P') : ∃ τ : G, (τ * g * τ⁻¹)⁻¹ * φ ∈ Gal N := by
  obtain ⟨τ, rfl⟩ := same_bot hp hP hP' hpP hpP'
  set ψ := τ⁻¹ * φ * τ with hψ
  have h1 : ∀ x : Zb, ψ • x - x ^ p ∈ P := fun x => by
    have := hφ (τ • x)
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow', inv_smul_smul] at this
    simpa [hψ, mul_smul] using this
  have hD : φ₀⁻¹ ∈ Dec P := by
    have := nf ⊥
    refine inv_mem (frob_Dec (k := ⊥) ⟨Gal_bot _, fun x => ?_⟩)
    rw [card_bot hp hP hpP]; exact hF x
  have h2 : φ₀⁻¹ * ψ ∈ Ine P := mem_Ine.2 fun x => by
    have h3 : φ₀⁻¹ • (φ₀ • x - ψ • x) ∈ P :=
      (smul_mem_iff_of_Dec hD _).2 (by simpa using P.sub_mem (hF x) (h1 x))
    rw [smul_sub, inv_smul_smul, ← mul_smul] at h3
    simpa using P.neg_mem h3
  refine ⟨τ, ?_⟩
  have h4 : g⁻¹ * ψ ∈ Gal N := by
    have := mul_mem (inv_mem hg) (hI h2)
    simpa [mul_assoc] using this
  have := hn τ _ h4
  simpa [hψ, mul_assoc] using this

theorem pick_main : FramedDeformation.ReSt.Pick := by
  intro L _ N g T S' hfd hGo hLN hg
  have : FiniteDimensional ℚ N := hfd
  have hn : IsGaloisOverRat₂ N := fun σ h hh => hGo.2 σ (Gal_bot σ) h hh
  have hc : ChebDen := WeilDeligneTheory.chebDen ClassFieldsTheory.chebotarev_holds₂
  have d1 : HasDirichletDensityOne Set.univ := AutomorphicRepresentationsGL.dens_univ ClassFieldsTheory.chebotarev_holds₂
  obtain ⟨p, hp, -, -, hlt, hU, P, hP, hpP, φ₀, hF, hφ⟩ :=
    pick hc hfd hn g d1 d1 (T.sup id + S'.sup fun w => Ideal.absNorm w.asIdeal)
  have hF' : ∀ x : Zb, φ₀ • x - x ^ p ∈ P := fun x => by
    have := hF.2 x; rwa [card_bot hp hP hpP] at this
  have hGN : Gal N ≤ Gal L := Gal_anti hLN
  have hD : ∀ P' : Ideal Zb, P'.IsMaximal → (p : Zb) ∈ P' → Dec P' ≤ Gal L := by
    intro P' hP' hpP' x hx
    have := nf ⊥
    obtain ⟨φ, hφf⟩ := exists_frob ⊥ P'
    have hφ' : ∀ y : Zb, φ • y - y ^ p ∈ P' := fun y => by
      have := hφf.2 y; rwa [card_bot hp hP' hpP'] at this
    obtain ⟨τ, hτ⟩ := conj_frob hn hp hpP hF' hφ (hU P hP hpP) P' hpP' φ hφ'
    have hφL : φ ∈ Gal L := by
      simpa only [mul_inv_cancel_left] using mul_mem (hg τ) (hGN hτ)
    obtain ⟨j, i, hi, n, hnN, rfl⟩ := cyc N bot_le hφf (Gal_bot x) hx
    exact mul_mem (mul_mem (pow_mem hφL j) (hGN (hU P' hP' hpP' hi.1))) (hGN hnN)
  have hsc : MiddleDegreeVanishing.SplitsCompletelyIn L p := fun w hw => by
    obtain ⟨P', hP', rfl⟩ := CharactersWithLocalConditions.exists_over w
    have hpP' : (p : Zb) ∈ P' := (nat_mem_under L P' p).1 hw
    obtain ⟨a, b⟩ := UnitaryShimuraModels.GenericFibreUniqueness.deg_one L P' (hD P' hP' hpP') hp hpP'
    exact ⟨a, b⟩
  refine ⟨p, hp, fun hT => ?_, hsc, fun w hw hpw => ?_, ?_⟩
  · have := Finset.le_sup (f := id) hT
    simp only [id] at this
    omega
  · have h1 : Ideal.absNorm w.asIdeal = p := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact (hsc w hpw).1
    have h2 := Finset.le_sup (f := fun w : AdelicSymplecticBasics.Pl L => Ideal.absNorm w.asIdeal) hw
    omega
  · rintro w φ hpw ⟨P'', ⟨hP'', hu⟩, hfr⟩
    have hpP'' : (p : Zb) ∈ P'' := (nat_mem_under L P'' p).1 (by rw [hu]; exact hpw)
    have hφ' : ∀ y : Zb, φ • y - y ^ p ∈ P'' := fun y => by
      have := hfr.2 y; rwa [hu, (hsc w hpw).1] at this
    exact conj_frob hn hp hpP hF' hφ (hU P hP hpP) P'' hpP'' φ hφ'

end ChebotarevSplitPrimeChoice
end FramedDeformation
end
end
section
namespace FramedDeformation.ReSt

theorem pick_holds : FramedDeformation.ReSt.Pick := FramedDeformation.ChebotarevSplitPrimeChoice.pick_main

theorem placesOverSplitPrimeInCM_holds : FramedDeformation.ReSt.PlacesOverSplitPrimeInCM := FramedDeformation.PlacesOverSplitPrime.placesOverSplitPrimeInCM_main

end FramedDeformation.ReSt

end
section

open NumberField IsDedekindDomain
open scoped Pointwise
open CharactersWithLocalConditions (Fld G Gal Qb Zb Ine Dec)

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.ComplexConjugationElement

theorem complexConj_mul_self₇ {cx : G} (h : AutomorphicRepresentationsGL.IsCx cx) : cx * cx = 1 := by
  obtain ⟨φ, hφ⟩ := h
  ext z
  rw [AlgEquiv.mul_apply, AlgEquiv.one_apply]
  apply φ.injective
  rw [hφ, hφ]
  simp

theorem complexConj_inv₃ {cx : G} (h : AutomorphicRepresentationsGL.IsCx cx) : cx⁻¹ = cx :=
  (inv_eq_of_mul_eq_one_right (complexConj_mul_self₇ h))

theorem isCx_apply_mem_cmField (L : Fld) [NumberField L] [IsCMField L] {cx : G} (h : AutomorphicRepresentationsGL.IsCx cx) :
    ∀ x ∈ L, cx x ∈ L := by
  obtain ⟨κ, hκ⟩ := ArtinSatoTate.Cl.exists_conj L (Or.inr inferInstance)
  obtain ⟨φ, hφ⟩ := h
  intro x hx
  have e : cx x = ((κ ⟨x, hx⟩ : L) : Qb) := by
    apply φ.injective
    rw [hφ]
    have := hκ (φ.comp (algebraMap L Qb)) ⟨x, hx⟩
    simpa using this
  rw [e]; exact (κ _).2

theorem complexConj_conj_mem_gal₅ (L : Fld) [NumberField L] [IsCMField L] {cx : G} (h : AutomorphicRepresentationsGL.IsCx cx) :
    ∀ g ∈ Gal L, cx * g * cx⁻¹ ∈ Gal L := by
  intro g hg
  rw [CharactersWithLocalConditions.mem_Gal] at hg ⊢
  intro x hx
  rw [complexConj_inv₃ h, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hg _ (isCx_apply_mem_cmField L h x hx), ← AlgEquiv.mul_apply,
    complexConj_mul_self₇ h, AlgEquiv.one_apply]

theorem complexConj_not_mem_gal₃ (L : Fld) [NumberField L] [IsCMField L] {cx : G} (h : AutomorphicRepresentationsGL.IsCx cx) : cx ∉ Gal L := by
  intro hc
  obtain ⟨φ, hφ⟩ := h
  apply IsTotallyComplex.complexEmbedding_not_isReal (φ.comp (algebraMap L Qb))
  rw [ComplexEmbedding.isReal_iff]
  ext x
  have hx : cx (x : Qb) = x := CharactersWithLocalConditions.mem_Gal.1 hc x x.2
  rw [ComplexEmbedding.conjugate_coe_eq]
  simp only [RingHom.comp_apply, IntermediateField.algebraMap_apply]
  rw [← hφ, hx]

end FramedDeformation.ComplexConjugationElement

end
end
section

open NumberField IsDedekindDomain
open scoped Pointwise
open CharactersWithLocalConditions (Fld G Gal Qb Zb Ine Dec)
open AutomorphyLiftingStatement (Ql Ol)
open AdelicSymplecticBasics (Pl)

open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace FramedDeformation.DecompositionHomList

theorem dec_le (L : Fld) [NumberField L] {r : ℕ} (hr : r.Prime) (hs : MiddleDegreeVanishing.SplitsCompletelyIn L r) (P : Ideal Zb)
    (hP : P.IsMaximal) (hrP : (r : Zb) ∈ P) (hI : Ine P ≤ Gal L) : Dec P ≤ Gal L := by
  haveI := hP
  have he : (P.under (𝓞 L)).ramificationIdx (𝓞 ℚ) = 1 :=
    (CharactersWithLocalConditions.dict ℚ L P).1.2 (by rw [CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal]; exact inf_le_left.trans hI)
  set w : HeightOneSpectrum (𝓞 L) := CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L P with hw
  have hrw : (r : 𝓞 L) ∈ w.asIdeal := (CharactersWithLocalConditions.nat_mem_under L P r).2 hrP
  have hcard := (hs w hrw).1
  let v : HeightOneSpectrum (𝓞 ℚ) := ⟨w.asIdeal.under (𝓞 ℚ), inferInstance, fun h => by
    have h1 : (r : 𝓞 ℚ) ∈ w.asIdeal.under (𝓞 ℚ) := by simpa [Ideal.under, Ideal.mem_comap] using hrw
    rw [h] at h1
    exact hr.ne_zero (by exact_mod_cast Ideal.mem_bot.1 h1)⟩
  have hrv : (r : 𝓞 ℚ) ∈ v.asIdeal := by
    change _ ∈ w.asIdeal.under (𝓞 ℚ)
    simpa [Ideal.under, Ideal.mem_comap] using hrw
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have h := Ideal.absNorm_pow_inertiaDeg (R := 𝓞 ℚ) v.asIdeal w.asIdeal
  rw [UnitaryShimuraModels.GenericFibreUniqueness.rat_norm v hr hrv, AutomorphicTensorProduct.absNorm_eq_card, hcard] at h
  have hf : w.asIdeal.inertiaDeg (𝓞 ℚ) = 1 :=
    Nat.pow_right_injective hr.two_le (h.trans (pow_one r).symm)
  have hd := (CharactersWithLocalConditions.dict ℚ L P).2.1 ⟨he, hf⟩
  rw [CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal] at hd
  intro g hg
  exact hd ⟨hg, fun x => g.commutes x⟩

end FramedDeformation.DecompositionHomList

namespace FramedDeformation.DecompositionHomList

theorem max_smul (g : G) {P : Ideal Zb} (hP : P.IsMaximal) : (g • P).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb g)

theorem nat_smul (g : G) {P : Ideal Zb} {n : ℕ} (h : (n : Zb) ∈ P) : (n : Zb) ∈ g • P := by
  have := Ideal.smul_mem_pointwise_smul g _ _ h
  rwa [show g • (n : Zb) = n from map_natCast (MulSemiringAction.toRingHom G Zb g) n] at this

theorem conj_mem_inertia_smul₈ {P : Ideal Zb} {g h : G} (hh : h ∈ Ine P) : g * h * g⁻¹ ∈ Ine (g • P) :=
  AutomorphyLiftingStatement.mem_Ine_smul.2 (by simpa [mul_assoc] using hh)

theorem hom_one {l : ℕ} [Fact l.Prime] {H : Subgroup G} {θ : G → (Ol l)ˣ} (hθ : AutomorphyLiftingStatement.IsHom H θ) : θ 1 = 1 := by
  have h := hθ 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h
  exact mul_eq_left.mp h.symm

theorem hom_conj {l : ℕ} [Fact l.Prime] {H : Subgroup G} {θ : G → (Ol l)ˣ} (hθ : AutomorphyLiftingStatement.IsHom H θ) {g h : G}
    (hg : g ∈ H) (hh : h ∈ H) : θ (g * h * g⁻¹) = θ h := by
  rw [hθ _ (mul_mem hg hh) _ (inv_mem hg), hθ _ hg _ hh]
  have : θ g * θ g⁻¹ = 1 := by rw [← hθ _ hg _ (inv_mem hg), mul_inv_cancel, hom_one hθ]
  rw [mul_right_comm, this, one_mul]

theorem finite_placesOver (L : Fld) [NumberField L] {r : ℕ} (hr : r ≠ 0) :
    {w : Pl L | (r : 𝓞 L) ∈ w.asIdeal}.Finite := by
  have h0 : Ideal.span {(r : 𝓞 L)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact_mod_cast hr
  refine (Ideal.finite_factors h0).subset fun w hw => ?_
  show w.asIdeal ∣ _
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hw

def PlacesOverFinset (L : Fld) [NumberField L] {r : ℕ} (hr : r ≠ 0) : Finset (Pl L) := (finite_placesOver L hr).toFinset

theorem mem_placesOverFinset {L : Fld} [NumberField L] {r : ℕ} (hr : r ≠ 0) (w : Pl L) :
    w ∈ PlacesOverFinset L hr ↔ (r : 𝓞 L) ∈ w.asIdeal := Set.Finite.mem_toFinset _

end FramedDeformation.DecompositionHomList

namespace FramedDeformation.DecompositionHomList

theorem val (L : Fld) [NumberField L] {l : ℕ} [Fact l.Prime] {r : ℕ} (θ : G → (Ol l)ˣ) (q₂ : Pl L)
    (Q₂ : Ideal Zb) (hr : r.Prime) (hq : TameTaylorWilesSystems.Ov q₂ Q₂) (hrq : (r : 𝓞 L) ∈ q₂.asIdeal) (hs : MiddleDegreeVanishing.SplitsCompletelyIn L r)
    (hI : ∀ P : Ideal Zb, P.IsMaximal → (r : Zb) ∈ P → Ine P ≤ Gal L) (hθ : AutomorphyLiftingStatement.IsHom (Gal L) θ)
    (hw : ∀ (w : Pl L) P, w ≠ q₂ → TameTaylorWilesSystems.Ov w P → ∀ g ∈ Ine P ⊓ Gal L, θ g = 1) {h : G} (hh : h ∈ Ine Q₂)
    (g : G) : g * h * g⁻¹ ∈ FramedDeformation.ReSt.InertiaClosure L (PlacesOverFinset L hr.ne_zero) ∧ g * h * g⁻¹ ∈ Gal L ∧
      θ (g * h * g⁻¹) = if g ∈ Gal L then θ h else 1 := by
  have hQm := hq.1
  haveI := hQm
  have hrQ : (r : Zb) ∈ Q₂ := (CharactersWithLocalConditions.nat_mem_under L Q₂ r).1 (by rw [hq.2]; exact hrq)
  have hgm : (g • Q₂).IsMaximal := max_smul g hQm
  haveI := hgm
  have hrg : (r : Zb) ∈ g • Q₂ := nat_smul g hrQ
  have hu : g * h * g⁻¹ ∈ Ine (g • Q₂) := conj_mem_inertia_smul₈ hh
  have huL : g * h * g⁻¹ ∈ Gal L := hI _ hgm hrg hu
  refine ⟨Subgroup.subset_closure ⟨CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L (g • Q₂), (mem_placesOverFinset hr.ne_zero _).2 ((CharactersWithLocalConditions.nat_mem_under L _ r).2 hrg),
    g • Q₂, ⟨hgm, rfl⟩, hu, huL⟩, huL, ?_⟩
  split_ifs with hg
  · exact hom_conj hθ hg (hI _ hQm hrQ hh)
  · refine hw (CharactersWithLocalConditions.placeUnderMaximalIdeal₃ L (g • Q₂)) (g • Q₂) ?_ ⟨hgm, rfl⟩ _ ⟨hu, huL⟩
    intro he
    have hu2 : Q₂.under (𝓞 L) = (g • Q₂).under (𝓞 L) :=
      hq.2.trans (congrArg HeightOneSpectrum.asIdeal he).symm
    obtain ⟨τ, hτ, e⟩ := CharactersWithLocalConditions.trans_primes L Q₂ (g • Q₂) hu2
    have hd : τ⁻¹ * g ∈ Dec Q₂ := by
      rw [CharactersWithLocalConditions.mem_Dec, mul_smul, e, inv_smul_smul]
    have := dec_le L hr hs Q₂ hQm hrQ (hI _ hQm hrQ) hd
    exact hg (by simpa using mul_mem hτ this)

theorem hom_list {l : ℕ} [Fact l.Prime] {H : Subgroup G} {θ : G → (Ol l)ˣ} (hθ : AutomorphyLiftingStatement.IsHom H θ) :
    ∀ s : List G, (∀ a ∈ s, a ∈ H) → θ s.prod = (s.map θ).prod
  | [], _ => by simp [hom_one hθ]
  | a :: s, hs => by
    rw [List.prod_cons, List.map_cons, List.prod_cons,
      hθ _ (hs a List.mem_cons_self) _ (H.list_prod_mem fun b hb => hs b (List.mem_cons_of_mem a hb)),
      hom_list hθ s fun b hb => hs b (List.mem_cons_of_mem a hb)]

end FramedDeformation.DecompositionHomList

end
end
section

open NumberField
open scoped Pointwise Classical
open CharactersWithLocalConditions (Fld G Gal Qb Zb Ine Dec)
open AutomorphyLiftingStatement (Ql Ol)
open AdelicSymplecticBasics (Pl)

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace FramedDeformation.ConjugationCosetElement

variable {H : Subgroup G}

def kc (H : Subgroup G) (σ : G) : G ⧸ H := QuotientGroup.mk σ⁻¹

theorem rightCosetClass_eq_iff {σ σ' : G} : kc H σ = kc H σ' ↔ σ * σ'⁻¹ ∈ H := by
  unfold kc; rw [QuotientGroup.eq, inv_inv]

def rep (q : G ⧸ H) : G := (Quotient.out q)⁻¹

theorem rightCosetClass_rep (q : G ⧸ H) : kc H (rep q) = q := by
  unfold kc rep; rw [inv_inv]; exact QuotientGroup.out_eq' q

theorem kc_mul_left_congr {cx σ σ' : G} (hcn : ∀ g ∈ H, cx * g * cx⁻¹ ∈ H) (h : kc H σ = kc H σ') :
    kc H (cx * σ) = kc H (cx * σ') := by
  rw [rightCosetClass_eq_iff] at h ⊢
  have e : cx * σ * (cx * σ')⁻¹ = cx * (σ * σ'⁻¹) * cx⁻¹ := by group
  rw [e]; exact hcn _ h

theorem kc_mul_mul_of_involution {cx : G} (hcs : cx * cx = 1) (σ : G) : kc H (cx * (cx * σ)) = kc H σ := by
  rw [← mul_assoc, hcs, one_mul]

theorem kc_ne_kc_mul_of_not_mem {cx : G} (hcH : cx ∉ H) (σ : G) : kc H σ ≠ kc H (cx * σ) := by
  rw [Ne, rightCosetClass_eq_iff]; intro h; apply hcH
  have e : σ * (cx * σ)⁻¹ = cx⁻¹ := by group
  rw [e] at h; simpa using inv_mem h

def fv {l : ℕ} [Fact l.Prime] (θ : G → (Ol l)ˣ) (g₀ cx σ : G) : (Ol l)ˣ :=
  θ (σ * g₀ * σ⁻¹) * θ ((cx * σ) * g₀ * (cx * σ)⁻¹)

theorem fv_congr_of_kc_eq {l : ℕ} [Fact l.Prime] {θ : G → (Ol l)ˣ} {g₀ cx : G} (hθ : AutomorphyLiftingStatement.IsHom H θ)
    (hg₀ : ∀ σ : G, σ * g₀ * σ⁻¹ ∈ H) (hcn : ∀ g ∈ H, cx * g * cx⁻¹ ∈ H) {σ σ' : G}
    (h : kc H σ = kc H σ') : fv θ g₀ cx σ = fv θ g₀ cx σ' := by
  rw [rightCosetClass_eq_iff] at h
  have e1 : σ * g₀ * σ⁻¹ = (σ * σ'⁻¹) * (σ' * g₀ * σ'⁻¹) * (σ * σ'⁻¹)⁻¹ := by group
  have e2 : (cx * σ) * g₀ * (cx * σ)⁻¹ = (cx * (σ * σ'⁻¹) * cx⁻¹) * ((cx * σ') * g₀ * (cx * σ')⁻¹) *
      (cx * (σ * σ'⁻¹) * cx⁻¹)⁻¹ := by group
  unfold fv
  rw [e1, e2, DecompositionHomList.hom_conj hθ h (hg₀ σ'), DecompositionHomList.hom_conj hθ (hcn _ h) (hg₀ _)]

theorem fv_mul_left_of_involution {l : ℕ} [Fact l.Prime] {θ : G → (Ol l)ˣ} {g₀ cx : G} (hcs : cx * cx = 1) (σ : G) :
    fv θ g₀ cx (cx * σ) = fv θ g₀ cx σ := by
  unfold fv; rw [← mul_assoc cx cx σ, hcs, one_mul, mul_comm]

def xe (T : Finset (G ⧸ H)) (h : G) : G := (T.toList.map fun q => (rep q)⁻¹ * h * rep q).prod

theorem conj_prod_conjugates (T : Finset (G ⧸ H)) (h σ : G) : σ * xe T h * σ⁻¹ =
    (T.toList.map fun q => (σ * (rep q)⁻¹) * h * (σ * (rep q)⁻¹)⁻¹).prod := by
  have e : σ * xe T h * σ⁻¹ = MulAut.conj σ (xe T h) := rfl
  rw [e, xe, map_list_prod, List.map_map]
  congr 1

end FramedDeformation.ConjugationCosetElement

end
end
section

open NumberField
open scoped Pointwise Classical
open CharactersWithLocalConditions (Fld G Gal Qb Zb Ine Dec)
open AutomorphyLiftingStatement (Ql Ol)
open AdelicSymplecticBasics (Pl)
open FramedDeformation.ConjugationCosetElement (kc rep xe fv)

set_option linter.unusedVariables false
set_option linter.style.haveILetI false
noncomputable section
namespace FramedDeformation.ConjugationElementExists

theorem conj_xe_mem_and_apply_eq_ite {l : ℕ} [Fact l.Prime] {H K : Subgroup G} {θ : G → (Ol l)ˣ} {h : G} (hθ : AutomorphyLiftingStatement.IsHom H θ)
    (hv : ∀ g : G, g * h * g⁻¹ ∈ K ∧ g * h * g⁻¹ ∈ H ∧ θ (g * h * g⁻¹) = if g ∈ H then θ h else 1)
    (T : Finset (G ⧸ H)) (σ : G) : σ * xe T h * σ⁻¹ ∈ K ∧ σ * xe T h * σ⁻¹ ∈ H ∧
      θ (σ * xe T h * σ⁻¹) = if kc H σ ∈ T then θ h else 1 := by
  rw [ConjugationCosetElement.conj_prod_conjugates]
  have hm : ∀ a ∈ T.toList.map (fun q => (σ * (rep q)⁻¹) * h * (σ * (rep q)⁻¹)⁻¹), a ∈ H := by
    intro a ha; obtain ⟨q, -, rfl⟩ := List.mem_map.1 ha; exact (hv _).2.1
  refine ⟨K.list_prod_mem ?_, H.list_prod_mem hm, ?_⟩
  · intro a ha; obtain ⟨q, -, rfl⟩ := List.mem_map.1 ha; exact (hv _).1
  · rw [DecompositionHomList.hom_list hθ _ hm, List.map_map, Finset.prod_map_toList, ← Finset.prod_ite_eq T (kc H σ) (fun _ => θ h)]
    apply Finset.prod_congr rfl
    intro q _
    simp only [Function.comp]
    rw [(hv _).2.2]
    have e : σ * (rep q)⁻¹ ∈ H ↔ kc H σ = q := by rw [← ConjugationCosetElement.rightCosetClass_eq_iff, ConjugationCosetElement.rightCosetClass_rep]
    by_cases h1 : kc H σ = q
    · rw [if_pos (e.2 h1), if_pos h1]
    · rw [if_neg (fun h2 => h1 (e.1 h2)), if_neg h1]

theorem auxiliary_existence_holds₂ : FramedDeformation.ReSt.XEx := by
  intro l _ L _ _ l₂ θ q₂ Q₂ g₀ cx r hl₂ hcx hcq hq hr hrq hs hI hθ hθl hw hex hg₀
  obtain ⟨h, ⟨hhI, hhL⟩, hz⟩ := hex
  haveI : (Gal L).FiniteIndex := WeilDeligneTheory.gal_fi inferInstance
  letI : Fintype (G ⧸ Gal L) := Fintype.ofFinite _
  have hcn := ComplexConjugationElement.complexConj_conj_mem_gal₅ L hcx
  have hcs := ComplexConjugationElement.complexConj_mul_self₇ hcx
  have hcH := ComplexConjugationElement.complexConj_not_mem_gal₃ L hcx
  let e : G ⧸ Gal L → ℕ := fun q => (Fintype.equivFin _ q : ℕ)
  have he : Function.Injective e := fun a b hab => (Fintype.equivFin _).injective (Fin.ext hab)
  let T : Finset (G ⧸ Gal L) := Finset.univ.filter fun q =>
    fv θ g₀ cx (rep q) = 1 ∧ e q < e (kc (Gal L) (cx * rep q))
  have hT : ∀ σ, kc (Gal L) σ ∈ T ↔ fv θ g₀ cx σ = 1 ∧ e (kc (Gal L) σ) < e (kc (Gal L) (cx * σ)) := by
    intro σ
    have h1 : kc (Gal L) (rep (kc (Gal L) σ)) = kc (Gal L) σ := ConjugationCosetElement.rightCosetClass_rep _
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ConjugationCosetElement.fv_congr_of_kc_eq hθ hg₀ hcn h1, ConjugationCosetElement.kc_mul_left_congr hcn h1]
  have V := conj_xe_mem_and_apply_eq_ite hθ (DecompositionHomList.val L θ q₂ Q₂ hr hq hrq hs hI hθ hw hhI) T
  refine ⟨xe T h, DecompositionHomList.PlacesOverFinset L hr.ne_zero, fun w hw' => (DecompositionHomList.mem_placesOverFinset _ _).1 hw', fun σ => (V σ).1, fun σ => ?_⟩
  obtain ⟨-, hb, yb⟩ := V σ
  obtain ⟨-, hb', yb'⟩ := V (cx * σ)
  have e1 : σ * g₀ * xe T h * σ⁻¹ = (σ * g₀ * σ⁻¹) * (σ * xe T h * σ⁻¹) := by group
  have e2 : cx * (σ * g₀ * xe T h * σ⁻¹) * cx⁻¹ =
      ((cx * σ) * g₀ * (cx * σ)⁻¹) * ((cx * σ) * xe T h * (cx * σ)⁻¹) := by group
  rw [e2, e1, hθ _ (hg₀ σ) _ hb, hθ _ (hg₀ _) _ hb', yb, yb', mul_mul_mul_comm]
  show fv θ g₀ cx σ * _ ≠ 1
  have hcc := ConjugationCosetElement.kc_mul_mul_of_involution (H := Gal L) hcs σ
  by_cases hf : fv θ g₀ cx σ = 1
  · have hf' : fv θ g₀ cx (cx * σ) = 1 := by rw [ConjugationCosetElement.fv_mul_left_of_involution hcs]; exact hf
    rcases lt_or_gt_of_ne (he.ne (ConjugationCosetElement.kc_ne_kc_mul_of_not_mem hcH σ)) with hlt | hlt
    · have m1 : kc (Gal L) σ ∈ T := (hT σ).2 ⟨hf, hlt⟩
      have m2 : kc (Gal L) (cx * σ) ∉ T := fun hm => by
        have := ((hT _).1 hm).2; rw [hcc] at this; exact lt_asymm hlt this
      rw [if_pos m1, if_neg m2, hf, one_mul, mul_one]; exact hz
    · have m1 : kc (Gal L) σ ∉ T := fun hm => lt_asymm hlt ((hT σ).1 hm).2
      have m2 : kc (Gal L) (cx * σ) ∈ T := (hT _).2 ⟨hf', by rw [hcc]; exact hlt⟩
      rw [if_neg m1, if_pos m2, hf, one_mul, one_mul]; exact hz
  · have m1 : kc (Gal L) σ ∉ T := fun hm => hf ((hT σ).1 hm).1
    have m2 : kc (Gal L) (cx * σ) ∉ T := fun hm => hf (by rw [← ConjugationCosetElement.fv_mul_left_of_involution hcs σ]; exact ((hT _).1 hm).1)
    rw [if_neg m1, if_neg m2, mul_one, mul_one]; exact hf

end FramedDeformation.ConjugationElementExists

end
end
section

theorem FramedDeformation.ReSt.xEx_holds : FramedDeformation.ReSt.XEx := FramedDeformation.ConjugationElementExists.auxiliary_existence_holds₂

end
section

open NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld G Gal Zb Ine IsFrob)
open AutomorphyLiftingStatement (Ol)

noncomputable section
namespace FramedDeformation.FrobeniusTimesInertia

theorem isFrob_inertia_mul {L : Fld} {P : Ideal Zb} {φ h : G} (hφ : IsFrob L P φ) (hh : h ∈ Ine P) (hL : h ∈ Gal L) :
    IsFrob L P (h * φ) := by
  refine ⟨mul_mem hL hφ.1, fun x => ?_⟩
  have h1 : h • (φ • x) - φ • x ∈ P := (AddSubgroup.mem_inertia.1 hh) (φ • x)
  have h2 := hφ.2 x
  have : (h * φ) • x - x ^ Nat.card (𝓞 L ⧸ P.under (𝓞 L)) =
      (h • (φ • x) - φ • x) + (φ • x - x ^ Nat.card (𝓞 L ⧸ P.under (𝓞 L))) := by
    rw [mul_smul]; ring
  rw [this]; exact add_mem h1 h2

theorem not_mem_placesOver_of_ne {L : Fld} [NumberField L] {l r : ℕ} (hl : l.Prime) (hr : r.Prime) (hne : r ≠ l) (w : Pl L)
    (hw : (r : 𝓞 L) ∈ w.asIdeal) : w ∉ UnitaryTraceFormula.ovP L l := by
  intro hlw
  have hlw' : (l : 𝓞 L) ∈ w.asIdeal := hlw
  have hcop : Nat.Coprime r l := (Nat.coprime_primes hr hl).2 hne
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, a * r + b * l = 1 := by
    refine ⟨Nat.gcdA r l, Nat.gcdB r l, ?_⟩
    have := Nat.gcd_eq_gcd_ab r l
    rw [hcop] at this
    push_cast at this
    linarith
  have h1 : (1 : 𝓞 L) ∈ w.asIdeal := by
    have : ((a : 𝓞 L) * (r : 𝓞 L) + (b : 𝓞 L) * (l : 𝓞 L)) = 1 := by
      have := congrArg (Int.cast : ℤ → 𝓞 L) hab
      push_cast at this
      exact this
    rw [← this]
    exact add_mem (Ideal.mul_mem_left _ _ hw) (Ideal.mul_mem_left _ _ hlw')
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

end FramedDeformation.FrobeniusTimesInertia

namespace FramedDeformation.ReSt
open FramedDeformation.FrobeniusTimesInertia

theorem characterUnramifiedAwayFromEll_holds : FramedDeformation.ReSt.CharacterUnramifiedAwayFromEll := by
  intro l _ L _ χ r w P hχ hfr hr hne hw hP h hh
  have hom : ∀ a b : G, χ (a * b) = χ a * χ b := fun a b => hχ a (AutomorphyLiftingStatement.Gal_bot a) b (AutomorphyLiftingStatement.Gal_bot b)
  obtain ⟨hPm, hPw⟩ := hP
  have := hPm
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob L P
  have hoff := not_mem_placesOver_of_ne (Fact.out : l.Prime) hr hne w hw
  have e1 := hfr w φ hoff ⟨P, ⟨hPm, hPw⟩, hφ⟩
  have e2 := hfr w (h * φ) hoff ⟨P, ⟨hPm, hPw⟩, isFrob_inertia_mul hφ hh.1 hh.2⟩
  have e3 : χ (h * φ)⁻¹ = χ φ⁻¹ := Units.ext (e2.trans e1.symm)
  rw [mul_inv_rev, hom] at e3
  have hinv : χ h⁻¹ = 1 := by
    have := congrArg (fun u => u * (χ φ⁻¹)⁻¹) e3
    simpa using this
  have h1 : χ 1 = 1 := by
    have := hom 1 1
    rw [one_mul] at this
    exact (mul_eq_left.1 this.symm)
  have := hom h h⁻¹
  rw [mul_inv_cancel, hinv, mul_one, h1] at this
  exact this.symm

end FramedDeformation.ReSt

end
end
section

open NumberField CharactersWithLocalConditions
open scoped Classical ComplexConjugate

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
noncomputable section
namespace FramedDeformation.ReSaMain

theorem not_both {R : Type*} [CommRing R] (I : Ideal R) (hI : I ≠ ⊤) {l r : ℕ} (hl : l.Prime)
    (hr : r.Prime) (hne : r ≠ l) (hrI : (r : R) ∈ I) (hlI : (l : R) ∈ I) : False := by
  apply hI
  have hc : IsCoprime (r : ℤ) (l : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hr hl).2 hne)
  obtain ⟨a, b, h⟩ := hc.map (Int.castRingHom R)
  simp only [eq_intCast, Int.cast_natCast] at h
  rw [Ideal.eq_top_iff_one, ← h]
  exact I.add_mem (I.mul_mem_left _ hrI) (I.mul_mem_left _ hlI)

theorem prime_under (L : Fld) [NumberField L] (w : AdelicSymplecticBasics.Pl L) :
    ∃ r : ℕ, r.Prime ∧ (r : 𝓞 L) ∈ w.asIdeal := by
  have : w.asIdeal.IsMaximal := w.isMaximal
  have : Finite (𝓞 L ⧸ w.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ w.ne_bot
  letI : Field (𝓞 L ⧸ w.asIdeal) := Ideal.Quotient.field _
  obtain ⟨p, hp⟩ := CharP.exists (𝓞 L ⧸ w.asIdeal)
  refine ⟨p, CharP.char_is_prime (𝓞 L ⧸ w.asIdeal) p, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact CharP.cast_eq_zero _ p

theorem complexConj_apply_apply₂ {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) (x : Qb) : c (c x) = x := by
  obtain ⟨φ, hφ⟩ := hc
  exact φ.injective (by rw [hφ, hφ]; simp)

theorem inv_eq_self_of_complexConj {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) : c⁻¹ = c := by
  rw [inv_eq_iff_mul_eq_one]
  exact AlgEquiv.ext fun x => complexConj_apply_apply₂ hc x

theorem complexConj_apply_mem (L : Fld) [NumberField L] [IsCMField L] {c : G} (hc : AutomorphicRepresentationsGL.IsCx c) (x : Qb)
    (hx : x ∈ L) : c x ∈ L := by
  obtain ⟨φ, hφ⟩ := hc
  let ψ : L →+* ℂ := φ.comp (algebraMap L Qb)
  have h := IsCMField.complexEmbedding_complexConj L ψ ⟨x, hx⟩
  have e : c x = ((IsCMField.complexConj L ⟨x, hx⟩ : L) : Qb) :=
    φ.injective (by rw [hφ]; exact h.symm)
  rw [e]
  exact SetLike.coe_mem _

end FramedDeformation.ReSaMain

namespace FramedDeformation.ReSt

theorem placeNotOverOtherPrime_holds : PlaceNotOverOtherPrime := by
  intro L _ l r w hl hr hne hrw hlw
  exact FramedDeformation.ReSaMain.not_both w.asIdeal w.isPrime.ne_top hl hr hne hrw hlw

theorem primeUnder_holds : PrimeUnder := fun L _ w => FramedDeformation.ReSaMain.prime_under L w

theorem frobEx_holds : FrobEx := by
  intro L _ w
  obtain ⟨P, hP, hu⟩ := WeilDeligneTheory.exists_over L w
  have := hP
  obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_frob L P
  exact ⟨φ, P, ⟨hP, hu⟩, hφ⟩

theorem normEx_holds : NormEx := by
  intro M hM
  have := hM
  obtain ⟨N, h1, h2, h3⟩ := CharactersWithLocalConditions.exists_normal M
  exact ⟨N, h1, ⟨bot_le, fun g _ h hh => h3 g h hh⟩, h2⟩

theorem cosetFin_holds : CosetFin := by
  intro L _
  have : (Gal L).FiniteIndex := WeilDeligneTheory.finiteIndex_gal_of_finiteDimensional L
  have : Finite (G ⧸ Gal L) := Subgroup.finite_quotient_of_finiteIndex
  have := Fintype.ofFinite (G ⧸ Gal L)
  refine ⟨Finset.univ.image (fun q : G ⧸ Gal L => (Quotient.out q)⁻¹), fun σ => ?_⟩
  set q : G ⧸ Gal L := QuotientGroup.mk σ⁻¹
  refine ⟨(Quotient.out q)⁻¹, Finset.mem_image_of_mem _ (Finset.mem_univ _),
    σ * Quotient.out q, ?_, by group⟩
  have h : (QuotientGroup.mk (Quotient.out q) : G ⧸ Gal L) = QuotientGroup.mk σ⁻¹ :=
    QuotientGroup.out_eq' _
  have h2 := inv_mem (QuotientGroup.eq.1 h)
  simpa [mul_inv_rev] using h2

theorem complexConjNormalizesGalois_holds : ComplexConjNormalizesGalois := by
  intro L _ _ cx hcx g hg
  rw [mem_Gal] at hg ⊢
  intro x hx
  rw [FramedDeformation.ReSaMain.inv_eq_self_of_complexConj hcx]
  show cx (g (cx x)) = x
  rw [hg _ (FramedDeformation.ReSaMain.complexConj_apply_mem L hcx x hx), FramedDeformation.ReSaMain.complexConj_apply_apply₂ hcx]

end FramedDeformation.ReSt

end
end
section

open AutomorphyLiftingStatement (Ql Ol)

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.SmallDifferenceAdditive

variable {l : ℕ} [Fact l.Prime] {N : ℕ}

theorem norm_l_lt_one : ‖(l : Ql l)‖ < 1 := by
  have h : (algebraMap ℚ_[l] (Ql l)) (l : ℚ_[l]) = (l : Ql l) := map_natCast _ l
  rw [← h]
  change ‖((l : ℚ_[l]) : PadicAlgCl l)‖ < 1
  rw [PadicAlgCl.norm_extends]
  exact Padic.norm_p_lt_one

theorem small_add {K : ℕ} {X Y : Matrix (Fin N) (Fin N) (Ql l)} (hX : FramedDeformation.CrystallineBox.Small K X)
    (hY : FramedDeformation.CrystallineBox.Small K Y) : FramedDeformation.CrystallineBox.Small K (X + Y) := by
  intro i j
  rw [Matrix.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hX i j) (hY i j))

theorem small_neg {K : ℕ} {X : Matrix (Fin N) (Fin N) (Ql l)} (hX : FramedDeformation.CrystallineBox.Small K X) :
    FramedDeformation.CrystallineBox.Small K (-X) := by
  intro i j
  rw [Matrix.neg_apply, norm_neg]
  exact hX i j

theorem eq_of_small {X Y : Matrix (Fin N) (Fin N) (Ql l)} (h : ∀ K, FramedDeformation.CrystallineBox.Small K (X - Y)) : X = Y := by
  ext i j
  have hl := norm_l_lt_one (l := l)
  have ht : Filter.Tendsto (fun K : ℕ => ‖(l : Ql l)‖ ^ K) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hl
  have h0 : ‖X i j - Y i j‖ ≤ 0 :=
    ge_of_tendsto ht (Filter.Eventually.of_forall fun K => by simpa [Matrix.sub_apply] using h K i j)
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

theorem map_sub_eq (A B C : Matrix (Fin N) (Fin N) (Ol l)) :
    ((A - C).map (↑) : Matrix (Fin N) (Fin N) (Ql l)) = (A - B).map (↑) + (B - C).map (↑) := by
  ext i j; simp

theorem map_sub_swap (A B : Matrix (Fin N) (Fin N) (Ol l)) :
    ((A - B).map (↑) : Matrix (Fin N) (Fin N) (Ql l)) = -((B - A).map (↑)) := by
  ext i j; simp

end FramedDeformation.SmallDifferenceAdditive
end
end
section

open Filter NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld G Gal)
open AutomorphyLiftingStatement (Ql Ol)

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.SmallDifferenceOpen

variable {l : ℕ} [Fact l.Prime] {N : ℕ}

def dq (ρ : G → Matrix (Fin N) (Fin N) (Ol l)) (g x : G) : Matrix (Fin N) (Fin N) (Ql l) :=
  (ρ (g * x) - ρ g).map (↑)

def IsConstantModPowOnCosets (L : Fld) (K : ℕ) (ρ : G → Matrix (Fin N) (Fin N) (Ol l)) (M : Fld) : Prop :=
  ∀ g ∈ Gal L, ∀ h ∈ Gal L ⊓ Gal M, FramedDeformation.CrystallineBox.Small K (dq ρ g h)

open Classical in
def mOf (L : Fld) (K : ℕ) (ρ : G → Matrix (Fin N) (Fin N) (Ol l)) : Fld :=
  if h : ∃ M : Fld, FiniteDimensional ℚ M ∧ IsConstantModPowOnCosets L K ρ M then h.choose else ⊥

theorem mOf_fd (L : Fld) (K : ℕ) (ρ : G → Matrix (Fin N) (Fin N) (Ol l)) :
    FiniteDimensional ℚ (mOf L K ρ) := by
  by_cases h : ∃ M : Fld, FiniteDimensional ℚ M ∧ IsConstantModPowOnCosets L K ρ M
  · have e : mOf L K ρ = h.choose := dif_pos h
    rw [e]; exact h.choose_spec.1
  · have e : mOf L K ρ = ⊥ := dif_neg h
    rw [e]; infer_instance

theorem mOf_spec (L : Fld) (K : ℕ) (ρ : G → Matrix (Fin N) (Fin N) (Ol l))
    (h : ∃ M : Fld, FiniteDimensional ℚ M ∧ IsConstantModPowOnCosets L K ρ M) : IsConstantModPowOnCosets L K ρ (mOf L K ρ) := by
  unfold mOf
  rw [dif_pos h]
  exact h.choose_spec.2

def mDiag (L : Fld) (ρK : ℕ → ℕ → G → Matrix (Fin N) (Fin N) (Ol l)) (n : ℕ) : Fld :=
  ⨆ K : Fin (n + 1), mOf L (K : ℕ) (ρK K n)

theorem mDiag_fd (L : Fld) (ρK : ℕ → ℕ → G → Matrix (Fin N) (Fin N) (Ol l)) (n : ℕ) :
    FiniteDimensional ℚ (mDiag L ρK n) := by
  have : ∀ K : Fin (n + 1), FiniteDimensional ℚ (mOf L (K : ℕ) (ρK K n)) := fun K => mOf_fd _ _ _
  unfold mDiag
  infer_instance

theorem mem_gal_mOf (L : Fld) (ρK : ℕ → ℕ → G → Matrix (Fin N) (Fin N) (Ol l)) {K n : ℕ} (hK : K ≤ n)
    {h : G} (hh : h ∈ Gal (mDiag L ρK n)) : h ∈ Gal (mOf L K (ρK K n)) := by
  have hle : mOf L K (ρK K n) ≤ mDiag L ρK n :=
    le_iSup (fun K : Fin (n + 1) => mOf L (K : ℕ) (ρK K n)) ⟨K, Nat.lt_succ_of_le hK⟩
  exact IntermediateField.fixingSubgroup_antitone hle hh

theorem small_zero (K : ℕ) : FramedDeformation.CrystallineBox.Small K (0 : Matrix (Fin N) (Fin N) (Ql l)) := by
  intro i j
  simp only [Matrix.zero_apply, norm_zero]
  positivity

theorem ev_ge (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) (K : ℕ) : ∀ᶠ n in (U : Filter ℕ), K ≤ n := by
  apply hU
  rw [Nat.cofinite_eq_atTop]
  exact eventually_ge_atTop K

end FramedDeformation.SmallDifferenceOpen
end
end
section

open Filter NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld G Gal Zb Ine)
open AutomorphyLiftingStatement (Ql Ol)
open FramedDeformation.SmallDifferenceAdditive FramedDeformation.SmallDifferenceOpen

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.InertiaClosureSmall

variable {l : ℕ} [Fact l.Prime] {N : ℕ}

theorem inertiaClosure_le (L : Fld) [NumberField L] (W : Finset (Pl L)) : FramedDeformation.ReSt.InertiaClosure L W ≤ Gal L := by
  unfold FramedDeformation.ReSt.InertiaClosure
  rw [Subgroup.closure_le]
  rintro x ⟨w, hw, P, hP, hx⟩
  exact hx.2

theorem diff_small {K : ℕ} (X Y : Matrix (Fin N) (Fin N) (Ol l)) (rX rY : Matrix (Fin N) (Fin N) (Ql l))
    (hX : FramedDeformation.CrystallineBox.Small K (X.map (↑) - rX)) (hY : FramedDeformation.CrystallineBox.Small K (Y.map (↑) - rY))
    (hXY : FramedDeformation.CrystallineBox.Small K ((Y - X).map (↑) : Matrix (Fin N) (Fin N) (Ql l))) : FramedDeformation.CrystallineBox.Small K (rX - rY) := by
  have e : rX - rY = -(X.map (↑) - rX) + -((Y - X).map (↑) : Matrix (Fin N) (Fin N) (Ql l)) + (Y.map (↑) - rY) := by
    ext i j; simp
  rw [e]
  exact small_add (small_add (small_neg hX) (small_neg hXY)) hY

theorem closure_small (L : Fld) (K : ℕ) (ρ : G → Matrix (Fin N) (Fin N) (Ol l)) (T : Set G)
    (hT : ∀ x ∈ T, x ∈ Gal L ∧ ∀ g ∈ Gal L, FramedDeformation.CrystallineBox.Small K (dq ρ g x)) :
    ∀ x ∈ Subgroup.closure T, x ∈ Gal L ∧ ∀ g ∈ Gal L, FramedDeformation.CrystallineBox.Small K (dq ρ g x) := by
  intro x hx
  refine Subgroup.closure_induction (p := fun x _ => x ∈ Gal L ∧ ∀ g ∈ Gal L, FramedDeformation.CrystallineBox.Small K (dq ρ g x))
    (fun x hx => hT x hx) ?_ ?_ ?_ hx
  · refine ⟨Subgroup.one_mem _, fun g hg => ?_⟩
    have : dq ρ g 1 = 0 := by unfold dq; simp
    rw [this]; exact small_zero K
  · intro x y _ _ hx hy
    refine ⟨Subgroup.mul_mem _ hx.1 hy.1, fun g hg => ?_⟩
    have e : dq ρ g (x * y) = dq ρ (g * x) y + dq ρ g x := by
      unfold dq; rw [← mul_assoc]; exact map_sub_eq _ _ _
    rw [e]
    exact small_add (hy.2 _ (Subgroup.mul_mem _ hg hx.1)) (hx.2 g hg)
  · intro x _ hx
    refine ⟨Subgroup.inv_mem _ hx.1, fun g hg => ?_⟩
    have e : dq ρ g x⁻¹ = -(dq ρ (g * x⁻¹) x) := by
      unfold dq; rw [inv_mul_cancel_right]; exact map_sub_swap _ _
    rw [e]
    exact small_neg (hx.2 _ (Subgroup.mul_mem _ hg (Subgroup.inv_mem _ hx.1)))

end FramedDeformation.InertiaClosureSmall
end
end
section

open CharactersWithLocalConditions (Fld G Gal Qb)
open AutomorphyLiftingStatement (Ql Ol)

set_option linter.unusedVariables false
noncomputable section
namespace FramedDeformation.ContinuousFiniteLevel

theorem gal_bot_eq : (Gal (⊥ : Fld) : Set G) = Set.univ := by
  unfold CharactersWithLocalConditions.Gal
  rw [IntermediateField.fixingSubgroup_bot]
  rfl

theorem contFin : FramedDeformation.ReSt.ContFin := by
  intro l _ χ hχ hc K
  set f : G → Ql l := fun g => (((χ g : (Ol l)ˣ) : Ol l) : Ql l) with hf
  have hct : Continuous f := by
    rw [← continuousOn_univ, ← gal_bot_eq]; exact hc
  have h1mem : (1 : G) ∈ Gal (⊥ : Fld) := Subgroup.one_mem _
  have hχ1 : χ 1 = 1 := by
    have := hχ 1 h1mem 1 h1mem
    simp only [mul_one] at this
    exact (mul_eq_left.mp this.symm)
  have hf1 : f 1 = 1 := by simp [hf, hχ1]
  have hpos : 0 < ‖(l : Ql l)‖ ^ K := by
    apply pow_pos
    rw [norm_pos_iff]
    exact_mod_cast (Fact.out : l.Prime).ne_zero
  have hs : f ⁻¹' Metric.closedBall 1 (‖(l : Ql l)‖ ^ K) ∈ nhds (1 : G) := by
    apply hct.continuousAt.preimage_mem_nhds
    rw [hf1]; exact Metric.closedBall_mem_nhds 1 hpos
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).mp hs
  refine ⟨E, hE, fun h hh => ?_⟩
  have := hsub hh
  simpa [Metric.mem_closedBall, dist_eq_norm, hf] using this

end FramedDeformation.ContinuousFiniteLevel
end
end
section

open Filter NumberField
open AdelicSymplecticBasics (Pl)
open CharactersWithLocalConditions (Fld G Gal Zb Ine)
open AutomorphyLiftingStatement (Ql Ol)
open FramedDeformation.SmallDifferenceAdditive FramedDeformation.SmallDifferenceOpen FramedDeformation.InertiaClosureSmall

set_option linter.unusedVariables false
noncomputable section

theorem FramedDeformation.ReSt.seqLim_holds : FramedDeformation.ReSt.SeqLim := by
  intro l _ L _ U Sn N r W hU hseq hW
  choose ρK hK using hseq.int
  refine ⟨mDiag L ρK, mDiag_fd L ρK, ?_, ?_⟩
  · intro a b ha hb hab
    apply Units.ext
    apply eq_of_small
    intro K
    obtain ⟨n, hn1, hna, hnb, hnab, hnK⟩ :=
      ((hK K).1.and (((hK K).2 a ha).and (((hK K).2 b hb).and (hab.and (ev_ge U hU K))))).exists
    have hO : IsConstantModPowOnCosets L K (ρK K n) (mOf L K (ρK K n)) := mOf_spec L K (ρK K n) hn1.1
    have hm : (a n)⁻¹ * b n ∈ Gal L ⊓ Gal (mOf L K (ρK K n)) :=
      ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ (ha n)) (hb n), mem_gal_mOf L ρK hnK hnab⟩
    have hs := hO (a n) (ha n) _ hm
    unfold dq at hs
    rw [mul_inv_cancel_left] at hs
    exact diff_small (ρK K n (a n)) (ρK K n (b n)) _ _ hna hnb hs
  · intro a h ha hh
    have hah : Classicality.IsGaloisSequence L (a * h) := fun n => Subgroup.mul_mem _ (ha n) (inertiaClosure_le L W (hh n))
    apply Units.ext
    symm
    apply eq_of_small
    intro K
    obtain ⟨n, hn1, hna, hnah, hnW⟩ := ((hK K).1.and (((hK K).2 a ha).and (((hK K).2 (a * h) hah).and
      ((Filter.eventually_all_finset W).mpr hW)))).exists
    have hT : ∀ x ∈ {x | ∃ w ∈ W, ∃ P, TameTaylorWilesSystems.Ov w P ∧ x ∈ Ine P ⊓ Gal L},
        x ∈ Gal L ∧ ∀ g ∈ Gal L, FramedDeformation.CrystallineBox.Small K (dq (ρK K n) g x) := by
      rintro x ⟨w, hw, P, hP, hx⟩
      exact ⟨hx.2, fun g hg => hn1.2 w P (hnW w hw) hP g hg x hx⟩
    have hs := (closure_small L K (ρK K n) _ hT (h n) (hh n)).2 (a n) (ha n)
    unfold dq at hs
    exact diff_small (ρK K n (a n)) (ρK K n (a n * h n)) _ _ hna hnah hs

theorem FramedDeformation.ReSt.contFin_holds : FramedDeformation.ReSt.ContFin := FramedDeformation.ContinuousFiniteLevel.contFin

end
end
section

open Polynomial Matrix

noncomputable section
namespace FramedDeformation.CharpolySmulComp

theorem charpoly_smul_comp {K : Type} [Field K] {m : ℕ} (c : K) (A : Matrix (Fin m) (Fin m) K) :
    (charpoly (c • A)).comp (C c * X + C 0) = C (c ^ m) * charpoly A := by
  let f : K[X] →+* K[X] := Polynomial.eval₂RingHom C (C c * X + C 0)
  have h1 : (charpoly (c • A)).comp (C c * X + C 0) = f (charmatrix (c • A)).det := rfl
  have h2 : f.mapMatrix (charmatrix (c • A)) = C c • charmatrix A := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [f, charmatrix_apply_eq, mul_sub]
    · simp [f, charmatrix_apply_ne _ _ _ h]
  rw [h1, RingHom.map_det, h2, det_smul, Fintype.card_fin, C_pow]
  rfl

end FramedDeformation.CharpolySmulComp

theorem FramedDeformation.ReSt.eigSmul_holds : FramedDeformation.ReSt.EigSmul := by
  intro K _ m c A hc
  unfold Classicality.eig
  have h := map_roots_comp_C_mul_X_add_C (charpoly (c • A)) c 0 (isUnit_iff_ne_zero.2 hc)
  rw [FramedDeformation.CharpolySmulComp.charpoly_smul_comp, roots_C_mul _ (pow_ne_zero _ hc)] at h
  rw [← h]
  simp

theorem FramedDeformation.ReSt.eigConj_holds : FramedDeformation.ReSt.EigConj := by
  intro K _ m P A
  unfold Classicality.eig
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

theorem FramedDeformation.ReSt.olNorm_holds : FramedDeformation.ReSt.IntegerNormLeOne := by
  intro l _ x
  exact AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 x.2

theorem FramedDeformation.ReSt.lNorm_holds : FramedDeformation.ReSt.PrimeNormMemIoo := by
  intro l hl
  have e := PadicAlgCl.norm_extends l (l : ℚ_[l])
  rw [map_natCast] at e
  rw [e]
  refine ⟨?_, Padic.norm_p_lt_one⟩
  exact norm_pos_iff.2 (Nat.cast_ne_zero.2 hl.out.ne_zero)

theorem FramedDeformation.ReSt.powNotDvdSqSubOneOfCongr_holds : FramedDeformation.ReSt.PowNotDvdSqSubOneOfCongr := by
  intro l _ c ℓ v hℓ hlt hv hvl hdiv
  obtain ⟨k, hk⟩ := hdiv
  have hn : (((ℓ ^ 2 - 1 : ℕ) : ℕ) : AutomorphyLiftingStatement.Ql l) = (ℓ : AutomorphyLiftingStatement.Ql l) ^ 2 - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hℓ)]
    push_cast
    ring
  have hk1 : ‖(k : AutomorphyLiftingStatement.Ql l)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one (AutomorphyLiftingStatement.Ql l) k
  have h1 : ‖(ℓ : AutomorphyLiftingStatement.Ql l) ^ 2 - 1‖ ≤ ‖(l : AutomorphyLiftingStatement.Ql l)‖ ^ (c + 1) := by
    rw [← hn, hk]
    push_cast
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) hk1
  have h2 : ‖(ℓ : AutomorphyLiftingStatement.Ql l)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one (AutomorphyLiftingStatement.Ql l) ℓ
  have h3 : ‖v + ℓ‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hv h2)
  have e : v ^ 2 - 1 = ((ℓ : AutomorphyLiftingStatement.Ql l) ^ 2 - 1) + (v - ℓ) * (v + ℓ) := by ring
  have h4 : ‖(v - ℓ) * (v + ℓ)‖ ≤ ‖(l : AutomorphyLiftingStatement.Ql l)‖ ^ (c + 1) := by
    rw [norm_mul]
    calc ‖v - ℓ‖ * ‖v + ℓ‖ ≤ ‖(l : AutomorphyLiftingStatement.Ql l)‖ ^ (c + 1) * 1 :=
          mul_le_mul hvl h3 (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  have h5 := IsUltrametricDist.norm_add_le_max ((ℓ : AutomorphyLiftingStatement.Ql l) ^ 2 - 1) ((v - ℓ) * (v + ℓ))
  rw [← e] at h5
  linarith [max_le h1 h4]

end
end
section

theorem FramedDeformation.ReSt.powNear_holds : FramedDeformation.ReSt.PowNear := by
  intro l _ m N₀ A B hA hAB hB a ha
  exact FramedDeformation.PowerNearOne.pow_near_core m N₀ A B hA hAB hB a ha

theorem FramedDeformation.ReSt.cross_holds : FramedDeformation.ReSt.Cross := by
  intro l _ l₂ N₀ z a b u k h2 h2l hco hz hz1 ha hb hu hu0
  exact FramedDeformation.RootOfUnityCongruence.cross_core l₂ N₀ z a b u k h2 h2l hco hz hz1 ha hb hu hu0

end
section

open FramedDeformation.ReSt in
theorem Classicality.auxiliary_primes_ell_exist : Classicality.T.EllEx :=
  FramedDeformation.ReD.asm pick_holds xEx_holds characterUnramifiedAwayFromEll_holds placeNotOverOtherPrime_holds frobEx_holds contFin_holds normEx_holds cosetFin_holds
    complexConjNormalizesGalois_holds placesOverSplitPrimeInCM_holds seqLim_holds eigSmul_holds eigConj_holds powNear_holds cross_holds powNotDvdSqSubOneOfCongr_holds
    olNorm_holds lNorm_holds primeUnder_holds

end
