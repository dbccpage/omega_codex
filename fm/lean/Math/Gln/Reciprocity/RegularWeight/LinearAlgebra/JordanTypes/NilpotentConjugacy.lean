import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.Statements
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.PrimeTrichotomy
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.RegularNilpotent
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FontaineLaffailleStatements
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F.JordanTypeRanks
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

def JordanTypeExistence₂ : Prop := ∀ (p : ℕ) [Fact p.Prime],
  ∀ (m : ℕ) (K : Fld) (P : Ideal Zb) (r : Rep m (Ol p)), FiniteDimensional ℚ K → P.IsMaximal → (p : Zb) ∉ P →
    IsRep (loc K P) r → ∃ β, HasJordanType K P r β
def JUn : Prop := ∀ (p : ℕ) [Fact p.Prime],
  ∀ (m : ℕ) (K : Fld) (P : Ideal Zb) (r r' : Rep m (Ol p)) (β β' : Multiset ℕ), FiniteDimensional ℚ K → P.IsMaximal →
    (p : Zb) ∉ P → IsRep (loc K P) r → IsRep (loc K P) r' → HasJordanType K P r β → HasJordanType K P r' β' →
    (β = β' ↔ MonEq K P r r')
def JUp : Prop := ∀ (p : ℕ) [Fact p.Prime],
  ∀ (m : ℕ) (K L : Fld) (P : Ideal Zb) (r : Rep m (Ol p)) (β : Multiset ℕ), FiniteDimensional ℚ K → K ≤ L →
    FiniteDimensional ℚ L → P.IsMaximal → (p : Zb) ∉ P → IsRep (loc K P) r → (HasJordanType K P r β ↔ HasJordanType L P r β)
def JCj : Prop := ∀ (p : ℕ) [Fact p.Prime],
  ∀ (m : ℕ) (K : Fld) (P : Ideal Zb) (r : Rep m (Ol p)) (s : G), FiniteDimensional ℚ K → P.IsMaximal → (p : Zb) ∉ P →
    s ∈ Gal (kp K) → (∀ g, g ∈ Gal K ↔ s⁻¹ * g * s ∈ Gal K) → ∀ β, HasJordanType K (s⁻¹ • P) r β ↔ HasJordanType K P (cjR s r) β
def JordanTypeSymPower₂ : Prop := ∀ (p : ℕ) [Fact p.Prime],
  ∀ (K : Fld) (P : Ideal Zb) (Y : Rep 2 (Ol p)) (k : ℕ) (S : Rep (k + 1) (Ol p)), FiniteDimensional ℚ K → P.IsMaximal →
    (p : Zb) ∉ P → IsRep (loc K P) Y → IsSym k (Gal K) Y S → (InertiaImageInfinite K P Y → HasJordanType K P S {k + 1}) ∧
    (¬ InertiaImageInfinite K P Y → HasJordanType K P S (Multiset.replicate (k + 1) 1))
def JTn : Prop := ∀ (p : ℕ) [Fact p.Prime],
  ∀ (m m' : ℕ) (K : Fld) (P : Ideal Zb) (r : Rep m (Ol p)) (r' : Rep m' (Ol p)) (β : Multiset ℕ),
    FiniteDimensional ℚ K → P.IsMaximal → (p : Zb) ∉ P → IsRep (loc K P) r → IsRep (loc K P) r' → HasJordanType K P r β →
    HasJordanType K P r' (Multiset.replicate m' 1) → HasJordanType K P (tn r r') (m' • β) ∧ HasJordanType K P (tn r' r) (m' • β)
def JordanTypeInduction₂ : Prop := ∀ (p : ℕ) [Fact p.Prime],
  ∀ (N d : ℕ) (L M : Fld) (P : Ideal Zb) (I : Type) [Fintype I] (σ : I → G) (e : Fin N ≃ I × Fin d) (Z : Rep d (Ol p))
    (B : Rep N (Ol p)) (β : I → Multiset ℕ), FiniteDimensional ℚ L → FiniteDimensional ℚ M → GalOver L M → P.IsMaximal →
    (p : Zb) ∉ P → IsCosetRepresentativeSystem L M σ → IsInducedInBasis L M σ e Z B → IsRep (Gal L) B → IsRep (Gal M) Z →
    (∀ i, HasJordanType M ((σ i)⁻¹ • P) Z (β i)) → HasJordanType L P B (∑ i, β i)
theorem jTa_of (h1 : JordanTypeExistence₂) (h2 : JUn) (h3 : JUp) (h4 : JCj) (h5 : JordanTypeSymPower₂) (h6 : JTn) (h7 : JordanTypeInduction₂) : JTa :=
  fun p _ => ⟨h1 p, h2 p, h3 p, h4 p, h5 p, h6 p, h7 p⟩

def GrothendieckUnipotentInertia : Prop := ∀ (p : ℕ) [Fact p.Prime] (m m' : ℕ) (K : Fld) (P : Ideal Zb) (r : Rep m (Ol p)) (r' : Rep m' (Ol p)),
  FiniteDimensional ℚ K → P.IsMaximal → (p : Zb) ∉ P → IsRep (loc K P) r → IsRep (loc K P) r' →
  ∃ (N : Fld) (t : G → Ql p) (X : Matrix (Fin m) (Fin m) (Ql p)) (X' : Matrix (Fin m') (Fin m') (Ql p)),
    FiniteDimensional ℚ N ∧ IsNilpotent X ∧ IsNilpotent X' ∧ ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N,
      (gen r g).val = IsNilpotent.exp (t g • X) ∧ (gen r' g).val = IsNilpotent.exp (t g • X')
def NilpotentHasJordanType : Prop := ∀ (F : Type) [Field F] (m : ℕ) (X : Matrix (Fin m) (Fin m) F), IsNilpotent X →
  ∃ β : Multiset ℕ, 0 ∉ β ∧ β.sum = m ∧ ∀ i : ℕ, (X ^ i).rank = (β.map fun b => b - i).sum
def ExpRk : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (X : Matrix (Fin m) (Fin m) (Ql p)) (c : Ql p), IsNilpotent X →
  c ≠ 0 → IsNilpotent (c • X) ∧ ∀ i : ℕ, ((IsNilpotent.exp (c • X) - 1) ^ i).rank = (X ^ i).rank
def NilpotentConjOfRanks : Prop := ∀ (F : Type) [Field F] (m : ℕ) (X X' : Matrix (Fin m) (Fin m) F), IsNilpotent X → IsNilpotent X' →
  (∀ i : ℕ, (X ^ i).rank = (X' ^ i).rank) → ∃ Y : GL (Fin m) F, X' = Y.val * X * Y⁻¹.val
def RankKroneckerOne : Prop := ∀ (F : Type) [Field F] (m m' : ℕ) (A : Matrix (Fin m) (Fin m) F),
  (Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) A (1 : Matrix (Fin m') (Fin m') F))).rank =
    m' * A.rank ∧
  (Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin m') (Fin m') F) A)).rank =
    m' * A.rank
def RkSym : Prop := ∀ (p : ℕ) [Fact p.Prime] (k : ℕ) (u : Matrix (Fin 2) (Fin 2) (Ql p)), IsNilpotent (u - 1) → u ≠ 1 →
  ∀ i : ℕ, ((symMat k u - 1) ^ i).rank = k + 1 - i
def RkBlk : Prop := ∀ (F : Type) [Field F] (I : Type) [Fintype I] [DecidableEq I] (N d : ℕ) (e : Fin N ≃ I × Fin d)
  (A : I → Matrix (Fin d) (Fin d) F),
  (Matrix.reindex (e.trans (Equiv.prodComm _ _)).symm (e.trans (Equiv.prodComm _ _)).symm (Matrix.blockDiagonal A)).rank = ∑ i, (A i).rank
def JordanTypeUnique : Prop := ∀ β β' : Multiset ℕ, 0 ∉ β → 0 ∉ β' →
  (∀ i : ℕ, (β.map fun b => b - i).sum = (β'.map fun b => b - i).sum) → β = β'
end DeRhamReciprocity.F.JordanTypeRanks
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F.JordanTypeRanks.JordanTypeBaseChange₂
open DeRhamReciprocity.F

variable {p : ℕ} [Fact p.Prime]

theorem mem_small_sup {P : Ideal Zb} {K L N : Fld} (hKL : K ≤ L) {g : G}
    (hg : g ∈ Ine P ⊓ Gal K ⊓ Gal (L ⊔ N)) : g ∈ Ine P ⊓ Gal L ⊓ Gal N := by
  rw [Gal_sup] at hg
  exact ⟨⟨hg.1.1, hg.2.1⟩, hg.2.2⟩

theorem mem_small_le {P : Ideal Zb} {K L N : Fld} (hKL : K ≤ L) {g : G}
    (hg : g ∈ Ine P ⊓ Gal L ⊓ Gal N) : g ∈ Ine P ⊓ Gal K ⊓ Gal N :=
  ⟨⟨hg.1.1, Gal_anti hKL hg.1.2⟩, hg.2⟩

theorem small_iff {P : Ideal Zb} {K L : Fld} (hKL : K ≤ L) (hL : FiniteDimensional ℚ L) (Q : G → Prop) :
    (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N, Q g) ↔
      (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal L ⊓ Gal N, Q g) := by
  constructor
  · rintro ⟨N, hN, h⟩
    exact ⟨N, hN, fun g hg => h g (mem_small_le hKL hg)⟩
  · rintro ⟨N, hN, h⟩
    have := hL; have := hN
    exact ⟨L ⊔ N, inferInstance, fun g hg => h g (mem_small_sup hKL hg)⟩

theorem nz_iff {m : ℕ} {P : Ideal Zb} {K L : Fld} (hKL : K ≤ L) (hL : FiniteDimensional ℚ L)
    (r : Rep m (Ol p)) : InertiaImageInfinite K P r ↔ InertiaImageInfinite L P r := by
  constructor
  · intro h N hN
    have := hL; have := hN
    obtain ⟨g, hg, hr⟩ := h (L ⊔ N) inferInstance
    exact ⟨g, mem_small_sup hKL hg, hr⟩
  · intro h N hN
    obtain ⟨g, hg, hr⟩ := h N hN
    exact ⟨g, mem_small_le hKL hg, hr⟩

theorem hasJordanType_iff {m : ℕ} {P : Ideal Zb} {K L : Fld} (hKL : K ≤ L) (hL : FiniteDimensional ℚ L)
    (r : Rep m (Ol p)) (β : Multiset ℕ) : HasJordanType K P r β ↔ HasJordanType L P r β := by
  unfold HasJordanType
  rw [nz_iff hKL hL r, small_iff hKL hL]

end DeRhamReciprocity.F.JordanTypeRanks.JordanTypeBaseChange₂

namespace DeRhamReciprocity.F.JordanTypeRanks

theorem jUp_holds : JUp := fun _ _ _ _ _ _ _ _ _ hKL hL _ _ _ => JordanTypeBaseChange₂.hasJordanType_iff hKL hL _ _

end DeRhamReciprocity.F.JordanTypeRanks
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.JordanTypeRanks.JordanTypeConjugation
open DeRhamReciprocity.F

variable {p : ℕ} [Fact p.Prime]

theorem to_B {K N : Fld} {P : Ideal Zb} {s : G} (hs : ∀ g, g ∈ Gal K ↔ s⁻¹ * g * s ∈ Gal K)
    (hN : ∀ g : G, ∀ h ∈ Gal N, g * h * g⁻¹ ∈ Gal N) {g : G} (hg : g ∈ Ine (s⁻¹ • P) ⊓ Gal K ⊓ Gal N) :
    s * g * s⁻¹ ∈ Ine P ⊓ Gal K ⊓ Gal N := by
  refine ⟨⟨?_, ?_⟩, hN s g hg.2⟩
  · have h := mem_Ine_smul.1 hg.1.1
    rwa [inv_inv] at h
  · show s * g * s⁻¹ ∈ Gal K
    rw [hs]
    simpa [mul_assoc] using hg.1.2

theorem to_A {K N : Fld} {P : Ideal Zb} {s : G} (hs : ∀ g, g ∈ Gal K ↔ s⁻¹ * g * s ∈ Gal K)
    (hN : ∀ g : G, ∀ h ∈ Gal N, g * h * g⁻¹ ∈ Gal N) {h : G} (hh : h ∈ Ine P ⊓ Gal K ⊓ Gal N) :
    s⁻¹ * h * s ∈ Ine (s⁻¹ • P) ⊓ Gal K ⊓ Gal N := by
  refine ⟨⟨?_, (hs h).1 hh.1.2⟩, ?_⟩
  · show s⁻¹ * h * s ∈ Ine (s⁻¹ • P)
    rw [mem_Ine_smul, inv_inv]
    simpa [mul_assoc] using hh.1.1
  · have := hN s⁻¹ h hh.2
    rwa [inv_inv] at this

theorem small_le {K N N' : Fld} {P : Ideal Zb} (h : N ≤ N') : Ine P ⊓ Gal K ⊓ Gal N' ≤ Ine P ⊓ Gal K ⊓ Gal N :=
  fun _ hg => ⟨hg.1, Gal_anti h hg.2⟩

theorem small_iff {K : Fld} {P : Ideal Zb} {s : G} (hs : ∀ g, g ∈ Gal K ↔ s⁻¹ * g * s ∈ Gal K) (Q : G → Prop) :
    (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine (s⁻¹ • P) ⊓ Gal K ⊓ Gal N, Q g) ↔
      (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ Ine P ⊓ Gal K ⊓ Gal N, Q (s⁻¹ * h * s)) := by
  constructor
  · rintro ⟨N, hN, e⟩
    obtain ⟨N', hN', hle, hn⟩ := exists_normal N
    exact ⟨N', hN', fun h hh => e _ (small_le hle (to_A hs hn hh))⟩
  · rintro ⟨N, hN, e⟩
    obtain ⟨N', hN', hle, hn⟩ := exists_normal N
    refine ⟨N', hN', fun g hg => ?_⟩
    have := e _ (small_le hle (to_B hs hn hg))
    simpa [mul_assoc] using this

theorem nz_iff {m : ℕ} {K : Fld} {P : Ideal Zb} {s : G} (hs : ∀ g, g ∈ Gal K ↔ s⁻¹ * g * s ∈ Gal K)
    (r : Rep m (Ol p)) : InertiaImageInfinite K (s⁻¹ • P) r ↔ InertiaImageInfinite K P (cjR s r) := by
  constructor
  · intro h N hN
    obtain ⟨N', hN', hle, hn⟩ := exists_normal N
    obtain ⟨g, hg, hr⟩ := h N' hN'
    refine ⟨s * g * s⁻¹, small_le hle (to_B hs hn hg), ?_⟩
    simpa [cjR, mul_assoc] using hr
  · intro h N hN
    obtain ⟨N', hN', hle, hn⟩ := exists_normal N
    obtain ⟨g, hg, hr⟩ := h N' hN'
    exact ⟨s⁻¹ * g * s, small_le hle (to_A hs hn hg), hr⟩

end DeRhamReciprocity.F.JordanTypeRanks.JordanTypeConjugation

namespace DeRhamReciprocity.F.JordanTypeRanks

theorem jCj_holds : JCj := by
  intro p _ m K P r s _ _ _ _ hs β
  unfold HasJordanType
  rw [JordanTypeConjugation.nz_iff hs r, JordanTypeConjugation.small_iff hs]
  rfl

end DeRhamReciprocity.F.JordanTypeRanks
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.JordanTypeRanks.WeilDeligneInertiaData

variable {p : ℕ} [Fact p.Prime]

theorem rep_one {m : ℕ} {H : Subgroup G} {r : Rep m (Ol p)} (hr : IsRep H r) : r 1 = 1 := by
  have h := hr.1 1 H.one_mem 1 H.one_mem
  rw [one_mul] at h
  exact (mul_eq_left.1 h.symm)

theorem gen_hom {m : ℕ} {H : Subgroup G} {r : Rep m (Ol p)} (hr : IsRep H r) :
    IsHom H (fun g => ((gen r g).val : Matrix (Fin m) (Fin m) (Ql p))) := by
  intro a ha b hb
  simp only [gen, hr.1 a ha b hb, map_mul, Units.val_mul]

theorem gen_one {m : ℕ} {H : Subgroup G} {r : Rep m (Ol p)} (hr : IsRep H r) :
    ((gen r 1).val : Matrix (Fin m) (Fin m) (Ql p)) = 1 := by
  simp [gen, rep_one hr]

theorem one_rep {m : ℕ} {K : Fld} {P : Ideal Zb} [FiniteDimensional ℚ K] [P.IsMaximal] (hp : (p : Zb) ∉ P)
    {r : Rep m (Ol p)} (hr : IsRep (loc K P) r) :
    ∃ (N : Fld) (f : G → Ql p) (X : Matrix (Fin m) (Fin m) (Ql p)), FiniteDimensional ℚ N ∧ IsNilpotent X ∧
      WeilDeligneTheory.IsTameInertiaHom K P f ∧ ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N, (gen r g).val = IsNilpotent.exp (f g • X) := by
  obtain ⟨V, F, f, _, hf, e⟩ := WeilDeligneTheory.exists_isAttachedWeilDeligne hp (gen_hom hr) (gen_one hr) hr.2
  obtain ⟨N, hN, hs⟩ := V.smooth
  refine ⟨N, f, V.N, hN, V.nil, hf, fun g hg => ?_⟩
  have hII : g ∈ WeilDeligneTheory.LocalInertiaGroup K P := hg.1
  have e0 := e 0 g hII ⟨g, WeilDeligneTheory.localInertiaGroup_le_weilGroup hII⟩ (by simp)
  rw [hs ⟨g, WeilDeligneTheory.localInertiaGroup_le_weilGroup hII⟩ hII hg.2, one_mul] at e0
  exact e0

theorem mem_sup {P : Ideal Zb} {K N N' : Fld} {g : G} (hg : g ∈ Ine P ⊓ Gal K ⊓ Gal (N ⊔ N')) :
    g ∈ Ine P ⊓ Gal K ⊓ Gal N ∧ g ∈ Ine P ⊓ Gal K ⊓ Gal N' := by
  rw [Gal_sup] at hg
  exact ⟨⟨hg.1, hg.2.1⟩, ⟨hg.1, hg.2.2⟩⟩

theorem two_rep {m m' : ℕ} {K : Fld} {P : Ideal Zb} [FiniteDimensional ℚ K] [P.IsMaximal] (hp : (p : Zb) ∉ P)
    {r : Rep m (Ol p)} {r' : Rep m' (Ol p)} (hr : IsRep (loc K P) r) (hr' : IsRep (loc K P) r') :
    ∃ (N : Fld) (t : G → Ql p) (X : Matrix (Fin m) (Fin m) (Ql p)) (X' : Matrix (Fin m') (Fin m') (Ql p)),
      FiniteDimensional ℚ N ∧ IsNilpotent X ∧ IsNilpotent X' ∧ ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N,
        (gen r g).val = IsNilpotent.exp (t g • X) ∧ (gen r' g).val = IsNilpotent.exp (t g • X') := by
  obtain ⟨t, ht⟩ := WeilDeligneTheory.exists_kummer_character₃ hp
  obtain ⟨N, f, X, hN, hX, hf, e⟩ := one_rep hp hr
  obtain ⟨N', f', X', hN', hX', hf', e'⟩ := one_rep hp hr'
  obtain ⟨c, c0, hc⟩ := ht.prop hp hf
  obtain ⟨c', _, hc'⟩ := ht.prop hp hf'
  have := hN; have := hN'
  refine ⟨N ⊔ N', f, X, (c' / c) • X', inferInstance, hX, hX'.smul _, fun g hg => ?_⟩
  obtain ⟨h1, h2⟩ := mem_sup hg
  refine ⟨e g h1, ?_⟩
  rw [e' g h2, smul_smul]
  have hII : g ∈ WeilDeligneTheory.LocalInertiaGroup K P := h1.1
  congr 2
  rw [hc g hII, hc' g hII]
  field_simp

end DeRhamReciprocity.F.JordanTypeRanks.WeilDeligneInertiaData

namespace DeRhamReciprocity.F.JordanTypeRanks

theorem grothendieckUnipotentInertia_holds : GrothendieckUnipotentInertia := by
  intro p _ m m' K P r r' hK hP hp hr hr'
  have := hK
  exact WeilDeligneInertiaData.two_rep hp hr hr'

end DeRhamReciprocity.F.JordanTypeRanks
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.JordanTypeRanks.JordanTypeExistence
open DeRhamReciprocity.F

variable {p : ℕ} [Fact p.Prime]

theorem eq_one_of_gen {m : ℕ} {r : Rep m (Ol p)} {g : G}
    (h : ((gen r g).val : Matrix (Fin m) (Fin m) (Ql p)) = 1) : r g = 1 := by
  have hinj : Function.Injective (algebraMap (Ol p) (Ql p)) := Subtype.val_injective
  have h2 : (r g).val.map (algebraMap (Ol p) (Ql p)) = (1 : Matrix (Fin m) (Fin m) (Ol p)).map (algebraMap (Ol p) (Ql p)) := by
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    exact h
  exact Units.ext (Matrix.map_injective hinj h2)

theorem jordanType_exp_smul (hE : ExpRk) {m : ℕ} {X : Matrix (Fin m) (Fin m) (Ql p)} (hX : IsNilpotent X) {β : Multiset ℕ}
    (h0 : 0 ∉ β) (hs : β.sum = m) (hr : ∀ i : ℕ, (X ^ i).rank = (β.map fun b => b - i).sum) {c : Ql p} (hc : c ≠ 0) :
    JT (IsNilpotent.exp (c • X)) β := by
  obtain ⟨hn, hk⟩ := hE p m X c hX hc
  exact ⟨IsNilpotent.isNilpotent_exp_sub_one hn, h0, hs, fun i => (hk i).trans (hr i)⟩

theorem exists_hasJordanType (hU : GrothendieckUnipotentInertia) (hT : NilpotentHasJordanType) (hE : ExpRk) {m : ℕ} {K : Fld} {P : Ideal Zb} {r : Rep m (Ol p)}
    (hK : FiniteDimensional ℚ K) (hP : P.IsMaximal) (hp : (p : Zb) ∉ P) (hr : IsRep (loc K P) r) :
    ∃ β, HasJordanType K P r β := by
  by_cases hz : InertiaImageInfinite K P r
  · obtain ⟨N, t, X, X', hN, hX, hX', e⟩ := hU p m m K P r r hK hP hp hr hr
    obtain ⟨β, h0, hs, hk⟩ := hT (Ql p) m X hX
    refine ⟨β, fun _ => ⟨N, hN, fun g hg => ?_⟩, fun h => absurd hz h⟩
    by_cases ht : t g = 0
    · left
      apply eq_one_of_gen
      rw [(e g hg).1, ht, zero_smul, IsNilpotent.exp_zero]
    · right
      rw [(e g hg).1]
      exact jordanType_exp_smul hE hX h0 hs hk ht
  · exact ⟨Multiset.replicate m 1, fun h => absurd h hz, fun _ => rfl⟩

end DeRhamReciprocity.F.JordanTypeRanks.JordanTypeExistence

namespace DeRhamReciprocity.F.JordanTypeRanks

theorem jEx_of (hU : GrothendieckUnipotentInertia) (hT : NilpotentHasJordanType) (hE : ExpRk) : JordanTypeExistence₂ :=
  fun _ _ _ _ _ _ hK hP hp hr => JordanTypeExistence.exists_hasJordanType hU hT hE hK hP hp hr

end DeRhamReciprocity.F.JordanTypeRanks
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.JordanTypeRanks.JordanTypeUniqueness
open DeRhamReciprocity.F

variable {p : ℕ} [Fact p.Prime]

theorem eq_zero_of_rank {m : ℕ} {A : Matrix (Fin m) (Fin m) (Ql p)} (h : A.rank = 0) : A = 0 := by
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
  ext i j
  have := congrArg (fun f => f (Pi.single j 1) i) h
  simpa [Matrix.mulVec_single] using this

theorem eq_one_of_jordanType_replicate_one {m : ℕ} {u : Matrix (Fin m) (Fin m) (Ql p)} (h : JT u (Multiset.replicate m 1)) : u = 1 := by
  have h1 := h.2.2.2 1
  simp at h1
  exact sub_eq_zero.1 (eq_zero_of_rank h1)

def cj {m : ℕ} (Z : GL (Fin m) (Ql p)) : Matrix (Fin m) (Fin m) (Ql p) →+* Matrix (Fin m) (Fin m) (Ql p) where
  toFun A := Z.val * A * Z⁻¹.val
  map_one' := by simp
  map_mul' A B := by simp only [mul_assoc, Units.inv_mul_cancel_left]
  map_zero' := by simp
  map_add' A B := by simp [mul_add, add_mul]

theorem conjugationRingHom_apply {m : ℕ} (Z : GL (Fin m) (Ql p)) (A : Matrix (Fin m) (Fin m) (Ql p)) :
    cj Z A = Z.val * A * Z⁻¹.val := rfl

theorem rank_conjugationRingHom {m : ℕ} (Z : GL (Fin m) (Ql p)) (A : Matrix (Fin m) (Fin m) (Ql p)) : (cj Z A).rank = A.rank := by
  rw [conjugationRingHom_apply, Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).1 (Z⁻¹).isUnit),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).1 Z.isUnit)]

theorem rank_cj_sub_one_pow {m : ℕ} (Z : GL (Fin m) (Ql p)) (A : Matrix (Fin m) (Fin m) (Ql p)) (i : ℕ) :
    ((cj Z A - 1) ^ i).rank = ((A - 1) ^ i).rank := by
  have e : cj Z A - 1 = cj Z (A - 1) := by rw [map_sub, map_one]
  rw [e, ← map_pow, rank_conjugationRingHom]

theorem exp_conjugationRingHom {m : ℕ} (Z : GL (Fin m) (Ql p)) {A : Matrix (Fin m) (Fin m) (Ql p)} (hA : IsNilpotent A) :
    IsNilpotent.exp (cj Z A) = cj Z (IsNilpotent.exp A) :=
  (IsNilpotent.map_exp hA (cj Z)).symm

theorem small_triv {m : ℕ} {K : Fld} {P : Ideal Zb} {r : Rep m (Ol p)} (h : ¬ InertiaImageInfinite K P r) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N, r g = 1 := by
  unfold InertiaImageInfinite at h
  push_neg at h
  exact h

theorem gen_eq_one {m : ℕ} {r : Rep m (Ol p)} {g : G} (h : r g = 1) : gen r g = 1 := by
  simp [gen, h]

theorem one_of_gen {m : ℕ} {r : Rep m (Ol p)} {g : G} (h : gen r g = 1) : r g = 1 :=
  JordanTypeExistence.eq_one_of_gen (by rw [h]; rfl)

theorem monEq_triv {m : ℕ} {K : Fld} {P : Ideal Zb} {r r' : Rep m (Ol p)} (h : ¬ InertiaImageInfinite K P r) (h' : ¬ InertiaImageInfinite K P r') :
    MonEq K P r r' := by
  obtain ⟨N, hN, e⟩ := small_triv h
  obtain ⟨N', hN', e'⟩ := small_triv h'
  have := hN; have := hN'
  refine ⟨N ⊔ N', 1, inferInstance, fun g hg => ?_⟩
  obtain ⟨h1, h2⟩ := WeilDeligneInertiaData.mem_sup hg
  rw [gen_eq_one (e g h1), gen_eq_one (e' g h2)]
  simp

theorem not_monEq {m : ℕ} {K : Fld} {P : Ideal Zb} {r r' : Rep m (Ol p)} (h : InertiaImageInfinite K P r) (h' : ¬ InertiaImageInfinite K P r') :
    ¬ MonEq K P r r' := by
  rintro ⟨N, X, hN, e⟩
  obtain ⟨N', hN', e'⟩ := small_triv h'
  have := hN; have := hN'
  obtain ⟨g, hg, hr⟩ := h (N ⊔ N') inferInstance
  obtain ⟨h1, h2⟩ := WeilDeligneInertiaData.mem_sup hg
  apply hr
  apply one_of_gen
  rw [e g h1, gen_eq_one (e' g h2)]
  simp

theorem not_monEq' {m : ℕ} {K : Fld} {P : Ideal Zb} {r r' : Rep m (Ol p)} (h : ¬ InertiaImageInfinite K P r) (h' : InertiaImageInfinite K P r') :
    ¬ MonEq K P r r' := by
  rintro ⟨N, X, hN, e⟩
  obtain ⟨N', hN', e'⟩ := small_triv h
  have := hN; have := hN'
  obtain ⟨g, hg, hr⟩ := h' (N ⊔ N') inferInstance
  obtain ⟨h1, h2⟩ := WeilDeligneInertiaData.mem_sup hg
  apply hr
  apply one_of_gen
  have e1 := e g h1
  rw [gen_eq_one (e' g h2)] at e1
  have e2 : gen r' g = X⁻¹ * 1 * X := by rw [e1]; group
  rw [e2]
  simp

theorem ne_rep {m : ℕ} {K : Fld} {P : Ideal Zb} {r : Rep m (Ol p)} {β : Multiset ℕ} (hz : InertiaImageInfinite K P r)
    (hJ : HasJordanType K P r β) : β ≠ Multiset.replicate m 1 := by
  intro hb
  obtain ⟨N, hN, e⟩ := hJ.1 hz
  obtain ⟨g, hg, hr⟩ := hz N hN
  rcases e g hg with h | h
  · exact hr h
  · rw [hb] at h
    exact hr (JordanTypeExistence.eq_one_of_gen (eq_one_of_jordanType_replicate_one h))

theorem ranks_of (hE : ExpRk) {m : ℕ} {K : Fld} {P : Ideal Zb} {r : Rep m (Ol p)} {β : Multiset ℕ} {N0 : Fld}
    {t : G → Ql p} {X : Matrix (Fin m) (Fin m) (Ql p)} (hN0 : FiniteDimensional ℚ N0)
    (e : ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N0, (gen r g).val = IsNilpotent.exp (t g • X)) (hX : IsNilpotent X)
    (hz : InertiaImageInfinite K P r) (hJ : HasJordanType K P r β) : ∀ i : ℕ, (X ^ i).rank = (β.map fun b => b - i).sum := by
  obtain ⟨N1, hN1, e1⟩ := hJ.1 hz
  have := hN0; have := hN1
  obtain ⟨g, hg, hr⟩ := hz (N0 ⊔ N1) inferInstance
  obtain ⟨h0, h1⟩ := WeilDeligneInertiaData.mem_sup hg
  have ht : t g ≠ 0 := fun ht => hr (JordanTypeExistence.eq_one_of_gen (by rw [e g h0, ht, zero_smul, IsNilpotent.exp_zero]))
  rcases e1 g h1 with h | h
  · exact absurd h hr
  intro i
  rw [← (hE p m X (t g) hX ht).2 i, ← e g h0]
  exact h.2.2.2 i

theorem both_iff (hU : GrothendieckUnipotentInertia) (hE : ExpRk) (hC : NilpotentConjOfRanks) (hY : JordanTypeUnique) {m : ℕ} {K : Fld} {P : Ideal Zb}
    {r r' : Rep m (Ol p)} {β β' : Multiset ℕ} (hK : FiniteDimensional ℚ K) (hP : P.IsMaximal) (hp : (p : Zb) ∉ P)
    (hr : IsRep (loc K P) r) (hr' : IsRep (loc K P) r') (hz : InertiaImageInfinite K P r) (hz' : InertiaImageInfinite K P r')
    (hJ : HasJordanType K P r β) (hJ' : HasJordanType K P r' β') : β = β' ↔ MonEq K P r r' := by
  constructor
  · intro hb
    subst hb
    obtain ⟨N0, t, X, X', hN0, hX, hX', e⟩ := hU p m m K P r r' hK hP hp hr hr'
    have rk := ranks_of hE hN0 (fun g hg => (e g hg).1) hX hz hJ
    have rk' := ranks_of hE hN0 (fun g hg => (e g hg).2) hX' hz' hJ'
    obtain ⟨Y, hY⟩ := hC (Ql p) m X X' hX hX' (fun i => (rk i).trans (rk' i).symm)
    refine ⟨N0, Y⁻¹, hN0, fun g hg => ?_⟩
    apply Units.ext
    have hc : t g • (Y.val * X * Y⁻¹.val) = cj Y (t g • X) := by
      rw [conjugationRingHom_apply, mul_smul_comm, smul_mul_assoc]
    rw [Units.val_mul, Units.val_mul, (e g hg).1, (e g hg).2, hY, hc, exp_conjugationRingHom Y (hX.smul _), conjugationRingHom_apply, inv_inv]
    simp [mul_assoc]
  · rintro ⟨N3, Z, hN3, e3⟩
    obtain ⟨N1, hN1, e1⟩ := hJ.1 hz
    obtain ⟨N2, hN2, e2⟩ := hJ'.1 hz'
    have := hN1; have := hN2; have := hN3
    obtain ⟨g, hg, hr⟩ := hz (N3 ⊔ (N1 ⊔ N2)) inferInstance
    obtain ⟨h3, h12⟩ := WeilDeligneInertiaData.mem_sup hg
    obtain ⟨h1, h2⟩ := WeilDeligneInertiaData.mem_sup h12
    have hr' : r' g ≠ 1 := fun h => hr (one_of_gen (by rw [e3 g h3, gen_eq_one h]; simp))
    rcases e1 g h1 with h | j1
    · exact absurd h hr
    rcases e2 g h2 with h | j2
    · exact absurd h hr'
    refine hY β β' j1.2.1 j2.2.1 (fun i => ?_)
    rw [← j1.2.2.2 i, ← j2.2.2.2 i, e3 g h3, Units.val_mul, Units.val_mul, ← conjugationRingHom_apply, rank_cj_sub_one_pow]

end DeRhamReciprocity.F.JordanTypeRanks.JordanTypeUniqueness

namespace DeRhamReciprocity.F.JordanTypeRanks

theorem jUn_of (hU : GrothendieckUnipotentInertia) (hE : ExpRk) (hC : NilpotentConjOfRanks) (hY : JordanTypeUnique) : JUn := by
  intro p _ m K P r r' β β' hK hP hp hr hr' hJ hJ'
  by_cases hz : InertiaImageInfinite K P r <;> by_cases hz' : InertiaImageInfinite K P r'
  · exact JordanTypeUniqueness.both_iff hU hE hC hY hK hP hp hr hr' hz hz' hJ hJ'
  · rw [hJ'.2 hz']
    exact ⟨fun h => absurd h (JordanTypeUniqueness.ne_rep hz hJ), fun h => absurd h (JordanTypeUniqueness.not_monEq hz hz')⟩
  · rw [hJ.2 hz]
    exact ⟨fun h => absurd h.symm (JordanTypeUniqueness.ne_rep hz' hJ'), fun h => absurd h (JordanTypeUniqueness.not_monEq' hz hz')⟩
  · rw [hJ.2 hz, hJ'.2 hz']
    exact ⟨fun _ => JordanTypeUniqueness.monEq_triv hz hz', fun _ => rfl⟩

end DeRhamReciprocity.F.JordanTypeRanks
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.JordanTypeRanks.JordanTypeTensor
open DeRhamReciprocity.F PolarisedDeformation

variable {p : ℕ} [Fact p.Prime]

def krL (m m' : ℕ) : Matrix (Fin m) (Fin m) (Ql p) →+* Matrix (Fin (m * m')) (Fin (m * m')) (Ql p) :=
  (Matrix.reindexAlgEquiv (Ql p) (Ql p) finProdFinEquiv).toRingEquiv.toRingHom.comp
    { toFun := fun A => A ⊗ₖ (1 : Matrix (Fin m') (Fin m') (Ql p))
      map_one' := Matrix.one_kronecker_one
      map_mul' := fun A B => by rw [← Matrix.mul_kronecker_mul, one_mul]
      map_zero' := Matrix.zero_kronecker _
      map_add' := fun A B => Matrix.add_kronecker _ _ _ }

def krR (m m' : ℕ) : Matrix (Fin m) (Fin m) (Ql p) →+* Matrix (Fin (m' * m)) (Fin (m' * m)) (Ql p) :=
  (Matrix.reindexAlgEquiv (Ql p) (Ql p) finProdFinEquiv).toRingEquiv.toRingHom.comp
    { toFun := fun A => (1 : Matrix (Fin m') (Fin m') (Ql p)) ⊗ₖ A
      map_one' := Matrix.one_kronecker_one
      map_mul' := fun A B => by rw [← Matrix.mul_kronecker_mul, one_mul]
      map_zero' := Matrix.kronecker_zero _
      map_add' := fun A B => Matrix.kronecker_add _ _ _ }

theorem kroneckerLeftHom_apply (m m' : ℕ) (A : Matrix (Fin m) (Fin m) (Ql p)) :
    krL m m' A = Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) A 1) := rfl

theorem kroneckerRightHom_apply (m m' : ℕ) (A : Matrix (Fin m) (Fin m) (Ql p)) :
    krR m m' A = Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.kroneckerMap (· * ·) 1 A) := rfl

theorem jordanType_map_of_rank_mul {m n c : ℕ} (φ : Matrix (Fin m) (Fin m) (Ql p) →+* Matrix (Fin n) (Fin n) (Ql p)) (hn : n = c * m)
    (hφ : ∀ A, (φ A).rank = c * A.rank) {u : Matrix (Fin m) (Fin m) (Ql p)} {β : Multiset ℕ} (h : JT u β) :
    JT (φ u) (c • β) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, fun i => ?_⟩
  · rw [← map_one φ, ← map_sub]
    exact h1.map φ
  · rw [Multiset.mem_nsmul]
    exact fun hh => h2 hh.2
  · rw [Multiset.sum_nsmul, h3, hn, smul_eq_mul]
  · rw [← map_one φ, ← map_sub, ← map_pow, hφ, h4 i, Multiset.map_nsmul, Multiset.sum_nsmul, smul_eq_mul]

theorem val_generalLinear_kronecker {A : Type} [CommRing A] {m m' : ℕ} (x : GL (Fin m) A) (y : GL (Fin m') A) :
    (Matrix.GeneralLinearGroup.kronecker x y).val = x.val ⊗ₖ y.val := rfl

theorem generic_tensor_val_of_right_eq_one {m m' : ℕ} {r : Rep m (Ol p)} {w : Rep m' (Ol p)} {g : G} (h : w g = 1) :
    (gen (tn r w) g).val = krL m m' (gen r g).val := by
  ext i j
  simp [gen, tn, h, val_generalLinear_kronecker, kroneckerLeftHom_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, apply_ite]
  split_ifs <;> simp_all

theorem generic_tensor_val_of_left_eq_one {m m' : ℕ} {r : Rep m (Ol p)} {w : Rep m' (Ol p)} {g : G} (h : w g = 1) :
    (gen (tn w r) g).val = krR m m' (gen r g).val := by
  ext i j
  simp [gen, tn, h, val_generalLinear_kronecker, kroneckerRightHom_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, apply_ite]
  split_ifs <;> simp_all

theorem tensor_apply_eq_one {m m' : ℕ} {r : Rep m (Ol p)} {w : Rep m' (Ol p)} {g : G} (h : r g = 1) (h' : w g = 1) :
    tn r w g = 1 := by
  apply Units.ext
  simp [tn, h, h', val_generalLinear_kronecker]

theorem hasJordanType_gen {m n c : ℕ} {K : Fld} {P : Ideal Zb} {r : Rep m (Ol p)} {R : Rep n (Ol p)} {β : Multiset ℕ}
    (φ : Matrix (Fin m) (Fin m) (Ql p) →+* Matrix (Fin n) (Fin n) (Ql p)) (hn : n = c * m)
    (hφ : ∀ A, (φ A).rank = c * A.rank) {N2 : Fld} (hN2 : FiniteDimensional ℚ N2)
    (hgen : ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N2, (gen R g).val = φ (gen r g).val)
    (hone : ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N2, r g = 1 → R g = 1) (hJ : HasJordanType K P r β) : HasJordanType K P R (c • β) := by
  have := hN2
  refine ⟨fun _ => ?_, fun hR => ?_⟩
  · by_cases hz : InertiaImageInfinite K P r
    · obtain ⟨N1, hN1, e1⟩ := hJ.1 hz
      have := hN1
      refine ⟨N1 ⊔ N2, inferInstance, fun g hg => ?_⟩
      obtain ⟨h1, h2⟩ := WeilDeligneInertiaData.mem_sup hg
      rcases e1 g h1 with h | j
      · exact Or.inl (hone g h2 h)
      · right
        rw [hgen g h2]
        exact jordanType_map_of_rank_mul φ hn hφ j
    · obtain ⟨N1, hN1, e1⟩ := JordanTypeUniqueness.small_triv hz
      have := hN1
      exact ⟨N1 ⊔ N2, inferInstance, fun g hg =>
        Or.inl (hone g (WeilDeligneInertiaData.mem_sup hg).2 (e1 g (WeilDeligneInertiaData.mem_sup hg).1))⟩
  · by_cases hc : c = 0
    · subst hc
      simp [hn]
    by_cases hz : InertiaImageInfinite K P r
    · exfalso
      apply hR
      intro N hN
      have := hN
      obtain ⟨g, hg, hr⟩ := hz (N ⊔ N2) inferInstance
      obtain ⟨h1, h2⟩ := WeilDeligneInertiaData.mem_sup hg
      refine ⟨g, ⟨⟨hg.1.1, hg.1.2⟩, (WeilDeligneInertiaData.mem_sup hg).1.2⟩, fun h1' => hr ?_⟩
      have e := hgen g h2
      rw [JordanTypeUniqueness.gen_eq_one h1', Units.val_one] at e
      have e' : φ ((gen r g).val - 1) = 0 := by rw [map_sub, ← e, map_one, sub_self]
      have rk := hφ ((gen r g).val - 1)
      rw [e', Matrix.rank_zero] at rk
      have rk0 : ((gen r g).val - 1).rank = 0 := by
        rcases mul_eq_zero.1 rk.symm with h | h
        · exact absurd h hc
        · exact h
      exact JordanTypeExistence.eq_one_of_gen (sub_eq_zero.1 (JordanTypeUniqueness.eq_zero_of_rank rk0))
    · rw [hJ.2 hz, Multiset.nsmul_replicate, hn]

theorem triv_of {m : ℕ} {K : Fld} {P : Ideal Zb} {r : Rep m (Ol p)} (hJ : HasJordanType K P r (Multiset.replicate m 1)) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N, r g = 1 := by
  by_cases hz : InertiaImageInfinite K P r
  · obtain ⟨N, hN, e⟩ := hJ.1 hz
    exact ⟨N, hN, fun g hg => (e g hg).elim id fun j => JordanTypeExistence.eq_one_of_gen (JordanTypeUniqueness.eq_one_of_jordanType_replicate_one j)⟩
  · exact JordanTypeUniqueness.small_triv hz

end DeRhamReciprocity.F.JordanTypeRanks.JordanTypeTensor

namespace DeRhamReciprocity.F.JordanTypeRanks

theorem jTn_of (hR : RankKroneckerOne) : JTn := by
  intro p _ m m' K P r r' β hK hP hp hr hr' hJ hJ'
  obtain ⟨N2, hN2, e2⟩ := JordanTypeTensor.triv_of hJ'
  refine ⟨JordanTypeTensor.hasJordanType_gen (JordanTypeTensor.krL m m') (Nat.mul_comm m m')
    (fun A => by rw [JordanTypeTensor.kroneckerLeftHom_apply]; exact (hR (Ql p) m m' A).1) hN2
    (fun g hg => JordanTypeTensor.generic_tensor_val_of_right_eq_one (e2 g hg)) (fun g hg h => JordanTypeTensor.tensor_apply_eq_one h (e2 g hg)) hJ,
    JordanTypeTensor.hasJordanType_gen (JordanTypeTensor.krR m m') rfl
    (fun A => by rw [JordanTypeTensor.kroneckerRightHom_apply]; exact (hR (Ql p) m m' A).2) hN2
    (fun g hg => JordanTypeTensor.generic_tensor_val_of_left_eq_one (e2 g hg)) (fun g hg h => JordanTypeTensor.tensor_apply_eq_one (e2 g hg) h) hJ⟩

end DeRhamReciprocity.F.JordanTypeRanks
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace DeRhamReciprocity.F.JordanTypeRanks.JordanTypeSymPower
open DeRhamReciprocity.F

variable {p : ℕ} [Fact p.Prime]

theorem symMat_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (k : ℕ) (x : Matrix (Fin 2) (Fin 2) A) :
    symMat k (x.map f) = (symMat k x).map f := by
  ext i j
  simp only [symMat, Matrix.map_apply]
  rw [← Polynomial.coeff_map]
  simp [Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_add]

theorem symMat_one {A : Type} [CommRing A] (k : ℕ) : symMat k (1 : Matrix (Fin 2) (Fin 2) A) = 1 := by
  ext i j
  simp [symMat, Matrix.one_apply, Polynomial.coeff_X_pow, Fin.ext_iff, eq_comm]

theorem gen_sym {k : ℕ} {H : Subgroup G} {Y : Rep 2 (Ol p)} {S : Rep (k + 1) (Ol p)} (hS : IsSym k H Y S) {g : G}
    (hg : g ∈ H) : (gen S g).val = symMat k (gen Y g).val := by
  show (S g).val.map (algebraMap (Ol p) (Ql p)) = symMat k ((Y g).val.map (algebraMap (Ol p) (Ql p)))
  rw [symMat_map, hS g hg]

theorem jordanType_symMat (hS : RkSym) {k : ℕ} {u : Matrix (Fin 2) (Fin 2) (Ql p)} (hu : IsNilpotent (u - 1)) (h1 : u ≠ 1) :
    JT (symMat k u) {k + 1} := by
  have rk := hS p k u hu h1
  refine ⟨⟨k + 1, JordanTypeUniqueness.eq_zero_of_rank (by rw [rk]; simp)⟩, by simp, by simp, fun i => ?_⟩
  rw [rk i]
  simp

theorem sym_ne_one (hS : RkSym) {k : ℕ} {u : Matrix (Fin 2) (Fin 2) (Ql p)} (hu : IsNilpotent (u - 1)) (h1 : u ≠ 1)
    (hk : k ≠ 0) : symMat k u ≠ 1 := by
  intro h
  have rk := hS p k u hu h1 1
  rw [h, sub_self, pow_one, Matrix.rank_zero] at rk
  omega

end DeRhamReciprocity.F.JordanTypeRanks.JordanTypeSymPower

namespace DeRhamReciprocity.F.JordanTypeRanks
open JordanTypeSymPower

theorem jSym_of (hU : GrothendieckUnipotentInertia) (hS : RkSym) : JordanTypeSymPower₂ := by
  intro p _ K P Y k S hK hP hp hY hSym
  obtain ⟨N0, t, X, X', hN0, hX, hX', e⟩ := hU p 2 2 K P Y Y hK hP hp hY hY
  have key : ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N0,
      Y g = 1 ∨ (IsNilpotent ((gen Y g).val - 1) ∧ (gen Y g).val ≠ 1) := by
    intro g hg
    by_cases h : Y g = 1
    · exact Or.inl h
    · refine Or.inr ⟨?_, fun h' => h (JordanTypeExistence.eq_one_of_gen h')⟩
      rw [(e g hg).1]
      exact IsNilpotent.isNilpotent_exp_sub_one (hX.smul _)
  have Sone : ∀ g ∈ Gal K, Y g = 1 → S g = 1 := fun g hg h => JordanTypeExistence.eq_one_of_gen (by
    rw [gen_sym hSym hg, JordanTypeUniqueness.gen_eq_one h, Units.val_one, symMat_one])
  constructor
  · intro hz
    refine ⟨fun _ => ⟨N0, hN0, fun g hg => ?_⟩, fun hS' => ?_⟩
    · rcases key g hg with h | ⟨hu, h1⟩
      · exact Or.inl (Sone g hg.1.2 h)
      · right
        rw [gen_sym hSym hg.1.2]
        exact jordanType_symMat hS hu h1
    · rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        rfl
      · exfalso
        apply hS'
        intro N hN
        have := hN; have := hN0
        obtain ⟨g, hg, hr⟩ := hz (N ⊔ N0) inferInstance
        obtain ⟨h1, h2⟩ := WeilDeligneInertiaData.mem_sup hg
        refine ⟨g, h1, fun hS1 => ?_⟩
        rcases key g h2 with h | ⟨hu, hne⟩
        · exact hr h
        apply sym_ne_one hS hu hne hk.ne'
        rw [← gen_sym hSym h2.1.2, JordanTypeUniqueness.gen_eq_one hS1, Units.val_one]
  · intro hz
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    obtain ⟨N, hN, e1⟩ := JordanTypeUniqueness.small_triv hz
    exact ⟨N, hN, fun g hg => Or.inl (Sone g hg.1.2 (e1 g hg))⟩

end DeRhamReciprocity.F.JordanTypeRanks
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.JordanTypeRanks.JordanTypeBlockSum
open DeRhamReciprocity.F

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I] {N d : ℕ}

def psi (e : Fin N ≃ I × Fin d) : (I → Matrix (Fin d) (Fin d) (Ql p)) →+* Matrix (Fin N) (Fin N) (Ql p) :=
  (Matrix.reindexAlgEquiv (Ql p) (Ql p) (e.trans (Equiv.prodComm _ _)).symm).toRingEquiv.toRingHom.comp
    (Matrix.blockDiagonalRingHom (Fin d) I (Ql p))

theorem psi_apply (e : Fin N ≃ I × Fin d) (D : I → Matrix (Fin d) (Fin d) (Ql p)) :
    psi e D = Matrix.reindex (e.trans (Equiv.prodComm _ _)).symm (e.trans (Equiv.prodComm _ _)).symm
      (Matrix.blockDiagonal D) := rfl

theorem psi_entry (e : Fin N ≃ I × Fin d) (D : I → Matrix (Fin d) (Fin d) (Ql p)) (s t : Fin N) :
    psi e D s t = if (e s).1 = (e t).1 then D (e s).1 (e s).2 (e t).2 else 0 := by
  rw [psi_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  simp [Matrix.blockDiagonal_apply]

theorem psi_inj (e : Fin N ≃ I × Fin d) : Function.Injective (psi (p := p) e) := by
  intro D D' h
  rw [psi_apply, psi_apply] at h
  exact Matrix.blockDiagonal_injective ((Matrix.reindex _ _).injective h)

theorem card_eq (e : Fin N ≃ I × Fin d) : N = Fintype.card I * d := by
  have := Fintype.card_congr e
  simpa [Fintype.card_prod] using this

theorem jordanType_block_sum (hR : RkBlk) (e : Fin N ≃ I × Fin d) {D : I → Matrix (Fin d) (Fin d) (Ql p)} {β : I → Multiset ℕ}
    (h : ∀ i, JT (D i) (β i)) : JT (psi e D) (∑ i, β i) := by
  have hsub : ∀ k : ℕ, (psi e D - 1) ^ k = psi e (fun i => (D i - 1) ^ k) := by
    intro k
    rw [← map_one (psi e), ← map_sub, ← map_pow]
    rfl
  have hrk : ∀ k : ℕ, ((psi e D - 1) ^ k).rank = ∑ i, ((D i - 1) ^ k).rank := by
    intro k
    rw [hsub k, psi_apply]
    exact hR (Ql p) I N d e _
  refine ⟨?_, ?_, ?_, fun k => ?_⟩
  · choose n hn using fun i => (h i).1
    refine ⟨∑ i, n i, ?_⟩
    rw [hsub, psi_apply]
    have : (fun i => (D i - 1) ^ ∑ j, n j) = 0 := by
      funext i
      exact pow_eq_zero_of_le (Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i)) (hn i)
    rw [this, Matrix.blockDiagonal_zero]
    simp
  · rw [Multiset.mem_sum]
    rintro ⟨i, -, hi⟩
    exact (h i).2.1 hi
  · have hs : (∑ i, β i).sum = ∑ i, (β i).sum := map_sum Multiset.sumAddMonoidHom β Finset.univ
    rw [hs, Finset.sum_congr rfl fun i _ => (h i).2.2.1, Finset.sum_const, Finset.card_univ, smul_eq_mul, card_eq e]
  · have hm : (∑ i, β i).map (fun b => b - k) = ∑ i, (β i).map (fun b => b - k) :=
      map_sum (Multiset.mapAddMonoidHom fun b => b - k) β Finset.univ
    have hs : (∑ i, (β i).map (fun b => b - k)).sum = ∑ i, ((β i).map (fun b => b - k)).sum :=
      map_sum Multiset.sumAddMonoidHom _ Finset.univ
    rw [hrk k, hm, hs]
    exact Finset.sum_congr rfl fun i _ => (h i).2.2.2 k

end DeRhamReciprocity.F.JordanTypeRanks.JordanTypeBlockSum
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F.JordanTypeRanks.JordanTypeInduction
open DeRhamReciprocity.F JordanTypeBlockSum

variable {p : ℕ} [Fact p.Prime] {N d : ℕ} {L M : Fld} {I : Type} [Fintype I] {σ : I → G}
  {e : Fin N ≃ I × Fin d} {Z : Rep d (Ol p)} {B : Rep N (Ol p)}

theorem loc_le {K : Fld} {P : Ideal Zb} : loc K P ≤ Gal K := fun _ h => h.2

theorem conj_mem (hG : GalOver L M) (hR : IsCosetRepresentativeSystem L M σ) (i : I) {g : G} (hg : g ∈ Gal M) :
    (σ i)⁻¹ * g * σ i ∈ Gal M := by
  have := hG.2 (σ i)⁻¹ (inv_mem (hR.1 i)) g hg
  rwa [inv_inv] at this

theorem conj_iff (hG : GalOver L M) (hR : IsCosetRepresentativeSystem L M σ) (i : I) (g : G) :
    g ∈ Gal M ↔ (σ i)⁻¹ * g * σ i ∈ Gal M := by
  refine ⟨conj_mem hG hR i, fun h => ?_⟩
  have := hG.2 (σ i) (hR.1 i) _ h
  simpa [mul_assoc] using this

theorem mem_iff (hG : GalOver L M) (hR : IsCosetRepresentativeSystem L M σ) {a b : I} {g : G} (hg : g ∈ Gal M) :
    (σ a)⁻¹ * g * σ b ∈ Gal M ↔ a = b := by
  constructor
  · intro h
    have h1 : (σ a)⁻¹ * σ b ∈ Gal M := by
      have := mul_mem (conj_mem hG hR a (inv_mem hg)) h
      simpa [mul_assoc] using this
    obtain ⟨i, -, hu⟩ := hR.2 (σ b) (hR.1 b)
    exact (hu a h1).trans (hu b (by simp [one_mem])).symm
  · rintro rfl
    exact conj_mem hG hR a hg

theorem gen_blk (hG : GalOver L M) (hR : IsCosetRepresentativeSystem L M σ) (hI : IsInducedInBasis L M σ e Z B) {g : G} (hg : g ∈ Gal M) :
    (gen B g).val = psi e (fun i => (gen (cjR (σ i) Z) g).val) := by
  ext s t
  rw [psi_entry]
  have hgL : g ∈ Gal L := Gal_anti hG.1 hg
  show algebraMap _ _ ((B g).val s t) = _
  rw [hI g hgL s t]
  by_cases h : (e s).1 = (e t).1
  · rw [if_pos ((mem_iff hG hR hg).2 h), if_pos h, h]
    rfl
  · rw [if_neg (fun h' => h ((mem_iff hG hR hg).1 h')), if_neg h, map_zero]

theorem isRep_local_conj_of_cosetRepresentative (hG : GalOver L M) (hR : IsCosetRepresentativeSystem L M σ) (i : I) (hZ : IsRep (Gal M) Z) (P : Ideal Zb) :
    IsRep (loc M P) (cjR (σ i) Z) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · show Z ((σ i)⁻¹ * (a * b) * σ i) = Z ((σ i)⁻¹ * a * σ i) * Z ((σ i)⁻¹ * b * σ i)
    rw [← hZ.1 _ (conj_mem hG hR i (loc_le ha)) _ (conj_mem hG hR i (loc_le hb))]
    congr 1
    group
  · have hc : Continuous fun g : G => (σ i)⁻¹ * g * σ i := (continuous_const.mul continuous_id).mul continuous_const
    exact hZ.2.comp hc.continuousOn (fun g hg => conj_mem hG hR i (loc_le hg))

theorem isRep_res (hG : GalOver L M) (hB : IsRep (Gal L) B) (P : Ideal Zb) : IsRep (loc M P) B := by
  have hle : loc M P ≤ Gal L := fun _ h => Gal_anti hG.1 (loc_le h)
  exact ⟨fun a ha b hb => hB.1 a (hle ha) b (hle hb), hB.2.mono hle⟩

theorem hasJordanType_conj_iff {m : ℕ} {K : Fld} {P : Ideal Zb} {s : G} (hs : ∀ g, g ∈ Gal K ↔ s⁻¹ * g * s ∈ Gal K)
    (r : Rep m (Ol p)) (β : Multiset ℕ) : HasJordanType K (s⁻¹ • P) r β ↔ HasJordanType K P (cjR s r) β := by
  unfold HasJordanType
  rw [JordanTypeConjugation.nz_iff hs r, JordanTypeConjugation.small_iff hs]
  rfl

theorem jordanType_one (d : ℕ) : JT (1 : Matrix (Fin d) (Fin d) (Ql p)) (Multiset.replicate d 1) := by
  refine ⟨by rw [sub_self]; exact IsNilpotent.zero,
    fun h => absurd (Multiset.eq_of_mem_replicate h) (by norm_num), by simp, fun k => ?_⟩
  rcases k with _ | k
  · simp [Matrix.rank_one]
  · simp [Multiset.map_replicate]

theorem blk_one {K : Fld} {Zs : I → Rep d (Ol p)}
    (hblk : ∀ g ∈ Gal K, (gen B g).val = psi e (fun i => (gen (Zs i) g).val)) {g : G} (hg : g ∈ Gal K) :
    B g = 1 ↔ ∀ i, Zs i g = 1 := by
  constructor
  · intro h i
    have h1 := hblk g hg
    rw [JordanTypeUniqueness.gen_eq_one h, Units.val_one, ← map_one (psi e)] at h1
    have h2 := congrFun (psi_inj e h1.symm) i
    exact JordanTypeExistence.eq_one_of_gen h2
  · intro h
    apply JordanTypeExistence.eq_one_of_gen
    rw [hblk g hg]
    have : (fun i => (gen (Zs i) g).val) = 1 := by
      funext i
      rw [JordanTypeUniqueness.gen_eq_one (h i)]
      rfl
    rw [this, map_one]

theorem hasJordanType_blk (hU : GrothendieckUnipotentInertia) (hE : ExpRk) (hRk : RkBlk) {K : Fld} {P : Ideal Zb} (hK : FiniteDimensional ℚ K)
    (hP : P.IsMaximal) (hp : (p : Zb) ∉ P) {Zs : I → Rep d (Ol p)} (hZ : ∀ i, IsRep (loc K P) (Zs i))
    (hB : IsRep (loc K P) B) (hblk : ∀ g ∈ Gal K, (gen B g).val = psi e (fun i => (gen (Zs i) g).val))
    {β : I → Multiset ℕ} (hJ : ∀ i, HasJordanType K P (Zs i) (β i)) : HasJordanType K P B (∑ i, β i) := by
  refine ⟨fun _ => ?_, fun hnB => ?_⟩
  · choose Nu t XB X hNu hXB hX eu using fun i => hU p N d K P B (Zs i) hK hP hp hB (hZ i)
    have ht : ∀ i, ∃ N' : Fld, FiniteDimensional ℚ N' ∧
        ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N', Zs i g = 1 ∨ JT (gen (Zs i) g).val (β i) := by
      intro i
      by_cases hz : InertiaImageInfinite K P (Zs i)
      · exact (hJ i).1 hz
      · obtain ⟨N', hN', e'⟩ := JordanTypeUniqueness.small_triv hz
        exact ⟨N', hN', fun g hg => Or.inl (e' g hg)⟩
    choose Nt hNt et using ht
    have : ∀ i, FiniteDimensional ℚ ↥(Nu i ⊔ Nt i) := fun i => by
      have := hNu i; have := hNt i; infer_instance
    refine ⟨⨆ i, (Nu i ⊔ Nt i), IntermediateField.finiteDimensional_iSup_of_finite, fun g hg => ?_⟩
    have gi : ∀ i, g ∈ Ine P ⊓ Gal K ⊓ Gal (Nu i ⊔ Nt i) :=
      fun i => ⟨hg.1, Gal_anti (le_iSup (fun j => Nu j ⊔ Nt j) i) hg.2⟩
    by_cases hBg : B g = 1
    · exact Or.inl hBg
    right
    rw [hblk g hg.1.2]
    apply jordanType_block_sum hRk e
    intro i
    obtain ⟨g1, g2⟩ := WeilDeligneInertiaData.mem_sup (gi i)
    rcases et i g g2 with h | h
    · by_cases hz : InertiaImageInfinite K P (Zs i)
      · exfalso
        have t0 : t i g ≠ 0 := fun h0 => hBg (JordanTypeExistence.eq_one_of_gen (by
          rw [(eu i g g1).1, h0, zero_smul, IsNilpotent.exp_zero]))
        have X0 : X i ≠ 0 := by
          intro h0
          obtain ⟨x, hx, hr⟩ := hz (Nu i) (hNu i)
          exact hr (JordanTypeExistence.eq_one_of_gen (by rw [(eu i x hx).2, h0, smul_zero, IsNilpotent.exp_zero]))
        apply X0
        have rk := (hE p d (X i) (t i g) (hX i) t0).2 1
        rw [← (eu i g g1).2, JordanTypeUniqueness.gen_eq_one h, Units.val_one, sub_self, pow_one, pow_one,
          Matrix.rank_zero] at rk
        exact JordanTypeUniqueness.eq_zero_of_rank rk.symm
      · rw [(hJ i).2 hz, JordanTypeUniqueness.gen_eq_one h, Units.val_one]
        exact jordanType_one d
    · exact h
  · have hnz : ∀ i, ¬ InertiaImageInfinite K P (Zs i) := by
      intro i hz
      apply hnB
      intro N' hN'
      obtain ⟨g, hg, hr⟩ := hz N' hN'
      exact ⟨g, hg, fun hb => hr ((blk_one hblk hg.1.2).1 hb i)⟩
    rw [Finset.sum_congr rfl (fun i _ => (hJ i).2 (hnz i)), Finset.sum_const, Finset.card_univ,
      Multiset.nsmul_replicate, ← card_eq e]

end DeRhamReciprocity.F.JordanTypeRanks.JordanTypeInduction

namespace DeRhamReciprocity.F.JordanTypeRanks
open JordanTypeInduction

theorem jInd_of (hU : GrothendieckUnipotentInertia) (hE : ExpRk) (hRk : RkBlk) : JordanTypeInduction₂ := by
  intro p _ N d L M P I _ σ e Z B β hL hM hG hP hp hR hI hB hZ hJ
  rw [JordanTypeBaseChange₂.hasJordanType_iff hG.1 hM]
  exact hasJordanType_blk hU hE hRk hM hP hp (fun i => isRep_local_conj_of_cosetRepresentative hG hR i hZ P) (isRep_res hG hB P)
    (fun g hg => gen_blk hG hR hI hg) (fun i => (hasJordanType_conj_iff (conj_iff hG hR i) Z (β i)).1 (hJ i))

end DeRhamReciprocity.F.JordanTypeRanks
end
end
section

noncomputable section
namespace DeRhamReciprocity.F.JordanTypeRanks
namespace NilpotentConjugacy

theorem conj_of_units {F : Type} [Field F] {m : ℕ} {X J : Matrix (Fin m) (Fin m) F}
    (u : (Matrix (Fin m) (Fin m) F)ˣ) (h : X * u.val = u.val * J) : X = u.val * J * u⁻¹.val := by
  calc X = X * u.val * u⁻¹.val := by simp [mul_assoc]
    _ = _ := by rw [h]

theorem conj_of_nil {F : Type} [Field F] {m : ℕ} (X X' : Matrix (Fin m) (Fin m) F)
    (hX : IsNilpotent X) (h : ∀ i : ℕ, (X ^ i).rank = (X' ^ i).rank) :
    ∃ Y : GL (Fin m) F, X' = Y.val * X * Y⁻¹.val := by
  obtain ⟨e, he⟩ := hX
  obtain ⟨μ, g, hg, h1⟩ := TameTaylorWilesSystems.TameRingJordanTypes.jordan X he
  have hr : ∀ i, (X' ^ i).rank = μ.r i := fun i => by
    rw [← h i]; exact TameTaylorWilesSystems.TameRingJordanTypes.IsConjugateToJordanModel.rank ⟨g, hg, h1⟩ i
  obtain ⟨g', hg', h2⟩ := TameTaylorWilesSystems.TameRingJordanTypes.conj_jordan_of_rank_pow_eq μ X' hr
  have a1 := conj_of_units (X := X) (J := μ.J F 1) hg.unit (by rw [hg.unit_spec]; exact h1)
  have a2 := conj_of_units (X := X') (J := μ.J F 1) hg'.unit (by rw [hg'.unit_spec]; exact h2)
  refine ⟨hg'.unit * hg.unit⁻¹, ?_⟩
  rw [a1, a2]
  simp only [mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]

end NilpotentConjugacy

theorem nilpotentConjOfRanks_holds : NilpotentConjOfRanks := fun _ _ _ X X' hX _ h => NilpotentConjugacy.conj_of_nil X X' hX h

end DeRhamReciprocity.F.JordanTypeRanks
end
end
