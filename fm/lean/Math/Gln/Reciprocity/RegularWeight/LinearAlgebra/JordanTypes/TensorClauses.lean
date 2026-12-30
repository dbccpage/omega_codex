import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Nonpolarised.SymmetricPowerTensor
import Gln.Reciprocity.RegularWeight.LinearAlgebra.JordanTypes.NilpotentConjugacy
import Gln.Reciprocity.RegularWeight.LinearAlgebra.JordanTypes.BlockKroneckerRanks
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N.JordanTypeClauses
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N

def JordanTypeOfTensor : Prop := JTa → UnipotentClebschGordan → ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (P : Ideal Zb), FiniteDimensional ℚ K → P.IsMaximal →
  (p : Zb) ∉ P →
  ∀ (m m' : ℕ) (r : Rep m (Ol p)) (r' : Rep m' (Ol p)) x x', IsRep (loc K P) r → IsRep (loc K P) r' → HasJordanCharacter K P r x →
    HasJordanCharacter K P r' x' → HasJordanCharacter K P (tn r r') (multisetSumset x x')
def CharacterDeterminesMonodromy₂ : Prop := JTa → UnipotentClebschGordan → ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (P : Ideal Zb), FiniteDimensional ℚ K → P.IsMaximal →
  (p : Zb) ∉ P →
  ∀ (m : ℕ) (r r' : Rep m (Ol p)) x, IsRep (loc K P) r → IsRep (loc K P) r' → HasJordanCharacter K P r x → HasJordanCharacter K P r' x →
    MonEq K P r r'
def JordanTypeOfTwist : Prop := JTa → UnipotentClebschGordan → ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (P : Ideal Zb), FiniteDimensional ℚ K → P.IsMaximal →
  (p : Zb) ∉ P →
  ∀ (m : ℕ) (r : Rep m (Ol p)) (θ : G → (Ol p)ˣ) x, IsRep (loc K P) r → IsRep (loc K P) (c1 θ) → HasJordanCharacter K P r x →
    HasJordanCharacter K P (TensorProductLifting.tw r θ) x ∧ HasJordanCharacter K P (c1 θ) {0}
def JordanTypeOfSymProduct : Prop := JTa → UnipotentClebschGordan → ∀ (p : ℕ) [Fact p.Prime] (K : Fld) (P : Ideal Zb), FiniteDimensional ℚ K → P.IsMaximal →
  (p : Zb) ∉ P →
  ∀ (s D : ℕ) (θ : G → (Ol p)ˣ) (Y : Fin s → Rep 2 (Ol p)) (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1))
    (Z : Rep D (Ol p)) (U : Fin s → Set (Ideal Zb)), IsRep (Gal K) (c1 θ) → (∀ t, IsRep (Gal K) (Y t)) → IsRep (Gal K) Z →
    IsPrd (Gal K) θ Y k e Z → (∀ t, InertiaImageInfinite K P (Y t) ↔ P ∈ U t) → HasJordanCharacter K P Z (wz U k P)

theorem jTt_of (h1 : JordanTypeOfTensor) (h2 : CharacterDeterminesMonodromy₂) (h3 : JordanTypeOfTwist) (h4 : JordanTypeOfSymProduct) : JTt := by
  intro hA hL p _ K P hK hP hp
  exact ⟨h1 hA hL p K P hK hP hp, h2 hA hL p K P hK hP hp, h3 hA hL p K P hK hP hp, h4 hA hL p K P hK hP hp⟩

end DeRhamReciprocity.N.JordanTypeClauses
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N.JordanTypeClauses.CharacterDeterminesMonodromy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N

variable {p : ℕ} [Fact p.Prime]

theorem zero_notin {m : ℕ} {K : Fld} {P : Ideal Zb} {r : Rep m (Ol p)} {β : Multiset ℕ} (h : HasJordanType K P r β) :
    0 ∉ β := by
  by_cases hz : InertiaImageInfinite K P r
  · obtain ⟨N, hN, e⟩ := h.1 hz
    obtain ⟨g, hg, hr⟩ := hz N hN
    rcases e g hg with h' | h'
    · exact absurd h' hr
    · exact h'.2.1
  · rw [h.2 hz]
    simp [Multiset.mem_replicate]

theorem nz_of_agree {m : ℕ} {K N0 : Fld} {P : Ideal Zb} {r r' : Rep m (Ol p)} (hN0 : FiniteDimensional ℚ N0)
    (ha : ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N0, r g = r' g) (hz : InertiaImageInfinite K P r) : InertiaImageInfinite K P r' := by
  intro N hN
  have := hN; have := hN0
  obtain ⟨g, hg, hr⟩ := hz (N ⊔ N0) inferInstance
  obtain ⟨h1, h2⟩ := JordanTypeRanks.WeilDeligneInertiaData.mem_sup hg
  exact ⟨g, h1, by rw [← ha g h2]; exact hr⟩

theorem hasJordanType_of_agree {m : ℕ} {K N0 : Fld} {P : Ideal Zb} {r r' : Rep m (Ol p)} {β : Multiset ℕ}
    (hN0 : FiniteDimensional ℚ N0) (ha : ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N0, r g = r' g) (h : HasJordanType K P r β) :
    HasJordanType K P r' β := by
  have ha' : ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N0, r' g = r g := fun g hg => (ha g hg).symm
  refine ⟨fun hz => ?_, fun hz => h.2 (fun hz' => hz (nz_of_agree hN0 ha hz'))⟩
  obtain ⟨N1, hN1, e⟩ := h.1 (nz_of_agree hN0 ha' hz)
  have := hN0; have := hN1
  refine ⟨N1 ⊔ N0, inferInstance, fun g hg => ?_⟩
  obtain ⟨h1, h2⟩ := JordanTypeRanks.WeilDeligneInertiaData.mem_sup hg
  have hgen : gen r' g = gen r g := by simp only [gen, ha' g h2]
  rw [hgen, ha' g h2]
  exact e g h1

theorem nil_one {F : Type} [Field F] {A : Matrix (Fin 1) (Fin 1) F} (h : IsNilpotent A) : A = 0 := by
  obtain ⟨k, hk⟩ := h
  have hd : A.det ^ k = 0 := by rw [← Matrix.det_pow, hk, Matrix.det_zero]
  have h0 : A 0 0 = 0 := by
    rw [Matrix.det_unique] at hd
    exact pow_eq_zero_iff'.1 hd |>.1
  ext i j
  fin_cases i; fin_cases j
  exact h0

end DeRhamReciprocity.N.JordanTypeClauses.CharacterDeterminesMonodromy
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N.JordanTypeClauses.JordanTypeTwist
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N

variable {p : ℕ} [Fact p.Prime]

theorem c1_not_nz (hA : JTa) {K : Fld} {P : Ideal Zb} {θ : G → (Ol p)ˣ} (hK : FiniteDimensional ℚ K)
    (hP : P.IsMaximal) (hp : (p : Zb) ∉ P) (hr : IsRep (loc K P) (c1 θ)) : ¬ InertiaImageInfinite K P (c1 θ) := by
  intro hz
  obtain ⟨β, hβ⟩ := (hA p).1 1 K P (c1 θ) hK hP hp hr
  obtain ⟨N, hN, e⟩ := hβ.1 hz
  obtain ⟨g, hg, hne⟩ := hz N hN
  rcases e g hg with h | h
  · exact hne h
  · apply hne
    apply JordanTypeRanks.JordanTypeExistence.eq_one_of_gen
    exact sub_eq_zero.1 (CharacterDeterminesMonodromy.nil_one h.1)

theorem theta_one {θ : G → (Ol p)ˣ} {g : G} (h : c1 θ g = 1) : θ g = 1 := by
  have h1 := congrArg (fun u : GL (Fin 1) (Ol p) => u.val 0 0) h
  simp [TensorProductLifting.dg] at h1
  exact h1

theorem tw_eq {m : ℕ} {r : Rep m (Ol p)} {θ : G → (Ol p)ˣ} {g : G} (h : θ g = 1) : TensorProductLifting.tw r θ g = r g := by
  have h1 : TensorProductLifting.dg (n := m) (fun _ => θ) g = 1 := Units.ext (by simp [TensorProductLifting.dg, h])
  simp only [TensorProductLifting.tw, h1, one_mul]

theorem character_hasMonodromyWeights_zero (hA : JTa) {K : Fld} {P : Ideal Zb} {θ : G → (Ol p)ˣ} (hK : FiniteDimensional ℚ K)
    (hP : P.IsMaximal) (hp : (p : Zb) ∉ P) (hr : IsRep (loc K P) (c1 θ)) : HasJordanCharacter K P (c1 θ) {0} :=
  ⟨{1}, ⟨fun hz => absurd hz (c1_not_nz hA hK hP hp hr), fun _ => by simp⟩, by simp [blockWeights₃]⟩

end DeRhamReciprocity.N.JordanTypeClauses.JordanTypeTwist

namespace DeRhamReciprocity.N.JordanTypeClauses
open DeRhamReciprocity.F DeRhamReciprocity.N

theorem characterDeterminesMonodromy₂_holds : CharacterDeterminesMonodromy₂ := by
  intro hA hL p _ K P hK hP hp m r r' x hr hr' ⟨β, hβ, hx⟩ ⟨β', hβ', hx'⟩
  have hb : β = β' := hL.1 β β' (CharacterDeterminesMonodromy.zero_notin hβ) (CharacterDeterminesMonodromy.zero_notin hβ') (hx.trans hx'.symm)
  exact ((hA p).2.1 m K P r r' β β' hK hP hp hr hr' hβ hβ').1 hb

theorem jordanTypeOfTwist_holds : JordanTypeOfTwist := by
  intro hA hL p _ K P hK hP hp m r θ x hr hθ ⟨β, hβ, hx⟩
  refine ⟨?_, JordanTypeTwist.character_hasMonodromyWeights_zero hA hK hP hp hθ⟩
  obtain ⟨N0, hN0, h0⟩ := JordanTypeRanks.JordanTypeUniqueness.small_triv (JordanTypeTwist.c1_not_nz hA hK hP hp hθ)
  exact ⟨β, CharacterDeterminesMonodromy.hasJordanType_of_agree hN0 (fun g hg => (JordanTypeTwist.tw_eq (JordanTypeTwist.theta_one (h0 g hg))).symm) hβ, hx⟩

end DeRhamReciprocity.N.JordanTypeClauses
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N.JordanTypeClauses.NilpotentExpTrivial
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N

variable {p : ℕ} [Fact p.Prime]

theorem exp_eq_one {m : ℕ} {Y : Matrix (Fin m) (Fin m) (Ql p)} (hY : IsNilpotent Y)
    (h : IsNilpotent.exp Y = 1) : Y = 0 := by
  by_contra hne
  have hex : ∃ k, Y ^ k = 0 := hY
  obtain ⟨n, hYn, hlt⟩ : ∃ n, Y ^ n = 0 ∧ ∀ k < n, Y ^ k ≠ 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := by
    rcases n with _ | _ | j
    · have h1 : (Y ^ 0) = 0 := hYn
      rw [pow_zero] at h1
      exact absurd (by rw [← Matrix.one_mul Y, h1, Matrix.zero_mul]) hne
    · exact absurd (by simpa using hYn) hne
    · exact ⟨j, rfl⟩
  have e := IsNilpotent.exp_eq_sum hYn
  rw [h] at e
  have hz : ∀ i : ℕ, Y ^ j * (((i + 1 + 1).factorial : ℚ)⁻¹ • Y ^ (i + 1 + 1)) = 0 := by
    intro i
    rw [Matrix.mul_smul, ← pow_add, show j + (i + 1 + 1) = (j + 2) + i by ring, pow_add, hYn, zero_mul, smul_zero]
  have e2 : Y ^ j = ∑ i ∈ Finset.range (j + 2), Y ^ j * (((i.factorial : ℚ))⁻¹ • Y ^ i) := by
    rw [← Finset.mul_sum, ← e, mul_one]
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at e2
  simp only [hz, Finset.sum_const_zero, zero_add, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_smul, pow_zero, mul_one, pow_one] at e2
  have e3 : Y ^ j * Y = 0 := add_eq_right.1 e2.symm
  rw [← pow_succ] at e3
  exact hlt (j + 1) (by omega) e3

theorem exp_smul_eq_one {m : ℕ} {X : Matrix (Fin m) (Fin m) (Ql p)} (hX : IsNilpotent X) {c : Ql p} (hc : c ≠ 0)
    (h : IsNilpotent.exp (c • X) = 1) : X = 0 := by
  have h0 := exp_eq_one (hX.smul c) h
  rcases smul_eq_zero.1 h0 with h1 | h1
  · exact absurd h1 hc
  · exact h1

theorem generic_tensor_val_eq_reindex_kronecker {m m' : ℕ} (r : Rep m (Ol p)) (r' : Rep m' (Ol p)) (g : G) :
    (gen (tn r r') g).val = Matrix.reindex finProdFinEquiv finProdFinEquiv
      (Matrix.kroneckerMap (· * ·) (gen r g).val (gen r' g).val) := by
  ext i j
  simp [gen, tn, Matrix.GeneralLinearGroup.kronecker, Matrix.kroneckerMap_apply]

theorem tensor_eq_one_of_eq_one {m m' : ℕ} {r : Rep m (Ol p)} {r' : Rep m' (Ol p)} {g : G} (h : r g = 1) (h' : r' g = 1) :
    tn r r' g = 1 := by
  apply Units.ext
  ext i j
  simp [tn, h, h', Matrix.GeneralLinearGroup.kronecker, Matrix.one_apply]

theorem jordanType_one_eq_replicate {m : ℕ} {γ : Multiset ℕ} (h : JT (1 : Matrix (Fin m) (Fin m) (Ql p)) γ) :
    γ = Multiset.replicate m 1 := by
  obtain ⟨-, h0, hs, hr⟩ := h
  have h1 := hr 1
  simp only [sub_self, pow_one, Matrix.rank_zero] at h1
  have hb : ∀ b ∈ γ, b = 1 := by
    intro b hb
    have hle : b - 1 ≤ (γ.map fun b => b - 1).sum :=
      Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun b => b - 1) hb)
    have hb0 : b ≠ 0 := fun e => h0 (e ▸ hb)
    omega
  have hγ := Multiset.eq_replicate_of_mem hb
  rw [hγ] at hs ⊢
  simp at hs
  rw [hs]

theorem blockWeights_replicate_one (n : ℕ) : blockWeights₃ (Multiset.replicate n 1) = Multiset.replicate n 0 := by
  induction n with
  | zero => simp [blockWeights₃]
  | succ n ih =>
    rw [Multiset.replicate_succ, Multiset.replicate_succ, ← ih]
    simp [blockWeights₃, Multiset.cons_bind]

theorem weights_nsmul (n : ℕ) (β : Multiset ℕ) : blockWeights₃ (n • β) = n • blockWeights₃ β := by
  induction n with
  | zero => simp [blockWeights₃]
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, ← ih]
    simp [blockWeights₃, Multiset.add_bind]

theorem sumset_replicate_zero_right (n : ℕ) (x : Multiset ℤ) : multisetSumset x (Multiset.replicate n 0) = n • x := by
  induction x using Multiset.induction_on with
  | empty => simp [multisetSumset]
  | cons a x ih =>
    unfold multisetSumset at ih ⊢
    rw [Multiset.cons_bind, ih, ← Multiset.singleton_add, nsmul_add, Multiset.nsmul_singleton]
    simp [Multiset.map_replicate]

theorem sumset_replicate_zero_left (n : ℕ) (x : Multiset ℤ) : multisetSumset (Multiset.replicate n 0) x = n • x := by
  induction n with
  | zero => simp [multisetSumset]
  | succ n ih =>
    unfold multisetSumset at ih ⊢
    rw [Multiset.replicate_succ, Multiset.cons_bind, ih, succ_nsmul, add_comm]
    simp

end DeRhamReciprocity.N.JordanTypeClauses.NilpotentExpTrivial
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N.JordanTypeClauses.TensorNonzeroMonodromy
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N

variable {p : ℕ} [Fact p.Prime]

theorem tensor_nz (hL : UnipotentClebschGordan) {K : Fld} {P : Ideal Zb} (hK : FiniteDimensional ℚ K) (hP : P.IsMaximal)
    (hp : (p : Zb) ∉ P) {m m' : ℕ} {r : Rep m (Ol p)} {r' : Rep m' (Ol p)} {β β' : Multiset ℕ}
    (hr : IsRep (loc K P) r) (hr' : IsRep (loc K P) r') (hβ : HasJordanType K P r β) (hβ' : HasJordanType K P r' β')
    (hz : InertiaImageInfinite K P r) (hz' : InertiaImageInfinite K P r') : HasJordanCharacter K P (tn r r') (multisetSumset (blockWeights₃ β) (blockWeights₃ β')) := by
  obtain ⟨N0, t, X, X', hN0, hX, hX', e0⟩ := JordanTypeRanks.grothendieckUnipotentInertia_holds p m m' K P r r' hK hP hp hr hr'
  obtain ⟨N1, hN1, e1⟩ := hβ.1 hz
  obtain ⟨N2, hN2, e2⟩ := hβ'.1 hz'
  have := hN0; have := hN1; have := hN2
  have hmem : ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal (N0 ⊔ N1 ⊔ N2), g ∈ Ine P ⊓ Gal K ⊓ Gal N0 ∧
      g ∈ Ine P ⊓ Gal K ⊓ Gal N1 ∧ g ∈ Ine P ⊓ Gal K ⊓ Gal N2 := by
    intro g hg
    obtain ⟨h12, h3⟩ := JordanTypeRanks.WeilDeligneInertiaData.mem_sup hg
    obtain ⟨h1, h2⟩ := JordanTypeRanks.WeilDeligneInertiaData.mem_sup h12
    exact ⟨h1, h2, h3⟩
  have hXne : X ≠ 0 := by
    intro hX0
    obtain ⟨g, hg, hne⟩ := hz N0 hN0
    exact hne (JordanTypeRanks.JordanTypeExistence.eq_one_of_gen (by rw [(e0 g hg).1, hX0, smul_zero, IsNilpotent.exp_zero]))
  have hXne' : X' ≠ 0 := by
    intro hX0
    obtain ⟨g, hg, hne⟩ := hz' N0 hN0
    exact hne (JordanTypeRanks.JordanTypeExistence.eq_one_of_gen (by rw [(e0 g hg).2, hX0, smul_zero, IsNilpotent.exp_zero]))
  have hJ : ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal (N0 ⊔ N1 ⊔ N2), t g ≠ 0 → JT (gen r g).val β ∧ JT (gen r' g).val β' := by
    intro g hg ht
    obtain ⟨h0, h1, h2⟩ := hmem g hg
    have hne : r g ≠ 1 := fun h => hXne (NilpotentExpTrivial.exp_smul_eq_one hX ht
      (by rw [← (e0 g h0).1, JordanTypeRanks.JordanTypeUniqueness.gen_eq_one h, Units.val_one]))
    have hne' : r' g ≠ 1 := fun h => hXne' (NilpotentExpTrivial.exp_smul_eq_one hX' ht
      (by rw [← (e0 g h0).2, JordanTypeRanks.JordanTypeUniqueness.gen_eq_one h, Units.val_one]))
    refine ⟨?_, ?_⟩
    · rcases e1 g h1 with h | h
      · exact absurd h hne
      · exact h
    · rcases e2 g h2 with h | h
      · exact absurd h hne'
      · exact h
  have hT : ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal (N0 ⊔ N1 ⊔ N2), t g = 0 → tn r r' g = 1 := by
    intro g hg ht
    have h0 := (hmem g hg).1
    exact NilpotentExpTrivial.tensor_eq_one_of_eq_one
      (JordanTypeRanks.JordanTypeExistence.eq_one_of_gen (by rw [(e0 g h0).1, ht, zero_smul, IsNilpotent.exp_zero]))
      (JordanTypeRanks.JordanTypeExistence.eq_one_of_gen (by rw [(e0 g h0).2, ht, zero_smul, IsNilpotent.exp_zero]))
  have hnt : ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal (N0 ⊔ N1 ⊔ N2), r g ≠ 1 → t g ≠ 0 := by
    intro g hg hne ht
    exact hne (JordanTypeRanks.JordanTypeExistence.eq_one_of_gen
      (by rw [(e0 g (hmem g hg).1).1, ht, zero_smul, IsNilpotent.exp_zero]))
  obtain ⟨gs, hgs, hgsne⟩ := hz (N0 ⊔ N1 ⊔ N2) inferInstance
  have hts := hnt gs hgs hgsne
  obtain ⟨γ0, hγ0J, hγ0w⟩ := hL.2 p m m' (gen r gs).val (gen r' gs).val β β' (hJ gs hgs hts).1 (hJ gs hgs hts).2
  have hall : ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal (N0 ⊔ N1 ⊔ N2), t g ≠ 0 → JT (gen (tn r r') g).val γ0 := by
    intro g hg ht
    obtain ⟨γ, hγJ, hγw⟩ := hL.2 p m m' (gen r g).val (gen r' g).val β β' (hJ g hg ht).1 (hJ g hg ht).2
    have hγ : γ = γ0 := hL.1 γ γ0 hγJ.2.1 hγ0J.2.1 (hγw.trans hγ0w.symm)
    rw [NilpotentExpTrivial.generic_tensor_val_eq_reindex_kronecker, ← hγ]
    exact hγJ
  refine ⟨γ0, ⟨fun _ => ⟨N0 ⊔ N1 ⊔ N2, inferInstance, fun g hg => ?_⟩, fun hnz => ?_⟩, hγ0w⟩
  · by_cases ht : t g = 0
    · exact Or.inl (hT g hg ht)
    · exact Or.inr (hall g hg ht)
  · obtain ⟨N3, hN3, e3⟩ := JordanTypeRanks.JordanTypeUniqueness.small_triv hnz
    have := hN3
    obtain ⟨g, hg, hne⟩ := hz (N0 ⊔ N1 ⊔ N2 ⊔ N3) inferInstance
    obtain ⟨hgN, hg3⟩ := JordanTypeRanks.WeilDeligneInertiaData.mem_sup hg
    have hJ1 := hall g hgN (hnt g hgN hne)
    rw [JordanTypeRanks.JordanTypeUniqueness.gen_eq_one (e3 g hg3)] at hJ1
    exact NilpotentExpTrivial.jordanType_one_eq_replicate hJ1

end DeRhamReciprocity.N.JordanTypeClauses.TensorNonzeroMonodromy

namespace DeRhamReciprocity.N.JordanTypeClauses
open DeRhamReciprocity.F DeRhamReciprocity.N

theorem jordanTypeOfTensor_holds : JordanTypeOfTensor := by
  intro hA hL p _ K P hK hP hp m m' r r' x x' hr hr' ⟨β, hβ, hx⟩ ⟨β', hβ', hx'⟩
  subst hx hx'
  by_cases hz' : InertiaImageInfinite K P r'
  · by_cases hz : InertiaImageInfinite K P r
    · exact TensorNonzeroMonodromy.tensor_nz hL hK hP hp hr hr' hβ hβ' hz hz'
    · have hb := hβ.2 hz
      have hβ1 : HasJordanType K P r (Multiset.replicate m 1) := by rw [← hb]; exact hβ
      have h := ((hA p).2.2.2.2.2.1 m' m K P r' r β' hK hP hp hr' hr hβ' hβ1).2
      refine ⟨m • β', h, ?_⟩
      rw [hb, NilpotentExpTrivial.blockWeights_replicate_one, NilpotentExpTrivial.sumset_replicate_zero_left, NilpotentExpTrivial.weights_nsmul]
  · have hb' := hβ'.2 hz'
    have hβ1 : HasJordanType K P r' (Multiset.replicate m' 1) := by rw [← hb']; exact hβ'
    have h := ((hA p).2.2.2.2.2.1 m m' K P r r' β hK hP hp hr hr' hβ hβ1).1
    refine ⟨m' • β, h, ?_⟩
    rw [hb', NilpotentExpTrivial.blockWeights_replicate_one, NilpotentExpTrivial.sumset_replicate_zero_right, NilpotentExpTrivial.weights_nsmul]

end DeRhamReciprocity.N.JordanTypeClauses
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N.JordanTypeClauses.SymPowerJordanType
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N

variable {p : ℕ} [Fact p.Prime]

def symPowKroneckerMatrix {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1)) (u : Fin s → Matrix (Fin 2) (Fin 2) (Ql p)) :
    Matrix (Fin D) (Fin D) (Ql p) := fun a b => ∏ t, symMat (k t) (u t) (e a t) (e b t)

theorem jordanType_reindex {a b : ℕ} (σ : Fin a ≃ Fin b) {A : Matrix (Fin a) (Fin a) (Ql p)} {γ : Multiset ℕ}
    (h : JT A γ) : JT (Matrix.reindex σ σ A) γ := by
  have hab : a = b := by simpa using Fintype.card_congr σ
  subst hab
  obtain ⟨hn, h0, hs, hr⟩ := h
  have key : ∀ i : ℕ, (Matrix.reindex σ σ A - 1) ^ i = Matrix.reindex σ σ ((A - 1) ^ i) := by
    intro i
    have h1 : Matrix.reindex σ σ A - 1 = Matrix.reindexAlgEquiv (Ql p) (Ql p) σ (A - 1) := by
      rw [map_sub, map_one, Matrix.coe_reindexAlgEquiv]
    rw [h1, ← map_pow, Matrix.coe_reindexAlgEquiv]
  refine ⟨?_, h0, hs, fun i => ?_⟩
  · obtain ⟨n, hn⟩ := hn
    exact ⟨n, by rw [key, hn]; simp⟩
  · rw [key, Matrix.rank_reindex, hr]

theorem jordanType_one₂ (m : ℕ) : JT (1 : Matrix (Fin m) (Fin m) (Ql p)) (Multiset.replicate m 1) := by
  refine ⟨⟨1, by simp⟩, by simp [Multiset.mem_replicate], by simp, fun i => ?_⟩
  rcases i with _ | i
  · simp
  · simp [zero_pow]

theorem symPowKroneckerMatrix_one {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1)) :
    symPowKroneckerMatrix (p := p) k e (fun _ => 1) = 1 := by
  ext a b
  simp only [symPowKroneckerMatrix, JordanTypeRanks.JordanTypeSymPower.symMat_one]
  by_cases hab : a = b
  · subst hab
    simp
  · have hne : e a ≠ e b := e.injective.ne hab
    obtain ⟨t, ht⟩ := Function.ne_iff.1 hne
    rw [Matrix.one_apply_ne hab]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (Matrix.one_apply_ne ht)

theorem ne_one_of_jordanType_two {u : Matrix (Fin 2) (Fin 2) (Ql p)} (h : JT u {2}) : u ≠ 1 := by
  intro h1
  have h2 := h.2.2.2 1
  rw [h1, sub_self, pow_one, Matrix.rank_zero] at h2
  simp at h2

theorem sym_type {k : ℕ} {u : Matrix (Fin 2) (Fin 2) (Ql p)} (b : Prop) (h1 : b → JT u {2}) (h2 : ¬ b → u = 1) :
    ∃ β, JT (symMat k u) β ∧ blockWeights₃ β = if b then blockWeights₃ {k + 1} else Multiset.replicate (k + 1) 0 := by
  by_cases hb : b
  · have hu := h1 hb
    refine ⟨{k + 1}, JordanTypeRanks.JordanTypeSymPower.jordanType_symMat JordanTypeRanks.rkSym_holds hu.1 (ne_one_of_jordanType_two hu), ?_⟩
    rw [if_pos hb]
  · refine ⟨Multiset.replicate (k + 1) 1, ?_, ?_⟩
    · rw [h2 hb, JordanTypeRanks.JordanTypeSymPower.symMat_one]
      exact jordanType_one₂ _
    · rw [if_neg hb, NilpotentExpTrivial.blockWeights_replicate_one]

end DeRhamReciprocity.N.JordanTypeClauses.SymPowerJordanType
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N.JordanTypeClauses.KroneckerJordanType
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N SymPowerJordanType

variable {p : ℕ} [Fact p.Prime]

theorem symPowKroneckerMatrix_succ {n D D' : ℕ} (k : Fin (n + 1) → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1))
    (e' : Fin D' ≃ ∀ t : Fin n, Fin (k t.succ + 1)) (u : Fin (n + 1) → Matrix (Fin 2) (Fin 2) (Ql p)) :
    symPowKroneckerMatrix k e u = Matrix.reindex ((finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) e')).trans
                          ((Fin.consEquiv (fun t => Fin (k t + 1))).trans e.symm))
      ((finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) e')).trans
        ((Fin.consEquiv (fun t => Fin (k t + 1))).trans e.symm))
      (Matrix.reindex finProdFinEquiv finProdFinEquiv
        (Matrix.kroneckerMap (· * ·) (symMat (k 0) (u 0)) (symPowKroneckerMatrix (fun t => k t.succ) e' (fun t => u t.succ)))) := by
  ext a b
  simp [symPowKroneckerMatrix, Matrix.kroneckerMap_apply, Fin.prod_univ_succ, Fin.consEquiv, Fin.tail]

theorem jordanType_symPowKroneckerMatrix (hL : UnipotentClebschGordan) : ∀ (s : ℕ) (k : Fin s → ℕ) (D : ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1)) (b : Fin s → Prop)
    (u : Fin s → Matrix (Fin 2) (Fin 2) (Ql p)), (∀ t, b t → JT (u t) {2}) → (∀ t, ¬ b t → u t = 1) →
    ∃ γ, JT (symPowKroneckerMatrix k e u) γ ∧
      blockWeights₃ γ = characterListProd (List.ofFn fun t => if b t then blockWeights₃ {k t + 1} else Multiset.replicate (k t + 1) 0) := by
  intro s
  induction s with
  | zero =>
    intro k D e b u _ _
    have hD : D = 1 := by simpa using Fintype.card_congr e
    subst hD
    have hu : u = fun _ => 1 := funext fun t => Fin.elim0 t
    refine ⟨Multiset.replicate 1 1, ?_, ?_⟩
    · rw [hu, symPowKroneckerMatrix_one]
      exact jordanType_one₂ 1
    · rw [NilpotentExpTrivial.blockWeights_replicate_one]
      simp [characterListProd]
  | succ n ih =>
    intro k D e b u h1 h2
    obtain ⟨γ', hγ', hw'⟩ := ih (fun t => k t.succ) _ (Fintype.equivFin (∀ t : Fin n, Fin (k t.succ + 1))).symm
      (fun t => b t.succ) (fun t => u t.succ) (fun t => h1 t.succ) (fun t => h2 t.succ)
    obtain ⟨β0, hβ0, hw0⟩ := sym_type (k := k 0) (b 0) (h1 0) (h2 0)
    obtain ⟨γ, hγ, hw⟩ := hL.2 p (k 0 + 1) _ _ _ β0 γ' hβ0 hγ'
    refine ⟨γ, ?_, ?_⟩
    · rw [symPowKroneckerMatrix_succ k e (Fintype.equivFin _).symm u]
      exact jordanType_reindex _ hγ
    · rw [hw, hw0, hw', List.ofFn_succ]
      rfl

end DeRhamReciprocity.N.JordanTypeClauses.KroneckerJordanType
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N.JordanTypeClauses.SymProductLocalRep
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N SymPowerJordanType

variable {p : ℕ} [Fact p.Prime]

theorem isRep_mono {m : ℕ} {H H' : Subgroup G} {r : Rep m (Ol p)} (hr : IsRep H r) (h : H' ≤ H) : IsRep H' r :=
  ⟨fun a ha b hb => hr.1 a (h ha) b (h hb), hr.2.mono h⟩

theorem loc_le (K : Fld) (P : Ideal Zb) : loc K P ≤ Gal K := inf_le_right

theorem gal_anti {E F : Fld} (h : E ≤ F) : Gal F ≤ Gal E := by
  intro g hg
  have hg' : g ∈ F.fixingSubgroup := hg
  show g ∈ E.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg' ⊢
  exact fun x hx => hg' x (h hx)

theorem sym_one_eq {A : Type} [CommRing A] (x : Matrix (Fin 2) (Fin 2) A) : symMat 1 x = x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symMat, Polynomial.coeff_C, Polynomial.coeff_X]

theorem one_iff {m : ℕ} {r : Rep m (Ol p)} {g : G} {c : Ql p} {X : Matrix (Fin m) (Fin m) (Ql p)}
    (hX : IsNilpotent X) (hX0 : X ≠ 0) (h : (gen r g).val = IsNilpotent.exp (c • X)) : r g = 1 ↔ c = 0 :=
  ⟨fun h1 => by_contra fun hc => hX0 (NilpotentExpTrivial.exp_smul_eq_one hX hc
      (by rw [← h, JordanTypeRanks.JordanTypeUniqueness.gen_eq_one h1, Units.val_one])),
    fun hc => JordanTypeRanks.JordanTypeExistence.eq_one_of_gen (by rw [h, hc, zero_smul, IsNilpotent.exp_zero])⟩

theorem ne_zero_of_nz {m : ℕ} {K N : Fld} {P : Ideal Zb} {r : Rep m (Ol p)} {c : G → Ql p}
    {X : Matrix (Fin m) (Fin m) (Ql p)} (hN : FiniteDimensional ℚ N) (hz : InertiaImageInfinite K P r)
    (h : ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N, (gen r g).val = IsNilpotent.exp (c g • X)) : X ≠ 0 := by
  intro hX0
  obtain ⟨g, hg, hne⟩ := hz N hN
  exact hne (JordanTypeRanks.JordanTypeExistence.eq_one_of_gen (by rw [h g hg, hX0, smul_zero, IsNilpotent.exp_zero]))

theorem generic_product_val_eq_symPowKroneckerMatrix {s D : ℕ} {θ : G → (Ol p)ˣ} {Y : Fin s → Rep 2 (Ol p)} {k : Fin s → ℕ}
    {e : Fin D ≃ ∀ t, Fin (k t + 1)} {Z : Rep D (Ol p)} {K : Fld} (hprd : IsPrd (Gal K) θ Y k e Z) {g : G}
    (hg : g ∈ Gal K) (hθ : θ g = 1) : (gen Z g).val = symPowKroneckerMatrix k e (fun t => (gen (Y t) g).val) := by
  ext a b
  show ((Z g).val.map (algebraMap (Ol p) (Ql p))) a b =
    ∏ t, symMat (k t) ((Y t g).val.map (algebraMap (Ol p) (Ql p))) (e a t) (e b t)
  rw [Matrix.map_apply, hprd g hg a b, hθ]
  simp [JordanTypeRanks.JordanTypeSymPower.symMat_map, map_prod]

theorem symProduct_apply_eq_one {s D : ℕ} {θ : G → (Ol p)ˣ} {Y : Fin s → Rep 2 (Ol p)} {k : Fin s → ℕ}
    {e : Fin D ≃ ∀ t, Fin (k t + 1)} {Z : Rep D (Ol p)} {K : Fld} (hprd : IsPrd (Gal K) θ Y k e Z) {g : G}
    (hg : g ∈ Gal K) (hθ : θ g = 1) (hY : ∀ t, Y t g = 1) : Z g = 1 := by
  apply JordanTypeRanks.JordanTypeExistence.eq_one_of_gen
  rw [generic_product_val_eq_symPowKroneckerMatrix hprd hg hθ]
  have hu : (fun t => (gen (Y t) g).val) = fun _ => (1 : Matrix (Fin 2) (Fin 2) (Ql p)) := by
    funext t
    rw [JordanTypeRanks.JordanTypeUniqueness.gen_eq_one (hY t), Units.val_one]
  rw [hu, symPowKroneckerMatrix_one]

end DeRhamReciprocity.N.JordanTypeClauses.SymProductLocalRep
end
end
