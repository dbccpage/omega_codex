import Gln.Reciprocity.RegularWeight.LinearAlgebra.JordanTypes.TensorClauses
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.SeparationClauses
import Gln.Reciprocity.RegularWeight.LinearAlgebra.JordanTypes.NilpotentConjugacy
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.BlockSumField
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CrystallinePotentialAutomorphy.PolarisedBlocks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.SortedMultisets
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N.JordanTypeClauses.SingleBlockJordanType
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F DeRhamReciprocity.N

variable {p : ℕ} [Fact p.Prime]

theorem field_t (hA : JTa) {K : Fld} {P : Ideal Zb} (hK : FiniteDimensional ℚ K) (hP : P.IsMaximal)
    (hp : (p : Zb) ∉ P) {Y Y0 : Rep 2 (Ol p)} (hYl : IsRep (loc K P) Y) (hY0l : IsRep (loc K P) Y0)
    (hz0 : InertiaImageInfinite K P Y0) (b : Prop) (hb : InertiaImageInfinite K P Y ↔ b) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N,
      (b → (Y g = 1 ∨ JT (gen Y g).val {2}) ∧ (Y g = 1 ↔ Y0 g = 1)) ∧ (¬ b → Y g = 1) := by
  by_cases hbb : b
  · have hz := hb.2 hbb
    have hS := ((hA p).2.2.2.2.1 K P Y 1 Y hK hP hp hYl (fun g _ => (SymProductLocalRep.sym_one_eq _).symm)).1 hz
    obtain ⟨N1, hN1, e1⟩ := hS.1 hz
    obtain ⟨N2, c, X0, X1, hN2, hX0, hX1, e2⟩ := JordanTypeRanks.grothendieckUnipotentInertia_holds p 2 2 K P Y0 Y hK hP hp hY0l hYl
    have h0 := SymProductLocalRep.ne_zero_of_nz hN2 hz0 (fun g hg => (e2 g hg).1)
    have h1 := SymProductLocalRep.ne_zero_of_nz hN2 hz (fun g hg => (e2 g hg).2)
    have := hN1; have := hN2
    refine ⟨N1 ⊔ N2, inferInstance, fun g hg => ?_⟩
    obtain ⟨g1, g2⟩ := JordanTypeRanks.WeilDeligneInertiaData.mem_sup hg
    refine ⟨fun _ => ⟨e1 g g1, ?_⟩, fun h => absurd hbb h⟩
    rw [SymProductLocalRep.one_iff hX1 h1 (e2 g g2).2, SymProductLocalRep.one_iff hX0 h0 (e2 g g2).1]
  · obtain ⟨N, hN, e⟩ := JordanTypeRanks.JordanTypeUniqueness.small_triv (fun hz => hbb (hb.1 hz))
    exact ⟨N, hN, fun g hg => ⟨fun h => absurd h hbb, fun _ => e g hg⟩⟩

end DeRhamReciprocity.N.JordanTypeClauses.SingleBlockJordanType

namespace DeRhamReciprocity.N.JordanTypeClauses
open DeRhamReciprocity.F DeRhamReciprocity.N

theorem jordanTypeOfSymProduct_holds : JordanTypeOfSymProduct := by
  intro hA hL p _ K P hK hP hp s D θ Y k e Z U hθ hY hZ hprd hU
  have hYl : ∀ t, IsRep (loc K P) (Y t) := fun t => SymProductLocalRep.isRep_mono (hY t) (SymProductLocalRep.loc_le K P)
  obtain ⟨Nθ, hNθ, eθ⟩ := JordanTypeRanks.JordanTypeUniqueness.small_triv
    (JordanTypeTwist.c1_not_nz hA hK hP hp (SymProductLocalRep.isRep_mono hθ (SymProductLocalRep.loc_le K P)))
  by_cases hT : ∃ t0, P ∈ U t0
  · obtain ⟨t0, ht0⟩ := hT
    have hz0 := (hU t0).2 ht0
    choose N hN hNp using fun t => SingleBlockJordanType.field_t hA hK hP hp (hYl t) (hYl t0) hz0 (P ∈ U t) (hU t)
    have := hNθ
    have : ∀ t, FiniteDimensional ℚ (N t) := hN
    have hfd : FiniteDimensional ℚ (Nθ ⊔ ⨆ t, N t : Fld) := inferInstance
    have hmem : ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal (Nθ ⊔ ⨆ t, N t), g ∈ Gal K ∧ θ g = 1 ∧
        ∀ t, (P ∈ U t → (Y t g = 1 ∨ JT (gen (Y t) g).val {2}) ∧ (Y t g = 1 ↔ Y t0 g = 1)) ∧
          (P ∉ U t → Y t g = 1) := by
      intro g hg
      obtain ⟨hθg, hNg⟩ := JordanTypeRanks.WeilDeligneInertiaData.mem_sup hg
      exact ⟨hg.1.2, JordanTypeTwist.theta_one (eθ g hθg),
        fun t => hNp t g ⟨hg.1, SymProductLocalRep.gal_anti (le_iSup N t) hNg.2⟩⟩
    generalize Nθ ⊔ ⨆ t, N t = Nall at hfd hmem
    have hty : ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal Nall, Y t0 g ≠ 1 → ∃ γ, JT (gen Z g).val γ ∧ blockWeights₃ γ = wz U k P := by
      intro g hg hne
      obtain ⟨hgK, hθg, hYg⟩ := hmem g hg
      obtain ⟨γ, hγ, hw⟩ := KroneckerJordanType.jordanType_symPowKroneckerMatrix hL s k D e (fun t => P ∈ U t) (fun t => (gen (Y t) g).val)
        (fun t ht => ((hYg t).1 ht).1.resolve_left (fun h1 => hne (((hYg t).1 ht).2.1 h1)))
        (fun t ht => by rw [JordanTypeRanks.JordanTypeUniqueness.gen_eq_one ((hYg t).2 ht), Units.val_one])
      exact ⟨γ, by rw [SymProductLocalRep.generic_product_val_eq_symPowKroneckerMatrix hprd hgK hθg]; exact hγ, hw⟩
    have hone : ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal Nall, Y t0 g = 1 → Z g = 1 := by
      intro g hg h1
      obtain ⟨hgK, hθg, hYg⟩ := hmem g hg
      refine SymProductLocalRep.symProduct_apply_eq_one hprd hgK hθg fun t => ?_
      by_cases ht : P ∈ U t
      · exact ((hYg t).1 ht).2.2 h1
      · exact (hYg t).2 ht
    obtain ⟨g0, hg0, hne0⟩ := hz0 Nall hfd
    obtain ⟨γ0, hγ0, hw0⟩ := hty g0 hg0 hne0
    have hall : ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal Nall, Y t0 g ≠ 1 → JT (gen Z g).val γ0 := by
      intro g hg hne
      obtain ⟨γ, hγ, hw⟩ := hty g hg hne
      rw [← hL.1 γ γ0 hγ.2.1 hγ0.2.1 (hw.trans hw0.symm)]
      exact hγ
    refine ⟨γ0, ⟨fun _ => ⟨Nall, hfd, fun g hg => ?_⟩, fun hnz => ?_⟩, hw0⟩
    · by_cases h1 : Y t0 g = 1
      · exact Or.inl (hone g hg h1)
      · exact Or.inr (hall g hg h1)
    · obtain ⟨N3, hN3, e3⟩ := JordanTypeRanks.JordanTypeUniqueness.small_triv hnz
      have := hN3
      have := hfd
      obtain ⟨g, hg, hne⟩ := hz0 (Nall ⊔ N3) inferInstance
      obtain ⟨hgN, hg3⟩ := JordanTypeRanks.WeilDeligneInertiaData.mem_sup hg
      have hJ := hall g hgN hne
      rw [JordanTypeRanks.JordanTypeUniqueness.gen_eq_one (e3 g hg3)] at hJ
      exact NilpotentExpTrivial.jordanType_one_eq_replicate hJ
  · push Not at hT
    have hf : ∀ t, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N, Y t g = 1 :=
      fun t => JordanTypeRanks.JordanTypeUniqueness.small_triv (fun hz => hT t ((hU t).1 hz))
    choose N hN hNp using hf
    have := hNθ
    have : ∀ t, FiniteDimensional ℚ (N t) := hN
    have hfd : FiniteDimensional ℚ (Nθ ⊔ ⨆ t, N t : Fld) := inferInstance
    have hone : ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal (Nθ ⊔ ⨆ t, N t), Z g = 1 := by
      intro g hg
      obtain ⟨hθg, hNg⟩ := JordanTypeRanks.WeilDeligneInertiaData.mem_sup hg
      exact SymProductLocalRep.symProduct_apply_eq_one hprd hg.1.2 (JordanTypeTwist.theta_one (eθ g hθg))
        fun t => hNp t g ⟨hg.1, SymProductLocalRep.gal_anti (le_iSup N t) hNg.2⟩
    obtain ⟨γ, hγ, hw⟩ := KroneckerJordanType.jordanType_symPowKroneckerMatrix (p := p) hL s k D e (fun t => P ∈ U t) (fun _ => 1)
      (fun t ht => absurd ht (hT t)) (fun _ _ => rfl)
    rw [SymPowerJordanType.symPowKroneckerMatrix_one] at hγ
    refine ⟨γ, ⟨fun hz => ?_, fun _ => NilpotentExpTrivial.jordanType_one_eq_replicate hγ⟩, hw⟩
    obtain ⟨g, hg, hne⟩ := hz _ hfd
    exact absurd (hone g hg) hne

end DeRhamReciprocity.N.JordanTypeClauses
end
end
section

namespace DeRhamReciprocity.N

theorem jTt_holds : JTt :=
  JordanTypeClauses.jTt_of JordanTypeClauses.jordanTypeOfTensor_holds JordanTypeClauses.characterDeterminesMonodromy₂_holds JordanTypeClauses.jordanTypeOfTwist_holds JordanTypeClauses.jordanTypeOfSymProduct_holds

end DeRhamReciprocity.N

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F
open SeparationElementChoice

namespace SeparationMonodromy
variable {p : ℕ} [Fact p.Prime]

theorem sq_zero {Y : Matrix (Fin 2) (Fin 2) (Ql p)} (hY : IsNilpotent Y) : Y ^ 2 = 0 := by
  have h1 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hY
  have h2 : Y.charpoly = Polynomial.X ^ 2 := by
    have := h1.eq_zero
    simpa [sub_eq_zero] using this
  have := Matrix.aeval_self_charpoly Y
  rw [h2] at this
  simpa using this

theorem exp_sq {Y : Matrix (Fin 2) (Fin 2) (Ql p)} (h : Y ^ 2 = 0) : IsNilpotent.exp Y = 1 + Y := by
  rw [IsNilpotent.exp_eq_sum h]
  simp [Finset.sum_range_succ]

theorem scal_of_comm {a : Matrix (Fin 2) (Fin 2) (Ql p)}
    (h : ∀ Z : Matrix (Fin 2) (Fin 2) (Ql p), Z.trace = 0 → a * Z = Z * a) : a = a 0 0 • 1 := by
  have h1 := h !![0, 1; 0, 0] (by simp [Matrix.trace_fin_two])
  have h2 := h !![0, 0; 1, 0] (by simp [Matrix.trace_fin_two])
  have e1 := congrFun (congrFun h1 0) 1
  have e2 := congrFun (congrFun h1 1) 1
  have e3 := congrFun (congrFun h2 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e1 e2 e3
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, e1, e2, e3]

theorem comm_of_adQuo {K : Fld} {S : Subgroup G} {A A' : Rep 2 (Ol p)} (hq : AdQuo K S A A') {g : G}
    (hg : g ∈ S) (h1 : A' g = 1) :
    ∀ Z : Matrix (Fin 2) (Fin 2) (Ql p), Z.trace = 0 → (gen A g).val * Z = Z * (gen A g).val := by
  obtain ⟨W, f, -, hr, heq⟩ := hq
  intro Z hZ
  obtain ⟨X, rfl⟩ := (hr Z).1 hZ
  obtain ⟨h, hf⟩ := heq g hg X
  have g1 : gen A' g = 1 := by simp [gen, h1]
  have hX : (⟨_, h⟩ : W) = X := Subtype.ext (by simp [g1])
  rw [hX] at hf
  have e2 : f X * (gen A g).val = (gen A g).val * f X := by
    conv_lhs => rw [hf]
    rw [mul_assoc, Units.inv_mul, mul_one]
  exact e2.symm

theorem one_of_scal {a Y : Matrix (Fin 2) (Fin 2) (Ql p)} (hY : IsNilpotent Y) (ha : a = IsNilpotent.exp Y)
    (hs : a = a 0 0 • 1) : a = 1 := by
  have hY2 := sq_zero hY
  obtain ⟨c, hc⟩ : ∃ c, a = c • (1 : Matrix (Fin 2) (Fin 2) (Ql p)) := ⟨_, hs⟩
  rw [ha, exp_sq hY2] at hc
  have hYc : Y = (c - 1) • (1 : Matrix (Fin 2) (Fin 2) (Ql p)) := by
    rw [sub_smul, one_smul]
    exact eq_sub_of_add_eq' hc
  rw [hYc, _root_.smul_pow, one_pow] at hY2
  have e := congrFun (congrFun hY2 0) 0
  simp at e
  have hc1 : c = 1 := sub_eq_zero.1 e
  rw [ha, exp_sq (sq_zero hY), hYc, hc1]
  simp

theorem loc_rep {K : Fld} {P : Ideal Zb} {m : ℕ} {r : Rep m (Ol p)} (hr : IsRep (Gal K) r) : IsRep (loc K P) r :=
  ⟨fun a ha b hb => hr.1 a (Subgroup.mem_inf.1 ha).2 b (Subgroup.mem_inf.1 hb).2,
    hr.2.mono fun _ hx => (Subgroup.mem_inf.1 hx).2⟩

theorem c1_holds : SeparationClauses.C1 := by
  intro j0 j1 p _ K hK A A' P hA hA' hB hB' hP hp hz hz'
  suffices hD : Dens K A A' from SeparationPolynomial.c2_holds j0 j1 p K hK A A' hA hA' hB hB' hD
  obtain ⟨-, N, hKN, hN, hAd, hSc⟩ := hB
  rcases j0 p 2 2 K N A A' le_rfl hKN hN hA hA' hAd hSc with hD | hq
  · exact hD
  exfalso
  obtain ⟨N1, t, X, X', hN1, hX, -, hex⟩ :=
    DeRhamReciprocity.F.JordanTypeRanks.grothendieckUnipotentInertia_holds p 2 2 K P A A' hK hP hp (loc_rep hA) (loc_rep hA')
  unfold InertiaImageInfinite at hz'
  push_neg at hz'
  obtain ⟨N2, hN2, h2⟩ := hz'
  have := hN
  have := hN1
  have := hN2
  obtain ⟨g, hg, hne⟩ := hz (N ⊔ N1 ⊔ N2) inferInstance
  have gI := (Subgroup.mem_inf.1 hg).1
  have gS := (Subgroup.mem_inf.1 hg).2
  have gN : g ∈ Gal N := gal_anti (le_sup_left.trans le_sup_left) gS
  have gN1 : g ∈ Gal N1 := gal_anti (le_sup_right.trans le_sup_left) gS
  have gN2 : g ∈ Gal N2 := gal_anti le_sup_right gS
  have h1 : A' g = 1 := h2 g (Subgroup.mem_inf.2 ⟨gI, gN2⟩)
  have hexg := (hex g (Subgroup.mem_inf.2 ⟨gI, gN1⟩)).1
  have hs := scal_of_comm (comm_of_adQuo hq gN h1)
  have ha := one_of_scal (hX.smul (t g)) hexg hs
  apply hne
  have e1 : gen A g = gen A 1 := by
    apply Units.ext
    rw [ha]
    simp [gen, rep_one hA]
  rw [BlockSumAvoidField.gen_inj e1, rep_one hA]

end SeparationMonodromy
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace SeparationDirectSum
variable {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] {d : J → ℕ} {D : ℕ}

def integralBlockSum (e : (Σ j, Fin (d j)) ≃ Fin D) (ρ : ∀ j, Rep (d j) (Ol p)) : Rep D (Ol p) :=
  fun g => BlockSumAvoidField.bd e fun j => ρ j g

theorem generic_integralBlockSum_val (e : (Σ j, Fin (d j)) ≃ Fin D) (ρ : ∀ j, Rep (d j) (Ol p)) (g : G) :
    (gen (integralBlockSum e ρ) g).val = BlockSumAvoidField.bv e fun j => (gen (ρ j) g).val := by
  ext a b
  simp only [gen, integralBlockSum, BlockSumAvoidField.bd, BlockSumAvoidField.bv, Matrix.GeneralLinearGroup.map_apply, Matrix.map_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal'_apply]
  split_ifs <;> simp

theorem isRep_integralBlockSum (e : (Σ j, Fin (d j)) ≃ Fin D) {ρ : ∀ j, Rep (d j) (Ol p)} {H : Subgroup G}
    (h : ∀ j, IsRep H (ρ j)) : IsRep H (integralBlockSum e ρ) := by
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · have e1 : (fun j => ρ j (a * b)) = fun j => ρ j a * ρ j b := funext fun j => (h j).1 a ha b hb
    show BlockSumAvoidField.bd e _ = _
    rw [e1, BlockSumAvoidField.bd_mul]
    rfl
  · have c : Continuous fun A : ∀ j, Matrix (Fin (d j)) (Fin (d j)) (Ql p) => BlockSumAvoidField.bv e A :=
      (continuous_id.matrix_blockDiagonal').matrix_reindex e e
    have e2 : (fun g => (gen (integralBlockSum e ρ) g).val) = fun g => BlockSumAvoidField.bv e fun j => (gen (ρ j) g).val :=
      funext fun g => generic_integralBlockSum_val e ρ g
    rw [e2]
    exact c.comp_continuousOn (continuousOn_pi.2 fun j => (h j).2)

theorem unramifiedAe_integralBlockSum (e : (Σ j, Fin (d j)) ≃ Fin D) {ρ : ∀ j, Rep (d j) (Ol p)} {K : Fld}
    (h : ∀ j, AutomorphyLifting.UnrAe K (ρ j)) : AutomorphyLifting.UnrAe K (integralBlockSum e ρ) := by
  choose B hB using h
  refine ⟨Finset.univ.biUnion B, fun P hP hO g hg => ?_⟩
  have e1 : (fun j => ρ j g) = fun j => (1 : GL (Fin (d j)) (Ol p)) := funext fun j =>
    hB j P hP (fun q hq hq' => hO q (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hq⟩) hq') g hg
  show BlockSumAvoidField.bd e _ = 1
  rw [e1]
  exact Units.ext (BlockSumAvoidField.bv_one_eq_one e)

theorem dense_of_dense_integralBlockSum (e : (Σ j, Fin (d j)) ≃ Fin D) (ρ : ∀ j, Rep (d j) (Ol p)) {N : Fld} {m : ℕ}
    {A : Rep m (Ol p)} (hD : Dens N A (integralBlockSum e ρ)) (j : J) : Dens N A (ρ j) := by
  intro N' hN' g₀ hg₀ f hf g hg s hs
  let φ : (Fin m × Fin m) ⊕ (Fin (d j) × Fin (d j)) → (Fin m × Fin m) ⊕ (Fin D × Fin D) :=
    Sum.elim Sum.inl fun q => Sum.inr (e ⟨j, q.1⟩, e ⟨j, q.2⟩)
  have key : ∀ (x : Matrix (Fin m) (Fin m) (Ql p)) (g' : G),
      MvPolynomial.eval (co2 x (gen (integralBlockSum e ρ) g').val) (MvPolynomial.rename φ f) =
        MvPolynomial.eval (co2 x (gen (ρ j) g').val) f := by
    intro x g'
    have hc : (co2 x (gen (integralBlockSum e ρ) g').val ∘ φ) = co2 x (gen (ρ j) g').val := by
      funext q
      rcases q with q | q
      · rfl
      · simp [φ, co2, generic_integralBlockSum_val, BlockSumAvoidField.bv, Matrix.reindex_apply, Matrix.blockDiagonal'_apply_eq]
    rw [MvPolynomial.eval_rename, hc]
  have := hD N' hN' g₀ hg₀ (MvPolynomial.rename φ f) (fun g hg => by rw [key]; exact hf g hg) g hg s hs
  rwa [key] at this

theorem c4_holds : SeparationClauses.C4 := by
  intro p _ K _ J _ d ρ h
  let e := Fintype.equivFin (Σ j, Fin (d j))
  exact ⟨_, integralBlockSum e ρ, isRep_integralBlockSum e fun j => (h j).1, unramifiedAe_integralBlockSum e fun j => (h j).2,
    fun N m A hD j => dense_of_dense_integralBlockSum e ρ hD j⟩

end SeparationDirectSum
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open DeRhamReciprocity.F

namespace SeparationRestriction

theorem gal_anti {K N : Fld} (h : K ≤ N) : Gal N ≤ Gal K :=
  IntermediateField.fixingSubgroup_antitone h

theorem c3_holds : SeparationClauses.C3 := by
  intro p _ K _ m d A ρ N _ _ hKN hN hD N' hN' g₀ hg₀ f hf g hg s hs
  have := hN
  have := hN'
  have e : K ⊔ (N ⊔ N') = N ⊔ N' := sup_eq_right.2 (hKN.trans le_sup_left)
  have hf' : ∀ g ∈ CyclotomicTowerGalois p (K ⊔ (N ⊔ N')),
      MvPolynomial.eval (co2 (gen A (g₀ * g)).val (gen ρ (g₀ * g)).val) f = 0 := by
    rw [e]; exact hf
  have hg' : g ∈ CyclotomicTowerGalois p (K ⊔ (N ⊔ N')) := by rw [e]; exact hg
  exact hD (N ⊔ N') inferInstance g₀ (gal_anti hKN hg₀) f hf' g hg' s hs

end SeparationRestriction
end DeRhamReciprocity.N
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.N.RegularElementsSpan
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open TwistedSeedStatements DeRhamReciprocity.CharpolyScalingSeparable DeRhamReciprocity.KroneckerSpanIrreducible DeRhamReciprocity.JointDensityTwoBlocks
variable {p m : ℕ} [Fact p.Prime]

theorem sep_diag (m : ℕ) : (Matrix.diagonal fun i : Fin m => ((i : ℕ) : Ql p)).charpoly.Separable := by
  rw [Matrix.charpoly_diagonal, Polynomial.separable_prod_X_sub_C_iff]
  intro i j h
  exact Fin.ext (Nat.cast_injective h)

theorem lin (hm : 0 < m) (φ : Matrix (Fin m) (Fin m) (Ql p) →ₗ[Ql p] Ql p)
    (hH : ∀ s : Matrix (Fin m) (Fin m) (Ql p), s.det = 1 → φ s * dd s = 0) : φ = 0 := by
  let E : MvPolynomial (Fin m × Fin m) (Ql p) :=
    dd (gm (F := Ql p) fun i j => ((i, j) : Fin m × Fin m))
  have hE : ∀ x : Matrix (Fin m) (Fin m) (Ql p), MvPolynomial.eval (fun q => x q.1 q.2) E = dd x := fun x => by
    rw [charpolyDiscr_map, gm_map]
    rfl
  have hE0 : E ≠ 0 := fun h => by
    have := hE (Matrix.diagonal fun i : Fin m => ((i : ℕ) : Ql p))
    rw [h, map_zero] at this
    exact dd_ne_zero_of_separable_charpoly _ (sep_diag m) this.symm
  refine lin_zero φ E hE0 fun x hx => ?_
  rw [hE]
  obtain ⟨t, s, ht, hs, hts⟩ := ex_scale hm x 1 hx (by simp)
  rw [one_mul] at hts
  have h1 := hH s hs
  rw [← hts, map_smul, smul_eq_mul] at h1
  by_contra hne
  have h2 := left_ne_zero_of_mul hne
  have h3 := right_ne_zero_of_mul hne
  have h4 : dd (t • x) ≠ 0 := dd_ne_zero_of_separable_charpoly _ (sep_smul _ t ht (separable_charpoly_of_discr_ne_zero _ h3))
  exact (mul_ne_zero (mul_ne_zero ht h2) h4) h1

theorem spanSelf : SpanSelf := by
  intro _ hT p m _ K R hm hK hR hB
  have hD : Dens K R (rk0 (p := p)) := (hT.jd1 hT.jd0 p m 0 K R rk0 hK hR (isRep_rankZero₂ K) hB).1 (by omega)
  have hS : Spans (RegularElements K R) (gen R) := by
    refine span_top _ fun φ hφ => lin (by omega) φ fun s hs => ?_
    let P := lfp φ (firstBlockGenericMatrix p 0 m) * dd (firstBlockGenericMatrix p 0 m)
    have hP : ∀ x y, MvPolynomial.eval (co2 x y) P = φ x * dd x := fun x y => by
      rw [map_mul, eval_lfp, charpolyDiscr_map, gX_map_eval_co2]
    have := hD K hK 1 (one_mem _) P (fun g hg => by
      rw [one_mul, hP]
      have hg' : g ∈ CyclotomicTowerGalois p K := sup_idem K ▸ hg
      by_cases hs' : (gen R g).val.charpoly.Separable
      · rw [hφ _ ⟨g, ⟨hg', hs'⟩, rfl⟩, zero_mul]
      · have h0 : dd (gen R g).val = 0 := by
          by_contra h
          exact hs' (separable_charpoly_of_discr_ne_zero _ h)
        rw [h0, mul_zero]) 1 (by rw [sup_idem]; exact one_mem_cyclotomicTowerGalois K) s hs
    rwa [hP, one_mul, gen_id hR, Units.val_one, one_mul] at this
  exact ⟨hS, hS⟩

end DeRhamReciprocity.N.RegularElementsSpan
end
end
