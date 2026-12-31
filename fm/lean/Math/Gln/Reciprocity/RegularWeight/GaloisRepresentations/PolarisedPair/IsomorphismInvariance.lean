import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.QuadraticStep
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.Transvections
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace IsomorphismInvariance
variable {p n m : ℕ} [Fact p.Prime]

theorem pol_iff (K : Fld) (e : ℤ) (r : Rep n (Ol p)) : IsSymmetricallyPolarised K e r ↔ ∀ c, AutomorphicRepresentationsGL.IsCx c →
    ∃ J : Matrix (Fin n) (Fin n) (Ql p), J.IsSymm ∧ J.det ≠ 0 ∧
      ∀ g ∈ Gal K, eps p g ^ e • ((gen r g).valᵀ * J * (gen r (c * g * c)).val) = J := by
  simp only [IsSymmetricallyPolarised, AutomorphicRepresentationsGL.PolOddE, sub_sub_cancel]

theorem gen_eq_one {r : Rep n (Ol p)} {g : G} (h : r g = 1) : gen r g = 1 := by simp [gen, h]

theorem eq_one_of_gen {r : Rep n (Ol p)} {g : G} (h : gen r g = 1) : r g = 1 := by
  have hv : (gen r g).val = 1 := by rw [h]; rfl
  apply Units.ext
  ext i j
  have e2 : (gen r g).val i j = (1 : Matrix (Fin n) (Fin n) (Ql p)) i j := congrFun (congrFun hv i) j
  have e3 : (gen r g).val i j = ((r g).val i j : Ql p) := rfl
  rw [e3] at e2
  rw [e2]
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem conj_mem {K : Fld} (hK : Fd K) {c g : G} (hc : AutomorphicRepresentationsGL.IsCx c) (hg : g ∈ Gal K) : c * g * c ∈ Gal K := by
  have cm := hK.1
  have hc' : c ∈ Gal (kp K) := mem_Gal.2 fun x hx => by
    have h2 : x ∈ IntermediateField.fixedField (Subgroup.closure {c | GreenbergWilesCohomology.Conj c}) := hx.2
    rw [IntermediateField.mem_fixedField_iff] at h2
    exact h2 c (Subgroup.subset_closure hc)
  have hle : Gal K ≤ Gal (kp K) := Gal_anti cm.le
  have n1 : c ∉ Gal K := cm.cx c hc
  have n2 : c * g ∉ Gal K := fun h => n1 (by
    have := (Gal K).mul_mem h ((Gal K).inv_mem hg)
    simpa using this)
  exact cm.two _ ((Gal (kp K)).mul_mem hc' (hle hg)) _ hc' n2 n1

section iso
variable {H : Subgroup G} {R S : Rep n (Ol p)}

theorem charpoly_eq_of_conj₂ {X : GL (Fin n) (Ql p)} {g : G} (h : gen S g = X * gen R g * X⁻¹) :
    (gen S g).val.charpoly = (gen R g).val.charpoly := by
  have e := Matrix.charpoly_units_conj X (gen R g).val
  rw [← e, h, Units.val_mul, Units.val_mul, Matrix.coe_units_inv]

theorem iso_symm {r s : Rep n (Ql p)} (h : Iso H r s) : Iso H s r := by
  obtain ⟨X, hX⟩ := h
  exact ⟨X⁻¹, fun g hg => by rw [hX g hg]; group⟩

theorem iso_mono {H' : Subgroup G} {r s : Rep n (Ql p)} (le : H' ≤ H) (h : Iso H r s) : Iso H' r s := by
  obtain ⟨X, hX⟩ := h
  exact ⟨X, fun g hg => hX g (le hg)⟩

theorem one_of_iso (h : Iso H (gen R) (gen S)) {g : G} (hg : g ∈ H) (e : R g = 1) : S g = 1 := by
  obtain ⟨X, hX⟩ := h
  apply eq_one_of_gen
  rw [hX g hg, gen_eq_one e]
  group

theorem unram_of {K : Fld} (h : Iso (Gal K) (gen R) (gen S)) {P : Ideal Zb} (u : Unram K P R) : Unram K P S :=
  fun g hg => one_of_iso h hg.2 (u g hg)

theorem unramifiedAe_of_iso {K : Fld} (h : Iso (Gal K) (gen R) (gen S)) (u : AutomorphyLifting.UnrAe K R) : AutomorphyLifting.UnrAe K S := by
  obtain ⟨B, hB⟩ := u
  exact ⟨B, fun P hP ho => unram_of h (hB P hP ho)⟩

theorem frobeniusPolynomial_of_iso {K : Fld} (h : Iso (Gal K) (gen R) (gen S)) {ι : Ql p ≃+* ℂ} {P : Ideal Zb} {Q : ℂ[X]}
    (u : UnramifiedWithFrobeniusCharpoly ι K P R Q) : UnramifiedWithFrobeniusCharpoly ι K P S Q := by
  refine ⟨unram_of h u.1, fun φ hφ => ?_⟩
  obtain ⟨X, hX⟩ := h
  rw [charpoly_eq_of_conj₂ (hX _ ((Gal K).inv_mem hφ.1))]
  exact u.2 φ hφ

theorem attached_of_iso {K : Fld} [NumberField K] {π : Cusp K (Fin n)} {ι : Ql p ≃+* ℂ} {e : ℤ}
    (h : Iso (Gal K) (gen R) (gen S)) (hS : IsRep (Gal K) S) (a : AutomorphyLifting.E.IsAttachedHalfExponent π ι e R) : AutomorphyLifting.E.IsAttachedHalfExponent π ι e S := by
  obtain ⟨-, B, hB⟩ := a
  exact ⟨hS, B, fun P hP ho => ⟨(hB P hP ho).1, frobeniusPolynomial_of_iso h (hB P hP ho).2⟩⟩

theorem spans_of {A : Set G} {r s : Rep n (Ql p)} {X : GL (Fin n) (Ql p)}
    (hX : ∀ g ∈ A, s g = X * r g * X⁻¹) (h : Spans A r) : Spans A s := by
  let c : Matrix (Fin n) (Fin n) (Ql p) →ₗ[Ql p] Matrix (Fin n) (Fin n) (Ql p) :=
    (LinearMap.mulLeft (Ql p) X.val) ∘ₗ (LinearMap.mulRight (Ql p) X⁻¹.val)
  have hc : Function.Surjective c := fun M => ⟨X⁻¹.val * M * X.val, by
    simp only [c, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    have a1 : X.val * X⁻¹.val = 1 := X.mul_inv
    have a2 : X.val * X⁻¹.val = 1 := X.mul_inv
    calc X.val * (X⁻¹.val * M * X.val * X⁻¹.val)
        = (X.val * X⁻¹.val) * M * (X.val * X⁻¹.val) := by simp only [mul_assoc]
      _ = M := by rw [a1, one_mul, mul_one]⟩
  have e : (fun g => (s g).val) '' A = c '' ((fun g => (r g).val) '' A) := by
    rw [Set.image_image]
    refine Set.image_congr fun g hg => ?_
    simp only [c, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
    rw [hX g hg, Units.val_mul, Units.val_mul, mul_assoc]
  unfold Spans at h ⊢
  rw [e, ← Submodule.map_span, h, Submodule.map_top, LinearMap.range_eq_top]
  exact hc

theorem regularElements_eq_of_iso {K : Fld} (h : Iso (Gal K) (gen R) (gen S)) : RegularElements K R = RegularElements K S := by
  obtain ⟨X, hX⟩ := h
  ext g
  constructor
  · rintro ⟨a, b⟩
    exact ⟨a, by rw [charpoly_eq_of_conj₂ (hX g a.1)]; exact b⟩
  · rintro ⟨a, b⟩
    exact ⟨a, by rw [← charpoly_eq_of_conj₂ (hX g a.1)]; exact b⟩

theorem span_of {K : Fld} {R' S' : Rep n (Ol p)} (h : Iso (Gal K) (gen R) (gen S))
    (h' : Iso (Gal K) (gen R') (gen S')) (a : RegularElementsSpan₂ K R R') : RegularElementsSpan₂ K S S' := by
  unfold RegularElementsSpan₂
  rw [← regularElements_eq_of_iso h']
  obtain ⟨X, hX⟩ := h
  obtain ⟨Y, hY⟩ := h'
  exact ⟨spans_of (fun g hg => hX g hg.1.1) a.1, spans_of (fun g hg => hY g hg.1.1) a.2⟩

theorem mon_of {K : Fld} {R' S' : Rep n (Ol p)} {P : Ideal Zb} (h : Iso (Gal K) (gen R) (gen S))
    (h' : Iso (Gal K) (gen R') (gen S')) (a : MonEq K P R R') : MonEq K P S S' := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨B, hB⟩ := h'
  obtain ⟨N, X, fN, hN⟩ := a
  refine ⟨N, A * X * B⁻¹, fN, fun g hg => ?_⟩
  have e : gen R' g = B⁻¹ * gen S' g * B := by rw [hB g hg.1.2]; group
  rw [hA g hg.1.2, hN g hg, e]
  group

theorem isPotentiallyGenericAt_of_iso {K : Fld} {P : Ideal Zb} (h : Iso (Gal K) (gen R) (gen S)) (a : IsPotentiallyGenericAt K P R) : IsPotentiallyGenericAt K P S := by
  obtain ⟨X, hX⟩ := h
  intro N T fN hT
  have a1 : X.val * X⁻¹.val = 1 := X.mul_inv
  have a2 : X⁻¹.val * X.val = 1 := X.inv_mul
  have key : X⁻¹.val * T * X.val = 0 := a N _ fN fun g hg => by
    have e := hT g hg
    rw [hX g hg.1.2, Units.val_mul, Units.val_mul] at e
    have e2 := congrArg (fun M => X⁻¹.val * M * X.val) e
    simp only [Matrix.mul_smul, Matrix.smul_mul] at e2
    calc X⁻¹.val * T * X.val * (gen R g).val
        = X⁻¹.val * (T * (X.val * (gen R g).val * X⁻¹.val)) * X.val := by
          simp only [mul_assoc]; rw [a2, mul_one]
      _ = eps p g • (X⁻¹.val * (X.val * (gen R g).val * X⁻¹.val * T) * X.val) := e2
      _ = eps p g • ((gen R g).val * (X⁻¹.val * T * X.val)) := by
          congr 1
          calc _ = (X⁻¹.val * X.val) * (gen R g).val * (X⁻¹.val * T * X.val) := by simp only [mul_assoc]
            _ = _ := by rw [a2, one_mul]
  calc T = (X.val * X⁻¹.val) * T * (X.val * X⁻¹.val) := by rw [a1, one_mul, mul_one]
    _ = X.val * (X⁻¹.val * T * X.val) * X⁻¹.val := by simp only [mul_assoc]
    _ = 0 := by rw [key]; simp

theorem pol_of {K : Fld} {e : ℤ} (hK : Fd K) (h : Iso (Gal K) (gen R) (gen S)) (a : IsSymmetricallyPolarised K e R) : IsSymmetricallyPolarised K e S := by
  rw [pol_iff] at a ⊢
  obtain ⟨X, hX⟩ := h
  intro c hc
  obtain ⟨J, s, d, hJ⟩ := a c hc
  have a2 : X⁻¹.val * X.val = 1 := X.inv_mul
  have a2t : X.valᵀ * X⁻¹.valᵀ = 1 := by rw [← Matrix.transpose_mul, a2, Matrix.transpose_one]
  have dy : (X⁻¹.val).det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det a2
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  refine ⟨X⁻¹.valᵀ * J * X⁻¹.val, ?_, ?_, fun g hg => ?_⟩
  · unfold Matrix.IsSymm at s ⊢
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, s, mul_assoc]
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero dy d) dy
  · have e := hJ g hg
    rw [hX g hg, hX _ (conj_mem hK hc hg)]
    simp only [Units.val_mul, Matrix.transpose_mul]
    set a := (gen R g).val
    set b := (gen R (c * g * c)).val
    have : X⁻¹.valᵀ * (aᵀ * X.valᵀ) * (X⁻¹.valᵀ * J * X⁻¹.val) * (X.val * b * X⁻¹.val) =
        X⁻¹.valᵀ * (aᵀ * J * b) * X⁻¹.val := by
      calc _ = X⁻¹.valᵀ * aᵀ * (X.valᵀ * X⁻¹.valᵀ) * J * (X⁻¹.val * X.val) * b * X⁻¹.val := by
            simp only [mul_assoc]
        _ = _ := by rw [a2, a2t]; simp only [mul_one, mul_assoc]
    rw [this]
    conv_rhs => rw [← e]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
end iso
end IsomorphismInvariance
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace TensorCongruence
open IsomorphismInvariance
variable {p n m : ℕ} [Fact p.Prime]

theorem kronecker_transpose {T : Type} [CommRing T] (a : Matrix (Fin n) (Fin n) T) (b : Matrix (Fin m) (Fin m) T) :
    (AutomorphicRepresentationsGL.kr a b)ᵀ = AutomorphicRepresentationsGL.kr aᵀ bᵀ := by
  ext i j
  simp [AutomorphicRepresentationsGL.kr, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply]

theorem kronecker_smul_smul {T : Type} [CommRing T] (s t : T) (a : Matrix (Fin n) (Fin n) T) (b : Matrix (Fin m) (Fin m) T) :
    AutomorphicRepresentationsGL.kr (s • a) (t • b) = (s * t) • AutomorphicRepresentationsGL.kr a b := by
  ext i j
  simp only [AutomorphicRepresentationsGL.kr, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem det_kronecker₂ {T : Type} [CommRing T] (a : Matrix (Fin n) (Fin n) T) (b : Matrix (Fin m) (Fin m) T) :
    (AutomorphicRepresentationsGL.kr a b).det = a.det ^ m * b.det ^ n := by
  have := Matrix.det_kronecker a b
  simp only [Fintype.card_fin] at this
  rw [AutomorphicRepresentationsGL.kr, Matrix.det_reindex_self]
  exact this

theorem tensorRep_val₂ {T : Type} [CommRing T] (r : Rep n T) (w : Rep m T) (g : G) :
    (tn r w g).val = AutomorphicRepresentationsGL.kr (r g).val (w g).val := rfl

theorem isSymmetricallyPolarised_tensor {K : Fld} {e e' : ℤ} {ρ : Rep n (Ol p)} {A : Rep m (Ol p)} (h : IsSymmetricallyPolarised K e ρ) (h' : IsSymmetricallyPolarised K e' A) :
    IsSymmetricallyPolarised K (e + e') (tn ρ A) := by
  rw [pol_iff] at h h' ⊢
  intro c hc
  obtain ⟨J, s, d, hJ⟩ := h c hc
  obtain ⟨J', s', d', hJ'⟩ := h' c hc
  refine ⟨AutomorphicRepresentationsGL.kr J J', ?_, ?_, fun g hg => ?_⟩
  · unfold Matrix.IsSymm at s s' ⊢
    rw [kronecker_transpose, s, s']
  · rw [det_kronecker₂]
    exact mul_ne_zero (pow_ne_zero _ d) (pow_ne_zero _ d')
  · rw [PolarisedDeformation.kf.generic_tensorRep, tensorRep_val₂, tensorRep_val₂, kronecker_transpose, ← AutomorphicRepresentationsGL.kroneckerFin_mul, ← AutomorphicRepresentationsGL.kroneckerFin_mul]
    conv_rhs => rw [← hJ g hg, ← hJ' g hg, kronecker_smul_smul]
    rw [zpow_add₀ (AutomorphicRepresentationsGL.eps_ne g)]

theorem monodromyEq_tensor {K : Fld} {P : Ideal Zb} {ρ B : Rep n (Ol p)} {A : Rep m (Ol p)} (h : MonEq K P ρ B) :
    MonEq K P (tn ρ A) (tn B A) := by
  obtain ⟨N, X, fN, hN⟩ := h
  refine ⟨N, tn (fun _ => X) (fun _ => 1) 1, fN, fun g hg => ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, PolarisedDeformation.kf.generic_tensorRep, PolarisedDeformation.kf.generic_tensorRep, tensorRep_val₂, tensorRep_val₂, tensorRep_val₂, ← AutomorphicRepresentationsGL.kroneckerFin_mul, ← AutomorphicRepresentationsGL.kroneckerFin_mul]
  have e : gen ρ g * X = X * gen B g := by rw [hN g hg]; group
  have e2 : (gen ρ g).val * X.val = X.val * (gen B g).val := by
    rw [← Units.val_mul, e, Units.val_mul]
  rw [e2]
  simp

theorem unrAe_tn_of_unrAe {K : Fld} {ρ : Rep n (Ol p)} {A : Rep m (Ol p)} (h : AutomorphyLifting.UnrAe K ρ) (h' : AutomorphyLifting.UnrAe K A) :
    AutomorphyLifting.UnrAe K (tn ρ A) := by
  obtain ⟨B, hB⟩ := h
  obtain ⟨B', hB'⟩ := h'
  refine ⟨B ∪ B', fun P hP ho g hg => PolarisedDeformation.mt1.tensor_eq_one_of_eq_one₂ _ _ _ (hB P hP ?_ g hg) (hB' P hP ?_ g hg)⟩
  · exact fun q hq => ho q (Finset.mem_union_left _ hq)
  · exact fun q hq => ho q (Finset.mem_union_right _ hq)

theorem red_hom {H : Subgroup G} {ρ : Rep n (Ol p)} (h : IsRep H ρ) : IsHom H (red ρ) := fun a ha b hb => by
  simp only [red]
  rw [h.1 a ha b hb, map_mul]

theorem congruent_tensor₂ {K₀ K M : Fld} {ρ B : Rep n (Ol p)} {A : Rep m (Ol p)} (hρ : IsRep (Gal K₀) ρ) (hB : IsRep (Gal K₀) B)
    (ab : AbsorbsResidualReps K₀ M K A) (k : ∀ g ∈ Gal M, red ρ g = 1 ∧ red B g = 1) : Cong K (tn ρ A) (tn B A) := fun g hg => by
  rw [PolarisedDeformation.kf.reduction_tensorRep, PolarisedDeformation.kf.reduction_tensorRep]
  exact (ab n (red ρ) (red_hom hρ) (fun x hx => (k x hx).1) g hg).trans
    (ab n (red B) (red_hom hB) (fun x hx => (k x hx).2) g hg).symm
end TensorCongruence
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace PurityRestriction
open IsomorphismInvariance
variable {p n : ℕ} [Fact p.Prime]

theorem gen_hom {H : Subgroup G} {r : Rep n (Ol p)} (h : IsRep H r) : IsHom H (gen r) := fun a ha b hb => by
  simp only [gen]
  rw [h.1 a ha b hb, map_mul]

theorem root_mem {E : Type} [Field E] {M : Multiset E} {a : E} (h : (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol M).IsRoot a) : a ∈ M := by
  have ne : AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol M ≠ 0 :=
    (monic_multiset_prod_of_monic _ _ fun b _ => monic_X_sub_C b).ne_zero
  have := (mem_roots ne).2 h
  simpa [AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, roots_multiset_prod_X_sub_C] using this

theorem pow_root {A : Matrix (Fin n) (Fin n) (Ql p)} {f : ℕ} {a : Ql p} (h : (A ^ f).charpoly.IsRoot a) :
    ∃ b, A.charpoly.IsRoot b ∧ b ^ f = a := by
  have e : A.charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol A.charpoly.roots :=
    (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic (Matrix.charpoly_monic A)
  rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_pow₂ e f] at h
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 (root_mem h)
  exact ⟨b, isRoot_of_mem_roots hb, rfl⟩

theorem upure_up {ι : Ql p ≃+* ℂ} {K L : Fld} {P : Ideal Zb} (hP : P.IsMaximal) (fL : FiniteDimensional ℚ L)
    {r : Rep n (Ol p)} (hr : IsRep (Gal K) r) (u : IsPotentiallyUnramifiedPure ι K P r) : IsPotentiallyUnramifiedPure ι L P r := by
  obtain ⟨N, kN, fN, un, h⟩ := u
  have fS : FiniteDimensional ℚ (N ⊔ L : Fld) := IntermediateField.finiteDimensional_sup N L
  refine ⟨N ⊔ L, le_sup_right, fS, fun g hg => un g ⟨hg.1, Gal_anti le_sup_left hg.2⟩, fun φ hφ α β ha hb => ?_⟩
  have le' : N ≤ N ⊔ L := le_sup_left
  obtain ⟨ψ, hψ⟩ := WeilDeligneTheory.ex_frob N P
  obtain ⟨f, -, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ le' P
  have h1 := WeilDeligneTheory.frob_dec hψ (WeilDeligneTheory.weilGroup_le_of_le le' (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ))
  rw [WeilDeligneTheory.deg_sub le' hf (WeilDeligneTheory.mem_weilGroup_of_isFrob hφ), WeilDeligneTheory.deg_frob hφ, mul_one, zpow_natCast] at h1
  have u1 : gen r ((ψ ^ f)⁻¹ * φ) = 1 := gen_eq_one (un _ h1)
  have hR : IsHom (Gal N) (gen r) := gen_hom ⟨fun a ha b hb => hr.1 a (Gal_anti kN ha) b (Gal_anti kN hb), hr.2.mono (Gal_anti kN)⟩
  have h2 := hR _ (pow_mem hψ.1 f) _ (WeilDeligneTheory.mem_gal_of_mem_localInertiaGroup h1)
  rw [mul_inv_cancel_left, u1, mul_one, hR.pow hψ.1] at h2
  have e : (gen r φ).val = (gen r ψ).val ^ f := by rw [h2, Units.val_pow_eq_pow_val]
  rw [e] at ha hb
  obtain ⟨a, ra, rfl⟩ := pow_root ha
  obtain ⟨b, rb, rfl⟩ := pow_root hb
  rw [map_pow, map_pow, norm_pow, norm_pow, h ψ hψ a b ra rb]
end PurityRestriction
end DeRhamReciprocity
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
namespace RestrictionToExtension
open IsomorphismInvariance TensorCongruence PurityRestriction
variable {p n : ℕ} [Fact p.Prime]

theorem rep_up {K L : Fld} {r : Rep n (Ol p)} (h : IsRep (Gal K) r) (le : K ≤ L) : IsRep (Gal L) r :=
  ⟨fun a ha b hb => h.1 a (Gal_anti le ha) b (Gal_anti le hb), h.2.mono (Gal_anti le)⟩

theorem unramifiedAlmostEverywhere_of_le {K L : Fld} {r : Rep n (Ol p)} (h : AutomorphyLifting.UnrAe K r) (le : K ≤ L) : AutomorphyLifting.UnrAe L r := by
  obtain ⟨B, hB⟩ := h
  exact ⟨B, fun P hP ho g hg => hB P hP ho g ⟨hg.1, Gal_anti le hg.2⟩⟩

theorem pol_up {K L : Fld} {e : ℤ} {r : Rep n (Ol p)} (h : IsSymmetricallyPolarised K e r) (le : K ≤ L) : IsSymmetricallyPolarised L e r := by
  rw [pol_iff] at h ⊢
  intro c hc
  obtain ⟨J, s, d, hJ⟩ := h c hc
  exact ⟨J, s, d, fun g hg => hJ g (Gal_anti le hg)⟩

theorem spans_up {A A' : Set G} {r : Rep n (Ql p)} (h : ∀ g ∈ A, ∃ x ∈ A', r x = r g) (s : Spans A r) : Spans A' r := by
  unfold Spans at s ⊢
  refine top_unique ?_
  rw [← s]
  refine Submodule.span_mono ?_
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨x, hx, e⟩ := h g hg
  exact ⟨x, hx, by simp only [e]⟩

theorem gen_congr {r : Rep n (Ol p)} {g x : G} (h : r x = r g) : gen r x = gen r g := by simp only [gen, h]

theorem span_up {K L : Fld} {ρ B : Rep n (Ol p)}
    (h : ∀ g ∈ Gal K, ∃ x ∈ Gal L, eps p x = eps p g ∧ ρ x = ρ g ∧ B x = B g) (s : RegularElementsSpan₂ K ρ B) : RegularElementsSpan₂ L ρ B := by
  have key : ∀ g ∈ RegularElements K B, ∃ x ∈ RegularElements L B, ρ x = ρ g ∧ B x = B g := fun g hg => by
    obtain ⟨x, hx, e, e1, e2⟩ := h g hg.1.1
    refine ⟨x, ⟨⟨hx, e.trans hg.1.2⟩, ?_⟩, e1, e2⟩
    rw [gen_congr e2]
    exact hg.2
  exact ⟨spans_up (fun g hg => by
      obtain ⟨x, hx, e1, -⟩ := key g hg
      exact ⟨x, hx, gen_congr e1⟩) s.1,
    spans_up (fun g hg => by
      obtain ⟨x, hx, -, e2⟩ := key g hg
      exact ⟨x, hx, gen_congr e2⟩) s.2⟩

theorem match_up {𝓛 : LocalTheoryOverP} {ι : Ql p ≃+* ℂ} {K L : Fld} [NumberField K] [NumberField L] {e : ℤ} {μ : HodgeTateWeightFamily p}
    {ρ B : Rep n (Ol p)} {π : Cusp K (Fin n)} {π' : Cusp L (Fin n)} (laws : 𝓛.Laws) (hK : Fd K) (hL : Fd L) (le : K ≤ L)
    (M : MatchG 𝓛 K ι e μ ρ B π) (a : Aut L ι e μ B π') (s : ∀ P : Ideal Zb, P.IsMaximal → Sph π P → Sph π' P)
    (sp : RegularElementsSpan₂ L ρ B) : MatchG 𝓛 L ι e μ ρ B π' := by
  have lw := (laws p n ι K ρ B μ hK M.rep M.aut.att.1 M.geo M.geometricCondition M.rel).1 L le hL
  refine ⟨rep_up M.rep le, unramifiedAlmostEverywhere_of_le M.unr le, lw.1, lw.2.1, a, pol_up M.pol le,
    fun h P hP hq => s P hP (M.sph h P hP hq), sp, fun P hP hq => ⟨?_, ?_⟩, lw.2.2⟩
  · obtain ⟨N, X, fN, hN⟩ := (M.mon P hP hq).1
    exact ⟨N, X, fN, fun g hg => hN g ⟨⟨hg.1.1, Gal_anti le hg.1.2⟩, hg.2⟩⟩
  · exact fun m L' A l' f' r' u' => (M.mon P hP hq).2 m L' A (le.trans l') f' r' u'
end RestrictionToExtension
open IsomorphismInvariance TensorCongruence PurityRestriction RestrictionToExtension

theorem tnL_holds : TnL := fun _ _ _ _ _ _ _ _ _ rρ _ rA =>
  ⟨PolarisedDeformation.kf.isRep_tensorRep_of_isRep rρ rA, fun _ _ => isSymmetricallyPolarised_tensor, fun _ => monodromyEq_tensor, unrAe_tn_of_unrAe, fun _ _ _ r0 b0 ab k => congruent_tensor₂ r0 b0 ab k⟩

theorem isomorphismInvariance_holds : IsomorphismInvariance₂ := by
  intro p n _ ι K _ R R' S S' _ hS hS' hR i i' hK
  refine ⟨unramifiedAe_of_iso i, span_of i i', fun _ => mon_of i i', fun _ => isPotentiallyGenericAt_of_iso i', fun _ => pol_of hK i',
    fun _ _ _ a => ⟨a.conjSelfDual₂, attached_of_iso i' hS' a.att, a.reg, a.inf⟩, fun _ _ _ a => ?_,
    fun L _ b _ _ _ le a => ⟨a.uni, a.conjSelfDual₂, attached_of_iso (iso_mono (Gal_anti le) (iso_symm i)) (rep_up hR le) a.att, a.reg, a.inf⟩⟩
  obtain ⟨-, B, hB⟩ := a.att
  exact ⟨B, fun P hP ho => (hB P hP ho).2.1⟩

theorem upL_holds : UpL := by
  intro fr bc j0 j1 st rt p n _ ι K _ e μ B π hn hK
  have fK : FiniteDimensional ℚ K := hK.1.fd
  constructor
  · intro 𝓛 ρ laws M
    have rB : IsRep (Gal K) B := M.aut.att.1
    obtain ⟨Y, av, -, hY⟩ := fr p K Bool (fun _ => n) (fun i => cond i ρ B) K hK
      (by rintro (_ | _); exacts [rB, M.rep]) fK
    refine ⟨Y, av, fun L _ hL le dj => ?_⟩
    have fL : FiniteDimensional ℚ L := hL.1.fd
    have sp : RegularElementsSpan₂ L ρ B := span_up (fun g hg => by
      obtain ⟨x, hx, e1, -, e2⟩ := hY L le fL dj g hg
      exact ⟨x, hx, e1, e2 true, e2 false⟩) M.span
    have rL := rep_up rB le
    have irr : Irr (Gal L) (gen B) := (st p n n L B B B hn fL rL rL rL).2.2.2
      (spans_up (fun g hg => ⟨g, hg.1, rfl⟩) sp.2)
    obtain ⟨π', a, s⟩ := bc p n ι K L e μ B π hn hK hL le M.aut irr
    exact ⟨π', match_up laws hK hL le M a s sp⟩
  · intro T sd L _ hL le
    have rB : IsRep (Gal K) B := sd.aut.att.1
    have fL : FiniteDimensional ℚ L := hL.1.fd
    have jd := j1 j0 p n n K B B fK rB rB sd.big
    obtain ⟨π', a, s⟩ := bc p n ι K L e μ B π hn hK hL le sd.aut (jd.2.1 L le fL)
    obtain ⟨ν', pc, hν⟩ := sd.pcr
    have rel : IsConnectedOverP B B := fun _ _ _ _ _ => Relation.ReflTransGen.refl
    have lw := (rt p n K B B ν' hK rB rB pc pc rel).1 L le hL
    exact ⟨π', a, fun P hP hq => s P hP (sd.sph P hP hq), pol_up sd.pol le, (jd.2.2.2 L le fL).2,
      fun P hP hq => upure_up hP fL rB (sd.pure P hP hq), ν', lw.1, hν⟩
end DeRhamReciprocity

end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace SemisimpleNormalFormStatements

def SSr {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ] (r : Γ →* GL (Fin n) k) : Prop :=
  ∀ V : Submodule k (Fin n → k), (∀ g, ∀ v ∈ V, (r g).val *ᵥ v ∈ V) →
    ∃ V' : Submodule k (Fin n → k), (∀ g, ∀ v ∈ V', (r g).val *ᵥ v ∈ V') ∧ IsCompl V V'

def IsSemisimpleAlgHom {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ} (f : A →ₐ[k] Matrix (Fin n) (Fin n) k) : Prop :=
  ∀ V : Submodule k (Fin n → k), (∀ a, ∀ v ∈ V, f a *ᵥ v ∈ V) →
    ∃ V' : Submodule k (Fin n → k), (∀ a, ∀ v ∈ V', f a *ᵥ v ∈ V') ∧ IsCompl V V'

def lf {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ] (r : Γ →* GL (Fin n) k) :
    MonoidAlgebra k Γ →ₐ[k] Matrix (Fin n) (Fin n) k :=
  MonoidAlgebra.lift k (Matrix (Fin n) (Fin n) k) Γ ((Units.coeHom _).comp r)

def BrauerNesbittCharpolyEqGroupAlgebra : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ) (Γ : Type) [Group Γ] (r r' : Γ →* GL (Fin n) k),
  SSr r → SSr r' → (∀ g, (r g).val.charpoly = (r' g).val.charpoly) →
  ∀ a : MonoidAlgebra k Γ, (lf r a).charpoly = (lf r' a).charpoly

def BrauerNesbittAlgebra : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ) (A : Type) [Ring A] [Algebra k A]
  (f f' : A →ₐ[k] Matrix (Fin n) (Fin n) k), IsSemisimpleAlgHom f → IsSemisimpleAlgHom f' → (∀ a, (f a).charpoly = (f' a).charpoly) →
  ∃ X : GL (Fin n) k, ∀ a, f' a = X.val * f a * X⁻¹.val

def NFa : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ) (Γ : Type) [Group Γ] (θ : Γ →* Γ) (χ : Γ → k)
  (r : Γ →* GL (Fin n) k) (X : GL (Fin n) k), (∀ g, θ (θ g) = g) → X.valᵀ = X.val →
  (∀ g, χ g • ((r g).valᵀ * X.val * (r (θ g)).val) = X.val) → PairingNormalForm r X.val → SSr r

def NFt : Prop := ∀ (k : Type) [Field k] (n : ℕ) (Γ : Type) [Group Γ] (r r' : Γ →* GL (Fin n) k) (Y X : GL (Fin n) k),
  (∀ g, r' g = Y * r g * Y⁻¹) → PairingNormalForm r' X.val → PairingNormalForm r (Y.valᵀ * X.val * Y.val)

def NFb : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ) (Γ : Type) [Group Γ] (θ : Γ →* Γ) (χ : Γ → k)
  (r : Γ →* GL (Fin n) k) (X X' : GL (Fin n) k), (∀ g, θ (θ g) = g) → X.valᵀ = X.val → X'.valᵀ = X'.val →
  (∀ g, χ g • ((r g).valᵀ * X.val * (r (θ g)).val) = X.val) → (∀ g, χ g • ((r g).valᵀ * X'.val * (r (θ g)).val) = X'.val) →
  PairingNormalForm r X.val → PairingNormalForm r X'.val → ∃ Y : GL (Fin n) k, (∀ g, r g = Y * r g * Y⁻¹) ∧ Y.valᵀ * X'.val * Y.val = X.val

theorem monoidAlgebraLift_single₂ {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ] (r : Γ →* GL (Fin n) k) (g : Γ) :
    lf r (MonoidAlgebra.single g 1) = (r g).val := by
  simp [lf, MonoidAlgebra.lift_single]

theorem inv_all {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ] (r : Γ →* GL (Fin n) k)
    (V : Submodule k (Fin n → k)) (h : ∀ g, ∀ v ∈ V, (r g).val *ᵥ v ∈ V) :
    ∀ a, ∀ v ∈ V, lf r a *ᵥ v ∈ V := by
  intro a
  induction a using MonoidAlgebra.induction_linear with
  | zero => intro v _; simp
  | add a b ha hb => intro v hv; rw [map_add, Matrix.add_mulVec]; exact V.add_mem (ha v hv) (hb v hv)
  | single g c =>
    intro v hv
    have e : MonoidAlgebra.single g c = c • MonoidAlgebra.single g (1 : k) := by simp
    rw [e, map_smul, monoidAlgebraLift_single₂, Matrix.smul_mulVec]
    exact V.smul_mem c (h g v hv)

theorem isSemisimpleAlgHom_lift {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ] (r : Γ →* GL (Fin n) k) (hr : SSr r) :
    IsSemisimpleAlgHom (lf r) := by
  intro V hV
  obtain ⟨V', h1, h2⟩ := hr V fun g v hv => by simpa [monoidAlgebraLift_single₂] using hV (MonoidAlgebra.single g 1) v hv
  exact ⟨V', inv_all r V' h1, h2⟩

theorem brauerNesbitt_of_parts (hA : BrauerNesbittCharpolyEqGroupAlgebra) (hB : BrauerNesbittAlgebra) : BNc := by
  intro k _ _ n Γ _ r r' hr hr' hc
  obtain ⟨X, hX⟩ := hB k n (MonoidAlgebra k Γ) (lf r) (lf r') (isSemisimpleAlgHom_lift r hr) (isSemisimpleAlgHom_lift r' hr')
    (hA k n Γ r r' hr hr' hc)
  refine ⟨X, fun g => Units.ext ?_⟩
  have := hX (MonoidAlgebra.single g 1)
  rw [monoidAlgebraLift_single₂, monoidAlgebraLift_single₂] at this
  simpa using this

theorem normalForm_unique_of_parts (ha : NFa) (ht : NFt) (hb : NFb) : NFu := by
  intro hbn k _ _ n Γ _ θ χ r r' X X' hθ hX hX' hi hi' hn hn' hc
  obtain ⟨Y, hY⟩ := hbn k n Γ r r' (ha k n Γ θ χ r X hθ hX hi hn) (ha k n Γ θ χ r' X' hθ hX' hi' hn') hc
  have dY := (Matrix.isUnit_iff_isUnit_det _).1 Y.isUnit
  have dX := (Matrix.isUnit_iff_isUnit_det _).1 X'.isUnit
  have hu : IsUnit (Y.valᵀ * X'.val * Y.val) := (Matrix.isUnit_iff_isUnit_det _).2 (by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; exact (dY.mul dX).mul dY)
  have hcomm : ∀ g, Y.val * (r g).val = (r' g).val * Y.val := fun g => by
    rw [hY g]; simp [mul_assoc]
  have hcommT : ∀ g, (r g).valᵀ * Y.valᵀ = Y.valᵀ * (r' g).valᵀ := fun g => by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hcomm g]
  have h2s : (hu.unit).valᵀ = (hu.unit).val := by
    simp only [IsUnit.unit_spec, Matrix.transpose_mul, Matrix.transpose_transpose, hX', mul_assoc]
  have h2i : ∀ g, χ g • ((r g).valᵀ * (hu.unit).val * (r (θ g)).val) = (hu.unit).val := fun g => by
    simp only [IsUnit.unit_spec]
    have e : (r g).valᵀ * (Y.valᵀ * X'.val * Y.val) * (r (θ g)).val
        = Y.valᵀ * ((r' g).valᵀ * X'.val * (r' (θ g)).val) * Y.val := by
      rw [← mul_assoc, ← mul_assoc, hcommT g, mul_assoc (Y.valᵀ * (r' g).valᵀ * X'.val), hcomm (θ g)]
      simp only [mul_assoc]
    rw [e, ← Matrix.smul_mul, ← Matrix.mul_smul, hi' g]
  obtain ⟨Z, hZ1, hZ2⟩ := hb k n Γ θ χ r X hu.unit hθ hX h2s hi h2i hn
    (by simpa only [IsUnit.unit_spec] using ht k n Γ r r' Y X' hY hn')
  refine ⟨Y * Z, fun g => ?_, ?_⟩
  · calc r' g = Y * r g * Y⁻¹ := hY g
      _ = Y * (Z * r g * Z⁻¹) * Y⁻¹ := by rw [← hZ1 g]
      _ = Y * Z * r g * (Y * Z)⁻¹ := by group
  · rw [← hZ2]
    simp only [IsUnit.unit_spec, Units.val_mul, Matrix.transpose_mul, mul_assoc]

end SemisimpleNormalFormStatements
end DeRhamReciprocity
end
end
section

open scoped Matrix
open Polynomial

noncomputable section
namespace DeRhamReciprocity
namespace NormalFormCharTwoSplit

def SqP : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ), ringChar k ≠ 2 → ∀ C : GL (Fin n) k,
  ∃ p : k[X], aeval C.val p * aeval C.val p = C.val

def NormalFormCharTwo : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ) (Γ : Type) [Group Γ] (θ : Γ →* Γ) (χ : Γ → k)
  (r : Γ →* GL (Fin n) k) (X X' : GL (Fin n) k), ringChar k = 2 → (∀ g, θ (θ g) = g) → X.valᵀ = X.val →
  X'.valᵀ = X'.val → (∀ g, χ g • ((r g).valᵀ * X.val * (r (θ g)).val) = X.val) →
  (∀ g, χ g • ((r g).valᵀ * X'.val * (r (θ g)).val) = X'.val) →
  PairingNormalForm r X.val → PairingNormalForm r X'.val → ∃ Y : GL (Fin n) k, (∀ g, r g = Y * r g * Y⁻¹) ∧ Y.valᵀ * X'.val * Y.val = X.val

variable {k : Type} [Field k] {n : ℕ}

theorem comm_aeval (C M : Matrix (Fin n) (Fin n) k) (h : Commute C M) (p : k[X]) : Commute (aeval C p) M := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_left hq
  | monomial m a => rw [aeval_monomial]; exact (Algebra.commute_algebraMap_left a M).mul_left (h.pow_left m)

theorem adj_pow (C X : Matrix (Fin n) (Fin n) k) (h : Cᵀ * X = X * C) (m : ℕ) : (C ^ m)ᵀ * X = X * C ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Matrix.transpose_mul, mul_assoc, h, ← mul_assoc, ih, mul_assoc, (Commute.self_pow C m).eq]

theorem adj_aeval (C X : Matrix (Fin n) (Fin n) k) (h : Cᵀ * X = X * C) (p : k[X]) :
    (aeval C p)ᵀ * X = X * aeval C p := by
  rw [aeval_eq_sum_range, Matrix.transpose_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, adj_pow C X h]

theorem odd_case [IsAlgClosed k] {Γ : Type} [Group Γ] (θ : Γ →* Γ) (χ : Γ → k) (r : Γ →* GL (Fin n) k)
    (X X' : GL (Fin n) k) (hS : SqP) (h2 : ringChar k ≠ 2) (hθ : ∀ g, θ (θ g) = g) (hX : X.valᵀ = X.val)
    (hX' : X'.valᵀ = X'.val) (hi : ∀ g, χ g • ((r g).valᵀ * X.val * (r (θ g)).val) = X.val)
    (hi' : ∀ g, χ g • ((r g).valᵀ * X'.val * (r (θ g)).val) = X'.val) :
    ∃ Y : GL (Fin n) k, (∀ g, r g = Y * r g * Y⁻¹) ∧ Y.valᵀ * X'.val * Y.val = X.val := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, fun g => by simp, by ext i; exact i.elim0⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hχ : ∀ g, χ g ≠ 0 := fun g h0 => by
    have e := hi g
    rw [h0, zero_smul] at e
    have hu := X.isUnit
    rw [← e] at hu
    exact not_isUnit_zero hu
  have hXi : (X⁻¹.val)ᵀ = X⁻¹.val := by
    calc (X⁻¹.val)ᵀ = (X⁻¹.val)ᵀ * (X.val * X⁻¹.val) := by rw [Units.mul_inv, mul_one]
      _ = ((X⁻¹.val)ᵀ * X.valᵀ) * X⁻¹.val := by rw [hX, mul_assoc]
      _ = X⁻¹.val := by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one, one_mul]
  have hCs : (X⁻¹ * X').valᵀ * X.val = X.val * (X⁻¹ * X').val := by
    simp only [Units.val_mul, Matrix.transpose_mul, hX', hXi, mul_assoc, Units.inv_mul, mul_one,
      Units.mul_inv_cancel_left]
  have hCr : ∀ h, Commute (X⁻¹ * X').val (r h).val := by
    intro h
    rw [← hθ h]
    have hM : ((r (θ h))⁻¹).valᵀ * (r (θ h)).valᵀ = 1 := by
      rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
    have e1 : X.val * (r (θ (θ h))).val = (χ (θ h))⁻¹ • (((r (θ h))⁻¹).valᵀ * X.val) := by
      have e := congrArg (((r (θ h))⁻¹).valᵀ * ·) (hi (θ h))
      simp only [Matrix.mul_smul, ← mul_assoc, hM, one_mul] at e
      rw [← e, smul_smul, inv_mul_cancel₀ (hχ _), one_smul]
    have e2 : X'.val * (r (θ (θ h))).val = (χ (θ h))⁻¹ • (((r (θ h))⁻¹).valᵀ * X'.val) := by
      have e := congrArg (((r (θ h))⁻¹).valᵀ * ·) (hi' (θ h))
      simp only [Matrix.mul_smul, ← mul_assoc, hM, one_mul] at e
      rw [← e, smul_smul, inv_mul_cancel₀ (hχ _), one_smul]
    have key : X.val * ((r (θ (θ h))).val * (X⁻¹.val * X'.val)) = X'.val * (r (θ (θ h))).val := by
      calc X.val * ((r (θ (θ h))).val * (X⁻¹.val * X'.val))
          = (X.val * (r (θ (θ h))).val) * (X⁻¹.val * X'.val) := by simp only [mul_assoc]
        _ = (χ (θ h))⁻¹ • (((r (θ h))⁻¹).valᵀ * X'.val) := by
          rw [e1, Matrix.smul_mul]; simp only [mul_assoc, Units.mul_inv_cancel_left]
        _ = X'.val * (r (θ (θ h))).val := e2.symm
    show (X⁻¹ * X').val * (r (θ (θ h))).val = (r (θ (θ h))).val * (X⁻¹ * X').val
    rw [Units.val_mul, mul_assoc, ← key, Units.inv_mul_cancel_left]
  obtain ⟨p, hp⟩ := hS k n h2 (X⁻¹ * X')
  have hWr : ∀ g, aeval (X⁻¹ * X').val p * (r g).val = (r g).val * aeval (X⁻¹ * X').val p :=
    fun g => (comm_aeval _ _ (hCr g) p).eq
  have hWX := adj_aeval _ _ hCs p
  have hWu : IsUnit (aeval (X⁻¹ * X').val p) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have e := (Matrix.isUnit_iff_isUnit_det _).1 (X⁻¹ * X').isUnit
    rw [← hp, Matrix.det_mul] at e
    exact isUnit_of_mul_isUnit_left e
  have hX'W : X'.val = (aeval (X⁻¹ * X').val p)ᵀ * X.val * aeval (X⁻¹ * X').val p := by
    rw [hWX, mul_assoc, hp, Units.val_mul, Units.mul_inv_cancel_left]
  refine ⟨hWu.unit⁻¹, fun g => Units.ext ?_, ?_⟩
  · have hu : (hWu.unit : Matrix (Fin n) (Fin n) k) * (r g).val = (r g).val * hWu.unit := by
      rw [IsUnit.unit_spec]; exact hWr g
    simp only [inv_inv, Units.val_mul]
    rw [mul_assoc, ← hu, Units.inv_mul_cancel_left]
  · have hWV : aeval (X⁻¹ * X').val p * (hWu.unit⁻¹).val = 1 := hWu.mul_val_inv
    rw [hX'W]
    calc (hWu.unit⁻¹).valᵀ * ((aeval (X⁻¹ * X').val p)ᵀ * X.val * aeval (X⁻¹ * X').val p) * (hWu.unit⁻¹).val
        = (aeval (X⁻¹ * X').val p * (hWu.unit⁻¹).val)ᵀ * X.val *
          (aeval (X⁻¹ * X').val p * (hWu.unit⁻¹).val) := by
          rw [Matrix.transpose_mul]; simp only [mul_assoc]
      _ = X.val := by rw [hWV]; simp

theorem nFb_of_normalFormCharTwo (hS : SqP) (hT : NormalFormCharTwo) : SemisimpleNormalFormStatements.NFb := by
  intro k _ _ n Γ _ θ χ r X X' hθ hX hX' hi hi' hn hn'
  by_cases h2 : ringChar k = 2
  · exact hT k n Γ θ χ r X X' h2 hθ hX hX' hi hi' hn hn'
  · exact odd_case θ χ r X X' hS h2 hθ hX hX' hi hi'

theorem sq_step [IsAlgClosed k] (h2 : (2 : k) ≠ 0) (a : k) (ha : a ≠ 0) (g p h : k[X]) (hh : p ^ 2 - X = g * h) :
    ∃ c : k, g.eval a * c ^ 2 + 2 * p.eval a * c + h.eval a = 0 := by
  by_cases hg : g.eval a = 0
  · have e := congrArg (eval a) hh
    simp only [eval_sub, eval_pow, eval_X, eval_mul, hg, zero_mul] at e
    have hp0 : p.eval a ≠ 0 := fun h0 => ha (by rw [h0] at e; simpa using e.symm)
    refine ⟨-h.eval a / (2 * p.eval a), ?_⟩
    rw [hg]; field_simp; ring
  · obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (C (g.eval a) * X ^ 2 + C (2 * p.eval a) * X + C (h.eval a))
      (by rw [degree_quadratic hg]; norm_num)
    refine ⟨c, ?_⟩
    simpa only [IsRoot.def, eval_add, eval_mul, eval_C, eval_pow, eval_X] using hc

theorem exists_prod_X_sub_C_dvd_sq_sub_X [IsAlgClosed k] (h2 : (2 : k) ≠ 0) (s : Multiset k) (hs : ∀ a ∈ s, a ≠ 0) :
    ∃ p : k[X], (s.map fun a => X - C a).prod ∣ p ^ 2 - X := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a s ih =>
    obtain ⟨p, h, hh⟩ := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    obtain ⟨c, hc⟩ := sq_step h2 a ha _ p h hh
    set g := (s.map fun a => X - C a).prod
    refine ⟨p + C c * g, ?_⟩
    have e : (p + C c * g) ^ 2 - X = (h + C (2 * c) * p + C (c ^ 2) * g) * g := by
      rw [C_mul, C_pow, C_ofNat]; linear_combination hh
    have hd : X - C a ∣ h + C (2 * c) * p + C (c ^ 2) * g := by
      rw [dvd_iff_isRoot]
      simp only [IsRoot.def, eval_add, eval_mul, eval_C]
      linear_combination hc
    rw [Multiset.map_cons, Multiset.prod_cons, e]
    exact mul_dvd_mul_right hd g

theorem sqp : SqP := by
  intro k _ _ n h2 C
  have h2' : (2 : k) ≠ 0 := Ring.two_ne_zero h2
  have hmon := Matrix.charpoly_monic C.val
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon IsAlgClosed.card_roots_eq_natDegree
  have hs : ∀ a ∈ C.val.charpoly.roots, a ≠ 0 := by
    intro a ha h0
    rw [h0, mem_roots hmon.ne_zero, IsRoot.def, ← coeff_zero_eq_eval_zero] at ha
    have hd := Matrix.det_eq_sign_charpoly_coeff C.val
    rw [ha, mul_zero] at hd
    have hu := (Matrix.isUnit_iff_isUnit_det _).1 C.isUnit
    rw [hd] at hu
    exact not_isUnit_zero hu
  obtain ⟨p, hp⟩ := exists_prod_X_sub_C_dvd_sq_sub_X h2' _ hs
  rw [hprod] at hp
  obtain ⟨q, hq⟩ := hp
  refine ⟨p, ?_⟩
  have e := congrArg (aeval C.val) hq
  rw [map_mul, Matrix.aeval_self_charpoly, zero_mul, map_sub, map_pow, aeval_X, sub_eq_zero, sq] at e
  exact e

end NormalFormCharTwoSplit
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace InvariantFormCancellation

def Inv {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ] (r : Γ →* GL (Fin n) k)
    (S : Submodule k (Fin n → k)) : Prop := ∀ g, ∀ v ∈ S, (r g).val *ᵥ v ∈ S

def Ort {k : Type} [Field k] {n : ℕ} (X : Matrix (Fin n) (Fin n) k) (A B : Submodule k (Fin n → k)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, x ⬝ᵥ X *ᵥ y = 0

def NonDeg {k : Type} [Field k] {n : ℕ} (X : Matrix (Fin n) (Fin n) k) (S : Submodule k (Fin n → k)) : Prop :=
  ∀ x ∈ S, (∀ y ∈ S, x ⬝ᵥ X *ᵥ y = 0) → x = 0

def HasNoStableIsotropicSubspace {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ] (r : Γ →* GL (Fin n) k)
    (X : Matrix (Fin n) (Fin n) k) (S : Submodule k (Fin n → k)) : Prop :=
  ∀ V ≤ S, Inv r V → Ort X V V → V = ⊥

def HasNormalFormOn {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ] (r : Γ →* GL (Fin n) k)
    (X : Matrix (Fin n) (Fin n) k) (S : Submodule k (Fin n → k)) : Prop :=
  NonDeg X S ∧ ∃ U U' Z : Submodule k (Fin n → k), U ≤ S ∧ U' ≤ S ∧ Z ≤ S ∧ Inv r U ∧ Inv r U' ∧ Inv r Z ∧
    U ⊔ U' ⊔ Z = S ∧ Ort X U (U ⊔ Z) ∧ Ort X U' (U' ⊔ Z) ∧ HasNoStableIsotropicSubspace r X Z

def IsoOn {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ] (r : Γ →* GL (Fin n) k)
    (S S' : Submodule k (Fin n → k)) (φ : (Fin n → k) →ₗ[k] (Fin n → k)) : Prop :=
  S.map φ = S' ∧ (∀ v ∈ S, φ v = 0 → v = 0) ∧ ∀ g, ∀ v ∈ S, φ ((r g).val *ᵥ v) = (r g).val *ᵥ φ v

def IsomOn {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ] (r : Γ →* GL (Fin n) k)
    (X X' : Matrix (Fin n) (Fin n) k) (S S' : Submodule k (Fin n → k)) (φ : (Fin n → k) →ₗ[k] (Fin n → k)) : Prop :=
  IsoOn r S S' φ ∧ ∀ x ∈ S, ∀ y ∈ S, φ x ⬝ᵥ X' *ᵥ φ y = x ⬝ᵥ X *ᵥ y

def Ctx {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ] (θ : Γ →* Γ) (χ : Γ → k) (r : Γ →* GL (Fin n) k)
    (X X' : GL (Fin n) k) : Prop :=
  (∀ g, θ (θ g) = g) ∧ X.valᵀ = X.val ∧ X'.valᵀ = X'.val ∧
  (∀ g, χ g • ((r g).valᵀ * X.val * (r (θ g)).val) = X.val) ∧
  (∀ g, χ g • ((r g).valᵀ * X'.val * (r (θ g)).val) = X'.val) ∧ SemisimpleNormalFormStatements.SSr r

def Base : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ) (Γ : Type) [Group Γ] (θ : Γ →* Γ) (χ : Γ → k)
  (r : Γ →* GL (Fin n) k) (X X' : GL (Fin n) k) (S S' : Submodule k (Fin n → k)) (φ : (Fin n → k) →ₗ[k] (Fin n → k)),
  ringChar k = 2 → Ctx θ χ r X X' → Inv r S → Inv r S' → HasNormalFormOn r X.val S → HasNormalFormOn r X'.val S' → HasNoStableIsotropicSubspace r X.val S →
  IsoOn r S S' φ → ∃ ψ, IsomOn r X.val X'.val S S' ψ

def Step : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ) (Γ : Type) [Group Γ] (θ : Γ →* Γ) (χ : Γ → k)
  (r : Γ →* GL (Fin n) k) (X X' : GL (Fin n) k) (S S' : Submodule k (Fin n → k)) (φ : (Fin n → k) →ₗ[k] (Fin n → k)),
  ringChar k = 2 → Ctx θ χ r X X' → Inv r S → Inv r S' → HasNormalFormOn r X.val S → HasNormalFormOn r X'.val S' → ¬ HasNoStableIsotropicSubspace r X.val S →
  IsoOn r S S' φ → ∃ (H H' S₁ S₁' : Submodule k (Fin n → k)) (φ₁ ψ : (Fin n → k) →ₗ[k] (Fin n → k)),
    Inv r H ∧ Inv r H' ∧ Inv r S₁ ∧ Inv r S₁' ∧ H ⊓ S₁ = ⊥ ∧ H ⊔ S₁ = S ∧ H' ⊓ S₁' = ⊥ ∧ H' ⊔ S₁' = S' ∧
    Ort X.val H S₁ ∧ Ort X'.val H' S₁' ∧ Module.finrank k S₁ < Module.finrank k S ∧
    HasNormalFormOn r X.val S₁ ∧ HasNormalFormOn r X'.val S₁' ∧ IsoOn r S₁ S₁' φ₁ ∧ IsomOn r X.val X'.val H H' ψ

def Glue : Prop := ∀ (k : Type) [Field k] (n : ℕ) (Γ : Type) [Group Γ] (r : Γ →* GL (Fin n) k)
  (X X' : Matrix (Fin n) (Fin n) k) (H H' S₁ S₁' : Submodule k (Fin n → k)) (φ₁ ψ : (Fin n → k) →ₗ[k] (Fin n → k)),
  Xᵀ = X → X'ᵀ = X' → Inv r H → Inv r S₁ → H ⊓ S₁ = ⊥ → H' ⊓ S₁' = ⊥ → Ort X H S₁ → Ort X' H' S₁' →
  IsomOn r X X' H H' ψ → IsomOn r X X' S₁ S₁' φ₁ → ∃ φ, IsomOn r X X' (H ⊔ S₁) (H' ⊔ S₁') φ

end InvariantFormCancellation
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace InvariantFormCancellation
namespace NormalFormInduction

theorem ind (hB : Base) (hS : Step) (hG : Glue) {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} {Γ : Type} [Group Γ]
    {θ : Γ →* Γ} {χ : Γ → k} {r : Γ →* GL (Fin n) k} {X X' : GL (Fin n) k} (h2 : ringChar k = 2)
    (hc : Ctx θ χ r X X') : ∀ d : ℕ, ∀ (S S' : Submodule k (Fin n → k)) (φ : (Fin n → k) →ₗ[k] (Fin n → k)),
    Module.finrank k S = d → Inv r S → Inv r S' → HasNormalFormOn r X.val S → HasNormalFormOn r X'.val S' → IsoOn r S S' φ →
    ∃ ψ, IsomOn r X.val X'.val S S' ψ := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro S S' φ hd hS1 hS2 hn hn' hφ
    by_cases ha : HasNoStableIsotropicSubspace r X.val S
    · exact hB k n Γ θ χ r X X' S S' φ h2 hc hS1 hS2 hn hn' ha hφ
    obtain ⟨H, H', S₁, S₁', φ₁, ψ, i0, _, i1, i2, b1, s1, b2, s2, o1, o2, hlt, n1, n2, hφ₁, hψ⟩ :=
      hS k n Γ θ χ r X X' S S' φ h2 hc hS1 hS2 hn hn' ha hφ
    obtain ⟨ψ₁, hψ₁⟩ := ih _ (hd ▸ hlt) S₁ S₁' φ₁ rfl i1 i2 n1 n2 hφ₁
    obtain ⟨φ', h⟩ := hG k n Γ r X.val X'.val H H' S₁ S₁' ψ₁ ψ hc.2.1 hc.2.2.1 i0 i1 b1 b2 o1 o2 hψ hψ₁
    rw [s1, s2] at h
    exact ⟨φ', h⟩

theorem dot_conj {k : Type} [Field k] {n : ℕ} (A B : Matrix (Fin n) (Fin n) k) (x y : Fin n → k) :
    x ⬝ᵥ (Aᵀ * B * A) *ᵥ y = (A *ᵥ x) ⬝ᵥ B *ᵥ (A *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem nonDeg_top {k : Type} [Field k] {n : ℕ} (X : GL (Fin n) k) : NonDeg X.val ⊤ := by
  intro x _ h
  have h1 : x ᵥ* X.val = 0 := by
    funext j
    have := h (Pi.single j 1) Submodule.mem_top
    rw [Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at this
    simpa using this
  have : x ᵥ* X.val ᵥ* X⁻¹.val = x := by
    rw [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one]
  rw [← this, h1, Matrix.zero_vecMul]

theorem hasNormalFormOn_top {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ] (r : Γ →* GL (Fin n) k) (X : GL (Fin n) k)
    (h : PairingNormalForm r X.val) : HasNormalFormOn r X.val ⊤ := by
  obtain ⟨U, U', Z, hi, hs, hU, hU', _, hZ⟩ := h
  refine ⟨nonDeg_top X, U, U', Z, le_top, le_top, le_top, hi U (by simp), hi U' (by simp), hi Z (by simp),
    hs, hU, hU', fun V hV hVi hVo => hZ V hV hVi hVo⟩

theorem normalFormCharTwo_of_parts (hB : Base) (hS : Step) (hG : Glue) (hNFa : SemisimpleNormalFormStatements.NFa) : NormalFormCharTwoSplit.NormalFormCharTwo := by
  intro k _ _ n Γ _ θ χ r X X' h2 hθ hX hX' hi hi' hn hn'
  have hc : Ctx θ χ r X X' := ⟨hθ, hX, hX', hi, hi', hNFa k n Γ θ χ r X hθ hX hi hn⟩
  obtain ⟨ψ, ⟨_, hinj, heq⟩, hiso⟩ := ind hB hS hG h2 hc _ ⊤ ⊤ LinearMap.id rfl
    (fun _ _ _ => Submodule.mem_top) (fun _ _ _ => Submodule.mem_top) (hasNormalFormOn_top r X hn) (hasNormalFormOn_top r X' hn')
    ⟨by simp, fun _ _ h => h, fun _ _ _ => rfl⟩
  have hYv : ∀ v, LinearMap.toMatrix' ψ *ᵥ v = ψ v := fun v => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  have hdet : IsUnit (LinearMap.toMatrix' ψ).det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hv0⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 h0
    exact hv (hinj v Submodule.mem_top (by rw [← hYv]; exact hv0))
  have hu : IsUnit (LinearMap.toMatrix' ψ) := (Matrix.isUnit_iff_isUnit_det _).2 hdet
  refine ⟨hu.unit, fun g => ?_, ?_⟩
  · have hcomm : LinearMap.toMatrix' ψ * (r g).val = (r g).val * LinearMap.toMatrix' ψ := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, hYv]
      exact heq g v Submodule.mem_top
    rw [eq_mul_inv_iff_mul_eq]
    apply Units.ext
    simp only [Units.val_mul, IsUnit.unit_spec]
    exact hcomm.symm
  · ext i j
    have := hiso (Pi.single i 1) Submodule.mem_top (Pi.single j 1) Submodule.mem_top
    rw [← hYv, ← hYv, ← dot_conj] at this
    simpa [Matrix.mulVec_single_one, single_dotProduct] using this

end NormalFormInduction
end InvariantFormCancellation
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace InvariantFormCancellation
namespace NormalFormGluing

variable {k : Type} [Field k] {n : ℕ}

theorem proj_ex (A B : Submodule k (Fin n → k)) (h : A ⊓ B = ⊥) :
    ∃ p : (Fin n → k) →ₗ[k] (Fin n → k), (∀ a ∈ A, p a = a) ∧ ∀ b ∈ B, p b = 0 := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (A ⊔ B)
  have hc : IsCompl A (B ⊔ C) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxA hx
      obtain ⟨b, hb, c, hc', rfl⟩ := Submodule.mem_sup.1 hx
      have hcAB : c ∈ A ⊔ B := by
        have : c = (b + c) - b := by abel
        rw [this]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left hxA) (Submodule.mem_sup_right hb)
      have hc0 : c = 0 := (Submodule.disjoint_def.1 hC.1) c hcAB hc'
      subst hc0
      rw [add_zero] at hxA ⊢
      have : b ∈ A ⊓ B := ⟨hxA, hb⟩
      rw [h] at this
      simpa using this
    · rw [codisjoint_iff, ← sup_assoc, hC.sup_eq_top]
  refine ⟨A.subtype ∘ₗ Submodule.projectionOnto A (B ⊔ C) hc, fun a ha => ?_, fun b hb => ?_⟩
  · have := Submodule.projectionOnto_apply_left hc ⟨a, ha⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype]
    rw [this]
  · have := Submodule.projectionOnto_apply_right hc ⟨b, Submodule.mem_sup_left hb⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype]
    rw [this]; rfl

theorem symm_form (X : Matrix (Fin n) (Fin n) k) (hX : Xᵀ = X) (x y : Fin n → k) :
    x ⬝ᵥ X *ᵥ y = y ⬝ᵥ X *ᵥ x := by
  have e : x ᵥ* X = X *ᵥ x := by
    conv_lhs => rw [← hX]
    exact Matrix.vecMul_transpose X x
  rw [Matrix.dotProduct_mulVec, e, dotProduct_comm]

theorem map_eq (A : Submodule k (Fin n → k)) (f g : (Fin n → k) →ₗ[k] (Fin n → k)) (h : ∀ a ∈ A, f a = g a) :
    A.map f = A.map g := by
  ext y
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (h x hx).symm⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, h x hx⟩

theorem glue_holds : Glue := by
  intro k _ n Γ _ r X X' H H' S₁ S₁' φ₁ ψ hX hX' iH iS b1 b2 o1 o2 hψ hφ₁
  obtain ⟨⟨hmH, injH, eqH⟩, isH⟩ := hψ
  obtain ⟨⟨hmS, injS, eqS⟩, isS⟩ := hφ₁
  obtain ⟨p, pA, pB⟩ := proj_ex H S₁ b1
  obtain ⟨q, qA, qB⟩ := proj_ex S₁ H (by rw [inf_comm]; exact b1)
  have eH : ∀ h ∈ H, (ψ ∘ₗ p + φ₁ ∘ₗ q) h = ψ h := fun h hh => by simp [pA h hh, qB h hh]
  have eS : ∀ s ∈ S₁, (ψ ∘ₗ p + φ₁ ∘ₗ q) s = φ₁ s := fun s hs => by simp [pB s hs, qA s hs]
  have ψH : ∀ h ∈ H, ψ h ∈ H' := fun h hh => hmH ▸ Submodule.mem_map_of_mem hh
  have φS : ∀ s ∈ S₁, φ₁ s ∈ S₁' := fun s hs => hmS ▸ Submodule.mem_map_of_mem hs
  refine ⟨ψ ∘ₗ p + φ₁ ∘ₗ q, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Submodule.map_sup, map_eq H _ ψ eH, map_eq S₁ _ φ₁ eS, hmH, hmS]
  · intro v hv h0
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add, eH a ha, eS b hb] at h0
    have h1 : ψ a ∈ H' ⊓ S₁' := ⟨ψH a ha, by
      rw [eq_neg_of_add_eq_zero_left h0]; exact S₁'.neg_mem (φS b hb)⟩
    rw [b2, Submodule.mem_bot] at h1
    rw [h1, zero_add] at h0
    rw [injH a ha h1, injS b hb h0, add_zero]
  · intro g v hv
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [Matrix.mulVec_add, map_add, map_add, eH _ (iH g a ha), eS _ (iS g b hb), eH a ha, eS b hb,
      eqH g a ha, eqS g b hb, Matrix.mulVec_add]
  · intro x hx y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 hy
    rw [map_add, map_add, eH a ha, eS b hb, eH c hc, eS d hd]
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
    rw [o2 _ (ψH a ha) _ (φS d hd), symm_form X' hX' (φ₁ b) (ψ c), o2 _ (ψH c hc) _ (φS b hb),
      o1 a ha d hd, symm_form X hX b c, o1 c hc b hb, isH a ha c hc, isS b hb d hd]

end NormalFormGluing
end InvariantFormCancellation
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace InvariantFormCancellation

def IsNormalFormDecomposition {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ] (r : Γ →* GL (Fin n) k)
    (X : Matrix (Fin n) (Fin n) k) (S U U' Z : Submodule k (Fin n → k)) : Prop :=
  NonDeg X S ∧ U ≤ S ∧ U' ≤ S ∧ Z ≤ S ∧ Inv r U ∧ Inv r U' ∧ Inv r Z ∧
    U ⊔ U' ⊔ Z = S ∧ Ort X U (U ⊔ Z) ∧ Ort X U' (U' ⊔ Z) ∧ HasNoStableIsotropicSubspace r X Z

def IsSimpleInvariantSubmodule {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ] (r : Γ →* GL (Fin n) k)
    (W : Submodule k (Fin n → k)) : Prop :=
  W ≠ ⊥ ∧ Inv r W ∧ ∀ V ≤ W, Inv r V → V = ⊥ ∨ V = W

def Pair {k : Type} [Field k] {n : ℕ} (X : Matrix (Fin n) (Fin n) k) (W W₁ : Submodule k (Fin n → k)) : Prop :=
  Ort X W W ∧ Ort X W₁ W₁ ∧ W ⊓ W₁ = ⊥ ∧ NonDeg X (W ⊔ W₁)

def SimpleSummandSplitsWithPartner : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ) (Γ : Type) [Group Γ] (θ : Γ →* Γ) (χ : Γ → k)
  (r : Γ →* GL (Fin n) k) (X X' : GL (Fin n) k) (S U U' Z W : Submodule k (Fin n → k)),
  ringChar k = 2 → Ctx θ χ r X X' → IsNormalFormDecomposition r X.val S U U' Z → IsSimpleInvariantSubmodule r W → W ≤ U →
  ∃ W₁ S₁ : Submodule k (Fin n → k), W₁ ≤ U' ∧ Inv r W₁ ∧ Pair X.val W W₁ ∧ Inv r S₁ ∧
    (W ⊔ W₁) ⊓ S₁ = ⊥ ∧ (W ⊔ W₁) ⊔ S₁ = S ∧ Ort X.val (W ⊔ W₁) S₁ ∧ HasNormalFormOn r X.val S₁

def SimpleSubmoduleOccursIsotropic : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ) (Γ : Type) [Group Γ] (θ : Γ →* Γ) (χ : Γ → k)
  (r : Γ →* GL (Fin n) k) (X X' : GL (Fin n) k) (S U U' Z S' V V' T W W₁ : Submodule k (Fin n → k))
  (φ : (Fin n → k) →ₗ[k] (Fin n → k)),
  ringChar k = 2 → Ctx θ χ r X X' → IsNormalFormDecomposition r X.val S U U' Z → IsNormalFormDecomposition r X'.val S' V V' T → IsoOn r S S' φ →
  IsSimpleInvariantSubmodule r W → W ≤ U → W₁ ≤ U' → Inv r W₁ → Pair X.val W W₁ →
  ∃ (W₂ : Submodule k (Fin n → k)) (ψ : (Fin n → k) →ₗ[k] (Fin n → k)), IsSimpleInvariantSubmodule r W₂ ∧ (W₂ ≤ V ∨ W₂ ≤ V') ∧
    (IsoOn r W W₂ ψ ∨ IsoOn r W₁ W₂ ψ)

def HyperbolicSpacesIsometric : Prop := ∀ (k : Type) [Field k] (n : ℕ) (Γ : Type) [Group Γ] (θ : Γ →* Γ) (χ : Γ → k)
  (r : Γ →* GL (Fin n) k) (X X' : GL (Fin n) k) (W W₁ W₂ W₂₁ : Submodule k (Fin n → k))
  (ψ : (Fin n → k) →ₗ[k] (Fin n → k)),
  Ctx θ χ r X X' → Inv r W → Inv r W₁ → Inv r W₂ → Inv r W₂₁ → Pair X.val W W₁ → Pair X'.val W₂ W₂₁ →
  IsoOn r W W₂ ψ → ∃ ψ', IsomOn r X.val X'.val (W ⊔ W₁) (W₂ ⊔ W₂₁) ψ'

def SemisimpleCancellation₂ : Prop := ∀ (k : Type) [Field k] (n : ℕ) (Γ : Type) [Group Γ] (r : Γ →* GL (Fin n) k)
  (S S' H H' S₁ S₁' : Submodule k (Fin n → k)) (φ ψ : (Fin n → k) →ₗ[k] (Fin n → k)),
  SemisimpleNormalFormStatements.SSr r → Inv r H → Inv r H' → Inv r S₁ → Inv r S₁' → H ⊓ S₁ = ⊥ → H ⊔ S₁ = S → H' ⊓ S₁' = ⊥ →
  H' ⊔ S₁' = S' → IsoOn r H H' ψ → IsoOn r S S' φ → ∃ φ₁, IsoOn r S₁ S₁' φ₁

end InvariantFormCancellation
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace InvariantFormCancellation
namespace NormalFormDecompositionStep

variable {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ]

theorem exists_decomposition_of_hasNormalFormOn {r : Γ →* GL (Fin n) k} {X : Matrix (Fin n) (Fin n) k} {S : Submodule k (Fin n → k)}
    (h : HasNormalFormOn r X S) : ∃ U U' Z, IsNormalFormDecomposition r X S U U' Z := by
  obtain ⟨nd, U, U', Z, a, b, c, d, e, f, g, i, j, l⟩ := h
  exact ⟨U, U', Z, nd, a, b, c, d, e, f, g, i, j, l⟩

theorem isNormalFormDecomposition_swap {r : Γ →* GL (Fin n) k} {X : Matrix (Fin n) (Fin n) k} {S U U' Z : Submodule k (Fin n → k)}
    (h : IsNormalFormDecomposition r X S U U' Z) : IsNormalFormDecomposition r X S U' U Z := by
  obtain ⟨nd, a, b, c, d, e, f, g, i, j, l⟩ := h
  exact ⟨nd, b, a, c, e, d, f, by rw [sup_comm U' U]; exact g, j, i, l⟩

theorem ctx_symm {θ : Γ →* Γ} {χ : Γ → k} {r : Γ →* GL (Fin n) k} {X X' : GL (Fin n) k}
    (h : Ctx θ χ r X X') : Ctx θ χ r X' X := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  exact ⟨a, c, b, e, d, f⟩

theorem pair_swap {X : Matrix (Fin n) (Fin n) k} {W W₁ : Submodule k (Fin n → k)} (h : Pair X W W₁) :
    Pair X W₁ W := by
  obtain ⟨a, b, c, d⟩ := h
  exact ⟨b, a, by rw [inf_comm]; exact c, by rw [sup_comm]; exact d⟩

theorem inv_sup {r : Γ →* GL (Fin n) k} {A B : Submodule k (Fin n → k)} (hA : Inv r A) (hB : Inv r B) :
    Inv r (A ⊔ B) := by
  intro g v hv
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  rw [Matrix.mulVec_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (hA g a ha)) (Submodule.mem_sup_right (hB g b hb))

theorem exists_simple (r : Γ →* GL (Fin n) k) : ∀ d : ℕ, ∀ U : Submodule k (Fin n → k),
    Module.finrank k U = d → Inv r U → U ≠ ⊥ → ∃ W ≤ U, IsSimpleInvariantSubmodule r W := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro U hd hU h0
    by_cases hs : ∀ V ≤ U, Inv r V → V = ⊥ ∨ V = U
    · exact ⟨U, le_rfl, h0, hU, hs⟩
    · push_neg at hs
      obtain ⟨V, hV, hVi, h1, h2⟩ := hs
      have hlt : V < U := lt_of_le_of_ne hV h2
      obtain ⟨W, hW, hs⟩ := ih _ (hd ▸ Submodule.finrank_lt_finrank_of_lt hlt) V rfl hVi h1
      exact ⟨W, hW.trans hV, hs⟩

theorem step_core (hSp : SimpleSummandSplitsWithPartner) (hOc : SimpleSubmoduleOccursIsotropic) (hHy : HyperbolicSpacesIsometric) (hCa : SemisimpleCancellation₂) [IsAlgClosed k] {θ : Γ →* Γ} {χ : Γ → k}
    {r : Γ →* GL (Fin n) k} {X X' : GL (Fin n) k} {S S' U U' Z V V' T : Submodule k (Fin n → k)}
    {φ : (Fin n → k) →ₗ[k] (Fin n → k)} (h2 : ringChar k = 2) (hc : Ctx θ χ r X X')
    (hd : IsNormalFormDecomposition r X.val S U U' Z) (hd' : IsNormalFormDecomposition r X'.val S' V V' T) (hφ : IsoOn r S S' φ) (hU : U ≠ ⊥) :
    ∃ (H H' S₁ S₁' : Submodule k (Fin n → k)) (φ₁ ψ : (Fin n → k) →ₗ[k] (Fin n → k)),
    Inv r H ∧ Inv r H' ∧ Inv r S₁ ∧ Inv r S₁' ∧ H ⊓ S₁ = ⊥ ∧ H ⊔ S₁ = S ∧ H' ⊓ S₁' = ⊥ ∧ H' ⊔ S₁' = S' ∧
    Ort X.val H S₁ ∧ Ort X'.val H' S₁' ∧ Module.finrank k S₁ < Module.finrank k S ∧
    HasNormalFormOn r X.val S₁ ∧ HasNormalFormOn r X'.val S₁' ∧ IsoOn r S₁ S₁' φ₁ ∧ IsomOn r X.val X'.val H H' ψ := by
  obtain ⟨W, hWU, hW⟩ := exists_simple r _ U rfl hd.2.2.2.2.1 hU
  obtain ⟨W₁, S₁, hW₁U', iW₁, hp, iS₁, b1, s1, o1, n1⟩ :=
    hSp k n Γ θ χ r X X' S U U' Z W h2 hc hd hW hWU
  obtain ⟨W₂, ψ₀, hW₂, hloc, hiso⟩ :=
    hOc k n Γ θ χ r X X' S U U' Z S' V V' T W W₁ φ h2 hc hd hd' hφ hW hWU hW₁U' iW₁ hp
  have hsp : ∃ W₂₁ S₁' : Submodule k (Fin n → k), Inv r W₂₁ ∧ Pair X'.val W₂ W₂₁ ∧ Inv r S₁' ∧
      (W₂ ⊔ W₂₁) ⊓ S₁' = ⊥ ∧ (W₂ ⊔ W₂₁) ⊔ S₁' = S' ∧ Ort X'.val (W₂ ⊔ W₂₁) S₁' ∧ HasNormalFormOn r X'.val S₁' := by
    rcases hloc with h | h
    · obtain ⟨W₂₁, S₁', _, a, b, c, d, e, f, g⟩ :=
        hSp k n Γ θ χ r X' X S' V V' T W₂ h2 (ctx_symm hc) hd' hW₂ h
      exact ⟨W₂₁, S₁', a, b, c, d, e, f, g⟩
    · obtain ⟨W₂₁, S₁', _, a, b, c, d, e, f, g⟩ :=
        hSp k n Γ θ χ r X' X S' V' V T W₂ h2 (ctx_symm hc) (isNormalFormDecomposition_swap hd') hW₂ h
      exact ⟨W₂₁, S₁', a, b, c, d, e, f, g⟩
  obtain ⟨W₂₁, S₁', iW₂₁, hp2, iS₁', b2, s2, o2, n2⟩ := hsp
  have hH : ∃ ψ', IsomOn r X.val X'.val (W ⊔ W₁) (W₂ ⊔ W₂₁) ψ' := by
    rcases hiso with h | h
    · exact hHy k n Γ θ χ r X X' W W₁ W₂ W₂₁ ψ₀ hc hW.2.1 iW₁ hW₂.2.1 iW₂₁ hp hp2 h
    · rw [sup_comm W W₁]
      exact hHy k n Γ θ χ r X X' W₁ W W₂ W₂₁ ψ₀ hc iW₁ hW.2.1 hW₂.2.1 iW₂₁ (pair_swap hp) hp2 h
  obtain ⟨ψ, hψ⟩ := hH
  have iH : Inv r (W ⊔ W₁) := inv_sup hW.2.1 iW₁
  have iH2 : Inv r (W₂ ⊔ W₂₁) := inv_sup hW₂.2.1 iW₂₁
  obtain ⟨φ₁, hφ₁⟩ := hCa k n Γ r S S' (W ⊔ W₁) (W₂ ⊔ W₂₁) S₁ S₁' φ ψ hc.2.2.2.2.2 iH iH2 iS₁ iS₁'
    b1 s1 b2 s2 hψ.1 hφ
  refine ⟨W ⊔ W₁, W₂ ⊔ W₂₁, S₁, S₁', φ₁, ψ, iH, iH2, iS₁, iS₁', b1, s1, b2, s2, o1, o2, ?_, n1, n2, hφ₁, hψ⟩
  have e := Submodule.finrank_sup_add_finrank_inf_eq (W ⊔ W₁) S₁
  rw [b1, finrank_bot, s1] at e
  have hpos : Module.finrank k (W ⊔ W₁ : Submodule k (Fin n → k)) ≠ 0 := by
    rw [Ne, Submodule.finrank_eq_zero]
    intro h0
    exact hW.1 (eq_bot_iff.2 (h0 ▸ le_sup_left))
  omega

theorem step_of (hSp : SimpleSummandSplitsWithPartner) (hOc : SimpleSubmoduleOccursIsotropic) (hHy : HyperbolicSpacesIsometric) (hCa : SemisimpleCancellation₂) : Step := by
  intro k _ _ n Γ _ θ χ r X X' S S' φ h2 hc hS hS' hn hn' ha hφ
  obtain ⟨U, U', Z, hd⟩ := exists_decomposition_of_hasNormalFormOn hn
  obtain ⟨V, V', T, hd'⟩ := exists_decomposition_of_hasNormalFormOn hn'
  by_cases hU : U = ⊥
  · have hU' : U' ≠ ⊥ := by
      intro hU'
      apply ha
      have e := hd.2.2.2.2.2.2.2.1
      rw [hU, hU', bot_sup_eq, bot_sup_eq] at e
      rw [← e]
      exact hd.2.2.2.2.2.2.2.2.2.2
    exact step_core hSp hOc hHy hCa h2 hc (isNormalFormDecomposition_swap hd) hd' hφ hU'
  · exact step_core hSp hOc hHy hCa h2 hc hd hd' hφ hU

end NormalFormDecompositionStep
end InvariantFormCancellation
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace InvariantFormCancellation
namespace InvariantBilinearPairing

variable {k : Type} [Field k] {n : ℕ}

def pairing (X : Matrix (Fin n) (Fin n) k) (A B : Submodule k (Fin n → k)) : B →ₗ[k] Module.Dual k A :=
  LinearMap.mk₂ k (fun (b : B) (a : A) => (a : Fin n → k) ⬝ᵥ X *ᵥ (b : Fin n → k))
    (fun b₁ b₂ a => by simp [Matrix.mulVec_add, dotProduct_add])
    (fun c b a => by simp [Matrix.mulVec_smul, dotProduct_smul])
    (fun b a₁ a₂ => by simp [add_dotProduct])
    (fun c b a => by simp [smul_dotProduct])

theorem pairing_apply (X : Matrix (Fin n) (Fin n) k) (A B : Submodule k (Fin n → k)) (b : B) (a : A) :
    pairing X A B b a = (a : Fin n → k) ⬝ᵥ X *ᵥ (b : Fin n → k) := rfl

theorem pairing_inj (X : Matrix (Fin n) (Fin n) k) (hX : Xᵀ = X) (A B : Submodule k (Fin n → k))
    (hB : Ort X B B) (hnd : NonDeg X (A ⊔ B)) : Function.Injective (pairing X A B) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro b hb
  have h0 : ∀ a ∈ A, (a : Fin n → k) ⬝ᵥ X *ᵥ (b : Fin n → k) = 0 := fun a ha => by
    have := LinearMap.congr_fun hb ⟨a, ha⟩
    simpa [pairing_apply] using this
  apply Subtype.ext
  apply hnd _ (Submodule.mem_sup_right b.2)
  intro y hy
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
  rw [Matrix.mulVec_add, dotProduct_add, NormalFormGluing.symm_form X hX, h0 a ha, hB _ b.2 _ hc, add_zero]

theorem pair_dim (X : Matrix (Fin n) (Fin n) k) (hX : Xᵀ = X) (W W₁ : Submodule k (Fin n → k))
    (h : Pair X W W₁) : Module.finrank k W₁ = Module.finrank k W := by
  obtain ⟨o1, o2, b, nd⟩ := h
  have i1 := LinearMap.finrank_le_finrank_of_injective (pairing_inj X hX W W₁ o2 nd)
  have i2 := LinearMap.finrank_le_finrank_of_injective (pairing_inj X hX W₁ W o1 (by rw [sup_comm]; exact nd))
  rw [Subspace.dual_finrank_eq] at i1 i2
  omega

def pairingDualEquiv (X : Matrix (Fin n) (Fin n) k) (hX : Xᵀ = X) (W W₁ : Submodule k (Fin n → k)) (h : Pair X W W₁) :
    W₁ ≃ₗ[k] Module.Dual k W :=
  LinearMap.linearEquivOfInjective (pairing X W W₁) (pairing_inj X hX W W₁ h.2.1 h.2.2.2)
    (by rw [Subspace.dual_finrank_eq]; exact pair_dim X hX W W₁ h)

theorem pairingDualEquiv_apply (X : Matrix (Fin n) (Fin n) k) (hX : Xᵀ = X) (W W₁ : Submodule k (Fin n → k))
    (h : Pair X W W₁) (b : W₁) (a : W) :
    pairingDualEquiv X hX W W₁ h b a = (a : Fin n → k) ⬝ᵥ X *ᵥ (b : Fin n → k) := rfl

theorem dotProduct_transpose_mul_mul_mulVec₂ (A B C : Matrix (Fin n) (Fin n) k) (x y : Fin n → k) :
    x ⬝ᵥ (Aᵀ * B * C) *ᵥ y = (A *ᵥ x) ⬝ᵥ B *ᵥ (C *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

theorem inv_form {Γ : Type} [Group Γ] (θ : Γ →* Γ) (χ : Γ → k) (r : Γ →* GL (Fin n) k) (X : Matrix (Fin n) (Fin n) k)
    (hi : ∀ g, χ g • ((r g).valᵀ * X * (r (θ g)).val) = X) (g : Γ) (x y : Fin n → k) :
    χ g * (((r g).val *ᵥ x) ⬝ᵥ X *ᵥ ((r (θ g)).val *ᵥ y)) = x ⬝ᵥ X *ᵥ y := by
  conv_rhs => rw [← hi g]
  rw [Matrix.smul_mulVec, dotProduct_smul, dotProduct_transpose_mul_mul_mulVec₂, smul_eq_mul]

end InvariantBilinearPairing
end InvariantFormCancellation
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace InvariantFormCancellation
namespace HyperbolicComplementProjection

variable {k : Type} [Field k] {n : ℕ}

theorem proj_sub (A B : Submodule k (Fin n → k)) (h : A ⊓ B = ⊥) :
    ∃ p : (Fin n → k) →ₗ[k] A, (∀ a (ha : a ∈ A), p a = ⟨a, ha⟩) ∧ ∀ b ∈ B, p b = 0 := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (A ⊔ B)
  have hc : IsCompl A (B ⊔ C) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxA hx
      obtain ⟨b, hb, c, hc', rfl⟩ := Submodule.mem_sup.1 hx
      have hcAB : c ∈ A ⊔ B := by
        have : c = (b + c) - b := by abel
        rw [this]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left hxA) (Submodule.mem_sup_right hb)
      have hc0 : c = 0 := (Submodule.disjoint_def.1 hC.1) c hcAB hc'
      subst hc0
      rw [add_zero] at hxA ⊢
      have : b ∈ A ⊓ B := ⟨hxA, hb⟩
      rw [h] at this
      simpa using this
    · rw [codisjoint_iff, ← sup_assoc, hC.sup_eq_top]
  exact ⟨Submodule.projectionOnto A (B ⊔ C) hc, fun a ha => Submodule.projectionOnto_apply_left hc ⟨a, ha⟩,
    fun b hb => Submodule.projectionOnto_apply_right hc ⟨b, Submodule.mem_sup_left hb⟩⟩

theorem hyperbolicSpacesIsometric_holds : HyperbolicSpacesIsometric := by
  intro k _ n Γ _ θ χ r X X' W W₁ W₂ W₂₁ ψ hc iW iW₁ iW₂ iW₂₁ hp hp2 hψ
  obtain ⟨hm, hinj, heq⟩ := hψ
  obtain ⟨hθ, hX, hX', hi, hi', _⟩ := hc
  have hmaps : ∀ x : W, ψ x ∈ W₂ := fun x => hm ▸ Submodule.mem_map_of_mem x.2
  let ψr : W →ₗ[k] W₂ := (ψ.domRestrict W).codRestrict W₂ hmaps
  have hψr : ∀ x : W, (ψr x : Fin n → k) = ψ x := fun x => rfl
  have bij : Function.Bijective ψr := by
    constructor
    · intro x y hxy
      have h1 : ψ ((x : Fin n → k) - y) = 0 := by
        rw [map_sub, ← hψr, ← hψr, hxy, sub_self]
      exact Subtype.ext (sub_eq_zero.1 (hinj _ (W.sub_mem x.2 y.2) h1))
    · intro y
      have hy : (y : Fin n → k) ∈ W.map ψ := hm ▸ y.2
      obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.1 hy
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let ψW : W ≃ₗ[k] W₂ := LinearEquiv.ofBijective ψr bij
  let E₁ := InvariantBilinearPairing.pairingDualEquiv X.val hX W W₁ hp
  let E₂ := InvariantBilinearPairing.pairingDualEquiv X'.val hX' W₂ W₂₁ hp2
  let L : W₁ ≃ₗ[k] W₂₁ := E₁.trans (ψW.symm.dualMap.trans E₂.symm)
  have hkey : ∀ (w : W) (w₁ : W₁), (ψ w) ⬝ᵥ X'.val *ᵥ (L w₁ : Fin n → k) = (w : Fin n → k) ⬝ᵥ X.val *ᵥ w₁ := by
    intro w w₁
    have e1 := LinearMap.congr_fun (E₂.apply_symm_apply (ψW.symm.dualMap (E₁ w₁))) (ψW w)
    have e2 : ψW.symm (ψW w) = w := ψW.symm_apply_apply w
    simp only [LinearEquiv.coe_coe, LinearEquiv.dualMap_apply, e2] at e1
    exact e1
  have hkey' : ∀ a ∈ W, ∀ c (hc : c ∈ W₁), ψ a ⬝ᵥ X'.val *ᵥ (L ⟨c, hc⟩ : Fin n → k) = a ⬝ᵥ X.val *ᵥ c :=
    fun a ha c hc => hkey ⟨a, ha⟩ ⟨c, hc⟩
  have hLeq : ∀ g (w₁ : W₁), (L ⟨(r g).val *ᵥ (w₁ : Fin n → k), iW₁ g _ w₁.2⟩ : Fin n → k) =
      (r g).val *ᵥ (L w₁ : Fin n → k) := by
    intro g w₁
    have hb : (r g).val *ᵥ (L w₁ : Fin n → k) ∈ W₂₁ := iW₂₁ g _ (L w₁).2
    suffices hs : L ⟨(r g).val *ᵥ (w₁ : Fin n → k), iW₁ g _ w₁.2⟩ = ⟨_, hb⟩ from congrArg Subtype.val hs
    apply E₂.injective
    apply LinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := ψW.surjective v
    change ψ (w : Fin n → k) ⬝ᵥ X'.val *ᵥ (L ⟨(r g).val *ᵥ (w₁ : Fin n → k), iW₁ g _ w₁.2⟩ : Fin n → k) =
      ψ (w : Fin n → k) ⬝ᵥ X'.val *ᵥ ((r g).val *ᵥ (L w₁ : Fin n → k))
    rw [hkey w]
    set h := θ g with hh
    have hθh : θ h = g := hθ g
    have ha₀ : (r h⁻¹).val *ᵥ (w : Fin n → k) ∈ W := iW _ _ w.2
    have hwa : (r h).val *ᵥ ((r h⁻¹).val *ᵥ (w : Fin n → k)) = w := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
        Matrix.one_mulVec]
    have i1 := InvariantBilinearPairing.inv_form θ χ r X.val hi h ((r h⁻¹).val *ᵥ (w : Fin n → k)) w₁
    have i2 := InvariantBilinearPairing.inv_form θ χ r X'.val hi' h (ψ ((r h⁻¹).val *ᵥ (w : Fin n → k))) (L w₁)
    rw [← heq h _ ha₀, hwa, hkey' _ ha₀, hθh] at i2
    rw [hwa, hθh] at i1
    by_cases hχ : χ h = 0
    · have h0 : X.val = 0 := by rw [← hi h, hχ, zero_smul]
      have h0' : X'.val = 0 := by rw [← hi' h, hχ, zero_smul]
      simp [h0, h0']
    · exact mul_left_cancel₀ hχ (i1.trans i2.symm)
  obtain ⟨p, pA, pB⟩ := NormalFormGluing.proj_ex W W₁ hp.2.2.1
  obtain ⟨q, qA, qB⟩ := proj_sub W₁ W (by rw [inf_comm]; exact hp.2.2.1)
  let Ψ : (Fin n → k) →ₗ[k] (Fin n → k) := ψ ∘ₗ p + W₂₁.subtype ∘ₗ L.toLinearMap ∘ₗ q
  have eW : ∀ a ∈ W, Ψ a = ψ a := fun a ha => by simp [Ψ, pA a ha, qB a ha]
  have eW₁ : ∀ c (hc : c ∈ W₁), Ψ c = (L ⟨c, hc⟩ : Fin n → k) := fun c hc => by simp [Ψ, pB c hc, qA c hc]
  have ψW₂ : ∀ a ∈ W, ψ a ∈ W₂ := fun a ha => hmaps ⟨a, ha⟩
  refine ⟨Ψ, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Submodule.map_sup, NormalFormGluing.map_eq W Ψ ψ eW, hm]
    congr 1
    ext y
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [eW₁ x hx]
      exact (L ⟨x, hx⟩).2
    · intro hy
      refine ⟨(L.symm ⟨y, hy⟩ : Fin n → k), (L.symm ⟨y, hy⟩).2, ?_⟩
      rw [eW₁ _ (L.symm ⟨y, hy⟩).2]
      simp
  · intro v hv h0
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add, eW a ha, eW₁ c hc] at h0
    have h1 : ψ a ∈ W₂ ⊓ W₂₁ := ⟨ψW₂ a ha, by
      rw [eq_neg_of_add_eq_zero_left h0]; exact W₂₁.neg_mem (L ⟨c, hc⟩).2⟩
    rw [hp2.2.2.1, Submodule.mem_bot] at h1
    rw [h1, zero_add] at h0
    have hc0 : (⟨c, hc⟩ : W₁) = 0 := L.injective (Subtype.ext (by simpa using h0))
    rw [hinj a ha h1, show c = 0 from congrArg Subtype.val hc0, add_zero]
  · intro g v hv
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hv
    rw [Matrix.mulVec_add, map_add, map_add, eW _ (iW g a ha), eW₁ _ (iW₁ g c hc), eW a ha, eW₁ c hc,
      heq g a ha, Matrix.mulVec_add]
    congr 1
    exact hLeq g ⟨c, hc⟩
  · intro x hx y hy
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', c', hc', rfl⟩ := Submodule.mem_sup.1 hy
    rw [map_add, map_add, eW a ha, eW₁ c hc, eW a' ha', eW₁ c' hc']
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct]
    rw [hp2.1 _ (ψW₂ a ha) _ (ψW₂ a' ha'), hp2.2.1 _ (L ⟨c, hc⟩).2 _ (L ⟨c', hc'⟩).2, hp.1 a ha a' ha',
      hp.2.1 c hc c' hc', NormalFormGluing.symm_form X'.val hX' (L ⟨c, hc⟩ : Fin n → k) (ψ a'),
      NormalFormGluing.symm_form X.val hX c a', hkey' a ha c' hc', hkey' a' ha' c hc]

end HyperbolicComplementProjection
end InvariantFormCancellation
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace InvariantFormCancellation
namespace StableOrthogonalComplement

variable {k : Type} [Field k] {n : ℕ}

def restr (X : Matrix (Fin n) (Fin n) k) (A : Submodule k (Fin n → k)) : (Fin n → k) →ₗ[k] Module.Dual k A :=
  LinearMap.mk₂ k (fun (x : Fin n → k) (a : A) => (a : Fin n → k) ⬝ᵥ X *ᵥ x)
    (fun x y a => by simp [Matrix.mulVec_add, dotProduct_add])
    (fun c x a => by simp [Matrix.mulVec_smul, dotProduct_smul])
    (fun x a b => by simp [add_dotProduct])
    (fun c x a => by simp [smul_dotProduct])

def orth (X : Matrix (Fin n) (Fin n) k) (A : Submodule k (Fin n → k)) : Submodule k (Fin n → k) :=
  LinearMap.ker (restr X A)

theorem mem_orth (X : Matrix (Fin n) (Fin n) k) (A : Submodule k (Fin n → k)) (x : Fin n → k) :
    x ∈ orth X A ↔ ∀ a ∈ A, a ⬝ᵥ X *ᵥ x = 0 := by
  rw [orth, LinearMap.mem_ker]
  constructor
  · intro h a ha
    exact LinearMap.congr_fun h ⟨a, ha⟩
  · intro h
    apply LinearMap.ext
    intro a
    exact h a a.2

theorem finrank_orth (X : Matrix (Fin n) (Fin n) k) (A : Submodule k (Fin n → k)) :
    n ≤ Module.finrank k (orth X A) + Module.finrank k A := by
  have e := LinearMap.finrank_range_add_finrank_ker (restr X A)
  have h1 := Submodule.finrank_le (LinearMap.range (restr X A))
  rw [Subspace.dual_finrank_eq] at h1
  rw [Module.finrank_fin_fun] at e
  rw [orth]
  omega

theorem orth_inv {Γ : Type} [Group Γ] (θ : Γ →* Γ) (χ : Γ → k) (r : Γ →* GL (Fin n) k)
    (X : Matrix (Fin n) (Fin n) k) (hθ : ∀ g, θ (θ g) = g) (hi : ∀ g, χ g • ((r g).valᵀ * X * (r (θ g)).val) = X)
    (A : Submodule k (Fin n → k)) (hA : Inv r A) : Inv r (orth X A) := by
  intro g x hx
  rw [mem_orth] at hx ⊢
  intro a ha
  set h := θ g with hh
  have hθh : θ h = g := hθ g
  have ha₀ : (r h⁻¹).val *ᵥ a ∈ A := hA _ _ ha
  have hwa : (r h).val *ᵥ ((r h⁻¹).val *ᵥ a) = a := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
      Matrix.one_mulVec]
  have i1 := InvariantBilinearPairing.inv_form θ χ r X hi h ((r h⁻¹).val *ᵥ a) x
  rw [hwa, hθh, hx _ ha₀] at i1
  by_cases hχ : χ h = 0
  · have h0 : X = 0 := by rw [← hi h, hχ, zero_smul]
    simp [h0]
  · exact (mul_eq_zero.1 i1).resolve_left hχ

end StableOrthogonalComplement
end InvariantFormCancellation
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace SemisimpleNormalFormStatements
open InvariantOrthogonalComplement SemisimpleFromPieces AnisotropicPieces DualPairPiece

theorem normalForm_first_statement_holds : NFa := by
  intro k _ _ n Γ _ θ χ r X hθ hX hi hn
  obtain ⟨U, U', Z, hinv, ht, -, hU', hss, han⟩ := hn
  have hUi : Inv r U := hinv U (by simp)
  have hU'i : Inv r U' := hinv U' (by simp)
  have hZi : Inv r Z := hinv Z (by simp)
  intro W hW
  exact semisimple_of_pieces r U U' Z (piece_of_invariant_complements hUi hss) (piece_dual θ χ X hθ hi hX hUi hU'i ht hU' hss)
    (piece_aniso θ χ X hθ hi hZi han) ht W hW

end SemisimpleNormalFormStatements
end DeRhamReciprocity

end
end
