import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Defs
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.LatticeCoordinates
import Mathlib.RingTheory.LocalRing.LocalSubring

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂.Desc
open Matrix Filter Topology
open ShtukaTheory.Abelian (HomologyBasisIndex intMat)
open MainClauses.AbelianCuspForms (Coord)
open MainClauses.AbelianCuspForms.TateLatticeCoordinates (exists_induces unique p_eq_iff)

section
variable {ℓ n : ℕ} [Fact ℓ.Prime] {M M' : Type} [Group M] [Group M']

theorem exists_comap (S : Coord ℓ n M) (i : M' →* M) (hi : Function.Injective i) (hr : ∀ x, ∃ y, i y = S.p x) :
    ∃ S' : Coord ℓ n M', ∀ x, i (S'.p x) = S.p x := by
  choose q hq using hr
  refine ⟨⟨MonoidHom.mk' q fun a b => hi (by rw [map_mul, hq, hq, hq, map_mul]), fun x => ?_, fun y => ⟨?_, ?_⟩⟩, hq⟩
  · rw [← S.ker, ← hq, map_eq_one_iff i hi]; rfl
  · rintro ⟨x, rfl⟩
    obtain ⟨m, hm⟩ := (S.range _).1 ⟨x, rfl⟩
    exact ⟨m, hi (by rw [map_pow, map_one, ← hm, ← hq]; rfl)⟩
  · rintro ⟨m, hm⟩
    obtain ⟨x, hx⟩ := (S.range (i y)).2 ⟨m, by rw [← map_pow, hm, map_one]⟩
    exact ⟨x, hi ((hq x).trans hx)⟩

theorem exists_rep {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] {N : ℕ} (S : Coord ℓ n M) (act : Γ → M →* M)
    (h1 : ∀ y, act 1 y = y) (hm : ∀ σ τ y, act (σ * τ) y = act σ (act τ y)) (ho : ∀ y, ∀ᶠ σ in 𝓝 1, act σ y = y)
    (β : Matrix (Fin n) (Fin N) ℚ_[ℓ]) (β' : Matrix (Fin N) (Fin n) ℚ_[ℓ]) (h : β * β' = 1) (h' : β' * β = 1) :
    ∃ ρ : Γ →ₜ* GL (Fin N) ℚ_[ℓ], ∀ σ, S.Induces S (act σ) (β * (ρ σ).val * β') := by
  choose F hF using fun σ => exists_induces S S (act σ)
  have e1 : F 1 = 1 := unique S S _ _ _ (hF 1) fun x => by rw [one_mulVec, h1]
  have em (σ τ) : F (σ * τ) = F σ * F τ := unique S S _ _ _ (hF _) fun x => by rw [← mulVec_mulVec, hF, hF, hm]
  let F' : Γ →* Matrix (Fin N) (Fin N) ℚ_[ℓ] :=
    { toFun := fun σ => β' * F σ * β
      map_one' := by rw [e1, Matrix.mul_one, h']
      map_mul' := fun σ τ => by
        rw [em]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc β β', h, Matrix.one_mul] }
  have hc : Continuous F := by
    refine continuous_matrix fun i j => continuous_iff_continuousAt.2 fun σ₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨c, hc⟩ := NormedField.exists_lt_norm ℚ_[ℓ] ε⁻¹
    have ht : Tendsto (fun σ : Γ => σ₀⁻¹ * σ) (𝓝 σ₀) (𝓝 1) := by
      rw [← inv_mul_cancel σ₀]
      exact (continuous_const.mul continuous_id).tendsto σ₀
    filter_upwards [ht.eventually (ho (S.p (.ofAdd (Pi.single j c))))] with σ hσ
    have h : S.p (.ofAdd (F σ *ᵥ Pi.single j c)) = S.p (.ofAdd (F σ₀ *ᵥ Pi.single j c)) := by
      rw [hF, hF]
      conv_rhs => rw [← hσ, ← hm, mul_inv_cancel_left]
    have h' := (p_eq_iff S _ _).1 h i
    simp only [mulVec_single, Pi.smul_apply, col_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at h'
    rw [← sub_mul, norm_mul] at h'
    rw [dist_eq_norm]
    by_contra hn
    have h1 : 1 < ε * ‖c‖ := by rwa [← inv_lt_iff_one_lt_mul₀' hε]
    exact absurd h' (not_le.2 (h1.trans_le (mul_le_mul_of_nonneg_right (not_lt.1 hn) (norm_nonneg _))))
  have hc' : Continuous F' := (continuous_const.matrix_mul hc).matrix_mul continuous_const
  refine ⟨⟨F'.toHomUnits, Units.continuous_iff.2 ⟨hc', hc'.comp continuous_inv⟩⟩, fun σ => ?_⟩
  change S.Induces S _ (β * (β' * F σ * β) * β')
  rw [Matrix.mul_assoc β' _ β, ← Matrix.mul_assoc β β', h, Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_one]
  exact hF σ
end

variable {g : ℕ}

theorem exists_vec (x : HomologyBasisIndex g → ℚ_[2]) : ∃ a : DyadicVector g, ∀ i, ‖x i - vec ℚ_[2] a i‖ ≤ 1 := by
  choose a k z hz e using fun i => MainClauses.AbelianCuspForms.InducedTateMatrix.exists_split (x i)
  choose d hd using fun i => Nat.exists_eq_add_of_le (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  refine ⟨(∑ i, k i, fun i => a i * 2 ^ d i), fun i => ?_⟩
  convert hz i using 2
  rw [e i]
  simp only [vec]
  rw [hd i]
  push_cast
  field_simp
  ring

theorem intMat_vec (R : Type) [Field R] (f : Mx g ℤ) (a : DyadicVector g) : intMat R f *ᵥ vec R a = vec R (a.1, f *ᵥ a.2) := by
  ext i
  simp only [vec, mulVec, dotProduct, map_apply]
  push_cast
  simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]

theorem cpt_intMat {M : Type} [Group M] (S : Coord 2 (g + g) M) (u : M → M) (f : Mx g ℤ)
    (h : ∀ a : DyadicVector g, VersalFamily.cpt S (vec ℚ_[2] (a.1, f *ᵥ a.2)) = u (VersalFamily.cpt S (vec ℚ_[2] a))) (x : HomologyBasisIndex g → ℚ_[2]) :
    VersalFamily.cpt S (intMat ℚ_[2] f *ᵥ x) = u (VersalFamily.cpt S x) := by
  obtain ⟨a, ha⟩ := exists_vec x
  have e : VersalFamily.cpt S x = VersalFamily.cpt S (vec ℚ_[2] a) := (p_eq_iff S _ _).2 fun i => ha _
  rw [e, ← h, ← intMat_vec]
  refine (p_eq_iff S _ _).2 fun i => ?_
  change ‖(intMat ℚ_[2] f *ᵥ x - intMat ℚ_[2] f *ᵥ vec ℚ_[2] a) _‖ ≤ 1
  rw [← mulVec_sub]
  change ‖∑ j, ((f _ j : ℤ) : ℚ_[2]) * (x j - vec ℚ_[2] a j)‖ ≤ 1
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Padic.norm_int_le_one _)).trans (ha _)

theorem cpt_mulVec {M : Type} [Group M] (S : Coord 2 (g + g) M) (W : Mx g ℚ_[2]) (x : Fin (g + g) → ℚ_[2]) :
    S.p (.ofAdd x) = VersalFamily.cpt S (x ∘ finSumFinEquiv) ∧
      S.p (.ofAdd (W.submatrix finSumFinEquiv.symm finSumFinEquiv.symm *ᵥ x)) = VersalFamily.cpt S (W *ᵥ (x ∘ finSumFinEquiv)) := by
  constructor
  · exact congrArg (fun z => S.p (.ofAdd z)) (by ext i; simp)
  · rw [submatrix_mulVec_equiv]; rfl

theorem ltr_nsmul {n : Type} [Fintype n] (j : Matrix n n ℝ) (m : Matrix n n ℚ) (k : ℕ) : complexTrace₂ j (k • m) = k * complexTrace₂ j m := by
  have : rat ℝ (k • m) = k • rat ℝ m := by ext; simp
  simp only [complexTrace₂, this, Matrix.mul_smul, trace_smul]
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem exists_local {C L : Type} [Field C] [Field L] (A : Subring L) (φ : A →+* C) (hA : ∀ x : L, IsIntegral A x → x ∈ A) :
    ∃ (O : Subring L) (_ : IsLocalRing O) (ι : A →+* O) (h : O →+* C), (∀ a, (ι a).1 = a.1) ∧ (∀ a, h (ι a) = φ a) ∧
      (∀ a, φ a ≠ 0 → IsUnit (ι a)) ∧ (∀ x : L, IsIntegral O x → x ∈ O) ∧
      ∀ (σ : C →+* C) (σ' : L →+* L), (∀ x : A, ∃ y : A, y.1 = σ' x.1 ∧ φ y = σ (φ x)) →
        ∃ τ : O →+* O, O.subtype.comp τ = σ'.comp O.subtype ∧ h.comp τ = σ.comp h := by
  have := RingHom.ker_isPrime φ
  let O := (LocalSubring.ofPrime A (RingHom.ker φ)).toSubring
  have hu (a : A) (ha : φ a ≠ 0) : IsUnit (algebraMap A O a) := IsLocalization.map_units O (⟨a, ha⟩ : (RingHom.ker φ).primeCompl)
  let h : O →+* C := IsLocalization.lift (M := (RingHom.ker φ).primeCompl) (g := φ) fun y => IsUnit.mk0 _ y.2
  have hh (a : A) : h (algebraMap A O a) = φ a := IsLocalization.lift_eq _ a
  refine ⟨O, inferInstance, algebraMap A O, h, fun _ => rfl, hh, hu, fun x hx => ?_, fun σ σ' hσ => ?_⟩
  · obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (RingHom.ker φ).primeCompl x hx
    obtain ⟨v, hv⟩ := (hu m.1 m.2).exists_left_inv
    have hv' : v.1 * m.1.1 = 1 := congrArg Subtype.val hv
    have h2 : m.1.1 * x ∈ O := LocalSubring.le_ofPrime A _ (hA _ hm)
    have := O.mul_mem v.2 h2
    rwa [← mul_assoc, hv', one_mul] at this
  · let s : A →+* A := (σ'.comp A.subtype).codRestrict A fun x => by
      obtain ⟨y, hy, -⟩ := hσ x
      exact (show y.1 = (σ'.comp A.subtype) x from hy) ▸ y.2
    have hs (x : A) : φ (s x) = σ (φ x) := by
      obtain ⟨y, hy, e⟩ := hσ x
      rw [← e]
      exact congrArg φ (Subtype.ext hy.symm)
    let τ : O →+* O := IsLocalization.lift (M := (RingHom.ker φ).primeCompl) (g := (algebraMap A O).comp s)
      fun y => hu _ (by rw [hs]; exact (map_ne_zero σ).2 y.2)
    have hτ (a : A) : τ (algebraMap A O a) = algebraMap A O (s a) := IsLocalization.lift_eq _ a
    refine ⟨τ, IsLocalization.ringHom_ext (RingHom.ker φ).primeCompl (RingHom.ext fun a => ?_),
      IsLocalization.ringHom_ext (RingHom.ker φ).primeCompl (RingHom.ext fun a => ?_)⟩
    · exact congrArg Subtype.val (hτ a)
    · simp only [RingHom.comp_apply, hτ, hh, hs]

end AbelianMotives.ClassicalResults₂.HalfTwist₂.Desc
