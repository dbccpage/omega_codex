import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableLattices.ChangeOfWeightLifting
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.LefschetzShift
section

open MvPolynomial PadicHodge PadicHodge.G Matrix SemistableCompatibility.HodgeTateCocharacterVanishing

namespace SemistableCompatibility.HodgeTateZariskiConjugation
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem galois_cI_eq_of_conj_fixed (s δ : Γ p) (x : Qp p) (h : (δ * s * δ⁻¹) x = x) : σC s (W.cI δ x) = W.cI δ x := by
  refine (σC_coe s _).trans ?_
  change ((s (δ⁻¹ x) : Qp p) : ℂ_[p]) = ((δ⁻¹ x : Qp p) : ℂ_[p])
  congr 1
  have : s (δ⁻¹ x) = δ⁻¹ ((δ * s * δ⁻¹) x) := by simp [AlgEquiv.mul_apply]
  rw [this, h]

theorem fix_conj {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} (h : IsRepL H ρ) (δ : Γ p) :
    ∃ U0 : Subgroup (Γ p), IsOpen (U0 : Set (Γ p)) ∧ ∀ s ∈ U0, ∀ u ∈ H,
      ((ρ u).val.map (W.cI δ)).map (σC s) = (ρ u).val.map (W.cI δ) := by
  obtain ⟨V0, v1, v2⟩ := W.fix_fld h
  refine ⟨V0.comap (MulAut.conj δ).toMonoidHom,
    v1.preimage ((continuous_const.mul continuous_id).mul continuous_const), fun s hs u hu => ?_⟩
  ext i j
  simp only [Matrix.map_apply]
  refine galois_cI_eq_of_conj_fixed s δ _ ?_
  have := congrFun (congrFun (v2 _ hs u hu) i) j
  simpa using this

theorem rep_one {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} (h : IsRepL H ρ) : ρ 1 = 1 := by
  have := h.2.1 1 H.one_mem 1 H.one_mem
  rw [one_mul] at this
  exact (mul_eq_left.1 this.symm)

theorem hodgeCocharacterZariskiStable_holds : SemistableCompatibility.T.HodgeCocharacterZariskiStable p := by
  intro n H U V ρ δ a A f hρ hUH hU hV hA _ hf z
  obtain ⟨U0, o0, h0⟩ := fix_conj hρ δ
  let U' := U ⊓ V ⊓ U0
  have hU' : IsOpen (U' : Set (Γ p)) := (hU.inter hV).inter o0
  have key := eval_cocharacter_point_eq_zero (fun g => (ρ g).val.map (W.cI δ)) U' hU'
    (fun g hg h hh => by
      rw [hρ.2.1 g (hUH hg.1.1) h (hUH hh.1.1), Units.val_mul, Matrix.map_mul])
    (by rw [rep_one hρ]; simp)
    (fun s hs g hg => h0 s hs.2 g (hUH hg.1.1))
    A.val A⁻¹.val A.mul_inv a (fun s hs => hA s hs.1.2) f (fun g hg => hf g hg.1.1) (z : ℂ_[p]) z.ne_zero
  simp only [Units.val_zpow_eq_zpow_val]
  exact key

end
end SemistableCompatibility.HodgeTateZariskiConjugation
end
section

open Matrix MvPolynomial PadicHodge PadicHodge.G SemistableCompatibility.BlockResultantEvaluation SemistableCompatibility.NearIdentityEigenvalueSeparation

namespace SemistableCompatibility.ConjugatedRepresentationNearOne
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem norm_cI (δ : Γ p) (x : Qp p) : ‖W.cI δ x‖ = ‖x‖ := by
  change ‖(((δ⁻¹ : Γ p) x : Qp p) : ℂ_[p])‖ = _
  rw [PadicComplex.norm_extends, norm_gal]

theorem continuous_cI₂ (δ : Γ p) : Continuous (W.cI δ) :=
  (AddMonoidHomClass.isometry_of_norm (W.cI δ) (norm_cI δ)).continuous

theorem cont_eval {σ R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (P : MvPolynomial σ R) : Continuous fun x : σ → R => eval x P := by
  simp only [eval_eq]
  exact continuous_finsetSum _ fun m _ => continuous_const.mul
    (continuous_finsetProd _ fun i _ => (continuous_apply i).pow _)

theorem closed_bad (U₁ : Subgroup (Γ p)) (hU : IsOpen (U₁ : Set (Γ p))) (φ : Γ p → Qp p)
    (hφ : ContinuousOn φ U₁) : IsClosed {g | g ∈ U₁ ∧ φ g = 0} :=
  hφ.preimage_isClosed_of_isClosed (Subgroup.isClosed_of_isOpen _ hU) isClosed_singleton

theorem near_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ_[p]) (h : ∀ k l, ‖M k l - (1 : Matrix (Fin n) (Fin n) ℂ_[p]) k l‖ < 1) :
    Near M := by
  refine ⟨fun k => ?_, fun k l hkl => ?_⟩
  · have := h k k
    rw [one_apply_eq] at this
    rw [show M k k = 1 + (M k k - 1) by ring, SemistableCompatibility.NonarchimedeanGershgorin.norm_add_of_lt] <;> simp [this]
  · simpa [one_apply_ne hkl] using h k l

theorem near_nhd {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} (hρ : IsRepL H ρ) (δ : Γ p)
    (A A' : Matrix (Fin n) (Fin n) ℂ_[p]) (hAA : A' * A = 1) :
    ∃ V : Subgroup (Γ p), IsOpen (V : Set (Γ p)) ∧ V ≤ H ∧ ∀ g ∈ V, Near (A' * (ρ g).val.map (W.cI δ) * A) := by
  let F : Γ p → Matrix (Fin n) (Fin n) ℂ_[p] := fun g => A' * (ρ g).val.map (W.cI δ) * A
  have hF : ContinuousOn F H :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).comp_continuousOn
      ((continuous_id.matrix_map (continuous_cI₂ δ)).comp_continuousOn hρ.2.2)
  let T : Set (Matrix (Fin n) (Fin n) ℂ_[p]) := {M | ∀ k l, ‖M k l - (1 : Matrix (Fin n) (Fin n) ℂ_[p]) k l‖ < 1}
  have hT : IsOpen T := by
    simp only [T, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun l =>
      isOpen_lt ((continuous_id.matrix_elem k l).sub continuous_const).norm continuous_const
  have h1 : (1 : Γ p) ∈ (H : Set (Γ p)) ∩ F ⁻¹' T := by
    refine ⟨H.one_mem, fun k l => ?_⟩
    simp only [F, SemistableCompatibility.HodgeTateZariskiConjugation.rep_one hρ, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _), mul_one, hAA,
      sub_self, norm_zero, zero_lt_one]
  obtain ⟨V, hV, hV'⟩ := SemistableCompatibility.CosetInClosedCover.nbhd_sub _ (hF.isOpen_inter_preimage hρ.1 hT) 1 h1
  refine ⟨V ⊓ H, hV.inter hρ.1, inf_le_right, fun g hg => near_one _ ?_⟩
  have := hV' g hg.1
  rw [one_mul] at this
  exact this.2

end
end SemistableCompatibility.ConjugatedRepresentationNearOne
end
section

open Matrix MvPolynomial PadicHodge PadicHodge.G SemistableCompatibility.ResultantDiscriminantPolynomials SemistableCompatibility.BlockResultantEvaluation SemistableCompatibility.NearIdentityEigenvalueSeparation

namespace SemistableCompatibility.DiagonalCharacterDiscriminant
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem dgL_rankOne_val (χ : Γ p → (Qp p)ˣ) (g : Γ p) : (dgL (fun _ : Fin 1 => χ) g).val 0 0 = (χ g : Qp p) := by
  simp [dgL]

theorem chi_mul {H : Subgroup (Γ p)} {χ : Γ p → (Qp p)ˣ} (hi : IsRepL H (dgL fun _ : Fin 1 => χ)) :
    ∀ a ∈ H, ∀ b ∈ H, (χ (a * b) : Qp p) = χ a * χ b := fun a ha b hb => by
  have := congrArg (fun M : GL (Fin 1) (Qp p) => M.val 0 0) (hi.2.1 a ha b hb)
  simpa [dgL, Matrix.mul_apply] using this

theorem chi_one {H : Subgroup (Γ p)} {χ : Γ p → (Qp p)ˣ} (hi : IsRepL H (dgL fun _ : Fin 1 => χ)) :
    (χ 1 : Qp p) = 1 := by
  have := congrArg (fun M : GL (Fin 1) (Qp p) => M.val 0 0) (SemistableCompatibility.HodgeTateZariskiConjugation.rep_one hi)
  simpa [dgL] using this

theorem chi_cont {H : Subgroup (Γ p)} {χ : Γ p → (Qp p)ˣ} (hi : IsRepL H (dgL fun _ : Fin 1 => χ)) :
    ContinuousOn (fun g => (χ g : Qp p)) H := by
  have := (continuous_id.matrix_elem 0 0).comp_continuousOn hi.2.2
  refine this.congr fun g _ => ?_
  simp [dgL]

theorem chi_fix {H : Subgroup (Γ p)} {χ : Γ p → (Qp p)ˣ} (hi : IsRepL H (dgL fun _ : Fin 1 => χ)) (δ : Γ p) :
    ∃ U0 : Subgroup (Γ p), IsOpen (U0 : Set (Γ p)) ∧ ∀ s ∈ U0, ∀ u ∈ H,
      σC s (W.cI δ (χ u)) = W.cI δ (χ u) := by
  obtain ⟨U0, o0, h0⟩ := SemistableCompatibility.HodgeTateZariskiConjugation.fix_conj hi δ
  refine ⟨U0, o0, fun s hs u hu => ?_⟩
  have := congrFun (congrFun (h0 s hs u hu) 0) 0
  simpa [dgL] using this

theorem exists_open_period_of_hodgeTate_char {χ : Γ p → (Qp p)ˣ} {δ : Γ p} {a : ℤ} (h : W.HasWeightEigenbasis₂ (dgL fun _ : Fin 1 => χ) δ fun _ => a) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∃ α : ℂ_[p], α ≠ 0 ∧ ∀ g ∈ U,
      W.cI δ (χ g) * σC g α * eC g ^ a = α := by
  obtain ⟨U, A, hU, hA⟩ := h
  refine ⟨U, hU, A.val 0 0, by simpa [det_unique] using A.isUnit.map Matrix.detMonoidHom |>.ne_zero, fun g hg => ?_⟩
  have := congrFun (congrFun (hA g hg) 0) 0
  simpa [dgL, Matrix.mul_apply] using this

theorem cI_epsL (δ g : Γ p) : W.cI δ (epsL g : Qp p) = eC g := by
  change (((δ⁻¹ : Γ p) (epsL g : Qp p) : Qp p) : ℂ_[p]) = ((epsL g : Qp p) : ℂ_[p])
  congr 1
  simp only [epsL, Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe]
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p), AlgEquiv.commutes]

theorem disc_placeRepresentatives {m : ℕ} {H : Subgroup (Γ p)} {C : LRep p m} (hC : IsRepL H C) (δ : Γ p) (w : Fin m → ℤ)
    (hw : Function.Injective w) (VC : Subgroup (Γ p)) (hVC : IsOpen (VC : Set (Γ p))) (A : GL (Fin m) ℂ_[p])
    (hA : ∀ g ∈ VC, (C g).val.map (W.cI δ) * A.val.map (σC g) * diagonal (fun l => eC g ^ w l) = A.val)
    (U' : Subgroup (Γ p)) (hU' : IsOpen (U' : Set (Γ p))) (hU'H : U' ≤ H) (g₀ : Γ p) (hg₀ : g₀ ∈ H)
    (hB : Near (A⁻¹.val * (C g₀).val.map (W.cI δ) * A.val))
    (hbad : ∀ u ∈ U', charpolyDerivativeDet (C (g₀ * u)).val = 0) : False := by
  obtain ⟨U0, o0, h0⟩ := SemistableCompatibility.HodgeTateZariskiConjugation.fix_conj hC δ
  let U'' := U' ⊓ VC ⊓ U0
  have hH : ∀ g ∈ U'', g ∈ H := fun g hg => hU'H hg.1.1
  refine SemistableCompatibility.DiscriminantConjugationCase.disc_case (fun g => (C g).val.map (W.cI δ)) U'' ((hU'.inter hVC).inter o0)
    (fun g hg h hh => by
      rw [hC.2.1 g (hH g hg) h (hH h hh), Units.val_mul, Matrix.map_mul])
    (by rw [SemistableCompatibility.HodgeTateZariskiConjugation.rep_one hC]; simp)
    (fun s hs g hg => h0 s hs.2 g (hH g hg))
    A.val A⁻¹.val A.mul_inv w hw (fun s hs => hA s hs.1.2) g₀
    (fun u hu => by
      rw [hC.2.1 g₀ hg₀ u (hH u hu), Units.val_mul, Matrix.map_mul]) hB
    (fun u hu => by
      rw [← map_charpolyDerivativeDet, hbad u hu.1.1, map_zero])

end
end SemistableCompatibility.DiagonalCharacterDiscriminant
end
section

open Matrix MvPolynomial PadicHodge PadicHodge.G SemistableCompatibility.ResultantDiscriminantPolynomials SemistableCompatibility.BlockResultantEvaluation SemistableCompatibility.NearIdentityEigenvalueSeparation SemistableCompatibility.DiagonalCharacterDiscriminant

namespace SemistableCompatibility.CharacterResultant
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def characterRatioComplexPadic (δ : Γ p) (χi χj : Γ p → (Qp p)ˣ) (g : Γ p) : ℂ_[p] := W.cI δ (χj g) * (W.cI δ (χi g))⁻¹

theorem characterRatioComplexPadic_eq (δ : Γ p) (χi χj : Γ p → (Qp p)ˣ) (g : Γ p) :
    characterRatioComplexPadic δ χi χj g = W.cI δ ((χj g : Qp p) * (χi g : Qp p)⁻¹) := by
  rw [characterRatioComplexPadic, map_mul, map_inv₀]

theorem res_placeRepresentatives {m : ℕ} {H : Subgroup (Γ p)} {C : LRep p m} (hC : IsRepL H C) (δ : Γ p) (w : Fin m → ℤ)
    (hw : Function.Injective w) (VC : Subgroup (Γ p)) (hVC : IsOpen (VC : Set (Γ p))) (A : GL (Fin m) ℂ_[p])
    (hA : ∀ g ∈ VC, (C g).val.map (W.cI δ) * A.val.map (σC g) * diagonal (fun l => eC g ^ w l) = A.val)
    (χi χj : Γ p → (Qp p)ˣ) (hi : IsRepL H (dgL fun _ : Fin 1 => χi)) (hj : IsRepL H (dgL fun _ : Fin 1 => χj))
    (ai aj : ℤ) (hBi : W.HasWeightEigenbasis₂ (dgL fun _ : Fin 1 => χi) δ fun _ => ai)
    (hBj : W.HasWeightEigenbasis₂ (dgL fun _ : Fin 1 => χj) δ fun _ => aj) (e : ℤ)
    (hpair : ∀ l l', l ≠ l' → ai + w l ≠ aj + w l' - e)
    (U' : Subgroup (Γ p)) (hU' : IsOpen (U' : Set (Γ p))) (hU'H : U' ≤ H) (g₀ : Γ p) (hg₀ : g₀ ∈ H)
    (hB : Near (A⁻¹.val * (C g₀).val.map (W.cI δ) * A.val))
    (hc : (χi g₀ : Qp p) ≠ ((epsL g₀ ^ e * χj g₀ : (Qp p)ˣ) : Qp p))
    (hbad : ∀ u ∈ U', resP ((epsL (g₀ * u) : Qp p) ^ (-e).toNat)
      ((epsL (g₀ * u) : Qp p) ^ e.toNat * ((χj (g₀ * u) : Qp p) * (χi (g₀ * u) : Qp p)⁻¹)) (C (g₀ * u)).val = 0) :
    False := by
  obtain ⟨U0, o0, h0⟩ := SemistableCompatibility.HodgeTateZariskiConjugation.fix_conj hC δ
  obtain ⟨U0i, o0i, h0i⟩ := chi_fix hi δ
  obtain ⟨U0j, o0j, h0j⟩ := chi_fix hj δ
  obtain ⟨Ui, oi, αi, hαi0, hαi⟩ := exists_open_period_of_hodgeTate_char hBi
  obtain ⟨Uj, oj, αj, hαj0, hαj⟩ := exists_open_period_of_hodgeTate_char hBj
  let U'' := U' ⊓ (VC ⊓ U0) ⊓ ((U0i ⊓ U0j) ⊓ (Ui ⊓ Uj))
  have o'' : IsOpen (U'' : Set (Γ p)) :=
    (hU'.inter (hVC.inter o0)).inter ((o0i.inter o0j).inter (oi.inter oj))
  have hH : ∀ g ∈ U'', g ∈ H := fun g hg => hU'H hg.1.1
  have hne : ∀ (χ : Γ p → (Qp p)ˣ) g, W.cI δ (χ g) ≠ 0 := fun χ g => (map_ne_zero _).2 (χ g).ne_zero
  have he : (e.toNat : ℤ) - ((-e).toNat : ℤ) = e := by omega
  refine SemistableCompatibility.ResultantAlgebraicCase.res_case (characterRatioComplexPadic δ χi χj) (fun g => (C g).val.map (W.cI δ)) U'' o''
    (fun g hg h hh => by
      simp only [characterRatioComplexPadic]
      rw [chi_mul hj g (hH g hg) h (hH h hh), chi_mul hi g (hH g hg) h (hH h hh), map_mul, map_mul, mul_inv]
      ring)
    (fun g hg h hh => by rw [hC.2.1 g (hH g hg) h (hH h hh), Units.val_mul, Matrix.map_mul])
    (by simp [characterRatioComplexPadic, chi_one hi, chi_one hj])
    (by rw [SemistableCompatibility.HodgeTateZariskiConjugation.rep_one hC]; simp)
    (fun s hs g hg => by
      simp only [characterRatioComplexPadic]
      rw [map_mul, map_inv₀, h0i s hs.2.1.1 g (hH g hg), h0j s hs.2.1.2 g (hH g hg)])
    (fun s hs g hg => h0 s hs.1.2.2 g (hH g hg))
    (αj * αi⁻¹) (αi * αj⁻¹) (by field_simp) A.val A⁻¹.val A.mul_inv (aj - ai) w
    (fun s hs => by
      have e1 := hαi s hs.2.2.1
      have e2 := hαj s hs.2.2.2
      have h1 := hne χi s
      have h2 : σC s αi ≠ 0 := (map_ne_zero _).2 hαi0
      have h3 := cyclotomicCharacter_padicComplex_ne_zero s
      simp only [characterRatioComplexPadic]
      rw [map_mul, map_inv₀, zpow_sub₀ h3]
      field_simp
      linear_combination αi * e2 - αj * e1)
    (fun s hs => hA s hs.1.2.1) hw g₀ (mul_ne_zero (hne χj g₀) (inv_ne_zero (hne χi g₀)))
    (fun u hu => by
      simp only [characterRatioComplexPadic]
      rw [chi_mul hj g₀ hg₀ u (hH u hu), chi_mul hi g₀ hg₀ u (hH u hu), map_mul, map_mul, mul_inv]
      ring)
    (fun u hu => by rw [hC.2.1 g₀ hg₀ u (hH u hu), Units.val_mul, Matrix.map_mul]) hB
    (-e).toNat e.toNat
    (fun l l' hl => by have := hpair l l' hl; omega)
    (by
      rw [he, characterRatioComplexPadic_eq, ← cI_epsL, ← map_zpow₀, ← map_mul]
      intro h1
      apply hc
      have h2 := (W.cI δ).injective (h1.trans (map_one _).symm)
      rw [Units.val_mul, Units.val_zpow_eq_zpow_val]
      have h3 : (χi g₀ : Qp p) ≠ 0 := (χi g₀).ne_zero
      field_simp at h2
      linear_combination -h2)
    (fun u hu => by
      rw [characterRatioComplexPadic_eq, ← cI_epsL, ← map_pow, ← map_pow, ← map_mul, ← map_resP, hbad u hu.1.1, map_zero])

end
end SemistableCompatibility.CharacterResultant
end
section

open Matrix PadicHodge PadicHodge.G SemistableCompatibility.ResultantDiscriminantPolynomials SemistableCompatibility.DiagonalCharacterDiscriminant
open Polynomial (X)

namespace SemistableCompatibility.CharacterEscapeEnumeration
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_enum {K M : Type*} [CommMonoid M] (R : Multiset K) (f : K → M) :
    ∃ γ : Fin (Multiset.card R) → K, (R.map f).prod = ∏ l, f (γ l) := by
  induction R using Multiset.induction_on with
  | empty =>
    have : IsEmpty (Fin (Multiset.card (0 : Multiset K))) := by rw [Multiset.card_zero]; infer_instance
    exact ⟨fun l => isEmptyElim l, by rw [Multiset.map_zero, Multiset.prod_zero, Fintype.prod_empty]⟩
  | cons a R ih =>
    obtain ⟨γ, hγ⟩ := ih
    refine ⟨fun l => Fin.cons (α := fun _ => K) a γ (Fin.cast (by simp) l), ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, hγ]
    rw [← Fintype.prod_equiv (finCongr (Multiset.card_cons a R).symm) (fun l => f (Fin.cons (α := fun _ => K) a γ l))
      _ (fun l => rfl), Fin.prod_univ_succ]
    simp

theorem split_fin {m : ℕ} (M : Matrix (Fin m) (Fin m) (Qp p)) :
    ∃ γ : Fin m → Qp p, M.charpoly = ∏ l, (X - Polynomial.C (γ l)) := by
  have hR : Multiset.card M.charpoly.roots = m := by
    rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨γ, hγ⟩ := exists_enum M.charpoly.roots (fun a => X - Polynomial.C a)
  refine ⟨fun l => γ (Fin.cast hR.symm l), ?_⟩
  rw [← Fintype.prod_equiv (finCongr hR) (fun l => X - Polynomial.C (γ l)) _ (fun l => by simp), ← hγ,
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (charpoly_monic M)
      IsAlgClosed.card_roots_eq_natDegree]

theorem isRoot_prod {m : ℕ} (γ : Fin m → Qp p) (l : Fin m) :
    (∏ l, (X - Polynomial.C (γ l))).IsRoot (γ l) := by
  rw [Polynomial.IsRoot.def, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp)

theorem good_concl {m : ℕ} {I : Type} (C : Matrix (Fin m) (Fin m) (Qp p)) (χ : I → (Qp p)ˣ) (ε : (Qp p)ˣ)
    (E₀ : ℕ) (hdisc : Nonempty I → charpolyDerivativeDet C ≠ 0)
    (hres : ∀ i j (e : ℤ), |e| ≤ E₀ → (i ≠ j ∨ e ≠ 0) →
      resP ((ε : Qp p) ^ (-e).toNat) ((ε : Qp p) ^ e.toNat * ((χ j : Qp p) * (χ i : Qp p)⁻¹)) C ≠ 0) :
    ∃ γ : Fin m → Qp p, C.charpoly = ∏ l, (X - Polynomial.C (γ l)) ∧
      ∀ i j l l' (e : ℤ), |e| ≤ E₀ → (i ≠ j ∨ l ≠ l' ∨ e ≠ 0) →
        (χ i : Qp p) * γ l ≠ ((ε ^ e * χ j : (Qp p)ˣ) : Qp p) * γ l' := by
  obtain ⟨γ, hγ⟩ := split_fin C
  refine ⟨γ, hγ, fun i j l l' e he hne heq => ?_⟩
  rw [Units.val_mul, Units.val_zpow_eq_zpow_val] at heq
  have hε : (ε : Qp p) ≠ 0 := ε.ne_zero
  have hi : (χ i : Qp p) ≠ 0 := (χ i).ne_zero
  have hj : (χ j : Qp p) ≠ 0 := (χ j).ne_zero
  by_cases hij : i ≠ j ∨ e ≠ 0
  · apply hres i j e he hij
    rw [resP_eq_zero_iff _ _ (pow_ne_zero _ hε) (mul_ne_zero (pow_ne_zero _ hε) (mul_ne_zero hj (inv_ne_zero hi)))]
    refine ⟨γ l, γ l', hγ ▸ isRoot_prod γ l, hγ ▸ isRoot_prod γ l', ?_⟩
    have he' : (e.toNat : ℤ) - ((-e).toNat : ℤ) = e := by omega
    rw [← he', zpow_sub₀ hε, zpow_natCast, zpow_natCast] at heq
    field_simp at heq ⊢
    linear_combination heq
  · push Not at hij
    obtain ⟨rfl, rfl⟩ := hij
    have hll : l ≠ l' := by tauto
    apply hdisc ⟨i⟩
    rw [charpolyDerivativeDet_eq_zero_iff]
    refine ⟨γ l, ?_⟩
    have hgl : γ l = γ l' := by
      simp only [zpow_zero, one_mul] at heq
      exact mul_left_cancel₀ hi heq
    rw [hγ, ← Nat.succ_le_iff, Polynomial.le_rootMultiplicity_iff (Polynomial.monic_prod_of_monic _ _
      fun l _ => Polynomial.monic_X_sub_C (γ l)).ne_zero]
    calc (X - Polynomial.C (γ l)) ^ 2 = ∏ k ∈ {l, l'}, (X - Polynomial.C (γ k)) := by
          rw [Finset.prod_pair hll, ← hgl, sq]
      _ ∣ ∏ k, (X - Polynomial.C (γ k)) := Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)

theorem char_escape {H U' : Subgroup (Γ p)} (hU'H : U' ≤ H)
    {χi χj : Γ p → (Qp p)ˣ} (hi : IsRepL H (dgL fun _ : Fin 1 => χi)) (hj : IsRepL H (dgL fun _ : Fin 1 => χj))
    (e : ℤ) (hyp : ∃ g ∈ U', g ∈ H ∧ χi g ≠ epsL g ^ e * χj g) (g₀ : Γ p) (hg₀ : g₀ ∈ H) :
    ∃ u ∈ U', χi (g₀ * u) ≠ epsL (g₀ * u) ^ e * χj (g₀ * u) := by
  have mu : ∀ {χ : Γ p → (Qp p)ˣ}, IsRepL H (dgL fun _ : Fin 1 => χ) → ∀ a ∈ H, ∀ b ∈ H,
      χ (a * b) = χ a * χ b := fun h a ha b hb => Units.ext (by rw [Units.val_mul]; exact chi_mul h a ha b hb)
  by_contra hc
  push Not at hc
  obtain ⟨g, hg, -, hne⟩ := hyp
  have h1 := hc 1 U'.one_mem
  rw [mul_one] at h1
  have h2 := hc g hg
  rw [mu hi g₀ hg₀ g (hU'H hg), mu hj g₀ hg₀ g (hU'H hg), cyclotomicCharacter_map_mul, mul_zpow, h1,
    mul_mul_mul_comm] at h2
  exact hne (mul_left_cancel h2)

end
end SemistableCompatibility.CharacterEscapeEnumeration
end
section

open Matrix MvPolynomial PadicHodge PadicHodge.G SemistableCompatibility.ResultantDiscriminantPolynomials SemistableCompatibility.BlockResultantEvaluation SemistableCompatibility.DiagonalCharacterDiscriminant

namespace SemistableCompatibility.ClosedDiscriminantResultant
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem continuousOn_ptGen_scalarBlockSum {m : ℕ} {S : Set (Γ p)} (e : Γ p → Qp p) (ψ : Γ p → Qp p) (Cm : Γ p → Matrix (Fin m) (Fin m) (Qp p))
    (he : ContinuousOn e S) (hψ : ContinuousOn ψ S) (hC : ContinuousOn Cm S) :
    ContinuousOn (fun g => ptGen (e g) (scalarBlockSum (ψ g) (Cm g))) S := by
  refine continuousOn_pi.2 fun o => ?_
  rcases o with _ | ⟨_ | k, _ | l⟩
  · exact he
  · exact hψ
  · exact continuousOn_const
  · exact continuousOn_const
  · exact (continuous_id.matrix_elem k l).comp_continuousOn hC

theorem continuousOn_ptGen_zero {m : ℕ} {S : Set (Γ p)} (Cm : Γ p → Matrix (Fin m) (Fin m) (Qp p)) (hC : ContinuousOn Cm S) :
    ContinuousOn (fun g => ptGen (0 : Qp p) (Cm g)) S := by
  refine continuousOn_pi.2 fun o => ?_
  rcases o with _ | ⟨k, l⟩
  · exact continuousOn_const
  · exact (continuous_id.matrix_elem k l).comp_continuousOn hC

theorem closed_disc {m : ℕ} {H U₁ : Subgroup (Γ p)} {C : LRep p m} (hC : IsRepL H C) (hU₁ : IsOpen (U₁ : Set (Γ p)))
    (hU₁H : U₁ ≤ H) : IsClosed {g | g ∈ U₁ ∧ charpolyDerivativeDet (C g).val = 0} := by
  have : ∀ g, charpolyDerivativeDet (C g).val = eval (ptGen (0 : Qp p) (C g).val) (genericDiscriminantPolynomial (Qp p) m) := fun g =>
    (eval_genericDiscriminantPolynomial (RingHom.id _) 0 _).symm
  simp only [this]
  exact SemistableCompatibility.ConjugatedRepresentationNearOne.closed_bad U₁ hU₁ _ ((SemistableCompatibility.ConjugatedRepresentationNearOne.cont_eval _).comp_continuousOn
    (continuousOn_ptGen_zero _ (hC.2.2.mono hU₁H)))

theorem closed_res {m : ℕ} {H U₁ : Subgroup (Γ p)} {C : LRep p m} (hC : IsRepL H C) (hU₁ : IsOpen (U₁ : Set (Γ p)))
    (hU₁H : U₁ ≤ H) {χi χj : Γ p → (Qp p)ˣ} (hi : IsRepL H (dgL fun _ : Fin 1 => χi))
    (hj : IsRepL H (dgL fun _ : Fin 1 => χj)) (e₁ e₂ : ℕ) :
    IsClosed {g | g ∈ U₁ ∧ resP ((epsL g : Qp p) ^ e₁) ((epsL g : Qp p) ^ e₂ * ((χj g : Qp p) * (χi g : Qp p)⁻¹))
      (C g).val = 0} := by
  have : ∀ g, resP ((epsL g : Qp p) ^ e₁) ((epsL g : Qp p) ^ e₂ * ((χj g : Qp p) * (χi g : Qp p)⁻¹)) (C g).val =
      eval (ptGen (epsL g : Qp p) (scalarBlockSum ((χj g : Qp p) * (χi g : Qp p)⁻¹) (C g).val)) (genericResultantPolynomial (Qp p) m e₁ e₂) :=
    fun g => (eval_genericResultantPolynomial (RingHom.id _) e₁ e₂ _ _ _).symm
  simp only [this]
  have heps : Continuous fun g : Γ p => (epsL g : Qp p) := by
    have := W.cont_eps (p := p) 1
    simpa using this
  have hψ : ContinuousOn (fun g => (χj g : Qp p) * (χi g : Qp p)⁻¹) U₁ :=
    ((chi_cont hj).mono hU₁H).mul (((chi_cont hi).mono hU₁H).inv₀ fun g _ => (χi g).ne_zero)
  exact SemistableCompatibility.ConjugatedRepresentationNearOne.closed_bad U₁ hU₁ _ ((SemistableCompatibility.ConjugatedRepresentationNearOne.cont_eval _).comp_continuousOn
    (continuousOn_ptGen_scalarBlockSum _ _ _ heps.continuousOn hψ (hC.2.2.mono hU₁H)))

end
end SemistableCompatibility.ClosedDiscriminantResultant
end
section

open Matrix PadicHodge PadicHodge.G SemistableCompatibility.ResultantDiscriminantPolynomials SemistableCompatibility.DiagonalCharacterDiscriminant

namespace SemistableCompatibility.GenericElementExistence
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def eOfIdx (E₀ : ℕ) (k : Fin (2 * E₀ + 1)) : ℤ := (k : ℤ) - E₀

theorem eOf_abs (E₀ : ℕ) (k : Fin (2 * E₀ + 1)) : |eOfIdx E₀ k| ≤ E₀ := by
  have := k.2
  unfold eOfIdx
  rw [abs_le]
  constructor <;> omega

theorem eOf_surj (E₀ : ℕ) (e : ℤ) (he : |e| ≤ E₀) : ∃ k, eOfIdx E₀ k = e := by
  rw [abs_le] at he
  refine ⟨⟨(e + E₀).toNat, by omega⟩, ?_⟩
  unfold eOfIdx
  simp only
  omega

theorem inj_w {S : Type} {I : S → Type} {a : ∀ s, I s → ℤ} {m : S → ℕ} {w : ∀ s, Fin (m s) → ℤ} {E₀ : ℕ}
    (hyp3 : ∀ s i j (e : ℤ) l l', |e| ≤ E₀ → l ≠ l' → a s i + w s l ≠ a s j + w s l' - e) (s : S) (i : I s) :
    Function.Injective (w s) := fun l l' h => by
  by_contra hl
  exact hyp3 s i i 0 l l' (by simp) hl (by rw [h]; ring)

theorem genericEigenvalueElement_holds : SemistableCompatibility.T.GenericEigenvalueElement p := by
  classical
  intro S _ I _ m H U χ C δ a w E₀ hUH hU hyp1 hyp2 hyp3
  have hHB : ∀ s, ∃ V : Subgroup (Γ p), IsOpen (V : Set (Γ p)) ∧ ∃ A : GL (Fin (m s)) ℂ_[p], ∀ g ∈ V,
      (C s g).val.map (W.cI (δ s)) * A.val.map (σC g) * diagonal (fun l => eC g ^ w s l) = A.val :=
    fun s => by obtain ⟨V, A, hV, hA⟩ := (hyp1 s).2.1; exact ⟨V, hV, A, hA⟩
  choose VC hVC A hA using hHB
  have hN := fun s => SemistableCompatibility.ConjugatedRepresentationNearOne.near_nhd (hyp1 s).1 (δ s) (A s).val (A s)⁻¹.val (A s).inv_mul
  choose VN hVN hVNH hVN' using hN
  let U₁ := U ⊓ ⨅ s, VN s
  have hU₁ : IsOpen (U₁ : Set (Γ p)) := by
    have h : ((⨅ s, VN s : Subgroup (Γ p)) : Set (Γ p)) = ⋂ s, (VN s : Set (Γ p)) := Subgroup.coe_iInf
    have h2 : IsOpen ((⨅ s, VN s : Subgroup (Γ p)) : Set (Γ p)) := h ▸ isOpen_iInter_of_finite hVN
    exact hU.inter h2
  have hU₁H : U₁ ≤ H := inf_le_left.trans hUH
  have hU₁N : ∀ g ∈ U₁, ∀ s, g ∈ VN s := fun g hg s => (Subgroup.mem_iInf.1 hg.2) s
  let ψ : ∀ s, I s → I s → Γ p → Qp p := fun s i j g => (χ s j g : Qp p) * (χ s i g : Qp p)⁻¹
  let Z : S ⊕ (Σ s, I s × I s × Fin (2 * E₀ + 1)) → Set (Γ p)
    | Sum.inl s => if Nonempty (I s) then {g | g ∈ U₁ ∧ charpolyDerivativeDet (C s g).val = 0} else ∅
    | Sum.inr ⟨s, i, j, k⟩ => if (i ≠ j ∨ eOfIdx E₀ k ≠ 0) then {g | g ∈ U₁ ∧
        resP ((epsL g : Qp p) ^ (-eOfIdx E₀ k).toNat) ((epsL g : Qp p) ^ (eOfIdx E₀ k).toNat * ψ s i j g)
          (C s g).val = 0} else ∅
  have hZ : ∀ k, IsClosed (Z k) := by
    rintro (s | ⟨s, i, j, k⟩)
    · simp only [Z]
      split_ifs
      · exact SemistableCompatibility.ClosedDiscriminantResultant.closed_disc (hyp1 s).1 hU₁ hU₁H
      · exact isClosed_empty
    · simp only [Z]
      split_ifs
      · exact SemistableCompatibility.ClosedDiscriminantResultant.closed_res (hyp1 s).1 hU₁ hU₁H ((hyp1 s).2.2 i).1 ((hyp1 s).2.2 j).1 _ _
      · exact isClosed_empty
  by_contra hno
  have hcov : (U₁ : Set (Γ p)) ⊆ ⋃ k ∈ (Finset.univ : Finset _), Z k := by
    intro g hg
    by_contra hgZ
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, not_exists] at hgZ
    apply hno
    refine ⟨g, hg.1, fun s => SemistableCompatibility.CharacterEscapeEnumeration.good_concl (C s g).val (fun i => χ s i g) (epsL g) E₀
      (fun hI hd => hgZ (Sum.inl s) ?_) (fun i j e he hij hr => ?_)⟩
    · simp only [Z, if_pos hI]
      exact ⟨hg, hd⟩
    · obtain ⟨k, rfl⟩ := eOf_surj E₀ e he
      apply hgZ (Sum.inr ⟨s, i, j, k⟩)
      simp only [Z, if_pos hij]
      exact ⟨hg, hr⟩
  obtain ⟨k, -, g₀, hg₀, U', hU', hU'1, hsub⟩ := SemistableCompatibility.CosetInClosedCover.coset_of_cover Finset.univ Z hZ U₁ hU₁ hcov
  have hU'H : U' ≤ H := hU'1.trans hU₁H
  rcases k with s | ⟨s, i, j, k⟩
  · have h1 := hsub 1 U'.one_mem
    simp only [Z] at h1 hsub
    split_ifs at h1 hsub with hI
    · obtain ⟨i⟩ := hI
      exact SemistableCompatibility.DiagonalCharacterDiscriminant.disc_placeRepresentatives (hyp1 s).1 (δ s) (w s) (inj_w hyp3 s i) (VC s) (hVC s) (A s) (hA s) U' hU'
        hU'H g₀ (hU₁H hg₀) (hVN' s g₀ (hU₁N g₀ hg₀ s)) (fun u hu => (hsub u hu).2)
    · exact h1
  · have h1 := hsub 1 U'.one_mem
    simp only [Z] at h1 hsub
    split_ifs at h1 hsub with hij
    · obtain ⟨u₁, hu₁, hc⟩ := SemistableCompatibility.CharacterEscapeEnumeration.char_escape hU'H ((hyp1 s).2.2 i).1 ((hyp1 s).2.2 j).1 (eOfIdx E₀ k)
        (hyp2 s i j _ (eOf_abs E₀ k) hij U' hU') g₀ (hU₁H hg₀)
      have hg₁ : g₀ * u₁ ∈ U₁ := U₁.mul_mem hg₀ (hU'1 hu₁)
      exact SemistableCompatibility.CharacterResultant.res_placeRepresentatives (hyp1 s).1 (δ s) (w s) (inj_w hyp3 s i) (VC s) (hVC s) (A s) (hA s) (χ s i)
        (χ s j) ((hyp1 s).2.2 i).1 ((hyp1 s).2.2 j).1 (a s i) (a s j) ((hyp1 s).2.2 i).2 ((hyp1 s).2.2 j).2
        (eOfIdx E₀ k) (fun l l' hl => hyp3 s i j _ l l' (eOf_abs E₀ k) hl) U' hU' hU'H (g₀ * u₁) (hU₁H hg₁)
        (hVN' s _ (hU₁N _ hg₁ s)) (fun h => hc (Units.ext h))
        (fun u hu => by rw [mul_assoc]; exact (hsub _ (U'.mul_mem hu₁ hu)).2)
    · exact h1

end
end SemistableCompatibility.GenericElementExistence
end
section

namespace SemistableCompatibility

theorem htz (p : ℕ) [Fact p.Prime] : SemistableCompatibility.T.HodgeCocharacterZariskiStable p := SemistableCompatibility.HodgeTateZariskiConjugation.hodgeCocharacterZariskiStable_holds

theorem genericEigenvalueElement_holds₂ (p : ℕ) [Fact p.Prime] : SemistableCompatibility.T.GenericEigenvalueElement p := SemistableCompatibility.GenericElementExistence.genericEigenvalueElement_holds

end SemistableCompatibility
end
