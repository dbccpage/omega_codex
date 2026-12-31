import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Rosati.WeilPairingDefs
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange
import Gln.Results.Clauses.AbelianVarieties.WeilPairing.RiemannForm
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.ClosedSubgroups
import Gln.Results.Clauses.AbelianVarieties.WeilPairing.Pullback
import Gln.Results.Clauses.AbelianVarieties.WeilPairing.RiemannFormFunctoriality
import Gln.Results.Clauses.AbelianVarieties.TateModules.Coordinates

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Rosati
open CategoryTheory AlgebraicGeometry MonObj Matrix MainClauses.AbelianCuspForms

namespace Polarised

theorem cyclotomic {k : Type} [Field k] {ℓ : ℕ} [Fact ℓ.Prime] {ζ : ℕ → k} (hζ : IsRootSystem ℓ ζ) (τ : k ≃+* k)
    (m d : ℕ) (h : ‖((cyclotomicCharacter k ℓ τ : ℤ_[ℓ]) : ℚ_[ℓ]) - d‖ ≤ ‖(ℓ : ℚ_[ℓ]) ^ m‖) : τ (ζ m) = ζ m ^ d := by
  have _ (i : ℕ) : HasEnoughRootsOfUnity k (ℓ ^ i) := ⟨⟨_, (hζ i).1⟩, rootsOfUnity.isCyclic _ _⟩
  have h' : ‖(cyclotomicCharacter k ℓ τ : ℤ_[ℓ]) - d‖ ≤ (ℓ : ℝ) ^ (-m : ℤ) := by
    rw [PadicInt.norm_def, ← WeilPairingPoints.norm_ell_pow]
    simpa using h
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast,
    sub_eq_zero] at h'
  rw [cyclotomicCharacter.spec ℓ τ _ (hζ m).1.pow_eq_one, h', ZMod.val_natCast]
  exact (pow_eq_pow_mod d (hζ m).1.pow_eq_one).symm

theorem form_iso {k : Type} [Field k] [IsAlgClosed k] {A : AbelianVariety k} {ℓ n : ℕ} [Fact ℓ.Prime]
    {S : Coord ℓ n A.Pt} {ζ : ℕ → k} {𝓛 𝓜 : A.X.left.Modules} {Ψ : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (hℓ : (ℓ : k) ≠ 0)
    (hζ : IsRootSystem ℓ ζ) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (e : 𝓜 ≅ 𝓛) (h : IsForm A S 𝓜 ζ Ψ) :
    IsForm A S 𝓛 ζ Ψ := by
  have := (form_functor pairing_pull form k A ℓ n S ζ 𝓜 Ψ hℓ hζ ((tensor_pow _ 𝓛).2 𝓜 ⟨e⟩ h𝓛) h).2.1 1 𝓛
    ⟨e.symm ≪≫ (Scheme.Modules.tensorPowOneIso 𝓜).symm⟩
  rwa [one_smul] at this

variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : AbelianVariety K} {B : AbelianVariety L}
  {pr : B.X.left ⟶ A.X.left}

theorem semilinear (h : IsBaseChange (algebraMap K L) A.X B.X pr) (τ : L ≃+* L) (s : B.X.left ⟶ B.X.left)
    (h1 : s ≫ pr = pr) (h2 : s ≫ B.X.hom = B.X.hom ≫ spec (τ : L →+* L)) : IsSemilinear τ B B s where
  comm := h2
  mul T t t' a b a' b' ha hb := by
    have ht : t' = t ≫ spec (τ : L →+* L) := by
      have e1 : a'.left ≫ B.X.hom = t' := Over.w a'
      have e2 : a.left ≫ B.X.hom = t := Over.w a
      rw [← e1, ← e2, Category.assoc, ← h2, ← Category.assoc]
      exact congrArg (· ≫ B.X.hom) ha
    have c : ∀ (x : Over.mk t ⟶ B.X) (x' : Over.mk t' ⟶ B.X), x'.left = x.left ≫ s → x.left ≫ pr = x'.left ≫ pr :=
      fun x x' hx => ((congrArg (· ≫ pr) hx).trans ((Category.assoc _ _ _).trans (congrArg (x.left ≫ ·) h1))).symm
    have hu : t ≫ spec (algebraMap K L) = t' ≫ spec (algebraMap K L) := by
      have e1 : a'.left ≫ B.X.hom = t' := Over.w a'
      have e2 : a.left ≫ B.X.hom = t := Over.w a
      have e3 := congrArg (· ≫ A.X.hom) (c a a' ha)
      simp only [Category.assoc, h.isPullback.w] at e3
      exact (congrArg (· ≫ _) e2).symm.trans ((Category.assoc _ _ _).trans (e3.trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e1))))
    refine h.isPullback.hom_ext ?_ ?_
    · have e1 := h.mul_left (Over.mk t') (Over.mk (t ≫ spec (algebraMap K L))) (𝟙 T) ((Category.id_comp _).trans hu)
        a' b' (h.down a) (h.down b) ((Category.id_comp _).trans (c a a' ha)) ((Category.id_comp _).trans (c b b' hb))
      exact (e1.symm.trans (Category.id_comp _)).trans ((h.mul (Over.mk t) a b _ _ rfl rfl).trans
        ((Category.assoc _ _ _).trans (congrArg ((a * b).left ≫ ·) h1)).symm)
    · have e1 : (a' * b').left ≫ B.X.hom = t' := Over.w _
      have e2 : (a * b).left ≫ B.X.hom = t := Over.w _
      refine e1.trans (ht.trans ?_)
      rw [Category.assoc, h2, ← Category.assoc, e2]

end Polarised

theorem polarised (hF : StFormPull) (hI : StAmpleInvariant) : StPolarised := by
  intro K _ _ A B pr h
  obtain ⟨𝓛, h𝓛, hinv⟩ := hI K A B pr h
  refine ⟨𝓛, h𝓛, fun ℓ n _ ρ S => ?_⟩
  obtain ⟨T₀, e, he, hρ⟩ := (coordinates K ℓ A).2 _ ρ S
  have hid : spec (algebraMap (AlgebraicClosure K) (AlgebraicClosure K)) = 𝟙 _ := Spec.map_id _
  obtain ⟨u, hu⟩ : ∃ u : B.Pt ≃* A.BarPt, ∀ y, (u y).left = y.left ≫ pr :=
    h.points (specAlong (algebraMap _ _)) (spec (algebraMap K _))
      ((Category.id_comp _).symm.trans (congrArg (· ≫ _) hid.symm))
  let T : Coord ℓ T₀.N B.Pt :=
    { p := u.symm.toMonoidHom.comp T₀.p
      ker := fun x => (u.symm.map_eq_one_iff).trans (T₀.ker x)
      range := fun y => by
        have := T₀.range (u y)
        simp only [← map_pow, MulEquiv.map_eq_one_iff] at this
        rw [← this]
        exact exists_congr fun x => u.symm_apply_eq }
  have hT : ∀ x, (T.p x).left ≫ pr = (T₀.p x).left := fun x =>
    (hu _).symm.trans (congrArg Over.Hom.left (u.apply_symm_apply _))
  have hℓ : (ℓ : AlgebraicClosure K) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero
  obtain ⟨⟨ζ, hζ⟩, H⟩ := form _ ℓ hℓ
  obtain ⟨⟨Ψ, hΨ, huniq⟩, hskew⟩ := H B _ T 𝓛 ζ h𝓛.1 hζ
  refine ⟨_, T, e, ζ, Ψ, fun a => by rw [hT, he], hζ, hΨ, hskew Ψ hΨ, fun σ a b => ?_⟩
  obtain ⟨-, s, hs, -⟩ := conjugate K _ A B pr h
  obtain ⟨s1, s2⟩ := (hs σ _).1 rfl
  obtain ⟨i⟩ := hinv σ _ s1 s2
  have hcancel : ∀ x, (T₀.ρ σ⁻¹).val *ᵥ (T₀.ρ σ).val *ᵥ x = x := fun x => by
    rw [mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, one_mulVec]
  have hcancel' : ∀ x, (T₀.ρ σ).val *ᵥ (T₀.ρ σ⁻¹).val *ᵥ x = x := fun x => by
    rw [mulVec_mulVec, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, one_mulVec]
  have hw : ∀ y : B.Pt, y.left ≫ B.X.hom = 𝟙 (Spec (.of (AlgebraicClosure K))) := fun y => (Over.w y).trans hid
  have key := hF _ σ.toRingEquiv B B (s σ) 𝓛 ℓ _ _ T T ζ Ψ (T₀.ρ σ⁻¹).val (Weights.Statement.χ ℓ σ)
    (Polarised.semilinear h _ _ s1 s2) hζ (PadicInt.norm_le_one _) (Polarised.cyclotomic hζ _)
    (fun x => h.isPullback.hom_ext
      (by
        have e1 := T₀.gal σ ((T₀.ρ σ⁻¹).val *ᵥ x)
        rw [hcancel', ← hT, ← hT] at e1
        exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) s1)).trans (e1.trans (Category.assoc _ _ _).symm))
      (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) s2)).trans (((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (hw _)).trans (Category.id_comp _))).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hw _)).trans (Category.comp_id _))).symm))) hΨ
  have hEq := huniq _ (Polarised.form_iso hℓ hζ h𝓛.1 i key)
  rw [hρ, hρ]
  conv_lhs => rw [← hEq]
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, ← mulVec_mulVec, hcancel, dotProduct_mulVec,
    vecMul_transpose, hcancel]

end AbelianMotives.ClassicalResults₂.Rosati
