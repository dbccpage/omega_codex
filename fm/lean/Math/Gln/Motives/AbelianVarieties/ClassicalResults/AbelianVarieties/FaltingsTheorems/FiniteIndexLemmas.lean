import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.TateModuleCoordinates
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.WeilPairing.BettiCoordinates
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Chow
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.HomomorphismLatticeLinear
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.GroupLaws
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.TorsionPointsShort
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.ComplexTorusLattice
import Gln.Results.Clauses.AbelianVarieties.TateModules.Coordinates

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.FaltingsTheorems
open ShtukaTheory.Abelian Matrix CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj
open AppellHumbert₂ (E Period lat)
open SiegelFamily (Frame)
open VersalFamily (sp AV Fibre Unif cpt)
open MainClauses.AbelianCuspForms (IsBaseChange AbelianScheme GaloisGroup Coord)
open PeriodTheorem

namespace Bar
variable {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ}

theorem coord_equiv {n n' : ℕ} {M : Type} [Group M] (T : Coord ℓ n M) (T' : Coord ℓ n' M) :
    ∃ e : (Fin n → ℚ_[ℓ]) ≃ₗ[ℚ_[ℓ]] (Fin n' → ℚ_[ℓ]), ∀ x, T'.p (.ofAdd (e x)) = T.p (.ofAdd x) := by
  have key : ∀ {n n' : ℕ} (T : Coord ℓ n M) (T' : Coord ℓ n' M) F F', T.Induces T' (MonoidHom.id M) F →
      T'.Induces T (MonoidHom.id M) F' → F' * F = 1 := fun T T' F F' h h' =>
    (MainClauses.AbelianCuspForms.lift ℓ _ _ M M T T (.id M)).1.unique (fun x => by rw [← mulVec_mulVec, h', h]; rfl) fun x => by
      rw [one_mulVec]; rfl
  obtain ⟨F, h, -⟩ := (MainClauses.AbelianCuspForms.lift ℓ _ _ M M T T' (.id M)).1
  obtain ⟨F', h', -⟩ := (MainClauses.AbelianCuspForms.lift ℓ _ _ M M T' T (.id M)).1
  refine ⟨LinearEquiv.ofLinearMap (toLin' F) (toLin' F') ?_ ?_, h⟩
  · rw [← toLin'_mul, key T' T F' F h' h, toLin'_one]
  · rw [← toLin'_mul, key T T' F F' h h', toLin'_one]

theorem betti {K : Type} [Field K] [NumberField K] {A : AV K} {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V]
    {ρ : Representation ℚ_[ℓ] (GaloisGroup K) V} (S : MainClauses.AbelianCuspForms.TateModule A ρ) (κ : AlgebraicClosure K →+* ℂ) {B : AV ℂ}
    {pr : B.X.left ⟶ A.X.left} (h : IsBaseChange (κ.comp (algebraMap K _)) A.X B.X pr) (T : Coord ℓ (g + g) B.Pt) :
    ∃ e : V ≃ₗ[ℚ_[ℓ]] (HomologyBasisIndex g → ℚ_[ℓ]), ∀ v, (cpt T (e v)).left ≫ pr = sp κ ≫ (S.point v).left := by
  obtain ⟨T₀, e₀, h₀, -⟩ := (MainClauses.AbelianCuspForms.coordinates K ℓ A).2 V ρ S
  obtain ⟨em, inj, hem, onto⟩ := MainClauses.AbelianCuspForms.torsion_points MainClauses.AbelianCuspForms.count MainClauses.AbelianCuspForms.dimension K ℂ κ A
  obtain ⟨d, hd⟩ := h.points (MainClauses.AbelianCuspForms.specAlong (algebraMap ℂ ℂ)) (sp (κ.comp (algebraMap K _)))
    (Spec.map_comp (CommRingCat.ofHom (κ.comp (algebraMap K _))) (CommRingCat.ofHom (algebraMap ℂ ℂ)))
  let m : A.BarPt →* B.Pt := d.symm.toMonoidHom.comp em
  have minj : Function.Injective m := d.symm.injective.comp inj
  let T₁ : Coord ℓ T₀.N B.Pt := ⟨m.comp T₀.p, fun x => (map_eq_one_iff m minj).trans (T₀.ker x), fun y => by
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨k, hk⟩ := (T₀.range _).1 ⟨x, rfl⟩
      exact ⟨k, by rw [MonoidHom.comp_apply, ← map_pow, hk, map_one]⟩
    · rintro ⟨k, hk⟩
      obtain ⟨z, hz⟩ := onto (d y) (ℓ ^ k) (pow_pos (Fact.out : ℓ.Prime).pos k) (by rw [← map_pow, hk, map_one])
      have e : m z = y := d.symm_apply_eq.2 hz
      obtain ⟨x, rfl⟩ := (T₀.range z).2 ⟨k, minj (by rw [map_pow, e, hk, map_one])⟩
      exact ⟨x, e⟩⟩
  obtain ⟨e₁, h₁⟩ := coord_equiv T₁ T
  refine ⟨e₀.trans (e₁.trans (LinearEquiv.funCongrLeft ℚ_[ℓ] ℚ_[ℓ] finSumFinEquiv)), fun v => ?_⟩
  have : cpt T (e₁ (e₀ v) ∘ finSumFinEquiv) = d.symm (em (S.point v)) := by
    rw [VersalFamily.TateModuleCoords.cpt_comp, h₁, h₀]; rfl
  refine (congrArg (fun y : B.Pt => y.left ≫ pr) this).trans ?_
  exact (hd _).symm.trans ((congrArg (·.left) (d.apply_symm_apply _)).trans (hem _))

theorem same_symm {I : Type} {P Q : I → ℂ} : Same P Q → Same Q P := by
  rintro ⟨h, c, rfl⟩
  have hc : c ≠ 0 := fun k => h (by rw [k, zero_smul])
  exact ⟨fun k => h (by rw [k, smul_zero]), c⁻¹, by rw [inv_smul_smul₀ hc]⟩

theorem same_trans {I : Type} {P Q R : I → ℂ} : Same P Q → Same Q R → Same P R := by
  rintro ⟨h, c, rfl⟩ ⟨-, c', rfl⟩
  exact ⟨h, c * c', (mul_smul _ _ _).symm⟩

theorem div_mulVec {k : Type} [Field k] (f : Mx g ℤ) (a : HomologyBasisIndex g → ℤ) (N : k) :
    (intMat k f *ᵥ fun i => (a i : k) / N) = fun i => ((f *ᵥ a) i : k) / N := by
  funext i
  simp only [mulVec, dotProduct, map_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div, mul_div_assoc]

theorem exists_near (y : HomologyBasisIndex g → ℚ_[ℓ]) (j : ℕ) (h : ∀ i, ‖(ℓ ^ j • y) i‖ ≤ 1) :
    ∃ (a : HomologyBasisIndex g → ℤ) (z : HomologyBasisIndex g → ℤ_[ℓ]), y = (fun i => (a i : ℚ_[ℓ]) / ℓ ^ j) + fun i => (z i : ℚ_[ℓ]) := by
  have hl : (ℓ : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  obtain ⟨t, ht⟩ : ∃ t : HomologyBasisIndex g → ℤ_[ℓ], ∀ i, (t i : ℚ_[ℓ]) = (ℓ ^ j • y) i := ⟨fun i => ⟨_, h i⟩, fun _ => rfl⟩
  choose w hw using fun i => Ideal.mem_span_singleton'.1 (PadicInt.appr_spec j (t i))
  refine ⟨fun i => PadicInt.appr (t i) j, w, funext fun i => ?_⟩
  have k := congrArg (fun t : ℤ_[ℓ] => (t : ℚ_[ℓ])) (hw i)
  simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, PadicInt.coe_sub] at k
  have k' : (t i : ℚ_[ℓ]) = ℓ ^ j * y i := by simp [ht]
  simp only [Pi.add_apply, Int.cast_natCast]
  field_simp
  linear_combination -k - k'

theorem toQ_int (f : Mx g ℤ) : toQ (intMat ℤ_[ℓ] f) = intMat ℚ_[ℓ] f := by
  ext i j
  exact PadicInt.coe_intCast (f i j)

theorem intertwine {n d : ℕ} {F : Frame g n d} {Ω : Period g} {f : Mx g ℤ} {L : E g →L[ℂ] E g} (hL : IsHom Ω F.Ω f L) {σ : Aut}
    (inj : ∀ v w, Same (F.θ v) (F.θ w) → ∃ a, v = w + lat F.Ω a) (ex : ∀ j : ℕ, ∃ u, Acts F σ (ℓ ^ j) u) {r : Mx g ℤ_[ℓ]}
    (hr : IsLim F σ r) (G : Mx g ℚ_[ℓ]) (int : ∀ (a : HomologyBasisIndex g → ℤ) i, ‖(G *ᵥ fun i => (a i : ℚ_[ℓ])) i‖ ≤ 1)
    (cj : ∀ (a a' : HomologyBasisIndex g → ℤ) (j : ℕ), ‖(G *ᵥ fun i => (a i : ℚ_[ℓ]) / ℓ ^ j) - fun i => (a' i : ℚ_[ℓ]) / ℓ ^ j‖ ≤ 1 →
      IsGaloisConjugatePoint F σ (L (Ω fun i => a i / ℓ ^ j)) (L (Ω fun i => a' i / ℓ ^ j))) :
    toQ r * intMat ℚ_[ℓ] f = intMat ℚ_[ℓ] f * G := by
  have hl : (ℓ : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  have hl' : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  have main : ∀ (a : HomologyBasisIndex g → ℤ) (j : ℕ) i,
      ‖((toQ r * intMat ℚ_[ℓ] f - intMat ℚ_[ℓ] f * G) *ᵥ fun i => (a i : ℚ_[ℓ]) / ℓ ^ j) i‖ ≤ 1 := fun a j i => by
    have e₀ : (ℓ ^ j • fun i => (a i : ℚ_[ℓ]) / ℓ ^ j) = fun i => (a i : ℚ_[ℓ]) := by
      funext i
      simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]
      field_simp
    obtain ⟨a', z, hz⟩ := exists_near (G *ᵥ fun i => (a i : ℚ_[ℓ]) / ℓ ^ j) j fun i => by
      rw [← mulVec_smul, e₀]; exact int a i
    have c₁ := cj a a' j (by
      rw [hz, add_sub_cancel_left]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (z i).2)
    rw [hL, hL, div_mulVec, div_mulVec] at c₁
    obtain ⟨u, hu⟩ := ex j
    obtain ⟨w, hw⟩ := hr j u hu
    have c₂ := hu (f *ᵥ a)
    simp only [IsGaloisConjugatePoint, PeriodTheorem.fr, Nat.cast_pow] at c₁ c₂
    obtain ⟨c, hc⟩ := inj _ _ (same_trans (same_symm c₂) c₁)
    rw [lat, ← map_add] at hc
    have hc' : ∀ i, (u *ᵥ f *ᵥ a) i = (f *ᵥ a') i + ℓ ^ j * c i := fun i => by
      have := congrFun (F.Ω.injective hc) i
      simp only [Pi.add_apply] at this
      field_simp at this
      exact_mod_cast this
    have e₁ : toQ r = intMat ℚ_[ℓ] u + ℓ ^ j • toQ w := by
      rw [hw, ← toQ_int]
      exact ((PadicInt.Coe.ringHom (p := ℓ)).mapMatrix.map_add _ _).trans
        (congrArg (_ + ·) (map_nsmul (PadicInt.Coe.ringHom (p := ℓ)).mapMatrix _ _))
    have e₂ : (ℓ ^ j • fun i => ((f *ᵥ a) i : ℚ_[ℓ]) / ℓ ^ j) = fun i => ((f *ᵥ a) i : ℚ_[ℓ]) := by
      funext i
      simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]
      field_simp
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hz, mulVec_add, div_mulVec, div_mulVec, e₁, add_mulVec, div_mulVec,
      smul_mulVec, ← mulVec_smul, e₂, ← toQ_int f]
    have n₁ := VersalFamily.TateModuleCoords.norm_mulVec w (b := fun i => ((f *ᵥ a) i : ℚ_[ℓ])) (fun i => Padic.norm_int_le_one _) i
    have n₂ := VersalFamily.TateModuleCoords.norm_mulVec (intMat ℤ_[ℓ] f) (b := fun i => (z i : ℚ_[ℓ])) (fun i => (z i).2) i
    have e₃ : ∀ s t : ℚ_[ℓ], (((u *ᵥ f *ᵥ a) i : ℤ) : ℚ_[ℓ]) / ℓ ^ j + s - ((((f *ᵥ a') i : ℤ) : ℚ_[ℓ]) / ℓ ^ j + t) =
        (c i + s) + -t := fun s t => by
      rw [hc']
      push_cast
      field_simp
      ring
    refine (congrArg norm (e₃ _ _)).le.trans ((Padic.nonarchimedean _ _).trans (max_le ?_ ?_))
    · exact (Padic.nonarchimedean _ _).trans (max_le (Padic.norm_int_le_one _) n₁)
    · rw [norm_neg]; exact n₂
  rw [← sub_eq_zero]
  ext i k
  refine VersalFamily.TateModuleCoords.eq_zero_of_norm_div fun j => le_of_eq_of_le (congrArg norm ?_) (main (Pi.single k 1) j i)
  simp [mulVec, dotProduct, Pi.single_apply, ite_div, div_eq_mul_inv]

theorem pull {Ω Ω' : Period g} {f M : Mx g ℤ} {L : E g →L[ℂ] E g} (hL : IsHom Ω Ω' f L) (hf : f.det ≠ 0) (hM : M ∈ ends Ω') :
    f.adjugate * M * f ∈ ends Ω := by
  obtain ⟨N, hN⟩ := hM
  have mul : ∀ a b : Mx g ℤ, intMat ℝ (a * b) = intMat ℝ a * intMat ℝ b := fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  have sm : intMat ℝ (f.det • (1 : Mx g ℤ)) = f.det • 1 :=
    (map_zsmul (Int.castRingHom ℝ).mapMatrix _ _).trans (congrArg _ (map_one _))
  have inj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
    obtain ⟨a, rfl⟩ := Ω.surjective v
    rw [hL, map_eq_zero_iff _ Ω'.injective] at hv
    have := congrArg (intMat ℝ f.adjugate *ᵥ ·) hv
    simp only [mulVec_mulVec, ← mul, adjugate_mul, sm, smul_mulVec, one_mulVec, mulVec_zero] at this
    rw [(smul_eq_zero.1 this).resolve_left hf, map_zero]
  let e := (LinearEquiv.ofInjectiveEndo L.toLinearMap inj).toContinuousLinearEquiv
  refine ⟨f.det • (e.symm : E g →L[ℂ] E g) ∘L N ∘L L, fun a => inj ?_⟩
  have : ∀ v, L (e.symm v) = v := e.apply_symm_apply
  rw [hL, mulVec_mulVec, ← mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_adjugate, Matrix.mul_assoc, mul, sm, smul_mul_assoc,
    Matrix.one_mul, smul_mulVec, map_zsmul, mul, ← mulVec_mulVec, ← hN, ← hL]
  change L (f.det • e.symm (N (L (Ω a)))) = _
  rw [map_zsmul, this]

end Bar
end AbelianMotives.ClassicalResults₂.FaltingsTheorems
