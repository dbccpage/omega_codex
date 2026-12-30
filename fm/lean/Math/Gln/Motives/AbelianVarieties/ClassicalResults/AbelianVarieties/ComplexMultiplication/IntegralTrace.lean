import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.ComplexMultiplication.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.Properties.Basic
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.WeilPairing.ReductionSymplectic
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.TateModule.FrobeniusSemisimple

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.ComplexMultiplication
open CategoryTheory AlgebraicGeometry MonObj Matrix Polynomial
open ShtukaTheory.Abelian (HomologyBasisIndex Qbar GalQ intMat)
open MainClauses.AbelianCuspForms (Coord)
open VersalFamily (AV Fibre Univ Choice Moves cpt sp toAbelianScheme E)
open VersalFamily.TateModuleReductionWeilPairing (sp_comp ext_of_injective pt_injective)

namespace RelativeFrobeniusTrace
variable {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ}

theorem coe_mul (A B : Mx g ℤ_[ℓ]) : (A * B).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) = A.map (↑) * B.map (↑) :=
  Matrix.map_mul (f := PadicInt.Coe.ringHom (p := ℓ))

theorem cast_mulVec {K : Type} [Field K] (u : Mx g ℤ) (a : HomologyBasisIndex g → ℤ) (c : K) :
    (fun i => ((u *ᵥ a) i : K) / c) = intMat K u *ᵥ fun i => (a i : K) / c := funext fun i => by
  simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc, add_div]

theorem trace_int {k : Type} [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (hℓ : (ℓ : k) ≠ 0) (B : AV k)
    (hg : SmoothOfRelativeDimension g B.X.hom) (S : Coord ℓ (g + g) B.Pt) (α : B.X ⟶ B.X) (hα : IsMonHom α) (M : Mx g ℤ_[ℓ])
    (hM : ∀ a, cpt S (M.map (↑) *ᵥ a) = cpt S a ≫ α) : ∃ t : ℤ, M.trace = t := by
  have hF : S.Induces S (· ≫ α) (reindex finSumFinEquiv finSumFinEquiv (M.map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]))) := fun x => by
    obtain ⟨a, rfl⟩ : ∃ a : HomologyBasisIndex g → ℚ_[ℓ], a ∘ finSumFinEquiv.symm = x :=
      ⟨x ∘ finSumFinEquiv, by rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]⟩
    rw [reindex_apply, submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    exact hM a
  obtain ⟨P, -, -, hP⟩ := charpoly_holds _ p B g α hg hα
  have h := (hP ℓ _ S _ hℓ hF).1
  rw [charpoly_reindex] at h
  have h' : M.charpoly = P.map (Int.castRingHom _) := by
    refine Polynomial.map_injective (PadicInt.Coe.ringHom (p := ℓ)) Subtype.val_injective ?_
    rw [← charpoly_map, Polynomial.map_map, RingHom.eq_intCast' ((PadicInt.Coe.ringHom (p := ℓ)).comp (Int.castRingHom _))]
    exact h
  rcases isEmpty_or_nonempty (HomologyBasisIndex g) with _ | _
  · exact ⟨0, by simp [Matrix.trace]⟩
  · exact ⟨-P.coeff (Fintype.card (HomologyBasisIndex g) - 1), by rw [trace_eq_neg_charpoly_coeff, h', coeff_map, Int.cast_neg]; rfl⟩

variable {d : ℕ} {U : Univ g d} {ζ : ℕ → Qbar} {ε : ℤ} (C : Choice ℓ U ζ ε) {O : ValuationSubring Qbar} {α α' : U.R →+* O}
  {φ φ' : U.R →+* Qbar} {k : Type} [Field k] {h : O →+* k} {F : Fibre (toAbelianScheme U.𝒜) (h.comp α)} {F' : Fibre (toAbelianScheme U.𝒜) (h.comp α')}
  {T : Coord ℓ (g + g) F.B.Pt} {T' : Coord ℓ (g + g) F'.B.Pt}

theorem gal_red {σ : GalQ} {s : O →+* O} {τ : k →+* k} (e₁ : (algebraMap O Qbar).comp s = (σ : Qbar →+* Qbar).comp (algebraMap O Qbar))
    (e₂ : h.comp s = τ.comp h) (hT : Moves α (algebraMap O Qbar) h (C.fq φ) F (C.tate φ) T)
    (hT' : Moves α' (algebraMap O Qbar) h (C.fq ((σ : Qbar →+* Qbar).comp φ)) F' (C.tate _) T') {M : Mx g ℤ_[ℓ]} (hM : C.IsGal σ φ M) (a) :
    F'.pt (cpt T' (M.map (↑) *ᵥ a)) = sp τ ≫ F.pt (cpt T a) := by
  obtain ⟨y, -, hy₁, hy₂⟩ := hT a
  obtain ⟨z, -, hz₁, hz₂⟩ := hT' (M.map (↑) *ᵥ a)
  have t' : sp (algebraMap O Qbar) ≫ z = sp (σ : Qbar →+* Qbar) ≫ sp (algebraMap O Qbar) ≫ y := by
    rw [← hy₁, ← hz₁]; exact hM a
  have e : z = sp s ≫ y := ext_of_injective (toAbelianScheme U.𝒜) (algebraMap O Qbar) Subtype.val_injective _ _ (by
    rw [t', ← Category.assoc, ← Category.assoc, sp_comp, sp_comp, e₁])
  rw [hy₂, hz₂, e, ← Category.assoc, ← Category.assoc, sp_comp, sp_comp, e₂]

theorem hom_red (hL : VersalFamily.HomomorphismMatrix ℓ) (hM : LModel) {e : Qbar →+* ℂ} {b b' : Mx g ℤ_[ℓ]} (hb : C.IsBetti φ e b) (hb' : C.IsBetti φ' e b')
    (hT : Moves α (algebraMap O Qbar) h (C.fq φ) F (C.tate φ) T) (hT' : Moves α' (algebraMap O Qbar) h (C.fq φ') F' (C.tate φ') T')
    {u : Mx g ℤ} {L : E g → E g} (hu : ∀ a, L ((C.unif (e.comp φ)).period a) = (C.unif (e.comp φ')).period (intMat ℝ u *ᵥ a))
    {Φ : (C.fc (e.comp φ)).B.X ⟶ (C.fc (e.comp φ')).B.X}
    (hΦ : ∀ w, (C.unif (e.comp φ')).e (.ofAdd (L w)) = (C.unif (e.comp φ)).e (.ofAdd w) ≫ Φ)
    {M : Model (toAbelianScheme U.𝒜) α} {M' : Model (toAbelianScheme U.𝒜) α'} {Ψ : M.A.X ⟶ M'.A.X} (hΨ : IsMonHom Ψ) (l : Lifts Ψ (e.comp O.subtype) Φ)
    {Φ₀ : F.B.X ⟶ F'.B.X} (m : IsMonHom Φ₀) (l₀ : Lifts Ψ h Φ₀) :
    ∃ N : Mx g ℤ_[ℓ], (∀ a, cpt T' (N.map (↑) *ᵥ a) = cpt T a ≫ Φ₀) ∧ N * b = b' * intMat ℤ_[ℓ] u := by
  obtain ⟨N, hN⟩ := (hL g _ T).2.2.2.2.2 g _ T' (MonoidHom.mk' (· ≫ Φ₀) fun a b => MonObj.mul_comp a b Φ₀)
  refine ⟨N, hN, (hL g _ T').2.2.2.2.1 g _ _ fun a j => pt_injective F' ?_⟩
  have h2 : (intMat ℤ_[ℓ] u).map ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) *ᵥ (fun i => (a i : ℚ_[ℓ]) / ℓ ^ j) = fun i => ((u *ᵥ a) i : ℚ_[ℓ]) / ℓ ^ j :=
    (cast_mulVec u a _).symm
  have h3 : (fun i => ((u *ᵥ a) i : ℝ) / ℓ ^ j) = intMat ℝ u *ᵥ fun i => (a i : ℝ) / ℓ ^ j := cast_mulVec u a _
  rw [coe_mul, coe_mul, ← mulVec_mulVec, ← mulVec_mulVec, hN, h2]
  obtain ⟨y, hy, hy₁, hy₂⟩ := hT (b.map (↑) *ᵥ fun i => a i / ℓ ^ j)
  obtain ⟨z, -, hz₁, hz₂⟩ := hT' (b'.map (↑) *ᵥ fun i => (u *ᵥ a) i / ℓ ^ j)
  obtain ⟨y', -, hy'⟩ := (((hM _ _ (toAbelianScheme U.𝒜) α α').2 M M').2 Ψ hΨ).2.1 y hy
  have c (x : Spec (.of O) ⟶ (toAbelianScheme U.𝒜).X.left) : sp e ≫ sp (algebraMap O Qbar) ≫ x = sp (e.comp O.subtype) ≫ x := by
    rw [← Category.assoc, sp_comp]; rfl
  have k₁ := hy' ℂ _ _ _ _ _ Φ _ l ((hb a j).symm.trans ((congrArg (sp e ≫ ·) hy₁).trans (c y)))
  rw [← hΦ, hu, ← h3] at k₁
  have k₂ := k₁.symm.trans ((hb' (u *ᵥ a) j).symm.trans ((congrArg (sp e ≫ ·) hz₁).trans (c z)))
  obtain rfl := ext_of_injective (toAbelianScheme U.𝒜) (e.comp O.subtype) (e.injective.comp Subtype.val_injective) _ _ k₂
  exact (hy' k _ _ _ _ _ Φ₀ _ l₀ hy₂).trans hz₂.symm

end RelativeFrobeniusTrace
open RelativeFrobeniusTrace

theorem hTrace (ℓ : ℕ) [Fact ℓ.Prime] (hW : VersalFamilyInputs ℓ) (hM : LModel) (hR : LReduce) (hF : RelativeFrobeniusMorphism) : HTrace ℓ := by
  obtain ⟨-, hSch, hOn, hL, hSpecial, hVal, -, -, hChow, -⟩ := hW
  intro d W g B r n w σ x e S u L hw hr hx hint hσ hS hu
  have : Fact r.Prime := ⟨hw.prime⟩
  obtain ⟨β, hβ⟩ := B.isUnit_betti hx e
  obtain ⟨φ, rfl⟩ := (((hOn g d (W.U g)).2 Qbar).1 x).1 hx
  have p (χ : (W.U g).R →+* Qbar) : (W.family g).period (e ∘ (W.U g).co χ) = ((W.D g).unif (e.comp χ)).period := (W.D g).period_spec (e.comp χ)
  have hu' : ∀ a, L (((W.D g).unif (e.comp ((σ : Qbar →+* Qbar).comp φ))).period a) = ((W.D g).unif (e.comp φ)).period (intMat ℝ u *ᵥ a) :=
    fun a => by rw [← p, ← p]; exact hu a
  obtain ⟨O, hO, -, hunit, hfr, hk⟩ := hVal r w hw
  obtain ⟨h, hh⟩ := hk (AlgebraicClosure (ZMod r))
  obtain ⟨s, hs⟩ := hfr _ σ hσ
  have hℓ : IsUnit (ℓ : O) := hunit ℓ fun t => hr ((Nat.prime_dvd_prime_iff_eq hw.prime Fact.out).1 t)
  obtain ⟨α, hα⟩ := ((hOn g d (W.U g)).2 Qbar).2 O φ fun i => (hO _).2 (hint i)
  have e₁ : (algebraMap O Qbar).comp s = (σ : Qbar →+* Qbar).comp (algebraMap O Qbar) := RingHom.ext fun a => (hs a).1
  have e₂ : h.comp s = (iterateFrobenius _ r n).comp h := RingHom.ext fun a => by
    have := (hs a).2
    rw [← hh, RingHom.mem_ker, map_sub, map_pow, sub_eq_zero] at this
    exact this.trans (iterateFrobenius_def ..).symm
  have hα' : (σ : Qbar →+* Qbar).comp φ = O.subtype.comp (s.comp α) := by
    rw [← hα]; exact RingHom.ext fun a => (hs _).1.symm
  obtain ⟨hc, -, exists_place_above₆⟩ := hSch g _ _ (W.U g).𝒜
  obtain ⟨⟨F⟩, hg⟩ := exists_place_above₆ _ (h.comp α)
  obtain ⟨⟨F'⟩, hg'⟩ := exists_place_above₆ _ (h.comp (s.comp α))
  obtain ⟨T, hT⟩ := hSpecial g _ O Qbar _ _ α h φ _ ((W.D g).fq φ) F ((W.D g).tate φ) hc (hg F).1 hℓ hα.symm rfl
  obtain ⟨T', hT'⟩ := hSpecial g _ O Qbar _ _ (s.comp α) h _ _ ((W.D g).fq _) F' ((W.D g).tate _) hc (hg' F').1 hℓ hα' rfl
  obtain ⟨π, mπ, hπ⟩ := hF r n _ _ _ _ _ F F' (by rw [← RingHom.comp_assoc, e₂, RingHom.comp_assoc])
  obtain ⟨Φ, mΦ, hΦ⟩ := hChow g g _ _ _ _ u L.toContinuousLinearMap ((exists_place_above₆ ℂ _).2 _).1 ((exists_place_above₆ ℂ _).2 _).1 hu'
  obtain ⟨M⟩ := (hM _ _ (toAbelianScheme (W.U g).𝒜) α α).1
  obtain ⟨⟨M'⟩, hM'⟩ := hM _ _ (toAbelianScheme (W.U g).𝒜) (s.comp α) α
  obtain ⟨Ψ, mΨ, l⟩ := hR g d _ O _ _ _ _ e _ _ Φ M' M hα' hα.symm mΦ
  obtain ⟨Φ₀, m₀, l₀⟩ := ((hM' M' M).2 Ψ mΨ).1 _ h _ _ F' F rfl rfl
  obtain ⟨N, hN, hN'⟩ := hom_red (W.D g).toChoice hL hM ((W.D g).betti_spec _ e) ((W.D g).betti_spec φ e) hT' hT hu' hΦ mΨ l m₀ l₀
  have hℓ' : (ℓ : AlgebraicClosure (ZMod r)) ≠ 0 := by
    have := (hℓ.map h).ne_zero
    rwa [map_natCast] at this
  obtain ⟨t, ht⟩ := trace_int r hℓ' F.B (hg F).1 T (π ≫ Φ₀) inferInstance (N * (W.D g).gal σ ((W.U g).co φ)) fun a => by
    rw [RelativeFrobeniusTrace.coe_mul, ← mulVec_mulVec, hN, ← Category.assoc]
    exact congrArg (· ≫ Φ₀) (pt_injective F' ((gal_red _ e₁ e₂ hT hT' ((W.D g).gal_spec σ φ) a).trans (hπ _).symm))
  have h₁ : (W.D g).gal σ ((W.U g).co φ) * β.1 = (W.D g).betti ((W.U g).co ((σ : Qbar →+* Qbar).comp φ)) e * S := by rw [hβ]; exact hS
  have h₂ : N * (W.D g).betti ((W.U g).co ((σ : Qbar →+* Qbar).comp φ)) e = β.1 * intMat ℤ_[ℓ] u := by rw [hβ]; exact hN'
  have h₃ : intMat ℤ_[ℓ] u * S = β⁻¹.1 * (N * (W.D g).gal σ ((W.U g).co φ) * β.1) := by
    rw [Matrix.mul_assoc N, h₁, ← Matrix.mul_assoc N, h₂, Matrix.mul_assoc β.1, Units.inv_mul_cancel_left]
  exact ⟨t, by rw [h₃, trace_mul_comm, Units.mul_inv_cancel_right, ht]⟩

end AbelianMotives.ClassicalResults₂.ComplexMultiplication
