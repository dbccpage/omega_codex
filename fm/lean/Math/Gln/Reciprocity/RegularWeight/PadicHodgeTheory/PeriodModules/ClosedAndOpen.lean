import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.KernelsAndMinors
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.TorsionFreeQuotient
section

open scoped TensorProduct Matrix
open PadicHodge

namespace PeriodModule
noncomputable section

theorem perOp (p : ℕ) [Fact p.Prime] (h : ClPer p) : PerOp p := by
  intro A _ _ E _ o ι _ _ H V g k E₀ h₀ x₀ hA hB hR hE₀ hx₀ hno
  obtain ⟨r, x, J, a, hc⟩ := h A E o ι H V g k hA hB hR
  have := hE₀
  obtain ⟨h1, h2, h3⟩ := hc (OE E₀) x₀ (⟨inferInstance, inferInstance⟩ : BreuilKisin.FF p (OE E₀))
  rw [← hx₀] at hno
  have hk : ∀ v : Fin r → OE E₀, (∀ j, ∑ l, v l * x₀ (a j l) = 0) → v = 0 := fun v hv => by
    by_contra hv0
    exact hno ((PeriodModuleCoordinates.has_iff h1 h2 h3).2 ⟨v, hv0, hv⟩)
  obtain ⟨f, hf⟩ := KernelMaximalMinors.dom_det (fun j l => x₀ (a j l)) hk
  refine ⟨(KernelMaximalMinors.rowSubmatrix a f).det, ?_, ?_⟩
  · rw [AlgHom.map_det]
    exact hf
  · intro E' he xx hE' hxx hs hp
    have := hE'
    rw [← hxx] at hp
    obtain ⟨h1', h2', h3'⟩ := hc (OE E') xx (⟨inferInstance, inferInstance⟩ : BreuilKisin.FF p (OE E'))
    obtain ⟨v, hv, hkv⟩ := (PeriodModuleCoordinates.has_iff h1' h2' h3').1 hp
    exact hs (by rw [AlgHom.map_det]; exact KernelMaximalMinors.ker_det (fun j l => xx (a j l)) v hv hkv f)

theorem perCl (p : ℕ) [Fact p.Prime] (h : ClPer p) : PerCl p := by
  intro A _ _ E _ o ι _ _ H V g k hA hB hR
  obtain ⟨r, x, J, a, hc⟩ := h A E o ι H V g k hA hB hR
  refine ⟨{s | ∃ f : Fin r → J, s = (KernelMaximalMinors.rowSubmatrix a f).det}, ?_, ?_⟩
  · intro E' he xx hE' hxx
    have := hE'
    obtain ⟨h1, h2, h3⟩ := hc (OE E') xx (⟨inferInstance, inferInstance⟩ : BreuilKisin.FF p (OE E'))
    rw [← hxx, PeriodModuleCoordinates.has_iff h1 h2 h3]
    constructor
    · rintro ⟨v, hv, hk⟩ s ⟨f, rfl⟩
      rw [AlgHom.map_det]
      exact KernelMaximalMinors.ker_det _ v hv hk f
    · intro hs
      by_contra hn
      obtain ⟨f, hf⟩ := KernelMaximalMinors.dom_det (fun j l => xx (a j l)) (fun v hv => by
        by_contra hv0
        exact hn ⟨v, hv0, hv⟩)
      have := hs _ ⟨f, rfl⟩
      rw [AlgHom.map_det] at this
      exact hf this
  · intro C _ _ y E' he π hC hE' hπ _ hS hper hline
    have := hE'
    obtain ⟨h1, h2, -⟩ := hc C y hC
    obtain ⟨g1, g2, g3⟩ := hc (OE E') (π.comp y) (⟨inferInstance, inferInstance⟩ : BreuilKisin.FF p (OE E'))
    rw [← hπ] at hper hline
    obtain ⟨v0, hv0, hk0⟩ := (PeriodModuleCoordinates.has_iff g1 g2 g3).1 hper
    have hl : ∀ w : Fin r → OE E', (∀ j, ∑ l, w l * (π.comp y) (a j l) = 0) →
        ∃ a' b : OE E', (a' ≠ 0 ∨ b ≠ 0) ∧ a' • w = b • v0 := by
      intro w hw
      obtain ⟨a', b, hab, he'⟩ := hline _ _ ((g2 w).2 hw) ((g2 v0).2 hk0)
      refine ⟨a', b, hab, ?_⟩
      have h0 := g1 (fun l => a' * w l - b * v0 l) (by
        rw [PeriodModuleCoordinates.lc_comb]
        funext i
        exact sub_eq_zero.2 (congrFun he' i))
      funext l
      have := congrFun h0 l
      simpa [sub_eq_zero] using this
    obtain ⟨gg, i, l₀, hgg, hdet⟩ := KernelMaximalMinors.line_det (fun j l => (π.comp y) (a j l)) v0 hv0 hk0 hl
    let vC : Fin r → C := fun l =>
      ((KernelMaximalMinors.optionRowMatrix (fun j l => y (a j l)) gg).updateRow i (Pi.single l 1)).det
    have hkC : ∀ j, ∑ l, vC l * y (a j l) = 0 := fun j => by
      rw [KernelMaximalMinors.row_ker (fun j l => y (a j l)) gg i hgg j]
      have := hS _ ⟨fun kk => if kk = i then j else (gg kk).getD j, rfl⟩
      rwa [AlgHom.map_det] at this
    refine ⟨lc y x vC, (h2 vC).2 hkC, ?_⟩
    rw [PeriodModuleCoordinates.baseChangePeriodVector_linearCombination]
    intro h0
    apply hdet
    have hz := congrFun (g1 _ h0) l₀
    have e : (KernelMaximalMinors.optionRowMatrix (fun j l => (π.comp y) (a j l)) gg).updateRow i (Pi.single l₀ 1) =
        π.mapMatrix ((KernelMaximalMinors.optionRowMatrix (fun j l => y (a j l)) gg).updateRow i (Pi.single l₀ 1)) := by
      ext kk l
      by_cases hki : kk = i
      · subst hki
        simp only [Matrix.updateRow_self, AlgHom.mapMatrix_apply, Matrix.map_apply, Pi.single_apply]
        split_ifs <;> simp
      · cases hg : gg kk <;> simp [KernelMaximalMinors.optionRowMatrix, hki, hg]
    rw [e, ← AlgHom.map_det]
    exact hz

end
end PeriodModule
end
section

open Matrix Finset

namespace PeriodModule
namespace CompoundMinorVanishing
open CauchyBinetCompoundMatrix

variable {R : Type} [CommRing R] {m i : ℕ}

theorem cmp_zero_of_row (M : Matrix (Fin m) (Fin m) R) (s u : Sub m i) (x : Fin m) (hx : x ∈ s.1)
    (h : ∀ y ∈ u.1, M x y = 0) : cmp i M s u = 0 := by
  have : x ∈ Set.range (s.1.orderEmbOfFin s.2) := by rw [range_orderEmbOfFin]; exact hx
  obtain ⟨a, ha⟩ := this
  rw [cmp_eq]
  apply det_eq_zero_of_row_eq_zero a
  intro b
  simp only [submatrix_apply, subsetOrderEnum]
  rw [ha]
  exact h _ (orderEmbOfFin_mem u.1 u.2 b)

theorem exists_out (s u : Sub m i) (h : s ≠ u) : ∃ x ∈ s.1, x ∉ u.1 := by
  by_contra hc
  push Not at hc
  exact h (Subtype.ext (Finset.eq_of_subset_of_card_le hc (by rw [s.2, u.2])))

theorem prod_orderEmb_eq_prod_subset (s : Sub m i) (g : Fin m → R) : ∏ a, g (subsetOrderEnum s a) = ∏ x ∈ s.1, g x := by
  rw [← image_univ_subsetOrderEnum s, prod_image (fun a _ b _ h => subsetOrderEnum_injective s h)]

theorem cmp_tri (M : Matrix (Fin m) (Fin m) R) (s u : Sub m i) (hM : M.BlockTriangular id)
    (hu : ∀ a ∈ u.1, ∀ b, b.val < a.val → b ∈ u.1) :
    cmp i M s u = if s = u then ∏ a ∈ u.1, M a a else 0 := by
  split_ifs with h
  · subst h
    rw [cmp_eq, det_of_isUpperTriangular, ← prod_orderEmb_eq_prod_subset s (fun x => M x x)]
    · rfl
    · intro a b hab
      exact hM ((s.1.orderEmbOfFin s.2).strictMono hab)
  · obtain ⟨x, hx, hxu⟩ := exists_out s u h
    refine cmp_zero_of_row M s u x hx fun y hy => hM ?_
    show y < x
    by_contra hc
    push Not at hc
    rcases hc.lt_or_eq with hl | he
    · exact hxu (hu y hy x (Fin.lt_def.1 hl))
    · exact hxu (he ▸ hy)

theorem cmp_diag (d : Fin m → R) :
    cmp i (diagonal d) = diagonal fun s : Sub m i => ∏ a ∈ s.1, d a := by
  ext s u
  rw [diagonal_apply]
  split_ifs with h
  · subst h
    rw [cmp_eq, submatrix_diagonal _ _ (subsetOrderEnum_injective s), det_diagonal, ← prod_orderEmb_eq_prod_subset s d]
    rfl
  · obtain ⟨x, hx, hxu⟩ := exists_out s u h
    exact cmp_zero_of_row _ s u x hx fun y hy => diagonal_apply_ne _ (fun e => hxu (e ▸ hy))

theorem cmp_one : cmp i (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  rw [← diagonal_one, cmp_diag]
  simp

theorem cmp_smul (c : R) (M : Matrix (Fin m) (Fin m) R) : cmp i (c • M) = c ^ i • cmp i M := by
  ext s u
  have e : (c • M).submatrix (subsetOrderEnum s) (subsetOrderEnum u) = c • M.submatrix (subsetOrderEnum s) (subsetOrderEnum u) := rfl
  rw [cmp_eq, e, det_smul, Fintype.card_fin, Matrix.smul_apply, cmp_eq, smul_eq_mul]

theorem cmp_map {S : Type} [CommRing S] (f : R →+* S) (M : Matrix (Fin m) (Fin m) R) :
    cmp i (M.map f) = (cmp i M).map f := by
  ext s u
  rw [cmp_eq, map_apply, cmp_eq, RingHom.map_det]
  rfl

theorem orderEmb_full_eq_id (s : Sub m m) : subsetOrderEnum s = id := by
  obtain ⟨t, ht⟩ := s
  have : t = univ := eq_univ_of_card t (by rw [ht, Fintype.card_fin])
  subst this
  funext a
  exact congrFun (orderEmbOfFin_unique ht (f := id) (fun x => mem_univ _) strictMono_id).symm a

theorem cmp_top (M : Matrix (Fin m) (Fin m) R) (s u : Sub m m) : cmp m M s u = M.det := by
  rw [cmp_eq, orderEmb_full_eq_id s, orderEmb_full_eq_id u, submatrix_id_id]

end CompoundMinorVanishing

theorem compound_laws : CompoundMatrixLaws where
  mul _ _ _ _ M N := CauchyBinetCompoundMatrix.cmp_mul M N
  one _ _ _ _ := CompoundMinorVanishing.cmp_one
  map _ _ _ _ f _ _ M := CompoundMinorVanishing.cmp_map f M
  tri _ _ _ _ M s u hM hu := CompoundMinorVanishing.cmp_tri M s u hM hu
  diag _ _ _ _ d := CompoundMinorVanishing.cmp_diag d
  smul _ _ _ _ c M := CompoundMinorVanishing.cmp_smul c M
  top _ _ _ M s u := CompoundMinorVanishing.cmp_top M s u

end PeriodModule
end
section

open scoped Matrix
open PadicHodge

namespace PeriodModule
namespace WedgeDualCongruence
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S] {m : ℕ}

theorem wedgeTwist_map_ringHom (f : R →+* S) (i : ℕ) (ρ : Γ p → Matrix (Fin m) (Fin m) R) (η : Γ p → Rˣ) (g : Γ p) :
    (twistedExteriorPower₂ i ρ η g).map f = twistedExteriorPower₂ i (fun g => (ρ g).map f) (fun g => Units.map f.toMonoidHom (η g)) g := by
  simp only [twistedExteriorPower₂]
  rw [CompoundMinorVanishing.cmp_map, Matrix.map_smul' _ _ _ (map_mul f)]
  congr 1

theorem dual_map (f : R →+* S) (ρ : Γ p → Matrix (Fin m) (Fin m) R) :
    (fun g => (dualMatrixRep₄ ρ g).map f) = dualMatrixRep₄ fun g => (ρ g).map f := by
  funext g; simp [dualMatrixRep₄, Matrix.transpose_map]

theorem inverseCharacter_map (f : R →+* S) (η : Γ p → Rˣ) :
    (fun g => Units.map f.toMonoidHom (inverseCharacter₄ η g)) = inverseCharacter₄ fun g => Units.map f.toMonoidHom (η g) := by
  funext g; simp [inverseCharacter₄]

theorem wedgeTwist_one (i : ℕ) (ρ : Γ p → Matrix (Fin m) (Fin m) R) (η : Γ p → Rˣ) (h1 : ρ 1 = 1) (h2 : η 1 = 1) :
    twistedExteriorPower₂ i ρ η 1 = 1 := by
  simp [twistedExteriorPower₂, h1, h2, CompoundMinorVanishing.cmp_one]

theorem wdg_map_mul_on_subgroup (H : Subgroup (Γ p)) (i : ℕ) (ρ : Γ p → Matrix (Fin m) (Fin m) R) (η : Γ p → Rˣ)
    (h1 : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b) (h2 : ∀ a ∈ H, ∀ b ∈ H, η (a * b) = η a * η b) :
    ∀ a ∈ H, ∀ b ∈ H, twistedExteriorPower₂ i ρ η (a * b) = twistedExteriorPower₂ i ρ η a * twistedExteriorPower₂ i ρ η b := by
  intro a ha b hb
  simp only [twistedExteriorPower₂, h1 a ha b hb, h2 a ha b hb, CauchyBinetCompoundMatrix.cmp_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1

theorem dual_one (ρ : Γ p → Matrix (Fin m) (Fin m) R) (h1 : ρ 1 = 1) : dualMatrixRep₄ ρ 1 = 1 := by
  simp [dualMatrixRep₄, h1]

theorem dual_mul (H : Subgroup (Γ p)) (ρ : Γ p → Matrix (Fin m) (Fin m) R)
    (h1 : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b) :
    ∀ a ∈ H, ∀ b ∈ H, dualMatrixRep₄ ρ (a * b) = dualMatrixRep₄ ρ a * dualMatrixRep₄ ρ b := by
  intro a ha b hb
  simp only [dualMatrixRep₄, mul_inv_rev, h1 _ (inv_mem hb) _ (inv_mem ha), Matrix.transpose_mul]

theorem inverseCharacter_one (η : Γ p → Rˣ) (h2 : η 1 = 1) : inverseCharacter₄ η 1 = 1 := by simp [inverseCharacter₄, h2]

theorem inverseCharacter_mul (H : Subgroup (Γ p)) (η : Γ p → Rˣ) (h2 : ∀ a ∈ H, ∀ b ∈ H, η (a * b) = η a * η b) :
    ∀ a ∈ H, ∀ b ∈ H, inverseCharacter₄ η (a * b) = inverseCharacter₄ η a * inverseCharacter₄ η b := by
  intro a ha b hb
  simp only [inverseCharacter₄, h2 a ha b hb, mul_inv]

theorem cong_iff {ι : Type} [DecidableEq ι] (I : Ideal R) (X : Matrix ι ι R) :
    (∀ a b, (X - 1) a b ∈ I) ↔ X.map (Ideal.Quotient.mk I) = 1 := by
  rw [← Matrix.map_one (Ideal.Quotient.mk I) (map_zero _) (map_one _)]
  constructor
  · intro h; ext a b
    exact Ideal.Quotient.eq.2 (by simpa [Matrix.sub_apply] using h a b)
  · intro h a b
    have := congrFun (congrFun h a) b
    simpa [Matrix.sub_apply] using Ideal.Quotient.eq.1 this

theorem wdg_sub_one_mem_ideal (I : Ideal R) (i : ℕ) (ρ : Γ p → Matrix (Fin m) (Fin m) R) (η : Γ p → Rˣ) (g : Γ p)
    (h1 : ∀ a b, (ρ g - 1) a b ∈ I) (h2 : ((η g : Rˣ) : R) - 1 ∈ I) : ∀ a b, (twistedExteriorPower₂ i ρ η g - 1) a b ∈ I := by
  rw [cong_iff, wedgeTwist_map_ringHom]
  rw [cong_iff] at h1
  have e2 : Units.map (Ideal.Quotient.mk I).toMonoidHom (η g) = 1 :=
    Units.ext (by simpa using Ideal.Quotient.eq.2 h2)
  simp only [twistedExteriorPower₂, h1, e2, inv_one, Units.val_one, one_smul, CompoundMinorVanishing.cmp_one]

end
end WedgeDualCongruence
end PeriodModule
end
section

open scoped Matrix
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

namespace PeriodModule
namespace LocalSubgroupPeriodRank
open WedgeDualCongruence
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tr_cong {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] (I : Ideal R) (X : Matrix ι ι R)
    (h : ∀ a b, (X - 1) a b ∈ I) : ∀ a b, (Xᵀ - 1) a b ∈ I := by
  intro a b; rw [← Matrix.transpose_one, ← Matrix.transpose_sub]; exact h b a

theorem inv_cong {R : Type} [CommRing R] (I : Ideal R) (u : Rˣ) (h : (u : R) - 1 ∈ I) :
    ((u⁻¹ : Rˣ) : R) - 1 ∈ I := by
  have : ((u⁻¹ : Rˣ) : R) - 1 = -((u⁻¹ : Rˣ) : R) * ((u : R) - 1) := by
    have := Units.inv_mul u
    linear_combination this
  rw [this]; exact I.mul_mem_left _ h

theorem isContinuousRep_map₂ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Subgroup (Γ p)) (V : Γ p → Matrix ι ι R) (h : Rp H V) : Rp H fun g => (V g).map f where
  op := h.op
  one := by rw [h.one]; exact Matrix.map_one f (map_zero f) (map_one f)
  mul a ha b hb := by rw [h.mul a ha b hb, Matrix.map_mul]
  cts k := (h.cts k).imp fun U hU => ⟨hU.1, fun g hg gH a b => by
    obtain ⟨c, hc⟩ := hU.2 g hg gH a b
    refine ⟨f c, ?_⟩
    have e := congrArg f hc
    rw [map_mul, map_pow, map_natCast] at e
    rw [← e, Matrix.sub_apply, Matrix.sub_apply, Matrix.map_apply, map_sub, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp⟩

theorem isContinuousRep_wedgeTwist_of_congruence (h3 : AdicFamilyPadicContinuity p) (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] {m : ℕ} (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E)
    (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p))) (ϖ : LocalLiftingRing.OE E) (c : ℕ)
    (hϖ : ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ < 1 ∧ ∀ o : LocalLiftingRing.OE E, ‖((o : LocalLiftingRing.OE E) : Qp p)‖ < 1 → ϖ ∣ o) (hc : 1 ≤ c)
    (ρ' : Γ p → Matrix (Fin m) (Fin m) A.R) (η' : Γ p → A.Rˣ) (i : ℕ) (h1 : ρ' 1 = 1) (h2 : η' 1 = 1)
    (hm1 : ∀ a ∈ H, ∀ b ∈ H, ρ' (a * b) = ρ' a * ρ' b) (hm2 : ∀ a ∈ H, ∀ b ∈ H, η' (a * b) = η' a * η' b)
    (hk : ∀ K : ℕ, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ h ∈ H, h ∈ U →
      (∀ a b, (ρ' h - 1) a b ∈ maximalIdeal A.R ^ K) ∧ ((η' h : A.Rˣ) : A.R) - 1 ∈ maximalIdeal A.R ^ K)
    (hv : ∀ h ∈ H, (∀ a b, (ρ' h - 1) a b ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) A.R ϖ ^ c}) ∧
      ((η' h : A.Rˣ) : A.R) - 1 ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) A.R ϖ ^ c}) :
    Rp H (twistedExteriorPower₂ i ρ' η') :=
  h3 E A (Sub m i) H (twistedExteriorPower₂ i ρ' η') ϖ c hH hc hϖ (wedgeTwist_one i ρ' η' h1 h2) (wdg_map_mul_on_subgroup H i ρ' η' hm1 hm2)
    (fun K => (hk K).imp fun _ hU => ⟨hU.1, fun h hH' hU' =>
      wdg_sub_one_mem_ideal _ i ρ' η' h (hU.2 h hH' hU').1 (hU.2 h hH' hU').2⟩)
    (fun h hH' => wdg_sub_one_mem_ideal _ i ρ' η' h (hv h hH').1 (hv h hH').2)

theorem eta_one {R : Type} [CommRing R] (L : Subgroup G) (η : G → Rˣ)
    (h : ∀ a ∈ L, ∀ b ∈ L, η (a * b) = η a * η b) : η 1 = 1 := by
  have := h 1 L.one_mem 1 L.one_mem
  rw [mul_one] at this
  exact mul_left_cancel (a := η 1) (by rw [mul_one]; exact this.symm)

theorem open_loc (j : Qb →+* Qp p) (P : Ideal Zb) (hI : PadicHodge.Ind j P) (N : Fld) (hN : FiniteDimensional ℚ N) :
    IsOpen (localGaloisComap j N P : Set (Γ p)) ∧ ∀ h ∈ localGaloisComap j N P, res j h ∈ Gal N := by
  obtain ⟨h1, h2, -⟩ := (PadicHodge.trans p).op P j N hI hN
  exact ⟨h1, fun h hh => by rw [h2] at hh; exact hh⟩

theorem periodRank_both (h3 : AdicFamilyPadicContinuity p) (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] {m c : ℕ} (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (k : Fld)
    (P : Ideal Zb) (j : Qb →+* Qp p) (ρ : G → Matrix (Fin m) (Fin m) A.R) (η : ℕ → G → A.Rˣ) (ϖ : LocalLiftingRing.OE E)
    (hI : PadicHodge.Ind j P) (hk : FiniteDimensional ℚ k)
    (hϖ : ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ < 1 ∧ ∀ o : LocalLiftingRing.OE E, ‖((o : LocalLiftingRing.OE E) : Qp p)‖ < 1 → ϖ ∣ o) (hc : 1 ≤ c)
    (hρm : ∀ a ∈ loc k P, ∀ b ∈ loc k P, ρ (a * b) = ρ a * ρ b) (hρ1 : ρ 1 = 1)
    (hρc : ∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ loc k P, h ∈ Gal N → ∀ a b,
      (ρ h - 1) a b ∈ IsLocalRing.maximalIdeal A.R ^ K)
    (hρv : ∀ h ∈ loc k P, ∀ a b, (ρ h - 1) a b ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) A.R ϖ ^ c})
    (hηm : ∀ i, ∀ a ∈ loc k P, ∀ b ∈ loc k P, η i (a * b) = η i a * η i b)
    (hηc : ∀ i, ∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ loc k P, h ∈ Gal N →
      ((η i h : A.Rˣ) : A.R) - 1 ∈ IsLocalRing.maximalIdeal A.R ^ K)
    (hηv : ∀ i h, h ∈ loc k P → ((η i h : A.Rˣ) : A.R) - 1 ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) A.R ϖ ^ c})
    (i : ℕ) :
    Rp (localGaloisComap j k P) (twistedExteriorPower₂ i (fun γ => ρ (res j γ)) (fun γ => η i (res j γ))) ∧
    Rp (localGaloisComap j k P) (twistedExteriorPower₂ i (dualMatrixRep₄ fun γ => ρ (res j γ)) (inverseCharacter₄ fun γ => η i (res j γ))) := by
  have hH : IsOpen (localGaloisComap j k P : Set (Γ p)) := (open_loc j P hI k hk).1
  have mem : ∀ h, h ∈ localGaloisComap j k P ↔ res j h ∈ loc k P := fun _ => Iff.rfl
  have r1 : (fun γ => ρ (res j γ)) 1 = 1 := by simp [hρ1]
  have e1 : (fun γ => η i (res j γ)) 1 = 1 := by simp only [map_one]; exact eta_one _ _ (hηm i)
  have rm : ∀ a ∈ localGaloisComap j k P, ∀ b ∈ localGaloisComap j k P, (fun γ => ρ (res j γ)) (a * b) =
      (fun γ => ρ (res j γ)) a * (fun γ => ρ (res j γ)) b := fun a ha b hb => by
    simp only [map_mul]; exact hρm _ ha _ hb
  have em : ∀ a ∈ localGaloisComap j k P, ∀ b ∈ localGaloisComap j k P, (fun γ => η i (res j γ)) (a * b) =
      (fun γ => η i (res j γ)) a * (fun γ => η i (res j γ)) b := fun a ha b hb => by
    simp only [map_mul]; exact hηm i _ ha _ hb
  have cK : ∀ K : ℕ, ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ h ∈ localGaloisComap j k P, h ∈ U →
      (∀ a b, (ρ (res j h) - 1) a b ∈ maximalIdeal A.R ^ K) ∧
      ((η i (res j h) : A.Rˣ) : A.R) - 1 ∈ maximalIdeal A.R ^ K := by
    intro K
    obtain ⟨N1, f1, g1⟩ := hρc K
    obtain ⟨N2, f2, g2⟩ := hηc i K
    obtain ⟨o1, m1⟩ := open_loc j P hI N1 f1
    obtain ⟨o2, m2⟩ := open_loc j P hI N2 f2
    refine ⟨localGaloisComap j N1 P ⊓ localGaloisComap j N2 P, by rw [Subgroup.coe_inf]; exact o1.inter o2, fun h hh hU => ?_⟩
    exact ⟨g1 _ hh (m1 h hU.1), g2 _ hh (m2 h hU.2)⟩
  constructor
  · refine LocalSubgroupPeriodRank.isContinuousRep_wedgeTwist_of_congruence h3 E A _ hH ϖ c hϖ hc _ _ i r1 e1 rm em
      (fun K => (cK K).imp fun U hU => ⟨hU.1, hU.2⟩) fun h hh => ⟨hρv _ hh, hηv i _ hh⟩
  · refine LocalSubgroupPeriodRank.isContinuousRep_wedgeTwist_of_congruence h3 E A _ hH ϖ c hϖ hc _ _ i (dual_one _ r1) (inverseCharacter_one _ e1)
      (dual_mul _ _ rm) (inverseCharacter_mul _ _ em) (fun K => (cK K).imp fun U hU => ⟨hU.1, fun h hh hu =>
        ⟨tr_cong _ _ (hU.2 h⁻¹ (inv_mem hh) (inv_mem hu)).1, inv_cong _ _ (hU.2 h hh hu).2⟩⟩)
      fun h hh => ⟨tr_cong _ _ (hρv _ ((mem _).1 (inv_mem hh))), inv_cong _ _ (hηv i _ hh)⟩

end
end LocalSubgroupPeriodRank
end PeriodModule
end
section

open scoped Matrix
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace PeriodFamilyCongruence
open WedgeDualCongruence
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R B C : Type} [CommRing R] [CommRing B] [CommRing C] {m : ℕ}

def fB (j : Qb →+* Qp p) (ρ : G → Matrix (Fin m) (Fin m) R) (η : ℕ → G → Rˣ) (f : R →+* B) (i : ℕ) :
    Γ p → Matrix (Sub m i) (Sub m i) B :=
  twistedExteriorPower₂ i (fun γ => (ρ (res j γ)).map f) (fun γ => Units.map f.toMonoidHom (η i (res j γ)))
def fD (j : Qb →+* Qp p) (ρ : G → Matrix (Fin m) (Fin m) R) (η : ℕ → G → Rˣ) (f : R →+* B) (i : ℕ) :
    Γ p → Matrix (Sub m i) (Sub m i) B :=
  twistedExteriorPower₂ i (dualMatrixRep₄ fun γ => (ρ (res j γ)).map f) (inverseCharacter₄ fun γ => Units.map f.toMonoidHom (η i (res j γ)))

variable (j : Qb →+* Qp p) (ρ : G → Matrix (Fin m) (Fin m) R) (η : ℕ → G → Rˣ)

theorem baseChange_wedgeFamily (f : R →+* B) (g : B →+* C) (i : ℕ) : bcR g (fB j ρ η f i) = fB j ρ η (g.comp f) i := by
  funext γ
  simp only [bcR, fB]
  rw [wedgeTwist_map_ringHom]
  congr 2

theorem baseChange_dualWedgeFamily (f : R →+* B) (g : B →+* C) (i : ℕ) : bcR g (fD j ρ η f i) = fD j ρ η (g.comp f) i := by
  funext γ
  simp only [bcR, fD]
  rw [wedgeTwist_map_ringHom, ← dual_map, ← inverseCharacter_map]
  congr 2

theorem fB_ringHom_id_eq_wdg (i : ℕ) : fB j ρ η (RingHom.id R) i = twistedExteriorPower₂ i (fun γ => ρ (res j γ)) (fun γ => η i (res j γ)) := by
  simp only [fB]
  congr 2

theorem dualWedgeFamily_id (i : ℕ) :
    fD j ρ η (RingHom.id R) i = twistedExteriorPower₂ i (dualMatrixRep₄ fun γ => ρ (res j γ)) (inverseCharacter₄ fun γ => η i (res j γ)) := by
  simp only [fD]
  congr 2

end

noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {ι : Type} [Fintype ι] [DecidableEq ι]
  {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem per_congr (H : Subgroup (Γ p)) {V V' : Γ p → Matrix ι ι A} (hV : ∀ h ∈ H, V h = V' h)
    (o : OE E →ₐ[ℤ_[p]] A) (g : ℕ) (k : Sg E → ℕ) (x : ι → BmaxPlusWithCoefficients p A) : Per H V o g k x ↔ Per H V' o g k x := by
  unfold Per
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨a, fun h hh => by rw [← hV h hh]; exact b h hh, c⟩
  · rintro ⟨a, b, c⟩; exact ⟨a, fun h hh => by rw [hV h hh]; exact b h hh, c⟩

theorem hasPer_congr (H : Subgroup (Γ p)) {V V' : Γ p → Matrix ι ι A} (hV : ∀ h ∈ H, V h = V' h)
    (o : OE E →ₐ[ℤ_[p]] A) (g : ℕ) (k : Sg E → ℕ) : HasPer H V o g k ↔ HasPer H V' o g k := by
  unfold HasPer
  simp only [per_congr H hV]

theorem per_zero (H : Subgroup (Γ p)) (V : Γ p → Matrix ι ι A) (o : OE E →ₐ[ℤ_[p]] A) (g : ℕ) (k : Sg E → ℕ)
    (x : ι → BmaxPlusWithCoefficients p A) (h : Per H V o g k x) : Per H V o g 0 x :=
  ⟨h.1, h.2.1, fun σ i => by simp⟩

end
end PeriodFamilyCongruence
end PeriodModule
end
section

open scoped Matrix PeriodModule.TorsionFreeQuotientRing
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
namespace TorsionFreeQuotientLift
open TorsionFreeQuotientRing
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

theorem eq_zero_of_p_pow_mul_eq_zero₃ {C : Type} [CommRing C] (ht : ∀ c : C, (p : C) * c = 0 → c = 0) :
    ∀ (n : ℕ) (c : C), (p : C) ^ n * c = 0 → c = 0 := by
  intro n
  induction n with
  | zero => intro c h; simpa using h
  | succ n ih => intro c h; exact ht c (ih _ (by rw [← mul_assoc, ← pow_succ]; exact h))

def liftQ (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) {C : Type} [CommRing C] [Algebra ℤ_[p] C] (x : A.R →+* C)
    (ht : ∀ c : C, (p : C) * c = 0 → c = 0)
    (hc : ∀ a : ℤ_[p], x (algebraMap ℤ_[p] A.R a) = algebraMap ℤ_[p] C a) : Q A →ₐ[ℤ_[p]] C where
  toRingHom := Ideal.Quotient.lift (tI A) x fun b hb => by
    obtain ⟨n, hn⟩ := hb
    have := congrArg x hn
    rw [map_mul, map_pow, map_natCast, map_zero] at this
    exact eq_zero_of_p_pow_mul_eq_zero₃ ht n _ this
  commutes' a := (Ideal.Quotient.lift_mk _ _ _).trans (hc a)

theorem liftQ_mk (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) {C : Type} [CommRing C] [Algebra ℤ_[p] C] (x : A.R →+* C) ht hc (a : A.R) :
    liftQ A x ht hc (Ideal.Quotient.mk (tI A) a) = x a := Ideal.Quotient.lift_mk _ _ _

theorem liftQ_comp (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) {C : Type} [CommRing C] [Algebra ℤ_[p] C] (x : A.R →+* C) ht hc :
    ((liftQ A x ht hc : Q A →ₐ[ℤ_[p]] C) : Q A →+* C).comp (Ideal.Quotient.mk (tI A)) = x :=
  RingHom.ext fun a => liftQ_mk A x ht hc a

def integersToQuotient (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) : OE E →ₐ[ℤ_[p]] Q A where
  toRingHom := (Ideal.Quotient.mk (tI A)).comp ((algebraMap (LocalLiftingRing.OE E) A.R).comp (eqv E).symm.toRingHom)
  commutes' a := by
    show Ideal.Quotient.mk (tI A) (algebraMap (LocalLiftingRing.OE E) A.R ((eqv E).symm (algebraMap ℤ_[p] (OE E) a))) =
      Ideal.Quotient.mk (tI A) (algebraMap (LocalLiftingRing.OE E) A.R (zO E a))
    rfl

theorem quotientLift_comp_structureMap_apply (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) {C : Type} [CommRing C] [Algebra ℤ_[p] C] (x : A.R →+* C) ht hc (a : OE E) :
    (liftQ A x ht hc).comp (integersToQuotient A) a = x (algebraMap (LocalLiftingRing.OE E) A.R ((eqv E).symm a)) :=
  liftQ_mk A x ht hc _

theorem ringOfIntegers_prime_torsionFree (E' : PadicCoeffField p) (c : OE E') (h : (p : OE E') * c = 0) : c = 0 := by
  have hp : (p : OE E') ≠ 0 := fun e => by
    have := congrArg (fun z : OE E' => (z : Qp p)) e
    simp only [map_natCast, ZeroMemClass.coe_zero] at this
    exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) (by exact_mod_cast this)
  exact (mul_eq_zero.1 h).resolve_left hp

end
end TorsionFreeQuotientLift
end PeriodModule
end
section

open scoped Matrix PeriodModule.TorsionFreeQuotientRing
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace PeriodModule
namespace PeriodLocusIdeal
open TorsionFreeQuotientRing PeriodFamilyCongruence TorsionFreeQuotientLift
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem hc_pt {E E' : PadicCoeffField p} (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (x : A.R →+* OE E')
    (hO : ∀ o : LocalLiftingRing.OE E, ((x (algebraMap (LocalLiftingRing.OE E) A.R o) : OE E') : Qp p) = o) (a : ℤ_[p]) :
    x (algebraMap ℤ_[p] A.R a) = algebraMap ℤ_[p] (OE E') a := Subtype.ext (by rw [algebraMap_padicInt_eq_algebraMap_zO, hO]; rfl)

theorem comp_pt {E E' : PadicCoeffField p} (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (h : E ≤ E') (x : A.R →+* OE E')
    (hO : ∀ o : LocalLiftingRing.OE E, ((x (algebraMap (LocalLiftingRing.OE E) A.R o) : OE E') : Qp p) = o) :
    (liftQ A x (ringOfIntegers_prime_torsionFree E') (hc_pt A x hO)).comp (integersToQuotient A) = inc h :=
  AlgHom.ext fun a => by rw [quotientLift_comp_structureMap_apply]; exact Subtype.ext (by rw [hO]; rfl)

theorem mem_periodPointIdeal_of_vanishing {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (k : Fld) (P : Ideal Zb)
    (j : Qb →+* Qp p) (ρ : G → Matrix (Fin m) (Fin m) A.R) (η : ℕ → G → A.Rˣ) (g : ℕ) (kB : ℕ → Sg E → ℕ) (IsA : Γ p → Prop) (lo hi : Γ p → ℤ)
    (b : A.R) (h : ∀ x : PolarisedDeformation.Pt A, IsPeriodDeRhamPoint A k P j ρ η g kB IsA lo hi x → x b = 0) : b ∈ PeriodPointIdeal A k P j ρ η g kB IsA lo hi :=
  (Submodule.mem_iInf _).2 fun x => (Submodule.mem_iInf _).2 fun hx => RingHom.mem_ker.2 (h x hx)

variable (h1 : PerCl p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (k : Fld) (P : Ideal Zb)
    (j : Qb →+* Qp p) (ρ : G → Matrix (Fin m) (Fin m) A.R) (η : ℕ → G → A.Rˣ) (g : ℕ) (kB : ℕ → Sg E → ℕ) (IsA : Γ p → Prop) (lo hi : Γ p → ℤ)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ m) (hBig : Big (localGaloisComap j k P) E)
include h1 hi1 hi2 hBig

theorem exists_period_baseChange_ne_zero (hRp : Rp (localGaloisComap j k P) (fB j ρ η (Ideal.Quotient.mk (tI A)) i))
    (C : Type) [CommRing C] [Algebra ℤ_[p] C] (y : Q A →ₐ[ℤ_[p]] C) (π : C →ₐ[ℤ_[p]] OE E) (hC : BreuilKisin.FF p C)
    (hπ : (π.comp y).comp (integersToQuotient A) = inc (le_refl E)) (hn : ∀ c, π c = 0 → IsNilpotent c)
    (hJ : ∀ b ∈ PeriodPointIdeal A k P j ρ η g kB IsA lo hi, y (Ideal.Quotient.mk (tI A) b) = 0)
    (hh : HasPer (localGaloisComap j k P) (bcR (π.comp y) (fB j ρ η (Ideal.Quotient.mk (tI A)) i)) (inc (le_refl E)) g (kB i))
    (hl : ∀ x x', Per (localGaloisComap j k P) (bcR (π.comp y) (fB j ρ η (Ideal.Quotient.mk (tI A)) i)) (inc (le_refl E)) g
        (kB i) x → Per (localGaloisComap j k P) (bcR (π.comp y) (fB j ρ η (Ideal.Quotient.mk (tI A)) i)) (inc (le_refl E)) g
        (kB i) x' → ∃ a b : OE E, (a ≠ 0 ∨ b ≠ 0) ∧ (fun l => BreuilKisin.aB _ a * x l) = fun l => BreuilKisin.aB _ b * x' l) :
    ∃ z, Per (localGaloisComap j k P) (bcR y (fB j ρ η (Ideal.Quotient.mk (tI A)) i)) (y.comp (integersToQuotient A)) g (kB i) z ∧
      baseChangePeriodVector π z ≠ 0 := by
  obtain ⟨S, hS1, hS2⟩ := h1 (Q A) E (integersToQuotient A) (Sub m i) (localGaloisComap j k P) (fB j ρ η (Ideal.Quotient.mk (tI A)) i) g
    (kB i) (TorsionFreeQuotientComplete.coef A) hBig hRp
  refine hS2 C y E (le_refl E) π hC inferInstance hπ hn ?_ hh hl
  intro s hs
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
  refine hJ b (mem_periodPointIdeal_of_vanishing A k P j ρ η g kB IsA lo hi b fun x hx => ?_)
  obtain ⟨E', hE, x', ⟨fd, hx'⟩, hO, hper, -⟩ := hx
  have key := (hS1 E' hE (liftQ A x' (ringOfIntegers_prime_torsionFree E') (hc_pt A x' hO)) fd (comp_pt A hE x' hO)).1
  rw [baseChange_wedgeFamily, liftQ_comp] at key
  have := key (hper i hi1 hi2) _ hs
  rw [liftQ_mk] at this
  rw [← hx' b, this]; rfl

end
end PeriodLocusIdeal
end PeriodModule
end
section

open scoped Matrix Classical PeriodModule.TorsionFreeQuotientRing
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
namespace PeriodPointBaseChange
open TorsionFreeQuotientRing LocalSubgroupPeriodRank PeriodFamilyCongruence TorsionFreeQuotientLift PeriodLocusIdeal
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem inc_refl (E : PadicCoeffField p) : inc (le_refl E) = AlgHom.id ℤ_[p] (OE E) :=
  AlgHom.ext fun _ => rfl

theorem baseChange_wedgeFamily_point {E E' : PadicCoeffField p} {m : ℕ} (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (j : Qb →+* Qp p) (ρ : G → Matrix (Fin m) (Fin m) A.R)
    (η : ℕ → G → A.Rˣ) (x : A.R →+* OE E')
    (hO : ∀ o : LocalLiftingRing.OE E, ((x (algebraMap (LocalLiftingRing.OE E) A.R o) : OE E') : Qp p) = o) (i : ℕ) :
    bcR (liftQ A x (ringOfIntegers_prime_torsionFree E') (hc_pt A x hO) : Q A →+* OE E') (fB j ρ η (Ideal.Quotient.mk (tI A)) i) =
      fB j ρ η x i := by
  rw [baseChange_wedgeFamily, liftQ_comp]

theorem rp_fB_of_continuous (h2 : AdicFamilyPadicContinuity p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m c : ℕ} (A : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (k : Fld)
    (P : Ideal Zb) (j : Qb →+* Qp p) (ρ : G → Matrix (Fin m) (Fin m) A.R) (η : ℕ → G → A.Rˣ) (ϖ : LocalLiftingRing.OE E)
    (hI : PadicHodge.Ind j P) (hk : FiniteDimensional ℚ k)
    (hϖ : ‖((ϖ : LocalLiftingRing.OE E) : Qp p)‖ < 1 ∧ ∀ o : LocalLiftingRing.OE E, ‖((o : LocalLiftingRing.OE E) : Qp p)‖ < 1 → ϖ ∣ o) (hc : 1 ≤ c)
    (hρm : ∀ a ∈ loc k P, ∀ b ∈ loc k P, ρ (a * b) = ρ a * ρ b) (hρ1 : ρ 1 = 1)
    (hρc : ∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ loc k P, h ∈ Gal N → ∀ a b,
      (ρ h - 1) a b ∈ IsLocalRing.maximalIdeal A.R ^ K)
    (hρv : ∀ h ∈ loc k P, ∀ a b, (ρ h - 1) a b ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) A.R ϖ ^ c})
    (hηm : ∀ i, ∀ a ∈ loc k P, ∀ b ∈ loc k P, η i (a * b) = η i a * η i b)
    (hηc : ∀ i, ∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ h ∈ loc k P, h ∈ Gal N →
      ((η i h : A.Rˣ) : A.R) - 1 ∈ IsLocalRing.maximalIdeal A.R ^ K)
    (hηv : ∀ i h, h ∈ loc k P → ((η i h : A.Rˣ) : A.R) - 1 ∈ Ideal.span {algebraMap (LocalLiftingRing.OE E) A.R ϖ ^ c})
    (i : ℕ) : Rp (localGaloisComap j k P) (fB j ρ η (Ideal.Quotient.mk (tI A)) i) := by
  have e : fB j ρ η (Ideal.Quotient.mk (tI A)) i =
      bcR (Ideal.Quotient.mk (tI A)) (fB j ρ η (RingHom.id A.R) i) := by
    rw [baseChange_wedgeFamily]; rfl
  rw [e, fB_ringHom_id_eq_wdg]
  exact isContinuousRep_map₂ _ _ _ (periodRank_both h2 E A k P j ρ η ϖ hI hk hϖ hc hρm hρ1 hρc hρv hηm hηc hηv i).1

end
end PeriodPointBaseChange

theorem xK3 (p : ℕ) [Fact p.Prime] (h1 : PerOp p) (h2 : AdicFamilyPadicContinuity p) : PeriodOrderBoundNearDiagonal p := by
  intro E _ m g c A k P j ρ η ϖ IsB kB x₀ hI hk hBig hc hϖ hx0 hρm hρ1 hρc hρv hηm hηc hηv hno
  let mk := Ideal.Quotient.mk (TorsionFreeQuotientRing.tI A)
  let y₀ := TorsionFreeQuotientLift.liftQ A x₀ (TorsionFreeQuotientLift.ringOfIntegers_prime_torsionFree E) (PeriodLocusIdeal.hc_pt A x₀ hx0)
  have hs : ∀ (i : ℕ) (σ : Sg E), ∃ s : TorsionFreeQuotientRing.Q A, y₀ s ≠ 0 ∧ (1 ≤ i → i ≤ m → IsB σ →
      ∀ (E' : PadicCoeffField p) (h : E ≤ E') (y : TorsionFreeQuotientRing.Q A →ₐ[ℤ_[p]] OE E'), FiniteDimensional ℚ_[p] E' →
        y.comp (TorsionFreeQuotientLift.integersToQuotient A) = inc h → y s ≠ 0 →
        ¬ HasPer (localGaloisComap j k P) (bcR y (PeriodFamilyCongruence.fB j ρ η mk i)) (inc h) g
          (Function.update (kB i) σ (kB i σ + 1))) := by
    intro i σ
    by_cases hr : 1 ≤ i ∧ i ≤ m ∧ IsB σ
    · obtain ⟨s, hs0, hsall⟩ := h1 (TorsionFreeQuotientRing.Q A) E (TorsionFreeQuotientLift.integersToQuotient A) (Sub m i) (localGaloisComap j k P)
        (PeriodFamilyCongruence.fB j ρ η mk i) g (Function.update (kB i) σ (kB i σ + 1)) E (le_refl E) y₀
        (TorsionFreeQuotientComplete.coef A) hBig
        (PeriodPointBaseChange.rp_fB_of_continuous h2 A k P j ρ η ϖ hI hk hϖ hc hρm hρ1 hρc hρv hηm hηc hηv i) inferInstance
        (PeriodLocusIdeal.comp_pt A (le_refl E) x₀ hx0) (by
          rw [PeriodPointBaseChange.baseChange_wedgeFamily_point A j ρ η x₀ hx0, PeriodPointBaseChange.inc_refl]
          exact hno i σ hr.1 hr.2.1 hr.2.2)
      exact ⟨s, hs0, fun _ _ _ => hsall⟩
    · exact ⟨1, by simp, fun a b d => absurd ⟨a, b, d⟩ hr⟩
  choose f hf0 hf using hs
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective
    (I := TorsionFreeQuotientRing.tI A) (∏ i ∈ Finset.range (m + 1), ∏ σ : Sg E, f i σ)
  refine ⟨s, ?_, ?_⟩
  · have e : x₀ s = y₀ (mk s) := (TorsionFreeQuotientLift.liftQ_mk A x₀ _ _ s).symm
    rw [e, hs, map_prod]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun σ _ => hf0 i σ
  · intro E' h x fd hO hxs i σ hi1 hi2 hB
    have hx' : TorsionFreeQuotientLift.liftQ A x (TorsionFreeQuotientLift.ringOfIntegers_prime_torsionFree E') (PeriodLocusIdeal.hc_pt A x hO)
        (∏ i ∈ Finset.range (m + 1), ∏ σ : Sg E, f i σ) ≠ 0 := by
      rw [← hs, TorsionFreeQuotientLift.liftQ_mk]; exact hxs
    rw [map_prod] at hx'
    have h3 := Finset.prod_ne_zero_iff.1 hx' i (Finset.mem_range.2 (Nat.lt_succ_of_le hi2))
    rw [map_prod] at h3
    have h4 := Finset.prod_ne_zero_iff.1 h3 σ (Finset.mem_univ σ)
    have := hf i σ hi1 hi2 hB E' h _ fd (PeriodLocusIdeal.comp_pt A h x hO) h4
    rwa [PeriodPointBaseChange.baseChange_wedgeFamily_point A j ρ η x hO] at this

end PeriodModule
end
