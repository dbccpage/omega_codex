import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Specialisation.SpreadingOutLemmas
import Gln.Motives.AbelianVarieties.ClassicalResults.Families.VersalFamily.Main
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.ComplexFibres
import Gln.Motives.AbelianVarieties.ClassicalResults.ModuliSpaces.SiegelFamilySchemes.Immersion
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.TorsionPointsShort
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.ComplexTorusLattice

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.FaltingsTheorems
open ShtukaTheory.Abelian Matrix CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj
open AppellHumbert₂ (E Period lat)
open SiegelFamily (Frame)
open VersalFamily (sp AV Fibre Unif Univ toAbelianScheme)
open MainClauses.AbelianCuspForms (IsBaseChange AbelianScheme)
open PeriodTheorem
open HalfTwist₂.Spread (sp_comp exists_stage isPullback_stage exists_hom)

namespace Isog

theorem exists_base {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {φ : R →+* S} (τ : S →+* T)
    {X : Over (Spec (.of R))} [GrpObj X] {Y : Over (Spec (.of S))} [GrpObj Y] {Z : Over (Spec (.of T))} [GrpObj Z]
    {p : Y.left ⟶ X.left} {r : Z.left ⟶ X.left} (h : IsBaseChange φ X Y p) (h' : IsBaseChange (τ.comp φ) X Z r) :
    ∃ q : Z.left ⟶ Y.left, q ≫ p = r ∧ IsBaseChange τ Y Z q := by
  have hs : sp (τ.comp φ) = sp τ ≫ sp φ := (sp_comp φ τ).symm
  have hP : IsPullback r Z.hom X.hom (sp τ ≫ sp φ) := hs ▸ h'.isPullback
  obtain ⟨q, h1, h2⟩ := h.isPullback.exists_lift r (Z.hom ≫ sp τ) (hP.w.trans (Category.assoc _ _ _).symm)
  refine ⟨q, h1, IsPullback.of_right (h1 ▸ hP) h2 h.isPullback, fun W x y x' y' hx hy => h.isPullback.hom_ext ?_ ?_⟩
  · have e1 := h'.mul W x y (h'.down x) (h'.down y) rfl rfl
    have e2 := h.mul_left (Over.mk (W.hom ≫ sp τ)) (Over.mk (W.hom ≫ sp (τ.comp φ))) (𝟙 W.left)
      (by change 𝟙 _ ≫ W.hom ≫ _ = (W.hom ≫ _) ≫ _; rw [Category.id_comp, hs, Category.assoc]) x' y' (h'.down x) (h'.down y)
      (by change 𝟙 _ ≫ x.left ≫ _ = _; rw [hx, Category.id_comp, ← h1]; exact (Category.assoc _ _ _).symm)
      (by change 𝟙 _ ≫ y.left ≫ _ = _; rw [hy, Category.id_comp, ← h1]; exact (Category.assoc _ _ _).symm)
    refine (e2.symm.trans ((Category.id_comp _).trans e1)).trans ?_
    rw [← h1]
    exact (Category.assoc _ _ _).symm
  · refine (Over.w _).trans ?_
    change W.hom ≫ _ = ((x * y).left ≫ q) ≫ _
    rw [Category.assoc, h2, Over.w_assoc]

theorem pt_w {k : Type} [Field k] {Y : AV k} (x : Y.Pt) : x.left ≫ Y.X.hom = 𝟙 (Spec (.of k)) := (Over.w x).trans (Spec.map_id _)

theorem pt_base {k k' : Type} [Field k] [Field k'] {κ : k →+* k'} {Y : AV k} {Z : AV k'} {q : Z.X.left ⟶ Y.X.left}
    (h : IsBaseChange κ Y.X Z.X q) (x : Z.Pt) : (x.left ≫ q) ≫ Y.X.hom = sp κ :=
  ((Category.assoc _ _ _).trans (congrArg (x.left ≫ ·) h.isPullback.w)).trans
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ sp κ) (pt_w x))).trans (Category.id_comp _))

theorem exists_torsion {K : Type} [Field K] [CharZero K] {κ : AlgebraicClosure K →+* ℂ} {A : AV K} {A' : AV (AlgebraicClosure K)} {B : AV ℂ}
    {p : A'.X.left ⟶ A.X.left} {q : B.X.left ⟶ A'.X.left} (hp : IsBaseChange (algebraMap K _) A.X A'.X p) (hq : IsBaseChange κ A'.X B.X q)
    (P' : B.Pt) {N : ℕ} (hN : 0 < N) (h : P' ^ N = 1) : ∃ P : A'.Pt, P ^ N = 1 ∧ P'.left ≫ q = sp κ ≫ P.left := by
  obtain ⟨em, inj, hem, onto⟩ := MainClauses.AbelianCuspForms.torsion_points MainClauses.AbelianCuspForms.count MainClauses.AbelianCuspForms.dimension K ℂ κ A
  obtain ⟨d, hd⟩ := (MainClauses.AbelianCuspForms.base_change.2 _ _ _ _ _ _ _ _ _ _ hp hq).points (MainClauses.AbelianCuspForms.specAlong (algebraMap ℂ ℂ))
    (sp (κ.comp (algebraMap K _))) (Spec.map_comp (CommRingCat.ofHom (κ.comp (algebraMap K _))) (CommRingCat.ofHom (algebraMap ℂ ℂ)))
  obtain ⟨d', hd'⟩ := hp.points (MainClauses.AbelianCuspForms.specAlong (algebraMap (AlgebraicClosure K) (AlgebraicClosure K)))
    (sp (algebraMap K (AlgebraicClosure K))) (Spec.map_comp (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
      (CommRingCat.ofHom (algebraMap (AlgebraicClosure K) (AlgebraicClosure K))))
  have h₁ : d P' ^ N = 1 := by rw [← map_pow, h, map_one]
  obtain ⟨y, hy⟩ := onto (d P') N hN h₁
  obtain ⟨P, rfl⟩ := d'.surjective y
  refine ⟨P, d'.injective (inj ?_), hp.isPullback.hom_ext ?_ ?_⟩
  · rw [map_pow, map_pow, hy, h₁, map_one, map_one]
  · exact ((Category.assoc _ _ _).trans ((hd P').symm.trans ((congrArg (·.left) hy).symm.trans (hem _)))).trans
      ((congrArg (sp κ ≫ ·) (hd' P)).trans (Category.assoc _ _ _).symm)
  · exact (pt_base hq P').trans (((Category.assoc _ _ _).trans (congrArg (sp κ ≫ ·) (pt_w P))).trans (Category.comp_id _)).symm

theorem eq_one {k k' : Type} [Field k] [Field k'] {κ : k →+* k'} {Y : AV k} {Z : AV k'} {q : Z.X.left ⟶ Y.X.left}
    (h : IsBaseChange κ Y.X Z.X q) (x : Y.Pt) (e : (1 : Z.Pt).left ≫ q = sp κ ≫ x.left) : x = 1 := by
  have : Epi (sp κ) := by
    let := κ.toAlgebra
    exact Flat.epi_of_flat_of_surjective (Spec.map (CommRingCat.ofHom (algebraMap k k')))
  refine Over.OverMorphism.ext ((cancel_epi (sp κ)).1 (e.symm.trans ?_))
  exact (h.one_left (MainClauses.AbelianCuspForms.specAlong (algebraMap k' k')) (MainClauses.AbelianCuspForms.specAlong (algebraMap k k)) (sp κ)
    ((sp_comp (algebraMap k k) κ).trans (sp_comp κ (algebraMap k' k')).symm)).symm

theorem conj_stage {S T A C : Type} [CommRing S] [CommRing T] [CommRing A] [CommRing C] {X Y : Scheme.{0}} {x : X ⟶ Spec (.of S)}
    {b : Y ⟶ Spec (.of A)} {pr : Y ⟶ X} {a : S →+* T} {v : T →+* A} {q : Y ⟶ pullback x (sp a)} (h1 : q ≫ pullback.fst _ _ = pr)
    (h2 : q ≫ pullback.snd _ _ = b ≫ sp v) {κ : A →+* C} {σ : C →+* C} (hσ : ∀ t, σ (κ (v t)) = κ (v t)) {y z : Spec (.of C) ⟶ Y}
    (hy : y ≫ b = sp κ) (hz : z ≫ b = sp κ) (h : z ≫ pr = sp σ ≫ y ≫ pr) : z ≫ q = sp σ ≫ y ≫ q := by
  apply pullback.hom_ext
  · simpa only [Category.assoc, h1] using h
  · simp only [Category.assoc, h2, reassoc_of% hy, reassoc_of% hz, sp_comp]
    rw [show σ.comp (κ.comp v) = κ.comp v from RingHom.ext hσ]

theorem exists_field {K L R : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] [CommRing R] {X Y Z : Scheme.{0}}
    {x : X ⟶ Spec (.of K)} [QuasiCompact x] [QuasiSeparated x] {b : Y ⟶ Spec (.of L)} {p : Y ⟶ X} (hp : IsPullback p b x (sp (algebraMap K L)))
    (t : Z ⟶ Spec (.of R)) [LocallyOfFinitePresentation t] (h : R →+* L) (c : Set L) (hc : c.Finite)
    (hh : ∀ r, h r ∈ IntermediateField.adjoin K c) (G : Y ⟶ Z) (hG : G ≫ t = b ≫ sp h) :
    ∃ M : IntermediateField K L, FiniteDimensional K M ∧ (∀ r, h r ∈ M) ∧ ∀ (κ : L →+* ℂ) (σ : ℂ →+* ℂ) (y z : Spec (.of ℂ) ⟶ Y),
      (∀ m ∈ M, σ (κ m) = κ m) → y ≫ b = sp κ → z ≫ b = sp κ → z ≫ p = sp σ ≫ y ≫ p → z ≫ G = sp σ ≫ y ≫ G := by
  let S := IntermediateField.adjoin K c
  let a' : R →+* S := h.codRestrict S hh
  have e : (algebraMap S L).comp (algebraMap K S) = algebraMap K L := rfl
  have e' : (algebraMap S L).comp a' = h := rfl
  obtain ⟨q, a1, a2⟩ := exists_stage e hp.w
  obtain ⟨q', b1, b2⟩ := exists_stage e' hG
  obtain ⟨T, r, G₀, ⟨s, hs⟩, r1, r2, hg⟩ := exists_hom (isPullback_stage e hp a1 a2) (pullback.snd t (sp a')) (fun _ : Unit => q') fun _ => b2
  have : Finite (c ∪ (s : Set L) : Set L) := (hc.union s.finite_toSet).to_subtype
  have le : S ≤ IntermediateField.adjoin K (c ∪ (s : Set L)) := IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  have hT : ∀ m ∈ T, m ∈ IntermediateField.adjoin K (c ∪ (s : Set L)) := fun m hm => by
    rw [← hs] at hm
    induction hm using Algebra.adjoin_induction with
    | mem m hm => exact IntermediateField.subset_adjoin _ _ (Or.inr hm)
    | algebraMap m => exact le m.2
    | add _ _ _ _ hx hy => exact add_mem hx hy
    | mul _ _ _ _ hx hy => exact mul_mem hx hy
  refine ⟨.adjoin K (c ∪ (s : Set L)), IntermediateField.finiteDimensional_adjoin fun m _ => Algebra.IsIntegral.isIntegral m,
    fun r => le (hh r), fun κ σ y z hσ hy hz k => ?_⟩
  have h1 := conj_stage a1 a2 (fun m => hσ _ (le m.2)) hy hz k
  have h2 := conj_stage r1 r2 (fun m => hσ _ (hT _ m.2)) hy hz h1
  have k₁ : G = r ≫ G₀ () ≫ pullback.fst _ _ := by rw [← Category.assoc, (hg ()).2, b1]
  have h3 := congrArg (· ≫ G₀ () ≫ pullback.fst _ _) h2
  simpa only [Category.assoc, ← k₁] using h3

theorem exists_fld {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L] (M : IntermediateField K L) [FiniteDimensional K M]
    (κ : L →+* ℂ) : ∃ k : Fld, FiniteDimensional ℚ k ∧ ∀ m ∈ M, κ m ∈ k := by
  have : NumberField M := NumberField.of_module_finite K M
  let j : M →ₐ[ℚ] ℂ := (κ.comp (algebraMap M L)).toRatAlgHom
  exact ⟨j.fieldRange, (AlgEquiv.ofInjectiveField j).toLinearEquiv.finiteDimensional, fun m hm => ⟨⟨m, hm⟩, rfl⟩⟩

theorem mem_of_co {g d : ℕ} (U : Univ g d) {S σ : Type} [CommRing S] [SetLike σ S] [SubringClass σ S] (O : σ) (φ : U.R →+* S)
    (hφ : ∀ i, U.co φ i ∈ O) (r : U.R) : φ r ∈ O := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : φ (Ideal.Quotient.mk U.I (MvPolynomial.C a)) = (a : S) := eq_intCast (φ.comp ((Ideal.Quotient.mk U.I).comp MvPolynomial.C)) a
    rw [this]
    exact intCast_mem O a
  | add p q hp hq =>
    rw [map_add, map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul]
    exact mul_mem hp (hφ i)

theorem div_mulVec {g : ℕ} (f : Mx g ℤ) (a : HomologyBasisIndex g → ℤ) (N : ℝ) :
    (intMat ℝ f *ᵥ fun i => (a i : ℝ) / N) = fun i => ((f *ᵥ a) i : ℝ) / N := by
  funext i
  simp only [mulVec, dotProduct, map_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div, mul_div_assoc]

theorem det_ne_zero {g : ℕ} {B C C' : AV ℂ} {u : Unif B g} {v : Unif C g} {v' : Unif C' g} {Φ : B.X ⟶ C.X} {Φ' : B.X ⟶ C'.X} {f f' : Mx g ℤ}
    (h : ∀ a, v.e (.ofAdd (v.period (intMat ℝ f *ᵥ a))) = u.e (.ofAdd (u.period a)) ≫ Φ)
    (h' : ∀ a, v'.e (.ofAdd (v'.period (intMat ℝ f' *ᵥ a))) = u.e (.ofAdd (u.period a)) ≫ Φ')
    (k : ∀ (P : B.Pt) (N : ℕ), 0 < N → P ^ N = 1 → P ≫ Φ' = 1 → P ≫ Φ = 1) (hf : f.det ≠ 0) : f'.det ≠ 0 := by
  intro h0
  obtain ⟨a, ha, h1⟩ := exists_mulVec_eq_zero_iff.2 h0
  refine hf (exists_mulVec_eq_zero_iff.1 ⟨a, ha, funext fun i => ?_⟩)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ((f *ᵥ a) i).natAbs < N := ⟨_, Nat.lt_succ_self _⟩
  have hN0 : 0 < N := Nat.zero_lt_of_lt hN
  have hN1 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN0.ne'
  have h2 := k (u.e (.ofAdd (u.period fun i => (a i : ℝ) / N))) N hN0 (by
    rw [← map_pow, ← ofAdd_nsmul, ← map_nsmul, u.ker]
    exact fun i => ⟨a i, by rw [Pi.smul_apply, nsmul_eq_mul, mul_div_cancel₀ _ hN1]⟩) (by
    rw [← h', div_mulVec, v'.ker, h1]
    exact fun i => ⟨0, by simp⟩)
  rw [← h, div_mulVec, v.ker] at h2
  obtain ⟨c, hc⟩ := h2 i
  have h3 : (f *ᵥ a) i = N * c := by exact_mod_cast ((div_eq_iff hN1).1 hc).trans (mul_comm _ _)
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨c, h3⟩ (by simpa using hN)

theorem same_move {I : Type} (σ : ℂ →+* ℂ) {P P' Q Q' : I → ℂ} (h : Same P P') (h' : Same Q Q') (k : Same (σ ∘ P) Q) : Same (σ ∘ P') Q' := by
  obtain ⟨-, c, rfl⟩ := h
  obtain ⟨-, c', rfl⟩ := h'
  obtain ⟨h0, d, hd⟩ := k
  have e : σ ∘ (c • P') = σ c • σ ∘ P' := funext fun i => by simp
  rw [e] at h0 hd
  rw [smul_ne_zero_iff] at h0
  exact ⟨h0.2, (σ c)⁻¹ * (d * c'), by rw [mul_smul, mul_smul, ← hd, inv_smul_smul₀ h0.1]⟩

theorem frames : SiegelFamily.SFrames :=
  have w : SiegelFamily.VersalFamilyInputs := ⟨VersalFamily.coords, VersalFamily.abelianScheme_fibre_properties, VersalFamily.type_holds, VersalFamily.invariant, VersalFamily.versal_holds, VersalFamily.on⟩
  SiegelFamily.sFrames w AppellHumbert₂.theta_lift (SiegelFamily.uniformisationEmbeddingImmersion_of_inputs w)

end Isog
open Isog

theorem isog (h₁ : SPolar) (h₂ : SiegelFamily.PrincipalTorusInLevelThreeFamily) (h₃ : SSpread) (h₄ : MemberDefinedOverCoordinateField) : IsogenousToEmbeddedPrincipalTorus := by
  classical
  intro K _ _ κ g A B pr hB hg
  obtain ⟨W⟩ := VersalFamily.nonempty_witness
  obtain ⟨Θ, ⟨Lk⟩⟩ := frames 2 g 3 _ _ _ (W.D g) (by decide) W.sign
  obtain ⟨u, Ω, f, L, hΩ, hf, hL⟩ := h₁ g B hg
  obtain ⟨z, T, L₂, hT, hz⟩ := h₂ 2 g 3 _ _ _ (W.D g) Θ (W.versal g) Lk rfl Ω hΩ
  have sc := VersalFamily.abelianScheme_fibre_properties g _ _ (W.U g).𝒜
  have s (χ) := ((sc.2.2 ℂ χ).2 ((W.D g).fc χ)).1
  have per (y : SiegelFamily.Pts (W.D g).family) : (W.D g).family.period y = ((W.D g).unif (Lk.φ y)).period :=
    (congrArg (W.D g).period (Lk.co y).symm).trans ((W.D g).period_spec _)
  have hL₁ (a) : ((L₂.toContinuousLinearEquiv : E g →L[ℂ] E g).comp L) (u.period a) =
      ((W.D g).unif (Lk.φ z)).period (intMat ℝ (T * f) *ᵥ a) := by
    have e : intMat ℝ (T * f) = intMat ℝ T * intMat ℝ f := Matrix.map_mul (f := Int.castRingHom ℝ)
    rw [e, ← mulVec_mulVec, ← per]
    exact (congrArg L₂ (hL a)).trans (hz _).symm
  obtain ⟨Φ, mΦ, hΦ⟩ := VersalFamily.chow_holds g g _ _ u ((W.D g).unif (Lk.φ z)) (T * f) _ hg (s _) hL₁
  obtain ⟨A', p, hp, -⟩ := MainClauses.AbelianCuspForms.base_change.1 K (AlgebraicClosure K) (algebraMap K _) A.X
  obtain ⟨q, rfl, hq⟩ := exists_base κ hp hB
  obtain ⟨h, -, hh⟩ := h₃ _ _ κ A' B q (toAbelianScheme (W.U g).𝒜) (Lk.φ z) (Finset.univ.image ((W.U g).co (Lk.φ z))) ((W.D g).fc _) Φ hq sc.1
    (mem_of_co _ _ _ fun i => Subring.subset_closure (Or.inr (by simp))) mΦ
  obtain ⟨F₀⟩ := (sc.2.2 _ h).1
  obtain ⟨Φ₀, m₀, h₀⟩ := hh F₀
  obtain ⟨z', hz'⟩ := Lk.φ.surjective (κ.comp h)
  obtain ⟨q', e', hq'⟩ := exists_base κ F₀.isBase ((W.D g).fc (κ.comp h)).isBase
  obtain ⟨Φ', hΦ'⟩ := hq'.exists_up B.X (q ≫ Φ₀.left) (by rw [Category.assoc, Over.w, hq.isPullback.w])
  obtain ⟨f', L', hL', k'⟩ := VersalFamily.linear g g _ _ u ((W.D g).unif (κ.comp h)) Φ' hg (s _) (hq.isMonHom hq' Φ₀ Φ' hΦ')
  obtain ⟨M, hM, mem, cj⟩ := exists_field hp.isPullback (toAbelianScheme (W.U g).𝒜).X.hom h (Set.range ((W.U g).co h)) (Set.finite_range _)
    (mem_of_co _ _ _ fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩) (Φ₀.left ≫ F₀.pr)
    (by rw [Category.assoc, F₀.isBase.isPullback.w, Over.w_assoc])
  obtain ⟨k, hk, mk⟩ := exists_fld M κ
  have co' : (W.U g).co (κ.comp h) = z'.1 := hz' ▸ Lk.co z'
  have pt (y : B.Pt) : (y ≫ Φ').left ≫ q' = (y.left ≫ q) ≫ Φ₀.left :=
    (Category.assoc _ _ _).trans ((congrArg (y.left ≫ ·) hΦ').trans (Category.assoc _ _ _).symm)
  refine ⟨u, _, Θ.fr z', k, f', L', hk, fun a => mk _ (M.algebraMap_mem a),
    h₄ 2 g 3 _ _ _ (W.D g) Θ (W.versal g) Lk z' k fun i => co' ▸ mk _ (mem _), ?_, fun a => ?_, fun σ w w' hσ e => ?_⟩
  · refine det_ne_zero (fun a => by rw [← hL₁, hΦ]) (fun a => by rw [← hL', k']) (fun P' N hN hP h1 => ?_)
      (by rw [det_mul]; exact mul_ne_zero ((isUnit_iff_isUnit_det T).1 hT).ne_zero hf)
    obtain ⟨P, hP₁, hP₂⟩ := exists_torsion hp hq P' hN hP
    refine (h₀ P P' N hN hP₁ hP₂).1 (eq_one hq' _ ?_)
    rw [← h1]
    exact (pt P').trans ((congrArg (· ≫ Φ₀.left) hP₂).trans (Category.assoc _ _ _))
  · rw [Θ.period, per, hz']
    exact hL' a
  · have up (w) : (W.D g).up (κ.comp h) (L' w) = ((u.e (.ofAdd w)).left ≫ q) ≫ Φ₀.left ≫ F₀.pr :=
      (congrArg ((W.D g).fc (κ.comp h)).pt (k' w)).trans ((congrArg (_ ≫ ·) e'.symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F₀.pr) (pt _)).trans (Category.assoc _ _ _))))
    have c := cj κ σ _ _ (fun m hm => hσ _ (mk m hm)) (pt_base hq (u.e (.ofAdd w))) (pt_base hq (u.e (.ofAdd w')))
      ((Category.assoc _ _ _).trans (e.trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)))
    have c' := VersalFamily.VersalFamilyBasic.same_map VersalFamily.coords _ (σ : ℂ →+* ℂ) ((W.D g).theta_spec (κ.comp h) (L' w)) ((W.D g).theta_spec (κ.comp h) (L' w'))
      ((congrArg (_ ≫ ·) (up w)).trans (c.symm.trans (up w').symm))
    rw [co'] at c'
    exact same_move σ (Θ.theta z' _) (Θ.theta z' _) c'

end AbelianMotives.ClassicalResults₂.FaltingsTheorems
