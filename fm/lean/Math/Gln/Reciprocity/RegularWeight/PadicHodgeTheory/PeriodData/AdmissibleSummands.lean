import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.SenTheorem
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.DeRhamClasses.SenTraceBound
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.TraceDualBasis
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
section

open scoped Matrix
open Matrix

namespace PhiModuleTheory.X
noncomputable section

namespace IdempotentAdmissibleSummand

theorem idem_fac {k : Type} [Field k] [CharZero k] {N n : ℕ} (e : Matrix (Fin N) (Fin N) k)
    (he : e * e = e) (ht : e.trace = n) :
    ∃ (C : Matrix (Fin N) (Fin n) k) (C' : Matrix (Fin n) (Fin N) k), C' * e * C = 1 := by
  let f := Matrix.toLin' e
  have hf : IsIdempotentElem f := by
    refine LinearMap.ext fun v => ?_
    simp only [Module.End.mul_apply, f, Matrix.toLin'_apply, Matrix.mulVec_mulVec, he]
  have hP : LinearMap.IsProj (LinearMap.range f) f := (LinearMap.isProj_range_iff_isIdempotentElem f).2 hf
  have hr : Module.finrank k (LinearMap.range f) = n := by
    have := hP.trace
    rw [Matrix.trace_toLin'_eq, ht] at this
    exact_mod_cast this.symm
  let b : Module.Basis (Fin n) k (LinearMap.range f) := Module.finBasisOfFinrankEq k _ hr
  let c : (Fin n → k) →ₗ[k] (Fin N → k) := (LinearMap.range f).subtype ∘ₗ b.equivFun.symm.toLinearMap
  let g : (Fin N → k) →ₗ[k] (Fin n → k) := b.equivFun.toLinearMap ∘ₗ f.rangeRestrict
  refine ⟨LinearMap.toMatrix' c, LinearMap.toMatrix' g, ?_⟩
  have h1 : g ∘ₗ f ∘ₗ c = LinearMap.id := LinearMap.ext fun v => by
    have m : c v ∈ LinearMap.range f := (b.equivFun.symm v).2
    have e1 : f (c v) = c v := hP.map_id _ m
    change b.equivFun (f.rangeRestrict (f (c v))) = v
    rw [show f.rangeRestrict (f (c v)) = b.equivFun.symm v from Subtype.ext ((congrArg f e1).trans e1)]
    exact b.equivFun.apply_symm_apply v
  have h2 : LinearMap.toMatrix' g * LinearMap.toMatrix' f * LinearMap.toMatrix' c =
      LinearMap.toMatrix' (g ∘ₗ f ∘ₗ c) := by
    rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, Matrix.mul_assoc]
  rw [show e = LinearMap.toMatrix' f from (LinearMap.toMatrix'_toLin' e).symm, h2, h1, LinearMap.toMatrix'_id]

theorem gen_pt {k : Type} [Field k] [Infinite k] {N n : ℕ} {ι : Type} [Fintype ι]
    (e : ι → Matrix (Fin N) (Fin N) k)
    (h : ∀ i, ∃ (C : Matrix (Fin N) (Fin n) k) (C' : Matrix (Fin n) (Fin N) k), C' * e i * C = 1) :
    ∃ (C : Matrix (Fin N) (Fin n) k) (C' : Matrix (Fin n) (Fin N) k), ∀ i, (C' * e i * C).det ≠ 0 := by
  let Cv : ((Fin N × Fin n) ⊕ (Fin n × Fin N) → k) → Matrix (Fin N) (Fin n) k := fun x => Matrix.of fun a b => x (Sum.inl (a, b))
  let Cv' : ((Fin N × Fin n) ⊕ (Fin n × Fin N) → k) → Matrix (Fin n) (Fin N) k := fun x => Matrix.of fun a b => x (Sum.inr (a, b))
  let Xl : Matrix (Fin N) (Fin n) (MvPolynomial ((Fin N × Fin n) ⊕ (Fin n × Fin N)) k) := Matrix.of fun a b => MvPolynomial.X (Sum.inl (a, b))
  let Xr : Matrix (Fin n) (Fin N) (MvPolynomial ((Fin N × Fin n) ⊕ (Fin n × Fin N)) k) := Matrix.of fun a b => MvPolynomial.X (Sum.inr (a, b))
  let Ce : ι → Matrix (Fin N) (Fin N) (MvPolynomial ((Fin N × Fin n) ⊕ (Fin n × Fin N)) k) := fun i => (e i).map MvPolynomial.C
  let Q : ι → MvPolynomial ((Fin N × Fin n) ⊕ (Fin n × Fin N)) k := fun i => (Xr * Ce i * Xl).det
  have hQ : ∀ x i, MvPolynomial.eval x (Q i) = (Cv' x * e i * Cv x).det := fun x i => by
    have e1 : Xl.map (MvPolynomial.eval x) = Cv x := by ext a b; simp [Cv, Xl]
    have e2 : Xr.map (MvPolynomial.eval x) = Cv' x := by ext a b; simp [Cv', Xr]
    have e3 : (Ce i).map (MvPolynomial.eval x) = e i := by ext a b; simp [Ce]
    simp only [Q]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul, e1, e2, e3]
  have hne : ∀ i, Q i ≠ 0 := fun i h0 => by
    obtain ⟨C, C', hC⟩ := h i
    let x : (Fin N × Fin n) ⊕ (Fin n × Fin N) → k := fun v => Sum.elim (fun z => C z.1 z.2) (fun z => C' z.1 z.2) v
    have a1 : Cv x = C := by ext a b; rfl
    have a2 : Cv' x = C' := by ext a b; rfl
    have := hQ x i
    rw [h0, map_zero, a1, a2, hC, Matrix.det_one] at this
    exact zero_ne_one this
  have hP : ∏ i, Q i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hne i
  obtain ⟨x, hx⟩ : ∃ x, MvPolynomial.eval x (∏ i, Q i) ≠ 0 := by
    by_contra! hc
    exact hP (MvPolynomial.funext fun x => by rw [hc x, map_zero])
  refine ⟨Cv x, Cv' x, fun i => ?_⟩
  rw [← hQ]
  rw [map_prod] at hx
  exact Finset.prod_ne_zero_iff.1 hx i (Finset.mem_univ _)

theorem exists_isUnit_det_of_idempotent {k F : Type} [Field k] [IsAlgClosed k] [CharZero k] [CommRing F] [Algebra k F]
    [Module.Finite k F] {N n : ℕ} (e : Matrix (Fin N) (Fin N) F) (he : e * e = e) (ht : e.trace = n) :
    ∃ (C : Matrix (Fin N) (Fin n) k) (C' : Matrix (Fin n) (Fin N) k),
      IsUnit (C'.map (algebraMap k F) * e * C.map (algebraMap k F)).det := by
  have : IsArtinianRing F := IsArtinianRing.of_finite k F
  have : Fintype (MaximalSpectrum F) := Fintype.ofFinite _
  let r : ∀ m : MaximalSpectrum F, k →+* F ⧸ m.asIdeal := fun m =>
    (Ideal.Quotient.mk m.asIdeal).comp (algebraMap k F)
  have hb : ∀ m, Function.Bijective (r m) := fun m =>
    IsAlgClosed.ringHom_bijective_of_isIntegral _ fun y => by
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact (Algebra.IsIntegral.isIntegral (R := k) z).map (Ideal.Quotient.mkₐ k m.asIdeal)
  choose e' he' using fun (m : MaximalSpectrum F) (a b : Fin N) =>
    (hb m).2 (Ideal.Quotient.mk m.asIdeal (e a b))
  have hm : ∀ m, (Matrix.of (e' m)).map (r m) = e.map (Ideal.Quotient.mk m.asIdeal) := fun m => by
    ext a b; exact he' m a b
  have hi : ∀ m, ∃ (C : Matrix (Fin N) (Fin n) k) (C' : Matrix (Fin n) (Fin N) k),
      C' * Matrix.of (e' m) * C = 1 := fun m => by
    refine idem_fac _ (Matrix.map_injective (hb m).1 ?_) ((hb m).1 ?_)
    · beta_reduce
      rw [Matrix.map_mul, hm, ← Matrix.map_mul, he]
    · have : ∀ i, r m (e' m i i) = Ideal.Quotient.mk m.asIdeal (e i i) := fun i => he' m i i
      simp only [Matrix.trace, Matrix.diag, map_sum, map_natCast, Matrix.of_apply, this]
      rw [← map_sum]
      exact (congrArg _ ht).trans (map_natCast _ _)
  obtain ⟨C, C', hC⟩ := gen_pt (fun m => Matrix.of (e' m)) hi
  refine ⟨C, C', by_contra fun hu => ?_⟩
  obtain ⟨m, hm1, hm2⟩ := exists_max_ideal_of_mem_nonunits hu
  refine hC ⟨m, hm1⟩ ((hb ⟨m, hm1⟩).1 ?_)
  have := (Ideal.Quotient.eq_zero_iff_mem (I := m)).2 hm2
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul, Matrix.map_map,
    Matrix.map_map] at this
  rw [map_zero, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul]
  exact (congrArg Matrix.det (by rw [hm]; rfl)).trans this

theorem e_inv {T : Type} [CommRing T] {N n : ℕ} (W Wi Wg Wig r0 r0i : Matrix (Fin N) (Fin N) T)
    (r ri : Matrix (Fin n) (Fin n) T) (a : Matrix (Fin n) (Fin N) T) (b : Matrix (Fin N) (Fin n) T)
    (h1 : W * Wi = 1) (h2 : Wig * Wg = 1) (h3 : r0 * Wg = W) (h4 : r0i * r0 = 1) (h5 : r0 * r0i = 1)
    (h6 : r * ri = 1) (h7 : ri * r = 1) (h8 : a * r0 = r * a) (h9 : r0 * b = b * r) :
    Wig * b * (a * Wg) = Wi * b * (a * W) := by
  have k1 : Wg = r0i * W := by rw [← h3, ← Matrix.mul_assoc, h4, Matrix.one_mul]
  have k2 : Wig = Wi * r0 := by
    calc Wig = Wig * (Wg * (Wi * r0)) := by
          rw [k1, Matrix.mul_assoc, ← Matrix.mul_assoc W, h1, Matrix.one_mul, h4, Matrix.mul_one]
      _ = Wi * r0 := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have k3 : a * r0i = ri * a := by
    calc a * r0i = ri * r * a * r0i := by rw [h7, Matrix.one_mul]
      _ = ri * (a * r0) * r0i := by rw [h8, Matrix.mul_assoc ri]
      _ = ri * a := by rw [Matrix.mul_assoc, Matrix.mul_assoc, h5, Matrix.mul_one]
  rw [k1, k2]
  calc Wi * r0 * b * (a * (r0i * W)) = Wi * (r0 * b) * ((a * r0i) * W) := by
        simp only [Matrix.mul_assoc]
    _ = Wi * b * (a * W) := by
        rw [h9, k3]; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc r, h6, Matrix.one_mul]


open PadicHodge PadicHodge.W in
theorem admissible_of_summand {p : ℕ} [Fact p.Prime] {T : Type} [CommRing T] [Algebra (Qp p) T]
    {σ : Γ p → T →ₐ[Qp p] T} {H : Subgroup (Γ p)} {N n : ℕ} {ρ0 : LRep p N} {ρ : LRep p n}
    (A0 : Matrix (Fin n) (Fin N) (Qp p)) (B0 : Matrix (Fin N) (Fin n) (Qp p)) (hAB : A0 * B0 = 1)
    (hA : ∀ g ∈ H, A0 * (ρ0 g).val = (ρ g).val * A0) (hB : ∀ g ∈ H, (ρ0 g).val * B0 = B0 * (ρ g).val)
    (hi : ∀ x, (∀ g ∈ H, σ g x = x) → IsIntegral (Qp p) x) (h : IsAdmissibleOver σ H ρ0) : IsAdmissibleOver σ H ρ := by
  obtain ⟨W, hW⟩ := h
  let f := algebraMap (Qp p) T
  let a := A0.map f
  let b := B0.map f
  let M := a * W.val
  let R := W⁻¹.val * b
  have hMR : M * R = 1 := by
    simp only [M, R, a, b, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W.val, W.mul_inv, Matrix.one_mul, ← Matrix.map_mul, hAB, Matrix.map_one _ (map_zero f) (map_one f)]
  let e := R * M
  have he : e * e = e := by
    simp only [e]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc M, hMR, Matrix.one_mul]
  have ht : e.trace = n := by
    simp only [e]; rw [Matrix.trace_mul_comm, hMR, Matrix.trace_one, Fintype.card_fin]
  have mm : ∀ g {l m o : ℕ} (X : Matrix (Fin l) (Fin m) T) (Y : Matrix (Fin m) (Fin o) T),
      (X * Y).map (σ g) = X.map (σ g) * Y.map (σ g) := fun g _ _ _ X Y => Matrix.map_mul (f := (σ g).toRingHom)
  have cst : ∀ g {l m : ℕ} (X : Matrix (Fin l) (Fin m) (Qp p)), (X.map f).map (σ g) = X.map f := fun g _ _ X => by
    ext i j; simp [f]
  have m1 : Matrix.map (1 : Matrix (Fin N) (Fin N) (Qp p)) f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
  have m2 : Matrix.map (1 : Matrix (Fin n) (Fin n) (Qp p)) f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
  have einv : ∀ g ∈ H, e.map (σ g) = e := fun g hg => by
    have w1 : (ρ0 g).val.map f * W.val.map (σ g) = W.val := hW g hg
    have cb : b.map (σ g) = b := cst g B0
    have ca : a.map (σ g) = a := cst g A0
    show ((W⁻¹.val * b) * (a * W.val)).map (σ g) = (W⁻¹.val * b) * (a * W.val)
    rw [mm, mm, mm, cb, ca]
    refine e_inv W.val W⁻¹.val _ _ ((ρ0 g).val.map f) ((ρ0 g)⁻¹.val.map f) ((ρ g).val.map f) ((ρ g)⁻¹.val.map f)
      a b W.mul_inv ?_ w1 ?_ ?_ ?_ ?_ ?_ ?_
    · rw [← mm, W.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    · rw [← Matrix.map_mul, (ρ0 g).inv_mul, m1]
    · rw [← Matrix.map_mul, (ρ0 g).mul_inv, m1]
    · rw [← Matrix.map_mul, (ρ g).mul_inv, m2]
    · rw [← Matrix.map_mul, (ρ g).inv_mul, m2]
    · rw [← Matrix.map_mul, ← Matrix.map_mul, hA g hg]
    · rw [← Matrix.map_mul, ← Matrix.map_mul, hB g hg]
  let F := Algebra.adjoin (Qp p) (Set.range fun z : Fin N × Fin N => e z.1 z.2)
  have : Module.Finite (Qp p) F := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _) (by
    rintro _ ⟨z, rfl⟩
    exact hi _ fun g hg => congrFun (congrFun (einv g hg) z.1) z.2)
  let ι : F →+* T := F.val.toRingHom
  let e' : Matrix (Fin N) (Fin N) F := Matrix.of fun i j => ⟨e i j, Algebra.subset_adjoin ⟨(i, j), rfl⟩⟩
  have hv : e'.map ι = e := by ext; rfl
  have he' : e' * e' = e' := Matrix.map_injective (f := ι) Subtype.val_injective (by beta_reduce; rw [Matrix.map_mul, hv, he])
  have ht' : e'.trace = n := Subtype.val_injective (by
    change ι e'.trace = ι n
    rw [map_natCast, ← ht]
    simp only [Matrix.trace, Matrix.diag, map_sum]
    rfl)
  obtain ⟨C, C', hu⟩ := IdempotentAdmissibleSummand.exists_isUnit_det_of_idempotent (k := Qp p) e' he' ht'
  have cf : ∀ {l m : ℕ} (X : Matrix (Fin l) (Fin m) (Qp p)), (X.map (algebraMap (Qp p) F)).map ι = X.map f :=
    fun X => by ext; simp [ι, f]
  have hu2 : IsUnit (C'.map f * e * C.map f).det := by
    have := hu.map ι
    rwa [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul, cf, cf, hv] at this
  have hu3 : IsUnit (M * C.map f).det := by
    have : C'.map f * e * C.map f = (C'.map f * R) * (M * C.map f) := by simp only [e, Matrix.mul_assoc]
    rw [this, Matrix.det_mul] at hu2
    exact isUnit_of_mul_isUnit_right hu2
  refine ⟨((Matrix.isUnit_iff_isUnit_det _).2 hu3).unit, fun g hg => ?_⟩
  change (ρ g).val.map f * (a * W.val * C.map f).map (σ g) = a * W.val * C.map f
  rw [mm, mm, cst, cst, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    show (ρ g).val.map f * a = a * (ρ0 g).val.map f by rw [← Matrix.map_mul, ← Matrix.map_mul, hA g hg],
    Matrix.mul_assoc a, show (ρ0 g).val.map f * W.val.map (σ g) = W.val from hW g hg]

end IdempotentAdmissibleSummand
end
end PhiModuleTheory.X
end
section

open Polynomial
open scoped TensorProduct Classical Matrix

namespace PhiModuleTheory.X
open PadicHodge PadicHodge.W PadicHodge.Z
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace SemistableSummand

theorem κT_inj : Function.Injective (κT (p := p)) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨d, y, hy⟩ := clear fun _ : Unit => x
  have h1 := congrArg κT (hy ())
  rw [κT_b, map_mul, hx, mul_zero] at h1
  have h2 : y () = 0 := ιp_inj ((dD_injective (h1.trans (map_zero _).symm)).trans (map_zero _).symm)
  exact (tT_unit.pow d).mul_right_eq_zero.1 (by rw [← hy (), h2, map_zero])

theorem inv_TT {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) (x : TT p)
    (h : ∀ g ∈ U, algClosureTensorMap (σT _ g) x = x) : IsIntegral (Qp p) x :=
  (isIntegral_algHom_iff (coeffTensorMap _ κT) (coeffTensorMap_injective κT_inj)).1
    (inv_int hU _ fun g hg => by rw [← cmap_tmap_eq_tmap_cmap (κT_σ g), h g hg])

theorem inv_X {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) (f : (TT p)[X])
    (h : ∀ g ∈ U, σX g f = f) : IsIntegral (Qp p) f := by
  obtain ⟨a, rfl⟩ : ∃ a, f = C a := ⟨_, X_inv hU h⟩
  exact (inv_TT hU a fun g hg => C_injective (by rw [← σX_C]; exact h g hg)).map (CAlgHom (R := Qp p))

def xo : ℤ_[p] →ₐ[ℤ_[p]] OE (⊥ : PadicCoeffField p) := Algebra.ofId _ _

theorem coeffChange_bmax_acris (y : Acris p) : (mx (xo (p := p))).B (algebraMap (AmaxWithCoefficients p ℤ_[p]) (BmaxPlusWithCoefficients p ℤ_[p]) (cM p _ y)) =
    algebraMap (AmaxWithCoefficients p (OE (⊥ : PadicCoeffField p))) _ (cM p _ y) := by
  rw [Mor.B_alg]
  refine congrArg _ (compMap_comp _ _ _ _ _ _ _ _ _ (fun z => Subtype.ext ?_) _)
  exact RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (p : Ainf p))
    (j := (mx xo).P.comp (iP p ℤ_[p])) (k := iP p (OE (⊥ : PadicCoeffField p))) (RingHom.ext fun y => by
      simp [iP_algebraMap, Mor.P_alg, Mor.morphism_map_ainf, mx])) z.1

open SemistablePolynomialExtension in
theorem exists_equivariant_algHom_to_bst : ∃ Φ : (TT p)[X] →ₐ[Qp p] Qp p ⊗[ℤ_[p]] Bst p,
    ∀ g f, Φ (σX g f) = algClosureTensorMap (σS g) (Φ f) := by
  obtain ⟨G, a1, hu, a3, a4⟩ := CrystallineCoefficientTwist.exists_equivariant_map_to_bcris (⊥ : PadicCoeffField p)
  let G1 : B0 p →+* Qp p ⊗[ℤ_[p]] Bcris p := G.comp (mx (xo (p := p))).B
  have u1 : IsUnit (G1 (tB p ℤ_[p])) := by
    change IsUnit (G ((mx xo).B (tB p ℤ_[p])))
    rw [coeffMap_period_t]; exact hu
  obtain ⟨κ1, hκ⟩ : ∃ κ1 : B1 p →+* Qp p ⊗[ℤ_[p]] Bcris p, ∀ y, κ1 (bT p _ y) = G1 y :=
    ⟨IsLocalization.Away.lift (tB p ℤ_[p]) (g := G1) u1, IsLocalization.Away.lift_eq _ _⟩
  have κσ : ∀ g x, κ1 (σT _ g x) = algClosureTensorMap (σB g) (κ1 x) := fun g x =>
    T_ext (f := κ1.comp (σT _ g).toRingHom) (g := (algClosureTensorMap (σB g)).toRingHom.comp κ1) (fun y => by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [σT_b, hκ, hκ]
      simp only [G1, RingHom.comp_apply]
      rw [coeffMap_galois_comm, a3]) x
  have az : ∀ a : ℤ_[p], κ1 (algebraMap ℤ_[p] (B1 p) a) = algebraMap ℤ_[p] _ a := fun a => by
    change κ1 (bT p _ (zB p _ a)) = _
    rw [hκ]
    simp only [G1, RingHom.comp_apply, zB]
    rw [Mor.morphism_map_toBmax, Mor.morphism_map_ainf]
    change G (rB p _ (iR p _ (algebraMap ℤ_[p] (Ainf p) a))) = _
    rw [← aR_alg, a1]
    rfl
  let κA : B1 p →ₐ[ℤ_[p]] Qp p ⊗[ℤ_[p]] Bcris p := ⟨κ1, az⟩
  let Φ0 : TT p →ₐ[Qp p] Qp p ⊗[ℤ_[p]] Bcris p :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) κA fun _ _ => .all _ _
  have Φσ : ∀ g x, Φ0 (algClosureTensorMap (σT _ g) x) = algClosureTensorMap (σB g) (Φ0 x) := fun g x => by
    induction x with
    | zero => simp
    | tmul a b =>
      simp only [algClosureTensorMap, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Φ0, Algebra.TensorProduct.lift_tmul]
      rw [map_mul, show (Algebra.TensorProduct.map (AlgHom.id (Qp p) (Qp p)) (σB g)) ((Algebra.ofId (Qp p) _) a) =
        Algebra.ofId (Qp p) _ a from AlgHom.commutes _ a]
      congr 1
      exact κσ g b
    | add a b h h' => simp only [map_add, h, h']
  refine ⟨evX (inS.comp Φ0) (1 ⊗ₜ ((p : Bst p) * X)), fun g f => ?_⟩
  refine X_ext (f := (evX (inS.comp Φ0) (1 ⊗ₜ ((p : Bst p) * X))).comp (σX g))
    (g := (algClosureTensorMap (σS g)).comp (evX (inS.comp Φ0) (1 ⊗ₜ ((p : Bst p) * X)))) (fun a => ?_) ?_ f
  · simp only [AlgHom.comp_apply, σX_C, evalAlgHom_C]
    rw [Φσ, inS_tmap_galois]
  · simp only [AlgHom.comp_apply, σX_X, evalAlgHom_X, map_add, evalAlgHom_C]
    have := polynomialToBst_galois G a3 a4 g X
    simp only [coe_eval₂RingHom, eval₂_X] at this
    rw [map_add, polynomialToBst_X, polynomialToBst_C] at this
    rw [← this]
    congr 2
    change Φ0 (1 ⊗ₜ bT p _ (cK g)) = G (kummerLogElement _ g)
    simp only [Φ0, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    change κ1 (bT p _ (cK g)) = _
    rw [hκ]
    simp only [G1, RingHom.comp_apply, cK, kummerLogElement]
    rw [coeffChange_bmax_acris]

theorem semistable_of_summand {H : Subgroup (Γ p)} {N n : ℕ} {ρ0 : LRep p N} {ρ : LRep p n}
    (A0 : Matrix (Fin n) (Fin N) (Qp p)) (B0 : Matrix (Fin N) (Fin n) (Qp p)) (hAB : A0 * B0 = 1)
    (hA : ∀ g ∈ H, A0 * (ρ0 g).val = (ρ g).val * A0) (hB : ∀ g ∈ H, (ρ0 g).val * B0 = B0 * (ρ g).val)
    (hρ : IsRepL H ρ) (h : SSt H ρ0) : SSt H ρ := by
  refine ⟨hρ, ?_⟩
  obtain ⟨Φ, hΦ⟩ := exists_equivariant_algHom_to_bst (p := p)
  have h1 : IsAdmissibleOver σX H ρ0 := (ad h.2).map ΨX fun g x => ΨX_σ g x
  have h2 : IsAdmissibleOver σX H ρ := IdempotentAdmissibleSummand.admissible_of_summand A0 B0 hAB hA hB (fun x hx => inv_X h.1.1 x hx) h1
  exact (h2.map Φ hΦ).adm

end SemistableSummand
end
end PhiModuleTheory.X
end
section

open scoped Matrix

namespace PhiModuleTheory.X
open PadicHodge PadicHodge.W PadicHodge.G
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace FlatOfInvariantDeRhamBasis

theorem cl {N : ℕ} (X : Matrix (Fin N) (Fin N) (BdR p)) : ∃ (d : ℕ) (P : Matrix (Fin N) (Fin N) (BdRPlus p)),
    P.map (dD p) = (tU p).val ^ d • X := by
  choose k y hy using fun z : Fin N × Fin N => D_rep (X z.1 z.2)
  refine ⟨∑ z, k z, Matrix.of fun i j => tD p ^ (∑ z, k z - k (i, j)) * y (i, j), ?_⟩
  ext i j
  simp only [Matrix.map_apply, map_mul, map_pow, hy, ← tUnit_bdR_val, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    ← mul_assoc, ← pow_add]
  rw [Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))]

theorem alg_d (c : ℤ_[p]) : dD p (aD p (algebraMap ℤ_[p] (Ainf p) c)) = algebraMap ℤ_[p] (BdR p) c := rfl

theorem flat_of {N : ℕ} {H : Subgroup (Γ p)} (ρ0 : Γ p → GL (Fin N) ℤ_[p]) (P : GL (Fin N) (BdR p))
    (hP : ∀ g ∈ H, (ρ0 g).val.map (algebraMap ℤ_[p] (BdR p)) * P.val.map (σD g) = P.val) : PhiModuleTheory.I.Flat p H ρ0 := by
  obtain ⟨d, P', hP'⟩ := cl P.val
  obtain ⟨d', Q', hQ'⟩ := cl P⁻¹.val
  obtain ⟨u, hu⟩ := tBdRPlus_associated_xi (p := p)
  have sm : ∀ (a : BdRPlus p) (X : Matrix (Fin N) (Fin N) (BdRPlus p)), (a • X).map (dD p) = dD p a • X.map (dD p) :=
    fun a X => by ext; simp
  have sm' : ∀ (g : Γ p) (a : BdR p) (X : Matrix (Fin N) (Fin N) (BdR p)),
      (a • X).map (σD g) = σD g a • X.map (σD g) := fun g a X => by ext; simp
  have hPQ : P' * Q' = tD p ^ (d + d') • (1 : Matrix (Fin N) (Fin N) (BdRPlus p)) := by
    refine Matrix.map_injective dD_injective ?_
    beta_reduce
    rw [Matrix.map_mul, hP', hQ', sm, Matrix.map_one _ (map_zero _) (map_one _), Matrix.smul_mul, Matrix.mul_smul,
      P.mul_inv, smul_smul, map_pow, ← tUnit_bdR_val, ← pow_add]
  refine ⟨d, d + d', P', (u.val ^ (d + d')) • Q', ?_, fun g hg => ?_⟩
  · rw [Matrix.mul_smul, hPQ, smul_smul, ← mul_pow, mul_comm, hu]
  · refine Matrix.map_injective dD_injective ?_
    have e1 : ((ρ0 g).val.map fun a => aD p (algebraMap ℤ_[p] (Ainf p) a)).map (dD p) =
        (ρ0 g).val.map (algebraMap ℤ_[p] (BdR p)) := by ext; simp only [Matrix.map_apply]; rfl
    have e2 : (P'.map (σDp g)).map (dD p) = (P'.map (dD p)).map (σD g) := by
      ext; simp only [Matrix.map_apply, sD_d]
    have e3 : σD g (tU p).val = fZ p (epsL g) * (tU p).val := by
      rw [tUnit_bdR_val, sD_d, galois_tBdRPlus, map_mul]; rfl
    beta_reduce
    rw [Matrix.map_mul, e1, e2, hP', sm', map_pow, e3, Matrix.mul_smul, hP g hg, sm, map_pow, ← coe_algClosureToBdRPlus, mul_pow, ← smul_smul, hP']
    rfl

end FlatOfInvariantDeRhamBasis
end
end PhiModuleTheory.X
end
section

open scoped Matrix TensorProduct

namespace PhiModuleTheory.X
open PadicHodge PadicHodge.W TraceDualBasis RationalTraceDualBasis EmbeddingDeterminantNonzero InvariantPeriodMatrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace FlatBasisRepresentation
variable {n : ℕ} (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]

abbrev eN : Fin n × Fin (dE E) ≃ Fin (n * dE E) := finProdFinEquiv

def repRestrictScalarsPadicInt (ρ' : Γ p → GL (Fin n) (OE E)) : Γ p → GL (Fin (n * dE E)) ℤ_[p] := fun g =>
  Units.map ((Matrix.reindexAlgEquiv ℤ_[p] ℤ_[p] (eN E)).toRingEquiv.toRingHom.comp (matrixRestrictScalars E n)).toMonoidHom (ρ' g)

theorem toQ_val (ρ' : Γ p → GL (Fin n) (OE E)) (g : Γ p) : (toQ (repRestrictScalarsPadicInt E ρ') g).val =
    ((matrixRestrictScalars E n (ρ' g).val).map (algebraMap ℤ_[p] (Qp p))).submatrix (eN E).symm (eN E).symm := rfl

def A1 : Matrix (Fin n) (Fin (n * dE E)) (Qp p) := (A0 E n).submatrix id (eN E).symm
def B1 : Matrix (Fin (n * dE E)) (Fin n) (Qp p) := (B0 E n).submatrix (eN E).symm id

theorem summand_matrix_identity : A1 (n := n) E * B1 (n := n) E = 1 := by
  rw [A1, B1, ← Matrix.submatrix_mul (A0 E n) (B0 E n) id (eN E).symm id (eN E).symm.bijective, R3,
    Matrix.submatrix_id_id]

theorem A1r (ρ' : Γ p → GL (Fin n) (OE E)) (g : Γ p) :
    A1 (n := n) E * (toQ (repRestrictScalarsPadicInt E ρ') g).val = (toL ρ' g).val * A1 (n := n) E := by
  rw [toQ_val, A1, ← Matrix.submatrix_mul (A0 E n) ((matrixRestrictScalars E n (ρ' g).val).map (algebraMap ℤ_[p] (Qp p))) id
    (eN E).symm (eN E).symm (eN E).symm.bijective, R1]
  rw [show (toL ρ' g).val = ((ρ' g).val.map fun x => (x : Qp p)).submatrix id id from rfl,
    ← Matrix.submatrix_mul ((ρ' g).val.map fun x => (x : Qp p)) (A0 E n) id id (eN E).symm Function.bijective_id]

theorem B1r (ρ' : Γ p → GL (Fin n) (OE E)) (g : Γ p) :
    (toQ (repRestrictScalarsPadicInt E ρ') g).val * B1 (n := n) E = B1 (n := n) E * (toL ρ' g).val := by
  rw [toQ_val, B1, ← Matrix.submatrix_mul ((matrixRestrictScalars E n (ρ' g).val).map (algebraMap ℤ_[p] (Qp p))) (B0 E n)
    (eN E).symm (eN E).symm id (eN E).symm.bijective, R2]
  rw [show (toL ρ' g).val = ((ρ' g).val.map fun x => (x : Qp p)).submatrix id id from rfl,
    ← Matrix.submatrix_mul (B0 E n) ((ρ' g).val.map fun x => (x : Qp p)) (eN E).symm id id Function.bijective_id]

theorem exists_flat_repRestrictScalars {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (ρ' : Γ p → GL (Fin n) (OE E))
    (W : GL (Fin n) (Qp p ⊗[ℤ_[p]] BdR p)) (hW : ∀ g ∈ H, act σD (toL ρ') g W.val = W.val) :
    ∃ H1 ≤ H, IsOpen (H1 : Set (Γ p)) ∧ PhiModuleTheory.I.Flat p H1 (repRestrictScalarsPadicInt E ρ') := by
  obtain ⟨H1, h1, h2, P, hP⟩ := ex_P E hH ρ' W hW
  refine ⟨H1, h1, h2, FlatOfInvariantDeRhamBasis.flat_of _
    (Units.map (Matrix.reindexAlgEquiv ℤ_[p] (BdR p) (eN E)).toRingEquiv.toRingHom.toMonoidHom P) fun g hg => ?_⟩
  change ((matrixRestrictScalars E n (ρ' g).val).submatrix (eN E).symm (eN E).symm).map (algebraMap ℤ_[p] (BdR p)) *
    (P.val.submatrix (eN E).symm (eN E).symm).map (σD g) = P.val.submatrix (eN E).symm (eN E).symm
  rw [← Matrix.submatrix_map, ← Matrix.submatrix_map, ← Matrix.submatrix_mul
    ((matrixRestrictScalars E n (ρ' g).val).map (algebraMap ℤ_[p] (BdR p))) (P.val.map (σD g)) (eN E).symm (eN E).symm (eN E).symm
    (eN E).symm.bijective, hP g hg]

end FlatBasisRepresentation
end
end PhiModuleTheory.X
end
section

open scoped Matrix

namespace PhiModuleTheory.X
open PadicHodge PadicHodge.W TraceDualBasis RationalTraceDualBasis EmbeddingDeterminantNonzero FlatBasisRepresentation
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace RestrictedScalarsMatrixRep
variable {n : ℕ} (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E]

theorem ent (δ : Fin (dE E) → Γ p) (hδ : ∀ m (y : E), δ m (y : Qp p) = EmbeddingDeterminantNonzero.eS E m y) (x : OE E) (k l : Fin (dE E)) :
    algebraMap ℤ_[p] (Qp p) (Algebra.leftMulMatrix (bO E) x k l) =
      ∑ m, δ m ((x : Qp p) * bq E l * traceDualBasisCoe E k) := by
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p), TraceDualBasis.lmul_eq E x k l, ← TraceDualBasis.traceForm_traceDualBasis E, Algebra.traceForm_apply,
    trace_eq_sum_embeddings (K := ℚ_[p]) (L := E) (E := Qp p)]
  refine Fintype.sum_equiv (EmbeddingDeterminantNonzero.eS E).symm _ _ fun σ => ?_
  rw [show ((x : Qp p) * bq E l * traceDualBasisCoe E k) = ((oE E x * bE E l * bD E k : E) : Qp p) by rw [fieldBasis_apply]; rfl,
    hδ, Equiv.apply_symm_apply]

theorem matrixRestrictScalars_apply (M : Matrix (Fin n) (Fin n) (OE E)) (z w : Fin n × Fin (dE E)) :
    matrixRestrictScalars E n M z w = Algebra.leftMulMatrix (bO E) (M z.1 w.1) z.2 w.2 := rfl

theorem cont (ρ' : Γ p → GL (Fin n) (OE E)) {H : Subgroup (Γ p)} (hc : ContinuousOn (fun g => (toL ρ' g).val) H) :
    ContinuousOn (fun g => (toQ (repRestrictScalarsPadicInt E ρ') g).val) H := by
  choose δ hδ using fun m : Fin (dE E) => ex_lift E (EmbeddingDeterminantNonzero.eS E m)
  have hij : ∀ i j, ContinuousOn (fun g => (toL ρ' g).val i j) H := fun i j =>
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hc)
  refine continuousOn_pi.2 fun r => continuousOn_pi.2 fun c => ?_
  have e : ∀ g, (toQ (repRestrictScalarsPadicInt E ρ') g).val r c = ∑ m, δ m ((toL ρ' g).val ((eN E).symm r).1 ((eN E).symm c).1 *
      bq E ((eN E).symm c).2 * traceDualBasisCoe E ((eN E).symm r).2) := fun g => by
    rw [toQ_val, Matrix.submatrix_apply, Matrix.map_apply, matrixRestrictScalars_apply, ent E δ hδ]
    rfl
  simp only [e]
  refine continuousOn_finsetSum _ fun m _ => ?_
  exact (isometry_gal (δ m)).continuous.comp_continuousOn (((hij _ _).mul continuousOn_const).mul continuousOn_const)

theorem rep (ρ' : Γ p → GL (Fin n) (OE E)) {H : Subgroup (Γ p)} (h : IsRepL H (toL ρ')) :
    IsRepL H (toQ (repRestrictScalarsPadicInt E ρ')) := by
  refine ⟨h.1, fun a ha b hb => ?_, cont E ρ' h.2.2⟩
  have e : ρ' (a * b) = ρ' a * ρ' b := by
    have h2 : (ρ' (a * b)).val.map (OE E).val.toRingHom = (ρ' a * ρ' b).val.map (OE E).val.toRingHom := by
      have := congrArg Units.val (h.2.1 a ha b hb)
      rw [Units.val_mul] at this
      rw [Units.val_mul, Matrix.map_mul]
      exact this
    exact Units.ext (Matrix.map_injective Subtype.val_injective h2)
  simp only [toQ, repRestrictScalarsPadicInt, e, map_mul]

end RestrictedScalarsMatrixRep
end
end PhiModuleTheory.X
end
section

open scoped Matrix

namespace PhiModuleTheory.X
open PadicHodge PadicHodge.W TraceDualBasis FlatBasisRepresentation
noncomputable section

namespace SemistableRepCongruence
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem rep_congr {H : Subgroup (Γ p)} {ρ ρ' : LRep p n} (e : ∀ g ∈ H, ρ g = ρ' g) (h : IsRepL H ρ) :
    IsRepL H ρ' :=
  ⟨h.1, fun a ha b hb => by rw [← e _ (mul_mem ha hb), ← e _ ha, ← e _ hb]; exact h.2.1 a ha b hb,
    h.2.2.congr fun g hg => by simp only [e g hg]⟩

theorem rep_mono {H H' : Subgroup (Γ p)} {ρ : LRep p n} (hH : H' ≤ H) (ho : IsOpen (H' : Set (Γ p)))
    (h : IsRepL H ρ) : IsRepL H' ρ :=
  ⟨ho, fun a ha b hb => h.2.1 a (hH ha) b (hH hb), h.2.2.mono hH⟩

theorem sSt_congr_of_eqOn {H : Subgroup (Γ p)} {ρ ρ' : LRep p n} (e : ∀ g ∈ H, ρ g = ρ' g) (h : SSt H ρ) : SSt H ρ' := by
  obtain ⟨W, hW⟩ := h.2
  exact ⟨rep_congr e h.1, W, fun g hg => by rw [act, ← e g hg]; exact hW g hg⟩

end SemistableRepCongruence

open SemistableRepCongruence in
theorem mono_of0 (p : ℕ) [Fact p.Prime] (h : PotentialSemistabilityPadicInt p) : Mono p := by
  intro n H ρ hd
  have tr := PadicHodge.trans p
  have L := PadicHodge.local_admissibility_laws p
  obtain ⟨X, hX⟩ := tr.lat n H ρ hd.1
  let ρ1 : LRep p n := fun g => X * ρ g * X⁻¹
  have hd1 : DeR H ρ1 := (L.res n H H ρ ρ1 X 1 hd.1.1 (fun g hg => by simpa using hg)
    (fun g _ => by simp [ρ1])).2.2.1 hd
  obtain ⟨E, ρ', -, hE, hρ'⟩ := tr.fld n H ρ1 hd1.1 hX ⊥ inferInstance
  obtain ⟨W, hW⟩ := hd1.2
  have hW' : ∀ g ∈ H, act σD (toL ρ') g W.val = W.val := fun g hg => by
    rw [act, hρ' g hg]; exact hW g hg
  have hrep : IsRepL H (toL ρ') := rep_congr (fun g hg => (hρ' g hg).symm) hd1.1
  obtain ⟨H1, hH1, hH1o, hfl⟩ := exists_flat_repRestrictScalars E hd.1.1 ρ' W hW'
  have hrep1 : IsRepL H1 (toQ (repRestrictScalarsPadicInt E ρ')) := RestrictedScalarsMatrixRep.rep E ρ' (rep_mono hH1 hH1o hrep)
  obtain ⟨H2, hH2, hsst⟩ := h _ H1 (repRestrictScalarsPadicInt E ρ') hrep1 hfl
  have ho2 : IsOpen (H2 : Set (Γ p)) := hsst.1.1
  have hs1 : SSt H2 (toL ρ') := SemistableSummand.semistable_of_summand (A1 E) (B1 E) (summand_matrix_identity E) (fun g _ => A1r E ρ' g)
    (fun g _ => B1r E ρ' g) (rep_mono (hH2.trans hH1) ho2 hrep) hsst
  have hs2 : SSt H2 ρ1 := sSt_congr_of_eqOn (fun g hg => hρ' g (hH1 (hH2 hg))) hs1
  have hs3 : SSt H2 ρ := (L.res n H2 H2 ρ1 ρ X⁻¹ 1 ho2 (fun g hg => by simpa using hg)
    (fun g _ => by simp [ρ1, mul_assoc])).2.1 hs2
  exact ⟨H2, hH2.trans hH1, ho2, hs3⟩

end
end PhiModuleTheory.X
end
