import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.TateTwistDefs
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.TateTwistLemmas
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Gln.Reciprocity.FontaineMazur.Traces.Galois.Cyclotomic

open Filter Matrix IsDedekindDomain
open NumberField hiding Place

namespace ReciprocityAllWeights.LocalGlobalCompatibility

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {m : ℤ}
  {R R' : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)} {P : AutomorphicRepresentationsGL.Cusp F (Fin r)} {v : HeightOneSpectrum (𝓞 F)}
  {V V' : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r} {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ}

theorem kappa_ne_zero (g : CharactersWithLocalConditions.G) : kappa ℓ g ≠ 0 := ((Units.isUnit _).map (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ))).ne_zero

theorem kappa_mul (a b : CharactersWithLocalConditions.G) : kappa ℓ (a * b) = kappa ℓ a * kappa ℓ b := by
  rw [kappa, kappa, kappa, ← map_mul, ← Units.val_mul, ← map_mul]
  rfl

theorem kappa_eq {x : WeilDeligneTheory.Pt} (away : (ℓ : CharactersWithLocalConditions.Zb) ∉ x.P) {g : CharactersWithLocalConditions.G} (mem : g ∈ x.W) :
    kappa ℓ g = (GaloisComparison.qq x.k x.P : PadicAlgCl ℓ) ^ WeilDeligneTheory.deg x.k x.P g := by
  have := x.max
  have q : (GaloisComparison.qq x.k x.P : PadicAlgCl ℓ) ≠ 0 := by simpa using WeilDeligneTheory.P.nu_ne (PadicAlgCl ℓ) x 1
  have one : kappa ℓ 1 = 1 := mul_left_cancel₀ (kappa_ne_zero 1) (by rw [← kappa_mul, mul_one, mul_one])
  have zero : WeilDeligneTheory.deg x.k x.P 1 = 0 := (WeilDeligneTheory.weil.ker x 1 (one_mem _)).1.2 (one_mem _)
  induction mem using Subgroup.closure_induction with
  | mem a frob =>
    rw [(WeilDeligneTheory.weil.ker x a (Subgroup.subset_closure frob)).2.2 frob, zpow_one, ← map_natCast (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)),
      ← Traces.Galois.normCharacter_eq (ℓ := ℓ) (σ := a⁻¹) (m := GaloisComparison.qq x.k x.P) away (by rw [inv_inv]; exact frob.2)]
    refine congrArg (fun u : ℤ_[ℓ]ˣ => algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) u) ?_
    rw [map_inv, MonoidHom.inv_apply, inv_inv]
    rfl
  | one => rw [one, zero, zpow_zero]
  | mul a b ha hb ia ib => rw [kappa_mul, WeilDeligneTheory.weil.mul x a ha b hb, zpow_add₀ q, ia, ib]
  | inv a ha ia =>
    refine mul_left_cancel₀ (kappa_ne_zero a) ?_
    rw [← kappa_mul, ia, ← zpow_add₀ q, ← WeilDeligneTheory.weil.mul x a ha _ (inv_mem ha), mul_inv_cancel, one, zero, zpow_zero]

theorem isTwist_of (i : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} {n : ℕ}
    (h : ∀ g, (R' (i.autCongr.symm g)).val = (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (cyclotomicCharacter _ ℓ g.toRingEquiv))⁻¹ ^ n • (ρ g).val) :
    IsTwist n (ρ.comp i.autCongr.toMonoidHom) R' := fun g => by
  have key := h (i.autCongr g)
  rw [MulEquiv.symm_apply_apply, ← Twist.cyclotomic_congr ℓ i.toRingEquiv.toRingHom (g := (g.restrictScalars ℚ).toRingEquiv)
    (g' := (i.autCongr g).toRingEquiv)
    fun x => congrArg (fun y => i (g y)) (i.symm_apply_apply x).symm] at key
  rw [zpow_natCast]
  exact key

theorem IsTwist.symm (h : IsTwist m R R') : IsTwist (-m) R' R := fun g => by
  rw [h g, smul_smul, ← zpow_add₀ (inv_ne_zero (kappa_ne_zero _)), neg_add_cancel, zpow_zero, one_smul]

theorem IsTwist.matrixOf_eq_smul (h : IsTwist m R R') (g : CharactersWithLocalConditions.G) : matrixOf R' g = (kappa ℓ g)⁻¹ ^ m • matrixOf R g := by
  by_cases mem : ∃ s : Gal(CharactersWithLocalConditions.Qb/F), s.restrictScalars ℚ = g
  · obtain ⟨s, rfl⟩ := mem
    rw [matrixOf, matrixOf, (AlgEquiv.restrictScalars_injective ℚ).extend_apply, (AlgEquiv.restrictScalars_injective ℚ).extend_apply]
    exact h s
  · rw [matrixOf, matrixOf, Function.extend_apply' _ _ _ mem, Function.extend_apply' _ _ _ mem, Pi.zero_apply, smul_zero]

theorem exists_isTateTwistWeilDeligne {x : WeilDeligneTheory.Pt} {E : Type} [Field E] [CharZero E] (m : ℤ) (V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P E r) : ∃ V', IsTateTwistWeilDeligne m V V' := by
  have q : (GaloisComparison.qq x.k x.P : E) ≠ 0 := by simpa using WeilDeligneTheory.P.nu_ne E x 1
  refine ⟨⟨⟨⟨fun g => ((GaloisComparison.qq x.k x.P : E) ^ WeilDeligneTheory.deg x.k x.P g)⁻¹ ^ m • V.ρ g, ?_⟩, fun a b => ?_⟩, V.N,
    V.smooth.imp fun _ k => ⟨k.1, fun g a b => ?_⟩, V.nil, fun g => ?_⟩, rfl, fun _ => rfl⟩
  · rw [map_one, (WeilDeligneTheory.weil.ker x _ (1 : x.W).2).1.2 (one_mem _), zpow_zero, inv_one, _root_.one_zpow, one_smul]
  · show _ • _ = (_ • _) * (_ • _)
    rw [map_mul, Subgroup.coe_mul, WeilDeligneTheory.weil.mul x _ a.2 _ b.2, zpow_add₀ q, mul_inv, mul_zpow, smul_mul_smul_comm]
  · show ((GaloisComparison.qq x.k x.P : E) ^ WeilDeligneTheory.deg x.k x.P g)⁻¹ ^ m • V.ρ g = 1
    rw [k.2 g a b, (WeilDeligneTheory.weil.ker x _ g.2).1.2 a, zpow_zero, inv_one, _root_.one_zpow, one_smul]
  · rw [MonoidHom.coe_mk, OneHom.coe_mk, smul_mul_assoc, V.rel, mul_smul_comm, smul_comm]

theorem exists_isTateTwistWeilDeligne₂ (m : ℤ) (V : WeilDeligneTheory.WeilDeligneRep₂ (WeilDeligneTheory.ptV F v).k (WeilDeligneTheory.ptV F v).P (PadicAlgCl ℓ) r) : ∃ V', IsTateTwistWeilDeligne m V V' := exists_isTateTwistWeilDeligne m V

theorem IsTateTwistWeilDeligne.map {x : WeilDeligneTheory.Pt} {E E' : Type} [Field E] [Field E'] {V V' : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P E r} (h : IsTateTwistWeilDeligne m V V') (f : E →+* E') :
    IsTateTwistWeilDeligne m (V.map f) (V'.map f) :=
  ⟨congrArg (·.map f) h.1, fun g => (congrArg f.mapMatrix (h.2 g)).trans (Twist.map_smul_eq f ..)⟩

theorem IsTateTwistWeilDeligne.par' {x : WeilDeligneTheory.Pt} {V V' : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ r} (h : IsTateTwistWeilDeligne m V V') :
    V'.par = SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf x) (-m : ℝ) V.par := by
  refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.Z_ext (x := x) fun t g mem => .trans (WeilDeligneTheory.P.Z_par V' le_rfl t g) (.symm (.trans (AutomorphicRepresentationsGL.GaloisRepresentationBasics.Z_shift _ V.par t g) ?_))
  have tr (U) : WeilDeligneTheory.trOn (V'.ρ ⟨g, mem⟩) U = WeilDeligneTheory.nrm x.k x.P (-m : ℝ) g * WeilDeligneTheory.trOn (V.ρ ⟨g, mem⟩) U := by
    rw [h.2, WeilDeligneTheory.nrm, Twist.cpow_eq]
    exact Twist.trace_smul (zpow_ne_zero _ (inv_ne_zero (WeilDeligneTheory.P.nu_ne ℂ x _))) _ U
  have prim (j) : V'.prim j g = WeilDeligneTheory.nrm x.k x.P (-m : ℝ) g * V.prim j g := by
    rw [WeilDeligneTheory.WeilDeligneRep₂.prim, WeilDeligneTheory.WeilDeligneRep₂.prim, WeilDeligneTheory.subgroupExtendByZero₃, WeilDeligneTheory.subgroupExtendByZero₃, dif_pos mem, dif_pos mem, tr, tr, WeilDeligneTheory.WeilDeligneRep₂.K, WeilDeligneTheory.WeilDeligneRep₂.K, h.1, mul_sub]
    rfl
  rw [WeilDeligneTheory.P.Z_par V le_rfl, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [prim]; ring

theorem IsTateTwistWeilDeligne.par (h : IsTateTwistWeilDeligne m V V') : WeilDeligneTheory.WeilDeligneRep₂.par (V'.map σ.toRingHom) =
    SymmetricPowerDeduction.Loc.shift (l := WeilDeligneTheory.locOf (WeilDeligneTheory.ptV F v)) (-m : ℝ) (WeilDeligneTheory.WeilDeligneRep₂.par (V.map σ.toRingHom)) := (h.map _).par'

theorem IsTwist.isWeilDeligne_tateTwist (h : IsTwist m R R') (k : IsTateTwistWeilDeligne m V V') (away : (ℓ : 𝓞 F) ∉ v.asIdeal)
    (hV : WeilDeligneTheory.IsAttachedWeilDeligne F (WeilDeligneTheory.ptV F v).P (matrixOf R) V) : WeilDeligneTheory.IsAttachedWeilDeligne F (WeilDeligneTheory.ptV F v).P (matrixOf R') V' := by
  obtain ⟨Φ, t, frob, ht, eq⟩ := hV
  have no : (ℓ : CharactersWithLocalConditions.Zb) ∉ (WeilDeligneTheory.ptV F v).P := fun mem => away ((WeilDeligneTheory.ptV F v).ov.le (by
    rw [← map_natCast (algebraMap (𝓞 F) CharactersWithLocalConditions.Zb)] at mem; exact mem))
  refine ⟨Φ, t, frob, ht, fun a s hs g e => ?_⟩
  refine (h.matrixOf_eq_smul g).trans (.trans ?_ (congrArg₂ (fun A B => A * IsNilpotent.exp (t s • B)) (k.2 g) k.1).symm)
  rw [eq a s hs g e, kappa_eq (x := WeilDeligneTheory.ptV F v) no g.2]
  exact (smul_mul_assoc ..).symm

end ReciprocityAllWeights.LocalGlobalCompatibility
