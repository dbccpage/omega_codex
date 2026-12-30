import Gln.Results.Clauses.GaloisRepresentations.LGroup.SatakeLemmas

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory FunctorialOperations SatakeAux
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)

theorem satake (C : ComplexLifts) : Satake := by
  intro k _ s E _ h ℓ _ c j σ f x ρ u ⟨τ, en, co⟩
  let L := (toComplex σ.toRingHom).comp ρ.1
  let R (i) := (GeneralLinearGroup.map σ.toRingHom).comp ((τ i).comp (gal (j i)).symm.toMonoidHom)
  have gd (i) := good (co i) (R := R i) fun g => congrArg (fun a => (τ i a).val.map σ) ((gal (j i)).symm_apply_apply g)
  have hR (i) (t g : Gal k) (m : (t : GQ)⁻¹ * g * t ∈ Gal (E i)) : (L g).left i t = (L t).left i t * R i ⟨_, m⟩ * ((L t).left i t)⁻¹ :=
    (left_conj L ρ.2 i t g m).trans (congrArg (fun a => _ * GeneralLinearGroup.map σ.toRingHom a * _)
      (en i _ (t⁻¹ * g * t) (congrArg Subtype.val ((gal (j i)).apply_symm_apply ⟨_, m⟩).symm)).symm)
  have back (t g : GQ) : t⁻¹⁻¹ * (t⁻¹ * g * t) * t⁻¹ = g := by group
  filter_upwards [eventually_all.2 fun i => (BaseChangeAndInduction.ev_ov' (h := h i)).1 ((gd i).and (SolubleTowers.LocalFactorInductivity₂.ram_ae (h i)))] with v H
  refine ⟨fun g m => funext₂ fun i y => ?_, fun l => ?_⟩
  · obtain ⟨t, w, rfl, e, o⟩ := exists_rep (h i) v y
    have m' : (t : GQ)⁻¹ * g * t ∈ LocalInertiaGroup (E i) (ptV (E i) w).P := Subgroup.relIndex_eq_one.1 (H i w e).2 (o.memI.2 (by rw [back]; exact m))
    have := hR i t g m'.2
    rw [(H i w e).1.inertia _ m', mul_one, mul_inv_cancel] at this
    exact Units.ext (Matrix.map_injective σ.injective ((congrArg Units.val this).trans (Matrix.map_one _ (map_zero σ) (map_one σ)).symm))
  have par := ((C k s E f fun i => ⟨h i, u i⟩).2.2.2 x).1 l
  let π := SemidirectProduct.rightHom.comp (l.fin v)
  have hπ (g) : (π g : GQ) = g.1 := (l.isFin v g).1
  let T := Std.twist x (l.fin v) (fun g => deg k (ptV k v).P g.1 * Real.log (ptV k v).q) fun a b => by
    rw [← add_mul, ← Int.cast_add]
    exact congrArg (fun z : ℤ => (z : ℂ) * _) (weil.mul (ptV k v) _ a.1.2 _ b.1.2)
  refine shapiro T (L.comp π) π (fun _ => mul_one _) (fun _ => ρ.2 _) fun i y => ?_
  obtain ⟨t, w, rfl, e, o⟩ := exists_rep (h i) v y
  obtain ⟨-, ⟨a, ha, ss, pow⟩, char⟩ := (H i w e).1
  have fix (g) : g ∈ (MulAction.stabilizer (Gal k) (t : Emb k (E i))).comap π ↔ (t : GQ)⁻¹ * π g * t ∈ Gal (E i) :=
    (eq_comm.trans inv_smul_eq_iff.symm).trans (FunctorialityConsequences.fix_iff (π g) t t)
  have mem (g) (m : (t : GQ)⁻¹ * π g * t ∈ Gal (E i)) : (t : GQ)⁻¹ * π g * t ∈ (ptV (E i) w).W :=
    (o.eqW weil).ge ⟨(o.memW weil).2 (by rw [back, hπ]; exact g.1.2), m⟩
  let S := (MulAut.conj ((L t).left i t)⁻¹).toMonoidHom.comp (entry (L.comp π) π (fun _ => ρ.2 _) i t)
  have val (g) : S g = R i ⟨_, (fix _).1 g.2⟩ := by
    refine (congrArg (fun y => _ * y * _) (hR i t _ ((fix _).1 g.2))).trans ?_
    group
  obtain ⟨X, hX⟩ := IsobaricReciprocityDirectSums.st_brauerNesbitt IsobaricReciprocityDirectSums.st_decompose _ ℂ _ (entry T π (fun _ => mul_one _) i t) S (semisimple_adjoint fun g => by
      obtain ⟨z, U, e⟩ : ∃ (z : ℂ) (U : Lift.U _), (entry T π (fun _ => mul_one _) i t g).val = z • U.val := ⟨_, _, mul_central ..⟩
      refine ⟨star z * z, ?_⟩
      rw [map_inv, ← mul_one (_ᴴ), ← (entry T π (fun _ => mul_one _) i t g).mul_inv, ← mul_assoc, e, conjTranspose_smul, smul_mul_smul_comm,
        show U.valᴴ * U.val = 1 from U.2.1, smul_mul_assoc, one_mul])
    (by
      let g : WW k (ptV k v).P × SU2 := (⟨_, (o.memW weil).1 (o.leW weil ha)⟩, 1)
      have e : (t : GQ)⁻¹ * π g * t = a := by
        rw [hπ]
        show _ * (_ * _ * _) * _ = _
        group
      have m := (fix g).2 (by rw [e]; exact a.2)
      have e' : S ⟨g, m⟩ = R i a := (val _).trans (congrArg _ (Subtype.ext e))
      refine semisimple_cyclic ⟨g, m⟩ (by rw [e']; exact ss) fun b => ?_
      rw [e', val b]
      exact pow _ (mem _ ((fix _).1 b.2)))
    fun g => by
      rw [val, char _ g.1.2 (mem _ ((fix _).1 g.2)), o.eq]
      refine (par.fin v g i t (hπ g ▸ (fix _).1 g.2)).trans ?_
      rw [← hπ]
  refine ⟨(L t).left i t * X, fun g => ?_⟩
  have gp (b c d : GL (Fin (AutomorphicTensorProduct.rank (f i))) ℂ) (e : b⁻¹ * c * b⁻¹⁻¹ = X * d * X⁻¹) : c = b * X * d * (b * X)⁻¹ :=
    calc c = b * (b⁻¹ * c * b⁻¹⁻¹) * b⁻¹ := by group
      _ = _ := by rw [e]; group
  exact gp _ _ _ (hX g)

theorem SatakeAux.weight {F : Fld} [NumberField F] {ℓ m : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {R : Gal(Qb/F) →* GL (Fin m) (PadicAlgCl ℓ)} {Y : Isob F} {y : ℝ} {wt}
    (u : AutomorphicTensorProduct.Unit Y) (ex : IsExact σ R (Y.map (normTwist y)) wt) : ∀ π ∈ Y.map (normTwist y), y + wt π / 2 = 0 := fun π mem => by
  obtain ⟨π₁, p, eq, -⟩ := ex.tempered π mem
  obtain ⟨π₀, mem₀, rfl⟩ := Multiset.mem_map.1 mem
  generalize wt _ = a at eq ⊢
  obtain rfl : (π₀.f.twAbs y).twAbs ((a : ℂ) / 2) = π₁ := Subtype.ext ((Cusp.twAbs_val _ _).trans eq.symm)
  exact CyclicBaseChange.ExponentSymmetry.x_zero compatibilityPrerequisites_holds.inn π₀.f π₀.2 (u π₀ mem₀) (y + a / 2) (by
    push_cast
    exact BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_add π₀.f _ _ ▸ p.2)

theorem functorial (ex : Existence) (C : ComplexLifts) (A : Algebraic) (G : Geometric) : Functorial := by
  intro k _ s E _ h ℓ _ c j σ f x ρ u att m r alg
  have sat := satake C k s E h ℓ c j σ f x ρ u att
  obtain ⟨τ, en, co⟩ := att
  obtain ⟨geo, ss⟩ := (G k s E h ℓ c j σ _ ρ τ en).2 (fun i => ⟨(co i).geometric, (co i).semisimple⟩) m r alg
  obtain ⟨-, -, ⟨l⟩, C⟩ := C k s E f fun i => ⟨h i, u i⟩
  obtain ⟨⟨Z, z, one⟩, ⟨r₀, form⟩, irr, C⟩ := (C x).2 m r ((A k s E h _ m r).1 alg)
  have same (Y) (y : Corresponds c σ (composite c σ ρ r) Y) : Y = Z := by
    refine eq_of_recF ?_
    filter_upwards [sat, good y (R := r.comp ((toComplex σ.toRingHom).comp ρ.1)) fun g => Matrix.ext fun _ _ => (σ.apply_symm_apply _).symm] with v a b
    obtain ⟨a, -, ha⟩ := a.2 l
    refine characters.1 _ _ _ fun g p d => ?_
    have e := (l.isFin v (⟨g, p⟩, d)).1
    have := b.char (l.fin v (⟨g, p⟩, d)).right d (e ▸ p)
    rw [e, MonoidHom.comp_apply, MonoidHom.comp_apply, ha, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, trace_units_conj, (z l).1] at this
    exact (characterAt_ptV Y v g d).symm.trans (this.symm.trans (characterAt_ptV Z v g d))
  obtain ⟨Y, y, -⟩ := ((ex k c ℓ σ).2 m _ geo ss).1
  obtain rfl := same Y y
  obtain ⟨wt, ex⟩ := y.exact
  have key (b : ℝ) (e : ∀ z, (r (central x z)).val = exp (z * b) • 1) : ∀ π ∈ Y, b + wt π / 2 = 0 := by
    obtain ⟨Y₀, y₀, -, -, rfl, -⟩ := (C Y z).2 r₀ b form e
    exact weight y₀.1 ex
  refine ⟨fun Y' => ⟨fun y' => same Y' y' ▸ z, fun y' => one Y' y' ▸ y⟩, fun i => ?_, fun w Y' e y' => ?_⟩
  · obtain ⟨b, e⟩ := irr i
    obtain ⟨π, mem⟩ := Multiset.exists_mem_of_ne_zero (s := Y) fun n => i.1.ne (n ▸ ex.rank :)
    refine ⟨wt π, fun z => (e z).trans ?_⟩
    rw [eq_neg_of_add_eq_zero_left (key b e π mem)]
    push_cast
    ring_nf
  · obtain rfl := one Y' y'
    refine ex.congr_weight fun π mem => Int.cast_injective (α := ℝ) ?_
    have := key (-(w / 2)) (fun z => (e z).trans (by push_cast; ring_nf)) π mem
    linarith

end MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
