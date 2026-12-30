import Gln.Motives.AbelianVarieties.ClassicalResults.GaloisRepresentations.WeightOneSystems.Statement
import Gln.Motives.AbelianVarieties.ClassicalResults.GaloisRepresentations.WeightOneSystems.LocalStatements
import Gln.Motives.AbelianVarieties.ClassicalResults.GaloisRepresentations.WeightOneSystems.GaloisStatements
import Gln.Results.Clauses.AbelianVarieties.Modularity.CuspForms

set_option autoImplicit false

noncomputable section

open IsDedekindDomain Polynomial
open NumberField hiding Place
open scoped Classical

namespace AbelianMotives.ClassicalResults₂.WeightOneSystems.Join

open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.AbelianModularity ReciprocityAllWeights.LocalGlobalCompatibility SymmetricPowerDeduction.Loc
open MainClauses.AbelianCuspForms (AbelianVariety Pair Rep Constituent GaloisGroup Place)
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicTensorProduct (CF satI)
open ReciprocityAllWeights.FrobeniusSemisimplicity₂ (IsWeilDeligne)

structure Steps : Prop where
  poly : EulerPolynomialProperties
  loc : LLocal
  exponent : LExponent
  conjugate : LConjugate
  three : LThree
  analytic : LAnalytic
  above : LiesOverIffEmbedding
  galois : LGalois

variable {k : Fld} [NumberField k] {n d ℓ : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {R : Gal(Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)} {v : Place k}
  {P : Pair k ℂ} {π : CF k}

theorem recF_singleton (π : CF k) (v) : LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV k v) {π} = π.f.par (WeilDeligneTheory.ptV k v) := Multiset.singleton_bind ..

theorem motivic_f (π : CF k) : (motivic π).f = π.f.twAbs ((-1 / 2 : ℝ) : ℂ) := congrArg π.f.twAbs (by push_cast; rfl)

theorem euler_of (S : Steps) {E : Type} [CommRing E] {j : E →+* PadicAlgCl ℓ} {τ : E →+* ℂ} {D w} {Q : E[X]} (h : IsSerreFactors σ R D w) (along : ∀ a, σ (j a) = τ a)
    (eq : ∀ s : ℂ, D.linv v s = Q.eval₂ τ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) (away : (ℓ : 𝓞 k) ∉ v.asIdeal) : HasEulerFactor R v (Q.map j) := by
  intro 𝔓 max lies g frob
  obtain ⟨Q', hQ, e⟩ := h.away v away
  exact S.poly.det _ _ σ j τ _ n _ _ Q' Q (NumberField.HeightOneSpectrum.one_lt_absNorm v) along (hQ 𝔓 max lies g frob) fun s => (eq s).symm.trans (e s)

theorem places_of (S : Steps) {c : Qb ≃ₐ[k] AlgebraicClosure k} {B wt} {p q : Prop} (g : IsGeometric (R.comp c.autCongr.symm.toMonoidHom)) (h : MainClauses.ArithmeticGeometry.IsExact σ R B wt)
    (hp : p ↔ Unr (LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV k v) B)) (hq : q ↔ ∀ a ∈ LocalLanglandsTheory.finiteParameter (WeilDeligneTheory.ptV k v) B, WeilDeligneTheory.IsUnramifiedIrreducible a.1.1) : GoodIff R v p ∧ SemistableIff R v q := by
  obtain ⟨⟨V, hV⟩, par⟩ := h.finite v
  obtain ⟨a, b, -⟩ := S.galois k ℓ σ c n R v V g hV
  rw [← par V hV] at hp hq
  replace hp := hp.trans (S.loc.unramified (WeilDeligneTheory.ptV k v) n _).symm
  replace hq := hq.trans (S.loc.trivial (WeilDeligneTheory.ptV k v) n _).symm
  exact ⟨⟨fun x 𝔓 y z => hp.trans (a x 𝔓 y z).1, fun e x => hp.trans (b e x).1⟩, fun x 𝔓 y z => hq.trans (a x 𝔓 y z).2, fun e x => hq.trans (b e x).2⟩

theorem sph_motivic (S : Steps) (π : CF k) (v) : (((motivic π).f.loc v).Sph ↔ (π.f.loc v).Sph) ∧ (IwahoriSpherical (motivic π).f v ↔ IwahoriSpherical π.f v) := by
  rw [motivic_f]
  exact S.loc.spherical k _ π.f v _ π.2

theorem form_iff (S : Steps) (π : CF k) (v) : ((π.f.loc v).Sph ↔ Unr (l := WeilDeligneTheory.locOf (WeilDeligneTheory.ptV k v)) ((motivic π).f.par (WeilDeligneTheory.ptV k v))) ∧
    (IwahoriSpherical π.f v ↔ ∀ a ∈ (motivic π).f.par (WeilDeligneTheory.ptV k v), WeilDeligneTheory.IsUnramifiedIrreducible a.1.1) :=
  have h := S.loc.form k _ (motivic π).f v π.2
  ⟨(sph_motivic S π v).1.symm.trans h.1, (sph_motivic S π v).2.symm.trans h.2.1⟩

omit [NumberField k] in
theorem along_eq {lam : P.E →+* PadicAlgCl ℓ} (along : ∀ a, σ (lam a) = P.E.subtype a) : (fun e => lam (P.toImageField e)) = fun e => σ.symm (P.φ e) :=
  funext fun _ => σ.eq_symm_apply.2 (along _)

variable (pairs : MatchingPairs) (h : Belongs P π)
include pairs h

theorem exact_of {t : Rep k ℓ n} (con : Constituent P.A (fun e => σ.symm (P.φ e)) d t) (c) :
    n = π.rk ∧ MainClauses.ArithmeticGeometry.IsExact σ (cohomology c t.toMonoidHom) {motivic π} fun _ => 1 := by
  obtain ⟨U, D, -, -, all⟩ := (pairs k P π h).2.1
  obtain ⟨d', -, rank, side⟩ := all ℓ σ
  obtain ⟨rfl, rfl⟩ := rank n d t con
  exact ⟨rfl, (side c t con).1.main.compatible⟩

theorem conjugates (S : Steps) (s : ℂ ≃+* ℂ) {π₁} (h₁ : Belongs (conjugate P (s.toRingHom.comp P.E.subtype)) π₁) :
    π₁.rk = π.rk ∧ ∀ U, IsRec (n := π.rk) (motivic π) v U → IsRec (motivic π₁) v (U.map s.toRingHom) := by
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  obtain ⟨σ⟩ := Etale.nonempty_ringEquiv 2
  obtain ⟨_, _, -, -, all⟩ := (pairs k P π h).2.1
  obtain ⟨d, ⟨t, con⟩, -⟩ := all 2 σ
  have e : (fun e => σ.symm (P.φ e)) = fun e => (σ.trans s).symm (s (P.φ e)) := funext fun _ => congrArg σ.symm (s.symm_apply_apply _).symm
  obtain ⟨rk, x₁⟩ := exact_of pairs h₁ (σ := σ.trans s) (d := d) (t := t) (e ▸ con : Constituent P.A (fun e => (σ.trans s).symm (s (P.φ e))) d t) c
  obtain ⟨⟨V, hV⟩, par⟩ := (exact_of pairs h con c).2.finite v
  refine ⟨rk.symm, fun U u => ⟨ReciprocityAllWeights.FrobeniusSemisimplicity₂.frobeniusSemisimple_map_complex (x := WeilDeligneTheory.ptV k v) u.1 _, ?_⟩⟩
  exact (S.loc.map (WeilDeligneTheory.ptV k v) _ s _ U (((par V hV).trans (recF_singleton _ v)).trans u.2.symm)).symm.trans (((x₁.finite v).2 V hV).trans (recF_singleton _ v))

theorem core : ∃ U D, AbelianModularity.IsLFunction (n := π.rk) P.E.subtype {motivic π} U D ∧ (∀ τ, π.f.inf τ = (D.hodge τ).map fun a : ℤ => 1 / 2 - (a : ℂ)) ∧
    ∀ C : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ), (P.E →+* PadicAlgCl ℓ) → (Gal(Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)) → Prop,
      (∀ (ℓ : ℕ) [Fact ℓ.Prime] (lam c R), (∃ σ : PadicAlgCl ℓ ≃+* ℂ, ∀ a, σ (lam a) = P.E.subtype a) → (∀ v V, IsWeilDeligne R v V → V.IsFrobeniusSemisimple) →
        (∀ σ : PadicAlgCl ℓ ≃+* ℂ, (∀ a, σ (lam a) = P.E.subtype a) → Projector.IsGaloisSide 1 {motivic π} U D 0 c σ R ∧ UnramifiedAway σ R (motivic π).f) →
        C ℓ π.rk lam R) → ForParts P C := by
  obtain ⟨_, ⟨U, D, l, inf, all⟩, -⟩ := pairs k P π h
  refine ⟨U, D, l, inf, fun C each ℓ _ lam c n d t con => ?_⟩
  obtain ⟨σ, along⟩ := Projector.exists_ringEquiv lam P.E.subtype
  obtain rfl := (exact_of pairs h (along_eq along ▸ con) c).1
  have side (σ : PadicAlgCl ℓ ≃+* ℂ) (along : ∀ a, σ (lam a) = P.E.subtype a) : Projector.IsGaloisSide 1 {motivic π} U D 0 c σ (cohomology c t.toMonoidHom) ∧
      UnramifiedAway σ (cohomology c t.toMonoidHom) (motivic π).f := by
    rw [along_eq along] at con
    obtain ⟨d', -, rank, side⟩ := all ℓ σ
    obtain rfl := (rank _ d t con).2
    exact ⟨(side c t con).1.main, (side c t con).2.1⟩
  exact each ℓ lam c _ ⟨σ, along⟩ ((isobaricReciprocity.2 k c ℓ σ).frobenius _ _ (back c t.toMonoidHom ▸ (side σ along).1.geometric)
    (Dict.isSemisimple_dual (semisimple_of con.2.1))) side

variable (S : Steps)
include S

theorem parts (v) : (ForParts P fun _ _ _ _ R => GoodIff R v (π.f.loc v).Sph) ∧ ForParts P fun _ _ _ _ R => SemistableIff R v (IwahoriSpherical π.f v) := by
  obtain ⟨U, D, -, -, all⟩ := core pairs h
  have := all (fun _ _ _ _ R => GoodIff R v (π.f.loc v).Sph ∧ SemistableIff R v (IwahoriSpherical π.f v)) fun ℓ _ lam c R ⟨σ, along⟩ _ side =>
    places_of S (side σ along).1.geometric (side σ along).1.compatible ((form_iff S π v).1.trans (congrArg Unr (recF_singleton _ v)).symm.to_iff)
      ((form_iff S π v).2.trans (congrArg (fun φ : WeilDeligneTheory.Par (WeilDeligneTheory.ptV k v) => ∀ a ∈ φ, WeilDeligneTheory.IsUnramifiedIrreducible a.1.1) (recF_singleton _ v)).symm.to_iff)
  exact ⟨fun ℓ _ lam c n d t con => (this ℓ lam c n d t con).1, fun ℓ _ lam c n d t con => (this ℓ lam c n d t con).2⟩

theorem weilDeligne (v) : ForParts P fun ℓ _ n lam R => (∃ V, IsWeilDeligne R v V) ∧ (∃ U, IsRec (n := n) (motivic π) v U) ∧
    ∀ ι : ℂ ≃+* PadicAlgCl ℓ, (∀ a, lam a = ι a) → ∀ V U, IsWeilDeligne R v V → IsRec (motivic π) v U → V.Iso (U.map ι.toRingHom) := by
  obtain ⟨U, D, -, -, all⟩ := core pairs h
  refine all _ fun ℓ _ lam c R ⟨σ, along⟩ fss side => ⟨((side σ along).1.compatible.finite v).1, (S.loc.form k _ (motivic π).f v π.2).2.2, fun ι e V U hV u => ?_⟩
  exact S.loc.back (WeilDeligneTheory.ptV k v) _ _ ι V U ((WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1.inj (WeilDeligneTheory.ptV k v) _ _ _).2 (ReciprocityAllWeights.FrobeniusSemisimplicity₂.frobeniusSemisimple_map_complex (x := WeilDeligneTheory.ptV k v) (fss v V hV) _) u.1
    (((((side ι.symm fun a => ι.symm_apply_eq.2 (e a)).1.compatible.finite v).2 V hV).trans (recF_singleton _ v)).trans u.2.symm))

theorem weights : Weights P π := by
  obtain ⟨U, D, l, inf, all⟩ := core pairs h
  refine all _ fun ℓ _ lam c R ⟨σ, along⟩ _ side => ⟨rfl, ?_, fun ι eq τ e he w => ?_⟩
  · have : Infinite (Place k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
    obtain ⟨V, hV⟩ := ((side σ along).1.compatible.finite (Classical.arbitrary _)).1
    exact (S.galois k ℓ σ c _ R _ V (side σ along).1.geometric hV).2.2
  have has := (side ι.symm fun a => ι.symm_apply_eq.2 (eq a)).1.factors.weights e
  rw [show ι.symm.toRingHom.comp (e.comp (algebraMap k Qb)) = τ from RingHom.ext fun x => ι.symm_apply_eq.2 (he x)] at has
  rw [← S.poly.weights (D.hodge τ) π.rk _ (by obtain ⟨_, a, e, -⟩ := has; simp [← e]) (l.hodge τ) (inf τ)]
  exact ⟨fun x => x.unique has, fun x => x ▸ has⟩

theorem euler (v : Place k) : (∃ Rv : P.E[X], (∀ i, IsIntegral ℤ (Rv.coeff i)) ∧
      (∀ s : ℂ, LocalLanglandsTheory.localLFactorInv {motivic π} v s = Rv.eval₂ P.E.subtype ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) ∧
      ForParts P fun ℓ _ _ lam R => (ℓ : 𝓞 k) ∉ v.asIdeal → HasEulerFactor R v (Rv.map lam)) ∧
    ((π.f.loc v).Sph → ∃ Q : P.E[X], (∀ i, IsIntegral ℤ (Q.coeff i)) ∧ Q.map P.E.subtype = MainClauses.AbelianCuspForms.polynomial (satI {π}) 1 v ∧
      ForParts P fun ℓ _ _ lam R => (ℓ : 𝓞 k) ∉ v.asIdeal → Projector.HasPolynomial R v (Q.map lam)) := by
  obtain ⟨U, D, l, -, all⟩ := core pairs h
  obtain ⟨Rv, hR⟩ := l.main.euler v
  obtain ⟨Z, hZ, int⟩ := l.euler v
  have one := NumberField.HeightOneSpectrum.one_lt_absNorm v
  replace int := S.poly.integral _ _ _ Rv Z one (fun s => (hR s).symm.trans (hZ s)) fun α m => (int α m).1
  refine ⟨⟨Rv, int, l.main.automorphic.1 ▸ hR, all _ fun ℓ _ lam c R ⟨σ, along⟩ _ side => euler_of S (side σ along).1.factors along hR⟩, fun sph => ?_⟩
  have sph' := (sph_motivic S π v).1.2 sph
  have factor : IsFactor P.E.subtype (Ideal.absNorm v.asIdeal) Rv (AutomorphicTensorProduct.sat ((motivic π).f.loc v)) := by
    obtain ⟨ℓ, prime, away⟩ := Etale.exists_away v
    have : Fact ℓ.Prime := ⟨prime⟩
    obtain ⟨c⟩ := Etale.nonempty_equiv k
    obtain ⟨σ⟩ := Etale.nonempty_ringEquiv ℓ
    obtain ⟨_, -, some⟩ := h.2
    obtain ⟨n, d, t, con, -⟩ := some ℓ (σ.symm.toRingHom.comp P.E.subtype)
    refine all (fun ℓ _ _ _ _ => (ℓ : 𝓞 k) ∉ v.asIdeal → _) (fun ℓ _ lam c R ⟨σ, along⟩ _ side away s => ?_) ℓ _ c n d t con away
    obtain ⟨g, 𝔓, max, lies, frob⟩ := Projector.exists_isFrobenius v
    obtain ⟨Q, hQ, e⟩ := (side σ along).1.factors.away v away
    obtain ⟨un, sat⟩ := (side σ along).2 v away 𝔓 max lies
    obtain ⟨α, hα, roots⟩ := sat sph'
    rw [← hR, e, Variety.eq_charpoly (hQ 𝔓 max lies g frob) fun y x hx => by rw [un.1 sph' x hx, Units.val_one, Matrix.one_mulVec], roots g frob, show AutomorphicTensorProduct.sat ((motivic π).f.loc v) = AutomorphicRepresentationsGL.ms α from IsobaricReciprocityDirectSums.sat_eq hα]
  obtain ⟨Q, int', hQ⟩ := S.poly.reflect _ _ _ Rv _ one factor int
  refine ⟨Q, int', ?_, all _ fun ℓ _ lam c R ⟨σ, along⟩ _ side away 𝔓 max lies => ?_⟩
  · rw [hQ, polynomial_eq, satI, Multiset.singleton_bind]
    refine congrArg (fun Z : Multiset ℂ => (Z.map (X - C ·)).prod) ((AutomorphicTensorProduct.sat_twAbs LocalLanglandsTheory.compatibilityPrerequisites_holds.inn π.2 _ sph sph').trans (Multiset.map_congr rfl fun z _ => congrArg (· * z) ?_))
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg _)]
    exact congrArg₂ _ rfl (by push_cast; ring)
  obtain ⟨un, sat⟩ := (side σ along).2 v away 𝔓 max lies
  obtain ⟨α, hα, roots⟩ := sat sph'
  refine ⟨un.1 sph', fun g frob => Polynomial.map_injective σ.toRingHom σ.injective ?_⟩
  rw [Polynomial.map_map, show σ.toRingHom.comp lam = P.E.subtype from RingHom.ext along, hQ, show AutomorphicTensorProduct.sat ((motivic π).f.loc v) = AutomorphicRepresentationsGL.ms α from IsobaricReciprocityDirectSums.sat_eq hα, ← roots g frob]
  exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq ((Matrix.charpoly_monic _).map _) IsAlgClosed.card_roots_eq_natDegree).symm

end AbelianMotives.ClassicalResults₂.WeightOneSystems.Join
