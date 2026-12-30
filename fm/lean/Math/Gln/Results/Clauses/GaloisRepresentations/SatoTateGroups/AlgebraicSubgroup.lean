import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.SumWithArtin
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.FrobeniusEquidistribution
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.TopologicalGeneralLinear
import Gln.Results.Clauses.GaloisRepresentations.SatoTateLaw.MixedRepresentations

set_option autoImplicit false

noncomputable section

open NumberField Filter Topology Function Matrix
open FontaineMazurTheory.SatoTate (IsMaximalCompact algebraicGroup cyclotomic cyclotomic_eq coordinates Represents)

namespace MainClauses.ArithmeticGeometry.Name
open CharactersWithLocalConditions (Fld)
open MainClauses.ArithmeticGeometry.SatoTateMaximalCompact Step

namespace Down

variable {n m : ℕ}

theorem subGroup {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] (G : Subgroup A) : IsTopologicalGroup G := inferInstance

theorem exists_conj {A X : Type} [Group A] [TopologicalSpace A] [Group X] [TopologicalSpace X] (t : IsTopologicalGroup X) {c : A →* X} (cc : Continuous c) {K : Subgroup X} {h : X}
    (hc : ∀ x, h * c x * h⁻¹ ∈ K) : ∃ f : A →ₜ* K, ∀ x, (f x).val = h * c x * h⁻¹ :=
  ⟨⟨((MulAut.conj h).toMonoidHom.comp c).codRestrict K hc, ((continuous_const.mul cc).mul continuous_const).subtype_mk hc⟩, fun _ => rfl⟩

theorem part_top {M : Matrix (Fin n) (Fin n) ℂ} {N : Matrix (Fin m) (Fin m) ℂ} {s} (h : FontaineMazurTheory.SatoTate.IsUnitaryPart (Name.sum M N) s) : FontaineMazurTheory.SatoTate.IsUnitaryPart M (top s) := by
  obtain ⟨a, ha, -⟩ := st_part.existsUnique (fun α => α / ‖α‖) M
  obtain ⟨b, hb, -⟩ := st_part.existsUnique (fun α => α / ‖α‖) N
  have e : s = Name.sum a b := (st_part.existsUnique (fun α => α / ‖α‖) (Name.sum M N)).unique h (part_reindex _ (st_part.blocks ha hb))
  rw [e, top_sum]
  exact ha

theorem exists_top (H : Subgroup (GL (Fin (n + m)) ℂ)) (low : ∀ y ∈ H, ∀ i j, y.val (Fin.natAdd n i) (Fin.castAdd m j) = 0) :
    ∃ p : H →* GL (Fin n) ℂ, Continuous p ∧ ∀ y, (p y).val = top y.val.val := by
  let P : H →* Matrix (Fin n) (Fin n) ℂ :=
    { toFun y := top y.val.val
      map_one' := submatrix_one _ (Fin.castAdd_injective n m)
      map_mul' y z := by
        ext i j
        have e : top (y * z).val.val i j = ∑ l, y.val.val (Fin.castAdd m i) l * z.val.val l (Fin.castAdd m j) := rfl
        rw [e, Fin.sum_univ_add]
        simp only [low _ z.2, mul_zero, Finset.sum_const_zero, add_zero]
        rfl }
  exact ⟨P.toHomUnits, Units.continuous_iff.2 ⟨(Units.continuous_val.comp continuous_subtype_val).matrix_submatrix _ _,
    (Units.continuous_coe_inv.comp continuous_subtype_val).matrix_submatrix _ _⟩, fun _ => rfl⟩

variable {k : Fld} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ)

theorem exists_alg (R : AdicGaloisHom k ℓ n) : ∃ H : Subgroup (GL (Fin n) ℂ), algebraicGroup σ.toRingHom R = H ∧ IsAlg H := by
  let P : AbsGaloisGroupOf k →* GL (Fin n) ℂ := (Matrix.GeneralLinearGroup.map σ.toRingHom).comp R
  let c : AbsGaloisGroupOf k →* ℂ :=
    { toFun g := σ.toRingHom (cyclotomic ℓ g)
      map_one' := by rw [cyclotomic_eq, map_one, inv_one, map_one]
      map_mul' a b := by rw [cyclotomic_eq, cyclotomic_eq, cyclotomic_eq, map_mul, mul_inv, map_mul] }
  obtain ⟨H, -, -, -, -, hH, aH, -⟩ := st_pairs zariskiClosureProperties_holds st_part (st_jordan zariskiClosureProperties_holds st_part) _ _ P c
  exact ⟨H, Set.ext fun g => (hH g).symm, aH⟩

theorem map_sum (M : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) (N : Matrix (Fin m) (Fin m) (PadicAlgCl ℓ)) : (Name.sum M N).map σ = Name.sum (M.map σ) (N.map σ) := by
  have e : (Name.sum M N).map σ = reindex finSumFinEquiv finSumFinEquiv ((fromBlocks M 0 0 N).map σ) := rfl
  rw [e, fromBlocks_map, Matrix.map_zero _ (map_zero σ), Matrix.map_zero _ (map_zero σ)]
  rfl

end Down

set_option maxHeartbeats 800000 in
theorem s_down : St_generic → St_dense → St_near → St_fill → St_down := by
  intro gen den near fill law k _ n ℓ _ σ R m T R' K K' G G' geo geo' eR hK hK' B B'
  have hR (g) : (R' g).val.map σ = Name.sum ((R g).val.map σ) ((T g).val.map σ) := by rw [eR, Down.map_sum]
  have L : NearLaws σ R := near k n ℓ σ R
  have L' : NearLaws σ R' := near k _ ℓ σ R'
  obtain ⟨N, -, hN⟩ := L.group
  obtain ⟨H, eH, aH⟩ := Down.exists_alg σ R
  obtain ⟨H', eH', -⟩ := Down.exists_alg σ R'
  have gd : IsGood H K := ((good _ H aH).2.1 K).1 (eH ▸ hK)
  have lies (x) : LiesOver σ R Set.univ x ↔ x ∈ H := by rw [L.univ, eH]; rfl
  have lies' (x) : LiesOver σ R' Set.univ x ↔ x ∈ H' := by rw [L'.univ, eH']; rfl
  obtain ⟨p, cp, hp⟩ := Down.exists_top H' fun y hy i j => by
    have := (lies' y).2 hy (.X (some (Fin.natAdd n i, Fin.castAdd m j))) fun g _ => by
      rw [hR]; simp [coordinates, Name.sum]
    rwa [MvPolynomial.eval_X] at this
  have keep (S) (y : H') (h : LiesOver σ R' S y) : LiesOver σ R S (p y) := fun f hf => by
    obtain ⟨q, hq⟩ := pull_top (m := m) f
    rw [hp, ← hq]
    exact h q fun u hu => by rw [hq, hR, top_sum]; exact hf u hu
  have pH (y : H') : p y ∈ H := (lies _).1 (keep _ y ((lies' _).2 y.2))
  have le : K' ≤ H' := fun x hx => (lies' x).1 ((L'.univ x).2 (hK'.1.1 hx))
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.1.2
  have : CompactSpace K' := isCompact_iff_compactSpace.1 hK'.1.2
  have := Level.groupGL n
  have := Level.groupGL (n + m)
  have := Down.subGroup K
  have := Down.subGroup K'
  have := secondGL n
  have := secondGL (n + m)
  let c : K' →* GL (Fin n) ℂ := p.comp (Subgroup.inclusion le)
  have cc : Continuous c := cp.comp (continuous_subtype_val.subtype_mk _)
  obtain ⟨h₀, hh₀, mK⟩ := gd.into c.range (by rintro _ ⟨x, rfl⟩; exact pH _) (isCompact_range cc)
  obtain ⟨η, -, hη⟩ := L.point _ h₀ (gen k).1.isCompact_univ ((lies _).2 hh₀)
  obtain ⟨κ, hκ⟩ := B.right η
  obtain ⟨h, h1, hc⟩ : ∃ h, (h, 1) ∈ N ∧ ∀ x, h * c x * h⁻¹ ∈ K := by
    have m1 : (κ.val⁻¹ * h₀, η⁻¹ * η) ∈ N := mul_mem (inv_mem ((hN _ _).2 ((B.mem _ _).1 hκ))) ((hN _ _).2 hη)
    rw [inv_mul_cancel] at m1
    refine ⟨_, m1, fun x => ?_⟩
    rw [show κ.val⁻¹ * h₀ * c x * (κ.val⁻¹ * h₀)⁻¹ = κ.val⁻¹ * (h₀ * c x * h₀⁻¹) * κ.val by group]
    exact mul_mem (mul_mem (inv_mem κ.2) (mK _ ⟨x, rfl⟩)) κ.2
  obtain ⟨f, hf⟩ := Down.exists_conj (Level.groupGL n) cc hc
  have part (φ) (y : H') (x : K') (u : FontaineMazurTheory.SatoTate.IsUnitaryPart ((R' φ).val.map σ) (y.val * x.val * y.val⁻¹).val) :
      FontaineMazurTheory.SatoTate.IsUnitaryPart ((R φ).val.map σ) (p y * h⁻¹ * (f x).val * (p y * h⁻¹)⁻¹).val := by
    have e : p y * h⁻¹ * (f x).val * (p y * h⁻¹)⁻¹ = p (y * Subgroup.inclusion le x * y⁻¹) := by
      rw [map_mul, map_mul, map_inv, hf, show p (Subgroup.inclusion le x) = c x from rfl]
      group
    rw [e, hp]
    rw [hR] at u
    exact Down.part_top u
  obtain ⟨x, cl, equi⟩ := (law k ℓ σ.toRingHom n R geo).equidistributed K hK
  obtain ⟨x', cl', equi'⟩ := (law k ℓ σ.toRingHom _ R' geo').equidistributed K' hK'
  have sf : Surjective f := by
    refine fill k ⟨K'⟩ ⟨K⟩ f x' equi' (FrobeniusEquidistribution.of_isConj equi ?_)
    refine ((den k ℓ).1.and ((GeometricRepresentations₃.eventually_isUnramified geo.2).and (GeometricRepresentations₃.eventually_isUnramified geo'.2))).mono fun v e => ?_
    obtain ⟨φ, fr⟩ : ∃ φ : AbsGaloisGroupOf k, FontaineMazurTheory.SatoTate.IsFrobenius v φ := ⟨_, by apply FontaineMazurTheory.SatoTate.isFrobenius_frob⟩
    obtain ⟨y, hy, u⟩ := (cl' v e.1 e.2.2 φ fr (x' v)).2 (IsConj.refl _)
    rw [eH'] at hy
    refine (cl v e.1 e.2.1 φ fr _).1 ⟨_, ?_, part φ ⟨y, hy⟩ (x' v) u⟩
    rw [eH]
    exact H.mul_mem (pH _) (inv_mem ((lies h).1 ((hN _ _).1 h1 _ univ_mem)))
  refine ⟨⟨f.toMonoidHom.comp ((MonoidHom.fst _ _).comp G'.subtype), f.continuous.comp (continuous_fst.comp continuous_subtype_val)⟩, fun a => ?_, fun u => ?_, fun u ⟨y, hy, w⟩ => ?_⟩
  · obtain ⟨b, rfl⟩ := sf a
    obtain ⟨g, hg⟩ := B'.left b
    exact ⟨⟨_, hg⟩, rfl⟩
  · have m0 : (c u.val.1, u.val.2) ∈ N := (hN _ _).2 fun S hS => keep S _ ((B'.mem _ _).1 u.2 S hS)
    have m1 : (h * c u.val.1 * h⁻¹, 1 * u.val.2 * 1⁻¹) ∈ N := mul_mem (mul_mem h1 m0) (inv_mem h1)
    rw [one_mul, inv_one, mul_one, ← hf] at m1
    exact (B.mem _ _).2 ((hN _ _).1 m1)
  · have my : y ∈ H' := (lies' y).1 (hy _ univ_mem)
    have m0 : (p ⟨y, my⟩, 1) ∈ N := (hN _ _).2 fun S hS => keep S _ (hy S hS)
    have m1 : (p ⟨y, my⟩ * h⁻¹, 1 * 1⁻¹) ∈ N := mul_mem m0 (inv_mem h1)
    rw [inv_one, mul_one] at m1
    exact ⟨_, (hN _ _).1 m1, part _ ⟨y, my⟩ u.val.1 w⟩

end MainClauses.ArithmeticGeometry.Name
