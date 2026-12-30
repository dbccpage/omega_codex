import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriFaces.CellFiltration
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.LocalHeckeOperators
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.DoubleCosetComposition
import Gln.Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.Statements
section
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL dbl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps
namespace IwahoriCosetOperators
section loc
variable {S : Type} [CommRing S] {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
open ArithmeticGroupCohomology.LevelIdealQuotient TameTaylorWilesSystems.IwahoriCharacters TameTaylorWilesSystems.IntegralUnitriangular₂ MiddleDegreeVanishing.QuotientMapOrbitPush in
theorem hecke_sub_iwahori_doubleCoset_mem_ideal (L : Level S (TameTaylorWilesSystems.Gv v n)) (hK : L.K = AutomorphicRepresentationsGL.Iw v n) (hχ : L.χ = 1) (δ : TameTaylorWilesSystems.Gv v n)
    [hf : Finite (L.K ⧸ TameTaylorWilesSystems.cap L.K L.K δ)] :
    L.hk (MonoidHom.id _) L.K δ - dbl S (MonoidHom.id _) (AutomorphicRepresentationsGL.Iw v n) δ ∈ L.ideal := by
  obtain ⟨X, hX⟩ := reps_ex L.K δ hf
  have f1 := orbit_fin L hX
  have h1 := hk_sub_dsum_mem_ideal L hχ δ f1
  obtain ⟨K, χ⟩ := L
  obtain rfl : K = AutomorphicRepresentationsGL.Iw v n := hK
  have e : dbl S (MonoidHom.id _) (AutomorphicRepresentationsGL.Iw v n) δ = cosetRepresentativeSum₂ S f1.toFinset := by
    rw [dbl_eq _ f1]; simp [cosetRepresentativeSum₂, map_sum]
  rw [e]; exact h1
theorem tame_one : TameTaylorWilesSystems.IsTameChar v (fun _ : TameTaylorWilesSystems.Fv v => (1 : S)) := ⟨rfl, fun _ _ _ _ => (one_mul 1).symm, fun _ _ => rfl⟩
theorem locLev : ArithmeticGroupCohomology.IsLocLev (Level.triv S (AutomorphicRepresentationsGL.Iw v n)) (fun _ _ => (1 : S)) :=
  Or.inr ⟨NonPolarizableAndCovers.IwahoriDoubleCosetFactorisation.iwahori_eq_iwahori, fun _ => tame_one, fun k => by simp only [Level.triv, Finset.prod_const_one]; rfl⟩
def IsDominantDiagonal₂ (δ : GL (Fin n) (Fv F v)) : Prop :=
  (∀ i j, i ≠ j → δ.val i j = 0) ∧ ∀ i j, i ≤ j → Valued.v (δ.val i i) ≤ Valued.v (δ.val j j)
theorem isDom {δ : GL (Fin n) (Fv F v)} (h : IsDominantDiagonal₂ δ) : ArithmeticGroupCohomology.IsDom (Level.triv S (AutomorphicRepresentationsGL.Iw v n)) δ := ⟨h.1, Or.inr h.2⟩
theorem tk_val_diag (v : Pl F) (N k : ℕ) (i : Fin N) :
    (UnitaryTraceFormula.tk v N k).val i i = ((SymplecticTransfer.unif v ^ (if (i : ℕ) < k then (1 : ℤ) else 0) : (Fv F v)ˣ) : Fv F v) := by
  show (SymplecticTransfer.tμ N v _).val i i = _
  rw [NonPolarizableAndCovers.IwahoriDoubleCosetFactorisation.torusElement_eq_diagonal_uniformiser]
  show Matrix.diagonal _ i i = _
  rw [Matrix.diagonal_apply_eq]
theorem isDominantDiagonal_tk (v : Pl F) (N k : ℕ) : IsDominantDiagonal₂ (UnitaryTraceFormula.tk v N k) := by
  refine ⟨fun i j h => ?_, fun i j hij => ?_⟩
  · show Matrix.diagonal _ i j = 0
    exact Matrix.diagonal_apply_ne _ h
  rw [tk_val_diag, tk_val_diag]
  by_cases hj : (j : ℕ) < k
  · have hi : (i : ℕ) < k := lt_of_le_of_lt (Fin.le_def.1 hij) hj
    rw [if_pos hi, if_pos hj]
  · rw [if_neg hj, zpow_zero, Units.val_one, map_one]
    exact TameTaylorWilesSystems.IntegralUnitriangular₂.v_zpow_le NonPolarizableAndCovers.IwahoriDoubleCosetFactorisation.unif_chosen_uniformizer (by split_ifs <;> norm_num)
theorem finite_iwahori_orbit_of_isDominantDiagonal (v : Pl F) (δ : GL (Fin n) (Fv F v)) (hd : IsDominantDiagonal₂ δ) :
    (MulAction.orbit (AutomorphicRepresentationsGL.Iw v n) (δ : GL (Fin n) (Fv F v) ⧸ AutomorphicRepresentationsGL.Iw v n)).Finite := by
  obtain ⟨f1, -⟩ := ArithmeticGroupCohomology.locComm F v n ℂ _ _ (locLev (S := ℂ)) δ δ (isDom hd) (isDom hd)
  obtain ⟨X, hX⟩ := ArithmeticGroupCohomology.LevelIdealQuotient.reps_ex _ δ f1
  exact ArithmeticGroupCohomology.LevelIdealQuotient.orbit_fin (Level.triv ℂ (AutomorphicRepresentationsGL.Iw v n)) hX
theorem placeI {R 𝒢 : Type} [CommRing R] [Group 𝒢] (L : Level R 𝒢) (v : Pl F) (j : GL (Fin n) (Fv F v) →* 𝒢)
    (hf : ∀ x ∈ L.K, ∃ k, j k ∈ L.K ∧ ∀ h, Commute (x * (j k)⁻¹) (j h))
    (hres : L.res j = Level.triv R (AutomorphicRepresentationsGL.Iw v n)) (δ δ' : GL (Fin n) (Fv F v)) (hd : IsDominantDiagonal₂ δ) (hd' : IsDominantDiagonal₂ δ') :
    dbl R j (AutomorphicRepresentationsGL.Iw v n) δ ∈ L.hecke ∧
    dbl R j (AutomorphicRepresentationsGL.Iw v n) δ * dbl R j (AutomorphicRepresentationsGL.Iw v n) δ' - dbl R j (AutomorphicRepresentationsGL.Iw v n) δ' * dbl R j (AutomorphicRepresentationsGL.Iw v n) δ ∈ L.ideal := by
  obtain ⟨g1, g2, -⟩ := ArithmeticGroupCohomology.locGlob R _ _ L j hf
  rw [hres] at g1 g2
  set Lk : Level R (GL (Fin n) (Fv F v)) := Level.triv R (AutomorphicRepresentationsGL.Iw v n) with hLk
  obtain ⟨f1, m1, c1, -, -, -⟩ := ArithmeticGroupCohomology.locComm F v n R Lk _ locLev δ δ' (isDom hd) (isDom hd')
  obtain ⟨f2, m2, -, -, -, -⟩ := ArithmeticGroupCohomology.locComm F v n R Lk _ locLev δ' δ (isDom hd') (isDom hd)
  have e1 := @hecke_sub_iwahori_doubleCoset_mem_ideal R _ F _ _ v n Lk rfl rfl δ f1
  have e2 := @hecke_sub_iwahori_doubleCoset_mem_ideal R _ F _ _ v n Lk rfl rfl δ' f2
  rw [WeightedShifting.LocalHeckeOperators.dbl_map _ _ _ (finite_iwahori_orbit_of_isDominantDiagonal v δ hd), WeightedShifting.LocalHeckeOperators.dbl_map _ _ _ (finite_iwahori_orbit_of_isDominantDiagonal v δ' hd')]
  have md : dbl R (MonoidHom.id _) (AutomorphicRepresentationsGL.Iw v n) δ ∈ Lk.hecke := by
    have := sub_mem m1 (WeightedShifting.LocalHeckeOperators.ideal_hecke Lk e1)
    rwa [sub_sub_cancel] at this
  refine ⟨g2 _ md, ?_⟩
  have c := WeightedShifting.LocalHeckeOperators.comm_congr Lk m1 m2 c1 e1 e2
  have : MonoidAlgebra.mapDomainRingHom R j _ ∈ L.ideal := g1 _ c
  rw [map_sub, map_mul, map_mul] at this
  exact this
end loc
end IwahoriCosetOperators
end UnitaryCusps
end
end
section
open scoped Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL dbl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps
namespace IwahoriCosetOperators
open WeightedShifting.LocalHeckeOperators WeightedShifting.PlaceHeckeIdeal
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E]
theorem res_at (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Finset (Pl E)) (v w : Pl E) (hw : w ∉ S) :
    (UnitaryCusps.Face.iwahoriPairLevel p n S v).res (localToAdelicGL w) = Level.triv (Ol p) (UnitaryCusps.Face.iwahoriAtConjugatePair v n w) := by
  refine level_eq _ _ (Subgroup.ext fun x => ?_) fun k => rfl
  show localToAdelicGL w x ∈ prodGL (fun u => if u ∈ S then ⊤ else UnitaryCusps.Face.iwahoriAtConjugatePair v n u) ↔ _
  constructor
  · intro h
    have := mem_prod.1 h w
    simpa [cmp_loc, hw] using this
  · intro h
    exact loc_mem (J := fun u => if u ∈ S then ⊤ else UnitaryCusps.Face.iwahoriAtConjugatePair v n u) (by simpa [hw] using h)
theorem spl_ne {S : Finset (Pl E)} {v : Pl E} (x : WeightedShifting.Spl (UnitaryCusps.Face.sPlus S v)) : x.1 ∉ S ∧ x.1 ≠ v ∧ x.1 ≠ cP v := by
  have h := x.2.1
  simp only [UnitaryCusps.Face.sPlus, Finset.mem_insert, not_or] at h
  exact ⟨h.2.2, h.1, h.2.1⟩
theorem act_i (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Finset (Pl E)) (v : Pl E) (hv : v ∉ S) (hc : cP v ≠ v) :
    ∃ a : (UnitaryCusps.Face.iwahoriPairLevel p n S v).Act (UnitaryCusps.Face.TIw p n S v), UnitaryCusps.Face.IsIwahoriOperatorAction p a := by
  let o : UnitaryCusps.Face.IxI n S v → MonoidAlgebra (Ol p) (GLa E n) := Sum.elim
    (fun x => dbl (Ol p) (localToAdelicGL x.1.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin n)) (tb x.1.1 n (x.2.1 : ℕ) x.2.2))
    (fun k => dbl (Ol p) (localToAdelicGL v) (AutomorphicRepresentationsGL.Iw v n) (UnitaryTraceFormula.tk v n k))
  have resK : ∀ x : WeightedShifting.Spl (UnitaryCusps.Face.sPlus S v),
      (UnitaryCusps.Face.iwahoriPairLevel p n S v).res (localToAdelicGL x.1) = Level.triv (Ol p) (SymplecticTransfer.IntegralGLSubgroup x.1 (Fin n)) := fun x => by
    rw [res_at p n S v x.1 (spl_ne x).1]
    simp [UnitaryCusps.Face.iwahoriAtConjugatePair, (spl_ne x).2.1, (spl_ne x).2.2]
  have resI : (UnitaryCusps.Face.iwahoriPairLevel p n S v).res (localToAdelicGL v) = Level.triv (Ol p) (AutomorphicRepresentationsGL.Iw v n) := by
    rw [res_at p n S v v hv]
    simp [UnitaryCusps.Face.iwahoriAtConjugatePair]
  have pl : ∀ (x : WeightedShifting.Spl (UnitaryCusps.Face.sPlus S v)) (δ δ' : GL (Fin n) (Fv E x.1)), (∀ i j, i ≠ j → δ.val i j = 0) →
      (∀ i j, i ≠ j → δ'.val i j = 0) → _ := fun x δ δ' hd hd' =>
    place (UnitaryCusps.Face.iwahoriPairLevel p n S v) x.1 (localToAdelicGL x.1) (fun y hy => fac x.1 y hy) (resK x) δ δ' hd hd'
  have plI : ∀ k k' : ℕ, _ := fun k k' =>
    placeI (UnitaryCusps.Face.iwahoriPairLevel p n S v) v (localToAdelicGL v) (fun y hy => fac v y hy) resI (UnitaryTraceFormula.tk v n k) (UnitaryTraceFormula.tk v n k')
      (isDominantDiagonal_tk v n k) (isDominantDiagonal_tk v n k')
  have mem : ∀ x, o x ∈ (UnitaryCusps.Face.iwahoriPairLevel p n S v).hecke := by
    rintro (x | k)
    · exact (pl x.1 (tb x.1.1 n (x.2.1 : ℕ) x.2.2) (tb x.1.1 n (x.2.1 : ℕ) x.2.2) (signedMinusculeDiagonal_apply_of_ne x.1.1 _ x.2.2)
      (signedMinusculeDiagonal_apply_of_ne x.1.1 _ x.2.2)).1
    · exact (plI k k).1
  have comm : ∀ x y, o x * o y - o y * o x ∈ (UnitaryCusps.Face.iwahoriPairLevel p n S v).ideal := by
    rintro (⟨w, i, b⟩ | k) (⟨w', i', b'⟩ | k')
    · by_cases e : w = w'
      · subst e
        exact (pl w (tb w.1 n (i : ℕ) b) (tb w.1 n (i' : ℕ) b') (signedMinusculeDiagonal_apply_of_ne w.1 _ b) (signedMinusculeDiagonal_apply_of_ne w.1 _ b')).2
      · have e' : w.1 ≠ w'.1 := fun h => e (Subtype.ext h)
        show dbl (Ol p) (localToAdelicGL w.1) _ _ * dbl (Ol p) (localToAdelicGL w'.1) _ _ -
          dbl (Ol p) (localToAdelicGL w'.1) _ _ * dbl (Ol p) (localToAdelicGL w.1) _ _ ∈ _
        rw [dbl_map _ _ _ (orb_fin w.1 _ (signedMinusculeDiagonal_apply_of_ne w.1 _ b)), dbl_map _ _ _ (orb_fin w'.1 _ (signedMinusculeDiagonal_apply_of_ne w'.1 _ b')),
          mapDomain_mul_mapDomain_comm₂ _ _ (fun a c => loc_comm (Ne.symm e') a c), sub_self]
        exact zero_mem _
    · show dbl (Ol p) (localToAdelicGL w.1) _ _ * dbl (Ol p) (localToAdelicGL v) _ _ -
        dbl (Ol p) (localToAdelicGL v) _ _ * dbl (Ol p) (localToAdelicGL w.1) _ _ ∈ _
      rw [dbl_map _ _ _ (orb_fin w.1 _ (signedMinusculeDiagonal_apply_of_ne w.1 _ b)), dbl_map _ _ _ (finite_iwahori_orbit_of_isDominantDiagonal v _ (isDominantDiagonal_tk v n k')),
        mapDomain_mul_mapDomain_comm₂ _ _ (fun a c => loc_comm (Ne.symm (spl_ne w).2.1) a c), sub_self]
      exact zero_mem _
    · show dbl (Ol p) (localToAdelicGL v) _ _ * dbl (Ol p) (localToAdelicGL w'.1) _ _ -
        dbl (Ol p) (localToAdelicGL w'.1) _ _ * dbl (Ol p) (localToAdelicGL v) _ _ ∈ _
      rw [dbl_map _ _ _ (orb_fin w'.1 _ (signedMinusculeDiagonal_apply_of_ne w'.1 _ b')), dbl_map _ _ _ (finite_iwahori_orbit_of_isDominantDiagonal v _ (isDominantDiagonal_tk v n k)),
        mapDomain_mul_mapDomain_comm₂ _ _ (fun a c => loc_comm (spl_ne w').2.1 a c), sub_self]
      exact zero_mem _
    · exact (plI k k').2
  obtain ⟨a, -, ha⟩ := (ArithmeticGroupCohomology.actMk (Ol p) (GLa E n) _ (UnitaryCusps.Face.iwahoriPairLevel p n S v)).1 o mem comm
  refine ⟨a, fun x => ?_, fun k => ?_⟩
  · rw [ha (Sum.inl x)]
    convert (UnitaryCusps.Face.iwahoriPairLevel p n S v).ideal.zero_mem using 1
    exact sub_self _
  · rw [ha (Sum.inr k)]
    convert (UnitaryCusps.Face.iwahoriPairLevel p n S v).ideal.zero_mem using 1
    exact sub_self _
end IwahoriCosetOperators
end UnitaryCusps
end
end
section
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level dbl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps
namespace IwahoriCosetOperators
theorem dbl_reps {S G : Type} [CommRing S] [Group G] (K : Subgroup G) (δ : G) (X : Finset G)
    (h1 : ∀ x ∈ X, x ∈ K) (h2 : ∀ u ∈ K, ∃! x, x ∈ X ∧ δ⁻¹ * (x⁻¹ * u) * δ ∈ K) :
    dbl S (MonoidHom.id G) K δ - ∑ x ∈ X, MonoidAlgebra.single (x * δ) (1 : S) ∈ (Level.triv S K).ideal := by
  have hf : (MulAction.orbit K (δ : G ⧸ K)).Finite := by
    refine (X.finite_toSet.image (fun x => ((x * δ : G) : G ⧸ K))).subset ?_
    rintro _ ⟨k, rfl⟩
    obtain ⟨x, ⟨hxX, hx⟩, -⟩ := h2 k.1 k.2
    refine ⟨x, hxX, ?_⟩
    show ((x * δ : G) : G ⧸ K) = ((k.1 * δ : G) : G ⧸ K)
    rw [QuotientGroup.eq, show (x * δ)⁻¹ * (k.1 * δ) = δ⁻¹ * (x⁻¹ * k.1) * δ by group]
    exact hx
  have e : dbl S (MonoidHom.id G) K δ = ∑ x ∈ X, MonoidAlgebra.single (((x * δ : G) : G ⧸ K).out) (1 : S) := by
    rw [dbl, finsum_mem_eq_finite_toFinset_sum _ hf]
    symm
    refine Finset.sum_bij (fun x _ => ((x * δ : G) : G ⧸ K)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      rw [Set.Finite.mem_toFinset]
      exact ⟨⟨x, h1 x hx⟩, rfl⟩
    · intro x1 hx1 x2 hx2 e
      have e' : δ⁻¹ * (x1⁻¹ * x2) * δ ∈ K := by
        have := QuotientGroup.eq.1 e
        rwa [show (x1 * δ)⁻¹ * (x2 * δ) = δ⁻¹ * (x1⁻¹ * x2) * δ by group] at this
      obtain ⟨y, -, hy⟩ := h2 x2 (h1 x2 hx2)
      rw [hy x1 ⟨hx1, e'⟩, hy x2 ⟨hx2, by simp [K.one_mem]⟩]
    · intro c hc
      rw [Set.Finite.mem_toFinset] at hc
      obtain ⟨k, rfl⟩ := hc
      obtain ⟨x, ⟨hxX, hx⟩, -⟩ := h2 k.1 k.2
      refine ⟨x, hxX, ?_⟩
      show ((x * δ : G) : G ⧸ K) = ((k.1 * δ : G) : G ⧸ K)
      rw [QuotientGroup.eq, show (x * δ)⁻¹ * (k.1 * δ) = δ⁻¹ * (x⁻¹ * k.1) * δ by group]
      exact hx
  rw [e, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun x _ => ?_
  obtain ⟨h, eh⟩ := QuotientGroup.mk_out_eq_mul K (x * δ)
  rw [eh]
  have : MonoidAlgebra.single (x * δ * h.1) (1 : S) - MonoidAlgebra.single (x * δ) 1 =
      MonoidAlgebra.single (x * δ) (1 : S) * (MonoidAlgebra.single h.1 1 - MonoidAlgebra.single 1 ((Level.triv S K).χ h).val) := by
    rw [mul_sub, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one, mul_one]
    show _ = _ - MonoidAlgebra.single (x * δ) (1 * ((1 : Sˣ) : S))
    rw [Units.val_one, mul_one]
  rw [this]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨h, rfl⟩)
end IwahoriCosetOperators
end UnitaryCusps
end
end
section
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps
namespace IwahoriCosetOperators
theorem e1_iff (w : WithZero (Multiplicative ℤ)) : WithZero.exp (1 : ℤ) * w ≤ 1 ↔ w < 1 := by
  by_cases h0 : w = 0
  · simp [h0]
  rw [← WithZero.exp_log h0, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp, WithZero.exp_lt_exp]
  omega
theorem blk_mul {R : Type} [Semiring R] {N k : ℕ} (A B : Matrix (Fin N) (Fin N) R)
    (hA : ∀ r s, A r s ≠ 0 → (r : ℕ) < k ∧ k ≤ (s : ℕ)) (hB : ∀ r s, B r s ≠ 0 → (r : ℕ) < k ∧ k ≤ (s : ℕ)) :
    A * B = 0 := by
  ext r s
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : A r j = 0
  · simp [h]
  by_cases h' : B j s = 0
  · simp [h']
  exact absurd (hA r j h).2 (not_le.2 (hB j s h').1)
theorem key {R : Type} [Ring R] (P x xi : R) (hP : P * P = P) (h1 : x * xi = 1) (h2 : xi * x = 1)
    (hx : x * P = P * x * P) (hxi : xi * P = P * xi * P) :
    P * x * (1 - P) + P * x * P * xi * (1 - P) * x * (1 - P) = 0 := by
  have e : P * x * P * xi * P = P := by
    calc P * x * P * xi * P = P * x * (P * xi * P) := by noncomm_ring
      _ = P * x * (xi * P) := by rw [hxi]
      _ = P * (x * xi) * P := by noncomm_ring
      _ = P := by rw [h1, mul_one, hP]
  have s1 : (1 - P) * x * (1 - P) = x - P * x := by
    calc (1 - P) * x * (1 - P) = x - P * x - x * P + P * x * P := by noncomm_ring
      _ = x - P * x := by rw [hx]; abel
  have s2 : P * x * P * xi * (x - P * x) = P * x * P - P * x := by
    calc P * x * P * xi * (x - P * x) = P * x * P * (xi * x) - P * x * P * xi * P * x := by noncomm_ring
      _ = _ := by rw [h2, mul_one, e]
  calc P * x * (1 - P) + P * x * P * xi * (1 - P) * x * (1 - P)
      = P * x * (1 - P) + P * x * P * xi * ((1 - P) * x * (1 - P)) := by noncomm_ring
    _ = 0 := by rw [s1, s2]; noncomm_ring
section mat
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {N : ℕ}
theorem int_inv (M : GL (Fin N) (Fv F v)) (h : ∀ i j, Valued.v (M.val i j) ≤ 1) (hd : M.val.det = 1) :
    ∀ i j, Valued.v ((M⁻¹).val i j) ≤ 1 := by
  intro i j
  let M' : Matrix (Fin N) (Fin N) (Valued.v (R := Fv F v)).integer := fun a b => ⟨M.val a b, h a b⟩
  have e1 : M.val = (Valued.v (R := Fv F v)).integer.subtype.mapMatrix M' := by ext a b; rfl
  have e2 : (M⁻¹).val = M.val.adjugate := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, hd, Ring.inverse_one, one_smul]
  rw [e2, e1, ← RingHom.map_adjugate]
  exact (M'.adjugate i j).2
theorem mem_Iw_of_UT (g : GL (Fin N) (Fv F v)) (hg : TameTaylorWilesSystems.IntegralUnitriangular₂.IsIntegralUnitriangular g.val) : g ∈ AutomorphicRepresentationsGL.Iw v N := by
  have hd : g.val.det = 1 := by
    rw [Matrix.det_of_upperTriangular (fun i j h => hg.1 i j h)]
    simp [hg.2.1]
  rw [NonPolarizableAndCovers.IwahoriDoubleCosetFactorisation.iwahori_eq_iwahori, TameTaylorWilesSystems.DoubleCosetRepresentatives₅.memIw TameTaylorWilesSystems.finIdx]
  exact ⟨fun i j => ⟨hg.2.2 i j, int_inv g hg.2.2 hd i j⟩, fun i j h => by rw [hg.1 i j h, map_zero]; exact zero_lt_one⟩
end mat
end IwahoriCosetOperators
end UnitaryCusps
end
end
section
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps
namespace IwahoriCosetOperators
section prj
variable {R : Type} [CommRing R] {N : ℕ}
def prj (k : ℕ) : Matrix (Fin N) (Fin N) R := Matrix.diagonal fun i => if (i : ℕ) < k then 1 else 0
def cop (k : ℕ) : Matrix (Fin N) (Fin N) R := Matrix.diagonal fun i => if (i : ℕ) < k then 0 else 1
theorem one_sub_prj (k : ℕ) : 1 - prj (R := R) (N := N) k = cop k := by
  ext i j
  by_cases h : i = j
  · subst h; simp only [prj, cop, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]; split_ifs <;> simp
  · simp [prj, cop, Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h]
theorem prj_mul_prj (k : ℕ) : prj (R := R) (N := N) k * prj k = prj k := by
  simp only [prj, Matrix.diagonal_mul_diagonal]
  congr 1; funext i; split_ifs <;> simp
theorem proj_mul_mul_coproj_apply (k : ℕ) (M : Matrix (Fin N) (Fin N) R) (r s : Fin N) :
    (prj k * M * cop k : Matrix (Fin N) (Fin N) R) r s = (if (r : ℕ) < k then 1 else 0) * M r s * (if (s : ℕ) < k then 0 else 1) := by
  simp [prj, cop, Matrix.diagonal_mul, Matrix.mul_diagonal]
theorem prj_mul_mul_cop_apply_of_block (k : ℕ) (M : Matrix (Fin N) (Fin N) R) {r s : Fin N} (h : (r : ℕ) < k ∧ k ≤ (s : ℕ)) :
    (prj k * M * cop k : Matrix (Fin N) (Fin N) R) r s = M r s := by
  rw [proj_mul_mul_coproj_apply k M r s, if_pos h.1, if_neg (not_lt.2 h.2)]; ring
theorem prj_mul_mul_cop_apply_of_not_block (k : ℕ) (M : Matrix (Fin N) (Fin N) R) {r s : Fin N} (h : ¬ ((r : ℕ) < k ∧ k ≤ (s : ℕ))) :
    (prj k * M * cop k : Matrix (Fin N) (Fin N) R) r s = 0 := by
  rw [proj_mul_mul_coproj_apply k M r s]
  by_cases hr : (r : ℕ) < k
  · rw [if_pos hr, if_pos (by omega)]; ring
  · rw [if_neg hr]; ring
theorem up_prj (k : ℕ) (x : Matrix (Fin N) (Fin N) R) (hx : ∀ i j, j < i → x i j = 0) :
    x * prj k = prj k * x * prj k := by
  ext r s
  simp only [prj, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hs : (s : ℕ) < k
  · by_cases hr : (r : ℕ) < k
    · simp [hr, hs]
    · rw [hx r s (by rw [Fin.lt_def]; omega)]; simp
  · simp [hs]
end prj
end IwahoriCosetOperators
end UnitaryCusps
end
end
section
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps
namespace IwahoriCosetOperators
section conj
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {N : ℕ}
def mu (k : ℕ) : Fin N → ℤ := fun i => if (i : ℕ) < k then 1 else 0
theorem mu_anti (k : ℕ) : Antitone (mu (N := N) k) := fun i j hij => by
  have := Fin.le_def.1 hij
  simp only [mu]; split_ifs <;> omega
theorem tk_eq_diagonal_uniformiser (k : ℕ) : UnitaryTraceFormula.tk v N k = TameTaylorWilesSystems.uniformiserDiagonal₂ (SymplecticTransfer.unif v) (mu k) := NonPolarizableAndCovers.IwahoriDoubleCosetFactorisation.torusElement_eq_diagonal_uniformiser _
theorem valued_uniformiser_inv : Valued.v (((SymplecticTransfer.unif v ^ (-1 : ℤ) : (Fv F v)ˣ) : Fv F v)) = WithZero.exp 1 := by
  rw [zpow_neg_one, Units.val_inv_eq_inv_val, map_inv₀, NonPolarizableAndCovers.IwahoriDoubleCosetFactorisation.unif_chosen_uniformizer, ← WithZero.exp_neg, neg_neg]
theorem mu_blk {k : ℕ} {r s : Fin N} (h : (r : ℕ) < k ∧ k ≤ (s : ℕ)) : mu k s - mu k r = -1 := by
  simp [mu, h.1, not_lt.2 h.2]
theorem mu_le {k : ℕ} {r s : Fin N} (h : ¬ ((r : ℕ) < k ∧ k ≤ (s : ℕ))) : mu k r ≤ mu k s := by
  simp only [mu]; split_ifs <;> omega
theorem conj_int (k : ℕ) (g : GL (Fin N) (Fv F v)) (h1 : ∀ r s, Valued.v (g.val r s) ≤ 1)
    (h2 : ∀ r s : Fin N, (r : ℕ) < k ∧ k ≤ (s : ℕ) → Valued.v (g.val r s) < 1) (r s : Fin N) :
    Valued.v (((UnitaryTraceFormula.tk v N k)⁻¹ * g * UnitaryTraceFormula.tk v N k).val r s) ≤ 1 := by
  rw [tk_eq_diagonal_uniformiser]
  by_cases h : (r : ℕ) < k ∧ k ≤ (s : ℕ)
  · rw [TameTaylorWilesSystems.IntegralUnitriangular₂.conj_val, map_mul, mu_blk h, valued_uniformiser_inv]; exact (e1_iff _).2 (h2 r s h)
  · exact TameTaylorWilesSystems.DoubleCosetRepresentatives₅.conj_le NonPolarizableAndCovers.IwahoriDoubleCosetFactorisation.unif_chosen_uniformizer _ g r s (mu_le h) (h1 r s)
theorem conj_small (k : ℕ) (g : GL (Fin N) (Fv F v)) {r s : Fin N} (h : (r : ℕ) < k ∧ k ≤ (s : ℕ))
    (hg : Valued.v (((UnitaryTraceFormula.tk v N k)⁻¹ * g * UnitaryTraceFormula.tk v N k).val r s) ≤ 1) : Valued.v (g.val r s) < 1 := by
  rw [tk_eq_diagonal_uniformiser, TameTaylorWilesSystems.IntegralUnitriangular₂.conj_val, map_mul, mu_blk h, valued_uniformiser_inv] at hg; exact (e1_iff _).1 hg
theorem valuation_le_one_of_mem_iwahori {g : GL (Fin N) (Fv F v)} (hg : g ∈ AutomorphicRepresentationsGL.Iw v N) (r s : Fin N) : Valued.v (g.val r s) ≤ 1 := by
  rw [NonPolarizableAndCovers.IwahoriDoubleCosetFactorisation.iwahori_eq_iwahori] at hg
  exact (((TameTaylorWilesSystems.DoubleCosetRepresentatives₅.memIw TameTaylorWilesSystems.finIdx).1 hg).1 r s).1
def OnBlk (k : ℕ) (X : Matrix (Fin N) (Fin N) (Fv F v)) : Prop := ∀ r s, X r s ≠ 0 → (r : ℕ) < k ∧ k ≤ (s : ℕ)
theorem onBlk_neg {k : ℕ} {X : Matrix (Fin N) (Fin N) (Fv F v)} (h : OnBlk k X) : OnBlk k (-X) :=
  fun r s hr => h r s (by simpa using hr)
theorem upperTriangular_one_add_of_onBlock {k : ℕ} {X : Matrix (Fin N) (Fin N) (Fv F v)} (h : OnBlk k X) (hi : ∀ r s, Valued.v (X r s) ≤ 1) :
    TameTaylorWilesSystems.IntegralUnitriangular₂.IsIntegralUnitriangular (1 + X) := by
  have z : ∀ r s : Fin N, ¬ (r : ℕ) < (s : ℕ) → X r s = 0 := fun r s hrs => by
    by_contra hne; have := h r s hne; omega
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i j => ?_⟩
  · rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hij), z i j (by rw [Fin.lt_def] at hij; omega), add_zero]
  · rw [Matrix.add_apply, Matrix.one_apply_eq, z i i (lt_irrefl _), add_zero]
  · refine Valuation.map_add_le _ ?_ (hi i j)
    by_cases e : i = j
    · subst e; simp
    · simp [Matrix.one_apply_ne e]
theorem one_add_inv {k : ℕ} {X : Matrix (Fin N) (Fin N) (Fv F v)} (h : OnBlk k X) : (1 + X) * (1 - X) = 1 := by
  rw [show (1 + X) * (1 - X) = 1 - X * X by noncomm_ring, blk_mul X X h h, sub_zero]
theorem one_sub_inv {k : ℕ} {X : Matrix (Fin N) (Fin N) (Fv F v)} (h : OnBlk k X) : (1 - X) * (1 + X) = 1 := by
  rw [show (1 - X) * (1 + X) = 1 - X * X by noncomm_ring, blk_mul X X h h, sub_zero]
def uX {k : ℕ} (X : Matrix (Fin N) (Fin N) (Fv F v)) (h : OnBlk k X) : GL (Fin N) (Fv F v) :=
  ⟨1 + X, 1 - X, one_add_inv h, one_sub_inv h⟩
theorem uX_mem_Nn {k : ℕ} {X : Matrix (Fin N) (Fin N) (Fv F v)} (h : OnBlk k X) (hi : ∀ r s, Valued.v (X r s) ≤ 1) :
    uX X h ∈ (TameTaylorWilesSystems.IntegralUnitriangular₂.IntegralUnitriangularGroup : Subgroup (TameTaylorWilesSystems.Gv v N)) := by
  refine ⟨upperTriangular_one_add_of_onBlock h hi, ?_⟩
  show TameTaylorWilesSystems.IntegralUnitriangular₂.IsIntegralUnitriangular (1 - X)
  rw [sub_eq_add_neg]
  exact upperTriangular_one_add_of_onBlock (onBlk_neg h) fun r s => by simpa using hi r s
theorem mem_iwahori_of_mem_integralUnipotent {g : GL (Fin N) (Fv F v)} (hg : g ∈ (TameTaylorWilesSystems.IntegralUnitriangular₂.IntegralUnitriangularGroup : Subgroup (TameTaylorWilesSystems.Gv v N))) : g ∈ AutomorphicRepresentationsGL.Iw v N := by
  rw [NonPolarizableAndCovers.IwahoriDoubleCosetFactorisation.iwahori_eq_iwahori]; exact TameTaylorWilesSystems.DoubleCosetRepresentatives₅.Nn_le TameTaylorWilesSystems.finIdx hg
end conj
end IwahoriCosetOperators
end UnitaryCusps
end
end
section
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps
namespace IwahoriCosetOperators
section cos
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {N : ℕ}
def InUnipotentRepresentatives (k : ℕ) (ρ : Finset (Fv F v)) (u : GL (Fin N) (Fv F v)) : Prop :=
  ∀ r s : Fin N, if (r : ℕ) < k ∧ k ≤ (s : ℕ) then u.val r s ∈ ρ else u.val r s = if r = s then 1 else 0
theorem mat_int {A B : Matrix (Fin N) (Fin N) (Fv F v)} (hA : ∀ i j, Valued.v (A i j) ≤ 1)
    (hB : ∀ i j, Valued.v (B i j) ≤ 1) (i j : Fin N) : Valued.v ((A * B) i j) ≤ 1 := by
  rw [Matrix.mul_apply]
  exact Valuation.map_sum_le _ fun l _ => by rw [map_mul]; exact mul_le_one' (hA i l) (hB l j)
theorem prj_int (k : ℕ) (i j : Fin N) : Valued.v ((prj k : Matrix (Fin N) (Fin N) (Fv F v)) i j) ≤ 1 := by
  by_cases e : i = j
  · subst e; simp only [prj, Matrix.diagonal_apply_eq]; split_ifs <;> simp
  · simp [prj, Matrix.diagonal_apply_ne _ e]
variable {k : ℕ} {ρ : Finset (Fv F v)}
theorem onBlock_sub_one_of_inUnipotentRepresentatives {u : GL (Fin N) (Fv F v)} (h : InUnipotentRepresentatives k ρ u) : OnBlk k (u.val - 1) := fun r s hrs => by
  by_contra hb
  have := h r s
  rw [if_neg hb] at this
  apply hrs
  rw [Matrix.sub_apply, this, Matrix.one_apply, sub_self]
theorem eq_blockUnipotent_of_inUnipotentRepresentatives {u : GL (Fin N) (Fv F v)} (h : InUnipotentRepresentatives k ρ u) : u = uX (u.val - 1) (onBlock_sub_one_of_inUnipotentRepresentatives h) :=
  Units.ext (by show u.val = 1 + (u.val - 1); abel)
theorem valued_sub_one_le_one_of_inUnipotentRepresentatives (hρ1 : ∀ x ∈ ρ, ‖x‖ ≤ 1) {u : GL (Fin N) (Fv F v)} (h : InUnipotentRepresentatives k ρ u) (r s : Fin N) :
    Valued.v ((u.val - 1) r s) ≤ 1 := by
  by_cases h0 : (u.val - 1) r s = 0
  · rw [h0, map_zero]; exact zero_le'
  have hb := onBlock_sub_one_of_inUnipotentRepresentatives h r s h0
  have hu := h r s
  rw [if_pos hb] at hu
  have hne : r ≠ s := fun e => by subst e; omega
  rw [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero]
  exact (NonPolarizableAndCovers.IwahoriDoubleCosetFactorisation.nle _).1 (hρ1 _ hu)
theorem mem_integralUnipotent_of_inUnipotentRepresentatives (hρ1 : ∀ x ∈ ρ, ‖x‖ ≤ 1) {u : GL (Fin N) (Fv F v)} (h : InUnipotentRepresentatives k ρ u) :
    u ∈ (TameTaylorWilesSystems.IntegralUnitriangular₂.IntegralUnitriangularGroup : Subgroup (TameTaylorWilesSystems.Gv v N)) := by
  rw [eq_blockUnipotent_of_inUnipotentRepresentatives h]; exact uX_mem_Nn _ (valued_sub_one_le_one_of_inUnipotentRepresentatives hρ1 h)
theorem val_inv_of_inUnipotentRepresentatives {u : GL (Fin N) (Fv F v)} (h : InUnipotentRepresentatives k ρ u) : (u⁻¹).val = 1 - (u.val - 1) := by
  conv_lhs => rw [eq_blockUnipotent_of_inUnipotentRepresentatives h]
  rfl
theorem unipotentRepresentative_eq_of_conj_mem_iwahori (hρ1 : ∀ x ∈ ρ, ‖x‖ ≤ 1) (hρ2 : ∀ x : Fv F v, ‖x‖ ≤ 1 → ∃! y, y ∈ ρ ∧ ‖x - y‖ < 1)
    {u u' : GL (Fin N) (Fv F v)} (h : InUnipotentRepresentatives k ρ u) (h' : InUnipotentRepresentatives k ρ u')
    (hc : (UnitaryTraceFormula.tk v N k)⁻¹ * (u⁻¹ * u') * UnitaryTraceFormula.tk v N k ∈ AutomorphicRepresentationsGL.Iw v N) : u = u' := by
  have e : (u⁻¹ * u').val = 1 + (u'.val - 1) - (u.val - 1) := by
    rw [Units.val_mul, val_inv_of_inUnipotentRepresentatives h]
    conv_lhs => rw [show u'.val = 1 + (u'.val - 1) by abel]
    rw [show (1 - (u.val - 1)) * (1 + (u'.val - 1)) = 1 + (u'.val - 1) - (u.val - 1) - (u.val - 1) * (u'.val - 1) by
      noncomm_ring, blk_mul _ _ (onBlock_sub_one_of_inUnipotentRepresentatives h) (onBlock_sub_one_of_inUnipotentRepresentatives h'), sub_zero]
  refine Units.ext (Matrix.ext fun r s => ?_)
  by_cases hb : (r : ℕ) < k ∧ k ≤ (s : ℕ)
  · have hne : r ≠ s := fun e => by subst e; omega
    have hs := conj_small k _ hb (valuation_le_one_of_mem_iwahori hc r s)
    rw [e, Matrix.sub_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply_ne hne] at hs
    have hs' : ‖u'.val r s - u.val r s‖ < 1 := (NonPolarizableAndCovers.IwahoriDoubleCosetFactorisation.nlt _).2 (by simpa using hs)
    have hu := h r s
    have hu' := h' r s
    rw [if_pos hb] at hu hu'
    obtain ⟨y, -, hy⟩ := hρ2 (u'.val r s) (hρ1 _ hu')
    rw [hy (u.val r s) ⟨hu, hs'⟩, hy (u'.val r s) ⟨hu', by simp⟩]
  · have hu := h r s
    have hu' := h' r s
    rw [if_neg hb] at hu hu'
    rw [hu, hu']
end cos
end IwahoriCosetOperators
end UnitaryCusps
end
end
section
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps
namespace IwahoriCosetOperators
theorem mul_one_sub_neg_corner_mul_expand {R : Type} [Ring R] (P x xi : R) :
    P * ((1 - -(P * (x * P * xi) * (1 - P))) * x) * (1 - P) =
      P * x * (1 - P) + (P * P) * x * P * xi * (1 - P) * x * (1 - P) := by noncomm_ring
theorem one_sub_mul_eq_one_sub_mul_add_sub_mul {R : Type} [Ring R] (X Z x : R) : (1 - X) * x = (1 - Z) * x + (Z - X) * x := by noncomm_ring
section ex
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {N : ℕ} {k : ℕ} {ρ : Finset (Fv F v)}
theorem ex_u (hρ1 : ∀ x ∈ ρ, ‖x‖ ≤ 1) (hρ2 : ∀ x : Fv F v, ‖x‖ ≤ 1 → ∃! y, y ∈ ρ ∧ ‖x - y‖ < 1)
    (x : GL (Fin N) (Fv F v)) (hx : x ∈ (TameTaylorWilesSystems.IntegralUnitriangular₂.IntegralUnitriangularGroup : Subgroup (TameTaylorWilesSystems.Gv v N))) :
    ∃ u, InUnipotentRepresentatives k ρ u ∧ (UnitaryTraceFormula.tk v N k)⁻¹ * (u⁻¹ * x) * UnitaryTraceFormula.tk v N k ∈ AutomorphicRepresentationsGL.Iw v N := by
  obtain ⟨P, hP⟩ : ∃ P : Matrix (Fin N) (Fin N) (Fv F v), P = prj k := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin N) (Fin N) (Fv F v), M = x.val * P * (x⁻¹).val := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Matrix (Fin N) (Fin N) (Fv F v), Z = -(P * M * (1 - P)) := ⟨_, rfl⟩
  have Zout : ∀ r s : Fin N, ¬ ((r : ℕ) < k ∧ k ≤ (s : ℕ)) → Z r s = 0 := fun r s hb => by
    rw [hZ, hP, one_sub_prj, Matrix.neg_apply, prj_mul_mul_cop_apply_of_not_block k M hb, neg_zero]
  have Mint : ∀ i j, Valued.v (M i j) ≤ 1 := by
    rw [hM, hP]; exact mat_int (mat_int hx.1.2.2 (prj_int k)) hx.2.2.2
  have Zint : ∀ r s, Valued.v (Z r s) ≤ 1 := fun r s => by
    by_cases hb : (r : ℕ) < k ∧ k ≤ (s : ℕ)
    · rw [hZ, hP, one_sub_prj, Matrix.neg_apply, prj_mul_mul_cop_apply_of_block k M hb, Valuation.map_neg]; exact Mint r s
    · rw [Zout r s hb, map_zero]; exact zero_le
  have hex : ∀ r s, ∃ y, y ∈ ρ ∧ ‖Z r s - y‖ < 1 := fun r s => (hρ2 (Z r s) ((NonPolarizableAndCovers.IwahoriDoubleCosetFactorisation.nle _).2 (Zint r s))).exists
  let Xm : Matrix (Fin N) (Fin N) (Fv F v) := fun r s =>
    if (r : ℕ) < k ∧ k ≤ (s : ℕ) then Classical.choose (hex r s) else 0
  have hXb : OnBlk k Xm := fun r s h => by
    by_contra hb; exact h (if_neg hb)
  have Xin : ∀ r s : Fin N, (r : ℕ) < k ∧ k ≤ (s : ℕ) → Xm r s ∈ ρ ∧ ‖Z r s - Xm r s‖ < 1 := fun r s hb => by
    simp only [Xm]; rw [if_pos hb]; exact Classical.choose_spec (hex r s)
  have Xint : ∀ r s, Valued.v (Xm r s) ≤ 1 := fun r s => by
    by_cases hb : (r : ℕ) < k ∧ k ≤ (s : ℕ)
    · exact (NonPolarizableAndCovers.IwahoriDoubleCosetFactorisation.nle _).1 (hρ1 _ (Xin r s hb).1)
    · simp only [Xm, if_neg hb, map_zero]; exact zero_le
  have hu : InUnipotentRepresentatives k ρ (uX Xm hXb) := fun r s => by
    by_cases hb : (r : ℕ) < k ∧ k ≤ (s : ℕ)
    · have hne : r ≠ s := fun e => by subst e; omega
      rw [if_pos hb]
      show (1 + Xm) r s ∈ ρ
      rw [Matrix.add_apply, Matrix.one_apply_ne hne, zero_add]; exact (Xin r s hb).1
    · rw [if_neg hb]
      show (1 + Xm) r s = _
      rw [Matrix.add_apply, show Xm r s = 0 from if_neg hb, add_zero, Matrix.one_apply]
  refine ⟨uX Xm hXb, hu, ?_⟩
  have hy : (uX Xm hXb)⁻¹ * x ∈ (TameTaylorWilesSystems.IntegralUnitriangular₂.IntegralUnitriangularGroup : Subgroup (TameTaylorWilesSystems.Gv v N)) := mul_mem (inv_mem (uX_mem_Nn hXb Xint)) hx
  have yval : ((uX Xm hXb)⁻¹ * x).val = (1 - Z) * x.val + (Z - Xm) * x.val := by
    rw [Units.val_mul]
    show (1 - Xm) * x.val = _
    exact one_sub_mul_eq_one_sub_mul_add_sub_mul _ _ _
  have hPP : P * P = P := by rw [hP, prj_mul_prj]
  have hkey : P * ((1 - Z) * x.val) * (1 - P) = 0 := by
    rw [hZ, hM, mul_one_sub_neg_corner_mul_expand, hPP]
    exact key _ _ _ hPP x.mul_inv x.inv_mul (by rw [hP]; exact up_prj k _ hx.1.1) (by rw [hP]; exact up_prj k _ hx.2.1)
  rw [hP, one_sub_prj] at hkey
  have small : ∀ r s : Fin N, (r : ℕ) < k ∧ k ≤ (s : ℕ) → Valued.v (((uX Xm hXb)⁻¹ * x).val r s) < 1 := by
    intro r s hb
    have h0 : ((1 - Z) * x.val) r s = 0 := by
      rw [← prj_mul_mul_cop_apply_of_block k ((1 - Z) * x.val) hb, hkey, Matrix.zero_apply]
    rw [yval, Matrix.add_apply, h0, zero_add, Matrix.mul_apply]
    refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
    rw [map_mul]
    refine mul_lt_one_of_lt_of_le ?_ (hx.1.2.2 j s)
    by_cases hj : (r : ℕ) < k ∧ k ≤ (j : ℕ)
    · rw [Matrix.sub_apply]; exact (NonPolarizableAndCovers.IwahoriDoubleCosetFactorisation.nlt _).1 (Xin r j hj).2
    · rw [Matrix.sub_apply, Zout r j hj, show Xm r j = 0 from if_neg hj, sub_zero, map_zero]; exact zero_lt_one
  have hv := conj_int k _ hy.1.2.2 small
  have hut : TameTaylorWilesSystems.IntegralUnitriangular₂.IsIntegralUnitriangular (((UnitaryTraceFormula.tk v N k)⁻¹ * ((uX Xm hXb)⁻¹ * x) * UnitaryTraceFormula.tk v N k).val) := by
    rw [tk_eq_diagonal_uniformiser] at hv ⊢
    exact TameTaylorWilesSystems.DoubleCosetRepresentatives₅.unitriangular_conj_uniformiserDiagonal _ _ hy.1 hv
  exact mem_Iw_of_UT _ hut
end ex
end IwahoriCosetOperators
end UnitaryCusps
end
end
section
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryCusps.Face
theorem locCos : LocCos := by
  intro F _ _ v S _ N k ρ U hk hρ1 hρ2 hU
  have hU' : ∀ u, u ∈ U ↔ IwahoriCosetOperators.InUnipotentRepresentatives k ρ u := hU
  refine IwahoriCosetOperators.dbl_reps (AutomorphicRepresentationsGL.Iw v N) (UnitaryTraceFormula.tk v N k) U
    (fun u hu => IwahoriCosetOperators.mem_iwahori_of_mem_integralUnipotent (IwahoriCosetOperators.mem_integralUnipotent_of_inUnipotentRepresentatives hρ1 ((hU' u).1 hu))) fun g hg => ?_
  have hg' := hg
  rw [NonPolarizableAndCovers.IwahoriDoubleCosetFactorisation.iwahori_eq_iwahori] at hg'
  obtain ⟨x, hxN, hl⟩ := TameTaylorWilesSystems.DoubleCosetRepresentatives₅.ul TameTaylorWilesSystems.finIdx hg'
  have hlow := TameTaylorWilesSystems.DoubleCosetRepresentatives₅.lower_conj TameTaylorWilesSystems.finIdx NonPolarizableAndCovers.IwahoriDoubleCosetFactorisation.unif_chosen_uniformizer (IwahoriCosetOperators.mu_anti k)
    ((TameTaylorWilesSystems.IwahoriSubgroup₃ v N).mul_mem ((TameTaylorWilesSystems.IwahoriSubgroup₃ v N).inv_mem (TameTaylorWilesSystems.DoubleCosetRepresentatives₅.Nn_le TameTaylorWilesSystems.finIdx hxN)) hg') hl
  rw [← IwahoriCosetOperators.tk_eq_diagonal_uniformiser, ← NonPolarizableAndCovers.IwahoriDoubleCosetFactorisation.iwahori_eq_iwahori] at hlow
  obtain ⟨u, hu, hux⟩ := IwahoriCosetOperators.ex_u (k := k) hρ1 hρ2 x hxN
  have good : (UnitaryTraceFormula.tk v N k)⁻¹ * (u⁻¹ * g) * UnitaryTraceFormula.tk v N k ∈ AutomorphicRepresentationsGL.Iw v N := by
    have e : (UnitaryTraceFormula.tk v N k)⁻¹ * (u⁻¹ * g) * UnitaryTraceFormula.tk v N k =
        ((UnitaryTraceFormula.tk v N k)⁻¹ * (u⁻¹ * x) * UnitaryTraceFormula.tk v N k) * ((UnitaryTraceFormula.tk v N k)⁻¹ * (x⁻¹ * g) * UnitaryTraceFormula.tk v N k) := by group
    rw [e]; exact mul_mem hux hlow
  refine ⟨u, ⟨(hU' u).2 hu, good⟩, fun u' hu' => ?_⟩
  refine IwahoriCosetOperators.unipotentRepresentative_eq_of_conj_mem_iwahori hρ1 hρ2 ((hU' u').1 hu'.1) hu ?_
  have e : (UnitaryTraceFormula.tk v N k)⁻¹ * (u'⁻¹ * u) * UnitaryTraceFormula.tk v N k =
      ((UnitaryTraceFormula.tk v N k)⁻¹ * (u'⁻¹ * g) * UnitaryTraceFormula.tk v N k) * ((UnitaryTraceFormula.tk v N k)⁻¹ * (u⁻¹ * g) * UnitaryTraceFormula.tk v N k)⁻¹ := by group
  rw [e]; exact mul_mem hu'.2 (inv_mem good)
theorem iwahoriOperatorsAct₂ : IwahoriOperatorsAct := fun F _ _ p _ n S v hv hc => IwahoriCosetOperators.act_i p n S v hv hc
end UnitaryCusps.Face
end
end
