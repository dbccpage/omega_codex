import Gln.Results.Clauses.Motives.Correspondences.GeometricSteps
import Gln.Results.Clauses.GaloisRepresentations.WeightMonodromy.SegreEmbedding

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Matrix ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)

namespace MainClauses.ArithmeticGeometry.Chow

namespace LinearSegreMaps

attribute [local instance] MvPolynomial.gradedAlgebra

open SegreEmbedding (ext_near coords_comp)
open HomogeneousCoordinates (exists_base exists_chart)

variable {R : Type} [CommRing R] {n N : ℕ} {T : Scheme.{0}}

def form (M : Matrix (Fin (N + 1)) (Fin (n + 1)) R) (j : Fin (N + 1)) : MvPolynomial (Fin (n + 1)) R :=
  ∑ l, MvPolynomial.C (M j l) * MvPolynomial.X l

variable (M : Matrix (Fin (N + 1)) (Fin (n + 1)) R)

theorem form_hom (j : Fin (N + 1)) : (form M j).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun l _ => (MvPolynomial.isHomogeneous_X R l).C_mul _

theorem eval_form {B : Type} [CommRing B] (ρ : R →+* B) (a : Fin (n + 1) → B) (j : Fin (N + 1)) :
    (form M j).eval₂ ρ a = (M.map ρ *ᵥ a) j := by
  simp [form, MvPolynomial.eval₂_sum, Matrix.mulVec, dotProduct]

abbrev D (j : Fin (N + 1)) : (Space R n).Opens := Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (form M j)

theorem mem_D {B : CommRingCat.{0}} {g : Spec B ⟶ Space R n} {a : Fin (n + 1) → B} (h : HasCoords g a) {ρ : R →+* B}
    (base : g ≫ Space.π R n = Spec.map (CommRingCat.ofHom ρ)) (j : Fin (N + 1)) (z : Spec B) :
    g z ∈ D M j ↔ (M.map ρ *ᵥ a) j ∉ z.asIdeal := by
  rw [← eval_form]
  exact h.mem_basicOpen base (form_hom M j) one_pos z

theorem near (f : T ⟶ Space R n) (hT : ∀ x, ∃ j, f x ∈ D M j) (x : T) :
    ∃ (B : CommRingCat.{0}) (g : Spec B ⟶ T) (ρ : R →+* B) (a : Fin (n + 1) → B), IsOpenImmersion g ∧ x ∈ Set.range g ∧
      (g ≫ f) ≫ Space.π R n = Spec.map (CommRingCat.ofHom ρ) ∧ HasCoords (g ≫ f) a ∧ ∃ j, IsUnit ((M.map ρ *ᵥ a) j) := by
  obtain ⟨j, hj⟩ := hT x
  obtain ⟨B, g, a, hg, ⟨z, hz⟩, ha⟩ := exists_coords_near ((f ⁻¹ᵁ D M j).ι ≫ f) ⟨x, hj⟩
  rw [← Category.assoc] at ha
  obtain ⟨ρ, hρ⟩ := exists_base (((g ≫ (f ⁻¹ᵁ D M j).ι) ≫ f) ≫ Space.π R n)
  refine ⟨B, g ≫ (f ⁻¹ᵁ D M j).ι, ρ, a, inferInstance, ⟨z, ?_⟩, hρ, ha, j, ?_⟩
  · rw [Scheme.Hom.comp_apply, hz]
    rfl
  · by_contra not
    obtain ⟨I, max, mem⟩ := exists_max_ideal_of_mem_nonunits not
    have all : ∀ w : Spec B, ((g ≫ (f ⁻¹ᵁ D M j).ι) ≫ f) w ∈ D M j := fun w => by
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      exact (g w).2
    exact (mem_D M ha hρ j ⟨I, max.isPrime⟩).mp (all _) mem

theorem exists_map (f : T ⟶ Space R n) (hT : ∀ x, ∃ j, f x ∈ D M j) : ∃ k : T ⟶ Space R N, k ≫ Space.π R N = f ≫ Space.π R n ∧
    ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ T) (ρ : R →+* B) (a : Fin (n + 1) → B), (g ≫ f) ≫ Space.π R n = Spec.map (CommRingCat.ofHom ρ) →
      HasCoords (g ≫ f) a → (∃ j, IsUnit ((M.map ρ *ᵥ a) j)) → HasCoords (g ≫ k) (M.map ρ *ᵥ a) := by
  have total : ∀ x : T, ∃ (B : CommRingCat.{0}) (g : Spec B ⟶ T) (h : Spec B ⟶ Space R N), IsOpenImmersion g ∧ x ∈ Set.range g ∧
      ∃ (ρ : R →+* B) (a : Fin (n + 1) → B), (g ≫ f) ≫ Space.π R n = Spec.map (CommRingCat.ofHom ρ) ∧ HasCoords (g ≫ f) a ∧
        HasCoords h (M.map ρ *ᵥ a) ∧ h ≫ Space.π R N = (g ≫ f) ≫ Space.π R n := by
    intro x
    obtain ⟨B, g, ρ, a, hg, hx, base, ha, j, hj⟩ := near M f hT x
    obtain ⟨h, hh⟩ := exists_of_coords ((g ≫ f) ≫ Space.π R n) hj
    exact ⟨B, g, h, hg, hx, ρ, a, base, ha, hh⟩
  obtain ⟨k, hk⟩ := exists_glue (X := T) (Y := Space R N) (fun B g h => ∃ (ρ : R →+* B) (a : Fin (n + 1) → B),
      (g ≫ f) ≫ Space.π R n = Spec.map (CommRingCat.ofHom ρ) ∧ HasCoords (g ≫ f) a ∧
        HasCoords h (M.map ρ *ᵥ a) ∧ h ≫ Space.π R N = (g ≫ f) ≫ Space.π R n)
    (by
      rintro B C φ g h ⟨ρ, a, hρ, ha, hh, base⟩
      refine ⟨φ.hom.comp ρ, _, ?_, coords_comp ha φ, ?_, ?_⟩
      · rw [Category.assoc (Spec.map φ), Category.assoc (Spec.map φ), hρ, ← Spec.map_comp]
        rfl
      · have : (M.map (φ.hom.comp ρ) *ᵥ fun l => φ.hom (a l)) = fun j => φ.hom ((M.map ρ *ᵥ a) j) := by
          funext j
          simp [Matrix.mulVec, dotProduct]
        rw [this]
        exact hh.comp φ
      · simp only [Category.assoc, base])
    (by
      rintro B g h h' ⟨ρ, a, hρ, ha, hh, base⟩ ⟨ρ', a', hρ', ha', hh', base'⟩
      obtain rfl : ρ = ρ' := congrArg CommRingCat.Hom.hom (Spec.map_injective (hρ.symm.trans hρ'))
      obtain ⟨u, hu, hua⟩ := ha.exists_unit ha'
      refine (hh.scale hu).ext ?_ (base.trans base'.symm)
      have : (fun j => u * (M.map ρ *ᵥ a) j) = M.map ρ *ᵥ a' := by
        funext j
        simp only [Matrix.mulVec, dotProduct, hua, Finset.mul_sum, mul_left_comm]
      rw [this]
      exact hh')
    total
  refine ⟨k, ext_near fun x => ?_, fun B g ρ a hρ ha ⟨j, hj⟩ => ?_⟩
  · obtain ⟨B, g, h, hg, hx, ρ, a, hρ, ha, hh, base⟩ := total x
    refine ⟨B, g, hg, hx, ?_⟩
    rw [← Category.assoc, hk B g h ⟨ρ, a, hρ, ha, hh, base⟩, base, Category.assoc]
  · obtain ⟨h, hh, base⟩ := exists_of_coords ((g ≫ f) ≫ Space.π R n) hj
    rw [hk B g h ⟨ρ, a, hρ, ha, hh, base⟩]
    exact hh

theorem exists_linear (f : T ⟶ Space R n) (hT : ∀ x, ∃ j, f x ∈ D M j) :
    ∃ k : T ⟶ Space R N, IsLinearBy M f k ∧ (IsFinite f → IsFinite k) := by
  obtain ⟨k, base, hk⟩ := exists_map M f hT
  refine ⟨k, ⟨base, fun B _ _ ρ s a hρ ha => ?_⟩, fun fin => IsFinite.iff_isProper_and_isAffineHom.mpr ⟨?_, ?_⟩⟩
  · rw [← Category.assoc] at hρ
    refine hk (.of B) s ρ a hρ ha ?_
    have all : ∀ w : Sp B, ∃ j, (s ≫ f) w ∈ D M j := fun w => by
      rw [Scheme.Hom.comp_apply]
      exact hT _
    obtain ⟨j, hj⟩ := all (IsLocalRing.closedPoint B)
    exact ⟨j, IsLocalRing.notMem_maximalIdeal.mp ((mem_D M (B := .of B) ha hρ j _).mp hj)⟩
  · have := Space.isProper R n
    have := Space.isProper R N
    have : IsProper (k ≫ Space.π R N) := by
      rw [base]
      infer_instance
    exact IsProper.of_comp k (Space.π R N)
  · refine isAffineHom_of_forall_exists_isAffineOpen _ fun y => ?_
    obtain ⟨j, hj⟩ := exists_chart y
    refine ⟨_, hj, Proj.isAffineOpen_basicOpen _ _ (X_mem j) one_pos, ?_⟩
    have e : k ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X j) = f ⁻¹ᵁ D M j := by
      refine SetLike.ext fun x => ?_
      obtain ⟨B, g, ρ, a, -, ⟨z, rfl⟩, hρ, ha, hu⟩ := near M f hT x
      have hρ' : (g ≫ k) ≫ Space.π R N = Spec.map (CommRingCat.ofHom ρ) := by rw [Category.assoc, base, ← Category.assoc, hρ]
      have e₁ := (hk B g ρ a hρ ha hu).mem_basicOpen hρ' (MvPolynomial.isHomogeneous_X R j) one_pos z
      have e₂ := mem_D M ha hρ j z
      rw [MvPolynomial.eval₂_X, Scheme.Hom.comp_apply] at e₁
      rw [Scheme.Hom.comp_apply] at e₂
      exact e₁.trans e₂.symm
    rw [e]
    exact (Proj.isAffineOpen_basicOpen _ _ (form_hom M j) one_pos).preimage f

theorem linear (f : T ⟶ Space R n) : ∃ (U : T.Opens) (k : U.toScheme ⟶ Space R N), IsLinearBy M (U.ι ≫ f) k ∧
    (∀ (L : Type) [Field L] (ρ : R →+* L) (s : Sp L ⟶ T) (a : Fin (n + 1) → L), s ≫ f ≫ Space.π R n = spectrumMap₂ ρ → HasCoords (B := .of L) (s ≫ f) a →
      (Set.range s ⊆ U ↔ M.map ρ *ᵥ a ≠ 0)) ∧ (U = ⊤ → ∃ k' : T ⟶ Space R N, IsLinearBy M f k' ∧ (IsFinite f → IsFinite k')) := by
  have mem : ∀ x : T, x ∈ (⨆ j, f ⁻¹ᵁ D M j : T.Opens) ↔ ∃ j, f x ∈ D M j := fun x => TopologicalSpace.Opens.mem_iSup
  obtain ⟨k, hk, -⟩ := exists_linear M ((⨆ j, f ⁻¹ᵁ D M j : T.Opens).ι ≫ f) fun x => by
    rw [Scheme.Hom.comp_apply]
    exact (mem _).mp x.2
  refine ⟨_, k, hk, fun L _ ρ s a hρ ha => ?_, fun top => exists_linear M f fun x => (mem x).mp (top ▸ trivial)⟩
  rw [← Category.assoc] at hρ
  have key : ∀ (z : Spec (.of L)) j, f (s z) ∈ D M j ↔ (M.map ρ *ᵥ a) j ≠ 0 := fun z j => by
    have e := mem_D M (B := .of L) ha hρ j z
    have : z.asIdeal = ⊥ := @Ideal.eq_bot_of_prime L _ z.asIdeal z.isPrime
    rw [Scheme.Hom.comp_apply, this, Ideal.mem_bot] at e
    exact e
  rw [Function.ne_iff]
  constructor
  · intro h
    obtain ⟨j, hj⟩ := (mem _).mp (h ⟨(default : Spec (.of L)), rfl⟩)
    exact ⟨j, (key _ j).mp hj⟩
  · rintro ⟨j, hj⟩ _ ⟨z, rfl⟩
    exact (mem _).mpr ⟨j, (key z j).mpr hj⟩

theorem segre {n' : ℕ} (f : T ⟶ Space R n) (g : T ⟶ Space R n') (h : f ≫ Space.π R n = g ≫ Space.π R n')
    (σ : Fin (N + 1) ≃ Fin (n + 1) × Fin (n' + 1)) : ∃ k : T ⟶ Space R N, IsSegre σ f g k ∧
    (IsClosedImmersion (pullback.lift f g h) → IsClosedImmersion k) ∧ (IsClosedImmersion f → IsClosedImmersion k) := by
  obtain ⟨k, base, hk⟩ := WeightMonodromyEveryPrime.Segre.exists_segre σ f g
  have := Space.isProper R n
  have := Space.isProper R n'
  have := Space.isProper R N
  have key : IsProper f → (∀ (Z : Scheme.{0}) (u v : Z ⟶ T), u ≫ f = v ≫ f → u ≫ g = v ≫ g → u = v) → IsClosedImmersion k := fun _ inj => by
    refine (IsClosedImmersion.iff_isProper_and_mono k).2 ⟨?_, ⟨fun u v huv => ?_⟩⟩
    · have : IsProper (k ≫ Space.π R N) := by
        rw [base]
        infer_instance
      exact IsProper.of_comp k (Space.π R N)
    · obtain ⟨h₁, h₂⟩ := WeightMonodromyEveryPrime.Segre.segre_inj σ base (base.trans h) hk huv
      exact inj _ u v h₁ h₂
  refine ⟨k, ⟨base, h.symm, hk⟩, fun c => key ?_ fun Z u v h₁ h₂ => ?_, fun c => key inferInstance fun Z u v h₁ _ => (cancel_mono f).mp h₁⟩
  · have : IsProper (pullback.lift f g h ≫ pullback.fst _ _) := inferInstance
    rwa [pullback.lift_fst] at this
  · rw [← cancel_mono (pullback.lift f g h)]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, h₁]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, h₂]

def antisymmetrisationMatrix (R : Type) [CommRing R] (n : ℕ) : Matrix (Fin (sq n + 1)) (Fin (sq n + 1)) R :=
  Matrix.of fun l m => (if l = m then 1 else 0) - if (pair n).symm ((pair n l).2, (pair n l).1) = m then 1 else 0

theorem skew_mulVec {B : Type} [CommRing B] (ρ : R →+* B) (u : B) (a b : Fin (n + 1) → B) :
    ((antisymmetrisationMatrix R n).map ρ *ᵥ fun l => u * (a (pair n l).1 * b (pair n l).2)) = fun l => u * wedge a b l := by
  funext l
  simp only [antisymmetrisationMatrix, wedge, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, map_sub, apply_ite ρ, map_one, map_zero, sub_mul, ite_mul,
    one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Equiv.apply_symm_apply]
  ring

theorem skew_mulVec' {B : Type} [CommRing B] (ρ : R →+* B) (a b : Fin (n + 1) → B) :
    ((antisymmetrisationMatrix R n).map ρ *ᵥ fun l => a (pair n l).1 * b (pair n l).2) = wedge a b := by
  simpa only [one_mul] using skew_mulVec ρ 1 a b

theorem wedge_eq_zero {B : CommRingCat.{0}} {p q : Spec B ⟶ Space R n} {a b : Fin (n + 1) → B} (ha : HasCoords p a) (hb : HasCoords q b)
    (base : p ≫ Space.π R n = q ≫ Space.π R n) : wedge a b = 0 ↔ p = q := by
  constructor
  · intro h
    have H : ∀ i j, a i * b j = b i * a j := fun i j => by
      have := congrFun h ((pair n).symm (i, j))
      simp only [wedge, Equiv.apply_symm_apply, Pi.zero_apply] at this
      exact sub_eq_zero.mp this
    exact WeightMonodromyEveryPrime.Segre.eq_of_mul (w := 1) (b := b) ha hb ha.unit (fun i k => by rw [one_mul, H]) base
  · rintro rfl
    obtain ⟨u, -, hu⟩ := ha.exists_unit hb
    funext l
    simp only [wedge, hu, Pi.zero_apply]
    ring

theorem secant (f g : T ⟶ Space R n) (h : g ≫ Space.π R n = f ≫ Space.π R n) :
    (∃ (U : T.Opens) (k : U.toScheme ⟶ Space R (sq n)), IsSecant (U.ι ≫ f) (U.ι ≫ g) k ∧
      ∀ (L : Type) [Field L] (s : Sp L ⟶ T), Set.range s ⊆ U ↔ s ≫ f ≠ s ≫ g) ∧
    ∀ k, IsSecant f g k → ∃ k', IsSegre (pair n) f g k' ∧ IsLinear k' k := by
  obtain ⟨k', hk', -⟩ := segre f g h.symm (pair n)
  refine ⟨?_, fun k hk => ⟨k', hk', hk.1.trans hk'.1.symm, antisymmetrisationMatrix R n, fun L _ ρ s c _ hc => ?_⟩⟩
  · obtain ⟨U, k, hk, hU, -⟩ := linear (antisymmetrisationMatrix R n) k'
    refine ⟨U, k, ⟨?_, ?_, fun L _ s a b ha hb => ?_⟩, fun L _ s => ?_⟩
    · rw [hk.1, Category.assoc, Category.assoc, hk'.1]
    · rw [Category.assoc, Category.assoc, h]
    · obtain ⟨ρ, hρ⟩ := exists_base (B := .of L) (s ≫ (U.ι ≫ k') ≫ Space.π R _)
      rw [← Category.assoc] at ha hb
      have := hk'.2.2 (.of L) (s ≫ U.ι) a b ha hb
      rw [Category.assoc] at this
      rw [← skew_mulVec' ρ]
      exact hk.2 L ρ s _ hρ this
    · obtain ⟨ρ, hρ⟩ := exists_base (B := .of L) (s ≫ k' ≫ Space.π R _)
      obtain ⟨a, ha⟩ := exists_coords_field (s ≫ f)
      obtain ⟨b, hb⟩ := exists_coords_field (s ≫ g)
      refine (hU L ρ s _ hρ (hk'.2.2 (.of L) s a b ha hb)).trans (not_congr ?_)
      rw [← wedge_eq_zero ha hb (by rw [Category.assoc, Category.assoc, h]), ← skew_mulVec' ρ]
  · obtain ⟨a, ha⟩ := exists_coords_field (s ≫ f)
    obtain ⟨b, hb⟩ := exists_coords_field (s ≫ g)
    obtain ⟨u, hu, e⟩ := (hk'.2.2 (.of L) s a b ha hb).exists_unit hc
    obtain rfl := funext e
    have := (hk.2.2 L s a b ha hb).scale hu
    rw [← skew_mulVec (B := L) ρ] at this
    exact this

theorem standard (R : Type) [CommRing R] (n : ℕ) : ∃ ι : Space R n ⟶ Space R (n + 1), IsStandard ι := by
  let M : Matrix (Fin (n + 1 + 1)) (Fin (n + 1)) R := Matrix.of fun j l => if j = l.castSucc then 1 else 0
  obtain ⟨ι, base, h⟩ := exists_map M (𝟙 (Space R n)) fun x => by
    obtain ⟨i, hi⟩ := exists_chart x
    have : form M i.castSucc = MvPolynomial.X i := by simp [form, M, apply_ite MvPolynomial.C]
    exact ⟨i.castSucc, by rw [D, this]; exact hi⟩
  refine ⟨ι, base.trans (Category.id_comp _), fun B s a ha => ?_⟩
  obtain ⟨ρ, hρ⟩ := exists_base ((s ≫ 𝟙 _) ≫ Space.π R n)
  have e : M.map ρ *ᵥ a = Fin.snoc (α := fun _ => B) a 0 := by
    funext j
    induction j using Fin.lastCases with
    | last => simp [M, Matrix.mulVec, dotProduct, (Fin.castSucc_ne_last _).symm]
    | cast i => simp [M, Matrix.mulVec, dotProduct, apply_ite ρ]
  obtain ⟨i, hi⟩ := ha.unit
  rw [← e]
  exact h B s ρ a hρ (by rwa [Category.comp_id]) ⟨i.castSucc, by rwa [e, Fin.snoc_castSucc]⟩

end LinearSegreMaps

theorem st_maps : St_maps := fun R _ => ⟨fun _ _ _ M f => LinearSegreMaps.linear M f, fun _ _ _ f g h _ σ => LinearSegreMaps.segre f g h σ,
  fun _ _ f g h => LinearSegreMaps.secant f g h, LinearSegreMaps.standard R⟩

end MainClauses.ArithmeticGeometry.Chow
