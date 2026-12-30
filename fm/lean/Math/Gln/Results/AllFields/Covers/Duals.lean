import Gln.Results.AllFields.Covers.RealTwists
import Gln.Results.AllFields.Covers.Continuity
import Gln.Results.Clauses.GaloisRepresentations.Covers.NumberFieldModels
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.AdicRepresentations
import Gln.Results.Clauses.GaloisRepresentations.Artin.RootsOfUnity
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.AllSums.Cover
open LocalLanglandsTheory Polar
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob satI cf)
open Lift (U)
open Transfer (Grp)
open _root_.MainClauses.ArithmeticGeometry.Param (Iso)
open MainClauses.ArithmeticGeometry.DualFunctionalEquation (dual_val_eq)

section
variable {G H : Type} [Group G] [Group H] {n : ℕ}

omit [Group G] in
theorem conj_iff (ρ ρ' : G → GL (Fin n) ℂ) : (∃ a, ∀ u, ρ' u = a * ρ u * a⁻¹) ↔ Iso (fun u => (ρ' u).val) fun u => (ρ u).val :=
  ⟨fun ⟨a, e⟩ => ⟨a.val, a⁻¹.val, a.mul_inv, a.inv_mul, fun g => congrArg Units.val (eq_mul_inv_iff_mul_eq.1 (e g))⟩,
    fun ⟨X, Y, p, q, c⟩ => ⟨⟨X, Y, p, q⟩, fun u => eq_mul_inv_of_mul_eq (Units.ext (c u))⟩⟩

theorem irreducible_dual {τ : G →* GL (Fin n) ℂ} (h : IsIrreducible τ) : IsIrreducible (dual τ) := ⟨h.1, fun W st => by
  have st' := Dict.stable_orthogonal st
  rw [Dict.dual_dual] at st'
  have nd : (Matrix.toBilin' (1 : Matrix (Fin n) (Fin n) ℂ)).Nondegenerate := LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ (by simp)
  have e := LinearMap.BilinForm.finrank_orthogonal nd W
  have l := W.finrank_le
  rcases h.2 _ st' with j | j <;> rw [j] at e
  · rw [finrank_bot] at e
    exact .inr (Submodule.eq_top_of_finrank_eq (by omega))
  · rw [finrank_top] at e
    exact .inl (Submodule.finrank_eq_zero.1 (by omega))⟩

theorem semisimple {τ : G →* GL (Fin n) ℂ} (h : IsIrreducible τ) : IsSemisimple τ := fun W st => by
  rcases h.2 W st with rfl | rfl
  · exact ⟨⊤, fun _ _ _ => trivial, isCompl_bot_top⟩
  · exact ⟨⊥, fun g v m => by rw [(Submodule.mem_bot ℂ).1 m, mulVec_zero]; exact zero_mem _, isCompl_top_bot⟩

theorem power_sum (M : LocalLanglandsTheory.Mat n) (m : ℕ) : (M ^ m).trace = (M.charpoly.roots.map (· ^ m)).sum := by
  have := Artin.trace_pow_eq (Matrix.toLin' M) m
  rwa [← toLin'_pow, trace_toLin'_eq, charpoly_toLin'] at this

theorem eq_of_exp {a b : ℝ} (h : exp ((1 * a : ℝ) * I) = exp ((1 * b : ℝ) * I)) (h' : exp ((√2 * a : ℝ) * I) = exp ((√2 * b : ℝ) * I)) : a = b := by
  obtain ⟨i, p⟩ := exp_eq_exp_iff_exists_int.1 h
  obtain ⟨j, q⟩ := exp_eq_exp_iff_exists_int.1 h'
  replace p : a = b + i * (2 * Real.pi) := by simpa using congrArg Complex.im p
  replace q : √2 * a = √2 * b + j * (2 * Real.pi) := by simpa using congrArg Complex.im q
  by_contra ne
  refine (irrational_sqrt_two.mul_intCast (m := i) fun z => ne (by simpa [z] using p)).ne_int j (mul_right_cancel₀ Real.two_pi_pos.ne' ?_)
  rw [p] at q
  linarith

variable [TopologicalSpace G] [TopologicalSpace H] (θ : G ≃ₜ* H) (ρ ρ' : H →ₜ* GL (Fin n) ℂ)

def dualAlong₂ : G →ₜ* GL (Fin n) ℂ := ⟨dual (ρ.toMonoidHom.comp θ.toMulEquiv.toMonoidHom), Units.continuous_iff.2
  ⟨(Units.continuous_coe_inv.comp (ρ.continuous.comp θ.continuous)).matrix_transpose.congr fun z => by
      refine .symm ((dual_val_eq _ z).trans ?_)
      rw [map_inv]
      rfl,
    (Units.continuous_val.comp (ρ.continuous.comp θ.continuous)).matrix_transpose.congr fun z => by
      refine .symm ((congrArg Units.val (map_inv (dual _) z).symm).trans ((dual_val_eq _ _).trans ?_))
      rw [inv_inv]
      rfl⟩⟩

theorem dualAlong_val₂ (z) : (dualAlong₂ θ ρ z).val = (ρ (θ z)⁻¹).valᵀ := (dual_val_eq _ z).trans (congrArg (fun u => (ρ u).valᵀ) (map_inv θ z))
theorem dualAlong_val_symm_inv (u) : (dualAlong₂ θ ρ (θ.symm u⁻¹)).val = (ρ u).valᵀ := by rw [dualAlong_val₂, θ.apply_symm_apply, inv_inv]
theorem dualAlong_symm_dualAlong : dualAlong₂ θ.symm (dualAlong₂ θ ρ) = ρ := ContinuousMonoidHom.ext fun u => Units.ext (by rw [dualAlong_val₂, ← map_inv θ.symm, dualAlong_val_symm_inv, transpose_transpose])

theorem isSemisimple_dual_of_isSemisimple (h : IsSemisimple ρ.toMonoidHom) : IsSemisimple (dualAlong₂ θ ρ).toMonoidHom :=
  Dict.isSemisimple_dual fun W st => (h W (θ.surjective.forall.2 st)).imp fun _ c => ⟨fun g => c.1 (θ g), c.2⟩
theorem isIrreducible_dual_of_isIrreducible (h : IsIrreducible ρ.toMonoidHom) : IsIrreducible (dualAlong₂ θ ρ).toMonoidHom :=
  irreducible_dual ⟨h.1, fun W st => h.2 W (θ.surjective.forall.2 st)⟩
theorem isSemisimple_dual_iff : IsSemisimple (dualAlong₂ θ ρ).toMonoidHom ↔ IsSemisimple ρ.toMonoidHom :=
  ⟨fun h => dualAlong_symm_dualAlong θ ρ ▸ isSemisimple_dual_of_isSemisimple θ.symm _ h, isSemisimple_dual_of_isSemisimple θ ρ⟩
theorem isIrreducible_dual_iff : IsIrreducible (dualAlong₂ θ ρ).toMonoidHom ↔ IsIrreducible ρ.toMonoidHom :=
  ⟨fun h => dualAlong_symm_dualAlong θ ρ ▸ isIrreducible_dual_of_isIrreducible θ.symm _ h, isIrreducible_dual_of_isIrreducible θ ρ⟩

theorem dualAlong_iso_iff {M : H → LocalLanglandsTheory.Mat n} : Iso (fun z => (dualAlong₂ θ ρ z).val) (fun z => (M (θ z)⁻¹)ᵀ) ↔ Iso (fun u => (ρ u).val) M :=
  ⟨fun i => ((iso_of_eq fun u => by rw [dualAlong_val_symm_inv, transpose_transpose]).trans (iso_transpose (i.comp fun u => θ.symm u⁻¹))).trans
      (iso_of_eq fun u => by rw [θ.apply_symm_apply, inv_inv, transpose_transpose]),
    fun i => (iso_of_eq (dualAlong_val₂ θ ρ)).trans (iso_transpose (i.comp fun z => (θ z)⁻¹))⟩
end

variable {D : Datum} {pos : D.Z → ℝ} {k : Fld} [NumberField k] {n : ℕ} {A : Isob k}

omit [NumberField k] in
theorem mat_coe (r : Rep D k n) (z : Grp D k) : mat r z = (r z).val := dite_eq_left z.2

omit [NumberField k] in
theorem iso_mat (r : Rep D k n) {M : D.Z → LocalLanglandsTheory.Mat n} (o : ∀ z ∉ (Gal k).comap D.gal, M z = 0) : Iso (mat r) M ↔ Iso (fun z => (r z).val) fun z : Grp D k => M z := by
  refine ⟨fun i => (iso_of_eq fun z => (mat_coe r z).symm).trans (i.comp fun z : Grp D k => z.1), fun ⟨X, Y, p, q, s⟩ => ⟨X, Y, p, q, fun z => ?_⟩⟩
  by_cases m : z ∈ (Gal k).comap D.gal
  · exact (congrArg (· * X) (mat_coe r ⟨z, m⟩)).trans (s ⟨z, m⟩)
  · rw [o z m, show mat r z = 0 from dite_eq_right m, Matrix.zero_mul, Matrix.mul_zero]

variable {H : Type} [Group H] [TopologicalSpace H] (θ : Grp D k ≃ₜ* H) (g : Given D pos)
include g

theorem sum {ρ : H →ₜ* GL (Fin n) ℂ} (s : IsSemisimple ρ.toMonoidHom) : ∃! A, IsParameter A (dualAlong₂ θ ρ) := by
  have b := (g.2.2.2.2 k).2 n
  obtain ⟨e, he⟩ := b.sums
  have s' := isSemisimple_dual_of_isSemisimple θ ρ s
  exact ⟨_, (he _ ⟨_, s'⟩).1 (e.apply_symm_apply _), fun A p => congrArg Subtype.val (e.eq_symm_apply.2 ((he ⟨A, b.rank _ _ p⟩ ⟨_, s'⟩).2 p))⟩

theorem representation (A : Isob k) : ∃ ρ : H →ₜ* GL (Fin (AutomorphicTensorProduct.rank A)) ℂ, ∀ ρ', IsParameter A (dualAlong₂ θ ρ') ↔ ∃ a, ∀ u, ρ' u = a * ρ u * a⁻¹ := by
  have b := (g.2.2.2.2 k).2 (AutomorphicTensorProduct.rank A)
  obtain ⟨e, he⟩ := b.sums
  obtain ⟨⟨r, s⟩, hr⟩ := Quot.exists_rep (e ⟨A, rfl⟩)
  obtain ⟨ρ, rfl⟩ : ∃ ρ, dualAlong₂ θ ρ = r := ⟨_, dualAlong_symm_dualAlong θ.symm r⟩
  refine ⟨ρ, fun ρ' => .trans ?_ ((conj_iff _ _).trans (dualAlong_iso_iff θ ρ').symm).symm⟩
  simp only [← dualAlong_val₂]
  have j (s' : IsSemisimple (dualAlong₂ θ ρ').toMonoidHom) := (he ⟨A, rfl⟩ ⟨_, s'⟩).symm.trans ((Eq.congr_left hr.symm).trans ((b.classes _ ⟨_, s'⟩).1.trans (conj_iff _ _)))
  exact ⟨fun p => (j p.semisimple).1 p, fun i => (j (semi_iso i s)).2 i⟩

theorem cuspidal {ρ : H →ₜ* GL (Fin n) ℂ} (p : IsParameter A (dualAlong₂ θ ρ)) : AutomorphicTensorProduct.rank A = n ∧ (A.card = 1 ↔ IsIrreducible ρ.toMonoidHom) ∧
    (AutomorphicTensorProduct.Unit A ↔ ∃ a : GL (Fin n) ℂ, ∀ u, (a * ρ u * a⁻¹).val ∈ unitaryGroup (Fin n) ℂ) := by
  have b := (g.2.2.2.2 k).2 n
  have j (ρ₀ : H →ₜ* U n) : Iso (mat (dualAlong₂ θ ρ)) (Param.mat (CoverRepresentations.dualAlong θ ρ₀)) ↔ Iso (fun u => (ρ u).val) fun u => (ρ₀ u).val := by
    rw [iso_mat _ (Param.on_mat _).off]
    simp only [Param.mat_coe, CoverRepresentations.dualAlong_val]
    exact dualAlong_iso_iff θ ρ (M := fun u => (ρ₀ u).val)
  refine ⟨b.rank _ _ p, Multiset.card_eq_one.trans (.trans (exists_congr fun π => ⟨fun e => e ▸ p, (sum θ g ((isSemisimple_dual_iff θ ρ).1 p.semisimple)).unique p⟩)
    ((b.cuspidal _).symm.trans (isIrreducible_dual_iff θ ρ))), ((b.unitary _ _).2 p).trans ⟨fun ⟨r, i⟩ => ?_, fun ⟨a, m⟩ => ?_⟩⟩
  · obtain ⟨ρ₀, rfl⟩ := CoverRepresentations.exists_dual_eq₂ θ r
    obtain ⟨X, Y, s, t, c⟩ := (j ρ₀).1 i
    refine ⟨⟨Y, X, t, s⟩, fun u => ?_⟩
    show Y * (ρ u).val * X ∈ _
    rw [mul_assoc, c, ← mul_assoc, t, one_mul]
    exact (ρ₀ u).2
  · refine ⟨_, (j ⟨⟨⟨fun u => ⟨_, m u⟩, Subtype.ext (by simp)⟩, fun u u' => Subtype.ext (by simp [mul_assoc])⟩,
      (Cover.continuous_conj ρ.continuous a).subtype_mk _⟩).2 ?_⟩
    exact iso_symm ((conj_iff ρ _).1 ⟨a, fun _ => rfl⟩)

variable {F : Type} [Field F] [NumberField F] (σ : k ≃+* F) {Fr : RamanujanSelberg.Pl F → H → Prop}
  (un : ∀ n A (ρ : H →ₜ* U n), Param.IsParameter A (CoverRepresentations.dualAlong θ ρ) → ∀ᶠ v in cofinite, ∀ u, Fr v u → (ρ u).val.charpoly.roots = satI A (AutomorphicRepresentationsGL.plE σ v))
include un

theorem powers {χ} (c : IsCharacter D pos k χ) (A : Isob k) :
    ∀ᶠ v in cofinite, ∀ u, Fr v u → ∀ m : ℕ, χ A (θ.symm (u ^ m)⁻¹ : Grp D k) = ((satI A (AutomorphicRepresentationsGL.plE σ v)).map (· ^ m)).sum := by
  have O := globalCorrespondence.2.2 D g.2.2.1 k
  have B := Pairs.base g.2.2.1
  have P := g.2.2.2.1
  have unit (A : Isob k) (h : AutomorphicTensorProduct.Unit A) : ∀ᶠ v in cofinite, ∀ u, Fr v u → ∀ m : ℕ, χ A (θ.symm (u ^ m)⁻¹ : Grp D k) = ((satI A (AutomorphicRepresentationsGL.plE σ v)).map (· ^ m)).sum := by
    obtain ⟨ρ, t⟩ := CoverRepresentations.representation θ O h rfl
    have q := (t ρ).2 ⟨1, fun _ => by simp⟩
    filter_upwards [un _ A ρ q] with v e u f m
    rw [c.unitary _ A _ q, Param.mat_coe, CoverRepresentations.dualAlong_val, θ.apply_symm_apply, inv_inv, trace_transpose, ← e u f, ← power_sum, map_pow]
    rfl
  have norm (t : ℝ) : ∀ᶠ v in cofinite, ∀ u, Fr v u → exp ((t * pos (θ.symm u⁻¹ : Grp D k) : ℝ) * I) = exp ((t * -Real.log (RamanujanSelberg.q (AutomorphicRepresentationsGL.plE σ v)) : ℝ) * I) := by
    have i : D.IsRep (inc k) fun z => exp ((t * pos z : ℝ) * I) • (1 : LocalLanglandsTheory.Mat 1) :=
      ⟨by simp [pos_one P.add], fun a b _ _ => by rw [P.add, mul_add, ofReal_add, add_mul, exp_add, smul_mul_smul_comm, mul_one],
        fun a _ => by rw [conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm, mul_one, star_def, conj_mul', norm_exp_ofReal_mul_I]; simp,
        (continuous_scalar P.cont t).continuousOn⟩
    obtain ⟨Y, a⟩ := (B.lawsA k).aut _ _ i
    obtain ⟨r, e⟩ := Param.exists_rep B i
    have q := ((O.bijection 1).characters Y r).2.2 (Param.attached_of_trace_eq B a (Param.isRep_mat r B) fun z h => congrArg _ (e z h))
    filter_upwards [unit Y a.1, (CoverRepresentations.ae σ).2 a.2.2] with v x x' u f
    obtain ⟨p, y, s, w⟩ := B.weil.ex k (inc k) (AutomorphicRepresentationsGL.plE σ v) (-(1 : ℕ))
    have := (x u f 1).trans (x' p y s 1 1 w).symm
    beta_reduce at this
    rw [c.unitary _ Y _ q, e _ ((Transfer.Global.mem B _).2 (Subtype.prop _)), pow_one, P.frobenius k _ p y s 1 _ w] at this
    simpa using this
  have pw (u : H) (m : ℕ) : pos (θ.symm (u ^ m)⁻¹ : Grp D k) = m * pos (θ.symm u⁻¹ : Grp D k) := by
    induction m with
    | zero => simp [pos_one P.add]
    | succ m ih =>
      rw [pow_succ', _root_.mul_inv_rev, map_mul, Subgroup.coe_mul, P.add, ih]
      push_cast
      ring
  induction A using Multiset.induction_on with
  | empty => exact .of_forall fun v u _ m => by rw [map_zero]; rfl
  | cons π A ih =>
    obtain ⟨π₀, x, h, e⟩ := ReciprocityAllWeights.GaloisAwayFromEll.exists_unitary π.2 π.f
    have e' : ({π} : Isob k) = ({cf π₀ π.2} : Isob k).map (normTwist x) := congrArg (fun a => ({cf a π.2} : Isob k)) e
    filter_upwards [ih, unit _ (Pairs.unit (π := cf π₀ π.2) h), norm 1, norm √2, (CoverRepresentations.ae σ).2 (LocalLanglandsTheory.Dict.sph_ae compatibilityPrerequisites_holds.inn.glob {cf π₀ π.2}),
      (CoverRepresentations.ae σ).2 (LocalLanglandsTheory.Dict.sph_ae compatibilityPrerequisites_holds.inn.glob {π})] with v a b n₁ n₂ s s' u f m
    have t := AutomorphicTensorProduct.sat_twAbs (π := π₀) compatibilityPrerequisites_holds.inn π.2 (x : ℂ) (s _ (Multiset.mem_singleton_self _)) (e ▸ s' π (Multiset.mem_singleton_self _))
    have z : (SymplecticTransfer.qv (AutomorphicRepresentationsGL.plE σ v) : ℂ) ^ (-(x : ℂ)) = exp (x * -Real.log (RamanujanSelberg.q (AutomorphicRepresentationsGL.plE σ v)) : ℝ) := by
      rw [← ofReal_neg, ← ofReal_cpow (SymplecticTransfer.residueCard_pos₃ _).le, ← ofReal_exp, Real.rpow_def_of_pos (SymplecticTransfer.residueCard_pos₃ _), mul_neg, mul_neg, mul_comm x]
      rfl
    rw [← e, z] at t
    have b' : χ {cf π₀ π.2} _ = ((AutomorphicTensorProduct.sat (π₀.loc (AutomorphicRepresentationsGL.plE σ v))).map (· ^ m)).sum :=
      (b u f m).trans (congrArg (fun a : Multiset ℂ => (a.map (· ^ m)).sum) (Multiset.singleton_bind _ _))
    rw [satI, Multiset.cons_bind, Multiset.map_add, Multiset.sum_add, t, ← Multiset.singleton_add, map_add, Pi.add_apply, a u f m, e', c.twist, b', pw,
      eq_of_exp (n₁ u f) (n₂ u f), Multiset.map_map, ← Multiset.sum_map_mul_left]
    refine congrArg₂ (· + ·) (congrArg _ (Multiset.map_congr rfl fun w _ => ?_)) rfl
    rw [Function.comp_apply, mul_pow, ← exp_nat_mul, mul_left_comm, ofReal_mul (m : ℝ), ofReal_natCast]

theorem eigenvalues (fr : ∀ᶠ v in cofinite, ∃ u, Fr v u) (ρ : H →ₜ* GL (Fin n) ℂ) : IsParameter A (dualAlong₂ θ ρ) ↔
    IsSemisimple ρ.toMonoidHom ∧ ∀ᶠ v in cofinite, ∀ u, Fr v u → (ρ u).val.charpoly.roots = satI A (AutomorphicRepresentationsGL.plE σ v) := by
  obtain ⟨χ, c⟩ := (g.2.2.2.2 k).1
  have eig (A) (p : IsParameter A (dualAlong₂ θ ρ)) : ∀ᶠ v in cofinite, ∀ u, Fr v u → (ρ u).val.charpoly.roots = satI A (AutomorphicRepresentationsGL.plE σ v) :=
    (powers θ g σ un c A).mono fun v x u f => .symm (Artin.roots_unique _ _ _ fun m => by
      rw [← x u f m, ((c.iff _ _ _).1 p).2, mat_coe, dualAlong_val_symm_inv, trace_transpose, map_pow, Units.val_pow_eq_pow_val])
  refine ⟨fun p => ⟨(isSemisimple_dual_iff θ ρ).1 p.semisimple, eig A p⟩, fun ⟨s, x⟩ => ?_⟩
  obtain ⟨A', p, -⟩ := sum θ g s
  refine AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds compatibilityPrerequisites_holds.inn k A' A ((CoverRepresentations.ae σ (p := fun v => satI A' v = satI A v)).1 ?_) ▸ p
  filter_upwards [fr, x, eig A' p] with v ⟨u, f⟩ a b
  exact (b u f).symm.trans (a u f)

end MainClauses.ArithmeticGeometry.AllSums.Cover
