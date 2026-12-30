import Gln.Results.AllFields.WeilDeligneOperations.StableSubspaces
import Gln.Results.AllFields.WeilDeligneOperations.AwayFromEll
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.InducedRepresentation
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix
open scoped Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
open AutomorphicRepresentationsGL WeilDeligneTheory LocalLanglandsTheory MainClauses.ArithmeticGeometry.FunctorialOperations MainClauses.ArithmeticGeometry.FunctorialOperations.Local
open CharactersWithLocalConditions (Fld IsFrob)

variable {k F : Fld} [NumberField k] [NumberField F] {i : Qb ≃ₐ[F] AlgebraicClosure F} {c : Qb ≃ₐ[k] AlgebraicClosure k} {ℓ n m : ℕ} [Fact ℓ.Prime]
  {σ : PadicAlgCl ℓ ≃+* ℂ} {ρ : Rep F ℓ n} {τ : Rep k ℓ m} {h : k ≤ F} {res : Gal(AlgebraicClosure F/F) →* Gal(AlgebraicClosure k/k)} {v : AutomorphicTensorProduct.Pl k}

theorem exists_ne (away : (ℓ : 𝓞 k) ∉ v.asIdeal) {t : GQ → PadicAlgCl ℓ} (b : IsTameInertiaHom k (ptV k v).P t) (N : Fld) (fd : FiniteDimensional ℚ N) :
    ∃ s ∈ LocalInertiaGroup k (ptV k v).P, s ∈ CharactersWithLocalConditions.Gal N ∧ σ (t s) ≠ 0 := by
  have := (ptV k v).max
  obtain ⟨κ, u⟩ := exists_kummer_character₃ (not_mem away)
  obtain ⟨d, ne, e⟩ := u.prop (not_mem away) b
  obtain ⟨M, fd', -, a, a'⟩ := exists_normal_gal_le_gal (N₁ := k) inferInstance fd
  obtain ⟨s, mem, ne'⟩ := u.ne M fd'
  exact ⟨s, ⟨mem.1, a mem.2⟩, a' mem.2, by rw [e s ⟨mem.1, a mem.2⟩]; exact (map_ne_zero σ).2 (mul_ne_zero ne (iQ_ne_zero ne'))⟩

omit [NumberField k] [NumberField F] in
theorem exists_mover (r : IsRestriction h res) : ∃ t : Gal(Qb/k), ∀ (a : Gal(Qb/F)) (b : Gal(Qb/k)), b.restrictScalars ℚ = a.restrictScalars ℚ →
    res (i.autCongr a) = c.autCongr (t⁻¹ * b * t) := by
  obtain ⟨J, base, comm⟩ := r
  obtain ⟨t, ht⟩ : ∃ t : Gal(Qb/k), ∀ z, i (t z) = J (c z) :=
    ⟨.ofRingEquiv (f := c.toRingEquiv.trans (J.trans i.symm.toRingEquiv)) fun a => i.symm_apply_eq.2
      ((congrArg J (c.commutes a)).trans ((base a).trans (i.commutes _).symm)), fun z => i.apply_symm_apply _⟩
  refine ⟨t, fun a b hb => AlgEquiv.ext fun z => J.injective ?_⟩
  obtain ⟨z, rfl⟩ := c.surjective z
  rw [comm, ← ht]
  change i (a.restrictScalars ℚ (i.symm (i (t z)))) = J (c (t.symm (b.restrictScalars ℚ (t (c.symm (c z))))))
  rw [← ht, AlgEquiv.apply_symm_apply, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply, hb]

variable (h v) in
theorem double_coset {d : GQ} (mem : d ∈ CharactersWithLocalConditions.Gal k) : ∃ w, PlaceLiesOver₆ h v w ∧ ∃ g : (ptV k v).W, mv (ptV k v) (ptV F w) * (g : GQ)⁻¹ * d ∈ CharactersWithLocalConditions.Gal F := by
  obtain ⟨w, u, mu, e⟩ := AutomorphicRepresentationsGL.CM.exists_pt F (WeilDeligneTheory.max_smul d⁻¹ (ptV k v).max)
  have o : PlaceLiesOver₆ h (AutomorphicTensorProduct.und h w) w := (BaseChangeAndInduction.placeUnder_eq_iff_comap₂.1 rfl).symm
  have O := AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver o
  have gal := mul_mem mem (mul_mem (k.fixingSubgroup_le h mu) O.mem)
  have fix : (ptV k v).P = (d * (u * mv (ptV k (AutomorphicTensorProduct.und h w)) (ptV F w))) • (ptV k (AutomorphicTensorProduct.und h w)).P := by rw [mul_smul, mul_smul, ← O.eq, ← e, smul_inv_smul]
  obtain rfl := AutomorphicRepresentationsGL.CM.pt_inj gal fix
  obtain ⟨N, fd, normal, le, -⟩ := exists_normal_gal_le_gal (N₁ := F) (N₂ := F) inferInstance inferInstance
  obtain ⟨g, mg, near⟩ := weil.dense (ptV k (AutomorphicTensorProduct.und h w)) N fd _ ⟨fix.symm, gal⟩
  refine ⟨w, o, ⟨g, mg⟩, ?_⟩
  have := mul_mem (le (normal.conj_mem _ near (mv (ptV k (AutomorphicTensorProduct.und h w)) (ptV F w)))) (inv_mem mu)
  rwa [show ∀ s : GQ, s * (g⁻¹ * (d * (u * s))) * s⁻¹ * u⁻¹ = s * g⁻¹ * d from fun s => by group] at this

theorem induced_away (away : (ℓ : 𝓞 k) ∉ v.asIdeal) (r : IsRestriction h res) (ind : IsInduced res ρ τ) {U} {V : ∀ w, ComplexWeilDeligne (ptV F w) n}
    (hV : ∀ w, IsComplexWeilDeligneOf i σ ρ w (V w)) (hU : IsComplexWeilDeligneOf c σ τ v U) : ∃ j : AutomorphicTensorProduct.Pl F → Matrix (Fin m) (Fin n) ℂ,
      (∀ w, PlaceLiesOver₆ h v w → ∃ T : ComplexWeilDeligne (ptV F w) m, IsWeilDeligneRestriction (mv (ptV k v) (ptV F w)) U T ∧ T.N * j w = j w * (V w).N ∧ ∀ g, T.ρ g * j w = j w * (V w).ρ g) ∧
      ⨆ (w) (_ : PlaceLiesOver₆ h v w) (g), LinearMap.range (U.ρ g * j w).mulVecLin = ⊤ := by
  obtain ⟨Φ, t, a, b, u⟩ := (isComplexWeilDeligneOf_iff away).1 hU
  obtain ⟨ι, eqv, span⟩ := exists_unit (System.Induce.injective r.choose_spec.2) ind
  obtain ⟨θ, move⟩ := exists_mover (i := i) (c := c) r
  let τ' := (GeneralLinearGroup.map σ.toRingHom).comp (τ.comp c.autCongr.toMonoidHom)
  let ρ' := (GeneralLinearGroup.map σ.toRingHom).comp (ρ.comp i.autCongr.toMonoidHom)
  have mul (p q) (X : Matrix (Fin m) (Fin n) ℂ) : (τ' p).val * ((τ' q).val * X) = (τ' (p * q)).val * X := by rw [map_mul, Units.val_mul, Matrix.mul_assoc]
  have key (p : Gal(Qb/F)) (q : Gal(Qb/k)) (e : q.restrictScalars ℚ = p.restrictScalars ℚ) (z) :
      (τ' (z * (q * θ))).val * ι.map σ.toRingHom = (τ' (z * θ)).val * ι.map σ.toRingHom * (ρ' p).val := by
    have := congrArg (Matrix.map · σ.toRingHom) (eqv (i.autCongr p))
    rw [move p q e] at this
    replace this : (τ' (θ⁻¹ * q * θ)).val * ι.map σ.toRingHom = ι.map σ.toRingHom * (ρ' p).val := Matrix.map_mul.symm.trans (this.trans Matrix.map_mul)
    rw [Matrix.mul_assoc, ← this, mul, show z * θ * (θ⁻¹ * q * θ) = z * (q * θ) by group]
  have each (w) : ∃ j : Matrix (Fin m) (Fin n) ℂ, PlaceLiesOver₆ h v w →
      (∃ T : ComplexWeilDeligne (ptV F w) m, IsWeilDeligneRestriction (mv (ptV k v) (ptV F w)) U T ∧ T.N * j = j * (V w).N ∧ ∀ g, T.ρ g * j = j * (V w).ρ g) ∧
      ∃ (s : Gal(Qb/k)) (z : ℂ) (X : LocalLanglandsTheory.Mat n), s.restrictScalars ℚ = mv (ptV k v) (ptV F w) ∧
        (τ' (s⁻¹ * θ)).val * ι.map σ.toRingHom = NormedSpace.exp (z • U.N) * (j * X) := by
    by_cases o : PlaceLiesOver₆ h v w
    swap
    · exact ⟨0, fun k => absurd k o⟩
    have away' : (ℓ : 𝓞 F) ∉ w.asIdeal := fun k => away (Eq.le o (Ideal.mem_comap.2 (by rwa [map_natCast])))
    have ov := AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver o
    obtain ⟨s, hs⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_restrict (F := k) ov.mem
    obtain ⟨T, tT, -⟩ := st_wd.restriction _ _ _ _ U ov
    obtain ⟨Φ', -, a', -⟩ := (isComplexWeilDeligneOf_iff away').1 (hV w)
    have b' := isT_restrict ov b
    choose κ e e' using tT.1
    let L := (onWeil c σ τ v).comp (MonoidHom.mk' κ fun p q => Subtype.ext (by rw [Subgroup.coe_mul, e, e, e, Subgroup.coe_mul]; group))
    obtain ⟨z, p⟩ := exists_with (x := ptV F w) (L := L) (V := T) (t := fun g => σ (t ((mv (ptV k v) (ptV F w))⁻¹ * g * mv (ptV k v) (ptV F w)))) a'
      (fun g mem => by
        rw [e', tT.2, ← e]
        exact u.inertia (κ g) (e g ▸ ov.memI.1 (ov.leI mem)))
      fun g => by
        rw [e', tT.2]
        exact u.each a (κ g)
    obtain ⟨V₁, ⟨X, xN, xρ⟩, q⟩ := exists_same away' (hV w) a' b'
    obtain ⟨⟨-, pN⟩, pρ⟩ := q.pair (x := ptV F w) a' (exists_ne away' b') p (e := 1) (P := (τ' (s⁻¹ * θ)).val * ι.map σ.toRingHom) fun g => ⟨one_mul _, by
      have := key ((exists_lift w).choose g) (s * (exists_lift v).choose (κ g) * s⁻¹) (by
        change s.restrictScalars ℚ * ((exists_lift v).choose (κ g)).restrictScalars ℚ * (s.restrictScalars ℚ)⁻¹ = _
        rw [(exists_lift v).choose_spec, (exists_lift w).choose_spec, e, hs]
        group) s⁻¹
      rw [mul_one, Matrix.mul_one]
      refine this.symm.trans (.trans ?_ (mul ((exists_lift v).choose (κ g)) _ _).symm)
      exact congrArg (fun z => (τ' z).val * _) (by group)⟩
    generalize hP : (τ' (s⁻¹ * θ)).val * ι.map σ.toRingHom = P at pN pρ
    have push {A : LocalLanglandsTheory.Mat m} {B B' : LocalLanglandsTheory.Mat n} (p : P * (B * 1) = (expUnit T.N z).val * A * (expUnit T.N z)⁻¹.val * (P * (1 : LocalLanglandsTheory.Mat n))) (q : X.val * B = B' * X.val) :
        A * ((expUnit T.N z)⁻¹.val * P * X⁻¹.val) = (expUnit T.N z)⁻¹.val * P * X⁻¹.val * B' := by
      rw [mul_one, Matrix.mul_one] at p
      rw [Matrix.mul_assoc _ _ B', (SemiconjBy.units_inv_symm_left q).eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc _ B, Matrix.mul_assoc _ P B, p,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_assoc _ A, Units.inv_mul_cancel_left]
    refine ⟨(expUnit T.N z)⁻¹.val * P * X⁻¹.val, fun _ => ⟨⟨T, tT, push pN xN, fun g => push (pρ g).2 (xρ g)⟩, s, z, X.val, hs, hP.trans ?_⟩⟩
    rw [← tT.2, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, ← Matrix.mul_assoc]
    exact (Matrix.one_mul P).symm.trans (congrArg (· * P) (expUnit T.N z).mul_inv.symm)
  choose j hj using each
  refine ⟨j, fun w o => (hj w o).1, ?_⟩
  generalize hS : (⨆ (w) (_ : PlaceLiesOver₆ h v w) (g), LinearMap.range (U.ρ g * j w).mulVecLin) = S
  have into (w) (o : PlaceLiesOver₆ h v w) (g y) : U.ρ g *ᵥ j w *ᵥ y ∈ S := hS ▸
    Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem o (Submodule.mem_iSup_of_mem g ⟨y, (mulVec_mulVec y _ _).symm⟩))
  let A : Subalgebra ℂ (LocalLanglandsTheory.Mat m) :=
    { carrier := {M | ∀ y ∈ S, M *ᵥ y ∈ S}
      mul_mem' := fun p q y k => by rw [← mulVec_mulVec]; exact p _ (q y k)
      add_mem' := fun p q y k => by rw [add_mulVec]; exact add_mem (p y k) (q y k)
      algebraMap_mem' := fun z y k => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact S.smul_mem z k }
  have test (M : LocalLanglandsTheory.Mat m) (p : ∀ w, PlaceLiesOver₆ h v w → ∀ g y, M *ᵥ U.ρ g *ᵥ j w *ᵥ y ∈ S) : M ∈ A := by
    have : S ≤ S.comap M.mulVecLin := hS.ge.trans (iSup₂_le fun w o => iSup_le fun g => by
      rintro _ ⟨y, rfl⟩
      rw [Submodule.mem_comap, mulVecLin_apply, mulVecLin_apply, ← mulVec_mulVec]
      exact p w o g y)
    exact fun y k => this k
  have mρ (g') : U.ρ g' ∈ A := test _ fun w o g y => by
    rw [mulVec_mulVec, ← map_mul]
    exact into w o _ y
  have mN : U.N ∈ A := test _ fun w o g y => by
    obtain ⟨T, tT, e, -⟩ := (hj w o).1
    have := into w o g ((V w).N *ᵥ y)
    rw [mulVec_mulVec y, ← e, tT.2, ← mulVec_mulVec, mulVec_mulVec (j w *ᵥ y), U.rel, smul_mulVec, ← mulVec_mulVec] at this
    exact (S.smul_mem_iff (P.nu_ne ℂ (ptV k v) _)).1 this
  refine eq_top_iff.2 fun y _ => ?_
  rw [pi_eq_sum_univ' y]
  refine sum_mem fun p _ => S.smul_mem _ ?_
  obtain ⟨d, q, e⟩ := span p
  obtain ⟨d, rfl⟩ : ∃ d', c.autCongr (d' * θ) = d := ⟨c.autCongr.symm d * θ⁻¹, by rw [inv_mul_cancel_right, MulEquiv.apply_symm_apply]⟩
  obtain ⟨w, o, g, gal⟩ := double_coset h v (ReciprocityAllWeights.LocalGlobalCompatibility.restrict_mem d)
  obtain ⟨s, z, X, hs, eq⟩ := (hj w o).2
  obtain ⟨f, hf⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_restrict (F := F) gal
  have one := key f (s * ((exists_lift v).choose g)⁻¹ * d) (by
    change s.restrictScalars ℚ * (((exists_lift v).choose g).restrictScalars ℚ)⁻¹ * d.restrictScalars ℚ = _
    rw [(exists_lift v).choose_spec, hs, hf]) ((exists_lift v).choose g * s⁻¹)
  obtain ⟨z', two⟩ := u.each a g
  rw [show (exists_lift v).choose g * s⁻¹ * (s * ((exists_lift v).choose g)⁻¹ * d * θ) = d * θ by group, mul_assoc, ← mul _ (s⁻¹ * θ), eq,
    show (τ' ((exists_lift v).choose g)).val = _ from two] at one
  have col : Pi.single p 1 = ((τ' (d * θ)).val * ι.map σ.toRingHom) *ᵥ Pi.single q 1 := funext fun l => by
    rw [mulVec_single_one]
    refine .trans ?_ ((congrArg σ.toRingHom (e l)).symm.trans (congrFun₂ (Matrix.map_mul (f := σ.toRingHom)) l q))
    rw [one_apply, Pi.single_apply, apply_ite σ.toRingHom, map_one, map_zero]
  rw [col, one]
  simp only [← mulVec_mulVec]
  refine mρ g _ (exp_mem A U.nil mN _ _ (exp_mem A U.nil mN _ _ ?_))
  simpa only [map_one, one_mulVec] using into w o 1 _

end MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
