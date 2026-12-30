import Gln.Motives.AbelianVarieties.Shtukas.Abelian.TateModules.Endomorphisms

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Abelian.TateModuleRepresentations
open Filter Module Weights.Field Weights.Rep Representation TensorProduct Function
open Weights.Statement hiding AbsoluteGaloisGroupOfRationals TheoremB MostPrimesBoundEveryPrime
open ShtukaTheory.Statement (RationalSystem)
open scoped Quaternion

local notation "Ω" => PadicAlgCl 2

variable [Chebotarev] {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]

def ofNewform (C : ∀ (q) [Fact q.Prime], CuspFormTheorem q) (f : Newform K M) : Compatible K M where
  Q := f.Q
  ρ := f.ρ
  system := f.system
  irreducible q _ := (f.cuspidal (Classical.arbitrary _)).elim fun Λ h => (C q K M 2 1 _ _ _ Λ two_pos (f.system q) h).2.1
  pure := eventually_all.2 fun e => (f.cuspidal e).elim fun Λ h => (C 2 K M 2 1 _ _ e Λ two_pos (f.system 2) h).1

theorem newformOccurs (C : ∀ (q) [Fact q.Prime], CuspFormTheorem q) (H : NumberFieldAbelianVarietyTheorems) (B : TheoremB 2) : NewformOccurs := by
  intro K M _ _ _ _ f
  obtain ⟨n, hn, X, h⟩ := (ofNewform C f).exists_has H B
  exact ⟨n, X.A, Nat.pos_of_ne_zero hn, fun q _ => h.hasModule q⟩

theorem newformQuaternion (C : ∀ (q) [Fact q.Prime], CuspFormTheorem q) (H : NumberFieldAbelianVarietyTheorems) (B : TheoremB 2) :
    NewformQuaternion := by
  intro K M _ _ _ _ f gen
  have d : (ofNewform C f).Distinct := fun ι κ e => RingHom.ext fun x =>
    (gen (ι.eqLocusField κ) <| ((ofNewform C f).character_frob 2).mono fun v h => by
      obtain ⟨σ, hσ⟩ := exists_isFrobeniusAt v
      have := (h ι σ hσ).symm.trans ((congrFun e σ).trans (h κ σ hσ))
      rwa [map_neg, map_neg, neg_inj] at this).ge (x := x) trivial
  obtain ⟨X, ⟨F⟩⟩ := d.exists_frame H B
  obtain ⟨i, hi, tr, a, ha, ii⟩ := F.isForm.exists_first
  obtain ⟨j, hj, ji, b, hb, jj⟩ := F.isForm.exists_second hi tr ha ii
  exact ⟨a, b, X.A, ha, hb, by rw [X.dim, F.has.dim], F.hasQuaternion hi hj ii jj ji, fun q _ => F.has.hasModule q⟩

section
open Polynomial

def poly (S : RationalSystem K) (v : Place K) : ℚ[X] := X ^ 2 - C (S.a v : ℚ) * X + C (ResidueFieldSize v : ℚ)

theorem isSystem (S : RationalSystem K) (q : ℕ) [hq : Fact q.Prime] : IsSystem (poly S) fun _ => S.ρ q where
  galois _ := ⟨S.continuous q, (S.bad.eventually_cofinite_notMem.and (eventually_notMem q)).mono fun v h =>
    S.unramified q v h.1 h.2⟩
  charpoly ι := (S.bad.eventually_cofinite_notMem.and (eventually_notMem q)).mono fun v h σ hσ => by
    rw [← LinearMap.charpoly_toMatrix _ (Pi.basisFun _ _), Matrix.charpoly_fin_two, ← LinearMap.trace_eq_matrix_trace,
      LinearMap.det_toMatrix, S.trace q v h.1 h.2 σ hσ, S.det, χ_frobeniusAt (mt (natCast_mem_iff hq.out v).2 h.2) hσ]
    simp [poly]
  small := by
    obtain ⟨c, h⟩ := S.bound
    refine ⟨c + 1, S.bad.eventually_cofinite_notMem.mono fun v hv i => ?_⟩
    have one : (1 : ℤ) ≤ ResidueFieldSize v := by have := two_le_norm_place v; omega
    obtain ⟨t, e, le⟩ : ∃ t : ℤ, (poly S v).coeff i = t ∧ |t| ≤ ResidueFieldSize v ^ (c + 1) := by
      rcases i with _ | _ | _ | i
      · exact ⟨ResidueFieldSize v, by simp [poly], by simpa using le_self_pow₀ one c.succ_ne_zero⟩
      · exact ⟨-S.a v, by simp [poly], by simpa using (h v hv).trans (pow_le_pow_right₀ one c.le_succ)⟩
      · exact ⟨1, by simp [poly, -map_intCast], by simpa using one_le_pow₀ one⟩
      · exact ⟨0, by simp [poly, -map_intCast], by simp⟩
    rw [e]
    exact ⟨isIntegral_algebraMap (x := t), fun e => by rw [map_intCast, Complex.norm_intCast]; exact_mod_cast le⟩

def ofRational (P : Weights.Purity.SystemPurity 2) (S : RationalSystem K) : Compatible K ℚ where
  Q := poly S
  ρ q _ _ := S.ρ q
  system := isSystem S
  irreducible q _ _ := S.irreducible q
  pure := by
    have := S.irreducible 2
    obtain ⟨w, h⟩ := P K ℚ 2 _ _ (isSystem S 2) (algebraMap _ _) ⊥ ⊤ bot_covBy_top
    filter_upwards [h, (isSystem S 2).charpoly (algebraMap _ _)] with v h char e α hα
    obtain ⟨σ, hσ⟩ := exists_isFrobeniusAt v
    have ne : poly S v ≠ 0 := fun z => by simp [rootsIn, z] at hα
    have key (α : ℂ) (r : aeval α (poly S v) = 0) : ‖α‖ = (ResidueFieldSize v : ℝ) ^ (w / 2 : ℝ) := by
      have int : IsIntegral ℚ α := IsAlgebraic.isIntegral ⟨_, ne, r⟩
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero Ω (minpoly ℚ α) (minpoly.degree_pos int).ne'
      have : z ∈ eigs (S.ρ 2 σ) := by
        rw [eigs, char σ hσ]
        exact mem_aroots.2 ⟨ne, aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd _ _ r) hz⟩
      obtain ⟨x, n, eq⟩ := AutomorphicGLn.Factors.mem_eigs.1 this
      exact (h σ hσ z ⟨x, trivial, n, sub_eq_zero.2 eq⟩).2 α
        (aeval_eq_zero_of_dvd_aeval_eq_zero 
          (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible int) hz (minpoly.monic int)).dvd (minpoly.aeval _ _))
    have r : α ^ 2 - S.a v * α + ResidueFieldSize v = 0 := by simpa [poly] using isRoot_of_mem_roots hα
    have eq := (key (S.a v - α) (by simp [poly]; linear_combination r)).trans (key α (by simpa [poly] using r)).symm
    have := congrArg (‖·‖) (show (ResidueFieldSize v : ℂ) = α * (S.a v - α) by linear_combination r)
    simp only [norm_mul, eq, Complex.norm_natCast] at this
    rw [← Real.sqrt_eq_rpow, this, Real.sqrt_mul_self (norm_nonneg _)]

end

theorem not_standard {k G I : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [Unique I]
    {ρ : Representation k G (Fin 2 → k)} (irr : ρ.IsIrreducible) (Ψ : LinearMap.BilinForm k (I × Fin 2 → Fin 2 → k))
    (alt : ∀ x y, Ψ x y = -Ψ y x)
    (inv : ∀ g x y, Ψ (fun i => ρ g (x i)) (fun i => ρ g (y i)) = LinearMap.det (ρ g) * Ψ x y)
    (std : ∀ u : Matrix (Fin 2) (Fin 2) k, ∃ c : k, ∀ x y,
      Ψ (fun i => ∑ b, u i.2 b • x (i.1, b)) y + Ψ x (fun i => ∑ b, u i.2 b • y (i.1, b)) = c * Ψ x y) (x y) : Ψ x y = 0 := by
  let j (a : Fin 2) : (Fin 2 → k) →ₗ[k] I × Fin 2 → Fin 2 → k := .pi fun i => if i.2 = a then .id else 0
  have hj (a w i) : j a w i = if i.2 = a then w else 0 := by by_cases h : i.2 = a <;> simp [j, h]
  clear_value j
  have zero (v w) : ∀ a b, Ψ (j a v) (j b w) = 0 := by
    have symm : Ψ (j 1 v) (j 0 w) = Ψ (j 0 v) (j 1 w) := (alt _ _).trans <| .symm <|
      antisymm irr (Ψ.compl₁₂ (j 0) (j 1)) (fun g x y => by
        have e (a x) : j a (ρ g x) = fun i => ρ g (j a x i) := funext fun i => by
          by_cases h : i.2 = a <;> simp [hj, h]
        simp only [LinearMap.compl₁₂_apply, e, inv]) v w
    have key (u : Matrix (Fin 2) (Fin 2) k) : ∃ c : k, ∀ a b, Ψ (u 0 a • j 0 v + u 1 a • j 1 v) (j b w) +
        Ψ (j a v) (u 0 b • j 0 w + u 1 b • j 1 w) = c * Ψ (j a v) (j b w) := (std u).imp fun c h a b => by
      have e (a v) : u 0 a • j 0 v + u 1 a • j 1 v = fun i => ∑ b, u i.2 b • j a v (i.1, b) :=
        funext fun ⟨i, b⟩ => by fin_cases b <;> simp [hj]
      rw [e, e, h]
    obtain ⟨c, h⟩ := key !![0, 1; 0, 0]
    obtain ⟨d, h'⟩ := key !![0, 0; 1, 0]
    simp [Fin.forall_fin_two, symm] at h h' ⊢
    have : (2 : k) ≠ 0 := two_ne_zero
    grind
  have dec (x : I × Fin 2 → Fin 2 → k) : x = j 0 (x (default, 0)) + j 1 (x (default, 1)) :=
    funext fun ⟨i, b⟩ => by rw [Unique.eq_default i]; fin_cases b <;> simp [hj]
  rw [dec x, dec y]
  simp [zero]

local instance instUniqueRingHomRatPadicAlgCl (q : ℕ) [Fact q.Prime] : Unique (ℚ →+* PadicAlgCl q) := ⟨⟨Rat.castHom _⟩, fun _ => Subsingleton.elim _ _⟩

variable {S : Compatible K ℚ} {X : Model K}

theorem Frame.exists_positive (F : Frame S X 2) (det : ∀ σ, LinearMap.det (S.ρ 2 default σ) = algebraMap _ _ (χ 2 σ)) :
    ∃ f ∈ (X.S 2).algebra, LinearMap.trace _ _ f = 0 ∧ ∃ t : ℚ, 0 < t ∧ LinearMap.trace _ _ (f * f) = t := by
  obtain ⟨ψ, alt, nd, inv, ros⟩ := X.abelianVarietyTheorems₂.rosati (X.S 2)
  have dim : X.g = 2 := by simpa using F.has.dim
  have adj (f) (h : f ∈ (X.S 2).algebra) : ∃ f' ∈ (X.S 2).algebra, (∀ a b, ψ (f a) b = ψ a (f' b)) ∧
      (f ≠ 0 → ∃ t : ℚ, 0 < t ∧ LinearMap.trace _ _ (f * f') = t) := by
    by_cases z : f = 0
    · exact ⟨0, zero_mem _, by simp [z]⟩
    obtain ⟨q, φ, g, hq, hφ, i, rfl⟩ := TateModule.exists_of_mem h
    obtain ⟨φ', g', m, t, hφ', hm, i', a, pos, tr⟩ := ros φ g hφ i (right_ne_zero_of_smul z)
    exact ⟨_, TateModule.smul_mem q ⟨m, hm, φ', hφ', i'⟩, by simp [a], fun _ =>
      ⟨q * q * t, mul_pos (mul_self_pos.2 hq) pos, by rw [smul_mul_smul_comm, map_smul, tr]; simp⟩⟩
  by_contra! no
  have std (f) (h : f ∈ (X.S 2).algebra) : ∃ c : ℚ_[2], ∀ a b, ψ (f a) b + ψ a (f b) = c * ψ a b := by
    obtain ⟨f', h', a, -⟩ := adj f h
    obtain ⟨t, ht⟩ := X.rational_trace (add_mem h h')
    have mem := sub_mem (add_mem h h') (TateModule.smul_mem (t / 4) (one_mem (X.S 2).algebra))
    obtain ⟨s, -, a', pos⟩ := adj _ mem
    have flip (x y) : ψ (f' x) y = ψ x (f y) := by rw [← alt.neg_eq, ← a, alt.neg_eq]
    obtain rfl : s = f + f' - ((t / 4 : ℚ) : ℚ_[2]) • 1 := LinearMap.ext fun y => sub_eq_zero.1 <| nd.2 _ fun x => by
      rw [map_sub, ← a']; simp [a, flip, add_comm]
    have z : f + f' - ((t / 4 : ℚ) : ℚ_[2]) • 1 = 0 := by
      by_contra ne
      obtain ⟨r, p, e⟩ := pos ne
      exact no _ mem (by rw [map_sub, ht, map_smul, LinearMap.trace_one, finrank_fin_fun, dim]; norm_num) r p e
    exact ⟨(t / 4 : ℚ), fun x y => by simpa [a, add_comm] using congrArg (fun f : End _ _ => ψ x (f y)) (sub_eq_zero.1 z)⟩
  let Ψ := ψ.baseChange Ω
  have ext {A B : LinearMap.BilinForm Ω (Ω ⊗[ℚ_[2]] (Fin (2 * X.g) → ℚ_[2]))}
      (h : ∀ a b, A (1 ⊗ₜ a) (1 ⊗ₜ b) = B (1 ⊗ₜ a) (1 ⊗ₜ b)) (x y) : A x y = B x y :=
    LinearMap.congr_fun₂ (LinearMap.BilinForm.ext_basis ((Pi.basisFun _ _).baseChange Ω) fun _ _ => by
      simp only [Basis.baseChange_apply, h]) x y
  have all (u) : ∃ c : Ω, ∀ x y, Ψ (F.Φ u x) y + Ψ x (F.Φ u y) = c * Ψ x y := by
    induction F.isForm.span u using Submodule.span_induction with
    | mem u h =>
      obtain ⟨f, h, e⟩ := F.mem_D.1 h
      obtain ⟨c, hc⟩ := std f h
      refine ⟨algebraMap _ _ c, ext (A := Ψ.compLeft (F.Φ u) + Ψ.compRight (F.Φ u)) (B := algebraMap _ Ω c • Ψ) fun a b => ?_⟩
      simp [← e, Ψ, ← add_smul, hc, mul_smul]
    | zero => exact ⟨0, by simp⟩
    | add u v _ _ a b =>
      obtain ⟨c, hc⟩ := a
      obtain ⟨d, hd⟩ := b
      exact ⟨c + d, fun x y => by simp only [map_add, LinearMap.add_apply]; linear_combination hc x y + hd x y⟩
    | smul d u _ a =>
      obtain ⟨c, hc⟩ := a
      exact ⟨d * c, fun x y => by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; linear_combination d * hc x y⟩
  have zero := not_standard (S.irreducible 2 default) (Ψ.compl₁₂ F.e.toLinearMap F.e.toLinearMap)
    (fun x y => ext (A := Ψ) (B := -Ψ.flip) (fun a b => by simp [Ψ, ← alt.neg_eq a b]) _ _)
    (fun σ x y => by
      have := ext (A := Ψ.compl₁₂ (overClosure (X.ρ 2) σ) (overClosure (X.ρ 2) σ)) (B := algebraMap _ Ω (χ 2 σ) • Ψ)
        (fun a b => by simp [Ψ, overClosure_apply, inv, mul_smul]) (F.e x) (F.e y)
      simpa only [LinearMap.compl₁₂_apply, F.e_rep, Unique.eq_default (α := ℚ →+* Ω) (Prod.fst _), det,
        LinearMap.smul_apply, smul_eq_mul, LinearEquiv.coe_coe] using this)
    fun u => (all fun _ => u).imp fun c h x y => by
      simpa only [F.e_mix, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe] using h (F.e x) (F.e y)
  have := nd.1 1 fun b => by simpa [Ψ] using zero (F.e.symm (1 ⊗ₜ 1)) (F.e.symm (1 ⊗ₜ b))
  exact one_ne_zero (congrFun this ⟨0, by omega⟩)

theorem finrank_extend (k L V : Type) [Field k] [Field L] [Algebra k L] [AddCommGroup V] [Module k V] :
    finrank L (L ⊗[k] V) = finrank k V := finrank_baseChange

theorem quaternion_equiv {k L G V I : Type} [Field k] [CharZero k] [Field L] [CharZero L] [IsAlgClosed L] [Algebra k L]
    [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nonempty I] {τ : Representation k G V}
    {ρ : Representation L G (Fin 2 → L)} (irr : ρ.IsIrreducible) (dim : finrank k V = 4)
    (e : L ⊗[k] V ≃ₗ[L] I → Fin 2 → L) (he : ∀ g x, e ((τ g).baseChange L x) = fun i => ρ g (e x i))
    {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) (r : ℍ[k, a, b] →ₐ[k] End k V) (comm : ∀ g x, Commute (τ g) (r x)) :
    Nonempty (ℍ[k, a, b] ≃ₐ[k] Algebra.adjoin k (Set.range ρ)) := by
  obtain ⟨θ, inj, mem⟩ := quaternion_commutant ha hb r dim
  let α := (e.conjAlgEquiv k).toAlgHom.comp (End.baseChangeHom k L V)
  let β : End L (Fin 2 → L) →ₐ[k] End L (I → Fin 2 → L) := ⟨⟨⟨⟨(·.compLeft I), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩
  have eq : (Algebra.adjoin k (Set.range τ)).map α = (Algebra.adjoin k (Set.range ρ)).map β := by
    simp only [AlgHom.map_adjoin, ← Set.range_comp]
    congr 2
    exact funext fun g => LinearMap.ext fun x => (he g (e.symm x)).trans (by rw [e.apply_symm_apply]; rfl)
  obtain ⟨E⟩ : Nonempty (Algebra.adjoin k (Set.range τ) ≃ₐ[k] Algebra.adjoin k (Set.range ρ)) :=
    ⟨((Subalgebra.equivMapOfInjective _ α ((e.conjAlgEquiv k).injective.comp (LinearMap.baseChangeHom_injective k V L))).trans
      (Subalgebra.equivOfEq _ _ eq)).trans (Subalgebra.equivMapOfInjective _ β fun f g h => LinearMap.ext fun x =>
        congrFun (LinearMap.congr_fun h fun _ => x) (Classical.arbitrary I)).symm⟩
  have := Module.Finite.equiv E.toLinearEquiv
  have big : 4 ≤ finrank k (Algebra.adjoin k (Set.range ρ)) := by
    let f := (Algebra.adjoin k (Set.range ρ)).val.toLinearMap.liftBaseChange L
    have : Surjective f := fun x => by
      obtain ⟨μ, rfl⟩ := exists_of_commute (ρ := ρ) inferInstance (x := x) fun u hu => by
        obtain ⟨c, h⟩ := schur irr (f := u) fun g => LinearMap.congr_fun (hu g).symm
        exact LinearMap.ext fun y => by simp only [End.mul_apply, h, map_smul]
      exact (Submodule.span_le (p := f.range)).2 (fun y h => ⟨1 ⊗ₜ ⟨y, Algebra.subset_adjoin h⟩, by simp [f]⟩) (asAlgebraHom_mem ρ μ)
    exact .trans (by simp [finrank_linearMap]) ((LinearMap.finrank_le_finrank_of_surjective this).trans_eq
      (finrank_extend k L (Algebra.adjoin k (Set.range ρ))))
  have : Algebra.adjoin k (Set.range τ) = θ.range := Subalgebra.eq_of_le_of_finrank_le
    (Algebra.adjoin_le (Set.range_subset_iff.2 fun g => mem _ (comm g))) <| by
      rwa [← (AlgEquiv.ofInjective θ inj).toLinearEquiv.finrank_eq, QuaternionAlgebra.finrank_eq_four, E.toLinearEquiv.finrank_eq]
  exact ⟨((AlgEquiv.ofInjective θ inj).trans (Subalgebra.equivOfEq _ _ this.symm)).trans E⟩

theorem theoremA (P : Weights.Purity.SystemPurity 2) (H : NumberFieldAbelianVarietyTheorems) (B : TheoremB 2) : RationalSystemQuaternionicRealization := by
  intro K _ _ S
  obtain ⟨X, ⟨F⟩⟩ := Compatible.Distinct.exists_frame (S := ofRational P S) (injective_of_subsingleton _) H B
  have dim : X.g = 2 := by simpa using F.has.dim
  obtain ⟨I, hI, tr, t, pos, ht⟩ := F.exists_positive (S.det 2)
  obtain ⟨i, eI⟩ := F.exists_eq (TateModule.commute_of_mem hI)
  have hi := F.mem_D.2 ⟨I, hI, eI⟩
  replace tr (ι) : (i ι).trace = 0 := by
    simpa [tr, Unique.eq_default ι] using F.trace_eq eI
  obtain ⟨a, ii⟩ := F.isForm.sq hi tr
  have ha : 0 < a := by
    have := F.trace_eq (f := I * I) (u := i * i) (by rw [LinearMap.baseChange_mul, eI, map_mul])
    have : (t : Ω) = a * 2 * 2 := by rw [ii] at this; simpa [ht, scalars_apply] using this
    have : t = a * 2 * 2 := by exact_mod_cast this
    linarith
  obtain ⟨j, hj, ji, b, hb, jj⟩ := F.isForm.exists_second hi tr ha.ne' ii
  refine ⟨a, b, X.A, ha, hb, by rw [X.dim, dim]; rfl, F.hasQuaternion hi hj ii jj ji, fun q _ => ?_⟩
  obtain ⟨e⟩ := F.has.equiv q
  refine ⟨?_, _, _, ⟨X.S q⟩, ⟨e.trans (.trans (.mk (LinearEquiv.funCongrLeft _ _ (Equiv.uniqueProd (Fin 2) _).symm) fun _ => rfl)
    (directSumEquiv fun _ : Fin 2 => S.ρ q).symm)⟩⟩
  obtain ⟨J, hJ, eJ⟩ := F.mem_D.1 hj
  obtain ⟨I, rfl, cI⟩ := X.exists_matrix hI
  obtain ⟨J, rfl, cJ⟩ := X.exists_matrix hJ
  have sq {I : Matrix (Fin (2 * X.g)) (Fin (2 * X.g)) ℚ} {i a} (e : (up ℚ_[2] I).baseChange Ω = F.Φ i)
      (h : i * i = scalars Ω 2 a) : up ℚ_[q] I * up ℚ_[q] I = algebraMap ℚ_[q] _ a := by
    have : I * I = a • 1 := up_injective ℚ_[2] <| baseChange_injective <| by
      rw [map_mul, LinearMap.baseChange_mul, e, ← map_mul, h, up_smul, map_one, LinearMap.baseChange_smul,
        LinearMap.baseChange_one, ← algebraMap_smul Ω, ← map_one F.Φ, ← map_smul]
      exact congrArg _ (funext fun ι => by simp [scalars_apply])
    rw [← map_mul, this, up_smul, map_one, Algebra.algebraMap_eq_smul_one]
  have JI : J * I = -(I * J) := up_injective ℚ_[2] <| baseChange_injective <| by
    simpa only [map_mul, map_neg, LinearMap.baseChange_mul, LinearMap.baseChange_neg, eI, eJ] using congrArg F.Φ ji
  obtain ⟨r, hr⟩ := exists_quaternion (Subalgebra.centralizer ℚ_[q] (Set.range (X.ρ q))).toSubring (Subalgebra.algebraMap_mem _)
    (Set.forall_mem_range.2 (cI q)) (Set.forall_mem_range.2 (cJ q)) (sq eI ii) (sq eJ jj)
    (by simpa only [map_mul, map_neg] using congrArg (up ℚ_[q]) JI)
  exact quaternion_equiv (τ := X.ρ q) (S.irreducible q) (by simp [dim]) e.toLinearEquiv (e.isIntertwining _ _)
    (Rat.cast_ne_zero.2 ha.ne') (Rat.cast_ne_zero.2 hb) r fun g x => hr x _ ⟨g, rfl⟩

end ShtukaTheory.Abelian.TateModuleRepresentations
