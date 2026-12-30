import Gln.Motives.AbelianVarieties.Weights.NumberField.GaloisGroup
import Gln.Motives.AbelianVarieties.Weights.NumberField.Descent
import Gln.Motives.AbelianVarieties.Weights.Representation.Basic
import Gln.Motives.AbelianVarieties.Weights.Representation.Eigenvalues

noncomputable section
namespace Weights.Field
open Weights.Statement NumberField Filter Polynomial TensorProduct

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]
variable {M : Type} [Field M] [NumberField M] {d w w' : ℕ} {Q : Place K → M[X]} {S : Finset (Place K)}

theorem sum_embeddings (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (x : M) :
    ∑ e : M →+* L, e x = Algebra.trace ℚ M x := by
  rw [← eq_ratCast (algebraMap ℚ L), trace_eq_sum_embeddings L]
  exact Fintype.sum_equiv (RingHom.equivRatAlgHom ..) _ _ fun _ => rfl

theorem floor_trace {x : M} (h : IsIntegral ℤ x) (L : Type) [Field L] [CharZero L] [IsAlgClosed L] :
    (⌊Algebra.trace ℚ M x⌋ : L) = ∑ e : M →+* L, e x := by
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) h)
  rw [sum_embeddings, ← hn]
  simp

theorem abs_floor_trace_le {x : M} (h : IsIntegral ℤ x) : |(⌊Algebra.trace ℚ M x⌋ : ℝ)| ≤ ∑ e : M →+* ℂ, ‖e x‖ := by
  rw [← Complex.norm_intCast, floor_trace h]
  exact norm_sum_le _ _

theorem trace_eq_nextCoeff {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (f : Module.End k V) : LinearMap.trace k V f = -f.charpoly.nextCoeff := by
  rw [LinearMap.trace_eq_matrix_trace k (Module.finBasis k V), Matrix.trace_eq_neg_charpoly_nextCoeff,
    LinearMap.charpoly_toMatrix]

theorem eventually_monic {ρ : Reps ℓ K M d} (h : IsSystem Q ρ) :
    ∀ᶠ v in cofinite, (Q v).Monic ∧ (Q v).natDegree = d := by
  obtain ⟨ι⟩ : Nonempty (M →+* PadicAlgCl ℓ) := inferInstance
  filter_upwards [h.charpoly ι] with v hv
  obtain ⟨σ, hσ⟩ := exists_isFrobeniusAt v
  rw [← monic_map_iff (f := ι), ← natDegree_map ι, ← hv σ hσ]
  exact ⟨LinearMap.charpoly_monic _, by simp [LinearMap.charpoly_natDegree]⟩

omit [NumberField M] in
theorem trace_system {ρ : Reps ℓ K M d} (h : IsSystem Q ρ) (ι) :
    ∀ᶠ v in cofinite, ∀ σ, IsFrobeniusAt v σ → LinearMap.trace _ _ (ρ ι σ) = ι (-(Q v).nextCoeff) :=
  (h.charpoly ι).mono fun v hv σ hσ => by rw [trace_eq_nextCoeff, hv σ hσ, nextCoeff_map ι.injective, map_neg]

theorem exists_restrictScalars {ρ : Reps ℓ K M d} (h : IsSystem Q ρ) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℚ_[ℓ] W) (_ : FiniteDimensional ℚ_[ℓ] W)
      (R : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) W) (θ : ℝ), IsNumberFieldGaloisRepresentation R ∧ MostlySmallOverNumberField R θ ∧
      ∀ ι, ∃ π : PadicAlgCl ℓ ⊗[ℚ_[ℓ]] W →ₗ[PadicAlgCl ℓ] Fin d → PadicAlgCl ℓ,
        Function.Surjective π ∧ ∀ σ x, π (overClosure R σ x) = ρ ι σ (π x) := by
  classical
  obtain ⟨W, i1, i2, i3, R, cont, one, ⟨n, tr⟩, ⟨π, surj, eqv⟩, -⟩ :=
    exists_restriction (isContinuous_product fun ι => (h.galois ι).continuous)
  obtain ⟨C, small⟩ := h.small
  refine ⟨W, i1, i2, i3, R, C, ⟨cont, ?_⟩, ⟨C.cast_nonneg, n * Fintype.card (M →+* ℂ), densityOne_of_eventually tendsto_placeNorm₂ ?_⟩,
    fun ι => ⟨LinearMap.proj ι ∘ₗ π, (Function.surjective_eval ι).comp surj, fun σ x => congrFun (eqv σ x) ι⟩⟩
  · filter_upwards [eventually_all.2 fun ι => (h.galois ι).unramified] with v hv σ hσ
    exact one σ (product_eq_one fun ι => hv ι σ hσ)
  · filter_upwards [small, eventually_all.2 (trace_system h)] with v h1 h2 σ hσ
    obtain ⟨int, le⟩ : IsIntegral ℤ (Q v).nextCoeff ∧ ∀ e : M →+* ℂ, ‖e (Q v).nextCoeff‖ ≤ (ResidueFieldSize v : ℝ) ^ C := by
      rw [nextCoeff]
      split_ifs
      exacts [⟨isIntegral_zero, by simp⟩, h1 _]
    refine ⟨n * ⌊Algebra.trace ℚ M (-(Q v).nextCoeff)⌋, ?_, ?_⟩ <;> rw [Int.cast_mul, Int.cast_natCast]
    · refine tr σ _ ?_
      rw [floor_trace int.neg, trace_pi]
      exact Finset.sum_congr rfl fun ι _ => by rw [product_block, h2 ι σ hσ]
    · rw [abs_mul, Nat.abs_cast, mul_assoc]
      gcongr
      refine (abs_floor_trace_le int.neg).trans ?_
      simpa using Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => le e

section Flip
variable {k k' : Type} [Field k] [Field k']

def flipRoots (c : k) : k[X] →* k[X] where
  toFun P := (C (P.coeff 0)⁻¹ * P.reverse).scaleRoots c
  map_one' := by simp [reverse]
  map_mul' P P' := by
    rw [← mul_scaleRoots_of_noZeroDivisors, mul_coeff_zero, reverse_mul_of_domain, mul_inv, C_mul, mul_mul_mul_comm]

theorem flipRoots_map (f : k →+* k') (c : k) (P : k[X]) : (flipRoots c P).map f = flipRoots (f c) (P.map f) := by
  have (R : k[X]) : (R.scaleRoots c).map f = (R.map f).scaleRoots (f c) := by ext; simp
  simp [flipRoots, this, reverse, reflect_map]

theorem flipRoots_prod (c : k) {s : Multiset k} (h : ∀ a ∈ s, a ≠ 0) :
    flipRoots c (s.map fun a => X - C a).prod = (s.map fun a => X - C (c * a⁻¹)).prod := by
  rw [map_multiset_prod, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
  have : C ((X - C a).coeff 0)⁻¹ * (X - C a).reverse = X + C (-a⁻¹) := by
    simp [reverse, mul_sub, ← mul_assoc, ← C_mul, h a ha, add_comm]
  change scaleRoots _ c = _
  rw [this, X_add_C_scaleRoots, neg_mul, C_neg, ← sub_eq_add_neg, mul_comm]
end Flip

omit [NumberField K] in
theorem continuous_χPow (n : ℕ) : Continuous (χPow ℓ n : NumberFieldGaloisGroup K → _) := by
  unfold χPow
  simp only [zpow_natCast]
  have h1 := Units.continuous_val.comp (cyclotomicCharacter.continuous ℓ K (AlgebraicClosure K))
  have h2 : Continuous ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) := continuous_subtype_val
  exact ((continuous_algebraMap _ _).comp (h2.comp h1)).pow n

theorem exists_conj {ρ : Reps ℓ K M d} (h : IsSystem Q ρ) (hw : HasWeight Q S w) :
    ∃ (Q' : Place K → M[X]) (ρ' : Reps ℓ K M d) (S' : Finset (Place K)), IsSystem Q' ρ' ∧ HasWeight Q' S' w ∧
      (∀ v ∉ S', ∀ e : M →+* ℂ, (Q' v).map e = ((Q v).map e).map (starRingEnd ℂ)) ∧
      ∀ ι σ, (ρ' ι σ).toMatrix' = χPow ℓ w σ • (ρ ι σ⁻¹).toMatrix'.transpose := by
  let Q' (v) := flipRoots ((ResidueFieldSize v : M) ^ w) (Q v)
  let A (ι) : NumberFieldGaloisGroup K →* Matrix (Fin d) (Fin d) (PadicAlgCl ℓ) :=
    { toFun σ := Rep.χHom ℓ w σ • (ρ ι σ⁻¹).toMatrix'.transpose
      map_one' := by simp only [inv_one, map_one, LinearMap.toMatrix'_one, Matrix.transpose_one, one_smul]
      map_mul' σ τ := by
        simp only [mul_inv_rev, map_mul, LinearMap.toMatrix'_mul, Matrix.transpose_mul, smul_mul_smul_comm] }
  let ρ' : Reps ℓ K M d := fun ι => (Matrix.toLinAlgEquiv' (R := PadicAlgCl ℓ) (n := Fin d) : _ →* _).comp (A ι)
  have mat (ι σ) : (ρ' ι σ).toMatrix' = χPow ℓ w σ • (ρ ι σ⁻¹).toMatrix'.transpose := LinearMap.toMatrix'_toLin' _
  have conj : ∀ᶠ v in cofinite, v ∉ S ∧ ∀ e : M →+* ℂ, (Q' v).map e = ((Q v).map e).map (starRingEnd ℂ) := by
    filter_upwards [S.eventually_cofinite_notMem, eventually_monic h] with v hv mon
    refine ⟨hv, fun e => ?_⟩
    have pos : (0 : ℝ) < ResidueFieldSize v := mod_cast two_pos.trans_le (two_le_norm_place v)
    have ne (a) (ha : a ∈ ((Q v).map e).roots) : a ≠ 0 := norm_pos_iff.1 (by rw [hw v hv e a ha]; positivity)
    rw [flipRoots_map, (IsAlgClosed.splits _).eq_prod_roots_of_monic (mon.1.map e), flipRoots_prod _ ne,
      Polynomial.map_multiset_prod, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
    rw [Function.comp_apply, Polynomial.map_sub, map_X, map_C]
    congr 2
    rw [mul_inv_eq_iff_eq_mul₀ (ne a ha), Complex.conj_mul', hw v hv e a ha, ← Complex.ofReal_pow,
      ← Real.rpow_mul_natCast pos.le]
    simp
  have away := tendsto_below (K := K).eventually_ne_atTop ℓ
  have out (v) (hv : v ∉ (eventually_cofinite.1 conj).toFinset) := not_not.1 (mt ((eventually_cofinite.1 conj).mem_toFinset (a := v)).2 hv)
  refine ⟨Q', ρ', (eventually_cofinite.1 conj).toFinset, ⟨fun ι => ⟨fun x l => ?_, ?_⟩, fun ι => ?_, h.small.imp fun C small => ?_⟩,
    fun v hv e a ha => ?_, fun v hv => (out v hv).2, mat⟩
  · have : Continuous fun σ => (ρ ι σ⁻¹).toMatrix' := continuous_matrix fun i j =>
      ((h.galois ι).continuous (Pi.single j 1) (LinearMap.proj i)).comp continuous_inv
    exact l.continuous_on_pi.comp (((continuous_χPow w).smul this.matrix_transpose).matrix_mulVec continuous_const)
  · filter_upwards [away, (h.galois ι).unramified] with v h1 h2 σ hσ
    have : ρ ι σ⁻¹ = 1 := by rw [← mul_one (ρ ι σ⁻¹), ← h2 σ hσ, ← map_mul, inv_mul_cancel, map_one, h2 σ hσ]
    apply LinearMap.toMatrix'.injective
    rw [mat, this, χPow, χ_inertiaAt h1 hσ]
    simp
  · filter_upwards [away, h.charpoly ι] with v h1 h2 σ hσ
    have e : (ρ' ι σ).charpoly = (χPow ℓ w σ • ρ ι (σ ^ (-1 : ℤ))).charpoly := by
      rw [← LinearMap.charpoly_toMatrix _ (Pi.basisFun _ _), ← LinearMap.charpoly_toMatrix _ (Pi.basisFun _ _),
        LinearMap.toMatrix_eq_toMatrix', mat, ← Matrix.transpose_smul, Matrix.charpoly_transpose, map_smul, zpow_neg_one]
    have ne (a) (ha : a ∈ Rep.eigs (ρ ι σ)) : a ≠ 0 := by
      rintro rfl
      exact (spectrum.zero_mem_iff _).1 ((Module.End.mem_spectrum_iff_isRoot_charpoly _ _).2 (isRoot_of_mem_roots ha))
        ((Group.isUnit σ).map (ρ ι))
    rw [e, flipRoots_map, ← h2 σ hσ, Rep.charpoly_eq_prod, Rep.charpoly_eq_prod, flipRoots_prod _ ne, Rep.eigs_smul,
      Rep.eigs_zpow, χPow, χ_frobeniusAt h1 hσ]
    simp
  · filter_upwards [conj, small] with v h1 h2 i
    have (e : M →+* ℂ) : e ((Q' v).coeff i) = ((starRingEnd ℂ).comp e) ((Q v).coeff i) := by
      simpa using congr($(h1.2 e).coeff i)
    obtain ⟨e⟩ : Nonempty (M →+* ℂ) := inferInstance
    refine ⟨(isIntegral_algHom_iff e.toIntAlgHom e.injective).1 ?_, fun e => this e ▸ (h2 i).2 _⟩
    change IsIntegral ℤ (e _)
    exact this e ▸ map_isIntegral_int _ (h2 i).1
  · rw [rootsIn, (out v hv).2, (IsAlgClosed.splits _).roots_map] at ha
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
    simpa using hw v (out v hv).1 e b hb

variable {V V' : (M →+* PadicAlgCl ℓ) → Type} [∀ ι, AddCommGroup (V ι)] [∀ ι, Module (PadicAlgCl ℓ) (V ι)]
  [∀ ι, AddCommGroup (V' ι)] [∀ ι, Module (PadicAlgCl ℓ) (V' ι)]

structure HasTraces (w : ℕ) (a : Place K → M) (ρ : ∀ ι, Representation (PadicAlgCl ℓ) (NumberFieldGaloisGroup K) (V ι)) : Prop where
  galois (ι) : IsNumberFieldGaloisRepresentation (ρ ι)
  trace (ι) : ∀ᶠ v in cofinite, ∀ σ, IsFrobeniusAt v σ → LinearMap.trace _ _ (ρ ι σ) = ι (a v)
  small : ∃ C : ℝ, ∀ᶠ v in cofinite, IsIntegral ℤ (a v) ∧ ∀ e : M →+* ℂ, ‖e (a v)‖ ≤ C * (ResidueFieldSize v : ℝ) ^ (w / 2 : ℝ)

variable {τ : ∀ ι, Representation (PadicAlgCl ℓ) (NumberFieldGaloisGroup K) (V ι)} {τ' : ∀ ι, Representation (PadicAlgCl ℓ) (NumberFieldGaloisGroup K) (V' ι)}

omit [NumberField M] in
theorem hasTraces_trivial : HasTraces (ℓ := ℓ) (K := K) (M := M) 0 1
    fun _ => Representation.trivial (PadicAlgCl ℓ) (NumberFieldGaloisGroup K) (PadicAlgCl ℓ) :=
  ⟨fun _ => ⟨fun x l => continuous_const (y := l x), .of_forall fun _ _ _ => rfl⟩, 
    fun _ => .of_forall fun _ _ _ => (LinearMap.trace_one _ _).trans (by simp),
    1, .of_forall (by simp [isIntegral_one])⟩

theorem isContinuous_tensor {k G U U' : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k] [Group G]
    [TopologicalSpace G] [AddCommGroup U] [Module k U] [FiniteDimensional k U] [AddCommGroup U'] [Module k U']
    {ρ : Representation k G U} {ρ' : Representation k G U'} (h : IsContinuous ρ) (h' : IsContinuous ρ') :
    IsContinuous (ρ.tprod ρ') := by
  intro x l
  induction x with
  | add x y hx hy => simp only [map_add]; exact hx.add hy
  | tmul x y =>
    let b := Module.finBasis k U
    refine (continuous_finsetSum Finset.univ fun i _ =>
      (h x (b.coord i)).mul (h' y (l ∘ₗ TensorProduct.mk k U U' (b i)))).congr fun g => ?_
    rw [Representation.tprod_apply, map_tmul, ← b.sum_repr (ρ g x), sum_tmul, map_sum]
    simp [← smul_tmul']

omit [NumberField M] in
theorem HasTraces.tprod [∀ ι, FiniteDimensional (PadicAlgCl ℓ) (V ι)] [∀ ι, FiniteDimensional (PadicAlgCl ℓ) (V' ι)]
    {a a' : Place K → M} (h : HasTraces w a τ) (h' : HasTraces w' a' τ') :
    HasTraces (w + w') (a * a') fun ι => (τ ι).tprod (τ' ι) := by
  obtain ⟨C, hC⟩ := h.small
  obtain ⟨C', hC'⟩ := h'.small
  refine ⟨fun ι => ⟨isContinuous_tensor (h.galois ι).continuous (h'.galois ι).continuous, ?_⟩, fun ι => ?_, C * C', ?_⟩
  · filter_upwards [(h.galois ι).unramified, (h'.galois ι).unramified] with v h1 h2 σ hσ
    rw [Representation.tprod_apply, h1 σ hσ, h2 σ hσ, TensorProduct.map_one]
  · filter_upwards [h.trace ι, h'.trace ι] with v h1 h2 σ hσ
    rw [Representation.tprod_apply, LinearMap.trace_tensorProduct', h1 σ hσ, h2 σ hσ, Pi.mul_apply, map_mul]
  · filter_upwards [hC, hC'] with v h1 h2
    refine ⟨h1.1.mul h2.1, fun e => ?_⟩
    rw [Pi.mul_apply, map_mul, Nat.cast_add, add_div, Real.rpow_add (mod_cast two_pos.trans_le (two_le_norm_place v)),
      mul_mul_mul_comm]
    exact norm_mul_le_of_le (h1.2 e) (h2.2 e)

theorem norm_coeff_le {ρ : Reps ℓ K M d} (h : IsSystem Q ρ) (hw : HasWeight Q S w) {i : ℕ} (hi : i ≤ d) :
    ∀ᶠ v in cofinite, IsIntegral ℤ ((Q v).coeff (d - i)) ∧
      ∀ e : M →+* ℂ, ‖e ((Q v).coeff (d - i))‖ ≤ d.choose (d - i) * (ResidueFieldSize v : ℝ) ^ ((i * w : ℕ) / 2 : ℝ) := by
  filter_upwards [S.eventually_cofinite_notMem, eventually_monic h, h.small.choose_spec] with v hv mon int
  refine ⟨(int _).1, fun e => ?_⟩
  have := coeff_le_of_roots_le (f := e) (d - i) mon.1 (IsAlgClosed.splits _) fun a ha => (hw v hv e a ha).le
  rw [coeff_map, mon.2, Nat.sub_sub_self hi, ← Real.rpow_mul_natCast (by positivity), mul_comm] at this
  convert this using 3
  push_cast
  ring

theorem hasTraces_system {ρ : Reps ℓ K M d} (h : IsSystem Q ρ) (hw : HasWeight Q S w) :
    HasTraces w (fun v => -(Q v).nextCoeff) ρ := by
  refine ⟨h.galois, trace_system h, ?_⟩
  obtain rfl | pos := d.eq_zero_or_pos
  · exact ⟨0, (eventually_monic h).mono fun v hv => by simp [nextCoeff, hv.2, isIntegral_zero]⟩
  refine ⟨d.choose (d - 1), ?_⟩
  filter_upwards [eventually_monic h, norm_coeff_le h hw (i := 1) pos] with v mon hv
  rw [nextCoeff_of_natDegree_pos (mon.2 ▸ pos), mon.2]
  exact ⟨hv.1.neg, by simpa using hv.2⟩

theorem hasTraces_coeff {ρ : Reps ℓ K M d} (h : IsSystem Q ρ) (hw : HasWeight Q S w) {i : ℕ} (hi : i ≤ d)
    (galois : ∀ ι, IsNumberFieldGaloisRepresentation (τ ι))
    (trace : ∀ ι σ, LinearMap.trace _ _ (τ ι σ) = (-1) ^ i * (ρ ι σ).charpoly.coeff (d - i)) :
    HasTraces (i * w) (fun v => (-1) ^ i * (Q v).coeff (d - i)) τ :=
  ⟨galois, fun ι => (h.charpoly ι).mono fun v hv σ hσ => by rw [trace, hv σ hσ]; simp, d.choose (d - i),
    (norm_coeff_le h hw hi).mono fun v hv => ⟨(isIntegral_one.neg.pow i).mul hv.1, by simpa using hv.2⟩⟩

end Weights.Field
