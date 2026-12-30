import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.MatricesFromTraces
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor.MatricesFromTraceReduction

theorem defMatU (hL : WeightedShifting.RegLift) (hB : WeightedShifting.RegularDataOfReproducingFormula) : WeightedShifting.MatricesFromTraceStatements.DefMatU := by
  intro p _ m a₀ hm
  refine ⟨8 * a₀ + m + 1, ?_⟩
  intro H _ E R' g₀ hG c hc E' hE K M a heM hMK hT hrep
  have hM6 : 6 * a₀ + 1 ≤ M := by omega
  obtain ⟨co, Λ, Q, lam, hR, hco, hcoeq⟩ := hB p m a₀ ⟨0, hm⟩ H E R' g₀ hG c hc E' hE K M a hM6 hMK hT hrep
  have hpow0 : ∀ L : ℕ, ((p : FramedDeformation.Trc E' L)) ^ L = 0 := by
    intro L
    have : ((p : FramedDeformation.Trc E' L)) ^ L = NormFunctor.mkT E' L ((p : OE E') ^ L) := by
      rw [map_pow, map_natCast]
    rw [this, WeightedShifting.ReductionTraceMap.mkT_zero_iff]
    push_cast
    rw [norm_pow]
  have hnil : IsNilpotent ((p : FramedDeformation.Trc E' (K - 6 * a₀)) ^ (M - 6 * a₀)) := by
    refine ⟨K - 6 * a₀, ?_⟩
    rw [← pow_mul, mul_comm (M - 6 * a₀), pow_mul, hpow0, zero_pow (by omega)]
  have hcomm : ∀ x y, NormFunctor.mkT E' (K - 6 * a₀) (a (x * y)) = NormFunctor.mkT E' (K - 6 * a₀) (a (y * x)) := fun x y =>
    WeightedShifting.CongruenceTwistCharacter.mkT_eq _ _ (WeightedShifting.CongruenceTwistCharacter.cg_mono (hT.1 x y) (by omega : K - 6 * a₀ ≤ K))
  have ha1 : NormFunctor.mkT E' (K - 6 * a₀) (a 1) = (m : FramedDeformation.Trc E' (K - 6 * a₀)) := by
    rw [← map_natCast (NormFunctor.mkT E' (K - 6 * a₀)) m]
    refine WeightedShifting.CongruenceTwistCharacter.mkT_eq _ _ (WeightedShifting.CongruenceTwistCharacter.cg_mono (K := K) ?_ (by omega))
    have := hT.2.1
    push_cast
    exact this
  obtain ⟨Φ, ρ, hρ, hΦ, htr⟩ := hL (FramedDeformation.Trc E' (K - 6 * a₀)) H m ⟨0, hm⟩ _ _ _ co Λ Q lam hnil hR hcomm ha1
  have hK1 : K - (8 * a₀ + m + 1) ≤ K - 6 * a₀ := by omega
  refine ⟨(WeightedShifting.MatrixReductionTrace.truncationReductionMatrix hK1).comp ρ, fun g => ?_, fun g i i' => ?_, fun g g' hgg => ?_⟩
  · rw [MonoidHom.comp_apply, WeightedShifting.MatrixReductionTrace.trace_truncationReductionMatrix]
    have hk := WeightedShifting.ReductionTraceMap.kill (K₁ := K - (8 * a₀ + m + 1)) (L := m + a₀ * 2) (K := K - 6 * a₀) (by omega) hK1
      ((m : OE E') * ((p : OE E') ^ a₀) ^ 2) ?_ ((ρ g).trace - NormFunctor.mkT E' (K - 6 * a₀) (a g)) ?_
    · rw [map_sub, sub_eq_zero] at hk
      rw [hk]
      rfl
    · push_cast
      rw [norm_mul, norm_pow, norm_pow, pow_add, pow_mul]
      exact mul_le_mul_of_nonneg_right (WeightedShifting.ReductionTraceMap.norm_nat_ge m hm) (by positivity)
    · rw [map_mul, map_pow, map_pow, map_natCast, map_natCast]
      exact htr g
  · obtain ⟨o, ho⟩ := Ideal.Quotient.mk_surjective (ρ g i i')
    refine ⟨o, ?_, ?_⟩
    · show _ = WeightedShifting.truncationReduction₂ E' hK1 (ρ g i i')
      rw [← ho]
      rfl
    · have h1 := hΦ (co g) i i'
      have h2 := hco g i i'
      rw [← hρ] at h1
      obtain ⟨s, hs⟩ := dvd_add h1 h2
      have hM'N : M - 6 * a₀ ≤ K - 6 * a₀ := by omega
      have h3 : NormFunctor.mkT E' (M - 6 * a₀) o = NormFunctor.mkT E' (M - 6 * a₀) (NormFunctor.incO hE (R' g i i')) := by
        have := congrArg (WeightedShifting.truncationReduction₂ E' hM'N) hs
        rw [sub_add_sub_cancel, map_sub, map_mul, map_pow, map_natCast, hpow0, zero_mul, sub_eq_zero, ← ho] at this
        exact this
      have h5 : NormFunctor.mkT E' (M - 6 * a₀) (o - NormFunctor.incO hE (R' g i i')) = 0 := by rw [map_sub, h3, sub_self]
      rw [WeightedShifting.ReductionTraceMap.mkT_zero_iff] at h5
      have h4 : WeightedShifting.Cg p (M - 6 * a₀) o ((R' g i i' : OE E) : Ql p) := h5
      exact WeightedShifting.CongruenceTwistCharacter.cg_mono h4 (by omega)
  · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hρ, hρ, hcoeq g g' hgg]

end NormFunctor.MatricesFromTraceReduction
end
end
section
open MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor
namespace MonomialWeightParts
variable {p : ℕ} [Fact p.Prime] {H : Type} [Group H]

def mWeight (ψ : H →* ℤ_[p]ˣ) (μ : H →₀ ℕ) : ℤ_[p]ˣ := μ.prod fun g k => ψ g ^ k

def part (ψ : H →* ℤ_[p]ˣ) (Q : MvPolynomial H ℤ) (v : ℤ_[p]ˣ) : MvPolynomial H ℤ :=
  ∑ μ ∈ Q.support with mWeight ψ μ = v, monomial μ (Q.coeff μ)

theorem eval₂_part {R : Type} [CommRing R] (ψ : H →* ℤ_[p]ˣ) (Q : MvPolynomial H ℤ) (v : ℤ_[p]ˣ) (x : H → R) :
    eval₂ (Int.castRingHom R) x (part ψ Q v) =
      ∑ μ ∈ Q.support with mWeight ψ μ = v, ((Q.coeff μ : ℤ) : R) * μ.prod fun g k => x g ^ k := by
  unfold part
  rw [← coe_eval₂Hom, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [coe_eval₂Hom, eval₂_monomial, eq_intCast]

theorem eval₂_twist {R : Type} [CommRing R] (ψ : H →* ℤ_[p]ˣ) (c : ℤ_[p]ˣ →* R) (Q : MvPolynomial H ℤ) (x : H → R) :
    eval₂ (Int.castRingHom R) (fun g => c (ψ g) * x g) Q =
      ∑ v ∈ Q.support.image (mWeight ψ), c v * eval₂ (Int.castRingHom R) x (part ψ Q v) := by
  simp only [eval₂_part, Finset.mul_sum]
  rw [eval₂_eq, ← Finset.sum_fiberwise_of_maps_to (g := mWeight ψ) (t := Q.support.image (mWeight ψ))
    (fun μ hμ => Finset.mem_image_of_mem _ hμ)]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun μ hμ => ?_
  rw [← (Finset.mem_filter.1 hμ).2]
  simp only [mWeight, Finsupp.prod, map_prod, map_pow, mul_pow, Finset.prod_mul_distrib, eq_intCast]
  ring

theorem common (L : Type) [Field L] [CharZero L] :
    ∃ (L' : Type) (_ : Field L') (_ : CharZero L'), Nonempty (L →+* L') ∧ Nonempty (ℚ_[p] →+* L') := by
  have : Nontrivial (TensorProduct ℚ L ℚ_[p]) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain ℚ L ℚ_[p]
      (algebraMap ℚ L).injective (algebraMap ℚ ℚ_[p]).injective
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (TensorProduct ℚ L ℚ_[p])
  let := Ideal.Quotient.field I
  refine ⟨_ ⧸ I, inferInstance, ?_, ⟨(Ideal.Quotient.mk I).comp Algebra.TensorProduct.includeLeftRingHom⟩,
    ⟨(Ideal.Quotient.mk I).comp (Algebra.TensorProduct.includeRight (R := ℚ) (A := L) (B := ℚ_[p])).toRingHom⟩⟩
  exact charZero_of_injective_algebraMap (algebraMap ℚ (TensorProduct ℚ L ℚ_[p] ⧸ I)).injective

def unitHom {R : Type} [CommRing R] (e : ℚ_[p] →+* R) : ℤ_[p]ˣ →* R :=
  e.toMonoidHom.comp ((PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]).toMonoidHom.comp (Units.coeHom ℤ_[p]))

theorem unitHom_inj {R : Type} [Field R] (e : ℚ_[p] →+* R) : Function.Injective (unitHom e) := by
  intro u v h
  apply Units.ext
  exact Subtype.ext (e.injective h)

theorem trace_tw {L L' : Type} [Field L] [Field L'] {N : ℕ} (f : L →+* L') (a : L') (A : Matrix (Fin N) (Fin N) L) :
    (a • A.map f).trace = a * f A.trace := by
  rw [Matrix.trace_smul, smul_eq_mul]
  congr 1
  simp [Matrix.trace, map_sum]

def twRep {L L' : Type} [Field L] [Field L'] {N : ℕ} (f : L →+* L') (c : H →* L') (ρ : H →* Matrix (Fin N) (Fin N) L) :
    H →* Matrix (Fin N) (Fin N) L' where
  toFun g := c g • (ρ g).map f
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul, map_mul, Matrix.map_mul, smul_mul_smul_comm]

theorem part_id (ψ : H →* ℤ_[p]ˣ) {N : ℕ} (Q : MvPolynomial H ℤ)
    (hQ : ∀ (L : Type) [Field L] [CharZero L] (ρ : H →* Matrix (Fin N) (Fin N) L),
      eval (fun g => (ρ g).trace) (Q.map (Int.castRingHom L)) = 0) (v : ℤ_[p]ˣ) :
    ∀ (L : Type) [Field L] [CharZero L] (ρ : H →* Matrix (Fin N) (Fin N) L),
      eval (fun g => (ρ g).trace) ((part ψ Q v).map (Int.castRingHom L)) = 0 := by
  intro L _ _ ρ
  obtain ⟨L', _, _, ⟨f⟩, ⟨e⟩⟩ := common (p := p) L
  by_cases hv : v ∈ Q.support.image (mWeight ψ)
  swap
  · have : part ψ Q v = 0 := by
      unfold part
      refine Finset.sum_eq_zero fun μ hμ => ?_
      exact absurd ((Finset.mem_filter.1 hμ).2 ▸ Finset.mem_image_of_mem _ (Finset.mem_filter.1 hμ).1) hv
    simp [this]
  set V := Q.support.image (mWeight ψ)
  set a : ℤ_[p]ˣ → L' := fun v => f (eval₂ (Int.castRingHom L) (fun g => (ρ g).trace) (part ψ Q v)) with ha
  have hcast : f.comp (Int.castRingHom L) = Int.castRingHom L' := RingHom.ext_int _ _
  have key : ∀ n : ℕ, ∑ v ∈ V, a v * unitHom e v ^ n = 0 := by
    intro n
    have h0 := hQ L' (twRep f (((powMonoidHom n).comp (unitHom e)).comp ψ) ρ)
    rw [eval_map] at h0
    simp only [twRep, MonoidHom.coe_mk, OneHom.coe_mk, trace_tw] at h0
    rw [show (fun g => (((powMonoidHom n).comp (unitHom e)).comp ψ) g * f (ρ g).trace) = fun g =>
      ((powMonoidHom n).comp (unitHom e)) (ψ g) * (f ∘ fun g => (ρ g).trace) g from rfl, eval₂_twist] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [ha]
    simp only [MonoidHom.coe_comp, Function.comp_apply, powMonoidHom_apply]
    rw [mul_comm, eval₂_comp_left, hcast]
  have hli := (linearIndependent_monoidHom (Multiplicative ℕ) L').comp
    (fun w : V => powersHom L' (unitHom e w)) (fun w w' h => Subtype.ext (unitHom_inj e ((powersHom L').injective h)))
  have hz := Fintype.linearIndependent_iff.1 hli (fun w => a w) (by
    funext n
    simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, powersHom_apply, smul_eq_mul, Pi.zero_apply]
    rw [Finset.sum_coe_sort V (fun w => a w * unitHom e w ^ Multiplicative.toAdd n)]
    exact key _) ⟨v, hv⟩
  rw [eval_map]
  exact f.injective (by rw [map_zero]; exact hz)

theorem idN_twist {E' : Cf p} {N K : ℕ} (ψ : H →* ℤ_[p]ˣ) (τ o : H → OE E') (ho : ∀ g, (o g : Ql p) = WeightedShifting.sQ ψ g)
    (h : WeightedShifting.IdN N K τ) : WeightedShifting.IdN N K (fun g => o g * τ g) := by
  intro Q hQ
  set c : ℤ_[p]ˣ →* Ql p := unitHom (algebraMap ℚ_[p] (Ql p))
  have hc : (fun g => (((o g * τ g : OE E') : Ql p))) = fun g => c (ψ g) * (τ g : Ql p) := by
    funext g
    rw [Subring.coe_mul, ho]
    rfl
  rw [hc, eval_map, eval₂_twist]
  unfold WeightedShifting.Cg
  rw [sub_zero]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro w _
  rw [norm_mul]
  have h1 : ‖c w‖ ≤ 1 := by
    show ‖algebraMap ℚ_[p] (Ql p) ((w : ℤ_[p]) : ℚ_[p])‖ ≤ 1
    rw [PadicAlgCl.norm_extends]
    exact PadicInt.norm_le_one _
  have h2 := h (part ψ Q w) (part_id ψ Q hQ w)
  unfold WeightedShifting.Cg at h2
  rw [sub_zero, eval_map] at h2
  exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans h2

end MonomialWeightParts
end NormFunctor
end
end
section
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical Topology
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor
namespace TraceCongruenceNearness
variable {p : ℕ} [Fact p.Prime]
open WeightedShifting

theorem cg_add {K : ℕ} {a a' b b' : Ql p} (h1 : Cg p K a a') (h2 : Cg p K b b') : Cg p K (a + b) (a' + b') := by
  unfold Cg at *
  rw [show a + b - (a' + b') = (a - a') + (b - b') by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)

theorem cg_sub {K : ℕ} {a a' b b' : Ql p} (h1 : Cg p K a a') (h2 : Cg p K b b') : Cg p K (a - b) (a' - b') := by
  unfold Cg at *
  rw [show a - b - (a' - b') = (a - a') + -(b - b') by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 ?_)
  rwa [norm_neg]

theorem cg_mul {K : ℕ} {a a' b b' : Ql p} (h1 : Cg p K a a') (h2 : Cg p K b b') (ha : ‖a‖ ≤ 1) (hb : ‖b'‖ ≤ 1) :
    Cg p K (a * b) (a' * b') := by
  unfold Cg at *
  rw [show a * b - a' * b' = a * (b - b') + (a - a') * b' by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans h2
  · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans h1

theorem cg_pow {K : ℕ} {a a' : Ql p} (h : Cg p K a a') (ha : ‖a‖ ≤ 1) (ha' : ‖a'‖ ≤ 1) (n : ℕ) :
    Cg p K (a ^ n) (a' ^ n) := by
  induction n with
  | zero => simpa using CongruenceTwistCharacter.cg_refl K (1 : Ql p)
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact cg_mul ih h (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha) ha'

theorem cg_inv {K : ℕ} {a a' : Ql p} (h : Cg p K a a') (ha : ‖a‖ = 1) (ha' : ‖a'‖ = 1) : Cg p K a⁻¹ a'⁻¹ := by
  unfold Cg at *
  have h0 : a ≠ 0 := fun e => by rw [e, norm_zero] at ha; exact zero_ne_one ha
  have h0' : a' ≠ 0 := fun e => by rw [e, norm_zero] at ha'; exact zero_ne_one ha'
  rw [show a⁻¹ - a'⁻¹ = (a' - a) * (a⁻¹ * a'⁻¹) by field_simp, norm_mul, norm_mul, norm_inv, norm_inv, ha, ha',
    inv_one, mul_one, mul_one, norm_sub_rev]
  exact h

theorem cg_zpow {K : ℕ} {a a' : Ql p} (h : Cg p K a a') (ha : ‖a‖ = 1) (ha' : ‖a'‖ = 1) (n : ℤ) :
    Cg p K (a ^ n) (a' ^ n) := by
  cases n with
  | ofNat n => simpa using cg_pow h ha.le ha'.le n
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc]
    exact cg_inv (cg_pow h ha.le ha'.le _) (by rw [norm_pow, ha, one_pow]) (by rw [norm_pow, ha', one_pow])

theorem cg_of_mkT {E' : Cf p} {K : ℕ} {o o' : OE E'} (h : NormFunctor.mkT E' K o = NormFunctor.mkT E' K o') : Cg p K o o' := by
  have : NormFunctor.mkT E' K (o - o') = 0 := by rw [map_sub, h, sub_self]
  unfold Cg
  have := (ReductionTraceMap.mkT_zero_iff (o - o')).1 this
  simpa using this

def padicIntToCoeffIntegers (E' : Cf p) : ℤ_[p] →+* OE E' :=
  ((algebraMap ℚ_[p] (Ql p)).comp (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p])).codRestrict (OE E') fun z =>
    LocalLiftingRing.mem_coefficientRing_iff.2 ⟨IntermediateField.algebraMap_mem E' _, by
      show ‖algebraMap ℚ_[p] (Ql p) (z : ℚ_[p])‖ ≤ 1
      rw [PadicAlgCl.norm_extends]; exact PadicInt.norm_le_one _⟩

theorem padicIntToCoeffIntegers_coe (E' : Cf p) (z : ℤ_[p]) : ((padicIntToCoeffIntegers E' z : OE E') : Ql p) = algebraMap ℚ_[p] (Ql p) (z : ℚ_[p]) := rfl

theorem sQ_eq {H : Type} [Group H] (E' : Cf p) (ψ : H →* ℤ_[p]ˣ) (g : H) : ((padicIntToCoeffIntegers E' (ψ g : ℤ_[p]) : OE E') : Ql p) = sQ ψ g :=
  rfl

theorem sQ_norm {H : Type} [Group H] (ψ : H →* ℤ_[p]ˣ) (g : H) : ‖sQ ψ g‖ = 1 := by
  unfold sQ
  rw [PadicAlgCl.norm_extends, ← PadicInt.norm_def]
  exact PadicInt.isUnit_iff.1 (ψ g).isUnit

theorem sQ_zpow {H : Type} [Group H] (ψ : H →* ℤ_[p]ˣ) (g : H) (n : ℤ) :
    sQ ψ g ^ n = sQ (ψ ^ n) g := by
  have := congrArg Units.val (map_zpow (NormFunctor.MonomialWeightParts.unitHom (algebraMap ℚ_[p] (Ql p))).toHomUnits (ψ g) n)
  rw [Units.val_zpow_eq_zpow_val] at this
  exact this.symm

theorem normal_gal_normalClosure (K : Fld) : (Gal (IntermediateField.normalClosure ℚ K Qb)).Normal := by
  unfold CharactersWithLocalConditions.Gal
  exact (InfiniteGalois.normal_iff_isGalois _).2 (IsGalois.normalClosure ℚ K Qb)

theorem fd_all (P : ℕ → Fld → Prop) (hP : ∀ i M M', M ≤ M' → P i M → P i M') (n : ℕ)
    (h : ∀ i ≤ n, ∃ M : Fld, FiniteDimensional ℚ M ∧ P i M) : ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ i ≤ n, P i M := by
  induction n with
  | zero =>
    obtain ⟨M, hM, hP0⟩ := h 0 le_rfl
    exact ⟨M, hM, fun i hi => by rw [Nat.le_zero.1 hi]; exact hP0⟩
  | succ n ih =>
    obtain ⟨M1, f1, h1⟩ := ih fun i hi => h i (by omega)
    obtain ⟨M2, f2, h2⟩ := h (n + 1) le_rfl
    refine ⟨M1 ⊔ M2, inferInstance, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i (n + 1) with hi' | hi'
    · exact hP i _ _ le_sup_left (h1 i (by omega))
    · rw [show i = n + 1 by omega]; exact hP _ _ _ le_sup_right h2

theorem gen_one {m : ℕ} {F : Fld} (R : Rep m (Ol p)) (hR : IsRep (Gal F) R) : (AutomorphyLiftingStatement.gen R 1).val = 1 := by
  have h1 := hR.1 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h1
  have : R 1 = 1 := by
    have := congrArg (fun x => (R 1)⁻¹ * x) h1
    simpa using this.symm
  unfold AutomorphyLiftingStatement.gen
  rw [this, map_one]
  rfl

theorem gen_mul {m : ℕ} {F : Fld} (R : Rep m (Ol p)) (hR : IsRep (Gal F) R) {g h : G} (hg : g ∈ Gal F) (hh : h ∈ Gal F) :
    (AutomorphyLiftingStatement.gen R (g * h)).val = (AutomorphyLiftingStatement.gen R g).val * (AutomorphyLiftingStatement.gen R h).val := by
  unfold AutomorphyLiftingStatement.gen
  rw [hR.1 g hg h hh, map_mul]
  rfl

theorem norm_le_one_of_mem_padicAlgClosureIntegers {x : Ql p} (h : x ∈ Ol p) : ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe] at h; exact h

theorem gen_norm {m : ℕ} (R : Rep m (Ol p)) (g : G) (i i' : Fin m) : ‖(AutomorphyLiftingStatement.gen R g).val i i'‖ ≤ 1 :=
  norm_le_one_of_mem_padicAlgClosureIntegers ((R g).val i i').2

theorem rep_near {F : Fld} {m : ℕ} (R : Rep m (Ol p)) (hR : IsRep (Gal F) R) (L : ℕ) :
    ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ h ∈ Gal F, h ∈ Gal M → ∀ i i',
      Cg p L ((AutomorphyLiftingStatement.gen R h).val i i') ((1 : Matrix (Fin m) (Fin m) (Ql p)) i i') := by
  have hc := hR.2 1 (one_mem _)
  have hε : (0 : ℝ) < ‖(p : Ql p)‖ ^ L := pow_pos (norm_pos_iff.2 LocalLiftingRing.l_ne) _
  have ev : ∀ᶠ g in 𝓝[(Gal F : Set G)] 1, ∀ i i', dist ((AutomorphyLiftingStatement.gen R g).val i i') ((AutomorphyLiftingStatement.gen R 1).val i i') < ‖(p : Ql p)‖ ^ L := by
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro i'
    have t := ((continuous_id.matrix_elem i i').tendsto _).comp hc
    exact Metric.tendsto_nhds.1 t _ hε
  obtain ⟨u, hu, h1u, hsub⟩ := mem_nhdsWithin.1 ev
  obtain ⟨E, fE, hE⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb u).1 (hu.mem_nhds h1u)
  refine ⟨E, fE, fun h hF hM i i' => ?_⟩
  have := hsub ⟨hE hM, hF⟩ i i'
  rw [dist_eq_norm, gen_one R hR] at this
  exact this.le

theorem tr_near {F : Fld} {m : ℕ} (R : Rep m (Ol p)) (hR : IsRep (Gal F) R) (L : ℕ) :
    ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ g ∈ Gal F, ∀ h ∈ Gal F, h ∈ Gal M →
      Cg p L (AutomorphyLiftingStatement.gen R (g * h)).val.trace (AutomorphyLiftingStatement.gen R g).val.trace := by
  obtain ⟨M, fM, hM⟩ := rep_near R hR L
  refine ⟨M, fM, fun g hg h hh hhM => ?_⟩
  rw [gen_mul R hR hg hh]
  unfold Cg
  have e : ((AutomorphyLiftingStatement.gen R g).val * (AutomorphyLiftingStatement.gen R h).val).trace - (AutomorphyLiftingStatement.gen R g).val.trace =
      ((AutomorphyLiftingStatement.gen R g).val * ((AutomorphyLiftingStatement.gen R h).val - 1)).trace := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_one]
  rw [e]
  unfold Matrix.trace
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro i _
  simp only [Matrix.diag, Matrix.mul_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro k _
  rw [norm_mul]
  have := hM h hh hhM k i
  unfold Cg at this
  exact (mul_le_of_le_one_left (norm_nonneg _) (gen_norm R g i k)).trans (by simpa [Matrix.sub_apply] using this)

end TraceCongruenceNearness
end NormFunctor
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor
namespace JaC
variable {p : ℕ} [Fact p.Prime]
open WeightedShifting TraceCongruenceNearness

theorem gal_le {K K' : Fld} (h : K ≤ K') : Gal K' ≤ Gal K := IntermediateField.fixingSubgroup_le h

def twist {F : Fld} (E' : Cf p) (χ : G →* ℤ_[p]ˣ) (j : ℤ) (τ : ↥(Gal F) → OE E') : ↥(Gal F) → OE E' :=
  fun g => padicIntToCoeffIntegers E' ((χ (g : G) ^ j : ℤ_[p]ˣ) : ℤ_[p]) * τ g

theorem tw_coe {F : Fld} (E' : Cf p) (χ : G →* ℤ_[p]ˣ) (j : ℤ) (τ : ↥(Gal F) → OE E') (g : ↥(Gal F)) :
    ((twist E' χ j τ g : OE E') : Ql p) = sQ χ (g : G) ^ j * τ g := by
  unfold twist
  rw [Subring.coe_mul, sQ_zpow]
  unfold sQ
  rw [MonoidHom.zpow_apply]
  rfl

theorem sQ_pow_norm (χ : G →* ℤ_[p]ˣ) (g : G) (j : ℤ) : ‖sQ χ g ^ j‖ = 1 := by
  rw [norm_zpow, sQ_norm, one_zpow]

theorem tw_idN {F : Fld} {E' : Cf p} {N K : ℕ} (χ : G →* ℤ_[p]ˣ) (j : ℤ) (τ : ↥(Gal F) → OE E') (h : IdN N K τ) :
    IdN N K (twist E' χ j τ) :=
  MonomialWeightParts.idN_twist ((χ.comp (Gal F).subtype) ^ j) τ (fun g => padicIntToCoeffIntegers E' ((χ (g : G) ^ j : ℤ_[p]ˣ) : ℤ_[p]))
    (fun g => by unfold sQ; rw [MonoidHom.zpow_apply]; rfl) h

theorem tw_right {F : Fld} {E' : Cf p} {K : ℕ} (χ : G →* ℤ_[p]ˣ)
    (hχ : ∀ L : ℕ, ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ g ∈ Gal M, Cg p L (sQ χ g) 1) (j : ℤ) (τ : ↥(Gal F) → OE E')
    (hτ : ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ g g' : ↥(Gal F), ((g⁻¹ * g' : ↥(Gal F)) : G) ∈ Gal M → Cg p K (τ g) (τ g')) :
    ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ g k : ↥(Gal F), (k : G) ∈ Gal M →
      Cg p K (twist E' χ j τ (g * k)) (twist E' χ j τ g) := by
  obtain ⟨M1, f1, h1⟩ := hτ
  obtain ⟨M2, f2, h2⟩ := hχ K
  refine ⟨M1 ⊔ M2, inferInstance, fun g k hk => ?_⟩
  have hk1 : (k : G) ∈ Gal M1 := gal_le le_sup_left hk
  have hk2 : (k : G) ∈ Gal M2 := gal_le le_sup_right hk
  rw [tw_coe, tw_coe]
  have e1 : sQ χ ((g * k : ↥(Gal F)) : G) ^ j = sQ χ g ^ j * sQ χ k ^ j := by
    rw [Subgroup.coe_mul, CongruenceTwistCharacter.sQ_mul, mul_zpow]
  have c1 : Cg p K (sQ χ k ^ j) 1 := by
    simpa using cg_zpow (h2 _ hk2) (sQ_norm _ _) (by simp) j
  have c2 : Cg p K (τ (g * k)) (τ g) := CongruenceTwistCharacter.cg_symm (h1 g (g * k) (by rw [inv_mul_cancel_left]; exact hk1))
  rw [e1, mul_assoc]
  apply CongruenceTwistCharacter.cg_mul_left _ (sQ_pow_norm χ _ j).le
  simpa using cg_mul c1 c2 (sQ_pow_norm χ _ j).le (LocalLiftingRing.nle _)

theorem tw_left {F : Fld} {E' : Cf p} {K : ℕ} (χ : G →* ℤ_[p]ˣ)
    (hχ : ∀ L : ℕ, ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ g ∈ Gal M, Cg p L (sQ χ g) 1) (j : ℤ) (τ : ↥(Gal F) → OE E')
    (hτ : ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ g g' : ↥(Gal F), ((g⁻¹ * g' : ↥(Gal F)) : G) ∈ Gal M → Cg p K (τ g) (τ g')) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g h : ↥(Gal F), (g : G) ∈ Gal N →
      Cg p K (twist E' χ j τ (g * h)) (twist E' χ j τ h) := by
  obtain ⟨M, fM, hM⟩ := tw_right χ hχ j τ hτ
  refine ⟨IntermediateField.normalClosure ℚ M Qb, inferInstance, fun g h hg => ?_⟩
  have hc : ((h⁻¹ * g * h : ↥(Gal F)) : G) ∈ Gal M := by
    have := (normal_gal_normalClosure M).conj_mem _ hg ((h : G)⁻¹)
    rw [inv_inv] at this
    have e : ((h⁻¹ * g * h : ↥(Gal F)) : G) = (h : G)⁻¹ * g * h := by simp
    rw [e]
    exact gal_le (IntermediateField.le_normalClosure M) this
  have := hM h (h⁻¹ * g * h) hc
  rwa [show h * (h⁻¹ * g * h) = g * h by group] at this

theorem twist_mul_congr_of_mem_inertia {F : Fld} [NumberField F] {E' : Cf p} {K N : ℕ} (χ : G →* ℤ_[p]ˣ) (hχ : IsCyc F χ) (j : ℤ)
    (τ : ↥(Gal F) → OE E') {J : Type} (r : J → Rep N (Ol p)) (hr : ∀ i, IsRep (Gal F) (r i))
    (hτ : ∀ y : ↥(Gal F) →₀ ℤ_[p], (∀ i, (y.sum fun g a => a • (AutomorphyLiftingStatement.gen (r i) g).val.trace) = 0) →
      Cg p K (y.sum fun g a => a • (τ g : Ql p)) 0)
    (P : Ideal Zb) (hP : P.IsMaximal) (hp : (p : Zb) ∉ P) (hU : ∀ i, ∀ g ∈ Ine P ⊓ Gal F, r i g = 1)
    (g h : ↥(Gal F)) (hg : (g : G) ∈ Ine P) : Cg p K (twist E' χ j τ (g * h)) (twist E' χ j τ h) := by
  let y : ↥(Gal F) →₀ ℤ_[p] := Finsupp.single (g * h) 1 - Finsupp.single h 1
  have hs : ∀ f : ↥(Gal F) → Ql p, (y.sum fun g a => a • f g) = f (g * h) - f h := by
    intro f
    simp only [y]
    rw [Finsupp.sum_sub_index (fun _ _ _ => sub_smul _ _ _)]
    simp only [Finsupp.sum_single_index, zero_smul, one_smul]
  have c := hτ y fun i => by
    rw [hs, Subgroup.coe_mul, gen_mul (r i) (hr i) g.2 h.2]
    have : (AutomorphyLiftingStatement.gen (r i) (g : G)).val = 1 := by
      unfold AutomorphyLiftingStatement.gen
      rw [hU i g ⟨hg, g.2⟩, map_one]
      rfl
    rw [this, one_mul, sub_self]
  rw [hs] at c
  have c' : Cg p K (τ (g * h)) (τ h) := by
    unfold Cg at c ⊢
    simpa using c
  have hχg : sQ χ (g : G) = 1 := by
    unfold sQ
    rw [hχ.unr P hP hp g hg]
    simp
  rw [tw_coe, tw_coe, Subgroup.coe_mul, CongruenceTwistCharacter.sQ_mul, hχg, one_mul]
  exact CongruenceTwistCharacter.cg_mul_left c' (sQ_pow_norm χ _ j).le

theorem tw_frob {F : Fld} [NumberField F] [IsCMField F] {E' : Cf p} {K m : ℕ} (χ : G →* ℤ_[p]ˣ) (hχ : IsCyc F χ) (j : ℤ)
    (τ : ↥(Gal F) → OE E') (w : Pl F) (P : Ideal Zb) (φ : G) (hφ : IsFrob F P φ) (hw : (p : 𝓞 F) ∉ w.asIdeal)
    (hO : TameTaylorWilesSystems.Ov w P) (u : (FramedDeformation.Trc E' K)ˣ) (hu : (u : FramedDeformation.Trc E' K) = (Ideal.absNorm w.asIdeal : ℕ)) (k : ℕ)
    (A B : FramedDeformation.Trc E' K)
    (hτ : NormFunctor.mkT E' K (τ ((⟨φ, hφ.1⟩ : ↥(Gal F))⁻¹ ^ k)) =
      ((u ^ ((k : ℤ) * ((m : ℤ) + j)) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) * A + ((u ^ (-((k : ℤ) * j)) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) * B) :
    NormFunctor.mkT E' K (twist E' χ j τ ⟨φ⁻¹ ^ k, pow_mem (inv_mem hφ.1) k⟩) =
      ((u ^ ((k : ℤ) * ((m : ℤ) + 2 * j)) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) * A + B := by
  have e1 : ((⟨φ, hφ.1⟩ : ↥(Gal F))⁻¹ ^ k) = ⟨φ⁻¹ ^ k, pow_mem (inv_mem hφ.1) k⟩ := Subtype.ext (by simp)
  have hq : ((χ φ⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = (Ideal.absNorm w.asIdeal : ℕ) := hχ.frob w P φ hw hO hφ
  set f : ℤ_[p] →+* FramedDeformation.Trc E' K := (NormFunctor.mkT E' K).comp (padicIntToCoeffIntegers E')
  have hu' : Units.map f.toMonoidHom (χ φ⁻¹) = u := Units.ext (by
    rw [Units.coe_map, hu]
    show f ((χ φ⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = _
    rw [hq, map_natCast])
  have hz : NormFunctor.mkT E' K (padicIntToCoeffIntegers E' ((χ ((⟨φ⁻¹ ^ k, pow_mem (inv_mem hφ.1) k⟩ : ↥(Gal F)) : G) ^ j : ℤ_[p]ˣ) : ℤ_[p])) =
      ((u ^ ((k : ℤ) * j) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) := by
    have e2 : (χ ((⟨φ⁻¹ ^ k, pow_mem (inv_mem hφ.1) k⟩ : ↥(Gal F)) : G) ^ j) = (χ φ⁻¹) ^ ((k : ℤ) * j) := by
      show χ (φ⁻¹ ^ k) ^ j = _
      rw [map_pow, zpow_mul, zpow_natCast]
    rw [e2, ← hu']
    exact congrArg Units.val (map_zpow (Units.map f.toMonoidHom) (χ φ⁻¹) ((k : ℤ) * j))
  unfold twist
  rw [map_mul, hz, ← e1, hτ]
  have x1 : u ^ ((k : ℤ) * j) * u ^ ((k : ℤ) * ((m : ℤ) + j)) = u ^ ((k : ℤ) * ((m : ℤ) + 2 * j)) := by
    rw [← zpow_add]; ring_nf
  have x2 : u ^ ((k : ℤ) * j) * u ^ (-((k : ℤ) * j)) = 1 := by rw [← zpow_add, add_neg_cancel, zpow_zero]
  rw [mul_add, ← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul, x1, x2, Units.val_one, one_mul]

end JaC
end NormFunctor
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor
namespace FrobeniusCongruence
variable {p : ℕ} [Fact p.Prime]
open WeightedShifting TraceCongruenceNearness

theorem n_mul {a b : Ql p} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
theorem n_add {a b : Ql p} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a + b‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
theorem n_sub {a b : Ql p} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a - b‖ ≤ 1 := by
  rw [sub_eq_add_neg]; exact n_add ha (by rwa [norm_neg])
theorem n_pow {a : Ql p} (ha : ‖a‖ ≤ 1) (n : ℕ) : ‖a ^ n‖ ≤ 1 := by
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha
theorem n_one : ‖(1 : Ql p)‖ ≤ 1 := by rw [norm_one]

theorem tr_norm {m : ℕ} (R : Rep m (Ol p)) (g : G) : ‖(AutomorphyLiftingStatement.gen R g).val.trace‖ ≤ 1 := by
  unfold Matrix.trace
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => gen_norm R g i i

theorem sH_eq {F : Fld} (χ : G →* ℤ_[p]ˣ) (g : ↥(Gal F)) : sQ (GaloisTraceStatements.sH F χ) g = sQ χ (g : G) ^ 2 := by
  unfold GaloisTraceStatements.sH
  rw [pow_two, pow_two]
  unfold sQ
  simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, Subgroup.coe_subtype, Units.val_mul, PadicInt.coe_mul, map_mul]

theorem p_notin {F : Fld} [NumberField F] [IsCMField F] {S : Finset (Pl F)} (hS : OkS p S) {w : Pl F} (hw : w ∉ S) :
    (p : 𝓞 F) ∉ w.asIdeal := fun h => hw (hS.2 h)

theorem p_notin_P {F : Fld} [NumberField F] {w : Pl F} {P : Ideal Zb} (hO : TameTaylorWilesSystems.Ov w P) (hw : (p : 𝓞 F) ∉ w.asIdeal) :
    (p : Zb) ∉ P := by
  intro h
  apply hw
  rw [← hO.2]
  show algebraMap (𝓞 F) Zb (p : 𝓞 F) ∈ P
  rw [map_natCast]; exact h

theorem sQ_frob {F : Fld} [NumberField F] (χ : G →* ℤ_[p]ˣ) (hχ : IsCyc F χ) (w : Pl F) (P : Ideal Zb) (φ : G)
    (hφ : IsFrob F P φ) (hw : (p : 𝓞 F) ∉ w.asIdeal) (hO : TameTaylorWilesSystems.Ov w P) :
    sQ χ φ⁻¹ = (Ideal.absNorm w.asIdeal : Ql p) := by
  unfold sQ
  rw [hχ.frob w P φ hw hO hφ]
  simp

theorem mem_placeSet_of_split_congruence {F : Fld} [NumberField F] [IsCMField F] (χ : G →* ℤ_[p]ˣ) (hχ : IsCyc F χ) (c L : ℕ) (hL : c + 1 ≤ L)
    (E₀ : Fld) (S : Finset (Pl F)) (w : Pl F) (P : Ideal Zb) (φ : G) (hφ : IsFrob F P φ) (hw : (p : 𝓞 F) ∉ w.asIdeal)
    (hO : TameTaylorWilesSystems.Ov w P) (hwS : w ∉ S) (hc : cP w ≠ w) (hs : UnitarySimilitudeShimura.SplitE E₀ w) (g : G) (hg : Cg p L (sQ χ g) (sQ χ φ⁻¹))
    (hn : ¬ Cg p (c + 1) (sQ χ g ^ 2) 1) : w ∈ ComparisonPlaces₃ p c E₀ S := by
  refine ⟨hwS, hc, hs, fun hd => hn ?_⟩
  have hq := sQ_frob χ hχ w P φ hφ hw hO
  have hq0 : Ideal.absNorm w.asIdeal ≠ 0 := fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have hq1 : 1 ≤ Ideal.absNorm w.asIdeal ^ 2 := Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ hq0)
  have h1 : Cg p (c + 1) (sQ χ φ⁻¹ ^ 2) 1 := by
    obtain ⟨k, hk⟩ := hd
    unfold Cg
    have e : sQ χ φ⁻¹ ^ 2 - 1 = ((Ideal.absNorm w.asIdeal ^ 2 - 1 : ℕ) : Ql p) := by
      rw [Nat.cast_sub hq1, Nat.cast_pow, Nat.cast_one, hq]
    rw [e, hk, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
    have hk1 : ‖(k : Ql p)‖ ≤ 1 := by
      have : ((k : Ol p) : Ql p) = (k : Ql p) := by simp
      rw [← this]; exact norm_le_one_of_mem_padicAlgClosureIntegers (k : Ol p).2
    exact mul_le_of_le_one_right (by positivity) hk1
  have h2 : Cg p (c + 1) (sQ χ g ^ 2) (sQ χ φ⁻¹ ^ 2) :=
    CongruenceTwistCharacter.cg_mono (cg_pow hg (sQ_norm χ g).le (sQ_norm χ _).le 2) hL
  exact CongruenceTwistCharacter.cg_trans h2 h1

theorem frob_cg {F : Fld} [NumberField F] [IsCMField F] {E E' : Cf p} {K m : ℕ} {S : Finset (Pl F)} (hm : 0 < m)
    (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K) (χ : G →* ℤ_[p]ˣ) (hχ : IsCyc F χ) (j : ℤ)
    (t : ↥(Gal F) → OE E') (w : Pl F) (P : Ideal Zb) (φ : G) (hφ : IsFrob F P φ) (hw : (p : 𝓞 F) ∉ w.asIdeal)
    (hO : TameTaylorWilesSystems.Ov w P)
    (ht : ∀ u : (FramedDeformation.Trc E' K)ˣ, (u : FramedDeformation.Trc E' K) = (Ideal.absNorm w.asIdeal : ℕ) →
      NormFunctor.mkT E' K (t ⟨φ⁻¹ ^ 1, pow_mem (inv_mem hφ.1) 1⟩) =
        ((u ^ (((1 : ℕ) : ℤ) * ((m : ℤ) + 2 * j)) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) *
          (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x w true)) ^ 1).trace +
        (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x (cP w) false)) ^ 1).trace)
    (a b : OE E') (ha : NormFunctor.mkT E' K a = xv x w true 1) (hb : NormFunctor.mkT E' K b = xv x (cP w) false 1) :
    Cg p K (t ⟨φ⁻¹, inv_mem hφ.1⟩) (sQ χ φ⁻¹ ^ ((m : ℤ) + 2 * j) * a + b) := by
  set f : ℤ_[p] →+* FramedDeformation.Trc E' K := (NormFunctor.mkT E' K).comp (padicIntToCoeffIntegers E')
  have hq : ((χ φ⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = (Ideal.absNorm w.asIdeal : ℕ) := hχ.frob w P φ hw hO hφ
  have hu : ((Units.map f.toMonoidHom (χ φ⁻¹) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) = (Ideal.absNorm w.asIdeal : ℕ) := by
    show f ((χ φ⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = _
    rw [hq, map_natCast]
  have h1 := ht _ hu
  have e : (⟨φ⁻¹ ^ 1, pow_mem (inv_mem hφ.1) 1⟩ : ↥(Gal F)) = ⟨φ⁻¹, inv_mem hφ.1⟩ := Subtype.ext (pow_one _)
  rw [e] at h1
  rw [pow_one, pow_one, cmpTr_holds _ m _ _ hm, cmpTr_holds _ m _ _ hm, ← ha, ← hb, Nat.cast_one, one_mul] at h1
  have h2 : ((Units.map f.toMonoidHom (χ φ⁻¹) ^ ((m : ℤ) + 2 * j) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) =
      NormFunctor.mkT E' K (padicIntToCoeffIntegers E' ((χ φ⁻¹ ^ ((m : ℤ) + 2 * j) : ℤ_[p]ˣ) : ℤ_[p])) :=
    (congrArg Units.val (map_zpow (Units.map f.toMonoidHom) (χ φ⁻¹) ((m : ℤ) + 2 * j))).symm
  have h3 : NormFunctor.mkT E' K (t ⟨φ⁻¹, inv_mem hφ.1⟩) =
      NormFunctor.mkT E' K (padicIntToCoeffIntegers E' ((χ φ⁻¹ ^ ((m : ℤ) + 2 * j) : ℤ_[p]ˣ) : ℤ_[p]) * a + b) := by
    rw [h1, h2, map_add, map_mul]
  have h4 := cg_of_mkT h3
  have h5 : ((padicIntToCoeffIntegers E' ((χ φ⁻¹ ^ ((m : ℤ) + 2 * j) : ℤ_[p]ˣ) : ℤ_[p]) : OE E') : Ql p) = sQ χ φ⁻¹ ^ ((m : ℤ) + 2 * j) := by
    rw [sQ_zpow]
    unfold sQ
    rw [MonoidHom.zpow_apply]
    rfl
  rwa [Subring.coe_add, Subring.coe_mul, h5] at h4

end FrobeniusCongruence
end NormFunctor
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor
namespace ThreeTermTraceCongruence
variable {p : ℕ} [Fact p.Prime]
open WeightedShifting TraceCongruenceNearness FrobeniusCongruence CongruenceTwistCharacter

theorem near {F : Fld} [NumberField F] [IsCMField F] (hA : FrobAp) {E₀ : Fld} (hB : UnitarySimilitudeShimura.Base F E₀) {E' : Cf p}
    {K L M m : ℕ} (S : Finset (Pl F)) (χ : G →* ℤ_[p]ˣ) (R' R₂ : Rep m (Ol p)) (t : ℕ → ↥(Gal F) → OE E')
    (Mt Mc M1 M2 : Fld) [FiniteDimensional ℚ Mt] [FiniteDimensional ℚ Mc] [FiniteDimensional ℚ M1] [FiniteDimensional ℚ M2]
    (ht : ∀ i ≤ 2 * m + 1, ∀ g k : ↥(Gal F), (k : G) ∈ Gal Mt → Cg p K (t i (g * k)) (t i g))
    (hc : ∀ g ∈ Gal Mc, Cg p L (sQ χ g) 1)
    (h1 : ∀ g ∈ Gal F, ∀ h ∈ Gal F, h ∈ Gal M1 → Cg p M (AutomorphyLiftingStatement.gen R' (g * h)).val.trace (AutomorphyLiftingStatement.gen R' g).val.trace)
    (h2 : ∀ g ∈ Gal F, ∀ h ∈ Gal F, h ∈ Gal M2 → Cg p M (AutomorphyLiftingStatement.gen R₂ (g * h)).val.trace (AutomorphyLiftingStatement.gen R₂ g).val.trace)
    (g : ↥(Gal F)) : ∃ (w : Pl F) (P : Ideal Zb) (φ : G) (hφ : IsFrob F P φ), w ∉ S ∧ cP w ≠ w ∧ UnitarySimilitudeShimura.SplitE E₀ w ∧
      TameTaylorWilesSystems.Ov w P ∧ (∀ i ≤ 2 * m + 1, Cg p K (t i g) (t i ⟨φ⁻¹, inv_mem hφ.1⟩)) ∧ Cg p L (sQ χ (g : G)) (sQ χ φ⁻¹) ∧
      Cg p M (AutomorphyLiftingStatement.gen R' (g : G)).val.trace (AutomorphyLiftingStatement.gen R' φ⁻¹).val.trace ∧
      Cg p M (AutomorphyLiftingStatement.gen R₂ (g : G)).val.trace (AutomorphyLiftingStatement.gen R₂ φ⁻¹).val.trace := by
  obtain ⟨w, P, φ, hw, -, hcw, hs, -, hO, hφ, hg⟩ := hA F E₀ (Mt ⊔ Mc ⊔ M1 ⊔ M2) S g hB inferInstance g.2
  have gt : φ * g ∈ Gal Mt := JaC.gal_le (le_sup_left.trans (le_sup_left.trans le_sup_left)) hg
  have gc : φ * g ∈ Gal Mc := JaC.gal_le (le_sup_right.trans (le_sup_left.trans le_sup_left)) hg
  have g1 : φ * g ∈ Gal M1 := JaC.gal_le (le_sup_right.trans le_sup_left) hg
  have g2 : φ * g ∈ Gal M2 := JaC.gal_le le_sup_right hg
  have gF : φ * g ∈ Gal F := mul_mem hφ.1 g.2
  have e : g = ⟨φ⁻¹, inv_mem hφ.1⟩ * ⟨φ * g, gF⟩ := Subtype.ext (by simp)
  have eG : (g : G) = φ⁻¹ * (φ * g) := by group
  refine ⟨w, P, φ, hφ, hw, hcw, hs, hO, fun i hi => ?_, ?_, ?_, ?_⟩
  · rw [e]; exact ht i hi _ _ gt
  · rw [eG, sQ_mul]
    simpa using cg_mul_left (hc _ gc) (TraceCongruenceNearness.sQ_norm χ φ⁻¹).le
  · rw [eG]; exact h1 _ (inv_mem hφ.1) _ gF g1
  · rw [eG]; exact h2 _ (inv_mem hφ.1) _ gF g2

theorem nrm_t {E' : Cf p} (o : OE E') : ‖(o : Ql p)‖ ≤ 1 := LocalLiftingRing.nle o
theorem nrm_s (χ : G →* ℤ_[p]ˣ) (g : G) : ‖sQ χ g‖ ≤ 1 := (TraceCongruenceNearness.sQ_norm χ g).le
theorem nrm_z (χ : G →* ℤ_[p]ˣ) (g : G) (j : ℤ) : ‖sQ χ g ^ j‖ ≤ 1 := (JaC.sQ_pow_norm χ g j).le

theorem three {K : ℕ} (s s' c a b t0 ti t1 : Ql p) (i : ℕ) (hs : Cg p K s s') (ns : ‖s‖ ≤ 1) (ns' : ‖s'‖ ≤ 1)
    (nc : ‖c‖ ≤ 1) (na : ‖a‖ ≤ 1) (nb : ‖b‖ ≤ 1) (n0 : ‖t0‖ ≤ 1) (ni : ‖ti‖ ≤ 1) (n1 : ‖t1‖ ≤ 1)
    (h0 : Cg p K t0 (c * s' ^ 0 * a + b)) (hi : Cg p K ti (c * s' ^ i * a + b)) (h1 : Cg p K t1 (c * s' ^ 1 * a + b)) :
    Cg p K ((1 - s) * (t0 - ti)) ((1 - s ^ i) * (t0 - t1)) := by
  have nf : ∀ k, ‖c * s' ^ k * a + b‖ ≤ 1 := fun k => n_add (n_mul (n_mul nc (n_pow ns' k)) na) nb
  have x1 : Cg p K ((1 - s) * (t0 - ti)) ((1 - s') * ((c * s' ^ 0 * a + b) - (c * s' ^ i * a + b))) :=
    cg_mul (cg_sub (cg_refl K 1) hs) (cg_sub h0 hi) (n_sub n_one ns) (n_sub (nf 0) (nf i))
  have x2 : Cg p K ((1 - s' ^ i) * ((c * s' ^ 0 * a + b) - (c * s' ^ 1 * a + b))) ((1 - s ^ i) * (t0 - t1)) :=
    cg_mul (cg_sub (cg_refl K 1) (cg_symm (cg_pow hs ns ns' i))) (cg_sub (cg_symm h0) (cg_symm h1))
      (n_sub n_one (n_pow ns' i)) (n_sub n0 n1)
  have e : (1 - s') * ((c * s' ^ 0 * a + b) - (c * s' ^ i * a + b)) =
      (1 - s' ^ i) * ((c * s' ^ 0 * a + b) - (c * s' ^ 1 * a + b)) := by ring
  rw [e] at x1
  exact cg_trans x1 x2

theorem trace_congruence_of_frobenius_approx {F : Fld} [NumberField F] [IsCMField F] (hA : FrobAp) {E₀ : Fld} (hB : UnitarySimilitudeShimura.Base F E₀) {E E' : Cf p}
    {K m c M : ℕ} {S : Finset (Pl F)} (hS : OkS p S) (j₀ : ℤ) (x : MvPolynomial (IxG m S) (OE E) →+* FramedDeformation.Trc E' K)
    (χ : G →* ℤ_[p]ˣ) (hχ : IsCyc F χ) (R' R₂ : Rep m (Ol p)) (hR' : IsRep (Gal F) R') (hR₂ : IsRep (Gal F) R₂)
    (hN1 : HeckeValuesNearTrace E₀ c M x true R') (hN2 : HeckeValuesNearTrace E₀ c M x false R₂) (t : ℕ → ↥(Gal F) → OE E')
    (hfr : ∀ (w : Pl F) (P : Ideal Zb) (φ : G) (hφ : IsFrob F P φ), w ∉ S → UnitarySimilitudeShimura.SplitE E₀ w → TameTaylorWilesSystems.Ov w P →
      ∀ a b : OE E', NormFunctor.mkT E' K a = xv x w true 1 → NormFunctor.mkT E' K b = xv x (cP w) false 1 →
      ∀ i ≤ 2 * m + 1, Cg p K (t i ⟨φ⁻¹, inv_mem hφ.1⟩)
        (sQ χ φ⁻¹ ^ ((m : ℤ) + 2 * j₀) * (sQ χ φ⁻¹ ^ 2) ^ i * a + b))
    (hsm : ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ i ≤ 2 * m + 1, ∀ g k : ↥(Gal F), (k : G) ∈ Gal M →
      Cg p K (t i (g * k)) (t i g)) :
    (∀ i ≤ 2 * m + 1, ∀ g, Cg p K ((1 - sQ (GaloisTraceStatements.sH F χ) g) * ((t 0 g : Ql p) - t i g))
      ((1 - sQ (GaloisTraceStatements.sH F χ) g ^ i) * ((t 0 g : Ql p) - t 1 g))) ∧
    (∀ g, ¬ Cg p (c + 1) (sQ (GaloisTraceStatements.sH F χ) g) 1 → ∃ α β : Ql p,
      Cg p M α (sQ χ (g : G) ^ ((m : ℤ) + 2 * j₀) * (AutomorphyLiftingStatement.gen R' (g : G)).val.trace) ∧
      Cg p M β (AutomorphyLiftingStatement.gen R₂ (g : G)).val.trace ∧ ∀ i ≤ 1, Cg p K (t i g) (β + sQ (GaloisTraceStatements.sH F χ) g ^ i * α)) := by
  obtain ⟨Mt, ft, ht⟩ := hsm
  obtain ⟨Mc, fc, hc⟩ := hχ.lc (K + M + c + 1)
  obtain ⟨M1, f1, h1⟩ := tr_near R' hR' M
  obtain ⟨M2, f2, h2⟩ := tr_near R₂ hR₂ M
  have nr := near hA hB S χ R' R₂ t Mt Mc M1 M2 ht hc h1 h2
  constructor
  · intro i hi g
    obtain ⟨w, P, φ, hφ, hw, -, hs, hO, htg, hcg, -, -⟩ := nr g
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (xv x w true 1)
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (xv x (cP w) false 1)
    have hf := hfr w P φ hφ hw hs hO a b ha hb
    rw [sH_eq]
    have hs2 : Cg p K (sQ χ (g : G) ^ 2) (sQ χ φ⁻¹ ^ 2) := cg_mono (cg_pow hcg (nrm_s _ _) (nrm_s _ _) 2) (by omega)
    exact three _ _ _ _ _ _ _ _ i hs2 (n_pow (nrm_s _ _) 2) (n_pow (nrm_s _ _) 2) (nrm_z _ _ _) (nrm_t a) (nrm_t b) (nrm_t _)
      (nrm_t _) (nrm_t _) (cg_trans (htg 0 (by omega)) (hf 0 (by omega))) (cg_trans (htg i hi) (hf i hi))
      (cg_trans (htg 1 (by omega)) (hf 1 (by omega)))
  · intro g hg
    obtain ⟨w, P, φ, hφ, hw, hcw, hs, hO, htg, hcg, hr1, hr2⟩ := nr g
    have hpw := p_notin hS hw
    have hW : w ∈ ComparisonPlaces₃ p c E₀ S := mem_placeSet_of_split_congruence χ hχ c (K + M + c + 1) (by omega) E₀ S w P φ hφ hpw hO hw hcw hs g hcg
      (by rwa [← sH_eq])
    obtain ⟨o, ho1, ho2⟩ := hN1 w hW P φ hO hφ
    obtain ⟨o₂, ho3, ho4⟩ := hN2 w hW P φ hO hφ
    have ho1' : NormFunctor.mkT E' K o = xv x w true 1 := by simpa using ho1
    have ho3' : NormFunctor.mkT E' K o₂ = xv x (cP w) false 1 := by simpa using ho3
    have hf := hfr w P φ hφ hw hs hO o o₂ ho1' ho3'
    refine ⟨sQ χ φ⁻¹ ^ ((m : ℤ) + 2 * j₀) * o, o₂, ?_, ?_, fun i hi => ?_⟩
    · have z := cg_zpow (cg_symm (cg_mono hcg (by omega : M ≤ K + M + c + 1))) (TraceCongruenceNearness.sQ_norm χ _) (TraceCongruenceNearness.sQ_norm χ _)
        ((m : ℤ) + 2 * j₀)
      exact cg_mul z (cg_trans ho2 (cg_symm hr1)) (nrm_z _ _ _) (tr_norm R' _)
    · exact cg_trans ho4 (cg_symm hr2)
    · rw [sH_eq]
      have hs2 : Cg p K (sQ χ φ⁻¹ ^ 2) (sQ χ (g : G) ^ 2) :=
        cg_mono (cg_pow (cg_symm hcg) (nrm_s _ _) (nrm_s _ _) 2) (by omega)
      refine cg_trans (cg_trans (htg i (by omega)) (hf i (by omega))) ?_
      rw [show sQ χ φ⁻¹ ^ ((m : ℤ) + 2 * j₀) * (sQ χ φ⁻¹ ^ 2) ^ i * (o : Ql p) + o₂ =
        o₂ + (sQ χ φ⁻¹ ^ 2) ^ i * (sQ χ φ⁻¹ ^ ((m : ℤ) + 2 * j₀) * o) by ring]
      exact cg_add (cg_refl K _) (cg_mul (cg_pow hs2 (n_pow (nrm_s _ _) 2) (n_pow (nrm_s _ _) 2) i) (cg_refl K _)
        (n_pow (n_pow (nrm_s _ _) 2) i) (n_mul (nrm_z _ _ _) (nrm_t o)))

end ThreeTermTraceCongruence
end NormFunctor
namespace WeightedShifting

theorem galTOf_holds : GaloisTraceStatements.GalTOf := by
  intro hA hO m F _ _ p _ ι E₀ E R' R₂ χ c j₀ M K S E' hE x J hJ Xf hm hB hEf hχ hR' hR₂ hint hS hX hU hKill hN1 hN2
  have h0 : ∀ i : ℕ, i ≤ 2 * m + 1 → ∃ τ : ↥(Gal F) → OE E', IdN (2 * m) K τ ∧
      (∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ g g' : ↥(Gal F), ((g⁻¹ * g' : ↥(Gal F)) : G) ∈ Gal M → Cg p K (τ g) (τ g')) ∧
      (∀ y : ↥(Gal F) →₀ ℤ_[p], (∀ l, (y.sum fun g a => a • (AutomorphyLiftingStatement.gen (Xf (j₀ + i) l).r g).val.trace) = 0) →
        Cg p K (y.sum fun g a => a • (τ g : Ql p)) 0) ∧
      ∀ (w : Pl F) (P : Ideal Zb) (φ : ↥(Gal F)) (u : (FramedDeformation.Trc E' K)ˣ) (k : ℕ), w ∉ S → UnitarySimilitudeShimura.SplitE E₀ w → TameTaylorWilesSystems.Ov w P →
        IsFrob F P φ → (u : FramedDeformation.Trc E' K) = (Ideal.absNorm w.asIdeal : ℕ) → NormFunctor.mkT E' K (τ (φ⁻¹ ^ k)) =
          (u ^ ((k : ℤ) * ((m : ℤ) + (j₀ + i))) : (FramedDeformation.Trc E' K)ˣ) *
            (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x w true)) ^ k).trace +
          (u ^ (-((k : ℤ) * (j₀ + i))) : (FramedDeformation.Trc E' K)ˣ) *
            (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x (cP w) false)) ^ k).trace := by
    intro i hi
    have := hJ (j₀ + i)
    exact hO m F p ι E₀ S E E' hE K x (J (j₀ + i)) (Xf (j₀ + i)) (j₀ + i) hm hB hEf hS hX
      (hKill _ (by omega) (by omega))
  choose! τ hτ using h0
  set t : ℕ → ↥(Gal F) → OE E' := fun i => NormFunctor.JaC.twist E' χ (j₀ + i) (τ i) with ht
  have hfrob : ∀ i ≤ 2 * m + 1, ∀ (w : Pl F) (P : Ideal Zb) (φ : G) (hφ : IsFrob F P φ) (u : (FramedDeformation.Trc E' K)ˣ) (k : ℕ),
      w ∉ S → UnitarySimilitudeShimura.SplitE E₀ w → TameTaylorWilesSystems.Ov w P → (u : FramedDeformation.Trc E' K) = (Ideal.absNorm w.asIdeal : ℕ) →
      NormFunctor.mkT E' K (t i ⟨φ⁻¹ ^ k, pow_mem (inv_mem hφ.1) k⟩) =
        ((u ^ ((k : ℤ) * ((m : ℤ) + 2 * (j₀ + i))) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) *
          (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x w true)) ^ k).trace +
        (companionMatrix₂ m (UnitarySimilitudeShimura.hpoly m (Ideal.absNorm w.asIdeal) (xv x (cP w) false)) ^ k).trace :=
    fun i hi w P φ hφ u k hw hs hO' hu =>
      NormFunctor.JaC.tw_frob χ hχ (j₀ + i) (τ i) w P φ hφ (NormFunctor.FrobeniusCongruence.p_notin hS hw) hO' u hu k _ _
        ((hτ i hi).2.2.2 w P ⟨φ, hφ.1⟩ u k hw hs hO' hφ hu)
  have hfr : ∀ (w : Pl F) (P : Ideal Zb) (φ : G) (hφ : IsFrob F P φ), w ∉ S → UnitarySimilitudeShimura.SplitE E₀ w → TameTaylorWilesSystems.Ov w P →
      ∀ a b : OE E', NormFunctor.mkT E' K a = xv x w true 1 → NormFunctor.mkT E' K b = xv x (cP w) false 1 →
      ∀ i ≤ 2 * m + 1, Cg p K (t i ⟨φ⁻¹, inv_mem hφ.1⟩)
        (sQ χ φ⁻¹ ^ ((m : ℤ) + 2 * j₀) * (sQ χ φ⁻¹ ^ 2) ^ i * a + b) := by
    intro w P φ hφ hw hs hO' a b ha hb i hi
    have h1 := NormFunctor.FrobeniusCongruence.frob_cg hm x χ hχ (j₀ + i) (t i) w P φ hφ (NormFunctor.FrobeniusCongruence.p_notin hS hw) hO'
      (fun u hu => hfrob i hi w P φ hφ u 1 hw hs hO' hu) a b ha hb
    have hne : sQ χ φ⁻¹ ≠ 0 := fun h => by have := NormFunctor.TraceCongruenceNearness.sQ_norm χ φ⁻¹; rw [h, norm_zero] at this; exact zero_ne_one this
    have e : (m : ℤ) + 2 * (j₀ + i) = ((m : ℤ) + 2 * j₀) + ((2 * i : ℕ) : ℤ) := by push_cast; ring
    rwa [e, zpow_add₀ hne, zpow_natCast, pow_mul] at h1
  have hsm : ∃ M : Fld, FiniteDimensional ℚ M ∧ ∀ i ≤ 2 * m + 1, ∀ g k : ↥(Gal F), (k : G) ∈ Gal M →
      Cg p K (t i (g * k)) (t i g) :=
    NormFunctor.TraceCongruenceNearness.fd_all (fun i M => ∀ g k : ↥(Gal F), (k : G) ∈ Gal M → Cg p K (t i (g * k)) (t i g))
      (fun i M M' hM h g k hk => h g k (NormFunctor.JaC.gal_le hM hk)) _
      (fun i hi => NormFunctor.JaC.tw_right χ hχ.lc (j₀ + i) (τ i) (hτ i hi).2.1)
  have cl := NormFunctor.ThreeTermTraceCongruence.trace_congruence_of_frobenius_approx hA hB hS j₀ x χ hχ R' R₂ hR' hR₂ hN1 hN2 t hfr hsm
  refine ⟨t, fun i hi => NormFunctor.JaC.tw_idN χ (j₀ + i) (τ i) (hτ i hi).1, cl.1, cl.2, ?_, ?_, ?_⟩
  · intro w P hw hO' g h hg i hi
    exact NormFunctor.JaC.twist_mul_congr_of_mem_inertia χ hχ (j₀ + i) (τ i) (fun k => (Xf (j₀ + i) k).r) (fun k => (Xf (j₀ + i) k).at'.1)
      (hτ i (by omega)).2.2.1 P hO'.1 (NormFunctor.FrobeniusCongruence.p_notin_P hO' (NormFunctor.FrobeniusCongruence.p_notin hS hw)) (fun k => hU _ k w P hw hO') g h hg
  · obtain ⟨N, fN, hN⟩ := NormFunctor.TraceCongruenceNearness.fd_all (fun i N => ∀ g h : ↥(Gal F), (g : G) ∈ Gal N → Cg p K (t i (g * h)) (t i h))
      (fun i M M' hM h g k hk => h g k (NormFunctor.JaC.gal_le hM hk)) 1
      (fun i hi => NormFunctor.JaC.tw_left χ hχ.lc (j₀ + i) (τ i) (hτ i (by omega)).2.1)
    exact ⟨N, fN, fun g h hg i hi => hN i hi g h hg⟩
  · intro w P φ hφ u k i hw hs hO' hu hi
    have e : (m : ℤ) + 2 * j₀ + 2 * i = (m : ℤ) + 2 * (j₀ + i) := by ring
    rw [e]
    exact hfrob i hi w P φ hφ u k hw hs hO' hu

end WeightedShifting
end
end
