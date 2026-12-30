import Gln.Reciprocity.RegularWeight.AutomorphicForms.IwahoriLevel.GaloisStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.MatricesFromTraces
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.SolubleDescent
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl)
open UnitaryLift (cP)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace AutomorphicCohomology
open WeightedShifting
namespace HeckeEigenvalueFrobeniusTrace

lemma esymm_one' {R : Type} [CommSemiring R] (s : Multiset R) : s.esymm 1 = s.sum := by
  simp [Multiset.esymm, Multiset.powersetCard_one]

theorem trB {F E₀ : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {N : ℕ}
    {S : Finset (Pl F)} (Y : GPt p ι E₀ N S) (hN : 0 < N) {w : Pl F} (hw : w ∉ S ∧ cP w ≠ w) (i : Fin (N + 1))
    (hi : (i : ℕ) = 1) (hs : UnitarySimilitudeShimura.SplitE E₀ w) {P : Ideal Zb} (hP : TameTaylorWilesSystems.Ov w P) {φ : G} (hφ : IsFrob F P φ) :
    ((Y.b (⟨w, hw.1, hw.2⟩, i) : Ol p) : Ql p) = (AutomorphyLiftingStatement.gen Y.r φ⁻¹).val.trace := by
  have hF := (Y.at'.2.2 w ⟨P, hP.1, hP.2.symm⟩ (by simpa using hw.1) hs).2 φ hφ
  have hE := Y.ev (⟨w, hw.1, hw.2⟩, i)
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  apply ι.injective
  have h2 : ∀ (q : Polynomial (Ql p)) n, ι (q.coeff n) = (q.map ι.toRingHom).coeff n := fun q n =>
    (Polynomial.coeff_map ι.toRingHom n).symm
  rw [Matrix.trace_eq_neg_charpoly_coeff, map_neg, h2, hF, hE.2, UnitaryTraceFormula.NormalizedHeckePolynomial, UnitaryTraceFormula.ev, hi]
  rw [show (Multiset.map (fun α => X - C ((SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α)) (Y.lam w)) =
    Multiset.map (fun a => X - C a) ((Y.lam w).map fun α => (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α) by
      rw [Multiset.map_map]; rfl]
  have hc : (Y.lam w).card = N := hE.1
  rw [Multiset.prod_X_sub_C_coeff _ (by simp [hc])]
  simp only [Multiset.card_map, hc, Fintype.card_fin]
  rw [show N - (N - 1) = 1 by omega, esymm_one', esymm_one', Multiset.sum_map_mul_left]
  have : (((1 * (N - 1) : ℕ) : ℂ) / 2) = (((N : ℂ) - 1) / 2) := by
    rw [one_mul, Nat.cast_sub (by omega)]; simp
  rw [this, Multiset.map_id']; ring

end HeckeEigenvalueFrobeniusTrace
end AutomorphicCohomology
end
end
section
open LocalLiftingRing (Cf OE)
open AutomorphyLiftingStatement (Ql Ol)
open scoped Classical
noncomputable section
namespace AutomorphicCohomology
namespace IntegralBezoutMap
variable {p : ℕ} [Fact p.Prime]

theorem mem_integers_of_norm_le_one₃ {E : Cf p} {z : Ql p} (h1 : z ∈ E) (h2 : ‖z‖ ≤ 1) : z ∈ OE E := by
  refine Subring.mem_inf.2 ⟨h1, ?_⟩
  show z ∈ (Ol p)
  rw [Valuation.mem_valuationSubring_iff, PadicAlgCl.valuation_def, ← NNReal.coe_le_coe]
  simpa using h2

theorem norm_natCast_prime₃ : ‖(p : Ql p)‖ = (p : ℝ)⁻¹ := by
  have h : (p : Ql p) = ((p : ℚ_[p]) : Ql p) := (map_natCast (algebraMap ℚ_[p] (Ql p)) p).symm
  rw [h, PadicAlgCl.norm_extends, Padic.norm_p]

theorem norm_natCast_prime_pos : 0 < ‖(p : Ql p)‖ := by
  rw [norm_natCast_prime₃]; exact inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)

theorem mk_zero_of_norm {E' : Cf p} {K : ℕ} (o : OE E') (h : ‖(o : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ K) :
    NormFunctor.mkT E' K o = 0 := by
  rw [NormFunctor.mkT, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
  have hp : (p : Ql p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpK : 0 < ‖(p : Ql p)‖ ^ K := pow_pos norm_natCast_prime_pos K
  have hE : (o : Ql p) ∈ E' := (Subring.mem_inf.1 o.2).1
  have hd : (o : Ql p) / (p : Ql p) ^ K ∈ OE E' := by
    refine mem_integers_of_norm_le_one₃ (div_mem hE (pow_mem (natCast_mem E' p) K)) ?_
    rw [norm_div, norm_pow, div_le_one hpK]; exact h
  refine ⟨⟨_, hd⟩, Subtype.ext ?_⟩
  simp only [Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast]
  exact div_mul_cancel₀ _ (pow_ne_zero K hp)

theorem mk_zero_of_cg {E' : Cf p} {K : ℕ} (o : OE E') (h : WeightedShifting.Cg p K (o : Ql p) 0) : NormFunctor.mkT E' K o = 0 :=
  mk_zero_of_norm o (by simpa [WeightedShifting.Cg] using h)

theorem truncationReduction_mk₂ {E' : Cf p} {K K' : ℕ} (h : K' ≤ K) (o : OE E') : WeightedShifting.truncationReduction₂ E' h (NormFunctor.mkT E' K o) = NormFunctor.mkT E' K' o := by
  unfold WeightedShifting.truncationReduction₂; exact Ideal.Quotient.factor_mk _ _

theorem truncationReduction_truncationReduction₂ {E' : Cf p} {K K' K'' : ℕ} (h : K' ≤ K) (h' : K'' ≤ K') (z : FramedDeformation.Trc E' K) :
    WeightedShifting.truncationReduction₂ E' h' (WeightedShifting.truncationReduction₂ E' h z) = WeightedShifting.truncationReduction₂ E' (h'.trans h) z := by
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective z
  change WeightedShifting.truncationReduction₂ E' h' (WeightedShifting.truncationReduction₂ E' h (NormFunctor.mkT E' K o)) = WeightedShifting.truncationReduction₂ E' (h'.trans h) (NormFunctor.mkT E' K o)
  rw [truncationReduction_mk₂, truncationReduction_mk₂, truncationReduction_mk₂]

theorem zero_of_pmul {E' : Cf p} {K K' a : ℕ} (h : K' + a ≤ K) (z : FramedDeformation.Trc E' K)
    (hz : (p : FramedDeformation.Trc E' K) ^ a * z = 0) : WeightedShifting.truncationReduction₂ E' (show K' ≤ K by omega) z = 0 := by
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective z
  change WeightedShifting.truncationReduction₂ E' _ (NormFunctor.mkT E' K o) = 0
  rw [truncationReduction_mk₂]
  change NormFunctor.mkT E' K ((p : OE E') ^ a * o) = 0 at hz
  rw [NormFunctor.mkT, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hz ⊢
  obtain ⟨c, hc⟩ := hz
  have hp : ((p : OE E') ^ a) ≠ 0 := pow_ne_zero _ (by
    intro h0; have := congrArg (fun u : OE E' => (u : Ql p)) h0
    simp only [Subring.coe_natCast, Subring.coe_zero] at this
    exact (Fact.out : p.Prime).ne_zero (by exact_mod_cast this))
  refine ⟨c * (p : OE E') ^ (K - a - K'), ?_⟩
  apply mul_left_cancel₀ hp
  rw [← hc]
  have : K = a + ((K - a - K') + K') := by omega
  conv_rhs => rw [this, pow_add, pow_add]
  ring

theorem bezout {T : Type} [CommRing T] {n : ℕ} (M Y : Matrix (Fin n) (Fin n) T) (P A B : Polynomial T)
    (hb : A * P + B * M.charpoly = 1) (hY : Y * Polynomial.aeval M P = 0) : Y = 0 := by
  have h1 : Polynomial.aeval M A * Polynomial.aeval M P = 1 := by
    have := congrArg (Polynomial.aeval M) hb
    simpa [map_add, map_mul, Matrix.aeval_self_charpoly] using this
  calc Y = Y * 1 := (mul_one Y).symm
    _ = Y * (Polynomial.aeval M P * Polynomial.aeval M A) := by rw [← map_mul, mul_comm P A, map_mul, h1]
    _ = 0 := by rw [← mul_assoc, hY, zero_mul]

theorem map_aeval {T T' : Type} [CommRing T] [CommRing T'] (f : T →+* T') {n : ℕ} (M : Matrix (Fin n) (Fin n) T)
    (P : Polynomial T) : (Polynomial.aeval M P).map f = Polynomial.aeval (M.map f) (P.map f) := by
  change f.mapMatrix (Polynomial.aeval M P) = _
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.aeval_def, Polynomial.eval₂_map]
  congr 1
  ext x a b
  simp only [RingHom.coe_comp, Function.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.algebraMap_matrix_apply]
  split_ifs <;> simp

theorem bezout_map {T T' : Type} [CommRing T] [CommRing T'] (f : T →+* T') {n : ℕ} (M Y : Matrix (Fin n) (Fin n) T)
    (P A B : Polynomial T) (hb : A * P + B * M.charpoly = 1)
    (hY : ((Y - 1) * Polynomial.aeval M P).map f = 0) : Y.map f = 1 := by
  rw [Matrix.map_mul, map_aeval, Matrix.map_sub _ f.map_sub, show (1 : Matrix (Fin n) (Fin n) T).map f = 1 from Matrix.map_one _ f.map_zero f.map_one] at hY
  refine sub_eq_zero.1 (bezout (M.map f) _ (P.map f) (A.map f) (B.map f) ?_ hY)
  rw [Matrix.charpoly_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hb, Polynomial.map_one]

end IntegralBezoutMap
end AutomorphicCohomology
end
end
section
open LocalLiftingRing (Cf OE)
open AutomorphyLiftingStatement (Ql Ol)
open CharactersWithLocalConditions (G Gal Fld)
open scoped Classical
noncomputable section
namespace AutomorphicCohomology
namespace PairingTraceRelation
variable {p : ℕ} [Fact p.Prime]

theorem pair_eq {R : Type} [CommRing R] {m : ℕ} (ρ ρ₂ : G → Matrix (Fin m) (Fin m) R) (k1 k2 : G → R) (y : G →₀ R)
    (X Y Z₁ Z₂ : Matrix (Fin m) (Fin m) R) (c : R) (h1 : (y.sum fun h b => (b * k1 h) • ρ h) = c • X)
    (h2 : (y.sum fun h b => (b * k2 h) • ρ₂ h) = c • Y) :
    c * (X * Z₁).trace + c * (Y * Z₂).trace =
      y.sum fun h b => b * (k1 h * (ρ h * Z₁).trace + k2 h * (ρ₂ h * Z₂).trace) := by
  have e1 := congrArg (fun M => (M * Z₁).trace) h1
  have e2 := congrArg (fun M => (M * Z₂).trace) h2
  simp only [Finsupp.sum, Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at e1 e2
  rw [← e1, ← e2, Finsupp.sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h _ => ?_
  ring

theorem pair_kill {F : Fld} {m K : ℕ} {E' : Cf p} {a : ℕ} {ρ ρ₂ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)}
    {κ : G → (FramedDeformation.Trc E' K)ˣ} {j : ℤ} (hP : WeightedShifting.TwistedPairSpanContainsPrimePow F a ρ ρ₂ κ j) {R : Type} [CommRing R] (f : FramedDeformation.Trc E' K →+* R)
    (Z₁ Z₂ : Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K))
    (hZ : ∀ g ∈ Gal F, f ((κ g ^ ((m : ℤ) + j) : (FramedDeformation.Trc E' K)ˣ) * (ρ g * Z₁).trace +
      (κ g ^ (-j) : (FramedDeformation.Trc E' K)ˣ) * (ρ₂ g * Z₂).trace) = 0) :
    (∀ k l, f ((p : FramedDeformation.Trc E' K) ^ a * Z₁ k l) = 0) ∧ (∀ k l, f ((p : FramedDeformation.Trc E' K) ^ a * Z₂ k l) = 0) := by
  have key : ∀ X Y : Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K),
      f ((p : FramedDeformation.Trc E' K) ^ a * (X * Z₁).trace + (p : FramedDeformation.Trc E' K) ^ a * (Y * Z₂).trace) = 0 := by
    intro X Y
    obtain ⟨y, hs, h1, h2⟩ := hP X Y
    rw [pair_eq ρ ρ₂ (fun h => ((κ h ^ ((m : ℤ) + j) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K))
      (fun h => ((κ h ^ (-j) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K)) y X Y Z₁ Z₂ _ h1 h2, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun h hh => ?_
    rw [map_mul, hZ h (hs h hh), mul_zero]
  refine ⟨fun k l => ?_, fun k l => ?_⟩
  · have := key (Matrix.single l k 1) 0
    simpa [Matrix.trace_single_mul] using this
  · have := key 0 (Matrix.single l k 1)
    simpa [Matrix.trace_single_mul] using this

section kap
variable {F : Fld} {m K : ℕ} {E' : Cf p} {χ : G →* ℤ_[p]ˣ} {κ : G → (FramedDeformation.Trc E' K)ˣ}

theorem kap_mul (hk : ∀ g, ∃ o : OE E', (κ g : FramedDeformation.Trc E' K) = NormFunctor.mkT E' K o ∧ (o : Ql p) = WeightedShifting.sQ χ g) (a b : G) :
    κ (a * b) = κ a * κ b := by
  obtain ⟨o1, e1, f1⟩ := hk a
  obtain ⟨o2, e2, f2⟩ := hk b
  obtain ⟨o3, e3, f3⟩ := hk (a * b)
  have : o3 = o1 * o2 := by
    apply Subtype.ext
    rw [Subring.coe_mul, f1, f2, f3]
    simp [WeightedShifting.sQ, map_mul]
  ext
  rw [Units.val_mul, e1, e2, e3, this, map_mul]

theorem kap_one (hk : ∀ g, ∃ o : OE E', (κ g : FramedDeformation.Trc E' K) = NormFunctor.mkT E' K o ∧ (o : Ql p) = WeightedShifting.sQ χ g) (g : G)
    (n : ℕ) (hg : ((χ g : ℤ_[p]ˣ) : ℤ_[p]) = (n : ℤ_[p])) (hn : (n : FramedDeformation.Trc E' K) = 1) : κ g = 1 := by
  obtain ⟨o, e, f⟩ := hk g
  have : o = (n : OE E') := by
    apply Subtype.ext
    rw [f, Subring.coe_natCast]
    simp [WeightedShifting.sQ, hg]
  ext
  rw [e, this, map_natCast, hn, Units.val_one]

end kap

theorem hom_pow {H : Type} [Monoid H] {S : Subgroup G} {r : G → H} (hr : AutomorphyLiftingStatement.IsHom S r) (h1 : r 1 = 1) {M : G}
    (hM : M ∈ S) (k : ℕ) : r (M ^ k) = r M ^ k := by
  induction k with
  | zero => simpa using h1
  | succ k ih => rw [pow_succ, hr _ (S.pow_mem hM k) _ hM, ih, pow_succ]

theorem hom_gam {H : Type} [Monoid H] {S : Subgroup G} {r : G → H} (hr : AutomorphyLiftingStatement.IsHom S r) (h1 : r 1 = 1) {g a M : G}
    (hg : g ∈ S) (ha : a ∈ S) (hM : M ∈ S) (k : ℕ) : r (g * a * M ^ k) = r g * r a * r M ^ k := by
  rw [hr _ (S.mul_mem hg ha) _ (S.pow_mem hM k), hr _ hg _ ha, hom_pow hr h1 hM]

theorem gen_hom {N : ℕ} {S : Subgroup G} {r : AutomorphyLiftingStatement.Rep N (Ol p)} (h : AutomorphyLiftingStatement.IsHom S r) :
    AutomorphyLiftingStatement.IsHom S (fun g => (AutomorphyLiftingStatement.gen r g).val) := by
  intro a ha b hb
  simp [AutomorphyLiftingStatement.gen, h a ha b hb]

theorem gen_one {N : ℕ} {S : Subgroup G} {r : AutomorphyLiftingStatement.Rep N (Ol p)} (h : AutomorphyLiftingStatement.IsHom S r) : (AutomorphyLiftingStatement.gen r 1).val = 1 := by
  have h1 : r 1 = 1 := by
    have := h 1 S.one_mem 1 S.one_mem
    rw [one_mul] at this
    exact (mul_eq_left.1 this.symm)
  simp [AutomorphyLiftingStatement.gen, h1]

theorem trace_rel {B : Type} [CommRing B] {n : ℕ} (Rg Ra RM : Matrix (Fin n) (Fin n) B) (P : Polynomial B) (N : ℕ)
    (hN : P.natDegree < N) :
    ∑ k ∈ Finset.range N, P.coeff k * ((Rg * Ra * RM ^ k).trace - (Rg * RM ^ k).trace) =
      (Rg * ((Ra - 1) * Polynomial.aeval RM P)).trace := by
  rw [Polynomial.aeval_eq_sum_range' hN, Finset.mul_sum, Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Matrix.trace_sub]
  congr 2
  noncomm_ring

end PairingTraceRelation
end AutomorphicCohomology
end
end
section
open LocalLiftingRing (Cf OE)
open AutomorphyLiftingStatement (Ql Ol)
open CharactersWithLocalConditions (G Gal Fld)
open MvPolynomial
open scoped Classical
noncomputable section
namespace AutomorphicCohomology
namespace TracePolynomialRelation
variable {p : ℕ} [Fact p.Prime]

def qRel {Γ σ : Type} [Group Γ] (g a M : Γ) (P : Polynomial (MvPolynomial (Γ ⊕ σ) ℤ_[p])) (N : ℕ) :
    MvPolynomial (Γ ⊕ σ) ℤ_[p] :=
  ∑ k ∈ Finset.range N, P.coeff k * (X (Sum.inl (g * a * M ^ k)) - X (Sum.inl (g * M ^ k)))

theorem qRel_eval {Γ σ B : Type} [Group Γ] [CommRing B] [Algebra ℤ_[p] B] (g a M : Γ)
    (P : Polynomial (MvPolynomial (Γ ⊕ σ) ℤ_[p])) (N : ℕ) (f : Γ ⊕ σ → B) :
    aeval f (qRel g a M P N) = ∑ k ∈ Finset.range N, (P.map (aeval f).toRingHom).coeff k *
      (f (Sum.inl (g * a * M ^ k)) - f (Sum.inl (g * M ^ k))) := by
  simp [qRel, map_sum, Polynomial.coeff_map]

end TracePolynomialRelation
end AutomorphicCohomology
end
end
section
open LocalLiftingRing (Cf OE)
open AutomorphyLiftingStatement (Ql Ol)
open CharactersWithLocalConditions (G Gal Fld)
open MvPolynomial
open scoped Classical
noncomputable section
namespace AutomorphicCohomology
namespace TruncatedTraceHom
variable {p : ℕ} [Fact p.Prime]

theorem truncation_eq_zero_of_level_zero {E' : Cf p} {K : ℕ} (hK : K = 0) (z : FramedDeformation.Trc E' K) : z = 0 := by
  obtain ⟨o, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [Ideal.Quotient.eq_zero_iff_mem, hK, pow_zero, Ideal.span_singleton_one]
  trivial

theorem hom_gm {H : Type} [Monoid H] {S : Subgroup G} {r : G → H} (hr : AutomorphyLiftingStatement.IsHom S r) (h1 : r 1 = 1) {g M : G}
    (hg : g ∈ S) (hM : M ∈ S) (k : ℕ) : r (g * M ^ k) = r g * r M ^ k := by
  rw [hr _ hg _ (S.pow_mem hM k), PairingTraceRelation.hom_pow hr h1 hM]

theorem core {F : Fld} {m K cΞ a L : ℕ} {E' : Cf p} (hL : cΞ + a ≤ L) {σ0 J : Type} {N : ℕ}
    (ρ ρ₂ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)) (κ : G → (FramedDeformation.Trc E' K)ˣ) (j : ℤ)
    (hρ : AutomorphyLiftingStatement.IsHom (Gal F) ρ) (hρ1 : ρ 1 = 1) (hρ₂ : AutomorphyLiftingStatement.IsHom (Gal F) ρ₂) (hρ₂1 : ρ₂ 1 = 1)
    (hκ : ∀ x y, κ (x * y) = κ x * κ y) (hκ1 : κ 1 = 1) (hP : WeightedShifting.TwistedPairSpanContainsPrimePow F a ρ ρ₂ κ j)
    (A : J → Prop) (RY : J → G → Matrix (Fin N) (Fin N) (Ql p)) (hRY : ∀ y, AutomorphyLiftingStatement.IsHom (Gal F) (RY y))
    (hRY1 : ∀ y, RY y 1 = 1) (Wy : J → σ0 → Ql p) (W : σ0 → Ql p)
    (hGT : ∀ Q : MvPolynomial (Gal F ⊕ σ0) ℤ_[p],
      (∀ y, A y → aeval (Sum.elim (fun g : Gal F => (RY y g).trace) (Wy y)) Q = 0) →
      ∀ u : Gal F → OE E', (∀ g : Gal F, NormFunctor.mkT E' K (u g) = (ρ g).trace * (κ g ^ ((m : ℤ) + j) : (FramedDeformation.Trc E' K)ˣ) +
        (ρ₂ g).trace * (κ g ^ (-j) : (FramedDeformation.Trc E' K)ˣ)) →
      WeightedShifting.Cg p (K - cΞ) (aeval (Sum.elim (fun g => (u g : Ql p)) W) Q) 0)
    (aa MM : Gal F) (hka : κ aa = 1) (hkM : κ MM = 1)
    (P : Polynomial (MvPolynomial (Gal F ⊕ σ0) ℤ_[p])) (Pt : Polynomial (OE E'))
    (hPu : ∀ u : Gal F → OE E', P.map (aeval (Sum.elim (fun g => (u g : Ql p)) W)).toRingHom = Pt.map (OE E').subtype)
    (hPy : ∀ y, A y → (RY y aa - 1) * Polynomial.aeval (RY y MM)
      (P.map (aeval (Sum.elim (fun g : Gal F => (RY y g).trace) (Wy y))).toRingHom) = 0) :
    ((ρ aa - 1) * Polynomial.aeval (ρ MM) (Pt.map (NormFunctor.mkT E' K))).map (WeightedShifting.truncationReduction₂ E' (Nat.sub_le K L)) = 0 ∧
    ((ρ₂ aa - 1) * Polynomial.aeval (ρ₂ MM) (Pt.map (NormFunctor.mkT E' K))).map (WeightedShifting.truncationReduction₂ E' (Nat.sub_le K L)) = 0 := by
  set n := P.natDegree + 1 with hn
  let trR : Gal F → FramedDeformation.Trc E' K := fun g => (ρ g).trace * (κ g ^ ((m : ℤ) + j) : (FramedDeformation.Trc E' K)ˣ) +
    (ρ₂ g).trace * (κ g ^ (-j) : (FramedDeformation.Trc E' K)ˣ)
  let uu : Gal F → OE E' := fun g => Classical.choose (Ideal.Quotient.mk_surjective (trR g))
  have huu : ∀ g, NormFunctor.mkT E' K (uu g) = trR g := fun g => Classical.choose_spec (Ideal.Quotient.mk_surjective (trR g))
  have hdegP : (Pt.map (NormFunctor.mkT E' K)).natDegree < n := by
    refine lt_of_le_of_lt Polynomial.natDegree_map_le ?_
    rw [← Polynomial.natDegree_map_eq_of_injective (f := (OE E').subtype) Subtype.coe_injective, ← hPu uu]
    exact lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _)
  have hkpow : ∀ k : ℕ, κ ((MM : G) ^ k) = 1 := by
    intro k
    induction k with
    | zero => simpa using hκ1
    | succ k ih => rw [pow_succ, hκ, ih, hkM, one_mul]
  set Z₁ := (ρ aa - 1) * Polynomial.aeval (ρ MM) (Pt.map (NormFunctor.mkT E' K)) with hZ₁
  set Z₂ := (ρ₂ aa - 1) * Polynomial.aeval (ρ₂ MM) (Pt.map (NormFunctor.mkT E' K)) with hZ₂
  have hZ : ∀ g : Gal F, WeightedShifting.truncationReduction₂ E' (Nat.sub_le K cΞ) (((κ g ^ ((m : ℤ) + j) : (FramedDeformation.Trc E' K)ˣ) : FramedDeformation.Trc E' K) *
      (ρ g * Z₁).trace + (κ g ^ (-j) : (FramedDeformation.Trc E' K)ˣ) * (ρ₂ g * Z₂).trace) = 0 := by
    intro g
    have hC := hGT (TracePolynomialRelation.qRel g aa MM P n) (fun y hy => by
      rw [TracePolynomialRelation.qRel_eval]
      simp only [Sum.elim_inl, Subgroup.coe_mul, Subgroup.coe_pow,
        PairingTraceRelation.hom_gam (hRY y) (hRY1 y) g.2 aa.2 MM.2, hom_gm (hRY y) (hRY1 y) g.2 MM.2]
      have hd : (P.map (aeval (Sum.elim (fun g : Gal F => (RY y g).trace) (Wy y))).toRingHom).natDegree < n :=
        lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _)
      rw [PairingTraceRelation.trace_rel _ _ _ _ n hd, hPy y hy, Matrix.mul_zero, Matrix.trace_zero]) uu huu
    have hval : aeval (Sum.elim (fun g => (uu g : Ql p)) W) (TracePolynomialRelation.qRel g aa MM P n) =
        ((∑ k ∈ Finset.range n, Pt.coeff k * (uu (g * aa * MM ^ k) - uu (g * MM ^ k)) : OE E') : Ql p) := by
      rw [TracePolynomialRelation.qRel_eval, hPu uu]
      simp [Polynomial.coeff_map]
    rw [hval] at hC
    have h0 := IntegralBezoutMap.mk_zero_of_cg _ hC
    rw [← IntegralBezoutMap.truncationReduction_mk₂ (Nat.sub_le K cΞ)] at h0
    rw [← h0]
    congr 1
    rw [map_sum]
    simp only [map_mul, map_sub, huu, ← Polynomial.coeff_map]
    rw [hZ₁, hZ₂, ← PairingTraceRelation.trace_rel _ _ _ _ n hdegP, ← PairingTraceRelation.trace_rel _ _ _ _ n hdegP, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [trR, Subgroup.coe_mul, Subgroup.coe_pow, hκ, hka, hkpow, mul_one,
      PairingTraceRelation.hom_gam hρ hρ1 g.2 aa.2 MM.2, hom_gm hρ hρ1 g.2 MM.2,
      PairingTraceRelation.hom_gam hρ₂ hρ₂1 g.2 aa.2 MM.2, hom_gm hρ₂ hρ₂1 g.2 MM.2]
    ring
  obtain ⟨h1, h2⟩ := PairingTraceRelation.pair_kill hP (WeightedShifting.truncationReduction₂ E' (Nat.sub_le K cΞ)) Z₁ Z₂ (fun g hg => hZ ⟨g, hg⟩)
  have fin : ∀ Z : Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K),
      (∀ k l, WeightedShifting.truncationReduction₂ E' (Nat.sub_le K cΞ) ((p : FramedDeformation.Trc E' K) ^ a * Z k l) = 0) →
      Z.map (WeightedShifting.truncationReduction₂ E' (Nat.sub_le K L)) = 0 := by
    intro Z hz
    ext k l
    by_cases hKL : L ≤ K
    · have := hz k l
      rw [map_mul, map_pow, map_natCast] at this
      have h3 := IntegralBezoutMap.zero_of_pmul (K' := K - L) (show K - L + a ≤ K - cΞ by omega) _ this
      rw [IntegralBezoutMap.truncationReduction_truncationReduction₂] at h3
      simpa using h3
    · exact truncation_eq_zero_of_level_zero (by omega) _
  exact ⟨fin _ h1, fin _ h2⟩

end TruncatedTraceHom
end AutomorphicCohomology
end
end
section
open Polynomial WeightedShifting
noncomputable section
namespace AutomorphicCohomology
namespace MonicCompanionMatrixCharpoly
theorem root_pow_eq {A : Type} [CommRing A] (P : A[X]) (hP : P.Monic) :
    AdjoinRoot.root P ^ P.natDegree =
      -∑ i ∈ Finset.range P.natDegree, P.coeff i • AdjoinRoot.root P ^ i := by
  have h0 : aeval (AdjoinRoot.root P)
      (X ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree, C (P.coeff i) * X ^ i) = 0 := by
    rw [← hP.as_sum, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simp only [map_add, map_sum, map_mul, map_pow, aeval_X, aeval_C] at h0
  rw [eq_neg_iff_add_eq_zero]
  convert h0 using 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def]
theorem companionMatrix_charpoly {A : Type} [CommRing A] (m : ℕ) (P : A[X]) (hP : P.Monic) (hd : P.natDegree = m) :
    (companionMatrix₂ m P).charpoly = P := by
  nontriviality A
  subst hd
  have hdim : (AdjoinRoot.powerBasis' hP).dim = P.natDegree := AdjoinRoot.powerBasis'_dim hP
  let b := (AdjoinRoot.powerBasis' hP).basis.reindex (finCongr hdim)
  have hb : ∀ j : Fin P.natDegree, b j = AdjoinRoot.root P ^ (j : ℕ) := by
    intro j
    simp [b, Module.Basis.reindex_apply, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
  have hC : companionMatrix₂ P.natDegree P = Algebra.leftMulMatrix b (AdjoinRoot.root P) := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, hb, ← pow_succ']
    unfold companionMatrix₂
    simp only [Matrix.of_apply]
    split_ifs with h1 h2
    · have e : AdjoinRoot.root P ^ ((j : ℕ) + 1) = ∑ k : Fin P.natDegree, (-P.coeff k) • b k := by
        rw [h1, root_pow_eq P hP, ← Finset.sum_neg_distrib]
        rw [← Fin.sum_univ_eq_sum_range (fun k => -(P.coeff k • AdjoinRoot.root P ^ k))]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hb, neg_smul]
      rw [e, b.repr_sum_self]
    · have e : AdjoinRoot.root P ^ ((j : ℕ) + 1) = b ⟨(j : ℕ) + 1, by omega⟩ := (hb ⟨(j : ℕ) + 1, by omega⟩).symm
      rw [e, b.repr_self, Finsupp.single_apply, if_pos]
      exact Fin.ext h2.symm
    · have e : AdjoinRoot.root P ^ ((j : ℕ) + 1) = b ⟨(j : ℕ) + 1, by omega⟩ := (hb ⟨(j : ℕ) + 1, by omega⟩).symm
      rw [e, b.repr_self, Finsupp.single_apply, if_neg]
      intro h
      exact h2 (congrArg Fin.val h).symm
  rw [hC]
  set M := Algebra.leftMulMatrix b (AdjoinRoot.root P) with hM
  have h0 : aeval M M.charpoly = 0 := Matrix.aeval_self_charpoly M
  have h1 : Algebra.leftMulMatrix b (aeval (AdjoinRoot.root P) M.charpoly) = 0 := by
    rw [← aeval_algHom_apply]; exact h0
  have h2 : aeval (AdjoinRoot.root P) M.charpoly = 0 :=
    Algebra.leftMulMatrix_injective b (by simpa using h1)
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at h2
  exact eq_of_monic_of_dvd_of_natDegree_le hP (Matrix.charpoly_monic M) h2 (by simp)
end MonicCompanionMatrixCharpoly
end AutomorphicCohomology
end
end
section
open Polynomial
noncomputable section
namespace AutomorphicCohomology
namespace ShiftedPolynomialCoefficients
variable {R S : Type} [CommRing R] [CommRing S] {m : ℕ}

def sh (f : Fin (m + 1) → R) : R[X] := ∑ k : Fin (m + 1), C (f k) * X ^ (m - (k : ℕ))

def hm (f : Fin (m + 1) → R) : R[X] :=
  X ^ m + ∑ i : Fin m, C (f ⟨m - (i : ℕ), by omega⟩) * X ^ (i : ℕ)

theorem coefficientPolynomials_eq_of_zero_eq_one (f : Fin (m + 1) → R) (h0 : f 0 = 1) : sh f = hm f := by
  unfold sh hm
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.sub_zero, h0, map_one, one_mul]
  congr 1
  refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
  simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_succ]
  have e1 : j.succ = (⟨m - (m - (↑j + 1)), by omega⟩ : Fin (m + 1)) := by ext; simp; omega
  rw [e1]

theorem monic_hm (f : Fin (m + 1) → R) : (hm f).Monic := by
  unfold hm
  exact monic_X_pow_add (degree_sum_fin_lt _)

theorem natDegree_hm [Nontrivial R] (f : Fin (m + 1) → R) : (hm f).natDegree = m := by
  unfold hm
  rw [natDegree_add_eq_left_of_degree_lt] <;> simp only [natDegree_X_pow, degree_X_pow]
  exact degree_sum_fin_lt _

theorem coefficientPolynomial_map (φ : R →+* S) (f : Fin (m + 1) → R) : (hm f).map φ = hm (fun k => φ (f k)) := by
  unfold hm
  simp [Polynomial.map_sum]

theorem sh_map (φ : R →+* S) (f : Fin (m + 1) → R) : (sh f).map φ = sh (fun k => φ (f k)) := by
  unfold sh
  simp [Polynomial.map_sum]

theorem sh_natDegree_le (f : Fin (m + 1) → R) : (sh f).natDegree ≤ m := by
  unfold sh
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

theorem sh_coeff_m (f : Fin (m + 1) → R) : (sh f).coeff m = f 0 := by
  unfold sh
  rw [finsetSum_coeff, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    rw [coeff_C_mul_X_pow, if_neg]
    intro h; apply hk; apply Fin.ext; have := k.2; simp only [Fin.val_zero]; omega
  · intro h; exact absurd (Finset.mem_univ _) h

end ShiftedPolynomialCoefficients
end AutomorphicCohomology
end
end
section
open Polynomial WeightedShifting
noncomputable section
namespace AutomorphicCohomology
namespace LinearFactorTrace
open ShiftedPolynomialCoefficients
variable {K : Type} [Field K] {m : ℕ}

theorem lin_fac (t : Fin m → K) (ht : ∀ s, t s ≠ 0) (a : K) :
    ∏ s, (C (t s) * X - C a) = C (∏ s, t s) * ∏ s, (X - C (a / t s)) := by
  rw [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [mul_sub, ← C_mul, mul_div_cancel₀ _ (ht s)]

theorem monic_prod_X_sub_C_fin (u : Fin m → K) : (∏ s, (X - C (u s))).Monic :=
  monic_prod_of_monic _ _ fun s _ => monic_X_sub_C (u s)

theorem natDegree_prod_X_sub_C_fin (u : Fin m → K) : (∏ s, (X - C (u s))).natDegree = m := by
  rw [natDegree_prod_of_monic _ _ fun s _ => monic_X_sub_C (u s)]
  simp

theorem companionMatrix_map₄ {L : Type} [CommRing L] (φ : K →+* L) (P : K[X]) :
    (companionMatrix₂ m P).map φ = companionMatrix₂ m (P.map φ) := by
  ext i j
  simp only [companionMatrix₂, Matrix.map_apply, Matrix.of_apply, coeff_map]
  split_ifs <;> simp

theorem tr_map {n : ℕ} (ι : K ≃+* ℂ) (N : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    ((N.map ι.toRingHom) ^ k).trace = ι ((N ^ k).trace) := by
  show (ι.toRingHom.mapMatrix N ^ k).trace = _
  rw [← map_pow]
  simp [Matrix.trace, map_sum]

theorem coeff_mul_add_self_of_natDegree_le (p q : K[X]) (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ m) :
    (p * q).coeff (m + m) = p.coeff m * q.coeff m := by
  rw [coeff_mul, Finset.sum_eq_single (m, m)]
  · intro b hb hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    rcases lt_trichotomy b.1 m with h | h | h
    · rw [coeff_eq_zero_of_natDegree_lt (show q.natDegree < b.2 by omega), mul_zero]
    · exact absurd (Prod.ext h (by omega)) hne
    · rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < b.1 by omega), zero_mul]
  · intro h; exact absurd (by simp : (m, m) ∈ Finset.HasAntidiagonal.antidiagonal (m + m)) h

theorem f0_eq (M : Matrix (Fin (2 * m)) (Fin (2 * m)) K) (t : Fin m → K) (ht : ∀ s, t s ≠ 0) (a : K)
    (f : Fin (m + 1) → K) (h : C (∏ s, t s) * M.charpoly = (∏ s, (C (t s) * X - C a)) * sh f) : f 0 = 1 := by
  have hc : (∏ s, t s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => ht s
  rw [lin_fac t ht a, mul_assoc] at h
  have h2 := congrArg (fun P => P.coeff (m + m)) h
  simp only [coeff_C_mul] at h2
  have e1 : M.charpoly.coeff (m + m) = 1 := by
    rw [← two_mul]
    have := (Matrix.charpoly_monic M).coeff_natDegree
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  have e2 : (∏ s, (X - C (a / t s))).coeff m = 1 := by
    have := (monic_prod_X_sub_C_fin (fun s => a / t s)).coeff_natDegree
    rwa [natDegree_prod_X_sub_C_fin] at this
  rw [e1, coeff_mul_add_self_of_natDegree_le _ _ (natDegree_prod_X_sub_C_fin _).le (sh_natDegree_le f), sh_coeff_m, e2] at h2
  have h3 : (∏ s, t s) * 1 = (∏ s, t s) * f 0 := by simpa using h2
  exact (mul_left_cancel₀ hc h3).symm

theorem charpoly_eq_prod_mul (M : Matrix (Fin (2 * m)) (Fin (2 * m)) K) (t : Fin m → K) (ht : ∀ s, t s ≠ 0) (a : K)
    (f : Fin (m + 1) → K) (h : C (∏ s, t s) * M.charpoly = (∏ s, (C (t s) * X - C a)) * sh f) :
    M.charpoly = (∏ s, (X - C (a / t s))) * hm f := by
  have hc : (∏ s, t s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => ht s
  have h0 := f0_eq M t ht a f h
  rw [lin_fac t ht a, mul_assoc, coefficientPolynomials_eq_of_zero_eq_one f h0] at h
  exact mul_left_cancel₀ (C_ne_zero.2 hc) h

theorem tr_eq (ι : K ≃+* ℂ) (M : Matrix (Fin (2 * m)) (Fin (2 * m)) K) (t : Fin m → K)
    (ht : ∀ s, t s ≠ 0) (a : K) (f : Fin (m + 1) → K)
    (h : C (∏ s, t s) * M.charpoly = (∏ s, (C (t s) * X - C a)) * sh f) (k : ℕ) :
    (M ^ k).trace = ∑ s, (a / t s) ^ k + (companionMatrix₂ m (hm f) ^ k).trace := by
  have hcp := charpoly_eq_prod_mul M t ht a f h
  apply ι.injective
  rw [← tr_map, AutomorphicRepresentationsGL.tr_pow, Matrix.charpoly_map, hcp, Polynomial.map_mul, roots_mul, Multiset.map_add,
    Multiset.sum_add, map_add, map_sum, ← tr_map, companionMatrix_map₄, coefficientPolynomial_map, AutomorphicRepresentationsGL.tr_pow, MonicCompanionMatrixCharpoly.companionMatrix_charpoly _ _ (monic_hm _)
    (natDegree_hm _)]
  · congr 1
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    rw [show (∏ x, (X - C (ι.toRingHom (a / t x)))) =
      ((Finset.univ.val.map fun x => ι.toRingHom (a / t x)).map fun b => X - C b).prod by
        rw [Multiset.map_map]; rfl, roots_multiset_prod_X_sub_C, Multiset.map_map, Finset.sum_eq_multiset_sum]
    congr 1
    apply Multiset.map_congr rfl
    intro x _
    simp
  · rw [← Polynomial.map_mul, ← hcp]
    exact Polynomial.map_ne_zero (Matrix.charpoly_monic M).ne_zero

theorem tr_mul (ι : K ≃+* ℂ) (M : Matrix (Fin (2 * m)) (Fin (2 * m)) K) (t : Fin m → K)
    (ht : ∀ s, t s ≠ 0) (a : K) (f : Fin (m + 1) → K)
    (h : C (∏ s, t s) * M.charpoly = (∏ s, (C (t s) * X - C a)) * sh f) (k : ℕ) :
    (∏ s, t s) ^ k * (M ^ k).trace =
      ∑ s, a ^ k * ∏ s' ∈ Finset.univ.erase s, t s' ^ k + (∏ s, t s) ^ k * (companionMatrix₂ m (hm f) ^ k).trace := by
  rw [tr_eq ι M t ht a f h k, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ t (Finset.mem_univ s), Finset.prod_pow, ← mul_pow, ← mul_pow]
  congr 1
  field_simp [ht s]

end LinearFactorTrace
end AutomorphicCohomology
end
end
