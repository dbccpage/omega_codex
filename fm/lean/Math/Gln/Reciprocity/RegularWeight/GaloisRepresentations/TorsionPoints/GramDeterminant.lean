import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.TorsionToGalois
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeightedPoints.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionPoints.CharacterTwist
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open LocalLiftingRing (Cf OE)
noncomputable section
namespace WeightedShifting
namespace GramDeterminantNorm

theorem gram_smul {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
    (e : n × n → Matrix n n A) (X : Matrix n n A) (h : ∀ l, (X * e l).trace = 0) :
    (Matrix.of fun k l => (e k * e l).trace).det • X = 0 := by
  let B : Matrix (n × n) (n × n) A := Matrix.of fun k q => e k q.1 q.2
  let B' : Matrix (n × n) (n × n) A := Matrix.of fun k q => e k q.2 q.1
  let x : n × n → A := fun q => X q.2 q.1
  have hΓ : (Matrix.of fun k l => (e k * e l).trace) = B * B'.transpose := by
    ext k l
    simp only [Matrix.of_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, B, B',
      Fintype.sum_prod_type]
  have hB : B.mulVec x = 0 := by
    funext l
    have := h l
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply] at this
    simp only [Matrix.mulVec, dotProduct, B, x, Matrix.of_apply, Fintype.sum_prod_type, Pi.zero_apply]
    rw [← this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hx : B.det • x = 0 := by
    have : B.adjugate.mulVec (B.mulVec x) = B.det • x := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [← this, hB, Matrix.mulVec_zero]
  rw [hΓ, Matrix.det_mul]
  ext i j
  have := congrFun hx (j, i)
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, x] at this
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
  rw [mul_comm B.det, mul_assoc, this, mul_zero]

section norms
variable {p : ℕ} [Fact p.Prime]

theorem mem_integers_iff_norm_le_one₂₇ {x : Ql p} : x ∈ Ol p ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe]; rfl

theorem normPow_pos (k : ℕ) : 0 < ‖(p : Ql p)‖ ^ k := pow_pos (norm_pos_iff.2 LocalLiftingRing.l_ne) k

theorem mkT_zero {E' : Cf p} {K : ℕ} (o : OE E') : NormFunctor.mkT E' K o = 0 ↔ ‖(o : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ K := by
  show Ideal.Quotient.mk _ o = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hc : (((p : OE E') ^ K : OE E') : Ql p) = (p : Ql p) ^ K := by push_cast; rfl
  constructor
  · intro hd
    have := LocalLiftingRing.norm_of_dvd hd
    rwa [hc, norm_pow] at this
  · intro hn
    exact LocalLiftingRing.dvd_of_norm (by rw [hc]; exact pow_ne_zero _ LocalLiftingRing.l_ne) (by rw [hc, norm_pow]; exact hn)

theorem cancel {E' : Cf p} {K a : ℕ} (o x : OE E') (hno : ‖(p : Ql p)‖ ^ a ≤ ‖(o : Ql p)‖)
    (h0 : NormFunctor.mkT E' K (o * x) = 0) : NormFunctor.mkT E' (K - a) x = 0 := by
  rw [mkT_zero] at h0 ⊢
  rcases le_or_gt a K with hK | hK
  · have h1 : ‖(p : Ql p)‖ ^ a * ‖(x : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ (K - a) * ‖(p : Ql p)‖ ^ a := by
      rw [← pow_add, Nat.sub_add_cancel hK]
      calc ‖(p : Ql p)‖ ^ a * ‖(x : Ql p)‖ ≤ ‖(o : Ql p)‖ * ‖(x : Ql p)‖ :=
            mul_le_mul_of_nonneg_right hno (norm_nonneg _)
        _ = ‖((o * x : OE E') : Ql p)‖ := by push_cast; rw [norm_mul]
        _ ≤ _ := h0
    rw [mul_comm] at h1
    exact le_of_mul_le_mul_right h1 (normPow_pos a)
  · rw [Nat.sub_eq_zero_of_le hK.le, pow_zero]; exact LocalLiftingRing.nle x

theorem mk_eq_zero_iff_norm_le_prime_pow (k : ℕ) (x : Ol p) :
    Ideal.Quotient.mk (Ideal.span {(p : Ol p) ^ k}) x = 0 ↔ ‖(x : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ k := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hc : (((p : Ol p) ^ k : Ol p) : Ql p) = (p : Ql p) ^ k := by push_cast; rfl
  constructor
  · rintro ⟨c, hc'⟩
    have : (x : Ql p) = (p : Ql p) ^ k * (c : Ql p) := by rw [hc', ← hc]; push_cast; rfl
    rw [this, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (mem_integers_iff_norm_le_one₂₇.1 c.2)
  · intro hn
    have hp : (p : Ql p) ^ k ≠ 0 := pow_ne_zero _ LocalLiftingRing.l_ne
    refine ⟨⟨(x : Ql p) / (p : Ql p) ^ k, mem_integers_iff_norm_le_one₂₇.2 ?_⟩, Subtype.ext ?_⟩
    · rw [norm_div, norm_pow]; exact div_le_one_of_le₀ hn (pow_nonneg (norm_nonneg _) _)
    · show (x : Ql p) = (((p : Ol p) ^ k : Ol p) : Ql p) * ((x : Ql p) / (p : Ql p) ^ k)
      rw [hc, mul_div_cancel₀ _ hp]

theorem detClose {κ : Type} [Fintype κ] [DecidableEq κ] (M N : Matrix κ κ (Ql p)) (hM : ∀ i j, M i j ∈ Ol p)
    (hN : ∀ i j, N i j ∈ Ol p) (k : ℕ) (h : ∀ i j, ‖M i j - N i j‖ ≤ ‖(p : Ql p)‖ ^ k) :
    ‖M.det - N.det‖ ≤ ‖(p : Ql p)‖ ^ k := by
  let M' : Matrix κ κ (Ol p) := Matrix.of fun i j => ⟨M i j, hM i j⟩
  let N' : Matrix κ κ (Ol p) := Matrix.of fun i j => ⟨N i j, hN i j⟩
  have eM : M.det = ((M'.det : Ol p) : Ql p) := by
    have := RingHom.map_det (algebraMap (Ol p) (Ql p)) M'
    exact this.symm
  have eN : N.det = ((N'.det : Ol p) : Ql p) := (RingHom.map_det (algebraMap (Ol p) (Ql p)) N').symm
  have key : Ideal.Quotient.mk (Ideal.span {(p : Ol p) ^ k}) (M'.det - N'.det) = 0 := by
    rw [map_sub, sub_eq_zero, RingHom.map_det, RingHom.map_det]
    congr 1
    ext i j
    show Ideal.Quotient.mk _ (M' i j) = Ideal.Quotient.mk _ (N' i j)
    rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff_norm_le_prime_pow]
    exact h i j
  rw [mk_eq_zero_iff_norm_le_prime_pow] at key
  rw [eM, eN]
  simpa using key

end norms

end GramDeterminantNorm
end WeightedShifting
end
end
section
namespace WeightedShifting

theorem boxT_holds : TwistedTorsionConditionTransfer := by
  intro m l _ C Bx χ' e F P E' K ρ hχ hc hC hB ht
  exact TwistedRepresentationBox.torsionBoxOf_of_twistedTorsionCondition C Bx χ' e F P E' K ρ hχ hc hC hB ht

end WeightedShifting

end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open LocalLiftingRing (Cf OE)
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace GramDeterminantLift

theorem gramLift {m : ℕ} {F : Fld} {p : ℕ} [Fact p.Prime] {a₀ K : ℕ} {E' : Cf p} {R' : Rep m (Ol p)}
    {g₁ : Fin m × Fin m → G} {ρ : G → Matrix (Fin m) (Fin m) (FramedDeformation.Trc E' K)} (hH : IsHom (Gal F) ρ)
    (hG : RepGramDetValuationLe F R' a₀ g₁) (hN : RepCongruentModPrimePow F (a₀ + 1) ρ R') :
    ∃ o : OE E', NormFunctor.mkT E' K o = (Matrix.of fun k l => (ρ (g₁ k) * ρ (g₁ l)).trace).det ∧
      ‖(p : Ql p)‖ ^ a₀ ≤ ‖(o : Ql p)‖ := by
  have hg : ∀ k, g₁ k ∈ Gal F := fun k => (Subgroup.mem_inf.1 (hG.1 k)).1
  choose o ho hc using hN
  let L : Matrix (Fin m × Fin m) (Fin m × Fin m) (OE E') :=
    Matrix.of fun k l => ∑ i, o (g₁ k * g₁ l) (mul_mem (hg k) (hg l)) i i
  refine ⟨L.det, ?_, ?_⟩
  · rw [RingHom.map_det]
    congr 1
    ext k l
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, L, map_sum, ho]
    rw [← hH _ (hg k) _ (hg l)]
    rfl
  · let Γ : Matrix (Fin m × Fin m) (Fin m × Fin m) (Ql p) :=
      Matrix.of fun k l => (AutomorphyLiftingStatement.gen R' (g₁ k * g₁ l)).val.trace
    have hΓ : ‖(p : Ql p)‖ ^ a₀ ≤ ‖Γ.det‖ := hG.2
    have eL : ((L.det : OE E') : Ql p) = (L.map fun x => (x : Ql p)).det :=
      RingHom.map_det (OE E').subtype L
    have heckeGeneratorPolynomial : ∀ g, (AutomorphyLiftingStatement.gen R' g).val.trace = ∑ i, (((R' g).val i i : Ol p) : Ql p) := fun g => rfl
    have hcl := GramDeterminantNorm.detClose (L.map fun x => (x : Ql p)) Γ
      (fun i j => GramDeterminantNorm.mem_integers_iff_norm_le_one₂₇.2 (LocalLiftingRing.nle _))
      (fun i j => by
        show (AutomorphyLiftingStatement.gen R' (g₁ i * g₁ j)).val.trace ∈ Ol p
        rw [heckeGeneratorPolynomial]; exact sum_mem fun i _ => SetLike.coe_mem _) (a₀ + 1)
      (fun k l => by
        simp only [Matrix.map_apply, Matrix.of_apply, L, Γ, heckeGeneratorPolynomial]
        push_cast
        rw [← Finset.sum_sub_distrib]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg (norm_nonneg _) _) fun i _ => ?_
        exact hc _ _ i i)
    rw [eL]
    by_contra hlt
    rw [not_le] at hlt
    have h1 : ‖(p : Ql p)‖ ^ (a₀ + 1) < ‖(p : Ql p)‖ ^ a₀ :=
      pow_lt_pow_right_of_lt_one₀ (norm_pos_iff.2 LocalLiftingRing.l_ne) LocalLiftingRing.norm_l (Nat.lt_succ_self _)
    have h2 := IsUltrametricDist.norm_add_le_max (L.map fun x => (x : Ql p)).det
      (Γ.det - (L.map fun x => (x : Ql p)).det)
    rw [add_sub_cancel] at h2
    have h3 : ‖Γ.det - (L.map fun x => (x : Ql p)).det‖ ≤ ‖(p : Ql p)‖ ^ (a₀ + 1) := by
      rw [norm_sub_rev]; exact hcl
    have := lt_of_le_of_lt h2 (max_lt hlt (lt_of_le_of_lt h3 h1))
    linarith

end GramDeterminantLift

theorem unrTr_holds : UnrTr := by
  intro m F p _ a₀ K E' R' g₁ ρ h hH hG hN hh htr
  have hg : ∀ k, g₁ k ∈ Gal F := fun k => (Subgroup.mem_inf.1 (hG.1 k)).1
  have hX : ∀ l, ((ρ h - 1) * ρ (g₁ l)).trace = 0 := by
    intro l
    rw [sub_mul, one_mul, ← hH h hh (g₁ l) (hg l), Matrix.trace_sub, htr _ (hg l), sub_self]
  have hd := GramDeterminantNorm.gram_smul (fun k => ρ (g₁ k)) (ρ h - 1) hX
  obtain ⟨o, ho, hno⟩ := GramDeterminantLift.gramLift (K := K) hH hG hN
  have hz : ∀ i j, truncationReduction₂ E' (Nat.sub_le K a₀) ((ρ h - 1) i j) = 0 := by
    intro i j
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective ((ρ h - 1) i j)
    have h0 : NormFunctor.mkT E' K (o * x) = 0 := by
      rw [map_mul, ho]
      have := congrArg (fun M => M i j) hd
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this
      rw [← this]; congr 1
    rw [← hx]
    exact GramDeterminantNorm.cancel o x hno h0
  ext i j
  have := hz i j
  rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
  rw [Matrix.map_apply, this, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

end WeightedShifting

end
end
