import Gln.ZilberPink.SiegelEffective.EffectiveHeightBound.PowerBounds
import Gln.ZilberPink.SiegelEffective.EffectiveStatements.Height.Part04
import Gln.ZilberPink.Siegel.AuxiliaryFunction.Scale.Shear
import Gln.ZilberPink.Siegel.AuxiliaryFunction.NoetherStep
set_option autoImplicit false
noncomputable section
section
namespace SiegelZilberPink.ScaleAuxiliaryFunction.ScaleShear
open MvPolynomial
theorem mul_mul_add_one_le_pow_succ {m C C' a e : ℕ} (he : e ≤ 64) (ha : a ≤ 2 * C + 5) (h : C' ≤ (512 * 64 ^ m * (e * C + 1)) ^ m) :
    a * C' * e + 1 ≤ (512 * 64 ^ (m + 1) * (C + 1)) ^ (m + 1) := by
  have p : 1 ≤ 64 ^ m := Nat.one_le_pow _ _ (by norm_num)
  have h1 : 512 * 64 ^ m * (e * C + 1) ≤ 512 * 64 ^ (m + 1) * (C + 1) := by
    rw [pow_succ, mul_assoc, mul_assoc, mul_assoc]
    gcongr
    nlinarith
  have h2 := h.trans (Nat.pow_le_pow_left h1 m)
  have h3 : 320 * (C + 1) + 1 ≤ 512 * 64 ^ (m + 1) * (C + 1) := by rw [pow_succ]; nlinarith
  have h4 : 1 ≤ (512 * 64 ^ (m + 1) * (C + 1)) ^ m := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ (512 * 64 ^ (m + 1) * (C + 1))]
  generalize (512 * 64 ^ (m + 1) * (C + 1)) ^ m = V at h2 h4
  have h5 : a * C' * e ≤ 5 * (C + 1) * V * 64 := by gcongr; omega
  nlinarith [Nat.mul_le_mul_left V h3]
theorem step_n (h1 : P1) (hS : ShearLeadingCoefficient) (h0 : H0) (h4 : H4) : ∃ e : ℕ, e ≤ 64 ∧ ∀ (m : ℕ) (F : Type) [Field F] [CharZero F]
    [IsAlgClosed F] (S : Fin (m + 1) → F) (f : MvPolynomial (Fin (m + 1)) ℤ) (Y : ℕ), f ≠ 0 → PolySizeLe f Y → aeval S f = 0 →
    ∃ S' : Fin m → F, ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L) (ξ' : Fin m → L)
      (ev : IntegralClosureRat T →+* F) (N X Z : ℕ), 2 ≤ X → (Y + 2) * Y + Y ≤ X → Model S' X Z T ξ' ev N →
      X ≤ X ^ e ∧ ∃ (ξ : Fin (m + 1) → L) (N' : ℕ), Model S (X ^ e) Z T ξ ev N' := by
  have p2 := SiegelEffective.BoundedByPower.id.add SiegelEffective.BoundedByPower.id
  have pr : SiegelEffective.BoundedByPower _ fun X => rt (X + X) := ((((((SiegelEffective.BoundedByPower.const 2).mul p2).mul p2).add p2).add (SiegelEffective.BoundedByPower.const 1)).add
    (p2.mul ((p2.mul p2).add p2))).add p2
  obtain ⟨e, e₁, he⟩ := SiegelEffective.BoundedByPower.ex <| (pr.add (p2.mul p2)).add ((SiegelEffective.BoundedByPower.const 8).mul SiegelEffective.BoundedByPower.id)
  refine ⟨e, by rw [e₁]; decide, fun m F _ _ _ S f Y f0 hf hS0 => ?_⟩
  clear e₁ pr
  obtain ⟨c, N₁, Q, N0, hc, nd, dY, lc, hQ, ev_Q⟩ := shear h1 hS f0 hf
  refine ⟨fun j => c 0 * S j.succ - c j.succ * S 0, fun σ L _ _ _ _ T ξ' ev N X Z X2 YX M => ?_⟩
  have he : rt (X + X) + (X + X) * (X + X) + 8 * X ≤ X ^ e := he X X2
  refine ⟨by omega, ?_⟩
  have cX : ∀ i, c i ≤ 2 ^ X := fun i => up_bd (hc i).2 (by omega)
  have c0 : (c 0 : L) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  have c0' : (c 0 : F) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  obtain ⟨w, w0, w1⟩ : ∃ w : Fin (m + 1) → L, w 0 = 0 ∧ ∀ j : Fin m, c 0 * w j.succ = ξ' j :=
    ⟨Fin.cons 0 fun j => ξ' j / c 0, rfl, fun j => mul_div_cancel₀ _ c0⟩
  have ν0 : 0 < N * c 0 := Nat.mul_pos M.pos (hc 0).1
  have hν := mul_bd M.le (cX 0)
  have hw : ∀ i, ElementSizeLe T ((N * c 0 : ℕ) * w i) (X + X) := Fin.cases (by rw [w0, mul_zero]; exact elementSizeLe_zero) fun j => by
    rw [Nat.cast_mul, mul_assoc, w1]; exact elementSizeLe_mono (M.hs j) (Nat.le_add_right _ _)
  have wq : ∀ i, w i ∈ IntegralClosureRat T := fun i => mem_integralClosureRat_of_natCast_mul ν0 (hw i).aq
  have vw : ∀ i, val ev (w i) + c i * (S 0 / c 0) = S i := Fin.cases (by rw [w0, val_zero]; field_simp; simp) fun j => by
    have := M.ev_eq j
    rw [← w1, val_mul ev (natCast_mem _ _) (wq _), val_natCast] at this
    field_simp
    linear_combination this
  obtain ⟨p, pm, pd, pc, pe⟩ := monic_of w (s := 0) nd lc N0 (by simp)
  simp only [map_zero, Polynomial.coeff_zero, sub_zero] at pc
  obtain ⟨t, tq, ht, vt⟩ := (h0 σ L T M.basis F).2 ev p (S 0 / c 0) pm
    (fun k => pc k ▸ mul_mem (aeval_mem _ wq _) (ratCast_mem_integralClosureRat T _)) (by
      have a := ev_Q F (fun i => val ev (w i)) (S 0 / c 0)
      simp only [vw] at a
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans (nd.trans pd.symm).le))] at a
      have b := congrArg (· * (((N₁ : ℚ)⁻¹ : ℚ) : F)) (a.trans hS0)
      simp only [Finset.sum_mul, zero_mul] at b
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) b
      rw [pc, val_mul ev (aeval_mem _ wq _) (ratCast_mem_integralClosureRat T _), val_aeval ev wq, val_rat, Polynomial.coeff_map, jZ_eq_aeval]
      ring)
  have hQ' : ∀ k, PolySizeLe (Q.coeff k) (X + X) := fun k => ps_mono (hQ k) (by omega)
  have hr := elementSizeLe_mul_root h1 h4 M.basis nd (by omega) lc N0 hQ' ν0 hν hw elementSizeLe_zero (by simp) ((pe t).1 ht)
  have hA := pow_bd hν (ps_const (lc ▸ hQ' _))
  have A0 : 0 < (N * c 0) ^ (X + X) * N₁.natAbs := Nat.mul_pos (pow_pos ν0 _) (Int.natAbs_pos.2 N0)
  generalize (N * c 0) ^ (X + X) * N₁.natAbs = A at hr hA A0
  have sq : (X + X) * (X + X) = 4 * (X * X) := by ring
  refine ⟨fun i => w i + c i * t, N * c 0 * A, M.basis, Nat.mul_pos ν0 A0, up_bd (mul_bd hν hA) (by omega), fun i => ?_,
    fun i => ?_, fun j => ?_, (rk_le _ ?_).2, M.indep⟩
  · have e1 : ((N * c 0 * A : ℕ) : L) * (w i + c i * t) =
        A * ((N * c 0 : ℕ) * w i) + (N * c 0 * c i : ℕ) * (A * t) := by push_cast; ring
    rw [e1]
    exact elementSizeLe_mono (elementSizeLe_add (Y := rt (X + X) + (X + X) * (X + X) + 4 * X) (elementSizeLe_mono (elementSizeLe_mul (elementSizeLe_natCast hA) (hw i)) (by omega))
      (elementSizeLe_mono (elementSizeLe_mul (elementSizeLe_natCast (mul_bd hν (cX i))) hr) (by omega))) (by omega)
  · rw [val_add ev (wq i) (mul_mem (natCast_mem _ _) tq), val_mul ev (natCast_mem _ _) tq, val_natCast, vt, vw]
  · obtain ⟨G, hG, eG⟩ := M.poly j
    have x2 : (X + 1 + 1) * X = X * X + 2 * X := by ring
    refine ⟨_, ps_mono (ps_comp hG fun i => ps_lin (cX 0) (cX i.succ) i.succ 0) (by omega), ?_⟩
    rw [comp_aeval_apply, ← eG]
    congr 2
    funext i
    simp [w0, ← w1]
    ring
  · have al : Algebra.IsAlgebraic (K0 T) L := M.basis.isAlgebraic_field
    have := fd_adjoin (K := K0 T) ξ'
    have wE : ∀ i, w i ∈ IntermediateField.adjoin (K0 T) (Set.range ξ') :=
      Fin.cases (w0 ▸ zero_mem _) fun j => by
        rw [eq_div_of_mul_eq c0 ((mul_comm _ _).trans (w1 j))]
        exact div_mem (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩) (natCast_mem _ _)
    have r1 := rk_root (K := IntermediateField.adjoin (K0 T) (Set.range ξ')) pm.ne_zero (fun k => by
      rw [range_sub, pc]; exact mul_mem (aeval_mem _ wE _) (SubfieldClass.ratCast_mem _ _)) ht
    rw [range_sub] at r1
    refine ((rk_of _).trans r1).mono subset_rfl (adjoin_sub (E := (IntermediateField.adjoin _ {t}).toSubfield)
      (fun a => IntermediateField.algebraMap_mem _ (⟨a, IntermediateField.algebraMap_mem _ a⟩ :
        IntermediateField.adjoin (K0 T) (Set.range ξ'))) (Set.range_subset_iff.2 fun i => add_mem
        (IntermediateField.algebraMap_mem _ (⟨w i, wE i⟩ : IntermediateField.adjoin (K0 T) (Set.range ξ')))
        (mul_mem (natCast_mem _ _) (IntermediateField.mem_adjoin_simple_self _ t))))
      ((Nat.mul_le_mul (show p.natDegree ≤ X by omega) M.rank).trans (by omega))
theorem exists_bounded_model (h1 : P1) (hS : ShearLeadingCoefficient) (h0 : H0) (h4 : H4) : ∀ m C : ℕ, ∃ C' : ℕ, C' ≤ (512 * 64 ^ m * (C + 1)) ^ m ∧
    ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) (P : ℕ),
    2 ≤ P → ∃ (r X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin r → L) (ξ : Fin m → L)
      (ev : IntegralClosureRat T →+* F) (N : ℕ), r ≤ m ∧ P ≤ X ∧ X ≤ P ^ C' ∧ Model S X (X ^ C) T ξ ev N := by
  obtain ⟨e, b₀, st⟩ := step_n h1 hS h0 h4
  intro m
  induction m with
  | zero =>
    refine fun C => ⟨1, by simp, fun F _ _ _ S P P2 => ?_⟩
    obtain ⟨L, _, _, _, T, ev, M⟩ := generic h0 S (Z := P ^ C) P2 fun f _ hf => by
      rw [eq_C_of_isEmpty f] at hf ⊢
      rw [show f.coeff 0 = 0 by simpa using hf, map_zero]
    exact ⟨0, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, by simp, M⟩
  | succ m ih =>
    intro C
    obtain ⟨C', b₁, ih⟩ := ih (e * C)
    have pC : SiegelEffective.BoundedByPower C fun P => P ^ C := fun _ _ => le_rfl
    obtain ⟨a, e₁, ha⟩ := SiegelEffective.BoundedByPower.ex <| (((pC.add (SiegelEffective.BoundedByPower.const 2)).mul pC).add pC).add SiegelEffective.BoundedByPower.id
    refine ⟨a * C' * e + 1, mul_mul_add_one_le_pow_succ b₀ (by omega) b₁, fun F _ _ _ S P P2 => ?_⟩
    clear e₁ b₁
    by_cases h : Indep S (P ^ C)
    · obtain ⟨L, _, _, _, T, ev, M⟩ := generic h0 S P2 h
      exact ⟨m + 1, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, Nat.le_self_pow (by omega) P, M⟩
    unfold Indep at h
    push Not at h
    obtain ⟨f, hf, e0, f0⟩ := h
    obtain ⟨S', st⟩ := st m F S f _ f0 hf e0
    have ha : (P ^ C + 2) * P ^ C + P ^ C + P ≤ P ^ a := ha P P2
    obtain ⟨r, X, L, _, _, _, T, ξ', ev, N, rm, PX, XP, M⟩ := ih F S' (P ^ a) (by omega)
    obtain ⟨Xe, ξ, N', M'⟩ := st _ L T ξ' ev N X _ (by omega) (by omega) M
    rw [pow_mul] at M'
    refine ⟨r, X ^ e, L, _, _, inferInstance, T, ξ, ev, N', by omega, by omega, ?_, M'⟩
    refine (Nat.pow_le_pow_left XP e).trans ?_
    rw [← pow_mul, ← pow_mul, ← mul_assoc]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
theorem effectiveAlgebraicBoundFirst_of (h1 : P1) (hS : ShearLeadingCoefficient) (h0 : H0) (h4 : H4) : EffectiveAlgebraicBoundFirst := fun m C R₀ hR hm₀ hC₀ =>
  let ⟨C', b, h⟩ := exists_bounded_model h1 hS h0 h4 m C
  ⟨C', b.trans (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 0 hm₀)
    have b1 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 0 hC₀)
    refine SiegelEffective.up (SiegelEffective.step (k := 0) hR ?_)
    repeat' first
      | with_reducible exact b0 _
      | with_reducible exact b1 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), h⟩
end SiegelZilberPink.ScaleAuxiliaryFunction.ScaleShear
end

section
namespace SiegelZilberPink.ScaleAuxiliaryFunction
open Polynomial
variable {σ τ L : Type} [Field L] [CharZero L] {T : σ → L}
theorem effectiveAlgebraicBoundSecond_of (p1 : P1) (sh : ShearLeadingCoefficient) (h3 : H3) (h6 : H6) (sc1 : EffectiveAlgebraicBoundFirst) : EffectiveAlgebraicBoundSecond := by
  intro m C R₀ hR hm₀ hC₀
  let fA : ℕ → ℕ := fun X => (X * X + 2) * (X * X) + (X + 1) * X + X * X + X + 3
  let fB : ℕ → ℕ := fun X => 8 * (fA X * fA X)
  obtain ⟨c, b₀, hc⟩ : ∃ c, c ≤ R₀ ∧ ∀ W, 2 ≤ W → (fun X => 4 * (fB X * X) + 4 * (X * fA X) + 4 * fA X) W ≤ W ^ c := by
    have xx := SiegelEffective.BoundedByPower.id.mul SiegelEffective.BoundedByPower.id
    have bA : SiegelEffective.BoundedByPower _ fA := (((((xx.add (SiegelEffective.BoundedByPower.const 2)).mul xx).add ((SiegelEffective.BoundedByPower.id.add (SiegelEffective.BoundedByPower.const 1)).mul SiegelEffective.BoundedByPower.id)).add xx).add
      SiegelEffective.BoundedByPower.id).add (SiegelEffective.BoundedByPower.const 3)
    refine ⟨_, ?_, (((SiegelEffective.BoundedByPower.const 4).mul (((SiegelEffective.BoundedByPower.const 8).mul (bA.mul bA)).mul SiegelEffective.BoundedByPower.id)).add ((SiegelEffective.BoundedByPower.const 4).mul (SiegelEffective.BoundedByPower.id.mul bA))).add
      ((SiegelEffective.BoundedByPower.const 4).mul bA)⟩
    exact le_trans (by decide) hR
  obtain ⟨C', b₁, sc1⟩ := sc1 m (c * (C + 1)) _ (hR.E 1) (SiegelEffective.up0 1 hm₀) (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 0 b₀)
    have b1 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 0 hC₀)
    refine SiegelEffective.up (SiegelEffective.step (k := 0) hR ?_)
    repeat' first
      | with_reducible exact b0 _
      | with_reducible exact b1 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done))
  rw [SiegelEffective.E_E] at b₁
  refine ⟨C' * c, (by
    have b0 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up0 4 b₀)
    have b1 := fun j => SiegelEffective.Le.atom (j := j) (SiegelEffective.up (k := 4) b₁)
    refine SiegelEffective.up (SiegelEffective.step (k := 4) hR ?_)
    repeat' first
      | with_reducible exact b0 _
      | with_reducible exact b1 _
      | with_reducible apply SiegelEffective.Le.add
      | with_reducible apply SiegelEffective.Le.mul
      | with_reducible apply SiegelEffective.Le.pow
      | with_reducible apply SiegelEffective.Le.fact
      | with_reducible apply SiegelEffective.Le.max
      | with_reducible apply SiegelEffective.LeR.ceil
      | with_reducible apply SiegelEffective.LeR.cast
      | with_reducible apply SiegelEffective.LeR.add
      | with_reducible apply SiegelEffective.LeR.mul
      | with_reducible apply SiegelEffective.LeR.pow
      | with_reducible apply SiegelEffective.LeR.max
      | with_reducible apply SiegelEffective.Le.card2
      | with_reducible apply SiegelEffective.Le.card4
      | (apply SiegelEffective.Le.lit; decide)
      | (apply SiegelEffective.LeR.lit; norm_num; done)), ?_⟩
  clear b₁
  intro F _ _ _ S i₀ P hS hP
  obtain ⟨r, X, L, _, _, _, T, ξ, ev, N, rm, PX, XP, M⟩ := sc1 F S P hP
  have hc : 4 * (fB X * X) + 4 * (X * fA X) + 4 * fA X ≤ X ^ c := hc X (by omega)
  have YP : X ^ c ≤ P ^ (C' * c) := by rw [pow_mul]; exact Nat.pow_le_pow_left XP c
  have hA : fA X = (X * X + 2) * (X * X) + (X + 1) * X + X * X + X + 3 := rfl
  have hB : fB X = 8 * (fA X * fA X) := rfl
  generalize fA X = A at *
  have := M.basis.isAlgebraic_field
  choose Gs sG eG using M.poly
  have ξA : ∀ i, ξ i ∈ IntegralClosureRat T := fun i => mem_integralClosureRat_of_nat_mul M.pos (M.hs i).aq
  have : FiniteDimensional (K0 T) (IntermediateField.adjoin (K0 T) (Set.range ξ)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have dg : deg T (N * ξ i₀) ≤ X := (deg_le' (mul_mem (natCast_mem _ N)
    (IntermediateField.subset_adjoin (K0 T) _ (Set.mem_range_self i₀)))).trans M.rank
  obtain ⟨p, -, pd, pe, ps⟩ := h3 _ L T M.basis _ (M.hs i₀).1
  have ps : ∀ k, PS (p.coeff k) (X * X) (2 ^ ((X + 1) * X)) := fun k => (ps X _ (o2 X) (M.hs i₀) k).mono
    (Nat.mul_le_mul_right X (by omega)) ((Bd.two X).pow dg).2
  have G0 : p.coeff 0 ≠ 0 := fun e => by
    have h := congrArg (coeff · 0) pe
    simp only [coeff_map, e, map_zero] at h
    have := (minpoly.coeff_zero_eq_zero (Algebra.IsIntegral.isIntegral _)).1 ((map_eq_zero _).1 h.symm)
    exact hS (by rw [← M.ev_eq, (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 M.pos.ne'), val_zero])
  have cG : ∀ f, MvPolynomial.aeval ξ (MvPolynomial.aeval Gs f) = intPolyEval T f := fun f => by
    rw [MvPolynomial.comp_aeval_apply]; simp only [eG]; rfl
  have bN := Bd.of M.le
  have xA := Nat.mul_le_mul_left X (show X * X ≤ A by omega)
  obtain ⟨Q, sQ, eQ⟩ : ∃ Q, PS Q (X ^ c) (2 ^ X ^ c) ∧ intPolyEval T (p.coeff 0) = ξ i₀ * MvPolynomial.aeval ξ Q := by
    have sN : ∀ n : ℤ, n.natAbs = N → PS (MvPolynomial.C n : MvPolynomial (Fin m) ℤ) 0 (2 ^ X) := fun n hn =>
      (PS.C n).mono le_rfl (by rw [← Int.cast_abs, ← Nat.cast_natAbs, hn]; exact bN.2)
    refine ⟨MvPolynomial.C (-N : ℤ) * ∑ k ∈ Finset.range X, MvPolynomial.aeval Gs (p.coeff (k + 1)) *
      (MvPolynomial.C (N : ℤ) * MvPolynomial.X i₀) ^ k, ((sN _ (by simp)).mul (PS.sum _ fun k hk =>
        ((ps (k + 1)).comp (o2 X) sG).mul ((((sN _ (by simp)).mul (PS.X i₀)).pow k).mono (D' := X) (B' := 2 ^ (X * X))
          (by simpa using (Finset.mem_range.1 hk).le)
          (by rw [mul_one]; exact ((Bd.tp X).pow (Finset.mem_range.1 hk).le).2)))).mono (by omega)
      (((Bd.tp X).mul ((Bd.nat (Finset.card_range X).le).mul (((Bd.tp _).mul ((Bd.tp X).pow le_rfl)).mul
        (Bd.tp _)))).le (by omega)), ?_⟩
    have e : p.eval₂ (intPolyEval T) (N * ξ i₀) = 0 := by rw [← eval_map, pe, eval_map_algebraMap, minpoly.aeval]
    rw [eval₂_eq_sum_range' _ (show p.natDegree < X + 1 by omega), Finset.sum_range_succ', pow_zero, mul_one] at e
    simp only [map_mul, map_sum, map_pow, cG, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_right e, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp; ring
  have ps0 := ps 0
  generalize p.coeff 0 = G at G0 eQ ps0
  by_cases d0 : G.totalDegree = 0
  · obtain ⟨g, hg⟩ : ∃ g, G = MvPolynomial.C g := ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 d0⟩
    refine .inl ⟨g, Q, fun e => G0 (by rw [hg, e, map_zero]), ?_, ?_⟩
    · have := ((hg ▸ ps0 : PS (MvPolynomial.C g) _ _).mono le_rfl ((Bd.tp _).le (b := P ^ (C' * c)) (by omega)))
        0 1 le_rfl (by simp)
      have h : |(g : ℝ)| ≤ 2 ^ P ^ (C' * c) := by simpa using this
      exact_mod_cast h
    · have := congrArg (val ev) eQ
      rw [hg, val_mul ev (ξA _) (aeval_mem _ ξA Q), val_aeval ev ξA] at this
      simpa [M.ev_eq] using this
  obtain rfl | ⟨n, rfl⟩ := r.eq_zero_or_eq_succ_pred.imp id fun e => (⟨_, e⟩ : ∃ n, r = n + 1)
  · exact absurd (by rw [MvPolynomial.eq_C_of_isEmpty G, MvPolynomial.totalDegree_C]) d0
  obtain ⟨e, ν, ν0, he, q1, q2, q3⟩ := sh _ G G0
  have dG := (p1 _ _ _ _ ps0).1
  let H : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℤ := Fin.cons G fun j =>
    MvPolynomial.C (e 0 : ℤ) * MvPolynomial.X j.succ - MvPolynomial.C (e j.succ : ℤ) * MvPolynomial.X 0
  have sH : ∀ j, PS (H j) A (2 ^ A) := by
    have : ∀ i k : Fin (n + 1), PS (MvPolynomial.C (e i : ℤ) * MvPolynomial.X k) A (2 ^ (X * X + 1)) := fun i k =>
      ((PS.C _).mul (PS.X k)).mono (by omega) (by simpa using (Bd.nat ((he i).2.trans (Nat.succ_le_succ dG))).2)
    exact Fin.cases (ps0.mono (by omega) ((Bd.tp _).le (by omega))) fun j =>
      ((this _ _).sub (this _ _)).mono le_rfl (((Bd.tp _).add (Bd.tp _)).le (by omega))
  let T' : Fin (n + 1) → L := fun j => intPolyEval T (H j)
  let b : Fin (n + 1) → L := Fin.cons 0 fun j => T' j.succ / e 0
  have e0 : (e 0 : L) ≠ 0 := Nat.cast_ne_zero.2 (by have := (he 0).1; omega)
  have eT : ∀ i, T i = b i + e i * (T 0 / e 0) := Fin.cases (by simp [b]; field_simp) fun j => by
    simp [b, T', H]; field_simp; ring
  have eV := eval_shear e G b (T 0 / e 0)
  simp only [← eT] at eV
  change _ = T' 0 at eV
  obtain ⟨N', n0, n1, n2⟩ := step (T := T') p1 (b := b) (c := e) (N := e 0) (X := A) (by omega) (he 0).1
    (((he 0).2.trans (by omega)).trans Nat.lt_two_pow_self.le) (Fin.cases (by simpa [b] using HasPolyHouseBound.zero (by positivity))
      fun j => by simpa [b, mul_div_cancel₀ _ e0] using (HasPolyHouseBound.var (T := T') j.succ).mono (by omega) (o2 A))
    (fun i => (he i).2.trans (by omega)) ν0 (Nat.pos_of_ne_zero d0) (by omega) q1 q2 (fun k => (q3 _ _ ps0 k).mono
      (by omega) (by
        have := (((Bd.nat (le_refl (X * X + 2))).pow (le_refl (X * X))).mul (Bd.tp ((X + 1) * X))).le (b := A) (by omega)
        exact_mod_cast this)) ((HasPolyHouseBound.var 0).mono (by omega) (o2 A)) eV
  simp only [← eT, ← hB] at n1 n2
  have TA : ∀ i, T i ∈ IntegralClosureRat T' := fun i => mem_integralClosureRat_of_nat_mul n0 (n2 i).aq
  have eA : IntegralClosureRat T' = IntegralClosureRat T := le_antisymm
    (fun a ha => mem_integralClosureRat.2 fun O h1 h2 => mem_integralClosureRat.1 ha O (fun j => aeval_mem O h1 _) h2)
    fun a ha => mem_integralClosureRat.2 fun O h1 h2 => mem_integralClosureRat.1 ha O (fun j => mem_integralClosureRat.1 (TA j) O h1 h2) h2
  have bs := rebase M.basis TA
  obtain ⟨ev', hev⟩ : ∃ ev' : IntegralClosureRat T' →+* F, ∀ a, val ev' a = val ev a := by
    rw [eA]; exact ⟨ev, fun _ => rfl⟩
  have k1 : K0 T' ≤ K0 T := K0_le fun j => aeval_mem _ (T_K0 T) _
  have k2 : K0 T ≤ K0 ξ := K0_le fun j => eG j ▸ aeval_mem _ (T_K0 ξ) _
  have bK : ∀ i, b i ∈ K0 T' := Fin.cases (zero_mem _) fun j => div_mem (T_K0 T' _) (natCast_mem _ _)
  have bN' := Bd.of n1
  refine .inr ⟨n, X ^ c, L, _, ‹_›, ‹_›, T', ξ, ev', N' ^ X * N, rm, by omega, YP, ⟨bs, Nat.mul_pos (pow_pos n0 X) M.pos,
    by exact_mod_cast ((bN'.pow (le_refl X)).mul bN).le (b := X ^ c) (by omega), fun i => ?_,
    fun i => (hev _).trans (M.ev_eq i), fun j => ⟨_, ((sH j).comp (o2 X) sG).mono (by omega)
      (((Bd.tp A).mul ((Bd.tp X).pow le_rfl)).le (by omega)), cG _⟩, ?_, fun f sf hf => ?_⟩, Q, sQ, eQ⟩
  · rw [Nat.cast_mul, mul_assoc]
    exact (scale n0 (o2 _) n2 ((h6 _ L T M.basis _ X _ (o2 X)).1 (M.hs i)) (eA ▸ (M.hs i).2)).mono (by omega)
      (((bN'.pow le_rfl).mul ((Bd.tp X).mul ((Bd.tp _).pow le_rfl))).le (by omega))
  · have r1 := rk_le k1 (div_mem (T_K0 T 0) (natCast_mem _ (e 0))) bK eT (p := map (intPolyEval b) _ - Polynomial.C (T' 0))
      (fun h => by
        have := congrArg (coeff · G.totalDegree) h
        simp only [coeff_sub, coeff_map, q2, coeff_C_of_ne_zero d0] at this
        simp [ν0] at this)
      (fun k => by
        rw [coeff_sub, coeff_map, coeff_C]
        exact sub_mem (aeval_mem _ bK _) (by split_ifs; exacts [T_K0 T' 0, zero_mem _]))
      ((eval_sub _ _ _).trans (sub_eq_zero.2 (((eval_map _ _).trans eV).trans eval_C.symm)))
    rw [natDegree_sub_C] at r1
    have r2 := M.rank
    rw [rk_eq k2] at r2
    rw [rk_eq (k1.trans k2), ← IntermediateField.relfinrank_mul_relfinrank k1 k2, mul_comm]
    exact (Nat.mul_le_mul r2 (r1.trans (natDegree_map_le.trans (q1.trans_le dG)))).trans (by omega)
  · have z1 : (A + 1) * (X ^ c) ^ C ≤ X ^ (c * (C + 1)) := by
      rw [pow_mul, pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at z1
    have := M.indep _ ((sf.comp (o2 A) sH).mono (by omega) (((Bd.tp _).mul ((Bd.tp A).pow le_rfl)).le (by omega))) (by
      rw [MvPolynomial.comp_aeval_apply, ← hf]
      simp only [hev]
      simp only [T', jZ_eq_aeval, val_aeval ev (apply_mem_integralClosureRat T)])
    refine jZ_injective bs.1 ?_
    have h := congrArg (MvPolynomial.aeval T) this
    rw [MvPolynomial.comp_aeval_apply] at h
    exact h.trans ((map_zero _).trans (map_zero _).symm)
end SiegelZilberPink.ScaleAuxiliaryFunction
end
