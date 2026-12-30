import Gln.ZilberPink.SiegelEffective.ScaleArithmetic
import Gln.ZilberPink.SiegelEffective.ThetaConstantsClass.ReducedPoint
import Gln.ZilberPink.SiegelEffective.ThetaConstantsClass.ComplexFunctions

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelEffective
namespace PfaffianBoxChart
open SiegelZilberPink Finset Matrix KhovanskiiBound.A
open KhovanskiiBound (Fn W Noe)
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace UpperTriangleIndex sym upperTriangleCoords)
open scoped ContDiff Real
variable {g : ℕ}

theorem fromBlocks_entry_of_const_of_entries {X : Type} {P : (X → ℂ) → Prop} (hc : ∀ z, P fun _ => z) {S : X → Pt g} (hS : ∀ i j, P fun x => S x i j)
    (a a' : Fin g ⊕ Fin g) : P fun x => (fromBlocks 1 (S x) 0 1 : Mat g ℂ) a a' := by
  rcases a with a | a <;> rcases a' with a' | a'
  exacts [hc _, hS _ _, hc _, hc _]

theorem sym_P {X : Type} {P : (X → ℂ) → Prop} {w : X → SymmetricCoordinateSpace g} (hw : ∀ p, P fun x => w x p) (i j : Fin g) :
    P fun x => sym (w x) i j := by
  obtain ⟨p, hp⟩ := sym_ent i j
  simp only [hp]
  exact hw p

theorem noetherian_layerFour {b : ℕ} (hg : g + 14 ≤ b) : Noe b (L4 g) :=
  noe_mono_degree ((KhovanskiiBound.A.alg_holds.1 _ _ _ 0).2.2.2.2.2.2.1 (chain4 g).1).1 hg

variable {M b B : ℕ} {ν : Type} [Fintype ν] {φ : ν → SymmetricCoordinateSpace g → ℂ} {ψ : SymmetricCoordinateSpace g → SymmetricCoordinateSpace g} {δ : UpperTriangleIndex g → SymmetricCoordinateSpace g → SymmetricCoordinateSpace g}
  {G : SymmetricCoordinateSpace g → Mat g ℂ} {s : SymmetricCoordinateSpace g → ℂ} {T : (Cx g → ℝ) → SymmetricCoordinateSpace g} {L : List (Fn (Cx g))}

theorem pdC_comp_eq_sum_fderiv (Ta : ContDiff ℝ ω T) (Td : ∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => sg t k) t ξ • δ k (T t))
    {f : SymmetricCoordinateSpace g → ℂ} {t : Cx g → ℝ} (hf : DifferentiableAt ℂ f (T t)) (j : Cx g) :
    pdC j (fun t => f (T t)) t = ∑ k, pdC j (fun t => sg t k) t * fderiv ℂ f (T t) (δ k (T t)) := by
  rw [pdC, (fd_chain hf (Ta.differentiable (by simp) t) _).2, Td, map_sum]
  simp only [map_smul, smul_eq_mul, pdC]

omit [Fintype ν] in
theorem wc_comp_of_pl (wca : ComplexFunctionCalculus) (TR : ∀ t, T t ∈ SiegelReducedSet g) (hφ : ∀ a, HasComplexDegreeLe L 1 fun t => φ a (T t)) {f : SymmetricCoordinateSpace g → ℂ} (hf : IsPolynomialOnReducedSet φ b f) :
    HasComplexDegreeLe L b fun t => f (T t) := by
  obtain ⟨P, h1, h2⟩ := hf
  simp only [h2 _ (TR _)]
  exact hasComplexDegreeLe_mono ((wca _ L 1 b 0 0).2.2.2.1 ν _ P hφ h1) (mul_one b).le

theorem step1 (kc : ChainRegularZeroBound) (adj : RegularZeroBoundAdjoinAlgebraic) (wca : ComplexFunctionCalculus) (h : Pkg M b φ ψ δ G s) (hg : g + 14 ≤ b) (hB : 16 * (b * b) ≤ B)
    (Ta : ContDiff ℝ ω T) (TR : ∀ t, T t ∈ SiegelReducedSet g ∧ T t + ψ (T t) = sg t)
    (Td : ∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => sg t k) t ξ • δ k (T t)) :
    ∃ L, (∀ u ∈ L4 g, u ∈ L) ∧ (∀ a, HasComplexDegreeLe L 1 fun t => φ a (T t)) ∧ Noe (3 * b) L ∧ RegularZeroBoundWithCopies L 5 B := by
  obtain ⟨L, a1, a2, a3, a4⟩ := (wca _ (L4 g) (3 * b) 0 0 0).2.2.2.2 ν fun a t => φ a (T t)
  have an : ∀ a, ContDiff ℝ ω fun t => φ a (T t) := fun a => contDiff_comp_of_analyticAt (fun t => h.an a _ (TR t).1) Ta
  have b1 : 16 * b ≤ B := by nlinarith
  have q := fun a => show ∃ q : ℕ → RealDomainComplexFunction (Cx g), (∀ k, HasComplexDegreeLe (L4 g) B (q k)) ∧
      (∀ t, ∑ k ∈ range (B + 1), q k t * φ a (T t) ^ k = 0) ∧
      ∃ t, ∑ k ∈ range B, (k + 1) * q (k + 1) t * φ a (T t) ^ k ≠ 0 by
    obtain ⟨P, p0, p1, p2⟩ := h.alg a
    obtain ⟨R, r1, r2, ⟨k, r3⟩, r4⟩ := coef p0 p1 (show b ≤ B by omega)
    refine sep (fun c _ => hasComplexDegreeLe_const_mul c) _ (show b ≤ B by omega)
      (q := fun k t => MvPolynomial.eval (fun p => Complex.exp (2 * π * Complex.I * sg t p)) (R k))
      (fun k => hasComplexDegreeLe_mono ((wca _ (L4 g) 7 b 0 0).2.2.2.1 _ _ (R k) hasComplexDegreeLe_exp_sg (r1 k)) (by omega))
      (fun k l t => by rw [r2 k l, map_zero]) (fun t => ?_) ⟨k, not_forall.1 fun e => r3 (zariski_dense_exp_box e)⟩
    rw [r4, ← (TR t).2]
    exact p2 _ (TR t).1
  choose q q1 q2 q3 using q
  refine ⟨L, a2, a3, a4 (noetherian_layerFour (by omega)) fun a => ⟨fun _ => (an a).of_le le_top, fun j => ?_⟩,
    adj _ (L4 g) L 4 B ν _ q (by omega) (kc _ _ B (by omega) ((length_L4_le g).trans (by nlinarith))
      (((KhovanskiiBound.A.alg_holds.1 _ _ _ 0).2.2.2.2.2.2.1 (chain4 g).1).2.1 _ (by omega))) (fun u hu => (noetherian_layerFour hg u hu).1)
      (h.card.trans (by omega)) (fun a _ => (an a).of_le le_top) q1 q2 (fun a => dense_ne (ContDiff.sum fun k _ =>
        (contDiff_const.mul (contDiff_analytic_of_wc (chain4 g).2 (q1 a _))).mul ((an a).pow k)) (q3 a)) a1⟩
  rw [show pdC j (fun t => φ a (T t)) = _ from funext fun t => pdC_comp_eq_sum_fderiv Ta Td (h.an a _ (TR t).1).differentiableAt j]
  exact hasComplexDegreeLe_sum _ fun k => hasComplexDegreeLe_mono (hasComplexDegreeLe_mul (hasComplexDegreeLe_of_subset a2 ((smC_and_wc_pdC wca (wc_three_sg k) (noetherian_layerFour hg)).2 j))
    (wc_comp_of_pl wca (fun t => (TR t).1) a3 (h.clo a k))) (by omega)

def fam (g : ℕ) : Tri g ⊕ (Fin g × Fin g) ⊕ Fin g → Fn (Cx g) :=
  Sum.elim xx (Sum.elim (fun p => nu p.1 p.2) fun k => ee (k + 1))

theorem fam_bd (l : Tri g ⊕ (Fin g × Fin g) ⊕ Fin g) : fam g l ∈ W (L4 g) ^ (g + 1) ∧ ∀ t, |fam g l t| ≤ 4 ^ g := by
  have c : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  rcases l with p | p | k
  · exact ⟨KhovanskiiBound.A.up (by omega) (pow_layerTwo_le_pow_layerFour (th_mem (.inl p))), fun t => (th_lt _).le.trans c⟩
  · exact ⟨KhovanskiiBound.A.up (by omega) (pow_layerTwo_le_pow_layerFour (nu_mem p.1 p.2)), fun t => ((uni t).le _ _).trans c⟩
  · exact ⟨KhovanskiiBound.A.up (by omega) (pow_layerTwo_le_pow_layerFour (ee_mem_W_pow (k + 1))), fun t => (abs_of_pos (partialProduct_pos _ t)).trans_le
      ((ee_le_four_pow_mul (Nat.zero_le _) k.2 t).trans_eq (mul_one _))⟩

theorem step2 (lin : RegularZeroBoundLinearSystem) (wca : ComplexFunctionCalculus) (h : Pkg M b φ ψ δ G s) (hg : g + 14 ≤ b) (hn : nn g ≤ b) (hB : 16 * (b * b) ≤ B)
    (hB' : b ^ 8 ≤ B) (Ta : ContDiff ℝ ω T) (TR : ∀ t, T t ∈ SiegelReducedSet g ∧ T t + ψ (T t) = sg t)
    (Td : ∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => sg t k) t ξ • δ k (T t))
    (Tn : ∀ t ξ, nw (T t) (fderiv ℝ T t ξ) ≤ (nn g : ℝ) ^ 7 * ∑ l, |fderiv ℝ (fam g l) t ξ|)
    (l1 : ∀ u ∈ L4 g, u ∈ L) (l2 : ∀ a, HasComplexDegreeLe L 1 fun t => φ a (T t)) (l3 : Noe (3 * b) L) (l4 : RegularZeroBoundWithCopies L 5 B) :
    ∃ L', (∀ u ∈ L, u ∈ L') ∧ (∀ a a', HasComplexDegreeLe L' 4 fun t => G (T t) a a') ∧ Noe (4 * b) L' ∧ RegularZeroBoundWithCopies L' 9 B := by
  have b1 : 16 * b ≤ B := by nlinarith
  have bB : (b : ℝ) ≤ B := Nat.cast_le.2 (by omega)
  obtain ⟨C, hC⟩ : ∃ C : SymmetricCoordinateSpace g → Mat g ℂ, C = fun v => G v * fromBlocks 1 (-sym (v + ψ v)) 0 1 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : (Cx g → ℝ) → Mat g ℂ, P = fun t => fromBlocks 1 (sym (sg t)) 0 1 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : (Cx g → ℝ) → Mat g ℂ, N = fun t => fromBlocks 1 (-sym (sg t)) 0 1 := ⟨_, rfl⟩
  have bd : ∀ i j, Tm (fun _ => b) fun v => C v i j := hC ▸ h.bd
  have e0 : G = fun v => C v * fromBlocks 1 (sym (v + ψ v)) 0 1 := funext fun v => by
    rw [hC, Matrix.mul_assoc, fromBlocks_neg_mul_fromBlocks_eq_one, Matrix.mul_one]
  have e1 : ∀ t, G (T t) = C (T t) * P t := fun t => by simp only [hP, ← (TR t).2]; exact congrFun e0 _
  have e2 : ∀ t, C (T t) = G (T t) * N t := fun t => by simp only [hN, ← (TR t).2, hC]
  have Pw : ∀ i j, HasComplexDegreeLe (L4 g) 3 fun t => P t i j := hP ▸ fromBlocks_entry_of_const_of_entries (hasComplexDegreeLe_const 3) (sym_P wc_three_sg)
  have Nw : ∀ i j, HasComplexDegreeLe (L4 g) 3 fun t => N t i j := hN ▸ fromBlocks_entry_of_const_of_entries (hasComplexDegreeLe_const 3) fun i j => hasComplexDegreeLe_neg (sym_P wc_three_sg i j)
  have Gd : ∀ t i j, DifferentiableAt ℂ (fun v => G v i j) (T t) := fun t i j => by
    rw [e0]
    simp only [Matrix.mul_apply]
    exact .fun_sum fun k _ => (bd i k _ (TR t).1).1.differentiableAt.fun_mul
      (fromBlocks_entry_of_const_of_entries (P := fun f => DifferentiableAt ℂ f (T t)) differentiableAt_const
        (sym_P (P := fun f => DifferentiableAt ℂ f (T t)) fun p => (differentiableAt_apply p _).fun_add (h.small p _ (TR t).1).1.differentiableAt) k j)
  have an : ∀ i j, SmC fun t => C (T t) i j := fun i j _ => (contDiff_comp_of_analyticAt (fun t => (bd i j _ (TR t).1).1) Ta).of_le le_top
  choose Ω o1 o2 using h.lin
  obtain ⟨O, hO⟩ : ∃ O : Cx g → (Cx g → ℝ) → Mat g ℂ, O = fun j t => P t *
    ((∑ k, pdC j (fun t => sg t k) t • Ω k (T t)) * N t + of fun a a' => pdC j (fun t => N t a a') t) := ⟨_, rfl⟩
  have Ow : ∀ j a a', HasComplexDegreeLe L (3 * b) fun t => O j t a a' := fun j a a' => by
    rw [hO]
    refine hasComplexDegreeLe_mono (wc_matrix_mul (fun a a' => hasComplexDegreeLe_of_subset l1 (Pw a a')) (D' := 3 + b + b + 3) (fun a a' => ?_) a a') (by omega)
    simp only [Matrix.add_apply, of_apply]
    refine hasComplexDegreeLe_add (wc_matrix_mul (fun a a' => ?_) (fun a a' => hasComplexDegreeLe_of_subset l1 (Nw a a')) a a')
      (hasComplexDegreeLe_mono (hasComplexDegreeLe_of_subset l1 ((smC_and_wc_pdC wca (Nw a a') (noetherian_layerFour hg)).2 j)) (by omega))
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact hasComplexDegreeLe_sum _ fun k => hasComplexDegreeLe_mul (hasComplexDegreeLe_of_subset l1 ((smC_and_wc_pdC wca (wc_three_sg k) (noetherian_layerFour hg)).2 j))
      (wc_comp_of_pl wca (fun t => (TR t).1) l2 (o1 k a a'))
  have Od : ∀ j t a a', pdC j (fun t => C (T t) a a') t = (C (T t) * O j t) a a' := fun j t a a' => by
    have k : (of fun a a' => fderiv ℝ (fun t => G (T t) a a') t (Pi.single j 1)) =
        G (T t) * ∑ k, pdC j (fun t => sg t k) t • Ω k (T t) := Matrix.ext fun a a' => by
      refine (pdC_comp_eq_sum_fderiv Ta Td (Gd t a a') j).trans ?_
      simp only [o2 _ _ (TR t).1, Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hO, ← Matrix.mul_assoc, ← e1, Matrix.mul_add, ← Matrix.mul_assoc, ← k]
    simp only [e2]
    exact fderiv_matrix_mul_apply (fun a a' => (fd_chain (Gd t a a') (Ta.differentiable (by simp) t) 0).1)
      (fun a a' => (contDiff_analytic_of_wc (chain4 g).2 (Nw a a')).differentiable (by simp) t) a a'
  choose C' c1 c2 using fun t => exists_right_inverse_mul_fromBlocks_norm_le (b := b) (Matrix.ext fun i j => sym_comm (T t + ψ (T t)) j i) (h.sp _ (TR t).1).1
    fun i j => (h.bd i j _ (TR t).1).2.1
  obtain ⟨L', a1, a2, a3, a4⟩ := (wca _ L (4 * b) 0 0 0).2.2.2.2 _ fun (p : _ × _) t => C (T t) p.1 p.2
  have ct := card_tri g
  have b0 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (by omega)
  have b8 : (b : ℝ) ^ 8 ≤ B := by exact_mod_cast hB'
  refine ⟨L', a2, fun a a' => ?_, a4 (noe_mono_degree l3 (by omega)) fun p => ⟨an _ _, fun j => ?_⟩,
    lin _ L L' 5 B _ _ (fun t => C (T t)) C' O (fam g) (by omega) (by omega) l4 (noe_mono_degree l3 (by omega))
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
      (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; nlinarith) an
      (fun j a a' => hasComplexDegreeLe_mono (Ow j a a') (by omega)) Od
      (fun t => ⟨hC ▸ c1 t, fun a a' => ⟨(bd a a' _ (TR t).1).2.1.trans bB, (c2 t a a').trans ?_⟩⟩)
      (fun l => ⟨KhovanskiiBound.A.up (by omega) (sub l1 (fam_bd l).1), fun t => ((fam_bd l).2 t).trans ?_⟩) (fun t ξ a a' => ?_) a1⟩
  · simp only [e1]
    exact wc_matrix_mul (fun a a' => a3 (a, a')) (fun a a' => hasComplexDegreeLe_of_subset a2 (hasComplexDegreeLe_of_subset l1 (Pw a a'))) a a'
  · rw [show pdC j (fun t => C (T t) p.1 p.2) = _ from funext fun t => Od j t _ _]
    exact hasComplexDegreeLe_mono (wc_matrix_mul (fun a a' => a3 (a, a')) (fun a a' => hasComplexDegreeLe_of_subset a2 (Ow j a a')) _ _) (by omega)
  · have k : 4 * g ^ 2 * b ≤ B := le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (show 4 ≤ b by omega)
      (Nat.pow_le_pow_left (show g ≤ b by omega) 2))) (((show _ = b ^ 4 by ring).trans_le
        (Nat.pow_le_pow_right (by omega) (by norm_num))).trans hB')
    exact_mod_cast k
  · nlinarith [(nn_big g).2.2.1, (Nat.cast_le (α := ℝ)).2 hn, mul_nonneg (g.cast_nonneg (α := ℝ)) (pow_pos (four_pos (α := ℝ)) g).le,
      pow_pos (four_pos (α := ℝ)) g]
  · rw [(fd_chain (bd a a' _ (TR t).1).1.differentiableAt (Ta.differentiable (by simp) t) ξ).2]
    refine ((bd a a' _ (TR t).1).2.2 _).trans ((mul_le_mul_of_nonneg_left (Tn t ξ) b.cast_nonneg).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.cast_le.2 hn) 7) b.cast_nonneg).trans_eq (pow_succ' _ 7).symm).trans b8) (sum_nonneg fun _ _ => abs_nonneg _)

theorem bounds_of_powerTower_three_le (h : powerTower 3 (g + 8) ≤ b) : g + 14 ≤ b ∧ nn g ≤ b ∧ 16 * (b * b) ≤ E 1 b ∧ b ^ 8 ≤ E 1 b := by
  have h1 : g + 4 < 2 ^ (g + 4) := Nat.lt_two_pow_self
  have h2 : nn g ≤ b := le_trans (Nat.pow_le_pow_right two_pos ((Nat.pow_le_pow_left h1.le 2).trans
    ((pow_mul 2 _ 2).ge.trans (Nat.pow_le_pow_right two_pos
      (show (g + 4) * 2 ≤ 2 ^ (g + 4 + 4) by rw [pow_add 2 (g + 4)]; omega))))) h
  have h3 : Big b := le_trans (Nat.pow_le_pow_right two_pos (show 16 ≤ (g + 4) ^ 2 by nlinarith)) h2
  have h4 : (g + 4) ^ 2 < nn g := Nat.lt_two_pow_self
  have a : Le 0 b b := Le.atom le_rfl
  exact ⟨by nlinarith, h2, step0 h3 (Le.mul Le.num (a.mul a)).mono, step0 h3 (a.pow Le.num).mono⟩

end PfaffianBoxChart
open PfaffianBoxChart

theorem thetaConstantsClass_of_regularZeroBound (kc : ChainRegularZeroBound) (adj : RegularZeroBoundAdjoinAlgebraic) (lin : RegularZeroBoundLinearSystem) (cls : RegularZeroBoundForClass) (wca : ComplexFunctionCalculus) : ThetaConstantsInClass := by
  rintro g M b hb ⟨ν, _, φ, ψ, δ, G, s, h⟩
  obtain ⟨n1, n2, n3, n4⟩ := bounds_of_powerTower_three_le hb
  generalize E 1 b = B at n3 n4 ⊢
  have b1 : 16 * b ≤ B := by nlinarith
  obtain ⟨T, Ta, TR, Tj, Td, Tn⟩ := loc h.small h.dual
  obtain ⟨L₁, a1, a2, a3, a4⟩ := step1 kc adj wca h n1 n3 Ta TR Td
  obtain ⟨L₂, c1, c2, c3, c4⟩ := step2 lin wca h n1 n2 n3 n4 Ta TR Td (fun t ξ =>
    have k := fun l => Finset.single_le_sum (f := fun l => |fderiv ℝ (fam g l) t ξ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    Tn t ξ _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun p => k (.inl p)) (fun i j => k (.inr (.inl (i, j))))
      fun i => k (.inr (.inr i))) a1 a2 a3 a4
  have g2 : ∀ i j, HasComplexDegreeLe L₂ 4 fun t => (G (T t)).toBlocks₂₂ i j := fun i j => c2 _ _
  have sp := fun t => (h.sp _ (TR t).1).2
  obtain ⟨L₃, d1, d2, d3, d4⟩ := adj_inv adj wca (by omega) (show 4 * b ≤ B by omega)
    (hasComplexDegreeLe_mono (hasComplexDegreeLe_det g2) (by rw [Fintype.card_fin]; omega)) (fun t => (sp t).2) c3 c4
  obtain ⟨K, hK⟩ := cls _ L₃ 14 B (by omega) (by omega) (noe_mono_degree d3 (by omega)) fun κ _ _ n e S H P u1 u2 u3 u4 u5 =>
    (d4 κ n e S H P u1 u2 u3 u4 u5).trans ((KhovanskiiBound.A.alg_holds.2.2 _ 14 S S).2.1 (by omega) le_rfl)
  have ct := card_tri g
  refine ⟨Cx g, inferInstance, inferInstance, L₃, K, fun t => SiegelZilberPink.AxSchanuelOnArc.sym (T t), fun t => if s (T t) = 0 then 1 else s (T t),
    by rw [Fintype.card_sum]; nlinarith, hK, continuous_matrix (sym_P (P := Continuous) fun p =>
      (continuous_apply p).comp Ta.continuous), fun t t' e => ?_, fun t => ⟨⟨?_, posDef_of_symm_of_dotProduct_pos ?_ fun m hm => ?_⟩, ?_⟩, Tj,
    fun i j => ?_, fun c => ?_⟩
  · have e1 : T t = T t' := funext fun p => (sym_le _ p.2).symm.trans ((congrFun₂ e _ _).trans (sym_le _ p.2))
    have e2 : sg t = sg t' := by rw [← (TR t).2, ← (TR t').2, e1]
    exact chart_inj (fun p => by rw [← re_boxPoint, ← re_boxPoint, e2]) fun i j l =>
      (im_boxPoint t ⟨(i, j), l⟩).symm.trans (e2 ▸ im_boxPoint t' ⟨(i, j), l⟩)
  · exact Matrix.ext fun i j => sym_comm _ j i
  · exact Matrix.ext fun i j => congrArg Complex.im (sym_comm _ j i)
  · have N0 : (0 : ℝ) < nn g := by linarith [(nn_big g).2.2.2]
    exact (mul_pos_iff_of_pos_left N0).1 ((Finset.sum_nonneg fun i _ => mul_nonneg
      ((mul_pos_iff_of_pos_left N0).1 (one_pos.trans ((TR t).1.1 i))).le (sq_nonneg _)).trans_lt ((TR t).1.2.2.1 m hm))
  · beta_reduce
    split_ifs with e
    exacts [one_ne_zero, e]
  · have e : ∀ t, SiegelZilberPink.AxSchanuelOnArc.sym (T t) i j = ((G (T t)).toBlocks₂₂.det)⁻¹ *
        ((G (T t)).toBlocks₁₂ * (G (T t)).toBlocks₂₂.adjugate) i j := fun t => by
      rw [(sp t).1, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
        inv_mul_cancel_left₀ (sp t).2]
    simp only [e]
    exact hasComplexDegreeLe_mono (hasComplexDegreeLe_mul d2 (hasComplexDegreeLe_of_subset d1 (wc_matrix_mul (fun i j => c2 (.inl i) (.inr j)) (hasComplexDegreeLe_adjugate g2) i j)))
      (by rw [Fintype.card_fin]; omega)
  · obtain ⟨a, k⟩ := h.eqMulThetaNull c
    simp only [if_neg (k _ (TR _).1).1, ← (k _ (TR _).1).2]
    exact hasComplexDegreeLe_mono (hasComplexDegreeLe_of_subset d1 (hasComplexDegreeLe_of_subset c1 (a2 a))) (by omega)

end SiegelEffective
