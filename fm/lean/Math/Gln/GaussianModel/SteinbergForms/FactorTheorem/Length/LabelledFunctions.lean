import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.ThreeCircles
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.Bounded

noncomputable section
namespace SteinbergForms.Length
open Filter GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Half.Coef SteinbergRankThree.Lam Matrix
open scoped NNReal

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P : Type} [Leaf P] (J : Jets K P)

def jetsOf (g : ∀ i, J.Idx i → P → Cl) (z : P) (i : σ) : Matrix (J.Idx i) (J.Idx i) Cl := of fun u v => J.jet i z (g i v) u

theorem exists_interpolation (R : ℕ) (θ : ℝ) : ∃ (S : Finset P) (𝕜 : Coef) (g : S → ∀ i, J.Idx i → P → Cl) (b : ∀ i, Matrix (S × J.Idx i) (S × J.Idx i) Cl),
    Ordinary b ∧ (∀ k i v, g k i v ∈ Integral 𝕜 (region P (R + 1))) ∧ ∀ᶠ i in σ.𝒰, ∀ f ∈ Integral 𝕜 (region P (R + 1)),
      f - ∑ w, (b i *ᵥ fun w => J.jet i w.1 f w.2) w • g w.1 i w.2 ∈ Sec 𝕜 (region P R) fun _ => size (-θ) i := by
  classical
  obtain ⟨S, c, det⟩ := J.exists_detects R θ
  obtain ⟨𝕜, has⟩ := (S.eventually_all.2 fun y _ => Coef.eventually_has y).exists
  let ψ (i) : (P → Cl) →ₗ[Cl] S × J.Idx i → Cl := .pi fun w => .proj w.2 ∘ₗ J.jetMap i w.1
  let L (i) := (Sec 𝕜 (region P (R + 1)) 1).map ((ψ i).restrictScalars 𝕜.int)
  have oL : IsOrdLat L := ⟨⟨Real.log ℓ * (Fintype.card (Var P) * (R + 1)), .of_forall fun i => Set.forall_mem_image.2 fun f m w =>
    (norm_le_pi_norm (J.jetMap i w.1 f) w.2).trans <| (J.jetMap_eq m.1 i _ ▸ NNReal.coe_le_coe.2 (J.jet_le (i := i) (B := 1)
      (Sec_mono (region_mono R.le_succ) (by simp) m) (det.mem _ w.1.2))).trans (by simp [size, Real.rpow_def_of_pos ell_pos_real, mul_assoc])⟩,
    .of_forall fun i => Set.forall_mem_image.2 fun f m w => J.jetMap_mem m.1 (has _ w.1.2) ..⟩
  obtain ⟨δ, -, nδ, lδ⟩ := 𝕜.exists_norm_le (Real.rpow_pos_of_pos ell_pos_real (-c))
  obtain ⟨a, b, -, ob, h⟩ := (oL.sup (isOrdLat_cube (c := fun i => δ ^ σ.N i))).exists_basis ((isFull_pow nδ).mono (.of_forall fun _ => le_sup_right))
  have split (i) : ∃ g : S × J.Idx i → P → Cl, (∀ w, g w ∈ Integral 𝕜 (region P (R + 1))) ∧
      (𝕜.columns (a i) = L i ⊔ 𝕜.cube _ (δ ^ σ.N i) → ∀ w, (a i).col w - ψ i (g w) ∈ 𝕜.cube _ (δ ^ σ.N i)) := by
    refine (em _).elim (fun e : 𝕜.columns (a i) = L i ⊔ 𝕜.cube _ (δ ^ σ.N i) => ?_) fun n => ⟨0, fun _ => zero_mem _, (n · |>.elim)⟩
    choose v m x k e using fun w => Submodule.mem_sup.1 (e.le (col_mem _ w))
    choose g m eg using fun w => Submodule.mem_map.1 (m w)
    exact ⟨g, m, fun _ w => by simpa [← e, ← eg] using k w⟩
  choose g mg near using split
  refine ⟨S, 𝕜, fun k i v => g i (k, v), b, ob.ordinary, fun _ _ _ => mg .., ?_⟩
  filter_upwards [h, det.le 0] with i ⟨e, inv⟩ det f m
  obtain ⟨x, mx, ex⟩ := mem_columns.1 (e.ge (Submodule.mem_sup_left ⟨f, m, rfl⟩))
  rw [show (fun w : S × J.Idx i => J.jet i w.1 f w.2) = a i *ᵥ x by rw [ex]; simp only [J.jet_eq m.1]; rfl, mulVec_mulVec, mul_eq_one_comm.1 inv, one_mulVec, ← zero_sub θ]
  have k : f - ∑ w, x w • g i w ∈ Sec 𝕜 (region P (R + 1)) 1 := (Sec 𝕜 _ 1).sub_mem m (sum_mem fun w _ => (Sec 𝕜 _ 1).smul_mem ⟨_, mx w⟩ (mg i w))
  refine ⟨k.1, det 𝕜 _ (Sec_mono .rfl (by simp [size]) k) fun y my => pi_nnnorm_le_iff.2 fun u => ?_⟩
  have : ψ i (f - ∑ w, x w • g i w) ∈ 𝕜.cube _ (δ ^ σ.N i) := by
    rw [map_sub, show ψ i f = _ from ex.symm.trans (sum_smul_col (a i) fun w => ⟨_, mx w⟩).symm, map_sum, ← Finset.sum_sub_distrib]
    exact sum_mem fun w _ => by rw [map_smul]; exact smul_sub (⟨_, mx w⟩ : 𝕜.int) ((a i).col w) _ ▸ Submodule.smul_mem _ _ (near i e w)
  exact (this (⟨y, my⟩, u)).2.trans (by grw [norm_pow, lδ, ← coe_size_eq_pow, zero_sub]; rfl)

variable {J} in
theorem exists_jetsOf (s : J.Fun) (R : ℕ) (θ : ℝ) : ∃ (S : Finset P) (𝕜 : Coef) (g : S → ∀ i, J.Idx i → P → Cl) (c : S → Bop K),
    (∀ k i v, g k i v ∈ Integral 𝕜 (region P (R + 1))) ∧ ∀ z ∈ region P R, ‖s z - ∑ k, ordOp K J.chart (jetsOf J (g k) z) * c k‖ ≤ (ℓ : ℝ) ^ (-θ) := by
  obtain ⟨t, bd⟩ := s.exists_bdd (R + 1)
  obtain ⟨S, 𝕜, g, b, ob, mg, h⟩ := exists_interpolation J R (θ + t + Fintype.card (Var P) * (R + 1))
  let q (k y : S) (i) := (b i).submatrix (k, ·) (y, ·)
  refine ⟨S, 𝕜, g, fun k => ∑ y, ordOp K J.chart (q k y) * s y, mg, fun z m => ?_⟩
  have oq (k y) : Ordinary (q k y) := ob.submatrix ..
  obtain ⟨𝕜', l, hz⟩ := ((eventually_ge_atTop 𝕜).and (Coef.eventually_has z)).exists
  have og (k) : Ordinary (jetsOf J (g k) z) := .of_le 𝕜' (.of_forall fun i u v => ⟨((mg k i v).1.mono l).coeff_mem hz _, (norm_le_pi_norm (J.jet i z (g k i v)) u).trans
    ((NNReal.coe_le_coe.2 (J.jet_le (B := 1) (mg k i v) (region_mono R.le_succ m))).trans_eq (by rw [one_mul, coe_size_eq_pow]))⟩)
  have key := (Spanned.comp (bd.mul_right (norm_dilate (-t)).le) (fun o : Option S => o.elim z (↑))
    (.of_forall fun _ _ => Set.mem_image_of_mem fun (v : P → _) (o : Option S) => v (o.elim z (↑)))).size_le (A := .univ) (t := -θ + -t)
    (q := (·.elim (fun _ => 1) fun y i => -∑ k, jetsOf J (g k) z i * q k y i)) (by rintro (_ | y) - <;> dsimp only [Option.elim] <;> fun_prop) 1 <| h.mono fun i h => by
      rintro _ ⟨_, ⟨f, mf, rfl⟩, rfl⟩
      have h := h f ⟨mf.1.mono bot_le, by simpa [size] using mf.2⟩
      convert J.jet_le (i := i) h m using 1
      · congr 1; simp only [J.jet_eq h.1, map_sub, map_sum, map_smul, J.jetMap_eq (mg ..).1, J.jetMap_eq mf.1, Fintype.sum_option, Option.elim, one_mulVec, neg_mulVec,
          Finset.sum_neg_distrib, ← sub_eq_add_neg, sum_mulVec, ← mulVec_mulVec]
        rw [Finset.sum_comm]; simp only [← mulVec_sum]; ext; simp [mulVec, dotProduct, Fintype.sum_prod_type, jetsOf, q, mul_comm]
      · simp only [size, one_mul, ← NNReal.rpow_add ell_pos.ne']; ring_nf
  rw [← mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos ell_pos_real (-t)), ← norm_mul_dilate, ← Real.rpow_add ell_pos_real]
  convert key using 2
  simp only [Fintype.sum_option, Option.elim, J.chart_one, Finset.mul_sum, Function.comp_apply]; rw [Finset.sum_comm]
  simp (disch := intros; fun_prop) [ordOp_neg, ordOp_sum, ordOp_mul, Finset.sum_mul, sub_eq_add_neg, add_mul, mul_assoc]
  simp only [ordOp_sum _ fun k _ => (og k).mul (oq k _), ordOp_mul _ (og _) (oq _ _), Finset.sum_mul, mul_assoc]

end SteinbergForms.Length
