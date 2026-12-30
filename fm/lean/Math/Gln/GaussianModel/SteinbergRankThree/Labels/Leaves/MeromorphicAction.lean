import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.StableLatticeDenominators
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.StableLattice
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.Trace
import Gln.GaussianModel.SteinbergRankThree.Labels.Approximate.Defs

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms Half Filter Topology Matrix
open Fintype (card)
open scoped Kronecker

variable [Datum] {σ : Scale} {P : Type} [Leaf P] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {U : σ → Type} [∀ i, Fintype (U i)]
  [∀ i, DecidableEq (U i)] {m n t : ℕ} {z : Fin m → P} {q s : Fin m → ∀ i, Matrix (Jet P (t * σ.N i) × U i) (Jet P (t * σ.N i) × U i) Cl} {δ r : ℝ}

theorem Passes.exists_basis (h : Passes n z q s) (r : ∀ a, z a ∈ region P n) (o : Fin m)
    (l : ∀ᶠ i in σ.𝒰, ∀ a u v, ‖q a i u v‖ ≤ ℓ ^ (n * t * σ.N i) ∧ ‖s a i u v‖ ≤ ℓ ^ (n * t * σ.N i)) :
    ∃ g g' : ∀ i, Matrix ((Jet P (t * σ.N i) × U i) × Fin m) ((Jet P (t * σ.N i) × U i) × Fin m) Cl, Ordinary g ∧ Ordinary g' ∧ ∀ᶠ i in σ.𝒰,
      g i * g' i = 1 ∧ (∀ u v, ‖g i u v‖ ≤ ℓ ^ (2 * (n + 1) * t * σ.N i) ∧ ‖g' i u v‖ ≤ ℓ ^ (2 * (n + 1) * t * σ.N i)) ∧
      (∀ f ∈ Integral ⊥ (region P n), ∀ u v, ‖(g' i * (blockDiagonal fun a => jetMul (t * σ.N i) (z a) f ⊗ₖ (1 : Matrix (U i) (U i) Cl)) * g i) u v‖ ≤ 1) ∧
      (∀ u v, ‖(g' i * ∑ a, s a i ⊗ₖ single a o (1 : Cl)) u v‖ ≤ 1) ∧ ∀ u v, ‖((∑ a, q a i ⊗ₖ single o a (1 : Cl)) * g i) u v‖ ≤ 1 := by
  obtain ⟨𝕜, k⟩ := (eventually_all.2 fun a => (Coef.eventually_has (z a)).and ((h.left a).eventually_coef.and (h.right a).eventually_coef)).exists
  choose kz kq ks using k
  have p : (1 : ℝ) < ℓ := one_lt_ell
  have : ∀ᶠ i in σ.𝒰, ∃ g g' : Matrix ((Jet P (t * σ.N i) × U i) × Fin m) ((Jet P (t * σ.N i) × U i) × Fin m) Cl, (∀ u v, g u v ∈ 𝕜 ∧ g' u v ∈ 𝕜) ∧
      g * g' = 1 ∧ (∀ u v, ‖g u v‖ ≤ ℓ ^ (2 * (n + 1) * t * σ.N i) ∧ ‖g' u v‖ ≤ ℓ ^ (2 * (n + 1) * t * σ.N i)) ∧
      (∀ f ∈ Integral ⊥ (region P n), ∀ u v, ‖(g' * (blockDiagonal fun a => jetMul (t * σ.N i) (z a) f ⊗ₖ (1 : Matrix (U i) (U i) Cl)) * g) u v‖ ≤ 1) ∧
      (∀ u v, ‖(g' * ∑ a, s a i ⊗ₖ single a o (1 : Cl)) u v‖ ≤ 1) ∧ ∀ u v, ‖((∑ a, q a i ⊗ₖ single o a (1 : Cl)) * g) u v‖ ≤ 1 := by
    filter_upwards [eventually_all.2 kq, eventually_all.2 ks, l, h.norm_le] with i kq ks l h
    let O : Submonoid (Matrix _ _ Cl) :=
      { carrier := (fun f => blockDiagonal fun a => jetMul (t * σ.N i) (z a) f ⊗ₖ (1 : Matrix (U i) (U i) Cl)) '' Integral ⊥ (region P n)
        one_mem' := ⟨1, one_mem _, by simp [← kronecker_one]⟩
        mul_mem' := by
          rintro _ _ ⟨f, a, rfl⟩ ⟨g, b, rfl⟩
          exact ⟨f * g, mul_mem a b, by simp [← blockDiagonal_mul, ← mul_kronecker_mul, Pi.mul_def, jetMul_mul a.1 b.1]⟩ }
    have le : (ℓ : ℝ) ^ (n * t * σ.N i) ≤ ℓ ^ ((n + 1) * (t * σ.N i)) := pow_le_pow_right₀ p.le (by rw [mul_assoc]; gcongr; omega)
    have S (u v) : (∑ a, s a i ⊗ₖ single a o (1 : Cl)) u v = if o = v.2 then s u.2 i u.1 v.1 else 0 := by simp [Matrix.sum_apply, single_apply, ite_and]
    have Q (u v) : (∑ a, q a i ⊗ₖ single o a (1 : Cl)) u v = if o = u.2 then q v.2 i u.1 v.1 else 0 := by simp [Matrix.sum_apply, single_apply, ite_and]
    obtain ⟨g, g', a, b, e, c, d, x⟩ := exists_stable_basis (𝕜 := 𝕜) O (s := ∑ a, s a i ⊗ₖ single a o 1) (q := ∑ a, q a i ⊗ₖ single o a 1)
      ((n + 1) * (t * σ.N i)) (by
        rintro _ ⟨f, a, rfl⟩ u v
        simp only [blockDiagonal_apply, kroneckerMap_apply, one_apply]
        split_ifs <;> simp [jetMul_mem (a.1.mono bot_le) (kz _), norm_jetMul_integral a (r _)])
      (fun u v => by rw [S]; split; exacts [⟨ks .., (l ..).2.trans le⟩, by simp])
      (fun u v => by rw [Q]; split; exacts [⟨kq .., (l ..).1.trans le⟩, by simp]) (by
        rintro _ ⟨f, a, rfl⟩ u v
        have h := h f a u.1 v.1
        simp only [mul_apply, S, Q, Fintype.sum_prod_type_right (α₂ := Fin m), blockDiagonal_apply]
        split_ifs <;> simp [-kroneckerMap_apply]
        simpa [Matrix.sum_apply, mul_apply, -kroneckerMap_apply] using h)
    exact ⟨g, g', fun u v => ⟨a u v, b u v⟩, e, by simpa only [mul_assoc] using c, fun f a => d _ ⟨f, a, rfl⟩, x⟩
  obtain ⟨g, this⟩ := Filter.skolem.1 this
  obtain ⟨g', this⟩ := Filter.skolem.1 this
  exact ⟨g, g', .of_le (r := ℓ ^ (2 * (n + 1) * t)) 𝕜 (this.mono fun i h u v => ⟨(h.1 u v).1, pow_mul (ℓ : ℝ) .. ▸ (h.2.2.1 u v).1⟩),
    .of_le (r := ℓ ^ (2 * (n + 1) * t)) 𝕜 (this.mono fun i h u v => ⟨(h.1 u v).2, pow_mul (ℓ : ℝ) .. ▸ (h.2.2.1 u v).2⟩), this.mono fun _ h => h.2⟩

theorem Formula.related_of_sum {F : Formula (Unit ⊕ Unit) P K} {α : Type} [Fintype α] [DecidableEq α] (o : α) {R : Chart U} {A : Chart fun _ : σ => α} {D}
    (one : ordMap K A (fun _ => 1) = 1) (w : F.Within (↑(R.tens A D).sites)ᶜ) {μ : α → ∀ i, (P → Cl) → Matrix (U i) (U i) Cl} (h : ∀ a, Acts (μ a))
    {q s : α → ∀ i, Matrix (U i) (U i) Cl} {g g' : ∀ i, Matrix (U i × α) (U i × α) Cl} (oq : ∀ a, Ordinary (q a)) (os : ∀ a, Ordinary (s a))
    (og : Ordinary g) (og' : Ordinary g') (l : ∀ᶠ i in σ.𝒰, g i * g' i = 1 ∧ (∀ u v, ‖(g' i * ∑ a, s a i ⊗ₖ single a o (1 : Cl)) u v‖ ≤ 1) ∧
      ∀ u v, ‖((∑ a, q a i ⊗ₖ single o a (1 : Cl)) * g i) u v‖ ≤ 1) (full : ordMap K R (fun _ => 1) = 1) {e d : Bop K}
    (r : e.Related (F.onSpace (R.tens A D) fun i f => g' i * (blockDiagonal fun a => μ a i f) * g i) d) :
    ∃ x y : α → Bop K, (∀ a, (x a).Related (F.onSpace R (μ a)) (y a)) ∧ (∀ a, (ordOp K R (s a) - x a).rank ≤ card α * (1 - e).rank) ∧
      ‖∑ a, ordOp K R (q a) * y a‖ ≤ ‖d‖ := by
  have oE (a b : α) : Ordinary fun _ : σ => single a b (1 : Cl) := .const _
  obtain ⟨E, hE⟩ : ∃ E : α → α → Bop K, ∀ a b, (ordOp K A fun _ => single a b 1) = E a b := ⟨_, fun _ _ => rfl⟩
  have mul (a b u v) : E a b * E u v = if b = u then E a v else 0 := by rw [← hE, ← hE, ← ordOp_mul A (oE ..) (oE ..)]; split <;> simp [*]
  have mul' (a b u v x) : E a b * (E u v * x) = if b = u then E a v * x else 0 := by simp [← mul_assoc, mul]
  have sum : ∑ a, E a a = 1 := by simp only [← hE]; rw [← ordOp_sum A fun _ _ => oE .., ordOp_eq_one, ← one]; simp only [sum_single_one]
  have com (m a b) : Commute (ordOp K R m) (E a b) := hE a b ▸ commute_ordOp R A D ..
  have oS := Ordinary.sum (s := .univ) fun a _ => (os a).kronecker (oE a o)
  have oQ := Ordinary.sum (s := .univ) fun a _ => (oq a).kronecker (oE o a)
  let G := ordOp K (R.tens A D) g
  obtain ⟨S, nS, eS⟩ : ∃ S, ‖S‖ ≤ 1 ∧ G * S = ∑ a, ordOp K R (s a) * E a o := ⟨_, norm_ordOp_le_one (R.tens A D) (l.mono fun _ h => h.2.1), by
    rw [← ordOp_mul _ og (og'.mul oS), ordOp_congr _ (l.mono fun _ h => by rw [← mul_assoc, h.1, one_mul]), ordOp_sum _ fun a _ => (os a).kronecker (oE ..)]
    simp only [ordOp_kronecker R A D (os _) (oE ..), hE]⟩
  have nQ := norm_ordOp_le_one (K := K) (R.tens A D) (l.mono fun _ h => h.2.2)
  rw [ordOp_mul _ oQ og, ordOp_sum _ fun a _ => (oq a).kronecker (oE ..)] at nQ
  simp only [ordOp_kronecker R A D (oq _) (oE ..), hE] at nQ
  refine ⟨fun a => ∑ k, E k a * G * e * (S * E o k), fun a => ∑ k, E k a * G * d * (S * E o k), fun a => .sum _ fun k => .mul_right ?_ _, fun a => ?_, ?_⟩
  · rw [← Formula.onSpace_kronecker_one w one (h a), ← hE, ← ordOp_one_kronecker full D (oE ..), ← ordOp_mul _ (Ordinary.one.kronecker (oE ..)) og]
    refine Formula.related_onSpace w ((Ordinary.one.kronecker (oE ..)).mul og) (by acts) (by acts) (l.mono fun i l f => ?_) r
    simp only [← mul_assoc]; rw [mul_assoc _ (g i), l.1, mul_one, ← mul_kronecker_mul]; congr 1
    ext u v; simp [mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, one_apply, single_apply]; grind
  · have : ordOp K R (s a) = ∑ k, E k a * (G * S) * E o k := by
      simp [eS, Finset.mul_sum, Finset.sum_mul, mul_assoc, (com ..).eq, mul']; simp [← Finset.sum_mul, sum]
    grw [this, ← Finset.sum_sub_distrib, Bop.rank_sum_le, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_
    grw [show E k a * (G * S) * E o k - E k a * G * e * (S * E o k) = E k a * G * (1 - e) * (S * E o k) by noncomm_ring, Bop.rank_mul_le_left,
      Bop.rank_mul_le_right]
  · have : ∑ a, ordOp K R (q a) * ∑ k, E k a * G * d * (S * E o k) = ∑ k, E k o * ((∑ a, ordOp K R (q a) * E o a) * G) * d * (S * E o k) := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc, (com ..).left_comm, mul', ite_true]; exact Finset.sum_comm
    have n (a b) : ‖E a b‖ ≤ 1 := hE a b ▸ norm_ordOp_le_one A (C := 1) (.of_forall fun _ _ _ => by rw [single_apply]; split <;> simp)
    rw [this]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k _ =>
      (norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le (n ..) nQ) le_rfl) (norm_mul_le_of_le nS (n ..))).trans (by simp)

theorem Formula.exists_chart_off {κ : Type} [Finite κ] (F : Formula κ P K) (U : σ → Type) [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] [u : HasChart U]
    (T : Finset Site) : ∃ R : Chart U, Disjoint T R.sites ∧ F.Within (↑R.sites)ᶜ ∧ ordMap K R (fun _ => 1) = 1 := by
  obtain ⟨S, c, w⟩ := F.exists_within
  obtain ⟨R, d, e⟩ := exists_chart_one K u.poly u.nonempty (c.union T.countable_toSet)
  rw [Set.disjoint_union_left] at d
  exact ⟨R, Finset.disjoint_coe.1 d.2, w.mono d.1.subset_compl_right, e⟩

theorem Formula.eventually_tame {n : ℕ} (p : 0 < n) : ∃ δ > 0, ∀ F : Formula (Unit ⊕ Unit) P K,
    (∀ᶠ z in generic P, 1 - δ ≤ rk ((F.value z).map .fst)) → ∀ᶠ t in atTop, ∀ (R : Chart fun i => Jet P (t * σ.N i)) (S) (c : P → K.Map Unit Unit),
      ordMap K R (fun _ => 1) = 1 → F.Within S → Disjoint S R.sites → (∀ z ∈ region P n, dist (c z).graph (F.jets R z) ≤ δ) →
        NearTame n (1 / n) R S c := by
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt (show (0 : ℝ) < 1 / n by positivity) (n * (2 * n + 1) + 1)
  refine ⟨δ, pδ, fun F h => (F.eventually_related h n (2 * (n + 1)) pδ).mono fun t h R S c one w D near U _ _ R' d m z q s lm D' r pass l => ?_⟩
  by_cases! k : HasChart U → IsEmpty (Fin m)
  · refine ⟨0, .zero, ?_⟩
    rw [Finset.sum_eq_zero fun a _ => by rw [ordOp_of_not_hasChart (fun u => (k u).false a) _ _ _ (pass.right a), mul_zero]]; simp
  obtain ⟨_, _⟩ := k
  have o : Fin m := Classical.ofNonempty
  obtain ⟨T, dT, wT, oneT⟩ := F.exists_chart_off U (R.sites ∪ R'.sites)
  obtain ⟨d₁, d₂⟩ := Finset.disjoint_union_left.1 dT
  obtain ⟨A, dA, wA, oneA⟩ := F.exists_chart_off (fun _ => Fin m) (R.tens T d₁).sites
  have wA := ((w.mono D.subset_compl_right).compl_tens wT d₁).compl_tens wA dA
  have full := chart_one_tens one oneT d₁
  obtain ⟨g, g', og, og', b⟩ := pass.exists_basis r o l
  obtain ⟨e, f, re, nf, rel⟩ := h z g g' r og og' (b.mono fun _ h => ⟨mul_eq_one_comm.1 h.1, h.2.1⟩)
    (Acts.smallOn (by acts) (b.mono fun _ h => by simpa only [neg_zero, zero_mul, Real.rpow_zero] using h.2.2.1)) _ (chart_one_tens full oneA dA) wA
  obtain ⟨x, y, rel, rx, ny⟩ := Formula.related_of_sum o oneA wA (μ := fun a i f => jetMul (t * σ.N i) (z a) f ⊗ₖ 1) (by acts) pass.left pass.right og og'
    (b.mono fun _ h => ⟨h.1, h.2.2.2⟩) full rel
  obtain ⟨u, ou, nu, swap⟩ := exists_exchange one oneT d₂ d d₁
  have rel (a) : (u * x a * u).Related (F.jets R (z a)) (u * y a * u) := by
    have := rel a
    rw [Formula.onSpace_kronecker_one ((w.mono D.subset_compl_right).compl_tens wT d₁) oneT (.jetMul _)] at this
    exact (this.mul_left (On.mono ((w.mono D'.subset_compl_right).compl_tens wT d₂).on_onSpace
      (Set.union_subset le_rfl (Finset.disjoint_coe.2 (Finset.disjoint_union_right.2 ⟨d, d₁⟩)).subset_compl_right)) ou).mul_right u
  refine ⟨(∑ a, ordOp K (R.tens R' d) (q a) * (u * y a * u)).val, Bop.norm_le_iff.1 ?_, ?_⟩
  · have : ∑ a, ordOp K (R.tens R' d) (q a) * (u * y a * u) = u * (∑ a, ordOp K (R.tens T d₁) (q a) * y a) * u := by
      simp only [← mul_assoc, (swap _ (pass.left _)).1, Finset.mul_sum, Finset.sum_mul]
    grw [this, norm_mul_le_of_le (norm_mul_le_of_le nu (ny.trans nf)) nu, one_mul, mul_one, neg_neg]
    refine Real.rpow_le_rpow_of_exponent_le one_lt_ell.le ?_
    rw [← one_div_mul_eq_div]; gcongr; exact (le_mul_of_one_le_left pδ.le (le_add_of_nonneg_left (by positivity))).trans small.le
  have add (a b : K.Map Unit Unit) : rk (a + b).range ≤ rk a.range + rk b.range := a.rk_image_add_le b ⊤
  have mul (a b : K.Map Unit Unit) : rk (a * b).range ≤ rk b.range := by simpa [Lin.Map.mul_eq_comp] using a.rk_image_le b.range
  have term (a) : rk (c (z a) * ordMap K (R.tens R' d) (s a) - (u * y a * u).val).range ≤ n * (δ + δ) + δ := by
    have : rk (ordMap K (R.tens R' d) (s a) - (u * x a * u).val).range ≤ n * (δ + δ) := by
      rw [← val_ordOp, ← map_sub, ← Bop.rank, (swap _ (pass.right a)).2, ← sub_mul, ← mul_sub]
      grw [Bop.rank_mul_le_left, Bop.rank_mul_le_right, rx, re, Fintype.card_fin, lm]
    grw [← sub_add_sub_cancel _ (c (z a) * (u * x a * u).val), add, (rel a).rk_le, near _ (r a), ← mul_sub, mul, this]
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine (Finset.le_sum_of_subadditive (fun a : K.Map Unit Unit => rk a.range) (by simp) add ..).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (n * (δ + δ) + δ) fun a _ => ?_).trans ?_
  · grw [map_mul, val_ordOp, mul_assoc, ← mul_sub, mul, term]
  · grw [Finset.card_fin, nsmul_eq_mul, lm]; linarith

end SteinbergRankThree
