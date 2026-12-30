import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.GeometricSide.Defs
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup

noncomputable section
namespace AutomorphicGLn.Family.GeometricSide₂
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField MeasureTheory Filter Matrix Module

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}

section
variable {ρ ρ' : ℝ} {x y : Adele k}

theorem Small.mono (h : Small ρ x) (le : ρ ≤ ρ') : Small ρ' x := ⟨h.1, h.2.trans le⟩

theorem Small.zero (h : 0 ≤ ρ) : Small ρ (0 : Adele k) := ⟨isInt_zero, by simpa⟩

theorem Small.mul (h : Small ρ x) (h' : Small ρ' y) : Small (ρ * ρ') (x * y) :=
  ⟨h.1.mul h'.1, norm_mul_le_of_le h.2 h'.2⟩

theorem Small.sum {f : Fin n → Adele k} (h : ∀ i, Small ρ (f i)) : Small (n * ρ) (∑ i, f i) :=
  ⟨.sum fun i _ => (h i).1, by simpa [Prod.fst_sum] using norm_sum_le_of_le Finset.univ fun i _ => (h i).2⟩

theorem Small.det {M : Matrix (Fin n) (Fin n) (Adele k)} {ρ : Fin n → ℝ} (h : ∀ i j, Small (ρ i) (M i j)) :
    Small (n.factorial * ∏ i, ρ i) M.det := by
  rw [← det_transpose, det_apply']
  refine ⟨.sum fun σ _ => (isInt_intCast _).mul (.prod fun i _ => (h _ _).1), ?_⟩
  rw [Prod.fst_sum]
  refine (norm_sum_le_of_le _ (n := fun _ => ∏ i, ρ i) fun σ _ => ?_).trans (by simp [Fintype.card_perm])
  have : ∏ i, ‖(M i (σ i)).1‖ ≤ ∏ i, ρ i := by gcongr with i; exact (h _ _).2
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simpa [e, Prod.fst_prod] using this

end

theorem shortVecs_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') (g : G k n) : shortVecs ρ g ⊆ shortVecs ρ' g := fun _ hx j => (hx j).mono h

theorem shortSpan_mono {ρ ρ' : ℝ} (h : ρ ≤ ρ') (g : G k n) : shortSpan ρ g ≤ shortSpan ρ' g :=
  Submodule.span_mono (shortVecs_mono h g)

theorem vec_eq_sum (x : Fin n → k) (g : G k n) (j) : vec x g j = ∑ i, principal k (x i) * g i j := rfl

theorem vec_of_add (x y : Fin n → k) (g : G k n) (j) : vec (x + y) g j = vec x g j + vec y g j := by
  simp only [vec_eq_sum, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem vec_of_sub (x y : Fin n → k) (g : G k n) (j) : vec (x - y) g j = vec x g j - vec y g j := by
  simp only [vec_eq_sum, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem vec_of_smul (a : k) (x : Fin n → k) (g : G k n) (j) : vec (a • x) g j = principal k a * vec x g j := by
  simp only [vec_eq_sum, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum]

theorem vec_of_lastVec (g : G k n) {i : Fin n} (hi : i.1 + 1 = n) (j) : vec (lastVec k n) g j = g i j := by
  rw [vec_eq_sum, Finset.sum_eq_single i (fun l _ hl => ?_) (by simp)]
  · simp [lastVec, hi]
  · simp [lastVec, show l.1 + 1 ≠ n by omega]

theorem vec_global_mul (x : Fin n → k) (γ : GL (Fin n) k) (g : G k n) :
    vec x (GeneralLinearGroup.map (principal k) γ * g) = vec (x ᵥ* γ.1) g := by
  rw [vec, vec, Units.val_mul, ← vecMul_vecMul]
  congr 1
  exact funext fun i => ((principal k).map_vecMul γ.1 x i).symm

theorem mem_shortSpan_global_mul {ρ : ℝ} (x : Fin n → k) (γ : GL (Fin n) k) (g : G k n) :
    x ∈ shortSpan ρ (GeneralLinearGroup.map (principal k) γ * g) ↔ x ᵥ* γ.1 ∈ shortSpan ρ g := by
  have H (γ : GL (Fin n) k) (g : G k n) :
      shortSpan ρ (GeneralLinearGroup.map (principal k) γ * g) ≤ (shortSpan ρ g).comap γ.1.vecMulLinear :=
    Submodule.span_le.2 fun x hx => Submodule.subset_span (s := shortVecs ρ g) fun j => vec_global_mul x γ g ▸ hx j
  refine ⟨fun h => H γ g h, fun h => ?_⟩
  have := H γ⁻¹ (GeneralLinearGroup.map (principal k) γ * g) (x := x ᵥ* γ.1) (by rwa [map_inv, inv_mul_cancel_left])
  rwa [Submodule.mem_comap, vecMulLinear_apply, vecMul_vecMul, Units.mul_inv, vecMul_one] at this

theorem shortSpan_global_mul_eq_top {ρ : ℝ} {γ g : G k n} (hγ : γ ∈ global k n) :
    shortSpan ρ (γ * g) = ⊤ ↔ shortSpan ρ g = ⊤ := by
  obtain ⟨γ, rfl⟩ := hγ
  simp only [Submodule.eq_top_iff', mem_shortSpan_global_mul]
  refine ⟨fun h x => ?_, fun h x => h _⟩
  simpa only [vecMul_vecMul, Units.inv_mul, vecMul_one] using h (x ᵥ* γ⁻¹.1)

theorem vec_block_inl (e : r + s = n) (h : G k r) (X) (g : G k s) (x : Fin n → k) (j) :
    vec x (block e h X g) (split e (.inl j)) =
      vec (fun i => x (split e (.inl i))) h j + ((fun i => principal k (x (split e (.inr i)))) ᵥ* X) j := by
  rw [vec_eq_sum, sum_split e]
  simp only [block_apply]
  rfl

theorem vec_block_inr (e : r + s = n) (h : G k r) (X) (g : G k s) (x : Fin n → k) (j) :
    vec x (block e h X g) (split e (.inr j)) = vec (fun i => x (split e (.inr i))) g j := by
  rw [vec_eq_sum, sum_split e]
  simp [vec_eq_sum]

theorem shortSpan_quotient_eq_top {ρ : ℝ} (e : r + s = n) {h : G k r} {X} {g : G k s}
    (H : shortSpan ρ (block e h X g) = ⊤) : shortSpan ρ g = ⊤ := by
  have : shortSpan ρ (block e h X g) ≤ (shortSpan ρ g).comap (LinearMap.funLeft k k fun i => split e (.inr i)) :=
    Submodule.span_le.2 fun x hx => Submodule.subset_span (s := shortVecs ρ g) fun j => by
      have := hx (split e (.inr j))
      rwa [vec_block_inr] at this
  refine Submodule.eq_top_iff'.2 fun y => ?_
  obtain ⟨x, rfl⟩ := LinearMap.funLeft_surjective_of_injective k k _ ((split e).injective.comp Sum.inr_injective) y
  exact this (H ▸ Submodule.mem_top)

variable (k) in
def joinVec (e : r + s = n) : ((Fin r → k) × (Fin s → k)) ≃ₗ[k] Fin n → k :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ k k).symm.trans (LinearEquiv.funCongrLeft k k (split e).symm)

omit [NumberField k] in
@[simp] theorem joinVec_split (e : r + s = n) (x y i) : joinVec k e (x, y) (split e i) = Sum.elim x y i :=
  congrArg (Sum.elim x y) ((split e).symm_apply_apply i)

theorem map_shortSpan_le {ρ : ℝ} (h0 : 0 ≤ ρ) (e : r + s = n) (h : G k r) (X) (g : G k s) :
    (shortSpan ρ h).map ((joinVec k e).toLinearMap ∘ₗ .inl k _ _) ≤ shortSpan ρ (block e h X g) := by
  refine (Submodule.map_span_le _ _ _).2 fun x hx => Submodule.subset_span ?_
  refine (forall_split e).2 ⟨fun j => ?_, fun j => ?_⟩
  · simpa [vec_block_inl, vecMul, dotProduct] using hx j
  · rw [vec_block_inr]
    simpa [vec_eq_sum] using Small.zero h0

theorem le_finrank_shortSpan_block {ρ : ℝ} (h0 : 0 ≤ ρ) (e : r + s = n) {h : G k r} (top : shortSpan ρ h = ⊤) (X) (g : G k s) :
    r ≤ finrank k (shortSpan ρ (block e h X g)) := by
  have := Submodule.finrank_mono (map_shortSpan_le h0 e h X g)
  rwa [top, Submodule.map_top, LinearMap.finrank_range_of_inj, finrank_fin_fun] at this
  exact (joinVec k e).injective.comp LinearMap.inl_injective

theorem exists_short_basis {ρ ρ' : ℝ} {t : ℕ} {g : G k n} (le : ρ ≤ ρ') (top : shortSpan ρ' g = ⊤)
    (ht : t ≤ finrank k (shortSpan ρ g)) : ∃ (γ : GL (Fin n) k) (T : Finset (Fin n)), T.card = t ∧
      (∀ i, γ.1 i ∈ shortVecs ρ' g) ∧ ∀ i ∈ T, γ.1 i ∈ shortVecs ρ g := by
  classical
  obtain ⟨b, hb, sp, ind⟩ := exists_linearIndependent k (shortVecs ρ g)
  have sub := hb.trans (shortVecs_mono le g)
  let B₀ := Basis.extendLe (K := k) (s := b) ind sub top.ge
  let B := B₀.reindex (B₀.indexEquiv (Pi.basisFun k (Fin n)))
  have hB : Set.range B = Set.range B₀ := Basis.range_reindex _ _
  have u : IsUnit (Matrix.of B) := linearIndependent_rows_iff_isUnit.1 B.linearIndependent
  have : t ≤ (Finset.univ.filter fun i => B i ∈ b).card := by
    refine ht.trans (le_trans (le_trans ?_ (finrank_span_finset_le_card (R := k) _)) (Finset.card_image_le (f := B)))
    refine Submodule.finrank_mono (sp.ge.trans (Submodule.span_mono fun x hx => ?_))
    obtain ⟨i, rfl⟩ : x ∈ Set.range B := hB ▸ Basis.subset_extendLe _ _ _ hx
    exact Finset.mem_image_of_mem _ (by simpa using hx)
  obtain ⟨T, hT, card⟩ := Finset.exists_subset_card_eq this
  exact ⟨u.unit, T, card, fun i => Basis.extendLe_subset _ _ _ (hB.le ⟨i, rfl⟩), fun i hi => hb (Finset.mem_filter.1 (hT hi)).2⟩

theorem shortSpan_eq_top_of_entries {ρ : ℝ} {g : G k n} {q : ℕ} (hq : q ≠ 0) (h : ∀ i j, Small ρ ((q : Adele k) * g i j)) :
    shortSpan ρ g = ⊤ := by
  refine (Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun k (Fin n))).2 fun i => ?_
  refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hq : (q : k) ≠ 0)).1 (Submodule.subset_span fun j => ?_)
  rw [vec_of_smul]
  simpa [vec_eq_sum, Pi.single_apply] using h i j

variable [IsImaginaryQuadratic k]

variable (k) in
theorem exists_round : ∃ C : ℝ, 1 ≤ C ∧ ∀ x : Adele k, ∃ a : k, Small C (x - principal k a) := by
  obtain ⟨R, h0, h⟩ := exists_covering_radius k
  refine ⟨R + 1, by linarith, fun x => (h 1 one_ne_zero x).imp fun a ha => ⟨ha.1.isInt, ha.2.trans (by simp)⟩⟩

variable (k n) in
theorem exists_lift : ∃ C : ℝ, 1 ≤ C ∧ ∀ (r s : ℕ) (e : r + s = n) (h : G k r) (X) (g : G k s), ∀ ρ ≥ 0, shortSpan ρ h = ⊤ →
    ∀ x : Fin n → k, (fun i => x (split e (.inr i))) ∈ shortSpan ρ g → x ∈ shortSpan (C * ρ) (block e h X g) := by
  obtain ⟨C, hC, round⟩ := exists_round k
  choose a ha using round
  have one : 1 ≤ (n + 1) * C := one_le_mul_of_one_le_of_one_le (by simp) hC
  refine ⟨(n + 1) * C, one, fun r s e h X g ρ h0 top x hx => ?_⟩
  have le := le_mul_of_one_le_left h0 one
  obtain ⟨γ, -, -, hγ, -⟩ := exists_short_basis le_rfl top le_rfl
  have cover (w : Fin r → Adele k) : ∃ y, ∀ j, Small (r * (C * ρ)) (vec y h j + w j) := by
    let M := GeneralLinearGroup.map (principal k) γ * h
    obtain ⟨u, rfl⟩ : ∃ u, u ᵥ* M.1 = w := ⟨w ᵥ* M⁻¹.1, by rw [vecMul_vecMul, Units.inv_mul, vecMul_one]⟩
    refine ⟨(fun i => -a (u i)) ᵥ* γ.1, fun j => ?_⟩
    rw [← vec_global_mul, vec, ← Pi.add_apply, ← add_vecMul]
    refine .sum fun i => .mul ?_ (hγ i j)
    simpa only [Pi.add_apply, map_neg, neg_add_eq_sub] using ha (u i)
  let p := LinearMap.funLeft k k fun i => split e (.inr i)
  have : shortSpan ρ g ≤ (shortSpan ((n + 1) * C * ρ) (block e h X g)).map p := Submodule.span_le.2 fun z hz => by
    obtain ⟨y, hy⟩ := cover ((fun i => principal k (z i)) ᵥ* X)
    refine ⟨joinVec k e (y, z), Submodule.subset_span ?_, by ext; simp [p]⟩
    refine (forall_split e).2 ⟨fun j => ?_, fun j => ?_⟩
    · refine Small.mono (by simpa [vec_block_inl] using hy j) ?_
      rw [← mul_assoc]
      gcongr
      exact_mod_cast by omega
    · simpa [vec_block_inr] using (hz j).mono le
  obtain ⟨x', hx', eq⟩ := this hx
  rw [← sub_add_cancel x x']
  refine add_mem (shortSpan_mono le _ (map_shortSpan_le h0 e h X g ⟨fun i => (x - x') (split e (.inl i)), by simp [top], ?_⟩)) hx'
  refine funext ((forall_split e).2 ⟨by simp, fun i => ?_⟩)
  have : x' (split e (.inr i)) = _ := congrFun eq i
  simp [this]

theorem absDet_le {ρ ρ' : ℝ} {t : ℕ} {g : G k n} (h0 : 0 ≤ ρ) (le : ρ ≤ ρ') (top : shortSpan ρ' g = ⊤)
    (ht : t ≤ finrank k (shortSpan ρ g)) : absDet g ≤ (n.factorial * (ρ ^ t * ρ' ^ (n - t))) ^ 2 := by
  obtain ⟨γ, T, rfl, h, h'⟩ := exists_short_basis le top ht
  have H := Small.det (M := (ofGlobal γ * g).1) (ρ := T.piecewise (fun _ => ρ) fun _ => ρ') fun i j => by
    unfold Finset.piecewise
    split_ifs with hi
    exacts [h' i hi j, h i j]
  rw [Finset.prod_piecewise, Finset.univ_inter, Finset.prod_const, Finset.prod_const, Finset.card_univ_sdiff, Fintype.card_fin] at H
  rw [← one_mul (absDet g), ← absDet_of_mem_global (ofGlobal_mem γ), ← absDet_mul]
  refine (mul_le_of_le_one_right (sq_nonneg _) H.1.finNorm_le).trans ((sq_le_sq₀ (norm_nonneg _) ?_).2 H.2)
  have := h0.trans le
  positivity

variable (k n) in
theorem exists_count : ∃ C : ℕ, ∀ X : ℝ, 2 ≤ X → ∀ g : G k n, shortSpan X g = ⊤ → X⁻¹ ≤ absDet g →
    (shortVecs X g).Finite ∧ (shortVecs X g).ncard ≤ X ^ C := by
  refine ⟨(n.factorial + (n - 1) + 5) * (2 * n), fun X hX g top low => ?_⟩
  have X1 : 1 < X := by linarith
  have X0 : 0 < X := by linarith
  have fact : (n.factorial : ℝ) ≤ X ^ n.factorial :=
    le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two hX _)
  obtain ⟨L, hL⟩ : ∃ L, L = X ^ (n.factorial + (n - 1) + 1) := ⟨_, rfl⟩
  have L1 : 1 ≤ L := hL ▸ one_le_pow₀ X1.le
  have min (x) (hx : x ∈ shortVecs L⁻¹ g) : x = 0 := by
    by_contra ne
    have := absDet_le (t := 1) (by positivity) ((inv_le_one_of_one_le₀ L1).trans X1.le) top
      (Submodule.one_le_finrank_iff.2 ((Submodule.ne_bot_iff _).2 ⟨x, Submodule.subset_span hx, ne⟩))
    refine (low.trans this).not_gt (lt_of_le_of_lt ?_ (pow_lt_self_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ X1) one_lt_two))
    grw [fact]
    rw [hL]
    apply le_of_eq
    field_simp
    ring
  let I := Finset.Icc (-⌈2 * L * X⌉₊ : ℤ) ⌈2 * L * X⌉₊
  let φ (x : Fin n → k) (j : Fin n) := (⌊2 * L * (vec x g j).1.re⌋, ⌊2 * L * (vec x g j).1.im⌋)
  have mem {a : ℝ} (h : |a| ≤ X) : ⌊2 * L * a⌋ ∈ I := by
    have := Nat.le_ceil (2 * L * X)
    obtain ⟨h, h'⟩ := abs_le.1 h
    refine Finset.mem_Icc.2 ⟨Int.le_floor.2 ?_, Int.floor_le_iff.2 ?_⟩ <;> push_cast <;> nlinarith
  have near {a b : ℝ} (h : ⌊2 * L * a⌋ = ⌊2 * L * b⌋) : |a - b| ≤ L⁻¹ / 2 := by
    have := (Int.abs_sub_lt_one_of_floor_eq_floor h).le
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)] at this
    field_simp
    linarith
  have maps : Set.MapsTo φ (shortVecs X g) (Fintype.piFinset fun _ : Fin n => I ×ˢ I) := fun x hx =>
    Fintype.mem_piFinset.2 fun j => Finset.mem_product.2
      ⟨mem ((Complex.abs_re_le_norm _).trans (hx j).2), mem ((Complex.abs_im_le_norm _).trans (hx j).2)⟩
  have inj : Set.InjOn φ (shortVecs X g) := fun x hx y hy eq => sub_eq_zero.1 <| min _ fun j => by
    rw [vec_of_sub]
    refine ⟨(hx j).1.sub (hy j).1, (Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
    exact (add_le_add (near (congrArg Prod.fst (congrFun eq j))) (near (congrArg Prod.snd (congrFun eq j)))).trans (add_halves _).le
  refine ⟨.of_injOn maps inj (Finset.finite_toSet _), ?_⟩
  grw [Set.ncard_le_ncard_of_injOn φ maps inj (Finset.finite_toSet _)]
  rw [Set.ncard_coe_finset, Fintype.card_piFinset_const, Finset.card_product, ← sq, ← pow_mul, Nat.cast_pow, pow_mul X]
  gcongr
  rw [show I.card = 2 * ⌈2 * L * X⌉₊ + 1 by simp only [I, Int.card_Icc]; omega,
    show X ^ (n.factorial + (n - 1) + 5) = L * X * X ^ 3 by rw [hL]; ring]
  have := Nat.ceil_lt_add_one (show 0 ≤ 2 * L * X by positivity)
  have := pow_le_pow_left₀ zero_le_two hX 3
  have := one_le_mul_of_one_le_of_one_le L1 X1.le
  push_cast
  nlinarith

variable (k n) in
theorem exists_support : ∃ C : ℝ, 2 ≤ C ∧ ∀ (y : ℝ) (f : G k n → ℂ), Function.support f ⊆ supp k n y →
    ∀ g, orbitSum (MirabolicSubgroup₄ k n) f g ≠ 0 → lastVec k n ∈ shortVecs 2 g ∧ shortSpan C g = ⊤ ∧ Real.exp (-y) ≤ absDet g := by
  obtain ⟨C, -, cpt, hC⟩ := exists_compact_Uni (k := k) (n := n)
  obtain ⟨q, R, hq, hR⟩ := exists_box_superset
    (isCompact_iUnion fun i => isCompact_iUnion fun j => cpt.image (continuous_entry i j))
  refine ⟨max 2 (n * (q * R * 2 * 1)), le_max_left _ _, fun y f hf g ne => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : Cosets (MirabolicSubgroup₄ k n), f (c.out.1 * g) ≠ 0 := by
    contrapose! ne
    simp [orbitSum, ne]
  have mem := hf hc
  refine ⟨fun j => ?_, ?_, ?_⟩
  · have hi : (⟨n - 1, by have := j.2; omega⟩ : Fin n).1 + 1 = n := by have := j.2; simp only; omega
    rw [vec_of_lastVec g hi, ← mul_apply_of_mem_Mir c.out.2.2 g hi]
    exact lastRow_of_mem_supp mem hi j
  · obtain ⟨u, hu, t, κ, hκ, eq, ht, -⟩ := mem
    obtain ⟨γ, hγ, h⟩ := hC u hu
    rw [← shortSpan_global_mul_eq_top c.out.2.1, ← shortSpan_global_mul_eq_top hγ.1, eq, ← mul_assoc γ, ← mul_assoc γ]
    refine shortSpan_eq_top_of_entries hq fun i j => .mono ?_ (le_max_right _ _)
    rw [Units.val_mul, mul_apply, Finset.mul_sum]
    refine .sum fun l => ?_
    rw [mul_torus_apply, ← mul_assoc, ← mul_assoc]
    have := hR _ (Set.mem_iUnion₂.2 ⟨i, l, _, h, rfl⟩)
    exact .mul (.mul ⟨this.1, norm_mul_le_of_le (by simp) this.2⟩ ⟨(ht l).1, (ht l).2.2⟩)
      ⟨isInt_of_mem_maximalCompact hκ _ _, norm_le_of_mem_maximalCompact hκ _ _⟩
  · simpa [absDet_mul, absDet_of_mem_global c.out.2.1] using (absDet_of_mem_supp mem).1

end AutomorphicGLn.Family.GeometricSide₂
