import Gln.GaussianModel.SteinbergForms.Deformation.Chow.VertexRestriction
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.HermiteGrid

noncomputable section
namespace SteinbergForms.Deform
open Filter Topology GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam Matrix IsUltrametricDist
open SteinbergRankThree (AdicField ordOp Ordinary Bop monomialAt)
open scoped NNReal

attribute [-instance] NumberField.IsCMField.starRing

section
variable [SteinbergRankThree.Datum] {P : Type} [Leaf P]

open Polynomial in
theorem exists_nodes (n : ℕ) [NeZero n] : ∃ D ≠ (0 : ℤ), ∀ k d : ℕ, ∃ (u : Fin n × Fin k → ℤ) (L : ℕ → ℤ), (∀ a < n * k, L a = if d = a then D ^ k else 0) ∧
    ∀ (π : Cl) (a : ℕ), ∑ p, u p * π ^ p.2.1 * ((π * p.1.1) ^ (a - p.2) * a.choose p.2) = π ^ a * L a := by
  obtain ⟨D, z, h⟩ := SteinbergRankThree.Hermite.exists_combination (R := ℤ) Finset.univ_nonempty (x := fun b : Fin n => b.1) (Nat.cast_injective.comp Fin.val_injective)
  refine ⟨D, z, fun k d => ?_⟩
  have m := (monic_prod_X_sub_C (fun b : Fin n => (b.1 : ℤ)) .univ).pow k
  obtain ⟨u, -, e⟩ := h k (lcoeff ℤ d ∘ₗ modByMonicHom _) fun p h => congrArg (·.coeff d) ((modByMonic_eq_zero_iff_dvd m).2 h)
  refine ⟨u.uncurry, fun a => ∑ b, ∑ e : Fin k, u b e * (Polynomial.taylor (b.1 : ℤ) (X ^ a)).coeff e, fun a l => ?_, fun π a => ?_⟩
  · simp only [← e, LinearMap.comp_apply, modByMonicHom_apply]
    rw [(modByMonic_eq_self_iff m).2 (degree_lt_degree (by rwa [natDegree_X_pow, natDegree_pow, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_fin, mul_comm]))]
    simp [coeff_X_pow]
  · simp only [taylor_X_pow, coeff_X_add_C_pow, Fintype.sum_prod_type]; push_cast; simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e _ => ?_
    obtain l | l := lt_or_ge a e
    · simp [Nat.choose_eq_zero_of_lt l]
    · obtain ⟨c, rfl⟩ := exists_add_of_le l; simp only [add_tsub_cancel_left, Function.uncurry]; ring

open MvPowerSeries (coeff) in
theorem exists_hermite (n : Var P → ℕ) [∀ v, NeZero (n v)] : ∃ D > (0 : ℝ≥0), ∀ z ∈ region P 0, ∀ π : Var P → Cl, (∀ v, ‖π v‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ 2) →
    ∃ y : (∀ v, Fin (n v)) → P, (∀ b, y b ∈ region P 0 ∧ ∀ v, ‖coord (y b) v - coord z v‖₊ ≤ ‖π v‖₊) ∧ ∀ k 𝕜 B, ∀ f ∈ Sec 𝕜 (region P 0) 1,
      (∀ v, ‖π v‖₊ ^ (n v * k) ≤ B) → (∀ b (e : Var P →₀ ℕ), (∀ v, e v < k) → ‖coeff e (taylor (y b) f)‖₊ ≤ B) →
        ∀ d, ‖coeff d (taylor z f)‖₊ * ((∏ v, ‖π v‖₊ ^ d v) * D ^ k) ≤ B := by
  classical
  choose D n0 h using fun v => exists_nodes (n v)
  refine ⟨∏ v, ‖(D v : Cl)‖₊, Finset.prod_pos fun v _ => by simp [n0], fun z m π l => ?_⟩
  have sm := inv_pow_mul_height_lt m two_pos
  have π1 (v) := (l v).trans (pow_le_one' (inv_le_one_of_one_le₀ one_lt_ell.le) _)
  have le (v) (b : ℕ) : ‖π v * b‖₊ ≤ ‖π v‖₊ := by grw [nnnorm_mul, nnnorm_natCast_le_one, mul_one]
  choose y dy e using fun b : ∀ v, Fin (n v) => exists_mem_disc sm fun v => (le v (b v)).trans (l v)
  refine ⟨y, fun b => ⟨disc_subset_region m sm (dy b), fun v => e b v ▸ le ..⟩, fun k 𝕜 B f s tail low d => ?_⟩
  have far {a : Var P →₀ ℕ} (o : ¬∀ v, a v < n v * k) {c : ℝ≥0} (l : c ≤ 1) : ‖coeff a (taylor z f)‖₊ * ((∏ v, ‖π v‖₊ ^ a v) * c) ≤ B := by
    obtain ⟨v, o⟩ := not_forall.1 o
    grw [Lam.Lists.coeff_le_of_zero (B := 1) m s, l, one_mul, mul_one, ← tail v, ← pow_le_pow_right_of_le_one' (π1 v) (not_lt.1 o),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), Finset.prod_le_one fun v _ => pow_le_one' (π1 v) _, mul_one]
  by_cases o : ∀ v, d v < n v * k
  swap; · exact far o (pow_le_one' (Finset.prod_le_one fun _ _ => nnnorm_intCast_le_one ..) _)
  choose u L one sum using fun v => h v k (d v)
  have H := hasSum_sum (s := .univ) fun (p : ∀ v, Fin (n v) × Fin k) _ =>
    (SteinbergRankThree.Hermite.hasSum_coeff (B := 1) s.1 s.2 m (dy (p · |>.1)) (Finsupp.equivFunOnFinite.symm (p · |>.2.1))).mul_left (∏ v, u v (p v) * π v ^ (p v).2.1)
  replace H := H.congr_fun (g := fun a => coeff a (taylor z f) * ∏ v, π v ^ a v * L v (a v)) fun a => by
    simp only [← sum, Fintype.prod_sum, Finset.mul_sum, SteinbergRankThree.Hermite.coeff_monomialAt, e]
    exact Finset.sum_congr rfl fun p _ => by rw [Finset.prod_mul_distrib, mul_left_comm]; rfl
  have A := nnnorm_tsum_le_of_forall_le (C := B) (f := Function.update (fun a => coeff a (taylor z f) * ∏ v, π v ^ a v * L v (a v)) d 0) fun a => by
    obtain rfl | ne := eq_or_ne a d
    · simp
    rw [Function.update_of_ne ne]
    by_cases i : ∀ v, a v < n v * k
    · obtain ⟨v, ne⟩ := DFunLike.ne_iff.1 ne.symm
      rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [one v _ (i v), ne])]; simp
    · simpa [Finset.prod_mul_distrib] using far i (Finset.prod_le_one (s := .univ) fun v _ => nnnorm_intCast_le_one Cl (L v (a v)))
  rw [(H.update d 0).tsum_eq] at A
  have tri {x y : Cl} (a : ‖0 - x + y‖₊ ≤ B) (b : ‖y‖₊ ≤ B) : ‖x‖₊ ≤ B := by simpa using (nnnorm_add_le_max _ (-y)).trans (max_le a (by simpa))
  refine le_of_eq_of_le (by simp [one _ _ (o _), Finset.prod_mul_distrib, Finset.prod_pow]) (tri A (nnnorm_sum_le_of_forall_le fun p _ => ?_))
  grw [nnnorm_mul, low _ _ fun v => (p v).2.2, nnnorm_prod, Finset.prod_le_one fun v _ => by grw [nnnorm_mul, nnnorm_pow, nnnorm_intCast_le_one, π1]; simp, one_mul]

variable {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (J : Jets K P)

theorem norm_app_le {A} {ι : Type} [Fintype ι] {s : J.Fun} (b : J.Bdd 1 0 s) (a : IsOper A) (y : ι → P) (v : ∀ j, y j ∈ region P 0) (z : P) {β t u : ℝ}
    (h : ∀ᶠ i in σ.𝒰, ∀ 𝕜, ∀ f ∈ Sec 𝕜 (region P 0) 1, (∀ j, ‖trunc J β i *ᵥ J.jet i (y j) f‖₊ ≤ size t i) → ‖J.jet i z (A i f)‖₊ ≤ size u i)
    (l : ∀ j, ‖ordOp K J.chart (trunc J β) * s (y j)‖ ≤ (ℓ : ℝ) ^ t) : ‖J.app A s z‖ ≤ (ℓ : ℝ) ^ u := by
  obtain ⟨𝕜, lin, hz, hy⟩ := (a.eventually_linear.and ((Coef.eventually_has z).and (eventually_all.2 fun j => Coef.eventually_has (y j)))).exists
  obtain ⟨A', e⟩ := (lin.mono fun i l => exists_linear (A := A i) ((eventually_ge_atTop 𝕜).mono fun _ k f h =>
    ⟨fun _ => (l _ k).add h, fun _ c => (l _ k).smul c h⟩)).choice
  have low {i} (x : J.Idx i → Cl) : ‖trunc J β i *ᵥ x‖₊ ≤ ‖x‖₊ := pi_nnnorm_le_iff.2 fun u => by rw [trunc_mulVec]; split_ifs <;> simp [nnnorm_le_pi_nnnorm]
  obtain ⟨q, D, o, k⟩ := exists_ordinary (t := t) (C := ℓ) (fun _ => Sec 𝕜 (region P 0) 1) .univ (fun j i => (trunc J β i).mulVecLin ∘ₗ J.jetMap i (y j))
    (fun i => SteinbergRankThree.ellPow u i • J.jetMap i z ∘ₗ A' i) <| by
      filter_upwards [h, lin, e] with i h lin e
      refine ⟨1 * size (Fintype.card (Var P) * ((0 : ℕ) + 1)) i, fun f m => ?_⟩
      have fn := (lin 𝕜 le_rfl).isFn m.1
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, mulVecLin_apply, e _ f m.1, J.jetMap_eq m.1, J.jetMap_eq fn]
      refine ⟨fun j _ => ⟨fun u => ?_, (low _).trans (J.jet_le (B := 1) m (v j))⟩, fun _ => mul_mem (SteinbergRankThree.ellPow_mem ..) (fn.coeff_mem hz _), fun l => ?_⟩
      · rw [trunc_mulVec]; split_ifs; exacts [m.1.coeff_mem (hy j) _, zero_mem _]
      · grw [nnnorm_smul, h 𝕜 f m fun j => l j (by simp), SteinbergRankThree.ellPow, nnnorm_zpow, nnnorm_ell, _root_.inv_zpow', ← NNReal.rpow_intCast, size,
          ← NNReal.rpow_add (one_pos.trans one_lt_ell).ne']
        exact (NNReal.rpow_le_rpow_of_exponent_le one_lt_ell.le (by push_cast; linarith [Int.lt_floor_add_one (u * σ.N i)])).trans_eq (NNReal.rpow_one _)
  have x := le_rpow_of_forall (t := 0) fun ε p => norm_app_sub_le (y := z) b a y (q := fun i => SteinbergRankThree.ellPow u i • 1) (by fun_prop)
    (fun j => (o j).mul (ordinary_trunc J β)) (r := ℓ ^ ε) (by positivity) <| by
      filter_upwards [k, lin, e, const_le_size D p] with i k lin e c f m
      have m : f ∈ Sec 𝕜 (region P 0) 1 := ⟨m.1.mono bot_le, by simpa using m.2⟩
      rw [← size_eq_pow, ← coe_nnnorm, NNReal.coe_le_coe]
      simpa [e _ f m.1, J.jetMap_eq m.1, J.jetMap_eq ((lin 𝕜 le_rfl).isFn m.1), smul_mulVec] using (k.2 f m).trans c
  have w : ‖∑ j, (ordOp K J.chart fun i => q j i * trunc J β i) * s (y j)‖ ≤ 1 := norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => by
    grw [SteinbergRankThree.ordOp_mul _ (o j) (ordinary_trunc ..), mul_assoc, norm_mul_le, l, SteinbergRankThree.norm_ordOp_le_of_mul (r := ℓ ^ (-t)) _ (by positivity) (D * ℓ)
      (k.mono fun i k u v => by rw [← size_eq_pow]; exact_mod_cast k.1 j u v), ← Real.rpow_add ell_pos_real]
    simp
  have := (norm_add_le_max _ _).trans (max_le (x.trans_eq (by simp)) w)
  rwa [sub_add_cancel, SteinbergRankThree.ordOp_smul _ (.ellPow u) .one, J.chart_one, mul_one, SteinbergRankThree.norm_scalarOp_mul, SteinbergRankThree.norm_scalarOp_ellPow,
    Real.rpow_neg ell_pos_real.le, inv_mul_le_one₀ (Real.rpow_pos_of_pos ell_pos_real _)] at this

end

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (J : Jets K Hs₂) {T : Width} {β : ℝ} {z : Hs₂}

theorem exists_thick (b : β ∈ Set.Ioc 0 1) (l : ∀ j, β ≤ T j) (h : z ∈ region Hs₂ 0) : ∃ (ι : Type) (_ : Fintype ι) (C : Hs₂ → ℝ),
    Fintype.card ι * β ^ (2 * m) ≤ (8 * m + 1) ^ (2 * m) * 𝔾.vol T ∧ ∀ᶠ τ : ℝ in atTop, ∃ y : ι → Hs₂,
      (∀ b, y b ∈ region Hs₂ 0 ∧ ∀ v : Var Hs₂, ‖coord (y b) v - coord z v‖ ≤ (ℓ : ℝ) ^ (-(τ / (4 * T v.1)))) ∧ ∀ s : J.Fun, J.Bdd 1 0 s →
        (∀ b, ‖ordOp K J.chart (trunc J β) * s (y b)‖ ≤ (ℓ : ℝ) ^ (-τ)) →
          ∀ x, ‖J.app (fun i => Lam.Lists.expand (Lam.Lists.staircaseJets m {T} i) z) s x‖ ≤ (ℓ : ℝ) ^ (C x - τ / 2) := by
  classical
  have β0 := b.1
  have T0 (j) := β0.trans_le (l j)
  have m0 := NeZero.pos m
  have L := one_pos.trans one_lt_ell
  let n (v : Var Hs₂) := ⌈8 * m * T v.1 / β⌉₊
  have : ∀ v, NeZero (n v) := fun v => .of_pos (by have := T0 v.1; positivity)
  obtain ⟨D, D0, H⟩ := exists_hermite n
  obtain ⟨c, k⟩ := exists_pow_lt_of_lt_one D0 (inv_lt_one_of_one_lt₀ one_lt_ell)
  choose R hR using exists_region (P := Hs₂)
  refine ⟨∀ v, Fin (n v), inferInstance, fun x => (R x + 1) * ∑ j, T j + c * (β / (2 * m)) + 1 + Fintype.card (Var Hs₂) * (R x + 1), ?_, ?_⟩
  · calc _ = ∏ v, n v * β := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_var, Fintype.card_pi]; simp only [Fintype.card_fin, Nat.cast_prod]
      _ ≤ ∏ v : Σ _ : Fin 2, Fin m, (8 * m + 1) * T v.1 := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun v _ => by
        have := T0 v.1
        grw [(Nat.ceil_lt_add_one (by positivity)).le, add_mul, div_mul_cancel₀ _ β0.ne']; linarith [l v.1]
      _ = _ := by simp [Fintype.prod_sigma, DimGroup.vol, mul_pow]; ring
  filter_upwards [eventually_all.2 fun j => (tendsto_id.atTop_div_const (mul_pos four_pos (T0 j))).eventually_ge_atTop 2] with τ big
  let a (j) := ⌈τ / (4 * T j)⌉₊
  have pow (e : ℕ) : (ℓ : ℝ≥0)⁻¹ ^ e = ℓ ^ (-e : ℝ) := by simp [NNReal.rpow_neg]
  have mono {x y : ℝ} := NNReal.rpow_le_rpow_of_exponent_le (y := x) (z := y) one_lt_ell.le
  obtain ⟨y, near, H⟩ := H z h (fun v => ℓ ^ a v.1) fun v => by
    rw [nnnorm_pow, nnnorm_ell, pow, pow]; exact mono (neg_le_neg ((big v.1).trans (Nat.le_ceil _)))
  simp only [nnnorm_pow, nnnorm_ell] at near H
  refine ⟨y, fun b => ⟨(near b).1, fun v => ((near b).2 v).trans ((pow _).trans_le (mono (neg_le_neg (Nat.le_ceil _))))⟩,
    fun s bdd low x => norm_app_le J bdd (Lam.Cells.isOper_stair ..) y (near · |>.1) x ?_ low⟩
  have lim := (tendsto_finsetSum .univ fun j _ => (tendsto_exponent_div (σ := σ) (T0 j).le).const_mul (a j + R x : ℝ)).add
    (((tendsto_nat_ceil_mul_div_atTop (by positivity : 0 ≤ β / (2 * m))).comp σ.tendsto_cast).const_mul (c : ℝ))
  filter_upwards [lim.eventually_le_const (u := τ / 2 + ((R x + 1) * ∑ j, T j + c * (β / (2 * m)) + 1)) (by
    have sum (j) : a j * T j ≤ τ / 4 + T j := by
      have := T0 j
      grw [(Nat.ceil_lt_add_one (a := τ / _) (zero_le_two.trans (big j))).le]; exact le_of_eq (by field_simp)
    simp only [Fin.sum_univ_two]; linarith [sum 0, sum 1])] with i le 𝕜₀ f hf low
  have N : (0 : ℝ) < σ.N i := mod_cast σ.N_pos i
  specialize H ⌈β / (2 * m) * σ.N i⌉₊ 𝕜₀ (size (-τ) i) f hf (fun v => by
    have := T0 v.1; have : 0 ≤ τ / _ := zero_le_two.trans (big v.1)
    rw [← pow_mul, pow]; refine mono ?_; simp only [a, n, Nat.cast_mul]
    grw [← Nat.le_ceil, ← Nat.le_ceil, ← Nat.le_ceil]; exact le_of_eq (by field_simp; ring)) fun j e lt => by
      have : Nonempty (Var Hs₂) := ⟨0, (0 : Fin m)⟩
      have lt : (e.degree : ℝ) < β * σ.N i := by
        rw [Finsupp.degree_eq_sum, Nat.cast_sum]
        refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ => Nat.lt_ceil.1 (lt v)).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, card_var, nsmul_eq_mul]; push_cast; field_simp
      obtain ⟨u, rfl⟩ := J.exists_deg i (mod_cast lt.trans_le (mul_le_of_le_one_left N.le b.2))
      simpa [trunc_mulVec, lt, Jets.jet] using pi_nnnorm_le_iff.1 (low j) u
  obtain ⟨𝕜, has, ge⟩ := ((Coef.eventually_has z).and (eventually_ge_atTop 𝕜₀)).exists
  rw [add_sub_right_comm, size_add]
  refine J.jet_le ⟨(Lam.Lists.isLinear_expand (isFn_point has) _).isFn (hf.1.mono ge), fun w hw => nnnorm_sum_le_of_forall_le fun d hd => ?_⟩ (hR x)
  replace H := H d
  grw [← k.le, ← le_div_iff₀ (by positivity)] at H
  grw [nnnorm_mul, H, Dim.monomial_le (region_mono (Nat.zero_le _) h) hw]
  simp only [← pow_mul, Finset.prod_pow_eq_pow_sum, ← pow_add]
  rw [inv_pow, div_inv_eq_mul, size, ← NNReal.rpow_add_natCast L.ne', ← NNReal.rpow_add_natCast L.ne']
  refine mono ?_
  have s : ∑ v : Var Hs₂, a v.1 * d v + ∑ v, R x * d v ≤ ∑ j, (a j + R x) * expo (T j) i := by
    rw [← Finset.sum_add_distrib]; refine (Fintype.sum_sigma _).trans_le (Finset.sum_le_sum fun j _ => ?_)
    simp only [Lam.Lists.mem_staircaseJets, Finset.mem_singleton, exists_eq_left] at hd
    grw [← hd j, Lam.Lists.orders, Finsupp.degree_eq_sum, Finset.mul_sum]; simp [add_mul, Finsupp.split_apply]
  replace s := (Nat.cast_le (α := ℝ)).2 s
  simp only [Function.comp, ← mul_div_assoc (_ + _), ← mul_div_assoc _ (Nat.cast _), ← Finset.sum_div, ← add_div, div_le_iff₀ N] at le
  push_cast at s ⊢; linarith

theorem jetsOn_subst {L : Cuts K Hs₂ LeafGroup} {k : LocalGL₂} {Z s g} (h : Lam.jetsOn L Z (k • z) {T} s = 0) (x) (fn : ∀ j, IsFn ⊥ (g j)) :
    Lam.jetsOn L Z z {T} (L.app (fun i f z => power x g i z * f (k • z)) s) = 0 := by
  have a := fun z => Lam.Cells.isOper_stair (σ := σ) {T} z
  have v := (Lam.isFn_pair_smul (𝕜 := ⊥) isFn_id k).isOper.mul_left (isMult_power (σ := σ) x fn)
  rw [Lam.jetsOn_apply] at h ⊢
  rw [← Module.End.mul_apply (L.app _), ← Jets.app_comp (a z) v, Jets.app_congr ((a z).comp v) (((a z).comp v).comp (a (k • z))), Jets.app_comp ((a z).comp v) (a _),
    Module.End.mul_apply, Cuts.only_app _ ((a z).comp v), h, map_zero]
  obtain ⟨𝕜, p⟩ := (a (k • z)).linear
  filter_upwards [p] with i p f h
  have g (j) := ((fn j).mono (bot_le (a := 𝕜))).pow (expo (x j) i)
  have sub {f} (h : IsFn 𝕜 f) := Lam.Lists.coeff_subst h (IsFn.prod (s := .univ) fun j _ => (g j).comp (isFn_apply j)) (Lam.isFn_pair_smul isFn_id k) z
  refine Lam.Lists.expand_eq_iff.2 fun d m => (sub (h.mono bot_le) d).trans
    (.trans (Finset.sum_congr rfl fun e _ => ?_) (sub ((p 𝕜 le_rfl).isFn (h.mono bot_le)) d).symm)
  by_cases o : e.1 ∈ Lam.Lists.staircaseJets SteinbergForms.m {T} i
  · rw [Lam.Lists.coeff_expand o]
  simp only [Lam.Lists.mem_staircaseJets, Finset.mem_singleton, exists_eq_left, not_forall, not_lt] at m o
  obtain ⟨j, o⟩ := o
  exact mul_eq_mul_right_iff.2 (.inr ((Lam.Lists.entry_pi g (fun j => Hs.isFn_smul isFn_id (k j)) ..).trans
    (Finset.prod_eq_zero (Finset.mem_univ j) (Lam.Lists.entry_eq_zero (g j) (Hs.isFn_smul isFn_id _) ((m j).trans_le o)))))

theorem jetsOn_eq_zero_of_view {L : Cuts K Hs₂ LeafGroup} {x k Z s} (h : Lam.jetsOn L Z z {T} (L.app (view x k) s) = 0) : Lam.jetsOn L Z (k • z) {T} s = 0 := by
  have : Lam.jetsOn L Z (k • z) {T} ((L.app (viewInv x k) * L.app (view x k)) s) = 0 := jetsOn_subst (k := k⁻¹) (by rwa [inv_smul_smul]) x fun _ => isFn_slash_spike _
  simpa only [← Jets.app_comp (isOper_viewInv x k) (isOper_view x k), viewInv_view, Jets.app_id, Module.End.one_apply] using this

end SteinbergForms.Deform
