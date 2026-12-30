import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.GraphCongruences

noncomputable section
namespace SteinbergForms.Sheets.Inside
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree SteinbergRankThree.Bop Matrix Polynomial Zeros
open SteinbergRankThree.Half (Cl Coef)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Roots)
open scoped Kronecker
variable [SteinbergRankThree.Datum] {σ : Scale} {k k' o : ℕ} {p q : Cl[X]} {𝕜 : Coef} {η : ℝ} {z : Cl}

def subst (o : ℕ) (p : Cl[X]) : Matrix (Fin o) (Fin o) Cl := .of fun d e => (p ^ e.1).coeff d

theorem sum_coeff (φ : Cl[X] →ₗ[Cl] Cl) (h : ∀ n ≥ o, φ (X ^ n) = 0) (f : Cl[X]) : ∑ e : Fin o, φ (X ^ e.1) * f.coeff e = φ f := by
  induction f using Polynomial.induction_on' with
  | add f g a b => simp [mul_add, Finset.sum_add_distrib, a, b]
  | monomial n c =>
    rw [Fin.sum_univ_eq_sum_range fun e => φ (X ^ e) * (monomial n c).coeff e]
    simp only [coeff_monomial, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    rw [← smul_X_eq_monomial, map_smul, smul_eq_mul, mul_comm]
    split_ifs with l
    exacts [rfl, by rw [h n (not_lt.1 l), mul_zero]]

theorem subst_comm (h : X ∣ p) (g : Cl[X]) : aeval (jordan Cl o) (g.comp p) * subst o p = subst o p * aeval (jordan Cl o) g := by
  ext d e
  have a := sum_coeff (o := o) (lcoeff Cl d ∘ₗ .mulLeft Cl (g.comp p)) (fun n l => X_pow_dvd_iff.1 (dvd_mul_left ..) _ (d.2.trans_le l)) (p ^ e.1)
  have b := sum_coeff (o := o) (lcoeff Cl d ∘ₗ (aeval p).toLinearMap)
    (fun n l => by simpa using X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd h n) _ (d.2.trans_le l)) (g * X ^ e.1)
  simp only [LinearMap.comp_apply, lcoeff_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, _root_.map_mul, _root_.map_pow, aeval_X] at a b
  simp only [Matrix.mul_apply, aeval_jordan, subst, of_apply]
  rw [a, b, comp_eq_aeval]

theorem coeff_pow_mem (h : ∀ n, p.coeff n ∈ 𝕜.int) (e n) : (p ^ e).coeff n ∈ 𝕜.int := by
  induction e generalizing n with
  | zero => rw [pow_zero, coeff_one]; split <;> simp
  | succ e ih => rw [pow_succ, coeff_mul]; exact sum_mem fun _ _ => mul_mem (ih _) (h _)

theorem exists_unipotent (h : ∀ n, p.coeff n ∈ 𝕜.int) (x : X ∣ p) (one : p.coeff 1 = 1) (o) : ∃ V : Matrix _ _ Cl, (∀ d e, V d e ∈ 𝕜.int) ∧ subst o p * V = 1 := by
  let U : Matrix (Fin o) (Fin o) 𝕜.int := .of fun d e => ⟨_, coeff_pow_mem h e d⟩
  have det : U.det = 1 := by
    rw [det_of_isLowerTriangular U fun d e l => Subtype.ext (X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd x e) _ l)]
    obtain ⟨w, rfl⟩ := x
    refine Finset.prod_eq_one fun d _ => Subtype.ext ?_
    rw [coeff_X_mul, coeff_zero_eq_eval_zero] at one
    simp [U, mul_pow, coeff_X_pow_mul', coeff_zero_eq_eval_zero, one]
  refine ⟨U.adjugate.map 𝕜.int.subtype, fun d e => (U.adjugate d e).2, ?_⟩
  rw [show subst o p = U.map 𝕜.int.subtype from rfl, ← Matrix.map_mul, mul_adjugate, det]; simp

theorem ordinary_int {α β : σ → Type} {a : ∀ i, Matrix (α i) (β i) Cl} (h : ∀ i u v, a i u v ∈ 𝕜.int) : Ordinary a :=
  .of_le (r := 1) 𝕜 (.of_forall fun i u v => by simpa [Coef.mem_int, ← NNReal.coe_le_coe] using h i u v)

theorem exists_inverse (h : ∀ n, p.coeff n ∈ 𝕜.int) (x : X ∣ p) (ne : p.coeff 1 ≠ 0) (η : ℝ) :
    ∃ V : ∀ i : σ, _, Ordinary V ∧ ∀ i, subst ⌊η * σ.N i⌋₊ p * V i = 1 := by
  set c := p.coeff 1
  rw [X_dvd_iff] at x
  have e (n) : (C (c⁻¹ ^ 2) * p.comp (C c * X)).coeff n = c⁻¹ ^ 2 * (p.coeff n * c ^ n) := by rw [coeff_C_mul, comp_C_mul_X_coeff]
  have one : c⁻¹ ^ 2 * (c * c ^ 1) = 1 := by field_simp
  choose V int inv using fun i : σ => exists_unipotent (𝕜 := 𝕜) (p := C (c⁻¹ ^ 2) * p.comp (C c * X)) (fun n => by
    rw [e]
    obtain _ | _ | n := n
    · simp [x]
    · exact one ▸ one_mem _
    convert mul_mem (h (n + 2)) (pow_mem (h 1) n) using 1
    change _ = _ * c ^ n; field_simp; ring) (X_dvd_iff.2 (by rw [e, x]; simp)) ((e 1).trans one) ⌊η * σ.N i⌋₊
  have D (c : Cl) := ordinary_powers (V := fun i => Fin ⌊η * σ.N i⌋₊) c fun _ => id
  refine ⟨_, ((D (c⁻¹ ^ 2)).mul (ordinary_int int)).mul (D c), fun i => ?_⟩
  rw [← mul_assoc, mul_eq_one_comm, ← mul_assoc, ← mul_assoc, ← inv i]
  congr 1; ext d n
  simp only [mul_diagonal, diagonal_mul, subst, of_apply, mul_pow (C _), ← C_pow, coeff_C_mul, ← pow_comp, comp_C_mul_X_coeff, id]; ring

theorem norm_of_mem (h : z ∈ disc k) : ‖z‖ = 1 := by
  have : ‖z - 1‖ < ‖(1 : Cl)‖ := by
    rw [norm_one]; exact lt_of_pow_lt_pow_left₀ _ zero_le_one ((h.out.trans_lt Leaf.ell_inv_lt).trans_eq (one_pow _).symm)
  simpa using Leaf.norm_eq_of_lt this

theorem level_mem_iff {y : Roots Cl} : level k y ∈ disc k ↔ ‖y‖ ^ 4 ≤ (ℓ : ℝ)⁻¹ := by
  refine ⟨fun h => ?_, (level_mem · k)⟩
  obtain l | l := le_max_iff.1 ((le_max_left ..).trans (max_norm_level k y).ge) <;> grw [l] <;> rw [← pow_mul']
  exacts [h, pow_le_of_le_one (by positivity) (Nat.cast_inv_le_one _) (by simp)]

theorem level_pow_sub (l : k ≤ k') (y : Roots Cl) : level k' y ^ ℓ ^ (k' - k) = level k y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Lines.level_pow, level, Roots.smul_apply, level]
  congr 1; simp [pow_add, mul_left_comm ((ℓ : ℚ_[ℓ]) ^ d)]

theorem level_add (x y : Roots Cl) : level k (x + y) = level k x * level k y := rfl

theorem shift_mem (l : k ≤ k') {x : Roots Cl} (s : ‖x‖ ^ 4 ≤ (ℓ : ℝ)⁻¹) (h : z ∈ disc k') : level k x * z ^ ℓ ^ (k' - k) ∈ disc k := by
  obtain ⟨y, rfl⟩ := exists_level k' (lt_of_pow_lt_pow_left₀ _ zero_le_one ((h.out.trans_lt Leaf.ell_inv_lt).trans_eq (one_pow _).symm))
  rw [level_pow_sub l, ← level_add, level_mem_iff]
  obtain l | l := le_max_iff.1 (IsUltrametricDist.norm_add_le_max x y) <;> grw [l]
  exacts [s, level_mem_iff.1 h]

variable {α : σ → Type} [∀ i, Fintype (α i)] {m : ∀ i, Matrix (α i) (α i) Cl[X]}

def step (z : Cl) (f : Cl[X]) : Cl[X] := taylor z (f - C (f.eval z))

theorem step_mem {f : Cl[X]} (a : ∀ n, f.coeff n ∈ 𝕜) (b : z ∈ 𝕜) (n) : (step z f).coeff n ∈ 𝕜 := by
  have k := comp_mem a (linear_mem b (one_mem 𝕜))
  rw [C_1, one_mul, add_comm, ← taylor_apply] at k
  rw [step, map_sub, taylor_C, coeff_sub, coeff_C]
  exact sub_mem (k n) (by split; exacts [by simpa using k 0, zero_mem _])

theorem _root_.SteinbergForms.Sheets.IsSlowPoly.ordinary_step (h : ∃ 𝕜 : Coef, ∀ i u v n, (m i u v).coeff n ∈ 𝕜)
    (int : ∀ᶠ i in σ.𝒰, ∀ z ∈ disc k, ∀ u v, ‖(m i u v).eval z‖ ≤ 1) (mem : z ∈ disc k) (l : η ≤ 1) :
    Ordinary fun i => lift (jordan Cl ⌊η * σ.N i⌋₊) ((m i).map (step z)) := by
  obtain ⟨𝕜, c⟩ := h
  obtain ⟨𝕜, le, a⟩ := ((eventually_ge_atTop 𝕜).and (Coef.eventually_mem z)).exists
  refine .of_le (r := ℓ) 𝕜 (int.mono fun i H u v => ?_)
  simp only [lift, of_apply, aeval_jordan, coeff_mul_X_pow', map_apply]
  split; swap; · simp
  refine ⟨step_mem (fun n => le (c ..)) a _, ?_⟩
  have := norm_coeff_le (r := 1) (f := (step z (m i u.2 v.2)).comp (C (ℓ : Cl) * X)) (fun w k => by
    simp only [eval_comp, step, taylor_eval, eval_sub, eval_mul, eval_C, eval_X]
    refine Leaf.norm_sub_le' (H _ ?_ ..) (H _ mem ..)
    rw [disc, Set.mem_ofPred, add_sub_assoc]
    obtain l | l := le_max_iff.1 (IsUltrametricDist.norm_add_le_max (ℓ * w) (z - 1)) <;> grw [l]
    · grw [norm_mul, k, mul_one, Lines.norm_ell]; exact pow_le_of_le_one (by positivity) (Nat.cast_inv_le_one _) (by simp)
    · exact mem) (u.1 - v.1)
  rw [comp_C_mul_X_coeff, norm_mul, norm_pow, Lines.norm_ell, inv_pow, mul_inv_le_iff₀ (pow_pos Leaf.ell_gt_zero _), one_mul] at this
  exact this.trans (pow_le_pow_right₀ Leaf.ell_gt.le ((Nat.sub_le ..).trans (u.1.2.le.trans (Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) l)))))

theorem ordRank_step (o : Ordinary fun i => lift (jordan Cl ⌊η * σ.N i⌋₊) ((m i).map (step z))) :
    ordRank (onJets η z fun y i => (m i).map (eval y) - (m i).map (eval z)) = ordRank fun i => lift (jordan Cl ⌊η * σ.N i⌋₊) ((m i).map (step z)) := by
  rw [← ordRank_reindex (fun _ => (jetEquiv _).prodCongr (.refl _)) (fun _ => (jetEquiv _).prodCongr (.refl _)) o]
  congr 1; ext i ⟨d, u⟩ ⟨e, v⟩
  exact .trans (by simp [onJets, actOn]) (jetMul_poly z (m i u v - C ((m i u v).eval z)) d e)

theorem _root_.SteinbergForms.Sheets.IsSlowPoly.comp (h : IsSlowPoly k m) (coef : ∀ n, q.coeff n ∈ 𝕜) (int : ∀ w, ‖w‖ ≤ 1 → ‖q.eval w‖ ≤ 1)
    (maps : ∀ z ∈ disc k', q.eval z ∈ disc k ∧ q.derivative.eval z ≠ 0) : IsSlowPoly k' fun i => (m i).map (·.comp q) := by
  classical
  have a : ∃ 𝕜 : Coef, ∀ i u v n, ((m i).map (·.comp q) u v).coeff n ∈ 𝕜 :=
    let ⟨𝕜', c⟩ := h.coef; ⟨𝕜' ⊔ 𝕜, fun _ _ _ => comp_mem (fun _ => le_sup_left (α := Coef) (c ..)) fun _ => le_sup_right (α := Coef) (coef _)⟩
  have b : ∀ᶠ i in σ.𝒰, ∀ z ∈ disc k', ∀ u v, ‖((m i).map (·.comp q) u v).eval z‖ ≤ 1 := h.integral.mono fun i H z s u v => by simpa using H _ (maps z s).1 u v
  refine ⟨a, h.degree.elim fun C d => ⟨C * q.natDegree, d.mono fun i d u v => natDegree_comp_le.trans (by grw [d, mul_right_comm])⟩, b, fun ε p => ?_⟩
  filter_upwards [h.slow ε p, Ioc_mem_nhdsGT one_pos] with η H l z s
  have o := IsSlowPoly.ordinary_step h.coef h.integral (maps z s).1 l.2
  specialize H _ (maps z s).1
  rw [ordRank_step o] at H
  rw [ordRank_step (IsSlowPoly.ordinary_step a b s l.2)]
  obtain ⟨𝕜, le, mem⟩ := ((eventually_ge_atTop 𝕜).and (Coef.eventually_mem z)).exists
  have c (n) : (step z q).coeff n ∈ 𝕜.int := ⟨step_mem (le <| coef ·) mem n, norm_coeff_le (r := 1) (fun w k => by
    simpa [step, taylor_eval] using Leaf.norm_sub_le' (int _ (Zeros.add_le k (norm_of_mem s).le)) (int _ (norm_of_mem s).le)) n⟩
  have x : X ∣ step z q := X_dvd_iff.2 (by simp [step])
  obtain ⟨V, oV, inv⟩ := exists_inverse (σ := σ) c x (by simpa [step] using (maps z s).2) η
  have oU := (ordinary_int (a := fun i : σ => subst ⌊η * σ.N i⌋₊ (step z q)) fun _ _ _ => coeff_pow_mem c ..).kronecker (.one (ι := α))
  refine le_trans (le_of_eq ?_) ((ordRank_mul_le_left (oU.mul o) (oV.kronecker (.one (ι := α)))).trans ((ordRank_mul_le_right oU).trans H))
  congr 1; funext i
  have : lift (jordan Cl ⌊η * σ.N i⌋₊) (((m i).map (·.comp q)).map (step z)) * subst _ (step z q) ⊗ₖ (1 : Matrix (α i) _ _) =
      subst _ (step z q) ⊗ₖ (1 : Matrix (α i) _ _) * lift (jordan Cl _) ((m i).map (step (q.eval z))) := by
    ext ⟨d, u⟩ ⟨e, v⟩
    have k : step z ((m i u v).comp q) = (step (q.eval z) (m i u v)).comp (step z q) := by simp [step, taylor_apply, Polynomial.comp_assoc]
    simpa [Matrix.mul_apply, Fintype.sum_prod_type, lift, Matrix.one_apply, k] using congr($(subst_comm x (step (q.eval z) (m i u v))) d e)
  rw [← this, mul_assoc, ← mul_kronecker_mul, inv, mul_one, one_kronecker_one, mul_one]

variable {K K' : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Tensor K'] [ValuedField K'] [AdicField σ K'] {a : Cl → Bop K}

theorem shift_mem_holo (l : k ≤ k') {x : Roots Cl} (s : ‖x‖ ^ 4 ≤ (ℓ : ℝ)⁻¹) (h : a ∈ holo K k) : (fun z => a (level k x * z ^ ℓ ^ (k' - k))) ∈ holo K k' := by
  refine restrict_closure _ (fun z => level k x * z ^ ℓ ^ (k' - k)) ?_ h
  rintro _ (⟨c, l, rfl⟩ | ⟨α, _, R, m, slow, rfl⟩)
  · exact const_mem_holo l
  obtain ⟨𝕜, mem⟩ := (Coef.eventually_mem (level k x)).exists
  have u := norm_of_mem (level_mem s k)
  have := (slow.comp (𝕜 := 𝕜) (k' := k') (q := monomial (ℓ ^ (k' - k)) (level k x)) (fun n => by rw [coeff_monomial]; split; exacts [mem, zero_mem _])
    (fun w k => by simpa [u] using pow_le_one₀ (norm_nonneg _) k) fun z h => ⟨by simpa using shift_mem l s h, by
      simp [derivative_monomial, norm_ne_zero_iff.1 (u.trans_ne one_ne_zero), norm_ne_zero_iff.1 ((norm_of_mem h).trans_ne one_ne_zero)]⟩).mem_holo (K := K) R
  simpa [Function.comp_def] using this

theorem map_mem_holo (f : Bop K →+* Bop K') (n : ∀ c, ‖c‖ ≤ 1 → ‖f c‖ ≤ 1) (o : ∀ {α : σ → Type} (R : Chart α) m, f (ordOp K R m) = ordOp K' R m)
    (h : a ∈ holo K k) : f ∘ a ∈ holo K' k := by
  refine (Subring.closure_le (t := (holo K' k).comap (f.compLeft Cl))).2 ?_ h
  rintro _ (⟨c, l, rfl⟩ | ⟨α, _, R, m, s, rfl⟩)
  · exact const_mem_holo (n c l)
  · have := s.mem_holo (K := K') R
    simp only [← o] at this; exact this

end SteinbergForms.Sheets.Inside
