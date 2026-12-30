import Gln.GaussianModel.SteinbergForms.FactorTheorem.Forms.Runge
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.ThreeCircles
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.TaylorPolynomials

namespace SteinbergForms.Factor.Forms

open SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergForms.Lam Filter Finset
open SteinbergRankThree (Jet jetOf monomialAt)
open scoped NNReal MatrixGroups

noncomputable section

variable [SteinbergRankThree.Datum] {P : Type} [Leaf P] {𝕜 : Coef} {m : ℕ}

theorem exists_taylorMap (z : P) : ∃ B : (P → Cl) →ₗ[Cl] MvPowerSeries (Var P) Cl, ∀ 𝕜 f, IsFn 𝕜 f → B f = taylor z f :=
  exists_linear <| .of_forall fun _ _ h => ⟨fun _ k => h.taylor_add k z, fun c _ => h.taylor_smul c z⟩

def hasse (d : Var P →₀ ℕ) : (P → Cl) →ₗ[Cl] P → Cl := .pi fun z => MvPowerSeries.coeff d ∘ₗ (exists_taylorMap z).choose

theorem hasse_eq {f : P → Cl} (h : IsFn 𝕜 f) (d) : hasse d f = fun z => (taylor z f).coeff d :=
  funext fun z => congrArg (MvPowerSeries.coeff d) ((exists_taylorMap z).choose_spec _ _ h)

theorem hasse_mem {f R B} (h : f ∈ Sec 𝕜 (region P R) fun _ => B) (d) : hasse d f ∈ Sec 𝕜 (region P R) fun _ => B * (ℓ ^ (R + 1)) ^ d.degree := by
  rw [hasse_eq h.1]
  refine ⟨h.1.coeff_taylor d, fun z r => ?_⟩
  have s := inv_pow_mul_height_lt r R.lt_add_one
  simpa [mul_inv_le_iff₀ (pow_pos (pow_pos ell_pos _) _)] using (h.1.cauchy s).1 (fun y m => h.2 y (disc_subset_region r s m)) d

open Polynomial in
theorem exists_nat_weights (k d : ℕ) : ∃ w : Fin k → Cl, (∀ j, w j ∈ (⊥ : Coef) ∧ ‖w j‖₊ ≤ ℓ ^ k) ∧
    ∀ n < k, ∑ j, w j * (j : ℕ) ^ n = if d = n then 1 else 0 := by
  refine ⟨fun j => (Lagrange.basis (range k) (Nat.cast : ℕ → Cl) j.1).coeff d, fun i => And.imp_right (le_trans · (prod_nat_nodes i i.2)) ?_, fun n l => ?_⟩
  · simp only [Lagrange.basis]
    induction (range k).erase i using Finset.induction generalizing d with
    | empty => rw [prod_empty, coeff_one]; split <;> simp
    | insert j s n ih =>
      rw [prod_insert n, prod_insert n, Lagrange.basisDivisor, mul_assoc, coeff_C_mul, nnnorm_mul, nnnorm_inv, sub_mul, coeff_sub, coeff_C_mul]
      refine ⟨mul_mem (inv_mem (sub_mem (natCast_mem ..) (natCast_mem ..))) (sub_mem ?_ (mul_mem (natCast_mem ..) (ih d).1)),
        mul_le_mul_right (nnnorm_sub_le_of_le ?_ ((nnnorm_mul ..).trans_le (mul_le_of_le_one_of_le (IsUltrametricDist.nnnorm_natCast_le_one ..) (ih d).2))) _⟩ <;>
        cases d <;> simp only [coeff_X_mul, coeff_X_mul_zero, ih, nnnorm_zero, zero_le, zero_mem]
  · have e := Lagrange.eq_interpolate (s := range k) (f := X ^ n) (Nat.cast_injective (R := Cl)).injOn (by simpa)
    rw [← coeff_X_pow, e]; simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, eval_pow, eval_X]; simp only [mul_comm, sum_range]

theorem exists_nodes_near (R D : ℕ) (d : Fin m →₀ ℕ) : ∃ w : (Fin m → Fin D) → Cl, (∀ a, w a ∈ (⊥ : Coef) ∧ ‖w a‖₊ ≤ (ℓ ^ D) ^ m) ∧
    ∀ 𝕜 B, ∀ g ∈ Sec 𝕜 (region (Hs m) R) fun _ => B, ∀ z ∈ region (Hs m) R, ∀ y : (Fin m → Fin D) → Hs m,
      (∀ a i, coord (y a) i - coord z i = ℓ ^ (R + 1 + (m + 1)) * (a i : ℕ)) →
        ‖∑ a, w a * g (y a) - (ℓ ^ (R + 1 + (m + 1))) ^ d.degree * hasse d g z‖₊ ≤ B * (ℓ : ℝ≥0)⁻¹ ^ D := by
  choose w b e using exists_nat_weights D
  have bd (a : Fin m → Fin D) : ‖∏ i, w (d i) (a i)‖₊ ≤ (ℓ ^ D) ^ m := by
    simpa using prod_le_pow_card univ _ _ fun i _ => (b (d i) (a i)).2
  refine ⟨fun a => ∏ i, w (d i) (a i), fun a => ⟨prod_mem fun i _ => (b ..).1, bd a⟩, fun 𝕜 B g h z r y k => ?_⟩
  let c (β : Fin m →₀ ℕ) := (ℓ ^ (R + 1 + (m + 1))) ^ β.degree * hasse β g z
  have s (a) : HasSum (fun β => c β * ∏ i, ((a i : ℕ) : Cl) ^ β i) (g (y a)) := by
    have l : y a ∈ disc z ((ℓ : ℝ≥0)⁻¹ ^ (R + 1 + (m + 1))) := fun i => by
      grw [k, nnnorm_mul, IsUltrametricDist.nnnorm_natCast_le_one Cl (a i)]; simp
    refine (h.1.hasSum_taylor (inv_pow_mul_height_lt r (by omega)) l).congr_fun fun β => ?_
    rw [prod_congr rfl fun i _ => congrArg (· ^ β i) (k a i)]
    simp only [c, hasse_eq h.1, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]; ring
  refine nnnorm_le_of_hasSum ((hasSum_sum fun a _ => (s a).mul_left _).sub (hasSum_ite_eq d (c d))) fun β => ?_
  rw [show (if β = d then c d else 0) = c β * if β = d then 1 else 0 by split <;> simp [*]]
  simp only [mul_left_comm _ (c β)]
  rw [← mul_sum, ← mul_sub, nnnorm_mul]
  obtain l | l := lt_or_ge β.degree D
  · simp only [← prod_mul_distrib]
    rw [← Fintype.prod_sum fun i (j : Fin D) => w (d i) j * (j : ℕ) ^ β i]
    simp [fun i => e (d i) _ ((β.le_degree i).trans_lt l), prod_boole, Finsupp.ext_iff, eq_comm]
  have : ‖c β‖₊ ≤ B * ((ℓ : ℝ≥0)⁻¹ ^ (m + 1)) ^ D := by
    grw [← pow_le_pow_right_of_le_one' (pow_le_one' inv_ell_le _) l, nnnorm_mul, (hasse_mem h β).2 z r]
    exact le_of_eq (by simp [pow_add _ (R + 1), mul_pow]; field_simp [ell_pos.ne'])
  grw [this, nnnorm_sub_le_of_le (B := (ℓ ^ D) ^ m)]
  · exact le_of_eq (by simp only [inv_pow]; field_simp [ell_pos.ne']; ring)
  · exact IsUltrametricDist.nnnorm_sum_le_of_forall_le fun a _ => (nnnorm_mul ..).trans_le
      (mul_le_of_le_of_le_one (bd a) (by exact_mod_cast IsUltrametricDist.nnnorm_natCast_le_one Cl _))
  · split <;> simp [one_le_pow₀ (one_le_pow₀ one_lt_ell.le)]

section Line
open PowerSeries

theorem hasSubst_line (y z : P) : MvPowerSeries.HasSubst fun i => (C (coord y i - coord z i) * X : Cl⟦X⟧) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => show constantCoeff _ = _ by simp

def line (y z : P) (f : P → Cl) : Cl⟦X⟧ := MvPowerSeries.substAlgHom (hasSubst_line y z) (taylor z f)

theorem line_mul {f g : P → Cl} (a : IsFn 𝕜 f) (b : IsFn 𝕜 g) (y z) : line y z (f * g) = line y z f * line y z g := by
  simp only [line, a.taylor_mul b, map_mul]

theorem line_const (y z : P) (c : Cl) : line y z (fun _ => c) = C c := by rw [line, taylor_const]; exact AlgHom.commutes _ c

theorem sum_line (y z : P) (f n) : ∑ k ∈ range n, coeff k (line y z f) = taylorPoly n z f y := by
  have (k) (l : k ∈ range n) : coeff k (line y z f) = ∑ d : Jet P n, if k = d.1.degree then jetOf n z f d * monomialAt z d.1 y else 0 := by
    have e (d : Var P →₀ ℕ) : (taylor z f).coeff d • coeff k (d.prod fun i e => (C (coord y i - coord z i) * X : Cl⟦X⟧) ^ e) =
        if k = d.degree then (taylor z f).coeff d * monomialAt z d y else 0 := by
      rw [Finsupp.prod_pow]
      simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, ← map_pow, ← map_prod, coeff_C_mul_X_pow, Finsupp.degree_eq_sum,
        smul_eq_mul, mul_ite, mul_zero, monomialAt]
    rw [line, MvPowerSeries.substAlgHom_apply]
    refine ((MvPowerSeries.coeff_subst (hasSubst_line y z) ..).trans (finsum_congr e)).trans ?_
    rw [finsum_eq_sum_of_support_subset (s := (univ : Finset (Jet P n)).map ⟨Subtype.val, Subtype.val_injective⟩)]
    · exact sum_map ..
    · exact fun d h => Finset.mem_map.2 ⟨⟨d, (ite_ne_right_iff.1 h).1 ▸ mem_range.1 l⟩, mem_univ (α := Jet P n) _, rfl⟩
  rw [sum_congr rfl this, sum_comm]
  exact sum_congr rfl fun d _ => by simp [d.2]

variable {y z : Hs m}

theorem line_form (y z : Hs m) (a) : line y z (·.form a) = C (z.form a) + C (y.form a - z.form a) * X := by
  have e (i) : line y z (·.vec i) = C (z.vec i) + C (y.vec i - z.vec i) * X := by
    induction i using Fin.lastCases with
    | last => simp [line_const]
    | cast i =>
      rw [line, show taylor z (·.vec i.castSucc) = _ from taylor_coord z i, map_add, MvPowerSeries.substAlgHom_X]
      exact congrArg (· + _) (AlgHom.commutes ..)
  simp only [Hs.form_apply, Algebra.smul_def, ← sum_sub_distrib, map_sum, sum_mul, ← sum_add_distrib]
  rw [line, IsFn.taylor_sum (𝕜 := ⊥) fun i _ => (isFn_algebraMap _).mul (Hs.isFn_vec i), map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [(Hs.isFn_vec (𝕜 := ⊥) i).taylor_const_mul, map_smul, ← line, e, smul_eq_C_mul]; simp only [map_mul, map_sub]; ring

def steady (y z : Hs m) : Submonoid (Hs m → Cl) where
  carrier := {f | IsFn ⊥ f ∧ ∀ n, ‖coeff n (line y z f)‖₊ ≤ ‖f z‖₊ * spread y z ^ n}
  one_mem' := ⟨isFn_one, fun n => by rw [Pi.one_def, line_const, coeff_C]; split <;> simp [*]⟩
  mul_mem' a b := ⟨a.1.mul b.1, fun n => by
    rw [line_mul a.1 b.1, coeff_mul]
    refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun p m => ?_
    grw [nnnorm_mul, a.2, b.2, ← mem_antidiagonal.1 m]; exact le_of_eq (by simp; ring)⟩

theorem form_sub_le (y z : Hs m) (a) : ‖y.form a - z.form a‖₊ ≤ spread y z * ‖z.form a‖₊ :=
  nnnorm_sub_le_of_le (Hs.form_le_spread ..) (le_mul_of_one_le_left' (by simp))

theorem form_mem_steady (a) : (·.form a) ∈ steady y z := ⟨Hs.isFn_form isFn_id a, fun n => by
  rw [line_form]; rcases n with _ | _ | n <;> simp [-map_sub, mul_comm _ (spread y z), form_sub_le]⟩

theorem inv_mem_steady {a} (h : a ≠ 0) : (fun x => (x.form a)⁻¹) ∈ steady y z := ⟨Hs.isFn_form_inv isFn_id a, fun n => by
  have e := line_mul (𝕜 := ⊥) (Hs.isFn_form isFn_id a) (Hs.isFn_form_inv isFn_id a) y z
  rw [show _ * _ = fun _ : Hs m => (1 : Cl) from funext fun x => mul_inv_cancel₀ (by simpa), line_const, line_form, add_mul, mul_assoc] at e
  have p : 0 < ‖z.form a‖₊ := by simpa
  induction n with
  | zero => simp [eq_inv_of_mul_eq_one_right (by simpa using (congrArg (coeff 0) e).symm : z.form a * constantCoeff (line y z fun x => (x.form a)⁻¹) = 1)]
  | succ n ih =>
    replace e := (congrArg (coeff (n + 1)) e).symm
    rw [map_add, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_succ_C, add_eq_zero_iff_eq_neg] at e
    refine le_of_mul_le_mul_left ?_ p
    grw [← nnnorm_mul, e, nnnorm_neg, nnnorm_mul, ih, form_sub_le]; exact le_of_eq (by ring)⟩

def IsPoly (y z : Hs m) (n : ℕ) (f : Hs m → Cl) : Prop := IsFn ⊥ f ∧ ∃ p : Polynomial Cl, p.natDegree ≤ n ∧ line y z f = p ∧ p.eval 1 = f y

theorem IsPoly.mul {f g k n} : IsPoly y z k f → IsPoly y z n g → IsPoly y z (k + n) (f * g)
  | ⟨a, p, b, c, d⟩, ⟨a', q, b', c', d'⟩ => ⟨a.mul a', p * q, Polynomial.natDegree_mul_le_of_le b b', by simp [line_mul a a', *]⟩

theorem IsPoly.prod {α : Type*} {s : Finset α} {f : α → _} {n : α → ℕ} (h : ∀ a, IsPoly y z (n a) (f a)) : IsPoly y z (∑ a ∈ s, n a) (∏ a ∈ s, f a) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨isFn_one, 1, by simp, (line_const y z 1).trans (by simp), by simp⟩
  | cons a s _ ih => simpa using (h a).mul ih

theorem isPoly_form (a n) : IsPoly y z n ((·.form a) ^ n) := by
  simpa using IsPoly.prod (y := y) (z := z) (s := range n) (n := fun _ => 1) fun _ =>
    ⟨Hs.isFn_form isFn_id a, _, Polynomial.natDegree_linear_le (a := y.form a - z.form a) (b := z.form a), by simp [line_form, add_comm], by simp⟩

theorem IsPoly.taylorPoly_eq {f n} : IsPoly y z n f → taylorPoly (n + 1) z f y = f y
  | ⟨_, p, a, b, c⟩ => by simp [← sum_line, b, ← c, p.eval_eq_sum_range' (Nat.lt_add_one_of_le a)]

end Line

theorem exists_le_of_isFn {f : P → Cl} (h : IsFn 𝕜 f) (R) : ∀ᶠ Q : ℝ≥0 in atTop, f ∈ Sec 𝕜 (region P R) fun _ => Q :=
  let ⟨_, k⟩ := h.exists_bound
  (eventually_ge_atTop _).mono fun _ l => ⟨h, fun z r => (k R z r).trans l⟩

variable (m) in
theorem exists_taylor_near (R : ℕ) : ∃ q : Hs m → Cl, IsFn ⊥ q ∧ IsInv ⊥ q ∧ ∃ τ : ℕ, ∃ r > (1 : ℝ≥0), ∀ 𝕜, ∃ C, ∀ j, ∀ y ∈ region (Hs m) R,
    ∀ z ∈ region (Hs m) R, spread y z ≤ r → ∀ f ∈ Sec 𝕜 (region (Hs m) (R + 1)) 1,
      ‖f y - (q y)⁻¹ ^ j * taylorPoly (τ * j + 1) z (q ^ j * f) y‖₊ ≤ C * r⁻¹ ^ j := by
  obtain ⟨T, sub, h⟩ := exists_le_of_monomials (Hs m) (R + 1)
  choose! a b _ one ratio using fun g (m : g ∈ T) => exists_ratio (sub m)
  have ne (g) (m : g ∈ T) : b g ≠ 0 := nnnorm_pos.1 (one g m ▸ one_pos)
  obtain ⟨q, e⟩ : ∃ q : Hs m → Cl, q = ∏ g ∈ T, (·.form (b g)) := ⟨_, rfl⟩
  have st {y z} : q ∈ steady y z := e ▸ prod_mem fun _ _ => form_mem_steady _
  have fn : IsFn ⊥ q := (@st (Classical.arbitrary _) (Classical.arbitrary _)).1
  obtain ⟨r, big, small⟩ : ∃ r > (1 : ℝ≥0), r ^ (2 * #T + 1) ≤ ℓ := ((Continuous.tendsto' (f := (· ^ (2 * #T + 1))) (by fun_prop) (1 : ℝ≥0) 1
    (by simp)).eventually_le_const one_lt_ell).exists_gt
  have pos := one_pos.trans big
  refine ⟨q, fn, by rw [e, prod_fn]; exact .prod fun _ _ => Hs.isInv_form isFn_id _, #T, r, big, fun 𝕜 => (h 𝕜).imp fun C h j y ry z rz near f k => ?_⟩
  let φ : (Hs m → Cl) →ₗ[Cl] Cl := .proj y - (q y)⁻¹ ^ j • ∑ d : Jet (Hs m) (#T * j + 1), monomialAt z d.1 y • .proj z ∘ₗ hasse d.1 ∘ₗ .mulLeft Cl (q ^ j)
  have eq {f} (k : IsFn 𝕜 f) : φ f = f y - (q y)⁻¹ ^ j * taylorPoly (#T * j + 1) z (q ^ j * f) y := by
    simp [φ, hasse_eq (f := q ^ j * f) (((fn.mono bot_le).pow j).mul k), taylorPoly, jetOf, mul_comm (monomialAt ..)]
  rw [← eq k.1, ← mul_one C]
  refine h φ ?_ _ (by positivity) (fun d => ?_) 1 one_pos f k
  · obtain ⟨Q, l⟩ := (exists_le_of_isFn (𝕜 := 𝕜) ((fn.mono bot_le).pow j) (R + 1)).exists
    refine ⟨1 ⊔ ‖(q y)⁻¹ ^ j‖₊ * (Q * 1 * (ℓ ^ (2 * (R + 1) + 1)) ^ (#T * j + 1)), fun f k => ?_⟩
    rw [eq k.1]
    exact nnnorm_sub_le_of_le (le_sup_of_le_left (k.2 y (region_mono R.le_succ ry))) (le_sup_of_le_right ((nnnorm_mul ..).trans_le
      (mul_le_mul_right (taylorPoly_le (mul_mem_Sec l k) (region_mono R.le_succ rz) (region_mono R.le_succ ry) _) _)))
  let u := ∏ g ∈ T, g ^ d g
  have su : u ∈ steady y z := prod_mem fun g m => pow_mem (funext (ratio g m) ▸ (steady y z).mul_mem (form_mem_steady (a g)) (inv_mem_steady (ne g m))) _
  have eu : monomial T (R + 1) d = (∏ g ∈ T, ((ℓ : Cl) ^ (R + 1)) ^ d g) • u := by ext; simp [monomial, u, mul_pow, prod_mul_distrib]
  have qy : q y ≠ 0 := by simpa [e, prod_eq_zero_iff] using ne
  rw [eu, map_smul, eq (su.1.mono bot_le)]
  by_cases! l : ∀ g ∈ T, d g ≤ j
  · have := IsPoly.prod (y := y) (z := z) (s := T) fun g => (isPoly_form (a g) (d g)).mul (isPoly_form (b g) (j - d g))
    rw [sum_congr rfl fun g m => Nat.add_sub_cancel' (l g m), sum_const, smul_eq_mul] at this
    rw [IsPoly.taylorPoly_eq]
    · simp [qy]
    convert this using 1
    rw [e, ← prod_pow, ← prod_mul_distrib]
    refine prod_congr rfl fun g m => funext fun x => ?_
    have : x.form (b g) ≠ 0 := by simpa using ne g m
    simp [ratio g m, pow_sub₀ _ this (l g m), div_pow, field]
  obtain ⟨g, i, l⟩ := l
  have tiny {x} (r : x ∈ region (Hs m) R) : ‖monomial T (R + 1) d x‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ j := by
    grw [monomial, nnnorm_prod, prod_le_prod fun g m => (nnnorm_pow ..).trans_le (pow_le_pow_left' (generator_le (sub m) r) _), prod_pow_eq_pow_sum]
    exact pow_le_pow_right_of_le_one' inv_ell_le (l.le.trans (single_le_sum_of_canonicallyOrdered i))
  have qz : ‖q z‖₊ ≤ r ^ #T * ‖q y‖₊ := by
    simp only [e, prod_apply, nnnorm_prod, pow_card_mul_prod]
    gcongr; grw [Hs.form_le_spread z y, spread_comm, near]
  have last : (ℓ : ℝ≥0)⁻¹ ^ j * r ^ (2 * #T * j) ≤ r⁻¹ ^ j := by
    rw [pow_mul, ← mul_pow]; gcongr; grw [← small]; simp [pow_succ, pos.ne']
  generalize ∏ g ∈ T, ((ℓ : Cl) ^ (R + 1)) ^ d g = c at eu
  simp only [eu, Pi.smul_apply] at tiny
  rw [smul_sub, ← sum_line, mul_sum, smul_sum]
  refine le_trans (nnnorm_sub_le_of_le (le_mul_of_le_of_one_le (tiny ry) (one_le_pow₀ big.le)) (IsUltrametricDist.nnnorm_sum_le_of_forall_le fun n m => ?_)) last
  grw [nnnorm_smul, nnnorm_mul, (mul_mem (pow_mem st j) su).2 n, near, pow_le_pow_right₀ big.le (mem_range_succ_iff.1 m), ← tiny rz]
  simp only [Pi.mul_apply, Pi.pow_apply, nnnorm_mul, nnnorm_pow, smul_eq_mul]
  grw [qz]; exact le_of_eq (by simp [mul_pow, field, qy]; ring)

def transl (a : Fin m → ℚ_[ℓ]) : SL(m + 1, ℚ_[ℓ]) :=
  ⟨(Matrix.updateRow 1 (.last m) (Fin.snoc a 1)).transpose, by simp [det_updateRow_one]⟩

theorem form_transl (a) (z : Hs m) (i) : z.form ((transl a).toGL i) = z.vec i + algebraMap _ Cl ((Fin.snoc a 0 : Fin (m + 1) → ℚ_[ℓ]) i) := by
  change z.form (fun j => Matrix.updateRow 1 (.last m) (Fin.snoc a 1) j i) = _
  induction i using Fin.lastCases <;>
    simp [Hs.form_apply, Fin.sum_univ_castSucc, Matrix.one_apply, Algebra.algebraMap_eq_smul_one]

theorem factor_transl (a) (z : Hs m) : z.factor (transl a).toGL = 1 := by rw [Hs.factor, form_transl]; simp

theorem coord_transl (a) (z : Hs m) (i) : coord (transl a • z) i - coord z i = algebraMap _ Cl (a i) := by
  rw [Hs.coord_eq, Hs.sl_smul, Hs.vec_smul, factor_transl, form_transl]; simp [Hs.coord_eq]

theorem slash_transl (k a) (f : Hs m → Cl) (z) : slash k (transl a).toGL f z = f (transl a • z) := by
  rw [slash, factor_transl]; simp [Hs.sl_smul]

theorem isCompact_transl : IsCompact (transl (m := m) '' Metric.closedBall 0 1) :=
  (isCompact_closedBall ..).image (Continuous.subtype_mk (by fun_prop) _)

variable (m) in
theorem exists_approx_by_translate_values (R : ℕ) : ∃ r > (1 : ℝ≥0), ∀ θ > (0 : ℝ≥0), ∃ C : ℝ≥0, ∀ 𝕜 : Coef, ∀ y ∈ region (Hs m) R, 𝕜.Has y → ∀ᶠ k in atTop,
    ∃ (α : Type) (_ : Fintype α) (h : α → SL(m + 1, ℚ_[ℓ])) (A : α → Hs m → Cl),
      (∀ a, h a ∈ transl '' Metric.closedBall 0 1 ∧ A a ∈ Sec 𝕜 (region (Hs m) (R + 1)) fun _ => C ^ k) ∧
        ∀ f ∈ Sec 𝕜 (region (Hs m) (R + 1)) 1, ∀ z ∈ region (Hs m) R, spread y z ≤ r → ‖f y - ∑ a, A a z * slash k (h a).toGL f z‖₊ ≤ θ ^ k := by
  obtain ⟨q, fn, inv, τ, r, big, near⟩ := exists_taylor_near m R
  obtain ⟨Q, bq, bi⟩ := ((exists_le_of_isFn fn (R + 1)).and (exists_le_of_isFn inv (R + 1))).exists
  let s := R + 1 + 1 + (m + 1)
  let V : ℝ≥0 := ℓ ^ s * ℓ ^ (R + 1)
  obtain ⟨D, deep⟩ := (((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (inv_lt_one_of_one_lt₀ one_lt_ell)).const_mul (Q * Q * V ^ τ)).eventually_le_const
    (u := r⁻¹) (by simpa using one_pos.trans big)).exists
  refine ⟨r, big, fun θ p => ?_⟩
  obtain ⟨J, small⟩ := exists_pow_lt_of_lt_one (half_pos p) (inv_lt_one_of_one_lt₀ big)
  refine ⟨(Q * Q * V ^ τ * ℓ ^ (D * m)) ^ J, fun 𝕜 y ry has => ?_⟩
  obtain ⟨C, near⟩ := near 𝕜
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop (C ⊔ 1)] with k large
  have last : (C ⊔ 1) * r⁻¹ ^ (J * k) ≤ θ ^ k := by grw [large, pow_mul, small, ← mul_pow, mul_div_cancel₀ _ two_ne_zero]
  rw [← pow_mul]
  generalize J * k = j at last
  choose w bw lag using exists_nodes_near (m := m) (R + 1) (D * j)
  let v (a : Fin m → Fin (D * j)) (i) : ℚ_[ℓ] := ℓ ^ s * (a i : ℕ)
  have move (a z i) : coord (transl (v a) • z : Hs m) i - coord z i = ℓ ^ s * (a i : ℕ) := by simp [coord_transl, v]
  let c (d : Jet (Hs m) (τ * j + 1)) (z : Hs m) := (q y)⁻¹ ^ j * (((ℓ : Cl) ^ s)⁻¹ ^ d.1.degree * monomialAt z d.1 y)
  have ry' := region_mono R.le_succ ry
  have bc (d) : c d ∈ Sec 𝕜 (region (Hs m) (R + 1)) fun _ => Q ^ j * V ^ (τ * j) := by
    refine ⟨(isFn_const (pow_mem (inv_mem ((fn.mono bot_le).apply_mem has)) _)).mul ((isFn_const (pow_mem (inv_mem (pow_mem (natCast_mem ..) _)) _)).mul
      (.prod fun i _ => ((isFn_const (has i)).sub (isFn_coord i)).pow _)), fun z rz => ?_⟩
    rw [nnnorm_mul, nnnorm_pow]
    refine mul_le_mul' (pow_le_pow_left' (bi.2 y ry') _) ((nnnorm_monomial_le (fun i => nnnorm_sub_le_of_le (ry'.1 i) (rz.1 i)) ..).trans ?_)
    rw [nnnorm_pow, ← mul_pow]
    exact pow_le_pow (by simp [V]) (one_le_mul (one_le_pow₀ one_lt_ell.le) (one_le_pow₀ one_lt_ell.le)) (Nat.le_of_lt_add_one d.2)
  refine ⟨_, inferInstance, fun a => transl (v a), fun a => ∑ d, fun z => c d z * w d.1 a * q (transl (v a) • z) ^ j,
    fun a => ⟨⟨_, ?_, rfl⟩, sum_mem fun d _ => ⟨?_, fun z rz => ?_⟩⟩, fun f h z rz l => le_trans ?_ last⟩
  · exact mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
      simpa [v] using IsUltrametricDist.norm_natCast_le_one ℚ_[ℓ] (ℓ ^ s * a i))
  · exact ((bc d).1.mul (isFn_const (bot_le (a := 𝕜) (bw ..).1))).mul (((fn.mono bot_le).comp (Hs.isFn_sl_smul isFn_id _)).pow _)
  · have : transl (v a) • z ∈ region (Hs m) (R + 1) := disc_subset_region rz (inv_pow_mul_height_lt (j := s) rz (by omega)) fun i => by
      grw [move, nnnorm_mul, IsUltrametricDist.nnnorm_natCast_le_one Cl (a i)]; simp
    grw [nnnorm_mul, nnnorm_mul, nnnorm_pow, (bc d).2 z rz, (bw ..).2, bq.2 _ this]; exact le_of_eq (by ring)
  rw [← sub_add_sub_cancel]
  refine nnnorm_add_le_of_le ((near j y ry z rz l f h).trans (by gcongr; exact le_sup_left)) (le_mul_of_one_le_of_le le_sup_right ?_)
  have g : q ^ j * f ∈ Sec 𝕜 (region (Hs m) (R + 1)) fun _ => Q ^ j * 1 := mul_mem_Sec (pow_mem_Sec (sec_enlarge bq bot_le) j) h
  simp only [Finset.sum_apply, sum_mul, slash_transl]
  rw [sum_comm, taylorPoly, mul_sum, ← sum_sub_distrib]
  replace rz := region_mono R.le_succ rz
  refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun d _ => le_trans (le_of_eq ?_)
    ((mul_le_mul' ((bc d).2 z rz) (lag d.1 𝕜 _ _ g z rz _ (move · z))).trans (by grw [← deep]; exact le_of_eq (by ring)))
  rw [← nnnorm_mul, ← nnnorm_neg, neg_sub, mul_sub, mul_sum, hasse_eq g.1]
  congr 2
  · simp [mul_assoc]
  · have := ell_ne_zero; simp only [c, s, jetOf, inv_pow]; field_simp

end

end SteinbergForms.Factor.Forms
