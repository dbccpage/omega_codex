import Gln.GaussianModel.SteinbergForms.Theta.ManySolutions.FormalGroupTrivialisation
import Gln.GaussianModel.SteinbergForms.Legs.Congruences.WeightsSchwarz
import Mathlib.NumberTheory.Harmonic.Bounds

noncomputable section
namespace SteinbergForms.Theta.Many
open Abelian Legs Legs.Heights MvPowerSeries Filter Finset
open scoped Classical Pointwise
open Real (exp log)

variable {V ι α : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {K : Finset Qbar} {r : ℝ}

theorem exists_root (o : 1 ≤ r) : ∃ β : Qbar, β ≠ 0 ∧ IsIntegral ℤ β ∧ (∀ e : Qbar →+* ℂ, ‖e β‖ ≤ exp (log r * (1 + log r))) ∧
    ∀ p : ℕ, 0 < p → p ≤ r → IsIntegral ℤ (β ^ p / p) := by
  choose! x e using fun (k : ℕ) (m : k ∈ Icc 1 ⌊r⌋₊) => IsAlgClosed.exists_pow_nat_eq (k : Qbar) (mem_Icc.1 m).1
  have pos {k} (m : k ∈ Icc 1 ⌊r⌋₊) : 0 < k := (mem_Icc.1 m).1
  have int (k m) : IsIntegral ℤ (x k) := .of_pow (pos m) (e k m ▸ isIntegral_natCast k)
  refine ⟨∏ k ∈ Icc 1 ⌊r⌋₊, x k, prod_ne_zero_iff.2 fun k m => ne_zero_pow (pos m).ne' (e k m ▸ mod_cast (pos m).ne'), .prod _ int, fun σ => ?_, fun p z l => ?_⟩
  · have := Real.log_nonneg o
    grw [← harmonic_floor_le_one_add_log r o, harmonic_eq_sum_Icc, Rat.cast_sum, mul_sum, Real.exp_sum, map_prod, norm_prod]
    gcongr with k m
    refine le_of_pow_le_pow_left₀ (pos m).ne' (by positivity) ?_
    rw [← norm_pow, ← map_pow, e k m, ← Real.exp_nat_mul, mul_left_comm]
    simpa [(pos m).ne', Real.exp_log (zero_lt_one.trans_le o)] using (Nat.le_floor_iff' (pos m).ne').1 (mem_Icc.1 m).2
  · have m : p ∈ Icc 1 ⌊r⌋₊ := mem_Icc.2 ⟨z, Nat.le_floor l⟩
    rw [← mul_prod_erase _ _ m, mul_pow, e p m, mul_div_cancel_left₀ _ (mod_cast z.ne')]
    exact .pow (.prod _ fun k m => int k (mem_of_mem_erase m)) _

theorem exists_axes (G : Formal ι (fieldIntegers K)) {P : Matrix ι ι Qbar} (u : IsUnit P.det) (m : ∀ i j, P i j ∈ fieldIntegers K) {N : Qbar} (n : ∀ i j, N * jacobian G.log i j ∈ fieldIntegers K) :
    ∃ G' : Formal ι (fieldIntegers K), (Germ.ofMatrix P).comp G'.log = G.log ∧ P.det ∈ fieldIntegers K ∧ ∀ p i l, P.det * N * G'.hasse p i l ∈ fieldIntegers K := by
  obtain ⟨P', e⟩ : ∃ P', (fieldIntegers K).subtype.mapMatrix P' = P := ⟨.of fun i j => ⟨_, m i j⟩, rfl⟩
  have r : (Germ.ofMatrix P).comp (.ofMatrix P⁻¹) = .id := by rw [Germ.ofMatrix_comp, P.mul_nonsing_inv u, Germ.ofMatrix_one]
  obtain ⟨G', h⟩ : ∃ G' : Formal ι (fieldIntegers K), G'.log = (Germ.ofMatrix P⁻¹).comp G.log := by
    refine ⟨⟨(Germ.ofMatrix P⁻¹).comp G.log, G.exp.comp (.ofMatrix P), ?_, ?_, G.add, G.add_mem, fun i => ?_, fun i j => ?_⟩, rfl⟩
    · rw [Germ.comp_assoc, ← G.log.comp_assoc, G.log_exp, Germ.id_comp, Germ.ofMatrix_comp, P.nonsing_inv_mul u, Germ.ofMatrix_one]
    · rw [Germ.comp_assoc, ← Germ.comp_assoc (.ofMatrix P), r, Germ.id_comp, G.exp_log]
    · simp only [Germ.ofMatrix_comp_apply, map_sum, map_smul, G.log_add, smul_add, sum_add_distrib]
    · rw [Germ.jacobian_comp, Germ.jacobian_ofMatrix]; exact sum_mem fun _ _ => mul_mem (G.jacobian_mem _ _) (m _ _)
  refine ⟨G', by rw [h, ← Germ.comp_assoc, r, Germ.id_comp], by rw [← e, ← RingHom.map_det]; exact P'.det.2, fun p i l => ?_⟩
  rw [Formal.hasse, mul_sum]
  refine sum_mem fun j _ => mul_assoc (P.det * N) _ _ ▸ mul_mem ?_ (Formal.factorial_mem (Formal.exp_mem j) i p)
  rw [h, Germ.jacobian_comp, Germ.jacobian_ofMatrix, Matrix.mul_apply, mul_sum]
  refine sum_mem fun k _ => ?_
  convert mul_mem (show P.adjugate l k ∈ fieldIntegers K by rw [← e, ← RingHom.map_adjugate]; exact (P'.adjugate l k).2) (n k j) using 1
  have := u.ne_zero
  simp [Matrix.inv_def]; field

def HasModel (x : Problem V ι α) (p₀ : ℕ) (ρ b R : ℝ) : Prop := ∃ s K, ∃ D > 0, x.Generators s ∧ (∀ F ∈ s, ValuesLe F (exp b)) ∧
  ∀ n > 0, ∀ a d, ∃ μ, x.Leads d μ ∧ (∀ P : QPlace, p₀ < P.p → x.IsIntegralAt P n a μ) ∧ (∀ F ∈ s ^ n, μ (F (x.site a)) ∈ fieldIntegers K) ∧
    ∀ e : Qbar →+* ℂ, ∃ ν : MvPowerSeries ι ℂ →ₗ[ℂ] ℂ, (∀ f, ν (f.map e) = e (μ f)) ∧ ∀ f B, SupLe ρ B f → ‖ν f‖ ≤ D * exp (R * Finsupp.weight x.weight d) * B

structure FrameLe (P : Matrix ι ι Qbar) (S : ℝ) : Prop where
  one_le : 1 ≤ S
  int (i j) : IsIntegral ℤ (P i j)
  le (e : Qbar →+* ℂ) (i j) : ‖e (P i j)‖ ≤ S

theorem FrameLe.det_le [DecidableEq ι] {P : Matrix ι ι Qbar} {S} (h : FrameLe P S) (e : Qbar →+* ℂ) : ‖e P.det‖ ≤ (Fintype.card ι).factorial * S ^ Fintype.card ι := by
  simpa [e.map_det] using! Matrix.det_le (A := P.map e) (abv := NormedField.toAbsoluteValue ℂ) (h.le e)

theorem Gauge.mem_funs {A : Torus V ι} [A.Algebraic] {Λ : Submodule ℤ V} [Λ.IsLattice ℚ] {G : Formal ι (fieldIntegers K)} {q Q p₀ n H a s u f} {P : QPlace}
    (g : Gauge A Λ (q * Q) p₀ G H a s u) (gen : Generates A Λ Q p₀ G) (h : A.Ample Λ H) (pn : 0 < n) (X : Abelian.Model A Λ P) (l : p₀ < P.p) (t : Λ.mkQ a ∈ tame Λ P.p)
    (i : X.triv (n • H) a * X.log.pull f ∈ series ι P.v.integer) : u ^ n * f ∈ funs G P.v.integer (q * Q) := by
  have pow : Gauge A Λ (q * Q) p₀ G (n • H) a (s ^ n) (u ^ n) :=
    Nat.le_induction (by simpa only [one_smul, pow_one]) (fun n _ h => by rw [succ_nsmul, pow_succ, pow_succ]; exact h.mul g) n (show 1 ≤ n from pn)
  obtain ⟨E, j, one, m⟩ := pow.unit P l
  have := mul_mem m (mem_functions_mul_iff_pull_dilate.2 (dilate_mem (O := P.v.integer) (fun _ => P.v_le_of_isIntegral) ((gen P l).2 X _ (j.div_mem (h.nsmul pn) X t one i)) q))
  rwa [mul_mul_mul_comm, MvPowerSeries.mul_inv_cancel _ (P.v.ne_zero_iff.1 (one.trans_ne one_ne_zero)), mul_one] at this

theorem exists_hasModel (A : Torus V ι) [A.Algebraic] (Λ : Submodule ℤ V) [Λ.IsLattice ℚ] : ∃ C, ∀ᶠ p₀ in atTop, ∀ {α : Type} [Finite α] (x : Problem V ι α), x.A = A → x.Λ = Λ →
    ∀ {q : ℕ} {S l r ε : ℝ}, 0 < q → (∀ p, p.Prime → p ∣ q → p ≤ p₀) → (∀ a, q • x.site a ∈ Λ) → FrameLe x.frame S → 0 < l → 1 ≤ r → (∀ i, x.weight i ∈ Set.Icc l (r * l)) → 0 < ε →
      ∃ (k : ℕ) (p : 0 < k), ∀ order, HasModel { x with H := k • x.H, ample := x.ample.nsmul p, order } p₀ (q : ℝ)⁻¹ (ε * k)
        ((C + 2 * log q + (Fintype.card ι + 1) * log S + log r * (1 + log r)) / l) := by
  obtain ⟨K₀, G, Q, pQ, gauges⟩ := exists_gauges A Λ
  obtain ⟨N, pN, den⟩ := exists_den fun i : ι × ι => jacobian G.log i.1 i.2
  obtain ⟨C, oC, red⟩ := exists_reduced (ι := ι)
  use log (2 * C * (Fintype.card ι).factorial * N * (Fintype.card ι + 1) * Q)
  filter_upwards [gauges] with p₀ ⟨gen, gauges⟩
  rintro α _ x rfl rfl q S l r ε pq small site size pl or ratio pε
  obtain ⟨k, pk, b, le, s, fin, span, val, gauge⟩ := exists_small gen gauges pq small x.ample site pε
  choose u gauge using gauge
  obtain ⟨β, z, int, house, root⟩ := exists_root or
  have oS := size.one_le
  have unit := x.frame.isUnit_iff_isUnit_det.1 (Matrix.mulVec_injective_iff_isUnit.1 x.injective)
  obtain ⟨K, sub, βK, uK, FK, PK⟩ := ((eventually_ge_atTop K₀).and <| (eventually_mem β).and <| (eventually_all.2 fun a => (gauge a).field).and <|
    (fin.eventually_all.2 fun F m => eventually_all.2 fun a => (Torus.overNumberField (x.ample.nsmul pk) (span.le (Submodule.subset_span m)) (x.site a)).eventually_series).and <|
    eventually_all.2 fun i => eventually_all.2 fun j => (eventually_mem (x.frame i j)).and (eventually_mem (N * jacobian G.log i j))).exists
  obtain ⟨G', axes, det, hasse⟩ := exists_axes (G.mono (integers_mono₅ sub)) unit (fun i j => ⟨(PK i j).1, size.int i j⟩) (N := N) fun i j => by
    rw [G.mono_log]; exact mem_fieldIntegers.2 ⟨(PK i j).2, den (i, j)⟩
  obtain ⟨D, oD, red⟩ := red K G'
  replace det := mul_mem det (natCast_mem _ N)
  replace red := red x.weight (fun _ => x.frame.det * N * β) x.weight_pos (by simp [z, pN.ne', unit.ne_zero]) (fun _ => mul_mem det ⟨βK, int⟩) fun p prime i j h => by
    have := root p prime.pos (le_of_mul_le_mul_right (by grw [← (ratio j).2, ← h, ← (ratio i).1]) pl)
    convert mul_mem (mul_mem (pow_mem det (p - 1)) (hasse p i j)) (mem_fieldIntegers.2 ⟨div_mem (pow_mem βK p) (natCast_mem _ p), this⟩) using 1
    rw [mul_pow _ β, ← pow_sub_one_mul prime.ne_zero]; ring
  refine ⟨k, pk, fun order => ⟨s, K, D * 2 ^ Fintype.card ι, by positivity, ⟨fin, span, fun F m => (val F m).1⟩, fun F m a e => by grw [(val F m).2 a e, le], fun n pn a d => ?_⟩⟩
  obtain ⟨R, eR⟩ : ∃ R, R = Germ.ofMatrix (((q * Q : ℕ) : Qbar) • x.frame) := ⟨_, rfl⟩
  have scale (f d) : coeff d (R.pull f) = (q * Q : ℕ) ^ d.degree * coeff d ((Germ.ofMatrix x.frame).pull f) := by rw [eR, ofMatrix_smul, Germ.comp_pull, coeff_dilate]
  obtain ⟨T, ops, ⟨c, c₀, lead⟩, bound⟩ := red (R.pull (u a ^ n)) (pull_mem (fun i => eR ▸ sum_mem fun j _ => Subalgebra.smul_mem _ (X_mem j)
    (⟨_, (fld K).mul_mem (natCast_mem _ (q * Q)) (PK i j).1⟩ : (fld K).toSubring)) (pow_mem (uK a) n)) (by simp [(gauge a).const]) d
  obtain ⟨μ, eμ⟩ : ∃ μ : MvPowerSeries ι Qbar →ₗ[Qbar] Qbar, ∀ f, constantCoeff (T (R.pull (u a ^ n) * f)) = μ f := ⟨coeff 0 ∘ₗ T ∘ₗ .mulLeft Qbar _, fun _ => rfl⟩
  simp only [eμ] at lead bound
  have mem {O f} (l : fieldIntegers K ≤ O) (m : u a ^ n * f ∈ funs G O (q * Q)) : μ (R.pull f) ∈ O := by
    refine eμ _ ▸ Formal.ops_apply ops l ?_
    rwa [← map_mul, ← Germ.comp_pull, eR, Matrix.smul_eq_diagonal_mul, ← Germ.ofMatrix_comp, Germ.comp_assoc, axes, G.mono_log, Germ.comp_pull, ← dilate, ← mem_funs]
  refine ⟨μ ∘ₗ R.pull.toLinearMap, ⟨c * (q * Q : ℕ) ^ d.degree, by simp [c₀, pq.ne', pQ.ne'], fun f v => ?_⟩, fun P large K' X f i => ?_, fun F m => ?_, fun e => ?_⟩
  · rw [mul_assoc]; exact (lead (R.pull f) fun j l => by rw [scale]; exact mul_eq_zero_of_right _ (Problem.vanishes_iff.1 v j l)).trans (by rw [scale])
  · exact mem (O := P.v.integer) (fun _ h => P.v_le_of_isIntegral h.2)
      ((gauge a).mem_funs (P := { P with K := K' }) gen (x.ample.nsmul pk) pn X large (mem_tame (P := P) (site a) small large) i)
  · obtain ⟨i, j⟩ := Problem.pow_induction (Q := fun n F => u a ^ n * F (x.site a) ∈ funs G AlgebraicIntegers₇ (q * Q) ∧ u a ^ n * F (x.site a) ∈ series ι (fld K).toSubring)
      (fun F m => by rw [pow_one]; exact ⟨(gauge a).mem F m, mul_mem (uK a) (FK F m a)⟩)
      (fun n F E f e => by rw [pow_add, Pi.mul_apply, mul_mul_mul_comm]; exact ⟨mul_mem f.1 e.1, mul_mem f.2 e.2⟩) pn F m
    exact ⟨mem inf_le_left (mem_funs.2 (pull_mem (by rw [← G.mono_log ((integers_mono₅ sub).trans inf_le_left)]; exact Formal.log_mem _) (dilate_series j _))), mem inf_le_right i⟩
  obtain ⟨t, sum⟩ := exists_expansion x.weight_pos (μ := μ) (ν := Finsupp.weight x.weight d + 1) fun f v => by rw [lead f (v.mono (by simp)), v d (by simp), mul_zero]
  refine ⟨(∑ j ∈ t, e (μ (monomial j 1)) • coeff j) ∘ₗ (R.map e).pull.toLinearMap, fun f => by simp [sum (R.pull f), ← Germ.map_pull, mul_comm], fun f B sup => ?_⟩
  have main := (sup.linear (by simp) (P := (((q * Q : ℕ) : Qbar) • x.frame).map e) (S := (Fintype.card ι + 1) * (q * Q * S)) (by positivity) fun i =>
    (sum_le_card_nsmul _ _ (q * Q * S) fun j _ => by grw [← size.le e i j]; simp).trans (by rw [nsmul_eq_mul]; gcongr; simp)).sum_le (by positivity) t
  rw [← Germ.map_ofMatrix, ← eR] at main
  grw [mul_right_comm D, mul_assoc _ _ B, mul_comm _ B, ← main, mul_sum, LinearMap.comp_apply, LinearMap.sum_apply]
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [LinearMap.smul_apply, norm_smul, mul_comm, mul_left_comm _ ‖_‖]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  obtain h | h := lt_or_ge (Finsupp.weight x.weight d) (Finsupp.weight x.weight j)
  · rw [lead _ (deep_monomial h.le 1), deep_monomial le_rfl 1 d h, mul_zero, map_zero, norm_zero]; positivity
  obtain ⟨Z, eZ⟩ : ∃ Z, Z = 2 * C * (Fintype.card ι).factorial * N * (Fintype.card ι + 1) * Q * q ^ 2 * S ^ (Fintype.card ι + 1) * exp (log r * (1 + log r)) := ⟨_, rfl⟩
  have one : 1 ≤ Z := by
    have := Real.log_nonneg or
    rw [eZ]; repeat' with_reducible apply one_le_mul_of_one_le_of_one_le
    exacts [one_le_two, oC, mod_cast Nat.factorial_pos _, mod_cast pN, by simp, mod_cast pQ, mod_cast pow_pos pq 2, one_le_pow₀ oS, Real.one_le_exp (by positivity)]
  have big : Z ^ j.degree ≤ exp (log Z / l * Finsupp.weight x.weight d) := by
    have := Real.log_nonneg one
    grw [← h, ← Congr.degree_le_weight (fun i => (ratio i).1) j, ← Real.log_le_iff_le_exp (by positivity), Real.log_pow]; exact le_of_eq (by field)
  rw [show log Z = log (2 * C * (Fintype.card ι).factorial * N * (Fintype.card ι + 1) * Q) + 2 * log q + (Fintype.card ι + 1) * log S + log r * (1 + log r) by
    rw [eZ, Real.log_mul, Real.log_mul, Real.log_mul]; (· simp); all_goals positivity] at big
  grw [← big, bound, prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, mul_assoc D, ← mul_pow Z]
  simp only [Germ.constantCoeff_pull, map_pow, (gauge a).const, one_pow, mul_one, map_mul, norm_pow, norm_mul, ← mul_pow, map_natCast, Complex.norm_natCast]
  gcongr D * ?_ ^ _
  grw [size.det_le, house, eZ]; exact le_of_eq (by field)

end SteinbergForms.Theta.Many
