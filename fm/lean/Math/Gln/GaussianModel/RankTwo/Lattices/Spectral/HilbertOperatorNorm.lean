import Gln.GaussianModel.RankTwo.Lattices.Spectral.PoincareSeries
import Gln.GaussianModel.MaassForms.Automorphic.SpectralGap.HilbertMatrixCoefficients

noncomputable section
namespace RankTwoForms.Lattices.Spectral
open Function MeasureTheory Set
open Maass.Automorphic.Gap (le_of_geometric)
open scoped MatrixGroups RealInnerProductSpace
variable {H : Subgroup G} {M : FldInt} {φ ψ w : G ⧸ H → ℝ} {C ρ : ℝ} {S : Set Cls}

theorem inner_toLp (a : MemLp φ 2) (b : MemLp ψ 2) : ⟪a.toLp, b.toLp⟫ = ∫ x, φ x * ψ x := integral_congr_ae (by
  filter_upwards [a.coeFn_toLp, b.coeFn_toLp] with x a b; simp [a, b, mul_comm])
theorem norm_toLp (a : MemLp φ 2) : ‖a.toLp‖ = √(∫ x, φ x ^ 2) := by simp only [norm_eq_sqrt_real_inner, inner_toLp, sq]

theorem norm_le_of_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : ℕ → E} (p : 0 < ρ)
    (s : ∀ m n, ⟪v (m + 1), v n⟫ = ⟪v m, v (n + 1)⟫) (h : ∀ n, ⟪v 0, v n⟫ ≤ C * ρ ^ n) : ‖v 1‖ ≤ ρ * ‖v 0‖ := by
  have c n : ‖v (n + 1)‖ * ‖v (n + 1)‖ ≤ ‖v n‖ * ‖v (n + 2)‖ := by grw [← real_inner_self_eq_norm_mul_norm, s, real_inner_le_norm]
  obtain z | z := (norm_nonneg (v 0)).eq_or_lt'
  · have := c 0; rw [z] at this ⊢; nlinarith
  have k (n : ℕ) : ‖v 1‖ / ‖v 0‖ * ‖v n‖ ≤ ‖v (n + 1)‖ := by
    induction n with
    | zero => simp [z.ne']
    | succ n i =>
      obtain e | e := (norm_nonneg (v (n + 1))).eq_or_lt'
      · simp [e]
      apply le_of_mul_le_mul_right _ e
      grw [mul_assoc, c, ← mul_assoc, i, mul_comm]
  have e m n : ⟪v m, v n⟫ = ⟪v 0, v (m + n)⟫ := by induction m generalizing n <;> grind
  refine (div_le_iff₀ z).1 (le_of_geometric (C := √C) p z fun n => (geom_le (u := fun n => ‖v n‖) (by positivity) n fun n _ => k n).trans ?_)
  grw [norm_eq_sqrt_real_inner, e, h, pow_add, Real.sqrt_mul' _ (by positivity), Real.sqrt_mul_self (by positivity)]

def sheetWeight (e : Cls) : ℝ := auxNorm e ^ (-1 / 40 : ℝ)
theorem sheetWeight_pos (e) : 0 < sheetWeight e := Real.rpow_pos_of_pos (auxNorm_pos e) _

structure Small (S : Set Cls) (f : G ⧸ H → ℝ) (C : ℝ) : Prop where
  continuous : Continuous f
  bounded : ∃ B, ∀ x, ‖f x‖ ≤ B
  decays : ∀ e ∈ S, Decays (sheetMatrix e) (f ·) (C * sheetWeight e)

structure Series (H : Subgroup G) (M : FldInt) (S : Set Cls) : Prop extends Period H M where
  zero : 0 ∈ S
  decays {φ k} : Seed φ → k ≠ 0 → ∃ C, ∀ e ∈ S, Decays (sheetMatrix e) (fold H (twist M k φ)) (C * sheetWeight e)

def Centred (φ : G ⧸ H → ℝ) : Prop := ∀ w, IsSteady w → ∫ x, w x * φ x = 0

theorem IsSteady.eq (h : IsSteady w) {g r : G} (e : atLevel g = atLevel r) : w g = w r := by simpa using h (g * r⁻¹) (by simp [mem_identityComponent_iff_atLevel_eq_one, e]) r

theorem centred_of_unit (z : ∫ x, φ x = 0) (u : ∀ k, ∃ γ ∈ H, atLevel γ = k) : Centred φ := fun w h => by
  suffices ∀ x, w x = w (1 : G) by simp [this, integral_const_mul, z]
  refine QuotientGroup.mk_surjective.forall.2 fun g => ?_
  obtain ⟨γ, m, e⟩ := u (atLevel g)
  rw [← h.eq e, ← QuotientGroup.mk_mul_of_mem 1 m, one_mul]

variable [IsLattice H]

theorem centred_of_smul (i : Integrable φ) (z : ∫ x, φ x = 0) (s : ∀ k x, φ (ofParts 1 k • x) = φ x) : Centred φ := fun w h => by
  have := Fintype.ofFinite SL(2, ModN)
  have e (g : G) : w g = w (ofParts 1 (atLevel g)) := h.eq rfl
  have c : Continuous w := (QuotientGroup.isQuotientMap_mk H).continuous_iff.2 <| IsLocallyConstant.continuous <| (IsLocallyConstant.iff_exists_open _).2 fun g =>
    ⟨(· * g⁻¹) ⁻¹' IdentityComponent, isClopen_identityComponent.2.preimage (by fun_prop), by simp, fun r m => by simpa using h _ m g⟩
  obtain ⟨B, b⟩ := Finite.exists_le fun k => ‖w (ofParts 1 k)‖
  replace b : ∀ x, ‖w x‖ ≤ B := QuotientGroup.mk_surjective.forall.2 fun g => e g ▸ b _
  have t : ∀ x, ∑ k, w (ofParts 1 k • x) = ∑ k, w (ofParts 1 k) := QuotientGroup.mk_surjective.forall.2 fun g =>
    Fintype.sum_equiv (.mulRight (atLevel g)) _ _ fun k => h.eq (g := ofParts 1 k * g) (by simp)
  have u k : ∫ x, w (ofParts 1 k • x) * φ x = ∫ x, w x * φ x := by simpa only [s] using integral_smul_eq_self (μ := volume) (g := ofParts 1 k) fun x => w x * φ x
  simpa [← Finset.sum_mul, t, integral_const_mul, z, u] using integral_finsetSum .univ fun k _ =>
    i.bdd_mul (f := fun x => w (ofParts 1 k • x)) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun _ => b _)

theorem Centred.orthogonal (z : Centred φ) (a : MemLp φ 2) (v : Lp ℝ 2 (volume : Measure (G ⧸ H))) (s : ∀ {χ}, Seed χ → IsSteady (smear χ v)) : ⟪v, a.toLp⟫ = 0 := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  obtain ⟨F, c, e⟩ : ∃ F : G → ℝ, Continuous F ∧ ∀ g, ∫ x, v (g • x) * φ x = F g :=
    ⟨fun g => ⟪DomMulAct.mk g • v, a.toLp⟫, (DomMulAct.continuous_mk.smul continuous_const).inner continuous_const, fun g => integral_congr_ae (by
      filter_upwards [a.coeFn_toLp, DomMulAct.smul_Lp_ae_eq (DomMulAct.mk g) v] with x a b; rw [a, b]; simp [mul_comm])⟩
  obtain ⟨b, k, p, n⟩ := exists_continuous_nonneg_pos (1 : G)
  have h : Seed fun g => b g * F g := ⟨by fun_prop, k.mul_right⟩
  have i := (h.1.integrable_of_hasCompactSupport (μ := volume) h.2).norm
  have j := ((MeasurePreserving.id volume).skew_product (g := fun (u : G) (x : G ⧸ H) => u • x) continuous_smul.measurable
    (.of_forall fun u => (measurePreserving_smul u volume).map_eq)).integrable_comp_of_integrable (i.mul_prod (Lp.memLp v).integrable_sq)
  have o := z _ (s h)
  simp only [smear, ← integral_mul_const] at o
  rw [← integral_integral_swap ((j.add (i.mul_prod a.integrable_sq)).mono' (by
    exact (h.1.fst'.stronglyMeasurable.mul ((Lp.stronglyMeasurable v).comp_measurable continuous_smul.measurable)).aestronglyMeasurable.mul a.aestronglyMeasurable.comp_snd)
    (.of_forall fun (g, x) => by
      dsimp [-Real.norm_eq_abs]; rw [← mul_add, mul_assoc, norm_mul]; gcongr
      exact abs_le.2 ⟨by nlinarith [sq_nonneg (v (g • x) + φ x)], by nlinarith [sq_nonneg (v (g • x) - φ x)]⟩))] at o
  simp only [mul_assoc, integral_const_mul, e] at o
  have : F 1 = 0 := by_contra fun z => (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (f := fun g => b g * (F g * F g)) (x := 1) (by fun_prop)
    k.mul_right (fun g => mul_nonneg (p g) (mul_self_nonneg _)) (by simp [n, z])).ne' o
  simpa [← e, ← inner_toLp (Lp.memLp v) a] using this

theorem Small.memLp (h : Small S φ C) {q} : MemLp φ q := h.bounded.elim fun B b => .of_bound h.continuous.aestronglyMeasurable B (.of_forall b)

variable (S) in
def good : Submodule ℝ (Lp ℝ 2 (volume : Measure (G ⧸ H))) where
  carrier := {v | ∃ q C, ∃ h : Small S q C, h.memLp.toLp = v ∧ ∃ K, ∀ f C (h : Small S f C), |⟪v, h.memLp.toLp⟫| ≤ K * C}
  zero_mem' := ⟨0, 0, ⟨continuous_const, ⟨0, by simp⟩, fun _ _ r => by simpa using Bohr.zero⟩, rfl, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨q, C, h, rfl, K, k⟩ ⟨q', C', h', rfl, K', k'⟩
    exact ⟨q + q', C + C', ⟨h.1.add h'.1, ⟨_, fun x => norm_add_le_of_le (h.2.choose_spec x) (h'.2.choose_spec x)⟩,
      fun e m r => by simpa [add_mul] using (h.3 e m r).add (h'.3 e m r)⟩, rfl, K + K', fun f C s => by grw [inner_add_left, abs_add_le, k f C s, k' f C s, add_mul]⟩
  smul_mem' := by
    rintro c _ ⟨q, C, h, rfl, K, k⟩
    exact ⟨c • q, |c| * C, ⟨h.1.const_smul c, ⟨_, fun x => norm_mul_le_of_le le_rfl (h.2.choose_spec x)⟩,
      fun e m r => by simpa [mul_assoc] using (h.3 e m r).mul c⟩, rfl, |c| * K, fun f C s => by grw [real_inner_smul_left, abs_mul, k f C s, mul_assoc]⟩

theorem dense (P : Series H M S) (a : MemLp φ 2 volume) (z : Centred φ) : a.toLp ∈ (good S).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  refine fun w o => z.orthogonal a w (P.isSteady ((Lp.memLp w).integrable one_le_two) fun φ h k n => ?_)
  obtain ⟨C, d⟩ := P.decays h (neg_ne_zero.2 n)
  obtain ⟨K, l⟩ := h.integral_twist_le P.1 k
  generalize -k = k at d l
  have t := h.twisted M k
  have := t.continuous_fold H
  obtain ⟨B, -, b⟩ := t.bounded H
  suffices ∀ c : ℂ, (c * ∫ g, twist M k φ g * w g).re = 0 from by_contra fun n => by simpa [n] using this (∫ g, twist M k φ g * w g)⁻¹
  intro c
  have s : Small S (fun x => (c * (covol H).toReal * fold H (twist M k φ) x).re) (‖c * (covol H).toReal‖ * C) :=
    ⟨by fun_prop, ⟨_, fun x => (Complex.abs_re_le_norm _).trans (norm_mul_le_of_le le_rfl (b x))⟩, 
      fun e m r => ((d e m r).mul (c * (covol H).toReal)).re.congr (fun _ => rfl) (by linarith)⟩
  have u {f : G ⧸ H → ℝ} (a : MemLp f 2) : ⟪s.memLp.toLp, a.toLp⟫ = (c * ∫ g, twist M k φ g * f g).re := by
    have i := a.integrable one_le_two
    rw [inner_toLp, ← t.unfold i, Complex.real_smul, ← mul_assoc, ← integral_const_mul]
    refine .trans ?_ (integral_re ((i.ofReal.bdd_mul this.aestronglyMeasurable (.of_forall b)).const_mul _))
    simp [← mul_assoc]
  rw [← u (Lp.memLp w), Lp.toLp_coeFn]
  exact o _ ⟨_, _, s, rfl, ‖c‖ * K, fun f C h => by grw [u, Complex.abs_re_le_norm, norm_mul, l f C h.1 h.2 (by simpa [sheetWeight] using h.3 0 P.zero), mul_assoc]⟩

theorem Series.gap (P : Series H M S) {A A' : (G ⧸ H → ℝ) → G ⧸ H → ℝ} (p : 0 < ρ) (m : ∀ {φ}, MemLp φ 2 → MemLp (A' φ) 2)
    (j : ∀ {φ ψ}, MemLp φ 2 → MemLp ψ 2 → ∫ x, A φ x * ψ x = ∫ x, φ x * A' ψ x)
    (s : ∀ {f C}, Small S f C → Small S (A f) (ρ * C)) (s' : ∀ {f C}, Small S f C → Small S (A' f) (ρ * C))
    (a : MemLp φ 2) (b : MemLp ψ 2) (z : Centred φ) : |∫ x, A φ x * ψ x| ≤ ρ * √(∫ x, φ x ^ 2) * √(∫ x, ψ x ^ 2) := by
  rw [j a b, ← inner_toLp a (m b), ← norm_toLp a, ← norm_toLp b]
  refine closure_minimal (t := {v | |⟪v, (m b).toLp⟫| ≤ ρ * ‖v‖ * ‖b.toLp‖}) ?_ (isClosed_le (by fun_prop) (by fun_prop)) (dense P a z)
  rintro _ ⟨q, C, h, rfl, K, k⟩
  grw [mem_ofPred_eq, inner_toLp, ← j h.memLp b, ← inner_toLp (s h).memLp b, abs_real_inner_le_norm]
  gcongr
  have t (n : ℕ) : Small S ((A' ∘ A)^[n] q) (C * (ρ ^ 2) ^ n) := by
    induction n with
    | zero => simpa
    | succ n h => rw [iterate_succ_apply']; convert s' (s h) using 1 <;> first | rfl | ring
  have e {f g : G ⧸ H → ℝ} {C D} (a : Small S f C) (b : Small S g D) := j a.memLp (s b).memLp
  have := norm_le_of_inner (v := fun n => ((t n).memLp (q := 2)).toLp) (C := K * C) (pow_pos p 2) (fun m n => by
    rw [real_inner_comm, inner_toLp, inner_toLp]
    simp only [iterate_succ_apply', comp_apply, ← e (t _) (t _)]; simp only [mul_comm]) fun n => (le_abs_self _).trans ((k _ _ (t n)).trans_eq (by ring))
  refine le_of_sq_le_sq ?_ (by positivity)
  grw [← real_inner_self_eq_norm_sq, inner_toLp, e h h, ← inner_toLp h.memLp (s' (s h)).memLp, real_inner_le_norm]
  exact (mul_le_mul_of_nonneg_left this (norm_nonneg _)).trans_eq (by simp only [iterate_zero_apply]; ring)

theorem period_Γm (N : Ideal FldInt) [NeZero N] : ∃ M, Period (Γm N) M := by
  obtain ⟨a, m, n⟩ := N.exists_mem_ne_zero_of_ne_bot (NeZero.ne N)
  refine ⟨auxMu * a * natLevel, by simp [n, natLevel_pos.ne'], Ideal.mul_mem_left _ _ natLevel_mem, fun δ h => ?_, Γm_le N⟩
  replace h i j := dvd_of_mul_right_dvd (h i j)
  have k i j := Ideal.mem_of_dvd _ (dvd_of_mul_left_dvd (h i j)) m
  obtain ⟨b, e⟩ : auxMu * a ∣ δ 1 0 := by simpa using h 1 0
  simp at k
  exact ⟨.of δ (by simp [e, mul_assoc]), mem_gamma.2 (by rw [(IntMat.low_eq (c := a * b)).2 (by simp [e, mul_assoc])]; simp [k, N.mul_mem_right b m]), rfl⟩

theorem Period.exists_series (P : Period H M) : ∃ M, Series H M {0} := by
  obtain ⟨D, n, h⟩ := P.saves (σ := 1) (fun i j => (1 : Matrix _ _ Fld) i j) (by simp)
  have Q := P.mul n
  exact ⟨_, Q, rfl, fun s k => by simpa [sheetWeight] using s.decays Q.ne Q.closes (h _ Q.ne (by simp)) k⟩

theorem markNorm_dil (r s e) :
    sheetWeight (e + s.cls) * markNorm (r * dil s) ^ (-1 / 20 : ℝ) = (s : ℝ) ^ (1 / 40 : ℝ) * (sheetWeight e * markNorm r ^ (-1 / 20 : ℝ)) := by
  have := markNorm_pos r; have := auxNorm_pos e; have := auxNorm_pos s.cls
  rw [show markNorm (r * dil s) = archNorm s⁻¹.root.1 * markNorm r by simp only [markNorm, mark_mul_dil, markAt_smul, mul_pow, Finset.prod_mul_distrib, archNorm_apply],
    Leg.archNorm_root, Leg.coe_inv, show s⁻¹.cls = -s.cls from rfl, auxNorm_neg, sheetWeight, sheetWeight, auxNorm_add]
  refine Real.log_injOn_pos (mem_Ioi.2 (by positivity)) (mem_Ioi.2 (by positivity)) ?_
  simp (disch := positivity) only [Real.log_mul, Real.log_rpow, Real.log_sqrt, Real.log_inv]; ring

omit [IsLattice H] in
theorem Decays.dil {f : G ⧸ H → ℂ} {s : Leg} {e} (h : Decays (sheetMatrix (e + s.cls)) f (C * sheetWeight (e + s.cls))) (q : s.val.1 ∈ range toArch) :
    Decays (dil s * sheetMatrix (e + s.cls)) f ((s : ℝ) ^ (1 / 40 : ℝ) * C * sheetWeight e) := fun r => by
  obtain ⟨q, k⟩ := q
  refine ((h (r * Lattices.dil s)).scale (q := q) fun z => (s.isUnit_val.map (MonoidHom.fst ..)).ne_zero (by simp [← k, z])).congr (fun x => ?_) (by rw [mul_assoc, markNorm_dil]; linarith)
  rw [← mul_assoc, mul_assoc r, lower_mul_dil, ← mul_assoc r, k]; congr 5; ext <;> simp

theorem val_unit_mem (k) : (Leg.unit k).val.1 ∈ range toArch := (exists_unit_gen k).elim fun u h => ⟨u, congrArg Prod.fst h.1⟩

theorem exists_series : ∃ M, Series Γ M univ := by
  obtain ⟨M, P⟩ := @period_Γm ⊤ ⟨top_ne_bot⟩
  replace P : Period Γ M := ⟨P.1, P.2, fun δ h => Γm_le _ (P.3 δ h), le_rfl⟩
  have all (e : Cls) : ∃ D ≠ 0, ∀ M ≠ 0, D ∣ M → Closes Γ M (sheetMatrix e) ∧ Saves M {g | (sheetMatrix e)⁻¹ * g ∈ Γ} := by
    obtain ⟨D, n, h⟩ := P.saves (σ := sheetMatrix e) (fun i j => (omegaMat e i j).1) fun _ _ => rfl
    obtain ⟨a, z, m⟩ := (auxPow e).exists_ne_zero_mem_isInteger (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (by simpa using (datum.aux _).ne_bot))
    refine ⟨auxMu * a * D, by simp [n, z], fun M o d => ⟨fun b => ?_, h M o (dvd_of_mul_left_dvd d)⟩⟩
    obtain ⟨c, k⟩ := (dvd_of_mul_right_dvd d).mul_right b
    rw [← map_mul, k, mul_assoc auxMu, map_mul, mul_comm a]
    exact carries_slide (Submodule.smul_mem _ c m)
  choose D n h using all
  let T := Fintype.piFinset fun i => Finset.Ico (0 : ℤ) (2 * datum.ord i)
  have Q := P.mul (Finset.prod_ne_zero_iff.2 fun e (_ : e ∈ T) => n e)
  refine ⟨_, Q, trivial, fun {φ k} s z => ?_⟩
  replace h e (m : e ∈ T) := h e _ Q.ne ((Finset.dvd_prod_of_mem D m).mul_left M)
  choose! C d using fun e m => s.decays Q.ne (h e m).1 (h e m).2 z
  obtain ⟨B, b⟩ := Finite.exists_le fun e : T => C e / sheetWeight e
  refine ⟨B, fun e _ r => ?_⟩
  let l : Cls := fun i => -(e i / (2 * datum.ord i))
  let u := Leg.unit (0, l) * .unit (0, l)
  have m : e + u.cls ∈ T := Fintype.mem_piFinset.2 fun i => by
    have p : (0 : ℤ) < 2 * datum.ord i := by simpa using datum.ord_pos i
    convert Finset.mem_Ico.2 ⟨Int.emod_nonneg (e i) p.ne', Int.emod_lt_of_pos _ p⟩
    simp [u, l, Leg.cls, Leg.unit, Int.emod_def]; ring
  refine (((d _ m).mono ((div_le_iff₀ (sheetWeight_pos _)).1 (b ⟨_, m⟩))).dil (by simpa [u, ← Leg.unit_add] using val_unit_mem (0, l + l)) r).congr (fun x => ?_) ?_
  · rw [← mul_assoc, (carries_unit (0, l) e).mk_eq]
  · simp only [u, Leg.coe_mul, Leg.coe_unit, one_mul, Real.one_rpow, le_rfl]

end RankTwoForms.Lattices.Spectral
