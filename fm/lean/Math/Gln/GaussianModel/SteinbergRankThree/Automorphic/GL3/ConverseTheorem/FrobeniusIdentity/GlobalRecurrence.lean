import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.FrobeniusIdentity.Translations

noncomputable section
namespace AutomorphicGLn.Converse.Frobenius
open Polynomial Filter Topology MeasureTheory

variable {ρ c B : ℝ} {f g : ℝ → ℂ} {K : ℕ} {P : ℂ[X]}

def trunc (l : ℝ) : Module.End ℂ (ℝ → ℂ) := LinearMap.mulLeft ℂ fun x => if x < l then 1 else 0

theorem trunc_apply (l : ℝ) (f : ℝ → ℂ) (x : ℝ) : trunc l f x = if x < l then f x else 0 := by simp [trunc]

def early (ρ : ℝ) : Submodule ℂ (ℝ → ℂ) := ⨅ l, (slow ρ).comap (trunc l)

theorem mem_early : f ∈ early ρ ↔ ∀ l, trunc l f ∈ slow ρ := by simp [early]

theorem trunc_act_mem (hρ : 0 < ρ) (H : f ∈ early ρ) (a : TranslationCombination) (l : ℝ) : trunc l (act a f) ∈ slow ρ := by
  refine mem_early.1 (act_mem_of (fun y => mem_early.2 fun l => ?_) a) l
  convert act_mem hρ (mem_early.1 H (l + y)) (δ y) using 1
  ext x; simp [trunc_apply]

def IsThin (K : ℕ) (g : ℝ → ℂ) : Prop :=
  ∀ (a : Fin K → TranslationCombination) (R : ℝ), ∃ B ≥ (0 : ℝ), ∀ᶠ l : ℕ in atTop, ∃ p : Fin K → ℂ, ‖p‖ = 1 ∧
    ∀ x : ℝ, |x - l| ≤ R → ‖act (∑ j, p j • a j) g x‖ ≤ B

theorem exists_limit {a : Fin K → TranslationCombination}
    (H : ∀ᶠ l : ℕ in atTop, ∃ p : Fin K → ℂ, ‖p‖ = 1 ∧ Bd ρ c (trunc l (act (∑ j, p j • a j) g))) :
    ∃ p : Fin K → ℂ, ‖p‖ = 1 ∧ act (∑ j, p j • a j) g ∈ slow ρ := by
  obtain ⟨p, H⟩ := H.choice
  obtain ⟨q, hq, φ, mono, lim⟩ := (isCompact_sphere (0 : Fin K → ℂ) 1).tendsto_subseq' (x := p)
    (H.mono fun _ h => by simpa using h.1).frequently
  refine ⟨q, by simpa using hq, c, fun x => ?_⟩
  have : Continuous fun p : Fin K → ℂ => ‖act (∑ j, p j • a j) g x‖ := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply]; fun_prop
  refine le_of_tendsto ((this.tendsto q).comp lim) (mono.tendsto_atTop.eventually (p := fun l => ‖act (∑ j, p l j • a j) g x‖ ≤ _) ?_)
  filter_upwards [H, tendsto_natCast_atTop_atTop.eventually_gt_atTop x] with l h lt
  simpa only [trunc_apply, lt, ↓reduceIte] using h.2 x

def poly (p : Fin K → ℂ) : ℂ[X] := ∑ j : Fin K, monomial j (p j)

variable {p : Fin K → ℂ}

theorem op_poly (p : Fin K → ℂ) (f : ℝ → ℂ) (x : ℝ) : op (poly p) f x = ∑ j, p j * f (x + j.val) := by
  simp [poly, op_monomial]

theorem act_powers (p : Fin K → ℂ) : act (∑ j, p j • δ 1 ^ j.val) = op (poly p) := by
  simp [op, poly, Algebra.smul_def]

theorem natDegree_poly (p : Fin K → ℂ) : (poly p).natDegree ≤ K :=
  natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_monomial_le _).trans j.2.le

theorem inverts_poly (hρ : 0 < ρ) (hp : ‖p‖ = 1) {η : ℝ} (hη : 0 < η) (far : ∀ α ∈ (poly p).roots, η ≤ |ρ - ‖α‖|) :
    Inverts ρ ((1 + (1 + ρ) / η) ^ K) (poly p) := by
  obtain ⟨j, hj⟩ : ∃ j, 1 ≤ ‖p j‖ := by by_contra! h; exact ((pi_norm_lt_iff one_pos).2 h).ne hp
  exact inverts_of_roots hρ hη (j := j) (by simpa [poly, coeff_monomial, Fin.val_inj] using hj) (natDegree_poly p) far

theorem norm_sum_mul_le (hp : ‖p‖ = 1) {z : Fin K → ℂ} (H : ∀ j, ‖z j‖ ≤ B) : ‖∑ j, p j * z j‖ ≤ K * B := by
  simpa using norm_sum_le_of_le .univ fun j _ => norm_mul_le_of_le ((norm_le_pi_norm p j).trans hp.le) (H j)

theorem bd_commutator (hρ : 1 < ρ) (hp : ‖p‖ = 1) (hB : 0 ≤ B) {l l' : ℝ} (hl : l' ∈ Set.Icc l (l + 1))
    (H : ∀ x, |x - l'| ≤ K + 1 → ‖f x‖ ≤ B) :
    Bd ρ (K * (B * ρ ^ (K - l))) (op (poly p) (trunc l' f) - trunc l (op (poly p) f)) := fun x => by
  have pos := one_pos.trans hρ
  have : (op (poly p) (trunc l' f) - trunc l (op (poly p) f)) x =
      ∑ j, p j * ((if x + j.val < l' then f (x + j.val) else 0) - if x < l then f (x + j.val) else 0) := by
    simp [op_poly, trunc_apply, mul_sub]
  rw [this, mul_assoc, mul_assoc, ← Real.rpow_add pos]
  refine norm_sum_mul_le hp fun j => ?_
  have : (0 : ℝ) ≤ j.val := by positivity
  have : (j.val : ℝ) ≤ K := mod_cast j.2.le
  obtain ⟨_, _⟩ := hl
  have key (a : |x + j.val - l'| ≤ K + 1) (b : 0 ≤ K - l + x) : ‖f (x + j.val)‖ ≤ B * ρ ^ (K - l + x) :=
    (H _ a).trans (le_mul_of_one_le_right hB (Real.one_le_rpow hρ.le b))
  split_ifs <;> simp only [sub_self, norm_zero, sub_zero, zero_sub, norm_neg]
  all_goals first | positivity | exact key (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)

theorem ae_far (p : ℕ → Fin K → ℂ) :
    ∀ᵐ ρ : ℝ, ∀ᶠ l : ℕ in atTop, ∀ α ∈ (poly (p l)).roots, 1 / (l : ℝ) ^ 2 ≤ |ρ - ‖α‖| := by
  have le (l : ℕ) : volume (⋃ α ∈ (poly (p l)).roots.toFinset, Metric.ball ‖α‖ (1 / (l : ℝ) ^ 2)) ≤
      K * ENNReal.ofReal (2 * (1 / (l : ℝ) ^ 2)) := by
    grw [measure_biUnion_finset_le]
    simp only [Real.volume_ball, Finset.sum_const, nsmul_eq_mul]
    grw [Multiset.toFinset_card_le, card_roots', natDegree_poly]
  refine (ae_eventually_notMem (ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum le))).mono fun ρ h =>
    h.mono fun l h α hα => not_lt.1 fun lt => h (Set.mem_iUnion₂.2 ⟨α, Multiset.mem_toFinset.2 hα, lt⟩)
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_ne_top (by simp) ((Real.summable_one_div_nat_pow.2 one_lt_two).mul_left 2).tsum_ofReal_ne_top

theorem IsThin.recurrence (H : IsThin K g) (hg : ∀ ρ > 1, g ∈ early ρ) {ρ' : ℝ} (hρ' : 1 < ρ') :
    ∃ ρ ∈ Set.Ioo 1 ρ', ∃ p : Fin K → ℂ, ‖p‖ = 1 ∧ op (poly p) g ∈ slow ρ := by
  obtain ⟨B, hB, H⟩ := H (fun j => δ 1 ^ j.val) (K + 1)
  obtain ⟨p, H⟩ := H.choice
  simp only [act_powers] at H
  obtain ⟨ρ, far, hρ⟩ := (Measure.dense_of_ae (ae_far p)).exists_between hρ'
  have pos := one_pos.trans hρ.1
  have inv : ∀ᶠ l : ℕ in atTop, Inverts ρ (((2 + ρ) * l ^ 2) ^ K) (poly (p l)) := by
    filter_upwards [H, far, eventually_ge_atTop 1] with l h far hl
    have : (1 : ℝ) ≤ l ^ 2 := one_le_pow₀ (mod_cast hl)
    refine (inverts_poly pos h.1 (by positivity) far).mono pos (pow_le_pow_left₀ (by positivity) ?_ K)
    rw [one_div, div_inv_eq_mul]; linarith
  obtain ⟨r, hr⟩ := (inv.mono fun l h => h.onto (trunc l (op (poly (p l)) g)) (trunc_act_mem pos (hg ρ hρ.1) _ l)).choice
  obtain ⟨L, hL⟩ := eventually_atTop.1 (inv.and (hr.and H))
  let a (l : ℕ) : ℝ := ((2 + ρ) * (l + 1 : ℕ) ^ 2) ^ K * ((2 + ρ) * (l + 1 : ℕ) ^ 2) ^ K * (2 * (K * (B * ρ ^ (K - l : ℝ))))
  have step (l) (hl : L ≤ l) : Bd ρ (a l) (r (l + 1) - r l) := by
    obtain ⟨I, ⟨m, e⟩, u, small⟩ := hL l hl
    obtain ⟨I', ⟨m', e'⟩, u', small'⟩ := hL (l + 1) (by omega)
    refine ((I.mono pos (by gcongr; omega)).mul I' pos).bound (sub_mem m' m) ?_
    rw [two_mul]
    convert (bd_commutator hρ.1 u hB (l := l) (by simp) small').sub (bd_commutator hρ.1 u' hB (l := l) (by simp) small) using 1
    simp only [← e, ← e', ← op_mul, mul_comm (poly (p (l + 1))), map_sub, sub_sub_sub_cancel_right]
  have S : Summable a := by
    refine (((summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one (4 * K) (r := ρ⁻¹)
      (by rw [norm_inv, Real.norm_of_nonneg pos.le]; exact inv_lt_one_of_one_lt₀ hρ.1))).mul_left
      ((2 + ρ) ^ K * (2 + ρ) ^ K * 2 * K * B * ρ ^ K * ρ)).congr fun l => ?_
    simp only [a, Real.rpow_sub pos, Real.rpow_natCast, mul_pow, inv_pow]
    generalize ((l + 1 : ℕ) : ℝ) = t
    field_simp; ring
  obtain ⟨c, hc⟩ := (hL L le_rfl).2.1.1
  have bd (l) (hl : L ≤ l) : Bd ρ (c + ∑ i ∈ .Ico L l, a i) (r l) := by
    induction l, hl using Nat.le_induction with
    | base => simpa using hc
    | succ l hl ih => simpa only [Finset.sum_Ico_succ_top hl, add_assoc, add_sub_cancel] using ih.add (step l hl)
  refine ⟨ρ, hρ, ?_⟩
  simp only [← act_powers]
  refine exists_limit (c := K * ((c + ∑' i, a i) * ρ ^ (K : ℝ))) (eventually_atTop.2 ⟨L, fun l hl => ?_⟩)
  obtain ⟨-, ⟨-, e⟩, u, -⟩ := hL l hl
  have b := (bd l hl).mono (c' := c + ∑' i, a i) pos (by grw [S.sum_le_tsum _ fun i _ => by positivity])
  refine ⟨p l, u, fun x => ?_⟩
  rw [act_powers, ← e, op_poly, mul_assoc, mul_assoc, ← Real.rpow_add pos]
  refine norm_sum_mul_le u fun j => (b _).trans (mul_le_mul_of_nonneg_left ?_ b.nonneg)
  exact Real.rpow_le_rpow_of_exponent_le hρ.1.le (by grw [j.2.le, add_comm])

theorem mem_slow_of_le (H : f ∈ slow ρ) (pos : 0 < ρ) {ρ' : ℝ} (le : ρ ≤ ρ') (H' : trunc 0 f ∈ slow ρ') : f ∈ slow ρ' := by
  obtain ⟨c, H⟩ := H
  obtain ⟨c', H'⟩ := H'
  have := pos.trans_le le
  refine ⟨max c c', fun x => ?_⟩
  obtain lt | ge := lt_or_ge x 0
  · grw [← le_max_right]; simpa only [trunc_apply, lt, ↓reduceIte] using H' x
  · have := H.nonneg
    grw [← le_max_left, H x, le]

theorem IsThin.dependent (H : IsThin K g) (hg : ∀ ρ > 1, g ∈ early ρ) {ρ' : ℝ} (hρ' : 1 < ρ') :
    ∃ ρ ∈ Set.Ioo 1 ρ', (∃ P : ℂ[X], op P g ∈ slow ρ ∧ ∀ α, P.eval α = 0 → ‖α‖ ≠ ρ) ∧
      ∀ a : Fin K → TranslationCombination, ∃ p : Fin K → ℂ, ‖p‖ = 1 ∧ act (∑ j, p j • a j) g ∈ slow ρ := by
  obtain ⟨ρ₀, h₀, q, hq, m⟩ := H.recurrence hg hρ'
  obtain ⟨ρ, hρ, avoid⟩ := (Set.Ioo_infinite h₀.2).exists_notMem_finset ((poly q).roots.toFinset.image norm)
  have ne (α) (h : α ∈ (poly q).roots) : ‖α‖ ≠ ρ := fun e => avoid (Finset.mem_image.2 ⟨α, Multiset.mem_toFinset.2 h, e⟩)
  have one := h₀.1.trans hρ.1
  have pos := one_pos.trans one
  obtain ⟨c, m⟩ := mem_slow_of_le m (one_pos.trans h₀.1) hρ.1.le (trunc_act_mem pos (hg ρ one) _ 0)
  have : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ α ∈ (poly q).roots.toFinset, η ≤ |ρ - ‖α‖| :=
    (eventually_all_finset _).2 fun α h => eventually_le_nhds (abs_sub_pos.2 (ne α (Multiset.mem_toFinset.1 h)).symm)
  obtain ⟨η, hη, far⟩ := this.exists_gt
  have I := inverts_poly pos hq hη fun α h => far α (Multiset.mem_toFinset.2 h)
  have nz : poly q ≠ 0 := fun e => by
    have : q = 0 := funext fun j => by simpa [poly, coeff_monomial, Fin.val_inj] using congrArg (coeff · j) e
    simp [this] at hq
  refine ⟨ρ, ⟨one, hρ.2⟩, ⟨_, ⟨c, m⟩, fun α h => ne α ((mem_roots nz).2 h)⟩, fun a => ?_⟩
  obtain ⟨B, hB, H⟩ := H a (K + 1)
  choose d hd using fun j => act_mem pos ⟨c, m⟩ (a j)
  obtain ⟨D, hD⟩ := Finite.exists_le d
  refine exists_limit (c := (1 + (1 + ρ) / η) ^ K * (K * (B * ρ ^ (K : ℝ)) + K * |D|))
    (H.mono fun l ⟨p, hp, small⟩ => ⟨p, hp, I.bound (trunc_act_mem pos (hg ρ one) _ l) ?_⟩)
  rw [← sub_add_cancel (op _ _) (trunc l (op (poly q) (act (∑ j, p j • a j) g)))]
  refine ((bd_commutator one hq hB (by simp) small).mono pos (by gcongr; exacts [one.le, by simp])).add fun x => ?_
  rw [trunc_apply]; split_ifs
  · have : op (poly q) (act (∑ j, p j • a j) g) = act (∑ j, p j • a j) (op (poly q) g) := by
      simp only [op, AlgHom.comp_apply, ← act_mul, mul_comm]
    rw [this, mul_assoc]
    simpa using norm_sum_mul_le hp fun j => (hd j).mono pos ((hD j).trans (le_abs_self D)) x
  · rw [norm_zero]; positivity

end AutomorphicGLn.Converse.Frobenius
