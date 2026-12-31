import Gln.GaussianModel.Ramanujan.BaseChange.FundamentalLemma.FirstRow
import Gln.GaussianModel.Ramanujan.BaseChange.FundamentalLemma.StepFunctions

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Lemma
open NumberField MeasureTheory GaussianFoundations.Ideles Matrix Filter Topology Metric
attribute [-simp] Valued.toNormedField.norm_le_iff Valued.toNormedField.norm_lt_iff Valued.toNormedField.norm_le_one_iff
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {v : Place E} {ψ : AddChar (Loc v) ℂ} {x y : (Loc v)ˣ} {d : ℤ}

def val (x : (Loc v)ˣ) : ℤ := -(exists_norm_eq_zpow x.ne_zero).choose

theorem norm_val (x : (Loc v)ˣ) : ‖x.1‖ = (pnorm v : ℝ) ^ (-val x) := by rw [val, neg_neg]; exact (exists_norm_eq_zpow x.ne_zero).choose_spec

theorem val_eq_iff : val x = d ↔ ‖x.1‖ = (pnorm v : ℝ) ^ (-d) := by rw [norm_val, zpow_right_inj₀ (pnorm_pos v) (one_lt_pnorm' v).ne', neg_inj]

@[simp] theorem val_mul : val (x * y) = val x + val y := by
  rw [val_eq_iff, Units.val_mul, norm_mul, norm_val, norm_val, neg_add, zpow_add₀ (pnorm_pos v).ne']

@[simp] theorem val_one : val (1 : (Loc v)ˣ) = 0 := by simp [val_eq_iff]

@[simp] theorem val_inv : val x⁻¹ = -val x := eq_neg_of_add_eq_zero_left (by rw [← val_mul]; simp)

@[simp] theorem val_prod (t : Fin n → (Loc v)ˣ) : val (∏ i, t i) = ∑ i, val (t i) := by
  induction n <;> simp [Fin.prod_univ_succ, Fin.sum_univ_succ, *]

theorem norm_le_iff : ‖x.1‖ ≤ ‖y.1‖ ↔ val y ≤ val x := by rw [norm_val, norm_val, zpow_le_zpow_iff_right₀ (one_lt_pnorm' v), neg_le_neg_iff]

theorem norm_lt_iff : ‖x.1‖ < ‖y.1‖ ↔ val y < val x := lt_iff_lt_of_le_iff_le norm_le_iff

theorem norm_le_one_iff : ‖x.1‖ ≤ 1 ↔ 0 ≤ val x := by simpa using norm_le_iff (x := x) (y := 1)

theorem norm_lt_one_iff : ‖x.1‖ < 1 ↔ 0 < val x := by simpa using norm_lt_iff (x := x) (y := 1)

theorem exists_val (v : Place E) (d : ℤ) : ∃ x : (Loc v)ˣ, val x = d :=
  ⟨.mk0 (algebraMap E (Loc v) (uniformiser v)) (norm_pos_iff.1 (norm_uniformiser v ▸ inv_pos.2 (pnorm_pos v))) ^ d, by
    rw [val_eq_iff, Units.val_zpow_eq_zpow_val, norm_zpow, Units.val_mk0, norm_uniformiser, _root_.inv_zpow']⟩

def Pair (ψ : AddChar (Loc v) ℂ) : ∀ {n}, ((Fin n → (Loc v)ˣ) → ℂ) → ((Fin n → (Loc v)ˣ) → ℂ) → Prop
  | 0, ω, ω' => ω = ω'
  | n + 1, ω, ω' => ∃ g : (Loc v)ˣ → (Fin n → (Loc v)ˣ) → ℂ, (∀ p, Pair ψ (fun t => ω (Fin.cons p t)) (g p)) ∧
      ∀ b, ∃ f, Step f ∧ (∀ a : (Loc v)ˣ, f a.1 = ω' (Fin.cons a b)) ∧ ∀ p : (Loc v)ˣ, hat ψ f p = g p b * ψ (-head fun i => (p * b i)⁻¹.1)

variable {ω ω' η η' : (Fin n → (Loc v)ˣ) → ℂ}

def From (l : Fin n → ℤ) (ω : (Fin n → (Loc v)ˣ) → ℂ) : Prop := ∀ t, toLex (val ∘ t) < toLex l → ω t = 0

theorem from_cons {k : ℤ} {l : Fin n → ℤ} {ω : (Fin (n + 1) → (Loc v)ˣ) → ℂ} :
    From (Fin.cons k l) ω ↔ (∀ p t, val p < k → ω (Fin.cons p t) = 0) ∧ ∀ p, val p = k → From l fun t => ω (Fin.cons p t) := by
  have (p : (Loc v)ˣ) (t : Fin n → (Loc v)ˣ) : toLex (val ∘ Fin.cons p t) < toLex (Fin.cons k l : Fin (n + 1) → ℤ) ↔
      val p < k ∨ val p = k ∧ toLex (val ∘ t) < toLex l := by
    rw [Fin.comp_cons]; exact Fin.pi_lex_lt_cons_cons (α := fun _ => ℤ) _
  simp only [From, Fin.forall_fin_succ_pi, this]
  grind

def part (l : Fin n → ℤ) (k : ℕ) : ℤ := ∑ i with i.1 < k, l i

theorem exists_least (pos : ∀ t, ω t ≠ 0 → ∀ k ≤ n, 0 ≤ part (val ∘ t) k) (ne : ∃ t, ω t ≠ 0) : ∃ t, ω t ≠ 0 ∧ From (val ∘ t) ω := by
  obtain ⟨t, ne, least⟩ := (InvImage.wf (fun t : Fin n → (Loc v)ˣ => toLex fun i : Fin n => (part (val ∘ t) (i + 1)).toNat) wellFounded_lt).has_min _ ne
  refine ⟨t, ne, fun p ⟨i, e, l⟩ => by_contra fun k => least p k ⟨i, fun j m => ?_, ?_⟩⟩
  · exact congrArg Int.toNat (Finset.sum_congr rfl fun a b => e a (lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_filter.1 b).2) m))
  have : part (val ∘ p) (i + 1) < part (val ∘ t) (i + 1) := Finset.sum_lt_sum
    (fun j m => (eq_or_ne i j).elim (· ▸ l.le) fun _ => (e j (by grind)).le) ⟨i, by simp, l⟩
  exact (Int.toNat_lt_toNat ((pos p k _ i.2).trans_lt this)).2 this

theorem monotone_cons {k : ℤ} {l : Fin n → ℤ} : Monotone (Fin.cons k l : Fin (n + 1) → ℤ) ↔ (∀ i, k ≤ l i) ∧ Monotone l := by
  simp [Monotone, Fin.forall_fin_succ]

variable (s : SelfDual ψ)
include s

theorem Pair.sub (h : Pair ψ ω ω') (k : Pair ψ η η') : Pair ψ (ω - η) (ω' - η') := by
  induction n with
  | zero => exact congrArg₂ _ h k
  | succ n ih =>
    obtain ⟨⟨g, h, e⟩, g', h', e'⟩ := And.intro h k
    refine ⟨g - g', fun p => ih (h p) (h' p), fun b => ?_⟩
    obtain ⟨⟨f, a, p, q⟩, f', a', p', q'⟩ := And.intro (e b) (e' b)
    refine ⟨f - f', (steps _).sub_mem a a', by simp [p, p'], fun x => ?_⟩
    simp only [Pi.sub_apply, sub_mul, ← q, ← q', hat]
    exact integral_sub (a.mul (constant_char s)).integrable (a'.mul (constant_char s)).integrable

theorem Pair.eq_zero (h : Pair ψ ω ω') (z : ∀ t, ω t = 0) (b) : ω' b = 0 := by
  induction n with
  | zero => exact (show ω = ω' from h) ▸ z b
  | succ n ih =>
    obtain ⟨g, h, e⟩ := h
    obtain ⟨f, a, p, q⟩ := e (Fin.tail b)
    rw [← Fin.cons_self_tail b, ← p, a.eq_zero_of_hat s fun x ne => (q (.mk0 x ne)).trans (by rw [ih (h _) fun _ => z _, zero_mul])]; rfl

theorem val_le_of_periods {p r : (Loc v)ˣ} {z : (Loc v)ˣ → ℂ} (ne : z p ≠ 0) (h : ∀ β, 0 ≤ val r + val β → ∃ f : Loc v → ℂ,
    (∀ a, f a ≠ 0 → ‖(p * r * β).1 * a‖ ≤ 1) ∧ ∀ x, val x = val p → hat ψ f x = z x * ψ (-(x * β)⁻¹.1)) : val p ≤ val r := by
  by_contra! lt
  rw [← norm_lt_iff] at lt
  have e : ‖p.1 + r‖ = ‖r.1‖ := Quadratic.norm_eq_of_near (by simpa)
  have n : p.1 + r ≠ 0 := norm_ne_zero_iff.1 (by simp [e])
  have key (x : Loc v) (a : 1 ≤ ‖x‖) (b : ‖x * p / r‖ ≤ 1) : z (p * r / .mk0 _ n) = z p * ψ x := by
    lift x to (Loc v)ˣ using (norm_pos_iff.1 (one_pos.trans_le a)).isUnit
    obtain ⟨f, l, k⟩ := h (x * r)⁻¹ (by simpa using norm_lt_one_iff.not.1 a.not_gt)
    have := hat_period s (f := f) (p := p) (y := -(p * p) / (p + r)) fun y m =>
      le_trans (by simp [e]; field_simp; rfl) (Quadratic.norm_mul_le_of b (l y m))
    rw [show p.1 + -(p * p) / (p + r) = (p * r / .mk0 _ n).1 by simp; field_simp; ring, k p rfl, k _ (by simp [val_eq_iff (d := val p), ← norm_val, -_root_.zpow_neg, e]),
      show -(p * (x * r)⁻¹)⁻¹.1 = x + -(p * r / .mk0 _ n * (x * r)⁻¹)⁻¹.1 by simp; field_simp; ring, ψ.map_add_eq_mul, ← mul_assoc (z p)] at this
    exact mul_right_cancel₀ (ψ.val_isUnit _).ne_zero this
  refine lt.not_ge ((div_le_one p.norm_pos).1 (norm_div r.1 p ▸ (s _).1 fun u l => (le_total ‖u * (r.1 / p)‖ 1).elim s.eq_one fun a => ?_))
  exact (mul_left_cancel₀ ne ((key _ a (by simpa [mul_assoc])).symm.trans (key 1 (by simp) (by simpa [div_le_one] using lt.le)))).trans (s.eq_one (by simp))

theorem Pair.shell (h : Pair ψ ω ω') (lo : ∀ t, ω t ≠ 0 → d ≤ ∑ i, val (t i)) (hi : ∀ b, ω' b ≠ 0 → -d ≤ ∑ i, val (b i)) (t) (least : From (val ∘ t) ω) :
    (ω t ≠ 0 → Monotone (val ∘ t) ∧ ∑ i, val (t i) = d) ∧ (Monotone (val ∘ t) → ∑ i, val (t i) = d → ∀ b,
      (∀ i, 0 ≤ val (t i) + val (b i)) → (∀ i, i.1 ≠ 0 → val (b i) = -val (t i)) → ω' b = (pnorm v : ℂ) ^ (-d) * ω t) := by
  induction n generalizing d with
  | zero =>
    obtain rfl : ω = ω' := h
    exact ⟨fun ne => ⟨Subsingleton.monotone _, le_antisymm (by simpa using hi t ne) (lo t ne)⟩, by rintro - rfl b; simp [Subsingleton.elim b t]⟩
  | succ n ih =>
  obtain ⟨g, h, e⟩ := h
  choose f step val' tr using e
  induction t using Fin.consCases with | cons p t
  rw [Fin.comp_cons, from_cons] at least
  have q : (pnorm v : ℂ) ≠ 0 := mod_cast (pnorm_pos v).ne'
  have z (b x) (l : ‖p.1‖ < ‖x‖) : hat ψ (f b) x = 0 := by
    lift x to (Loc v)ˣ using (norm_pos_iff.1 (p.norm_pos.trans l)).isUnit
    rw [tr, (h x).eq_zero s fun _ => least.1 _ _ (norm_lt_iff.1 l), zero_mul]
  have supp (b) (x : (Loc v)ˣ) (a) (ne : f b a ≠ 0) : (d + ∑ i, val (b i) ≤ val x → ‖x * a‖ ≤ 1) ∧ (d + ∑ i, val (b i) < val x → ‖x * a‖ < 1) := by
    obtain rfl | ⟨a, rfl⟩ := GroupWithZero.eq_zero_or_unit a
    · simp
    have := hi _ (val' b a ▸ ne)
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at this
    rw [← Units.val_mul, norm_le_one_iff, norm_lt_one_iff, val_mul]; omega
  replace ih (x) (e : val x = val p) := ih (d := d - val p) (h x) (fun t ne => by simpa [Fin.sum_univ_succ, e, add_comm] using lo _ ne)
    (fun b ne => by_contra fun k => ne (by
      simpa [(step b).eq_zero s p.ne_zero (z b) fun a m => (supp b p a m).2 (by omega), hat, (ψ.val_isUnit _).ne_zero] using tr b x)) t (least.2 x e)
  simp only [Fin.comp_cons, monotone_cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  refine ⟨fun ne => ?_, fun mono sum b l e => ?_⟩
  · obtain ⟨mono, sum⟩ := (ih p rfl).1 ne
    refine ⟨⟨fun i => ?_, mono⟩, by omega⟩
    obtain _ | n := n
    · exact i.elim0
    refine (val_le_of_periods s (z := fun x => pnorm v ^ (-(d - val p)) * ω (Fin.cons x t)) (mul_ne_zero (zpow_ne_zero _ q) ne)
      fun β l => ⟨f (Fin.cons β fun i => (t i.succ)⁻¹), fun a m => (supp _ _ a m).1 ?_, fun x e => ?_⟩).trans (mono i.zero_le)
    · simp [Fin.sum_univ_succ] at sum ⊢; omega
    · rw [tr, (ih x e).2 mono sum _ (by simpa [Fin.forall_fin_succ]) (by simp [Fin.forall_fin_succ])]; rfl
  induction b using Fin.consCases with | cons a b
  replace e (i) : val (b i) = -val (t i) := e i.succ (by simp)
  rw [← val', (step b).sharp s p.ne_zero (z b) (fun a m => (supp b p a m).1 (by simp [e]; omega)) (norm_le_one_iff (x := p * a).2 (by simpa using l 0)),
    tr, (ih p rfl).2 mono.2 (by omega) b (by simp [e]) fun i _ => e i, s.eq_one, norm_val]
  · simp [zpow_sub₀ q]; field_simp
  obtain _ | n := n
  · simp [head]
  rw [norm_neg, head, norm_le_one_iff]; simpa [e] using mono.1 0

theorem Pair.vanish (h : Pair ψ ω ω') (lo : ∀ t, ω t ≠ 0 → d ≤ ∑ i, val (t i)) (hi : ∀ b, ω' b ≠ 0 → -d ≤ ∑ i, val (b i))
    (pos : ∀ t, ω t ≠ 0 → ∀ k ≤ n, 0 ≤ part (val ∘ t) k) (z : ∀ l : Fin n → ℤ, Monotone l → 0 ≤ l → ∑ i, l i = d → ∃ t, val ∘ t = l ∧ ω t = 0) (t) :
    ω t = 0 := by
  by_contra ne
  obtain ⟨t, ne, least⟩ := exists_least pos ⟨t, ne⟩
  obtain ⟨mono, sum⟩ := (h.shell s lo hi t least).1 ne
  obtain ⟨p, e, z⟩ := z _ mono (fun i => by
    obtain _ | n := n
    exacts [i.elim0, le_trans (by simpa [part, Finset.sum_filter] using pos t ne 1) (mono i.zero_le)]) sum
  have k (p) (e : val ∘ p = val ∘ t) := (h.shell s lo hi p (e ▸ least)).2 (e ▸ mono) ((congrArg _ e).trans sum) t⁻¹
    (fun i => by simpa using (congrFun e i).ge) fun i _ => by simpa using (congrFun e i).symm
  exact ne ((mul_left_cancel₀ (zpow_ne_zero _ (mod_cast (pnorm_pos v).ne')) ((k t rfl).symm.trans (k p e))).trans z)

end RamanujanBound.Change.Lemma
