import Gln.GaussianModel.RankTwo.Planes.PascalLattice.PolynomialBases
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Inverse

noncomputable section
namespace RankTwoForms.Planes.Pascal
open PowerSeries Finset
open GaussianFoundations.Motives (Qbar)

variable {α β : Qbar} {S W d r : ℝ} {m : ℕ × ℕ}

def weight (S W : ℝ) (m : ℕ × ℕ) : ℝ := m.1 / S + m.2 / W

def lighter (α : Qbar) (S W d : ℝ) : Submodule Qbar (Pt → Qbar) := .span Qbar (monom α '' {m | weight S W m < d})

theorem mem_triangle_iff_weight (hS : 0 < S) (hW : 0 < W) : m ∈ triangle S W ↔ weight S W m ≤ 1 := mem_triangle hS hW

theorem weight_strictMono (hS : 0 < S) (hW : 0 < W) : StrictMono (weight S W) := fun m n h => by
  rcases Prod.lt_iff.1 h with ⟨a, b⟩ | ⟨a, b⟩
  exacts [add_lt_add_of_lt_of_le (by gcongr) (by gcongr), add_lt_add_of_le_of_lt (by gcongr) (by gcongr)]

theorem monom_mem_lighter (h : weight S W m < d) : monom α m ∈ lighter α S W d := Submodule.subset_span ⟨m, h, rfl⟩

theorem lighter_mono : Monotone (lighter α S W) := fun _ _ h => Submodule.span_mono (Set.image_mono fun _ k => lt_of_lt_of_le k h)

def Leads (α : Qbar) (S W : ℝ) (m : ℕ × ℕ) (c : Qbar) (f : Pt → Qbar) : Prop := f - c • monom α m ∈ lighter α S W (weight S W m)

theorem Leads.mem_lighter {c f} (h : Leads α S W m c f) (hm : weight S W m < d) : f ∈ lighter α S W d :=
  (Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ (monom_mem_lighter hm))).1 (lighter_mono hm.le h)

theorem Leads.mem_polys {c f} (h : Leads α S W m c f) (hS : 0 < S) (hW : 0 < W) (hm : m ∈ triangle S W) : f ∈ polys α S W := by
  rw [polys_def]
  refine (Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_image_of_mem (monom α) hm)))).1
    (Submodule.span_mono (Set.image_mono fun n hn => ?_) h)
  exact (mem_triangle_iff_weight hS hW).2 ((le_of_lt hn).trans ((mem_triangle_iff_weight hS hW).1 hm))

theorem polys_le_of_leads (hS : 0 < S) (hW : 0 < W) {V : Submodule Qbar (Pt → Qbar)}
    (h : ∀ m ∈ triangle S W, ∃ c ≠ 0, ∃ f ∈ V, Leads α S W m c f) : polys α S W ≤ V := by
  classical
  refine Submodule.span_le.2 (Set.image_subset_iff.2 fun n hn => by_contra fun hV => ?_)
  obtain ⟨m, hm, least⟩ := exists_min_image {m ∈ triangle S W | monom α m ∉ V} (weight S W) ⟨n, mem_filter.2 ⟨hn, hV⟩⟩
  simp only [mem_filter, mem_triangle_iff_weight hS hW] at hm least h
  obtain ⟨c, hc, f, hf, h⟩ := h m hm.1
  refine hm.2 ((V.smul_mem_iff hc).1 ((V.sub_mem_iff_right hf).1 (Submodule.span_le.2 ?_ h)))
  exact Set.image_subset_iff.2 fun k hk => by_contra fun hV => (least k ⟨(le_of_lt hk).trans hm.1, hV⟩).not_gt hk

theorem leads_eval (hS : 0 < S) (hW : 0 < W) {p q : Polynomial Qbar} (hp : p.natDegree ≤ m.1) (hq : q.natDegree ≤ m.2) :
    Leads α S W m (p.coeff m.1 * q.coeff m.2) fun t => p.eval (intEmb (t 0) - α * intEmb (t 1)) * q.eval (intEmb (t 1)) := by
  have : (fun t : Pt => p.eval (intEmb (t 0) - α * intEmb (t 1)) * q.eval (intEmb (t 1))) =
      ∑ n ∈ range (m.1 + 1) ×ˢ range (m.2 + 1), (p.coeff n.1 * q.coeff n.2) • monom α n := by
    ext t
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq), sum_mul_sum,
      Finset.sum_apply, sum_product]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm ..
  rw [Leads, this, ← sum_erase_add _ _ (a := m) (by simp), add_sub_cancel_right]
  refine sum_mem fun n hn => Submodule.smul_mem _ _ (monom_mem_lighter (weight_strictMono hS hW ?_))
  simp only [mem_erase, mem_product, mem_range_succ_iff] at hn
  exact lt_of_le_of_ne hn.2 hn.1

theorem exists_eval_eq_choose (k : ℕ) : ∃ p : Polynomial Qbar, p.natDegree ≤ k ∧ p.coeff k = (k.factorial : Qbar)⁻¹ ∧ ∀ x, p.eval x = Ring.choose x k := by
  refine ⟨(k.factorial : Qbar)⁻¹ • descPochhammer Qbar k, (Polynomial.natDegree_smul_le ..).trans (descPochhammer_natDegree ..).le, ?_, fun x => ?_⟩
  · have := (monic_descPochhammer Qbar k).coeff_natDegree
    rw [descPochhammer_natDegree] at this
    simp [this]
  · rw [Ring.choose_eq_smul, Polynomial.eval_smul, ← Polynomial.aeval_eq_smeval, ← Polynomial.eval_map_algebraMap, descPochhammer_map]

theorem pow_dvd_zpow_sub {A : Type*} [CommRing A] (u : Aˣ) (n : ℤ) (M : ℕ) :
    ((u : A) - 1) ^ M ∣ ↑(u ^ n) - ∑ k ∈ range M, Ring.choose n k • ((u : A) - 1) ^ k := by
  cases M with
  | zero => simp
  | succ M =>
  have pascal (n : ℤ) : ∑ k ∈ range (M + 1), Ring.choose (n + 1) k • ((u : A) - 1) ^ k =
      (∑ k ∈ range (M + 1), Ring.choose n k • ((u : A) - 1) ^ k) * u - ((u : A) - 1) ^ (M + 1) * (Ring.choose n M : ℤ) := by
    induction M with
    | zero => simp
    | succ M ih => rw [sum_range_succ, ih, sum_range_succ _ (M + 1), Ring.choose_succ_succ]; simp only [zsmul_eq_mul, Int.cast_add]; ring
  have step (n : ℤ) : ((u : A) - 1) ^ (M + 1) ∣ ↑(u ^ (n + 1)) - ∑ k ∈ range (M + 1), Ring.choose (n + 1) k • ((u : A) - 1) ^ k ↔
      ((u : A) - 1) ^ (M + 1) ∣ ↑(u ^ n) - ∑ k ∈ range (M + 1), Ring.choose n k • ((u : A) - 1) ^ k := by
    rw [pascal, zpow_add_one, Units.val_mul, ← sub_add, ← sub_mul, dvd_add_left (dvd_mul_right ..), Units.dvd_mul_right]
  induction n with
  | zero => simp [sum_range_succ']
  | succ n ih => exact (step _).2 ih
  | pred n ih => exact (step _).1 (by rwa [sub_add_cancel])

variable {φ ψ : Qbar⟦X⟧ˣ}

theorem coeff_mul_zpow (h : constantCoeff φ.1 = 1) (g : Qbar⟦X⟧) (n : ℤ) {i M : ℕ} (hi : i < M) :
    coeff i (g * (φ ^ n).1) = ∑ k ∈ range M, ((Ring.choose n k : ℤ) : Qbar) * coeff i (g * (φ.1 - 1) ^ k) := by
  have := X_pow_dvd_iff.1 (((pow_dvd_pow_of_dvd (X_dvd_iff.2 (by simp [h])) M).trans (pow_dvd_zpow_sub φ n M)).mul_left g) i hi
  simp only [mul_sub, map_sub, sub_eq_zero, mul_sum, map_sum, mul_smul_comm, map_zsmul] at this
  simpa only [zsmul_eq_mul] using this

theorem intCast_choose (n : ℤ) (k : ℕ) : ((Ring.choose n k : ℤ) : Qbar) = Ring.choose (n : Qbar) k := Ring.map_choose (Int.castRingHom Qbar) n k

def onePlus (a : Qbar) : Qbar⟦X⟧ˣ := .mkOfMulEqOne (PowerSeries.binomialSeries Qbar a) (PowerSeries.binomialSeries Qbar (-a))
  (by rw [← binomialSeries_add, add_neg_cancel, binomialSeries_zero])

@[simp] theorem coeff_onePlus (a : Qbar) (k : ℕ) : coeff k (onePlus a).1 = Ring.choose a k := by simp [onePlus]

theorem onePlus_add (a b : Qbar) : onePlus (a + b) = onePlus a * onePlus b := Units.ext (binomialSeries_add a b)

theorem onePlus_mul_int (a : Qbar) (n : ℤ) : onePlus (a * n) = onePlus a ^ n := by
  rw [mul_comm, ← zsmul_eq_mul]
  exact map_zsmul (AddMonoidHom.mk' (fun a => Additive.ofMul (onePlus a)) onePlus_add) n a

@[simp] theorem constantCoeff_onePlus (a : Qbar) : constantCoeff (onePlus a).1 = 1 := by simp [onePlus]

theorem constantCoeff_inv_eq_one (h : constantCoeff φ.1 = 1) : constantCoeff φ⁻¹.1 = 1 := by
  simpa only [map_mul, h, one_mul, map_one] using congrArg constantCoeff φ.mul_inv

def upow (φ : Qbar⟦X⟧ˣ) (a : Qbar) : Qbar⟦X⟧ := .mk fun i => ∑ k ∈ range (i + 1), Ring.choose a k * coeff i ((φ.1 - 1) ^ k)

@[simp] theorem constantCoeff_upow_eq_one (φ a) : constantCoeff (upow φ a) = 1 := by simp [upow]

theorem coeff_mul_upow_eq_sum_choose (h : constantCoeff φ.1 = 1) (g : Qbar⟦X⟧) (a : Qbar) {i M : ℕ} (hi : i < M) :
    coeff i (g * upow φ a) = ∑ k ∈ range M, Ring.choose a k * coeff i (g * (φ.1 - 1) ^ k) := by
  simp only [coeff_mul, mul_sum, upow, coeff_mk, mul_left_comm (Ring.choose a _)]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => sum_subset (range_mono (by have := mem_antidiagonal.1 hx; omega)) fun k _ hk => ?_
  rw [X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (X_dvd_iff.2 (by simp [h])) k) x.2 (by simpa using hk), mul_zero, mul_zero]

theorem upow_intCast_eq_zpow (h : constantCoeff φ.1 = 1) (n : ℤ) : upow φ n = (φ ^ n).1 := by
  ext i; simpa [upow, intCast_choose] using (coeff_mul_zpow h 1 n i.lt_succ_self).symm

theorem upow_natCast_eq_pow (h : constantCoeff φ.1 = 1) (n : ℕ) : upow φ n = φ.1 ^ n := by simpa using upow_intCast_eq_zpow h n

theorem exists_map_evalRingHom_eq_upow (φ) : ∃ G : (Polynomial Qbar)⟦X⟧, ∀ a, G.map (Polynomial.evalRingHom a) = upow φ a := by
  choose p _ _ ev using exists_eval_eq_choose
  exact ⟨.mk fun i => ∑ k ∈ range (i + 1), p k * .C (coeff i ((φ.1 - 1) ^ k)), fun a => by ext; simp [upow, Polynomial.eval_finsetSum, ev]⟩

theorem eq_of_map_natCast {G H : (Polynomial Qbar)⟦X⟧}
    (h : ∀ n : ℕ, G.map (Polynomial.evalRingHom (n : Qbar)) = H.map (Polynomial.evalRingHom (n : Qbar))) : G = H :=
  PowerSeries.ext fun i => Polynomial.eq_of_infinite_eval_eq _ _
    (Set.infinite_of_injective_forall_mem Nat.cast_injective fun n => by simpa using congrArg (coeff i) (h n))

theorem mul_upow (h : constantCoeff φ.1 = 1) (k : constantCoeff ψ.1 = 1) (a : Qbar) : upow (φ * ψ) a = upow φ a * upow ψ a := by
  choose G e using exists_map_evalRingHom_eq_upow
  have : G (φ * ψ) = G φ * G ψ := eq_of_map_natCast fun n => by simp [e, upow_natCast_eq_pow, h, k, mul_pow]
  rw [← e, this, map_mul, e, e]

theorem upow_onePlus_eq_onePlus_mul (α a : Qbar) : upow (onePlus α) a = (onePlus (α * a)).1 := by
  choose p _ _ ev using exists_eval_eq_choose
  obtain ⟨G, e⟩ := exists_map_evalRingHom_eq_upow (onePlus α)
  have k (a) : (PowerSeries.mk fun i => (p i).comp (.C α * .X)).map (Polynomial.evalRingHom a) = (onePlus (α * a)).1 := by ext; simp [ev]
  rw [← e, ← k]
  refine congrArg _ (eq_of_map_natCast fun n => ?_)
  rw [e, k, ← Int.cast_natCast, onePlus_mul_int, upow_intCast_eq_zpow (constantCoeff_onePlus α)]

def cut (a : Qbar) (r : ℝ) : Qbar⟦X⟧ˣ :=
  IsUnit.unit (a := PowerSeries.mk fun k => if k ≤ ⌊r⌋₊ then Ring.choose a k else 0) (isUnit_iff_constantCoeff.2 (by simp))

theorem coeff_cut (a : Qbar) (r : ℝ) (k : ℕ) : coeff k (cut a r).1 = if k ≤ ⌊r⌋₊ then Ring.choose a k else 0 := by simp [cut]

@[simp] theorem constantCoeff_cut (a : Qbar) (r : ℝ) : constantCoeff (cut a r).1 = 1 := by simp [cut]

def Agrees (φ : Qbar⟦X⟧ˣ) (α : Qbar) (r : ℝ) : Prop := X ^ (⌊r⌋₊ + 1) ∣ (φ * onePlus α).1 - 1

theorem agrees_iff : Agrees φ α r ↔ ∀ k ≤ ⌊r⌋₊, coeff k φ.1 = Ring.choose (-α) k := by
  have : (onePlus α)⁻¹ = onePlus (-α) := by simpa using (onePlus_mul_int α (-1)).symm
  rw [Agrees, Units.val_mul, ← (onePlus α).inv_mul, ← sub_mul, Units.dvd_mul_right, this, X_pow_dvd_iff]
  simp only [Nat.lt_succ_iff, map_sub, sub_eq_zero, coeff_onePlus]

theorem agrees_inv_iff : Agrees φ⁻¹ α r ↔ ∀ k ≤ ⌊r⌋₊, coeff k φ.1 = Ring.choose α k := by
  rw [Agrees, Units.val_mul, ← φ.inv_mul, ← mul_sub, Units.dvd_mul_left, dvd_sub_comm, X_pow_dvd_iff]
  simp only [Nat.lt_succ_iff, map_sub, sub_eq_zero, coeff_onePlus]

theorem agrees_cut (α : Qbar) (r : ℝ) : Agrees (cut α r)⁻¹ α r := agrees_inv_iff.2 fun k hk => by simp [coeff_cut, hk]

def coeffF (φ : Qbar⟦X⟧ˣ) (i : ℕ) (t : Pt) : Qbar := coeff i ((onePlus (intEmb (t 0))).1 * upow φ (intEmb (t 1)))

def basisF (φ : Qbar⟦X⟧ˣ) (m : ℕ × ℕ) (t : Pt) : Qbar := coeffF φ m.1 t * Ring.choose (intEmb (t 1)) m.2

theorem Agrees.leads (h : Agrees φ α (S / W)) (hS : 0 < S) (hW : 0 < W) (m : ℕ × ℕ) :
    Leads α S W m ((m.1.factorial : Qbar)⁻¹ * (m.2.factorial : Qbar)⁻¹) (basisF φ m) := by
  choose p deg top ev using exists_eval_eq_choose
  have one : constantCoeff (φ * onePlus α).1 = 1 := by
    simpa only [map_sub, map_one, sub_eq_zero] using X_dvd_iff.1 ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans h)
  have : basisF φ m = ∑ k ∈ range m.1, ∑ a ∈ antidiagonal m.1, coeff a.2 (((φ * onePlus α).1 - 1) ^ (k + 1)) •
      (fun t : Pt => (p a.1).eval (intEmb (t 0) - α * intEmb (t 1)) * (p (k + 1) * p m.2).eval (intEmb (t 1))) +
      fun t => (p m.1).eval (intEmb (t 0) - α * intEmb (t 1)) * (p m.2).eval (intEmb (t 1)) := by
    ext t
    have : (onePlus (intEmb (t 0))).1 * upow φ (intEmb (t 1)) =
        (onePlus (intEmb (t 0) - α * intEmb (t 1))).1 * upow (φ * onePlus α) (intEmb (t 1)) := by
      rw [mul_comm φ, mul_upow (constantCoeff_onePlus α) (by simpa using one), upow_onePlus_eq_onePlus_mul, ← mul_assoc, ← Units.val_mul, ← onePlus_add, sub_add_cancel]
    rw [basisF, coeffF, this, coeff_mul_upow_eq_sum_choose one _ _ (Nat.lt_succ_self _), sum_range_succ', pow_zero, mul_one]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, ev, coeff_mul, coeff_onePlus,
      Ring.choose_zero_right, one_mul, add_mul, sum_mul, mul_sum, add_left_inj]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [Leads, this, add_sub_assoc, ← top, ← top]
  refine add_mem (sum_mem fun k _ => sum_mem fun a ha => ?_) (leads_eval hS hW (deg _) (deg _))
  obtain hk | hk := lt_or_ge a.2 ((⌊S / W⌋₊ + 1) * (k + 1))
  · rw [X_pow_dvd_iff.1 (pow_mul (X : Qbar⟦X⟧) .. ▸ pow_dvd_pow_of_dvd h (k + 1)) _ hk, zero_smul]
    exact zero_mem _
  refine Submodule.smul_mem _ _ ((leads_eval (m := (a.1, k + 1 + m.2)) hS hW (deg _) (Polynomial.natDegree_mul_le_of_le (deg _) (deg _))).mem_lighter ?_)
  have : (k + 1 : ℝ) / W < a.2 / S := (lt_div_iff₀ hS).2 <| calc
    _ = S / W * (k + 1) := by ring
    _ < (⌊S / W⌋₊ + 1) * (k + 1) := by gcongr; exact Nat.lt_floor_add_one _
    _ ≤ _ := mod_cast hk
  simp only [weight, ← mem_antidiagonal.1 ha, Nat.cast_add, Nat.cast_one, add_div] at this ⊢
  linarith

theorem Agrees.mem_polys (h : Agrees φ α (S / W)) (hS : 0 < S) (hW : 0 < W) (hm : m ∈ triangle S W) : basisF φ m ∈ polys α S W :=
  (h.leads hS hW m).mem_polys hS hW hm

theorem Agrees.polys_eq (h : Agrees φ α (S / W)) (hS : 0 < S) (hW : 0 < W) : polys α S W = .span Qbar (basisF φ '' triangle S W) :=
  (polys_le_of_leads hS hW fun m hm => ⟨_, by simp [Nat.factorial_ne_zero], _, Submodule.subset_span (Set.mem_image_of_mem _ hm), h.leads hS hW m⟩).antisymm
    (Submodule.span_le.2 (Set.image_subset_iff.2 fun _ => h.mem_polys hS hW))

variable {R : Subring Qbar}

def seriesIn (R : Subring Qbar) (β : Qbar) : Subring Qbar⟦X⟧ := (PowerSeries.map R.subtype).range.comap (rescale β)

theorem mem_seriesIn {f : Qbar⟦X⟧} : f ∈ seriesIn R β ↔ ∀ k, β ^ k * coeff k f ∈ R :=
  ⟨fun ⟨g, h⟩ k => by simp [← coeff_rescale, ← h], fun h => ⟨.mk fun k => ⟨_, h k⟩, by ext; simp⟩⟩

theorem zpow_mem_seriesIn (one : constantCoeff φ.1 = 1) (h : φ.1 ∈ seriesIn R β) (n : ℤ) : (φ ^ n).1 ∈ seriesIn R β := by
  refine mem_seriesIn.2 fun i => ?_
  rw [← one_mul (φ ^ n).1, coeff_mul_zpow one _ _ i.lt_succ_self, mul_sum]
  refine sum_mem fun k _ => ?_
  rw [one_mul, mul_left_comm]
  exact mul_mem (intCast_mem ..) (mem_seriesIn.1 (pow_mem (sub_mem h (one_mem _)) k) i)

theorem upow_mem_seriesIn_of_choose_mem (h : φ.1 ∈ seriesIn R β) {a : Qbar} (ha : ∀ k, Ring.choose a k ∈ R) : upow φ a ∈ seriesIn R β := by
  refine mem_seriesIn.2 fun i => ?_
  simp only [upow, coeff_mk, mul_sum, mul_left_comm (β ^ i)]
  exact sum_mem fun k _ => mul_mem (ha k) (mem_seriesIn.1 (pow_mem (sub_mem h (one_mem _)) k) i)

theorem onePlus_mem_seriesIn (hβ : β ∈ R) {a : Qbar} (ha : ∀ k, Ring.choose a k ∈ R) : (onePlus a).1 ∈ seriesIn R β :=
  mem_seriesIn.2 fun k => mul_mem (pow_mem hβ k) (coeff_onePlus a k ▸ ha k)

theorem cut_mem_seriesIn (h : ∀ k ≤ ⌊r⌋₊, β ^ k * Ring.choose α k ∈ R) : (cut α r).1 ∈ seriesIn R β :=
  mem_seriesIn.2 fun k => by rw [coeff_cut]; split_ifs with hk; exacts [h k hk, by simp]

theorem inv_cut_mem_seriesIn (h : ∀ k ≤ ⌊r⌋₊, β ^ k * Ring.choose α k ∈ R) : (cut α r)⁻¹.1 ∈ seriesIn R β :=
  zpow_neg_one (cut α r) ▸ zpow_mem_seriesIn (constantCoeff_cut ..) (cut_mem_seriesIn h) _

theorem basisF_cut_mem (hβ : β ∈ R) (h : ∀ k ≤ ⌊r⌋₊, β ^ k * Ring.choose α k ∈ R) (m : ℕ × ℕ) {t : Pt}
    (ht : ∀ j k, Ring.choose (intEmb (t j)) k ∈ R) : β ^ m.1 * basisF (cut α r)⁻¹ m t ∈ R := by
  rw [basisF, ← mul_assoc]
  exact mul_mem (mem_seriesIn.1 (mul_mem (onePlus_mem_seriesIn hβ (ht 0)) (upow_mem_seriesIn_of_choose_mem (inv_cut_mem_seriesIn h) (ht 1))) _) (ht 1 _)

end RankTwoForms.Planes.Pascal
