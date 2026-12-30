import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.AverageBounds
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.ResiduesAndInertia
section

open scoped Matrix Topology
open PadicHodge Matrix Filter PowerSeries

namespace PhiModuleTheory.T
noncomputable section

namespace SubringExpansionSeries

variable {B Λ : Type} [CommRing B] [CommRing Λ]

structure IsSectionWithPrincipalKernel (θ : B →+* Λ) (t : B) (ℓ : Λ → B) (F : Subring Λ) : Prop where
  ad : ∀ a ∈ F, ∀ b ∈ F, ℓ (a + b) = ℓ a + ℓ b
  ml : ∀ a ∈ F, ∀ b ∈ F, ℓ (a * b) = ℓ a * ℓ b
  on : ℓ 1 = 1
  th : ∀ a ∈ F, θ (ℓ a) = a
  ker : ∀ y, θ y = 0 ↔ t ∣ y
  nzd : ∀ y, t * y = 0 → y = 0

def HasTruncatedExpansionIn (t : B) (ℓ : Λ → B) (F : Subring Λ) : ℕ → B → Prop
  | 0, _ => True
  | κ + 1, y => ∃ a ∈ F, ∃ y', HasTruncatedExpansionIn t ℓ F κ y' ∧ y = ℓ a + t * y'

variable {θ : B →+* Λ} {t : B} {ℓ : Λ → B} {F : Subring Λ}

theorem l_zero (L : IsSectionWithPrincipalKernel θ t ℓ F) : ℓ 0 = 0 := by
  have := L.ad 0 F.zero_mem 0 F.zero_mem
  simpa using this

theorem l_neg (L : IsSectionWithPrincipalKernel θ t ℓ F) {a : Λ} (ha : a ∈ F) : ℓ (-a) = -ℓ a := by
  have := L.ad a ha (-a) (F.neg_mem ha)
  rw [add_neg_cancel, l_zero L] at this
  linear_combination -this

theorem l_pow (L : IsSectionWithPrincipalKernel θ t ℓ F) {a : Λ} (ha : a ∈ F) (k : ℕ) : ℓ (a ^ k) = ℓ a ^ k := by
  induction k with
  | zero => simpa using L.on
  | succ k ih => rw [pow_succ, pow_succ, L.ml _ (F.pow_mem ha k) _ ha, ih]

theorem th_t (L : IsSectionWithPrincipalKernel θ t ℓ F) : θ t = 0 := (L.ker t).2 dvd_rfl

theorem eq_zero_of_t_pow_mul_eq_zero (L : IsSectionWithPrincipalKernel θ t ℓ F) (κ : ℕ) {y : B} (h : t ^ κ * y = 0) : y = 0 := by
  induction κ with
  | zero => simpa using h
  | succ κ ih => exact ih (L.nzd _ (by rw [← h]; ring))

theorem pow_dvd_of_pow_add_dvd_pow_mul₂ (L : IsSectionWithPrincipalKernel θ t ℓ F) (κ s : ℕ) {y : B} (h : t ^ (κ + s) ∣ t ^ κ * y) : t ^ s ∣ y := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, by
    have : t ^ κ * (y - t ^ s * c) = 0 := by rw [mul_sub, hc]; ring
    exact sub_eq_zero.1 (eq_zero_of_t_pow_mul_eq_zero L κ this)⟩

theorem hasTruncatedExpansionIn_zero (L : IsSectionWithPrincipalKernel θ t ℓ F) (κ : ℕ) : HasTruncatedExpansionIn t ℓ F κ 0 := by
  induction κ with
  | zero => trivial
  | succ κ ih => exact ⟨0, F.zero_mem, 0, ih, by simp [l_zero L]⟩

theorem hasTruncatedExpansionIn_ell (L : IsSectionWithPrincipalKernel θ t ℓ F) (κ : ℕ) {a : Λ} (ha : a ∈ F) : HasTruncatedExpansionIn t ℓ F κ (ℓ a) := by
  cases κ with
  | zero => trivial
  | succ κ => exact ⟨a, ha, 0, hasTruncatedExpansionIn_zero L κ, by simp⟩

theorem hasTruncatedExpansionIn_one (L : IsSectionWithPrincipalKernel θ t ℓ F) (κ : ℕ) : HasTruncatedExpansionIn t ℓ F κ 1 := by
  have := hasTruncatedExpansionIn_ell L κ F.one_mem
  rwa [L.on] at this

theorem hasTruncatedExpansionIn_self (L : IsSectionWithPrincipalKernel θ t ℓ F) (κ : ℕ) : HasTruncatedExpansionIn t ℓ F κ t := by
  cases κ with
  | zero => trivial
  | succ κ => exact ⟨0, F.zero_mem, 1, hasTruncatedExpansionIn_one L κ, by simp [l_zero L]⟩

theorem hasTruncatedExpansionIn_of_succ (L : IsSectionWithPrincipalKernel θ t ℓ F) (κ : ℕ) : ∀ y, HasTruncatedExpansionIn t ℓ F (κ + 1) y → HasTruncatedExpansionIn t ℓ F κ y := by
  induction κ with
  | zero => intro _ _; trivial
  | succ κ ih =>
    rintro y ⟨a, ha, y', hy', e⟩
    exact ⟨a, ha, y', ih _ hy', e⟩

theorem hasTruncatedExpansionIn_add (L : IsSectionWithPrincipalKernel θ t ℓ F) (κ : ℕ) : ∀ y z, HasTruncatedExpansionIn t ℓ F κ y → HasTruncatedExpansionIn t ℓ F κ z → HasTruncatedExpansionIn t ℓ F κ (y + z) := by
  induction κ with
  | zero => intro _ _ _ _; trivial
  | succ κ ih =>
    rintro y z ⟨a, ha, y', hy', rfl⟩ ⟨b, hb, z', hz', rfl⟩
    exact ⟨a + b, F.add_mem ha hb, y' + z', ih _ _ hy' hz', by rw [L.ad a ha b hb]; ring⟩

theorem hasTruncatedExpansionIn_neg (L : IsSectionWithPrincipalKernel θ t ℓ F) (κ : ℕ) : ∀ y, HasTruncatedExpansionIn t ℓ F κ y → HasTruncatedExpansionIn t ℓ F κ (-y) := by
  induction κ with
  | zero => intro _ _; trivial
  | succ κ ih =>
    rintro y ⟨a, ha, y', hy', rfl⟩
    exact ⟨-a, F.neg_mem ha, -y', ih _ hy', by rw [l_neg L ha]; ring⟩

theorem hasTruncatedExpansionIn_sub (L : IsSectionWithPrincipalKernel θ t ℓ F) (κ : ℕ) {y z : B} (hy : HasTruncatedExpansionIn t ℓ F κ y) (hz : HasTruncatedExpansionIn t ℓ F κ z) :
    HasTruncatedExpansionIn t ℓ F κ (y - z) := by
  rw [sub_eq_add_neg]; exact hasTruncatedExpansionIn_add L κ _ _ hy (hasTruncatedExpansionIn_neg L κ _ hz)

theorem hasTruncatedExpansionIn_mul (L : IsSectionWithPrincipalKernel θ t ℓ F) (κ : ℕ) : ∀ y z, HasTruncatedExpansionIn t ℓ F κ y → HasTruncatedExpansionIn t ℓ F κ z → HasTruncatedExpansionIn t ℓ F κ (y * z) := by
  induction κ with
  | zero => intro _ _ _ _; trivial
  | succ κ ih =>
    rintro y z ⟨a, ha, y', hy', rfl⟩ ⟨b, hb, z', hz', rfl⟩
    refine ⟨a * b, F.mul_mem ha hb, ℓ a * z' + ℓ b * y' + t * (y' * z'),
      hasTruncatedExpansionIn_add L κ _ _ (hasTruncatedExpansionIn_add L κ _ _ (ih _ _ (hasTruncatedExpansionIn_ell L κ ha) hz') (ih _ _ (hasTruncatedExpansionIn_ell L κ hb) hy'))
        (ih _ _ (hasTruncatedExpansionIn_self L κ) (ih _ _ hy' hz')), by rw [L.ml a ha b hb]; ring⟩

theorem hasTruncatedExpansionIn_sum (L : IsSectionWithPrincipalKernel θ t ℓ F) (κ : ℕ) {ι : Type} (s : Finset ι) (f : ι → B)
    (h : ∀ i ∈ s, HasTruncatedExpansionIn t ℓ F κ (f i)) : HasTruncatedExpansionIn t ℓ F κ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasTruncatedExpansionIn_zero L κ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasTruncatedExpansionIn_add L κ _ _ (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Dk_pow_mul (L : IsSectionWithPrincipalKernel θ t ℓ F) (κ : ℕ) : ∀ q, HasTruncatedExpansionIn t ℓ F κ (t ^ κ * q) := by
  induction κ with
  | zero => intro _; trivial
  | succ κ ih => exact fun q => ⟨0, F.zero_mem, t ^ κ * q, ih q, by rw [l_zero L]; ring⟩

theorem theta_mem_of_hasTruncatedExpansionIn_pow_mul (L : IsSectionWithPrincipalKernel θ t ℓ F) (κ : ℕ) : ∀ N, HasTruncatedExpansionIn t ℓ F (κ + 1) (t ^ κ * N) → θ N ∈ F := by
  induction κ with
  | zero =>
    rintro N ⟨a, ha, y', -, e⟩
    have : θ N = a := by
      rw [pow_zero, one_mul] at e
      rw [e, map_add, map_mul, th_t L, L.th a ha]; ring
    rwa [this]
  | succ κ ih =>
    rintro N ⟨a, ha, y', hy', e⟩
    have h0 : a = 0 := by
      have := congrArg θ e
      rw [map_add, map_mul, map_mul, map_pow, th_t L, L.th a ha] at this
      simpa using this.symm
    subst h0
    rw [l_zero L, zero_add] at e
    have : y' = t ^ κ * N := by
      have : t * (t ^ κ * N - y') = 0 := by rw [mul_sub, ← e]; ring
      exact (sub_eq_zero.1 (L.nzd _ this)).symm
    exact ih N (this ▸ hy')

theorem exists_eq_add_pow_mul_of_hasTruncatedExpansionIn (L : IsSectionWithPrincipalKernel θ t ℓ F) (κ : ℕ) : ∀ y, HasTruncatedExpansionIn t ℓ F κ y →
    ∃ E Q, (∀ s, HasTruncatedExpansionIn t ℓ F s E) ∧ y = E + t ^ κ * Q := by
  induction κ with
  | zero => exact fun y _ => ⟨0, y, hasTruncatedExpansionIn_zero L, by simp⟩
  | succ κ ih =>
    rintro y ⟨a, ha, y', hy', rfl⟩
    obtain ⟨E, Q, hE, rfl⟩ := ih y' hy'
    exact ⟨ℓ a + t * E, Q, fun s => hasTruncatedExpansionIn_add L s _ _ (hasTruncatedExpansionIn_ell L s ha) (hasTruncatedExpansionIn_mul L s _ _ (hasTruncatedExpansionIn_self L s) (hE s)),
      by ring⟩

def sh (θ : B →+* Λ) (t : B) (ℓ : Λ → B) (y : B) : B :=
  open Classical in if h : ∃ y', y = ℓ (θ y) + t * y' then h.choose else 0

theorem sh_spec (L : IsSectionWithPrincipalKernel θ t ℓ F) {κ : ℕ} {y : B} (h : HasTruncatedExpansionIn t ℓ F (κ + 1) y) :
    θ y ∈ F ∧ HasTruncatedExpansionIn t ℓ F κ (sh θ t ℓ y) ∧ y = ℓ (θ y) + t * sh θ t ℓ y := by
  obtain ⟨a, ha, y', hy', e⟩ := h
  have h1 : θ y = a := by rw [e, map_add, map_mul, th_t L, L.th a ha]; ring
  have h2 : ∃ y', y = ℓ (θ y) + t * y' := ⟨y', by rw [h1]; exact e⟩
  have h3 : sh θ t ℓ y = h2.choose := dif_pos h2
  have h4 := h2.choose_spec
  rw [← h3] at h4
  have h5 : sh θ t ℓ y = y' := by
    have : t * (sh θ t ℓ y - y') = 0 := by
      rw [mul_sub]; rw [h1] at h4
      linear_combination e - h4
    exact sub_eq_zero.1 (L.nzd _ this)
  exact ⟨h1 ▸ ha, h5 ▸ hy', h4⟩

def ser (θ : B →+* Λ) (t : B) (ℓ : Λ → B) (y : B) : Λ⟦X⟧ :=
  PowerSeries.mk fun k => θ ((sh θ t ℓ)^[k] y)

def Fco (F : Subring Λ) (f : Λ⟦X⟧) : Prop := ∀ k, coeff k f ∈ F

def Sk (t : B) (ℓ : Λ → B) (κ : ℕ) (f : Λ⟦X⟧) : B := ∑ k ∈ Finset.range κ, ℓ (coeff k f) * t ^ k

theorem hasTruncatedExpansionIn_shift (L : IsSectionWithPrincipalKernel θ t ℓ F) {y : B} (h : ∀ κ, HasTruncatedExpansionIn t ℓ F κ y) (κ : ℕ) :
    HasTruncatedExpansionIn t ℓ F κ (sh θ t ℓ y) := (sh_spec L (h (κ + 1))).2.1

theorem coeff_expansionSeries_mem (L : IsSectionWithPrincipalKernel θ t ℓ F) (k : ℕ) : ∀ y, (∀ κ, HasTruncatedExpansionIn t ℓ F κ y) → coeff k (ser θ t ℓ y) ∈ F := by
  induction k with
  | zero => intro y h; simpa [ser] using (sh_spec L (h 1)).1
  | succ k ih =>
    intro y h
    have := ih _ (hasTruncatedExpansionIn_shift L h)
    simpa [ser, Function.iterate_succ] using this

theorem coeff_ser_succ (k : ℕ) (y : B) :
    coeff (k + 1) (ser θ t ℓ y) = coeff k (ser θ t ℓ (sh θ t ℓ y)) := by
  simp [ser, Function.iterate_succ]

theorem ser_exp (L : IsSectionWithPrincipalKernel θ t ℓ F) (κ : ℕ) : ∀ y, (∀ κ, HasTruncatedExpansionIn t ℓ F κ y) →
    t ^ κ ∣ y - Sk t ℓ κ (ser θ t ℓ y) := by
  induction κ with
  | zero => intro _ _; simp
  | succ κ ih =>
    intro y h
    obtain ⟨c, hc⟩ := ih _ (hasTruncatedExpansionIn_shift L h)
    refine ⟨c, ?_⟩
    have e := (sh_spec L (h 1)).2.2
    have e0 : coeff 0 (ser θ t ℓ y) = θ y := by simp [ser]
    rw [Sk, Finset.sum_range_succ']
    simp only [coeff_ser_succ, pow_zero, mul_one, e0]
    rw [Sk] at hc
    have e2 : ∑ k ∈ Finset.range κ, ℓ (coeff k (ser θ t ℓ (sh θ t ℓ y))) * t ^ (k + 1) =
        t * ∑ k ∈ Finset.range κ, ℓ (coeff k (ser θ t ℓ (sh θ t ℓ y))) * t ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e2]
    linear_combination e + t * hc

end SubringExpansionSeries
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix Filter PowerSeries

namespace PhiModuleTheory.T
noncomputable section

namespace TruncatedExpansion
open SubringExpansionSeries

variable {B Λ : Type} [CommRing B] [CommRing Λ]
variable {θ : B →+* Λ} {t : B} {ℓ : Λ → B} {F : Subring Λ}

def IsTruncatedExpansion (t : B) (ℓ : Λ → B) (κ : ℕ) (y : B) (f : Λ⟦X⟧) : Prop := t ^ κ ∣ y - Sk t ℓ κ f

theorem sk_succ (κ : ℕ) (f : Λ⟦X⟧) : Sk t ℓ (κ + 1) f = Sk t ℓ κ f + ℓ (coeff κ f) * t ^ κ :=
  Finset.sum_range_succ _ _

theorem exp_ex {y : B} {f : Λ⟦X⟧} : HasAdicExpansion t ℓ y f ↔ ∀ κ, IsTruncatedExpansion t ℓ κ y f := Iff.rfl

theorem hasAdicExpansion_unique (L : IsSectionWithPrincipalKernel θ t ℓ F) {y : B} {f g : Λ⟦X⟧} (hf : Fco F f) (hg : Fco F g)
    (h1 : HasAdicExpansion t ℓ y f) (h2 : HasAdicExpansion t ℓ y g) : f = g := by
  ext k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hS : Sk t ℓ k f = Sk t ℓ k g :=
      Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.1 hi)]
    obtain ⟨a, ha⟩ := h1 (k + 1)
    obtain ⟨b, hb⟩ := h2 (k + 1)
    change y - Sk t ℓ (k + 1) f = _ at ha
    change y - Sk t ℓ (k + 1) g = _ at hb
    rw [sk_succ] at ha hb
    rw [hS] at ha
    have e : t ^ (k + 1) ∣ t ^ k * (ℓ (coeff k f) - ℓ (coeff k g)) :=
      ⟨b - a, by linear_combination hb - ha⟩
    have e2 := pow_dvd_of_pow_add_dvd_pow_mul₂ L k 1 e
    rw [pow_one] at e2
    have e3 := (L.ker _).2 e2
    rw [map_sub, L.th _ (hf k), L.th _ (hg k)] at e3
    exact sub_eq_zero.1 e3

theorem coeff_cons_zero (a : Λ) (f : Λ⟦X⟧) : coeff 0 (C a + X * f) = a := by
  simp

theorem coeff_cons_succ (a : Λ) (f : Λ⟦X⟧) (k : ℕ) : coeff (k + 1) (C a + X * f) = coeff k f := by
  rw [map_add, coeff_C, if_neg (Nat.succ_ne_zero k), zero_add, coeff_succ_X_mul]

theorem sk_cons (L : IsSectionWithPrincipalKernel θ t ℓ F) (κ : ℕ) (a : Λ) (f : Λ⟦X⟧) :
    Sk t ℓ (κ + 1) (C a + X * f) = ℓ a + t * Sk t ℓ κ f := by
  rw [Sk, Finset.sum_range_succ', Sk, Finset.mul_sum]
  simp only [coeff_cons_succ, coeff_cons_zero, pow_zero, mul_one]
  rw [add_comm]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)

theorem ex_cons (L : IsSectionWithPrincipalKernel θ t ℓ F) {κ : ℕ} {a : Λ} {y : B} {f : Λ⟦X⟧} (h : IsTruncatedExpansion t ℓ κ y f) :
    IsTruncatedExpansion t ℓ (κ + 1) (ℓ a + t * y) (C a + X * f) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  rw [sk_cons L]
  linear_combination t * hc

theorem series_cons (f : Λ⟦X⟧) :
    f = C (coeff 0 f) + X * PowerSeries.mk fun k => coeff (k + 1) f := by
  ext k
  cases k with
  | zero => rw [coeff_cons_zero]
  | succ k => rw [coeff_cons_succ, coeff_mk]

theorem coeffs_mem_tail {f : Λ⟦X⟧} (hf : Fco F f) : Fco F (PowerSeries.mk fun k => coeff (k + 1) f) := by
  intro k; rw [coeff_mk]; exact hf _

theorem exists_tail_of_isTruncatedExpansion_succ (L : IsSectionWithPrincipalKernel θ t ℓ F) {κ : ℕ} {y : B} {a : Λ} {f : Λ⟦X⟧}
    (h : IsTruncatedExpansion t ℓ (κ + 1) y (C a + X * f)) : ∃ y', y = ℓ a + t * y' ∧ IsTruncatedExpansion t ℓ κ y' f := by
  obtain ⟨c, hc⟩ := h
  rw [sk_cons L] at hc
  exact ⟨Sk t ℓ κ f + t ^ κ * c, by linear_combination hc, ⟨c, by ring⟩⟩

theorem ex_zero (y : B) (f : Λ⟦X⟧) : IsTruncatedExpansion t ℓ 0 y f := by simp [IsTruncatedExpansion]

theorem sk_add (L : IsSectionWithPrincipalKernel θ t ℓ F) {f g : Λ⟦X⟧} (hf : Fco F f) (hg : Fco F g) (κ : ℕ) :
    Sk t ℓ κ (f + g) = Sk t ℓ κ f + Sk t ℓ κ g := by
  simp only [Sk, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [map_add, L.ad _ (hf k) _ (hg k)]; ring

theorem ex_add (L : IsSectionWithPrincipalKernel θ t ℓ F) {κ : ℕ} {y z : B} {f g : Λ⟦X⟧} (hf : Fco F f) (hg : Fco F g)
    (h1 : IsTruncatedExpansion t ℓ κ y f) (h2 : IsTruncatedExpansion t ℓ κ z g) : IsTruncatedExpansion t ℓ κ (y + z) (f + g) := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  exact ⟨a + b, by rw [sk_add L hf hg]; linear_combination ha + hb⟩

theorem sk_C (L : IsSectionWithPrincipalKernel θ t ℓ F) {f : Λ⟦X⟧} (hf : Fco F f) {a : Λ} (ha : a ∈ F) (κ : ℕ) :
    Sk t ℓ κ (C a * f) = ℓ a * Sk t ℓ κ f := by
  simp only [Sk, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [coeff_C_mul, L.ml _ ha _ (hf k)]; ring

theorem ex_C (L : IsSectionWithPrincipalKernel θ t ℓ F) {κ : ℕ} {y : B} {f : Λ⟦X⟧} (hf : Fco F f) {a : Λ} (ha : a ∈ F)
    (h : IsTruncatedExpansion t ℓ κ y f) : IsTruncatedExpansion t ℓ κ (ℓ a * y) (C a * f) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨ℓ a * c, by rw [sk_C L hf ha]; linear_combination ℓ a * hc⟩

theorem ex_mono {κ : ℕ} {y : B} {f : Λ⟦X⟧} (_L : IsSectionWithPrincipalKernel θ t ℓ F) (_hf : Fco F f) (h : IsTruncatedExpansion t ℓ (κ + 1) y f) :
    IsTruncatedExpansion t ℓ κ y f := by
  obtain ⟨c, hc⟩ := h
  rw [sk_succ] at hc
  exact ⟨ℓ (coeff κ f) + t * c, by linear_combination hc⟩

theorem coeffs_mem_add {f g : Λ⟦X⟧} (hf : Fco F f) (hg : Fco F g) : Fco F (f + g) := fun k => by
  rw [map_add]; exact F.add_mem (hf k) (hg k)

theorem coeffMem_C {a : Λ} (ha : a ∈ F) : Fco F (C a) := fun k => by
  rw [coeff_C]; split_ifs
  · exact ha
  · exact F.zero_mem

theorem coeffs_mem_mul {f g : Λ⟦X⟧} (hf : Fco F f) (hg : Fco F g) : Fco F (f * g) := fun k => by
  rw [coeff_mul]
  exact F.sum_mem fun x _ => F.mul_mem (hf _) (hg _)

theorem coeffMem_X : Fco F (X : Λ⟦X⟧) := fun k => by
  rw [coeff_X]; split_ifs
  · exact F.one_mem
  · exact F.zero_mem

theorem coeffs_mem_zero : Fco F (0 : Λ⟦X⟧) := fun k => by rw [map_zero]; exact F.zero_mem

theorem coeffMem_one : Fco F (1 : Λ⟦X⟧) := by simpa using coeffMem_C (F := F) F.one_mem

theorem coeffs_mem_sum {ι : Type} (s : Finset ι) (f : ι → Λ⟦X⟧) (h : ∀ i ∈ s, Fco F (f i)) :
    Fco F (∑ i ∈ s, f i) := fun k => by
  rw [map_sum]; exact F.sum_mem fun i hi => h i hi k

theorem coeffs_mem_rescale {f : Λ⟦X⟧} (hf : Fco F f) {v : Λ} (hv : v ∈ F) : Fco F (rescale v f) := fun k => by
  rw [coeff_rescale]; exact F.mul_mem (F.pow_mem hv k) (hf k)

theorem ex_mul (L : IsSectionWithPrincipalKernel θ t ℓ F) (κ : ℕ) : ∀ (y z : B) (f g : Λ⟦X⟧), Fco F f → Fco F g →
    IsTruncatedExpansion t ℓ κ y f → IsTruncatedExpansion t ℓ κ z g → IsTruncatedExpansion t ℓ κ (y * z) (f * g) := by
  induction κ with
  | zero => intro y z f g _ _ _ _; exact ex_zero _ _
  | succ κ ih =>
    intro y z f g hf hg h1 h2
    have hf' := coeffs_mem_tail hf
    have hg' := coeffs_mem_tail hg
    set f' := PowerSeries.mk fun k => coeff (k + 1) f
    set g' := PowerSeries.mk fun k => coeff (k + 1) g
    set a := coeff 0 f
    set b := coeff 0 g
    have ef : f = C a + X * f' := series_cons f
    have eg : g = C b + X * g' := series_cons g
    have ha : a ∈ F := hf 0
    have hb : b ∈ F := hg 0
    rw [ef] at h1
    rw [eg] at h2
    obtain ⟨y', rfl, h1'⟩ := exists_tail_of_isTruncatedExpansion_succ L h1
    obtain ⟨z', rfl, h2'⟩ := exists_tail_of_isTruncatedExpansion_succ L h2
    have e1 : (ℓ a + t * y') * (ℓ b + t * z') =
        ℓ (a * b) + t * ((ℓ a * z' + ℓ b * y') + (ℓ 0 + t * (y' * z'))) := by
      rw [L.ml a ha b hb, l_zero L]; ring
    have e2 : f * g = C (a * b) + X * ((C a * g' + C b * f') + (C 0 + X * (f' * g'))) := by
      rw [ef, eg, map_mul, map_zero]; ring
    rw [e1, e2]
    refine ex_cons L (ex_add L (coeffs_mem_add (coeffs_mem_mul (coeffMem_C ha) hg') (coeffs_mem_mul (coeffMem_C hb) hf')) ?_
      (ex_add L (coeffs_mem_mul (coeffMem_C ha) hg') (coeffs_mem_mul (coeffMem_C hb) hf') (ex_C L hg' ha h2') (ex_C L hf' hb h1')) ?_)
    · exact coeffs_mem_add (coeffMem_C F.zero_mem) (coeffs_mem_mul coeffMem_X (coeffs_mem_mul hf' hg'))
    · exact ex_mono L (coeffs_mem_add (coeffMem_C F.zero_mem) (coeffs_mem_mul coeffMem_X (coeffs_mem_mul hf' hg')))
        (ex_cons L (ih _ _ _ _ hf' hg' h1' h2'))

theorem exp_mul (L : IsSectionWithPrincipalKernel θ t ℓ F) {y z : B} {f g : Λ⟦X⟧} (hf : Fco F f) (hg : Fco F g)
    (h1 : HasAdicExpansion t ℓ y f) (h2 : HasAdicExpansion t ℓ z g) : HasAdicExpansion t ℓ (y * z) (f * g) :=
  fun κ => ex_mul L κ _ _ _ _ hf hg (h1 κ) (h2 κ)

theorem exp_add (L : IsSectionWithPrincipalKernel θ t ℓ F) {y z : B} {f g : Λ⟦X⟧} (hf : Fco F f) (hg : Fco F g)
    (h1 : HasAdicExpansion t ℓ y f) (h2 : HasAdicExpansion t ℓ z g) : HasAdicExpansion t ℓ (y + z) (f + g) :=
  fun κ => ex_add L hf hg (h1 κ) (h2 κ)

theorem exp_zero (L : IsSectionWithPrincipalKernel θ t ℓ F) : HasAdicExpansion t ℓ (0 : B) (0 : Λ⟦X⟧) := fun κ => by
  have : Sk t ℓ κ (0 : Λ⟦X⟧) = 0 := Finset.sum_eq_zero fun k _ => by simp [l_zero L]
  change t ^ κ ∣ 0 - Sk t ℓ κ 0
  simp [this]

theorem exp_one (L : IsSectionWithPrincipalKernel θ t ℓ F) : HasAdicExpansion t ℓ (1 : B) (1 : Λ⟦X⟧) := fun κ => by
  cases κ with
  | zero => exact ex_zero _ _
  | succ κ =>
    have := ex_cons (a := 1) L (exp_zero L κ)
    simp only [L.on, mul_zero, add_zero, map_one] at this
    exact this

theorem exp_sum (L : IsSectionWithPrincipalKernel θ t ℓ F) {ι : Type} (s : Finset ι) (y : ι → B) (f : ι → Λ⟦X⟧)
    (hf : ∀ i ∈ s, Fco F (f i)) (h : ∀ i ∈ s, HasAdicExpansion t ℓ (y i) (f i)) :
    HasAdicExpansion t ℓ (∑ i ∈ s, y i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using exp_zero L
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact exp_add L (hf a (Finset.mem_insert_self _ _))
      (coeffs_mem_sum _ _ fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem exp_map (L : IsSectionWithPrincipalKernel θ t ℓ F) (s : B →+* B) {v : Λ} (hv : v ∈ F) (hs : ∀ a ∈ F, s (ℓ a) = ℓ a)
    (ht : s t = ℓ v * t) {y : B} {f : Λ⟦X⟧} (hf : Fco F f) (h : HasAdicExpansion t ℓ y f) :
    HasAdicExpansion t ℓ (s y) (rescale v f) := fun κ => by
  obtain ⟨c, hc⟩ := h κ
  change y - Sk t ℓ κ f = _ at hc
  have e : Sk t ℓ κ (rescale v f) = s (Sk t ℓ κ f) := by
    simp only [Sk, map_sum, map_mul, map_pow, ht, hs _ (hf _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_rescale, L.ml _ (F.pow_mem hv k) _ (hf k), l_pow L hv]; ring
  refine ⟨ℓ v ^ κ * s c, ?_⟩
  have := congrArg s hc
  rw [map_sub, map_mul, map_pow, ht] at this
  change s y - Sk t ℓ κ (rescale v f) = _
  rw [e, this]; ring

theorem hasTruncatedExpansionIn_map (L : IsSectionWithPrincipalKernel θ t ℓ F) (s : B →+* B) {v : Λ} (hv : v ∈ F) (hs : ∀ a ∈ F, s (ℓ a) = ℓ a)
    (ht : s t = ℓ v * t) (κ : ℕ) : ∀ y, HasTruncatedExpansionIn t ℓ F κ y → HasTruncatedExpansionIn t ℓ F κ (s y) := by
  induction κ with
  | zero => intro _ _; trivial
  | succ κ ih =>
    rintro y ⟨a, ha, y', hy', rfl⟩
    exact ⟨a, ha, ℓ v * s y', hasTruncatedExpansionIn_mul L κ _ _ (hasTruncatedExpansionIn_ell L κ hv) (ih _ hy'), by
      rw [map_add, map_mul, hs a ha, ht]; ring⟩

theorem pow_dvd_map_sub_of_hasTruncatedExpansionIn (L : IsSectionWithPrincipalKernel θ t ℓ F) (s : B →+* B) (hs : ∀ a ∈ F, s (ℓ a) = ℓ a) (ht : s t = t) (κ : ℕ) :
    ∀ y, HasTruncatedExpansionIn t ℓ F κ y → t ^ κ ∣ s y - y := by
  induction κ with
  | zero => intro _ _; simp
  | succ κ ih =>
    rintro y ⟨a, ha, y', hy', rfl⟩
    obtain ⟨c, hc⟩ := ih _ hy'
    exact ⟨c, by rw [map_add, map_mul, hs a ha, ht]; linear_combination t * hc⟩

end TruncatedExpansion
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix Filter

namespace PhiModuleTheory.T
noncomputable section
set_option linter.unusedSectionVars false

namespace SmallSequenceLimit

theorem dep_choice {α : Type} (P : ℕ → α → Prop) (Q : ℕ → α → α → Prop) (x₀ : α) (h₀ : P 0 x₀)
    (step : ∀ k x, P k x → ∃ y, P (k + 1) y ∧ Q k x y) :
    ∃ f : ℕ → α, f 0 = x₀ ∧ ∀ k, P k (f k) ∧ Q k (f k) (f (k + 1)) := by
  classical
  let nx : ∀ k, {x // P k x} → {x // P (k + 1) x} := fun k x =>
    ⟨Classical.choose (step k x.1 x.2), (Classical.choose_spec (step k x.1 x.2)).1⟩
  let f : ∀ k, {x // P k x} := fun k => Nat.rec ⟨x₀, h₀⟩ nx k
  refine ⟨fun k => (f k).1, rfl, fun k => ⟨(f k).2, ?_⟩⟩
  exact (Classical.choose_spec (step k (f k).1 (f k).2)).2

section
variable {Λ : Type} [NormedCommRing Λ] [IsUltrametricDist Λ] {a b c : Type}

theorem entriesNormLe_mono₂ {r s : ℝ} {X : Matrix a b Λ} (h : EntriesNormLe₃ r X) (hs : r ≤ s) : EntriesNormLe₃ s X :=
  fun i j => (h i j).trans hs

theorem entriesNormLe_add₂ {r : ℝ} {X Y : Matrix a b Λ} (h : EntriesNormLe₃ r X) (k : EntriesNormLe₃ r Y) : EntriesNormLe₃ r (X + Y) :=
  fun i j => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (k i j))

theorem entriesNormLe_neg {r : ℝ} {X : Matrix a b Λ} (h : EntriesNormLe₃ r X) : EntriesNormLe₃ r (-X) := fun i j => by
  rw [Matrix.neg_apply, norm_neg]; exact h i j

theorem entriesNormLe_sub₂ {r : ℝ} {X Y : Matrix a b Λ} (h : EntriesNormLe₃ r X) (k : EntriesNormLe₃ r Y) : EntriesNormLe₃ r (X - Y) := by
  rw [sub_eq_add_neg]; exact entriesNormLe_add₂ h (entriesNormLe_neg k)

theorem entriesNormLe_zero₂ {r : ℝ} (hr : 0 ≤ r) : EntriesNormLe₃ r (0 : Matrix a b Λ) := fun i j => by simpa using hr

theorem entriesNormLe_mul₂ [Fintype b] {r s : ℝ} {X : Matrix a b Λ} {Y : Matrix b c Λ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : EntriesNormLe₃ r X) (k : EntriesNormLe₃ s Y) : EntriesNormLe₃ (r * s) (X * Y) := fun i j => by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs) fun l _ => ?_
  exact (norm_mul_le _ _).trans (mul_le_mul (h i l) (k l j) (norm_nonneg _) hr)

theorem entriesNormLe_one₂ [DecidableEq a] (h1 : ‖(1 : Λ)‖ ≤ 1) : EntriesNormLe₃ 1 (1 : Matrix a a Λ) := fun i j => by
  by_cases e : i = j
  · subst e; rw [Matrix.one_apply_eq]; exact h1
  · simp [Matrix.one_apply_ne e]

theorem entriesNormLe_map_of_norm_eq {r : ℝ} {X : Matrix a b Λ} (f : Λ →+* Λ) (hf : ∀ x, ‖f x‖ = ‖x‖) (h : EntriesNormLe₃ r X) :
    EntriesNormLe₃ r (X.map f) := fun i j => by
  rw [Matrix.map_apply, hf]; exact h i j

theorem entriesNormLe_one_of_sub_one [DecidableEq a] {s : ℝ} {X : Matrix a a Λ} (h1 : ‖(1 : Λ)‖ ≤ 1) (hs : s ≤ 1)
    (h : EntriesNormLe₃ s (X - 1)) : EntriesNormLe₃ 1 X := by
  have := entriesNormLe_add₂ (entriesNormLe_mono₂ h hs) (entriesNormLe_one₂ (a := a) h1)
  simpa using this

theorem entriesNormLe_mul_sub_one [Fintype a] [DecidableEq a] {s : ℝ} {X Y : Matrix a a Λ} (hs0 : 0 ≤ s) (hs : s ≤ 1)
    (h : EntriesNormLe₃ s (X - 1)) (k : EntriesNormLe₃ s (Y - 1)) : EntriesNormLe₃ s (X * Y - 1) := by
  have e : X * Y - 1 = (X - 1) * (Y - 1) + ((X - 1) + (Y - 1)) := by noncomm_ring
  rw [e]
  refine entriesNormLe_add₂ (entriesNormLe_mono₂ (entriesNormLe_mul₂ hs0 hs0 h k) ?_) (entriesNormLe_add₂ h k)
  nlinarith

theorem eq_zero_of_forall_small {X : Matrix a b Λ} (h : ∀ ε : ℝ, 0 < ε → EntriesNormLe₃ ε X) : X = 0 := by
  ext i j
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  simpa using h ε hε i j

theorem eq_zero_of_pow {X : Matrix a b Λ} {B q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1)
    (h : ∀ k : ℕ, EntriesNormLe₃ (B * q ^ k) X) : X = 0 := by
  refine eq_zero_of_forall_small fun ε hε => ?_
  have t : Tendsto (fun k : ℕ => B * q ^ k) atTop (𝓝 (B * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).const_mul B
  rw [mul_zero] at t
  obtain ⟨k, hk⟩ := (t.eventually (gt_mem_nhds hε)).exists
  exact entriesNormLe_mono₂ (h k) hk.le

theorem lim_seq [CompleteSpace Λ] (Y : ℕ → Matrix a b Λ) {B q : ℝ} (hB : 0 ≤ B) (hq0 : 0 ≤ q) (hq : q < 1)
    (h : ∀ k, EntriesNormLe₃ (B * q ^ k) (Y (k + 1) - Y k)) : ∃ L, ∀ k, EntriesNormLe₃ (B * q ^ k) (L - Y k) := by
  have hc : ∀ i j, CauchySeq fun k => Y k i j := fun i j =>
    cauchySeq_of_le_geometric q B hq fun k => by
      rw [dist_comm, dist_eq_norm]; exact h k i j
  choose l hl using fun i j => cauchySeq_tendsto_of_complete (hc i j)
  refine ⟨Matrix.of l, fun k i j => ?_⟩
  have hb : ∀ d, ‖Y (k + d) i j - Y k i j‖ ≤ B * q ^ k := fun d => by
    induction d with
    | zero => simpa using mul_nonneg hB (pow_nonneg hq0 k)
    | succ d ih =>
      rw [show Y (k + (d + 1)) i j - Y k i j =
        (Y (k + d + 1) i j - Y (k + d) i j) + (Y (k + d) i j - Y k i j) by
        rw [← add_assoc]; ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
      refine (h (k + d) i j).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hB
      exact pow_le_pow_of_le_one hq0 hq.le (by omega)
  have t : Tendsto (fun d => ‖Y (k + d) i j - Y k i j‖) atTop (𝓝 ‖l i j - Y k i j‖) := by
    refine (Tendsto.sub ?_ tendsto_const_nhds).norm
    exact (hl i j).comp (tendsto_atTop_mono (fun d => Nat.le_add_left d k) tendsto_id)
  exact le_of_tendsto' t hb

theorem gl_near [CompleteSpace Λ] {n : ℕ} (h1 : ‖(1 : Λ)‖ ≤ 1) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 1)
    {E : Matrix (Fin n) (Fin n) Λ} (hE : EntriesNormLe₃ s E) :
    ∃ M : GL (Fin n) Λ, M.val = 1 + E ∧ EntriesNormLe₃ s (M⁻¹.val - 1) := by
  have hp : ∀ k : ℕ, EntriesNormLe₃ (1 * s ^ k) ((-E) ^ k) := fun k => by
    induction k with
    | zero => simpa using entriesNormLe_one₂ (a := Fin n) h1
    | succ k ih =>
      rw [pow_succ, pow_succ, ← mul_assoc]
      exact entriesNormLe_mul₂ (by positivity) hs0 ih (entriesNormLe_neg hE)
  let P : ℕ → Matrix (Fin n) (Fin n) Λ := fun k => ∑ i ∈ Finset.range k, (-E) ^ i
  obtain ⟨L, hL⟩ := lim_seq P zero_le_one hs0 hs fun k => by
    simpa [P, Finset.sum_range_succ] using hp k
  have hT : EntriesNormLe₃ 1 (1 + E) := by
    have := entriesNormLe_add₂ (entriesNormLe_one₂ (a := Fin n) h1) (entriesNormLe_mono₂ hE hs.le)
    simpa using this
  have hP : ∀ k, (1 + E) * P k = 1 - (-E) ^ k := fun k => by
    have := mul_neg_geom_sum (-E) k
    simpa [P] using this
  have e1 : (1 + E) * L = 1 := by
    rw [← sub_eq_zero]
    refine eq_zero_of_pow hs0 hs (B := 1) fun k => ?_
    have e : (1 + E) * L - 1 = (1 + E) * (L - P k) - (-E) ^ k := by
      rw [mul_sub, hP]; abel
    rw [e]
    refine entriesNormLe_sub₂ ?_ (hp k)
    simpa using entriesNormLe_mul₂ zero_le_one (by positivity) hT (hL k)
  refine ⟨⟨1 + E, L, e1, mul_eq_one_comm.1 e1⟩, rfl, ?_⟩
  have := hL 1
  simpa [P, hs0] using this

end

end SmallSequenceLimit
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix Filter

namespace PhiModuleTheory.T
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime]

namespace FixedMatricesTower
open SmallSequenceLimit

theorem mem_Hmm {H : Subgroup (Γ p)} {m : ℕ} {g : Γ p} :
    g ∈ Hmm H m ↔ g ∈ H ∧ ‖chi g - 1‖ ≤ (p : ℝ) ^ (-m : ℤ) := Subgroup.mem_inf

theorem mem_cyclotomicKernelSubgroup_iff {H : Subgroup (Γ p)} {h : Γ p} : h ∈ CyclotomicKernelSubgroup₃ H ↔ h ∈ H ∧ chi h = 1 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rw [CyclotomicKernelSubgroup₃, Subgroup.mem_iInf]
  constructor
  · intro k
    refine ⟨(mem_Hmm.1 (k 0)).1, ?_⟩
    have t : Tendsto (fun m : ℕ => ((p : ℝ)⁻¹) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp)
    have b : ‖chi h - 1‖ ≤ 0 := ge_of_tendsto' t fun m => by
      have := (mem_Hmm.1 (k m)).2
      rwa [_root_.zpow_neg, zpow_natCast, ← inv_pow] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 b)
  · rintro ⟨a, b⟩ m
    refine mem_Hmm.2 ⟨a, ?_⟩
    rw [b, sub_self, norm_zero]
    positivity

theorem Hinf_le_Hmm_level (H : Subgroup (Γ p)) (m : ℕ) : CyclotomicKernelSubgroup₃ H ≤ Hmm H m := iInf_le _ m
theorem cyclotomicKernelSubgroup_le (H : Subgroup (Γ p)) : CyclotomicKernelSubgroup₃ H ≤ H := fun _ h => (mem_cyclotomicKernelSubgroup_iff.1 h).1
theorem Hmm_le (H : Subgroup (Γ p)) (m : ℕ) : Hmm H m ≤ H := fun _ h => (mem_Hmm.1 h).1

theorem chi_inv_mul (g : Γ p) : chi g⁻¹ * chi g = 1 := by
  rw [← chi_mul, inv_mul_cancel, chi_one]

theorem conj_mem {H : Subgroup (Γ p)} {g h : Γ p} (hg : g ∈ H) (hh : h ∈ CyclotomicKernelSubgroup₃ H) :
    g⁻¹ * h * g ∈ CyclotomicKernelSubgroup₃ H := by
  obtain ⟨a, b⟩ := mem_cyclotomicKernelSubgroup_iff.1 hh
  refine mem_cyclotomicKernelSubgroup_iff.2 ⟨H.mul_mem (H.mul_mem (H.inv_mem hg) a) hg, ?_⟩
  rw [chi_mul, chi_mul, b, mul_one, chi_inv_mul]

theorem comm_mem {H : Subgroup (Γ p)} {g h : Γ p} (hg : g ∈ H) (hh : h ∈ H) :
    (h * g)⁻¹ * (g * h) ∈ CyclotomicKernelSubgroup₃ H := by
  refine mem_cyclotomicKernelSubgroup_iff.2 ⟨H.mul_mem (H.inv_mem (H.mul_mem hh hg)) (H.mul_mem hg hh), ?_⟩
  have := chi_inv_mul (h * g)
  rw [chi_mul, chi_mul g h, mul_comm (chi g) (chi h), ← chi_mul h g]
  exact this

section
variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ] {σ : Γ p → Λ →+* Λ}

def Mfx {a b : Type} (σ : Γ p → Λ →+* Λ) (K : Subgroup (Γ p)) (X : Matrix a b Λ) : Prop :=
  ∀ i j, Fxd σ K (X i j)

theorem fixedBySubgroup_add {K : Subgroup (Γ p)} {x y : Λ} (h : Fxd σ K x) (k : Fxd σ K y) : Fxd σ K (x + y) :=
  fun g hg => by rw [map_add, h g hg, k g hg]
theorem fixedBySubgroup_neg {K : Subgroup (Γ p)} {x : Λ} (h : Fxd σ K x) : Fxd σ K (-x) :=
  fun g hg => by rw [map_neg, h g hg]
theorem fixedBySubgroup_sub {K : Subgroup (Γ p)} {x y : Λ} (h : Fxd σ K x) (k : Fxd σ K y) : Fxd σ K (x - y) :=
  fun g hg => by rw [map_sub, h g hg, k g hg]
theorem fixedBySubgroup_mul {K : Subgroup (Γ p)} {x y : Λ} (h : Fxd σ K x) (k : Fxd σ K y) : Fxd σ K (x * y) :=
  fun g hg => by rw [map_mul, h g hg, k g hg]
theorem fixedBySubgroup_zero {K : Subgroup (Γ p)} : Fxd σ K (0 : Λ) := fun _ _ => map_zero _
theorem fixed_one₂ {K : Subgroup (Γ p)} : Fxd σ K (1 : Λ) := fun _ _ => map_one _
theorem fixedBySubgroup_sum {K : Subgroup (Γ p)} {ι : Type} (s : Finset ι) (f : ι → Λ) (h : ∀ i ∈ s, Fxd σ K (f i)) :
    Fxd σ K (∑ i ∈ s, f i) := fun g hg => by
  rw [map_sum]; exact Finset.sum_congr rfl fun i hi => h i hi g hg
theorem fixedBySubgroup_of_le {K K' : Subgroup (Γ p)} (h : K' ≤ K) {x : Λ} (k : Fxd σ K x) : Fxd σ K' x :=
  fun g hg => k g (h hg)

theorem matrixFixed_iff_map_eq {a b : Type} {K : Subgroup (Γ p)} {X : Matrix a b Λ} :
    Mfx σ K X ↔ ∀ g ∈ K, X.map (σ g) = X :=
  ⟨fun h g hg => by ext i j; exact h i j g hg, fun h i j g hg => by
    simpa using congrFun (congrFun (h g hg) i) j⟩
theorem matrixFixed_add {a b : Type} {K : Subgroup (Γ p)} {X Y : Matrix a b Λ} (h : Mfx σ K X) (k : Mfx σ K Y) :
    Mfx σ K (X + Y) := fun i j => fixedBySubgroup_add (h i j) (k i j)
theorem matrixFixed_sub {a b : Type} {K : Subgroup (Γ p)} {X Y : Matrix a b Λ} (h : Mfx σ K X) (k : Mfx σ K Y) :
    Mfx σ K (X - Y) := fun i j => fixedBySubgroup_sub (h i j) (k i j)
theorem matrixFixed_mul {a b c : Type} [Fintype b] {K : Subgroup (Γ p)} {X : Matrix a b Λ} {Y : Matrix b c Λ}
    (h : Mfx σ K X) (k : Mfx σ K Y) : Mfx σ K (X * Y) := fun i j => by
  rw [Matrix.mul_apply]
  exact fixedBySubgroup_sum _ _ fun l _ => fixedBySubgroup_mul (h i l) (k l j)
theorem matrixFixed_one {a : Type} [DecidableEq a] {K : Subgroup (Γ p)} : Mfx σ K (1 : Matrix a a Λ) :=
  fun i j => by
  by_cases e : i = j
  · subst e; rw [Matrix.one_apply_eq]; exact fixed_one₂
  · rw [Matrix.one_apply_ne e]; exact fixedBySubgroup_zero
theorem matrixFixed_of_le {a b : Type} {K K' : Subgroup (Γ p)} (h : K' ≤ K) {X : Matrix a b Λ} (k : Mfx σ K X) :
    Mfx σ K' X := fun i j => fixedBySubgroup_of_le h (k i j)
theorem matrixFixed_inv {n : ℕ} {K : Subgroup (Γ p)} {M : GL (Fin n) Λ} (h : Mfx σ K M.val) :
    Mfx σ K M⁻¹.val := by
  refine matrixFixed_iff_map_eq.2 fun g hg => ?_
  have e : M.val * M⁻¹.val = 1 := by simp
  have e2 := congrArg (Matrix.map · (σ g)) e
  simp only [Matrix.map_mul, matrixFixed_iff_map_eq.1 h g hg] at e2
  have e3 : (1 : Matrix (Fin n) (Fin n) Λ).map (σ g) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  rw [e3] at e2
  calc M⁻¹.val.map (σ g) = (M⁻¹.val * M.val) * M⁻¹.val.map (σ g) := by simp
    _ = M⁻¹.val * (M.val * M⁻¹.val.map (σ g)) := by rw [Matrix.mul_assoc]
    _ = M⁻¹.val := by rw [e2, Matrix.mul_one]

theorem fixedBySubgroup_cyclotomicKernel_apply (hA : IsIsometricSemilinearAction σ) {H : Subgroup (Γ p)} {g : Γ p} (hg : g ∈ H) {x : Λ}
    (h : Fxd σ (CyclotomicKernelSubgroup₃ H) x) : Fxd σ (CyclotomicKernelSubgroup₃ H) (σ g x) := fun k hk => by
  rw [← hA.mul, show k * g = g * (g⁻¹ * k * g) by group, hA.mul, h _ (conj_mem hg hk)]
theorem matrixFixed_cyclotomicKernel_map {a b : Type} (hA : IsIsometricSemilinearAction σ) {H : Subgroup (Γ p)} {g : Γ p} (hg : g ∈ H) {X : Matrix a b Λ}
    (h : Mfx σ (CyclotomicKernelSubgroup₃ H) X) : Mfx σ (CyclotomicKernelSubgroup₃ H) (X.map (σ g)) := fun i j => fixedBySubgroup_cyclotomicKernel_apply hA hg (h i j)

theorem matrixFixed_of_approximation {a b : Type} [IsUltrametricDist Λ] (hA : IsIsometricSemilinearAction σ) {K : Subgroup (Γ p)} {X : Matrix a b Λ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ Y, Mfx σ K Y ∧ EntriesNormLe₃ ε (X - Y)) : Mfx σ K X := fun i j g hg => by
  rw [← sub_eq_zero]
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨Y, h1, h2⟩ := h ε hε
  have e : σ g (X i j) - X i j = σ g ((X - Y) i j) - (X - Y) i j := by
    simp only [Matrix.sub_apply, map_sub, h1 i j g hg]; ring
  rw [e, zero_add, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [hA.iso]; exact h2 i j
  · rw [norm_neg]; exact h2 i j

end

end FixedMatricesTower
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix Filter

namespace PhiModuleTheory.T
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime]

namespace NormalizedTraceTwist
open SmallSequenceLimit FixedMatricesTower

section
variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ] {σ : Γ p → Λ →+* Λ}
  {H : Subgroup (Γ p)} {m : ℕ} {γ : Γ p} {C : ℝ} {R : Λ → Λ} {a b c : Type}

theorem map_add' (g : Λ →+* Λ) (X Y : Matrix a b Λ) : (X + Y).map g = X.map g + Y.map g := by
  ext i j; simp
theorem map_sub' (g : Λ →+* Λ) (X Y : Matrix a b Λ) : (X - Y).map g = X.map g - Y.map g := by
  ext i j; simp

theorem r_sub (hT : IsTateSenNormalisedTrace σ H m γ C R) {x y : Λ} (hx : Fxd σ (CyclotomicKernelSubgroup₃ H) x) (hy : Fxd σ (CyclotomicKernelSubgroup₃ H) y) :
    R (x - y) = R x - R y := by
  have := hT.add (x - y) y (fixedBySubgroup_sub hx hy) hy
  rw [sub_add_cancel] at this
  rw [this]; ring

theorem r_sum (hT : IsTateSenNormalisedTrace σ H m γ C R) {ι : Type} (s : Finset ι) (f : ι → Λ)
    (h : ∀ i ∈ s, Fxd σ (CyclotomicKernelSubgroup₃ H) (f i)) : R (∑ i ∈ s, f i) = ∑ i ∈ s, R (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hT.id 0 fixedBySubgroup_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hT.add _ _ (h i (Finset.mem_insert_self _ _))
      (fixedBySubgroup_sum _ _ fun j hj => h j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

theorem matrixFixed_map_normalizedTrace (hT : IsTateSenNormalisedTrace σ H m γ C R) {X : Matrix a b Λ} (h : Mfx σ (CyclotomicKernelSubgroup₃ H) X) :
    Mfx σ (Hmm H m) (X.map R) := fun i j => hT.fix _ (h i j)

theorem map_normalisedTrace_eq_self (hT : IsTateSenNormalisedTrace σ H m γ C R) {X : Matrix a b Λ} (h : Mfx σ (Hmm H m) X) : X.map R = X := by
  ext i j; exact hT.id _ (h i j)

theorem map_normalisedTrace_sub (hT : IsTateSenNormalisedTrace σ H m γ C R) {X Y : Matrix a b Λ} (hX : Mfx σ (CyclotomicKernelSubgroup₃ H) X)
    (hY : Mfx σ (CyclotomicKernelSubgroup₃ H) Y) : (X - Y).map R = X.map R - Y.map R := by
  ext i j; exact r_sub hT (hX i j) (hY i j)

theorem map_normalisedTrace_add (hT : IsTateSenNormalisedTrace σ H m γ C R) {X Y : Matrix a b Λ} (hX : Mfx σ (CyclotomicKernelSubgroup₃ H) X)
    (hY : Mfx σ (CyclotomicKernelSubgroup₃ H) Y) : (X + Y).map R = X.map R + Y.map R := by
  ext i j; exact hT.add _ _ (hX i j) (hY i j)

theorem map_normalisedTrace_mul_left [Fintype b] (hT : IsTateSenNormalisedTrace σ H m γ C R) {A : Matrix a b Λ} {X : Matrix b c Λ}
    (hA : Mfx σ (Hmm H m) A) (hX : Mfx σ (CyclotomicKernelSubgroup₃ H) X) : (A * X).map R = A * X.map R := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [r_sum hT _ _ fun l _ => fixedBySubgroup_mul (fixedBySubgroup_of_le (Hinf_le_Hmm_level H m) (hA i l)) (hX l j)]
  exact Finset.sum_congr rfl fun l _ => hT.lin _ _ (hA i l) (hX l j)

theorem map_normalisedTrace_mul_right [Fintype b] (hT : IsTateSenNormalisedTrace σ H m γ C R) {X : Matrix a b Λ} {A : Matrix b c Λ}
    (hX : Mfx σ (CyclotomicKernelSubgroup₃ H) X) (hA : Mfx σ (Hmm H m) A) : (X * A).map R = X.map R * A := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [r_sum hT _ _ fun l _ => fixedBySubgroup_mul (hX i l) (fixedBySubgroup_of_le (Hinf_le_Hmm_level H m) (hA l j))]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm, hT.lin _ _ (hA l j) (hX i l), mul_comm]

theorem gam_fix (hT : IsTateSenNormalisedTrace σ H m γ C R) {X : Matrix a b Λ} (h : Mfx σ (Hmm H m) X) :
    X.map (σ γ) = X := matrixFixed_iff_map_eq.1 h γ hT.mem

theorem map_normalisedTrace_map_gamma (hT : IsTateSenNormalisedTrace σ H m γ C R) {X : Matrix a b Λ} (h : Mfx σ (CyclotomicKernelSubgroup₃ H) X) :
    (X.map (σ γ)).map R = X.map R := by
  ext i j
  simp only [Matrix.map_apply]
  rw [hT.eqv γ (Hmm_le H m hT.mem) _ (h i j)]
  exact hT.fix _ (h i j) γ hT.mem

theorem small_map_of_fixed (hT : IsTateSenNormalisedTrace σ H m γ C R) (hC : 0 ≤ C) {r : ℝ} {X : Matrix a b Λ} (h : Mfx σ (CyclotomicKernelSubgroup₃ H) X)
    (hs : EntriesNormLe₃ r X) : EntriesNormLe₃ (C * r) (X.map R) := fun i j =>
  (hT.bd _ (h i j)).trans (mul_le_mul_of_nonneg_left (hs i j) hC)

theorem solve_m (hT : IsTateSenNormalisedTrace σ H m γ C R) (hC : 0 ≤ C) {X : Matrix a b Λ} {r : ℝ}
    (hX : Mfx σ (CyclotomicKernelSubgroup₃ H) X) (h0 : X.map R = 0) (hs : EntriesNormLe₃ r X) :
    ∃ Y : Matrix a b Λ, Mfx σ (CyclotomicKernelSubgroup₃ H) Y ∧ Y.map R = 0 ∧ Y.map (σ γ) - Y = X ∧ EntriesNormLe₃ (C * r) Y := by
  have e : ∀ i j, ∃ y, Fxd σ (CyclotomicKernelSubgroup₃ H) y ∧ R y = 0 ∧ σ γ y - y = X i j := fun i j =>
    hT.surj _ (hX i j) (by simpa using congrFun (congrFun h0 i) j)
  choose Y h1 h2 h3 using e
  refine ⟨Matrix.of Y, h1, ?_, ?_, fun i j => ?_⟩
  · ext i j; exact h2 i j
  · ext i j; exact h3 i j
  · have := hT.inj _ (h1 i j)
    rw [h2, sub_zero, h3] at this
    exact this.trans (mul_le_mul_of_nonneg_left (hs i j) hC)

theorem exists_entriesNormLe [Fintype a] [Fintype b] (X : Matrix a b Λ) : ∃ s : ℝ, 0 ≤ s ∧ EntriesNormLe₃ s X := by
  classical
  refine ⟨∑ i, ∑ j, ‖X i j‖, by positivity, fun i j => ?_⟩
  refine (Finset.single_le_sum (f := fun j => ‖X i j‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ j)).trans ?_
  exact Finset.single_le_sum (f := fun i => ∑ j, ‖X i j‖) (fun _ _ => by positivity) (Finset.mem_univ i)

variable [IsUltrametricDist Λ]

theorem twist_near [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {e s : ℝ}
    {A : Matrix a a Λ} {A' : Matrix b b Λ} {Y : Matrix a b Λ} (h1 : ‖(1 : Λ)‖ ≤ 1) (he0 : 0 ≤ e) (he : e ≤ 1)
    (hs : 0 ≤ s) (sA : EntriesNormLe₃ e (A - 1)) (sA' : EntriesNormLe₃ e (A' - 1)) (sY : EntriesNormLe₃ s Y) :
    EntriesNormLe₃ (e * s) (A * Y * A' - Y) := by
  have i1 : A * Y * A' - Y = (A - 1) * Y * A' + Y * (A' - 1) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
  rw [i1]
  refine entriesNormLe_add₂ ?_ ?_
  · simpa using entriesNormLe_mul₂ (mul_nonneg he0 hs) zero_le_one (entriesNormLe_mul₂ he0 hs sA sY) (entriesNormLe_one_of_sub_one h1 he sA')
  · simpa [mul_comm] using entriesNormLe_mul₂ hs he0 sY sA'

theorem tw1 {n₁ n₂ : ℕ} {e : ℝ} {A : Matrix (Fin n₁) (Fin n₁) Λ} {A' : Matrix (Fin n₂) (Fin n₂) Λ}
    (hA : IsIsometricSemilinearAction σ) (hT : IsTateSenNormalisedTrace σ H m γ C R) (hC : 1 ≤ C) (he : 0 ≤ e) (heC : e * C < 1)
    (fA : Mfx σ (Hmm H m) A) (fA' : Mfx σ (Hmm H m) A') (sA : EntriesNormLe₃ e (A - 1)) (sA' : EntriesNormLe₃ e (A' - 1))
    (Y : Matrix (Fin n₁) (Fin n₂) Λ) (hY : Mfx σ (CyclotomicKernelSubgroup₃ H) Y)
    (hZ : Mfx σ (Hmm H m) (A * Y.map (σ γ) * A' - Y)) : Mfx σ (Hmm H m) Y := by
  have h1 := hA.nrm
  have he1 : e ≤ 1 := by nlinarith
  have hle := Hinf_le_Hmm_level H m
  obtain ⟨W, hWd⟩ : ∃ W, W = Y.map R := ⟨_, rfl⟩
  have hW : Mfx σ (Hmm H m) W := hWd ▸ matrixFixed_map_normalizedTrace hT hY
  obtain ⟨Y', hYd⟩ : ∃ Y', Y' = Y - W := ⟨_, rfl⟩
  have hY' : Mfx σ (CyclotomicKernelSubgroup₃ H) Y' := hYd ▸ matrixFixed_sub hY (matrixFixed_of_le hle hW)
  have hR0 : Y'.map R = 0 := by
    rw [hYd, map_normalisedTrace_sub hT hY (matrixFixed_of_le hle hW), map_normalisedTrace_eq_self hT hW, hWd, sub_self]
  have descentField2 : Y'.map (σ γ) = Y.map (σ γ) - W := by
    rw [hYd, map_sub', gam_fix hT hW]
  have hZ' : Mfx σ (Hmm H m) (A * Y'.map (σ γ) * A' - Y') := by
    have e1 : A * Y'.map (σ γ) * A' - Y' = (A * Y.map (σ γ) * A' - Y) - (A * W * A' - W) := by
      rw [descentField2, hYd]
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [e1]
    exact matrixFixed_sub hZ (matrixFixed_sub (matrixFixed_mul (matrixFixed_mul fA hW) fA') hW)
  have hg' : Mfx σ (CyclotomicKernelSubgroup₃ H) (Y'.map (σ γ)) := matrixFixed_cyclotomicKernel_map hA (Hmm_le H m hT.mem) hY'
  have hP1 : Mfx σ (CyclotomicKernelSubgroup₃ H) (A * Y'.map (σ γ)) := matrixFixed_mul (matrixFixed_of_le hle fA) hg'
  have hP : Mfx σ (CyclotomicKernelSubgroup₃ H) (A * Y'.map (σ γ) * A') := matrixFixed_mul hP1 (matrixFixed_of_le hle fA')
  have e0 : A * Y'.map (σ γ) * A' = Y' := by
    rw [← sub_eq_zero, ← map_normalisedTrace_eq_self hT hZ', map_normalisedTrace_sub hT hP hY', hR0, map_normalisedTrace_mul_right hT hP1 fA',
      map_normalisedTrace_mul_left hT fA hg', map_normalisedTrace_map_gamma hT hY', hR0]
    simp
  have key : ∀ s : ℝ, 0 ≤ s → EntriesNormLe₃ s Y' → EntriesNormLe₃ (C * e * s) Y' := fun s hs sY i j => by
    have sg : EntriesNormLe₃ s (Y'.map (σ γ)) := entriesNormLe_map_of_norm_eq _ (hA.iso γ) sY
    have t := twist_near h1 he he1 hs sA sA' sg
    rw [e0] at t
    have r0 : R (Y' i j) = 0 := by simpa using congrFun (congrFun hR0 i) j
    have b := hT.inj _ (hY' i j)
    rw [r0, sub_zero] at b
    refine b.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have t' := t i j
    rw [Matrix.sub_apply, norm_sub_rev] at t'
    simpa using t'
  obtain ⟨s₀, h0, hs₀⟩ := exists_entriesNormLe Y'
  have hq0 : 0 ≤ C * e := mul_nonneg (by linarith) he
  have all : ∀ k : ℕ, EntriesNormLe₃ (s₀ * (C * e) ^ k) Y' := fun k => by
    induction k with
    | zero => simpa using hs₀
    | succ k ih =>
      have := key _ (mul_nonneg h0 (pow_nonneg hq0 k)) ih
      convert this using 1; ring
  have z := eq_zero_of_pow hq0 (by linarith [mul_comm C e]) all
  have hYW : Y = W := by rw [hYd] at z; exact sub_eq_zero.1 z
  rw [hYW]; exact hW

def tt {a b : Type} [Fintype a] [Fintype b] (g : Λ →+* Λ) (A : Matrix a a Λ) (A' : Matrix b b Λ)
    (Y : Matrix a b Λ) : Matrix a b Λ := A * Y.map g * A' - Y

theorem tt_add {a b : Type} [Fintype a] [Fintype b] (g : Λ →+* Λ) (A : Matrix a a Λ) (A' : Matrix b b Λ)
    (Y Z : Matrix a b Λ) : tt g A A' (Y + Z) = tt g A A' Y + tt g A A' Z := by
  simp only [tt, map_add', Matrix.mul_add, Matrix.add_mul]; abel

theorem tt_sub {a b : Type} [Fintype a] [Fintype b] (g : Λ →+* Λ) (A : Matrix a a Λ) (A' : Matrix b b Λ)
    (Y Z : Matrix a b Λ) : tt g A A' (Y - Z) = tt g A A' Y - tt g A A' Z := by
  simp only [tt, map_sub', Matrix.mul_sub, Matrix.sub_mul]; abel

theorem tw2 {n₁ n₂ : ℕ} {e r : ℝ} {A : Matrix (Fin n₁) (Fin n₁) Λ} {A' : Matrix (Fin n₂) (Fin n₂) Λ}
    [CompleteSpace Λ] (hA : IsIsometricSemilinearAction σ) (hT : IsTateSenNormalisedTrace σ H m γ C R) (hC : 1 ≤ C) (he : 0 ≤ e) (heC : e * C < 1)
    (fA : Mfx σ (Hmm H m) A) (fA' : Mfx σ (Hmm H m) A') (sA : EntriesNormLe₃ e (A - 1)) (sA' : EntriesNormLe₃ e (A' - 1))
    (X : Matrix (Fin n₁) (Fin n₂) Λ) (hX : Mfx σ (CyclotomicKernelSubgroup₃ H) X) (h0 : X.map R = 0) (hr : 0 ≤ r)
    (sX : EntriesNormLe₃ r X) : ∃ Y : Matrix (Fin n₁) (Fin n₂) Λ, Mfx σ (CyclotomicKernelSubgroup₃ H) Y ∧ Y.map R = 0 ∧
      A * Y.map (σ γ) * A' - Y = X ∧ EntriesNormLe₃ (C * r) Y := by
  have h1 := hA.nrm
  have he1 : e ≤ 1 := by nlinarith
  have hC0 : 0 ≤ C := by linarith
  have hle := Hinf_le_Hmm_level H m
  have hγ := Hmm_le H m hT.mem
  have hq0 : 0 ≤ C * e := mul_nonneg hC0 he
  have hq1 : C * e < 1 := by linarith [mul_comm C e]
  have fT : ∀ {Y : Matrix (Fin n₁) (Fin n₂) Λ}, Mfx σ (CyclotomicKernelSubgroup₃ H) Y → Mfx σ (CyclotomicKernelSubgroup₃ H) (tt (σ γ) A A' Y) :=
    fun h => matrixFixed_sub (matrixFixed_mul (matrixFixed_mul (matrixFixed_of_le hle fA) (matrixFixed_cyclotomicKernel_map hA hγ h)) (matrixFixed_of_le hle fA')) h
  have rT : ∀ {Y : Matrix (Fin n₁) (Fin n₂) Λ}, Mfx σ (CyclotomicKernelSubgroup₃ H) Y → Y.map R = 0 →
      (tt (σ γ) A A' Y).map R = 0 := fun h k => by
    have g := matrixFixed_cyclotomicKernel_map hA hγ h
    rw [tt, map_normalisedTrace_sub hT (matrixFixed_mul (matrixFixed_mul (matrixFixed_of_le hle fA) g) (matrixFixed_of_le hle fA')) h,
      map_normalisedTrace_mul_right hT (matrixFixed_mul (matrixFixed_of_le hle fA) g) fA', map_normalisedTrace_mul_left hT fA g, map_normalisedTrace_map_gamma hT h, k]
    simp
  have sT : ∀ {s : ℝ} {E : Matrix (Fin n₁) (Fin n₂) Λ}, 0 ≤ s → EntriesNormLe₃ s E → EntriesNormLe₃ s (tt (σ γ) A A' E) :=
    fun {s E} hs sE => by
    have sg := entriesNormLe_map_of_norm_eq (σ γ) (hA.iso γ) sE
    have t := twist_near h1 he he1 hs sA sA' sg
    have i1 : tt (σ γ) A A' E = (A * E.map (σ γ) * A' - E.map (σ γ)) + (E.map (σ γ) - E) := by
      rw [tt]; abel
    rw [i1]
    exact entriesNormLe_add₂ (entriesNormLe_mono₂ t (by nlinarith)) (entriesNormLe_sub₂ sg sE)
  let P : ℕ → Matrix (Fin n₁) (Fin n₂) Λ → Prop := fun k Y =>
    Mfx σ (CyclotomicKernelSubgroup₃ H) Y ∧ Y.map R = 0 ∧ EntriesNormLe₃ (r * (C * e) ^ k) (X - tt (σ γ) A A' Y)
  let Q : ℕ → Matrix (Fin n₁) (Fin n₂) Λ → Matrix (Fin n₁) (Fin n₂) Λ → Prop := fun k Y Y' =>
    EntriesNormLe₃ (C * r * (C * e) ^ k) (Y' - Y)
  have z0 : Mfx σ (Hmm H m) (0 : Matrix (Fin n₁) (Fin n₂) Λ) := fun _ _ => fixedBySubgroup_zero
  have t0 : tt (σ γ) A A' (0 : Matrix (Fin n₁) (Fin n₂) Λ) = 0 := by
    have := tt_sub (σ γ) A A' (0 : Matrix (Fin n₁) (Fin n₂) Λ) 0
    simpa using this
  have P0 : P 0 0 := ⟨matrixFixed_of_le hle z0, map_normalisedTrace_eq_self hT z0, by simpa [t0] using sX⟩
  have step : ∀ k Y, P k Y → ∃ Y', P (k + 1) Y' ∧ Q k Y Y' := by
    rintro k Y ⟨a1, a2, a3⟩
    have hs : 0 ≤ r * (C * e) ^ k := mul_nonneg hr (pow_nonneg hq0 k)
    obtain ⟨Z, b1, b2, b3, b4⟩ := solve_m hT hC0 (matrixFixed_sub hX (fT a1))
      (by rw [map_normalisedTrace_sub hT hX (fT a1), h0, rT a1 a2, sub_self]) a3
    refine ⟨Y + Z, ⟨matrixFixed_add a1 b1, ?_, ?_⟩, ?_⟩
    · rw [map_normalisedTrace_add hT a1 b1, a2, b2, add_zero]
    · have i1 : X - tt (σ γ) A A' (Y + Z) = -(A * Z.map (σ γ) * A' - Z.map (σ γ)) := by
        rw [tt_add, sub_add_eq_sub_sub, ← b3, tt]; abel
      rw [i1]
      have := twist_near h1 he he1 (mul_nonneg hC0 hs) sA sA' (entriesNormLe_map_of_norm_eq (σ γ) (hA.iso γ) b4)
      refine entriesNormLe_neg (entriesNormLe_mono₂ this (le_of_eq ?_))
      rw [pow_succ]; ring
    · have : Y + Z - Y = Z := by abel
      change EntriesNormLe₃ _ (Y + Z - Y)
      rw [this, mul_assoc]; exact b4
  obtain ⟨f, f0, hf⟩ := dep_choice P Q 0 P0 step
  obtain ⟨L, hL⟩ := lim_seq f (mul_nonneg hC0 hr) hq0 hq1 fun k => (hf k).2
  have hLf : Mfx σ (CyclotomicKernelSubgroup₃ H) L := matrixFixed_of_approximation hA fun ε hε => by
    have t : Tendsto (fun k : ℕ => C * r * (C * e) ^ k) atTop (𝓝 (C * r * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul _
    rw [mul_zero] at t
    obtain ⟨k, hk⟩ := (t.eventually (gt_mem_nhds hε)).exists
    exact ⟨f k, (hf k).1.1, entriesNormLe_mono₂ (hL k) hk.le⟩
  refine ⟨L, hLf, ?_, ?_, ?_⟩
  · refine eq_zero_of_pow hq0 hq1 (B := C * (C * r)) fun k => ?_
    have := small_map_of_fixed hT hC0 (matrixFixed_sub hLf (hf k).1.1) (hL k)
    rw [map_normalisedTrace_sub hT hLf (hf k).1.1, (hf k).1.2.1, sub_zero] at this
    rwa [mul_assoc C]
  · change tt (σ γ) A A' L = X
    rw [← sub_eq_zero, ← neg_sub, neg_eq_zero]
    refine eq_zero_of_pow hq0 hq1 (B := C * r) fun k => ?_
    have i1 : X - tt (σ γ) A A' L = (X - tt (σ γ) A A' (f k)) - tt (σ γ) A A' (L - f k) := by
      rw [tt_sub]; abel
    rw [i1]
    have hb : 0 ≤ r * (C * e) ^ k := mul_nonneg hr (pow_nonneg hq0 k)
    refine entriesNormLe_sub₂ (entriesNormLe_mono₂ (hf k).1.2.2 ?_) (sT (by nlinarith) (hL k))
    rw [mul_assoc]; nlinarith
  · have := hL 0
    rw [f0, sub_zero] at this
    simpa using this

end

end NormalizedTraceTwist

open FixedMatricesTower NormalizedTraceTwist in
theorem twistPerturbation_holds (p : ℕ) [Fact p.Prime] : TwistPerturbation p := by
  intro Λ _ _ _ _ σ H m γ C c R a b A A' hA hT hC hc hcC fA fA' sA sA'
  refine ⟨fun Y hY hZ => tw1 hA hT hC hc hcC fA fA' sA sA' Y hY hZ, fun X r hX sX => ?_⟩
  have hf : Mfx σ (CyclotomicKernelSubgroup₃ H) X := fun i j => (hX i j).1
  have h0 : X.map R = 0 := by ext i j; exact (hX i j).2
  obtain ⟨Y, y1, y2, y3, y4⟩ := tw2 hA hT hC hc hcC fA fA' sA sA' X hf h0 (le_max_right r 0)
    (SmallSequenceLimit.entriesNormLe_mono₂ sX (le_max_left r 0))
  refine ⟨Y, fun i j => ⟨y1 i j, by simpa using congrFun (congrFun y2 i) j⟩, y3, fun i j => ?_⟩
  have hr : 0 ≤ r := (norm_nonneg _).trans (sX i j)
  rw [max_eq_left hr] at y4
  exact y4 i j

end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix Filter PowerSeries

namespace PhiModuleTheory.T
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime]

namespace GeneralLinearLift
open SubringExpansionSeries TruncatedExpansion FixedMatricesTower

theorem isOpen_cyclotomicLevelSubgroup {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (m : ℕ) :
    IsOpen (Hmm H m : Set (Γ p)) := by
  obtain ⟨ζ, hζ⟩ := exists_prim (p := p) m
  have : (CyclotomicLevelSubgroup₂ p m : Set (Γ p)) = {g | g ζ = ζ} := by
    ext g
    exact (fix_iff hζ g).symm
  have h2 : IsOpen (CyclotomicLevelSubgroup₂ p m : Set (Γ p)) := by
    rw [this]
    exact GaloisActionContinuity.stab_open ζ
  exact hH.inter h2

section
variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ] {B : Type} [CommRing B]
  [TopologicalSpace B] {σ : Γ p → Λ →+* Λ} {τ : Γ p → B →+* B} {θ : B →+* Λ} {t : B}
  {j : Qp p →+* B} {ℓ : Λ → B}

def FixedSubring₂ (σ : Γ p → Λ →+* Λ) (K : Subgroup (Γ p)) : Subring Λ where
  carrier := {x | Fxd σ K x}
  mul_mem' := fixedBySubgroup_mul
  one_mem' := fixed_one₂
  add_mem' := fixedBySubgroup_add
  zero_mem' := fixedBySubgroup_zero
  neg_mem' := fixedBySubgroup_neg

theorem mem_Fs {K : Subgroup (Γ p)} {x : Λ} : x ∈ FixedSubring₂ σ K ↔ Fxd σ K x := Iff.rfl

theorem tau_ell (hD : IsAdicThickening B σ τ θ t j ℓ) {K : Subgroup (Γ p)} (hK : IsOpen (K : Set (Γ p))) {a : Λ}
    (ha : a ∈ FixedSubring₂ σ K) {g : Γ p} (hg : g ∈ K) : τ g (ℓ a) = ℓ a := (hD.sec K hK a ha).2 g hg

theorem lift_fixedSubring_of_isAdicThickening (hD : IsAdicThickening B σ τ θ t j ℓ) {K : Subgroup (Γ p)} (hK : IsOpen (K : Set (Γ p))) :
    IsSectionWithPrincipalKernel θ t ℓ (FixedSubring₂ σ K) where
  ad a ha b hb := sub_eq_zero.1 (hD.uq K hK _ (fun g hg => by
      rw [map_sub, map_add, tau_ell hD hK ha hg, tau_ell hD hK hb hg,
        tau_ell hD hK ((FixedSubring₂ σ K).add_mem ha hb) hg]) (by
      rw [map_sub, map_add, (hD.sec K hK a ha).1, (hD.sec K hK b hb).1,
        (hD.sec K hK _ ((FixedSubring₂ σ K).add_mem ha hb)).1, sub_self]))
  ml a ha b hb := sub_eq_zero.1 (hD.uq K hK _ (fun g hg => by
      rw [map_sub, map_mul, tau_ell hD hK ha hg, tau_ell hD hK hb hg,
        tau_ell hD hK ((FixedSubring₂ σ K).mul_mem ha hb) hg]) (by
      rw [map_sub, map_mul, (hD.sec K hK a ha).1, (hD.sec K hK b hb).1,
        (hD.sec K hK _ ((FixedSubring₂ σ K).mul_mem ha hb)).1, sub_self]))
  on := sub_eq_zero.1 (hD.uq K hK _ (fun g hg => by
      rw [map_sub, map_one, tau_ell hD hK (FixedSubring₂ σ K).one_mem hg]) (by
      rw [map_sub, map_one, (hD.sec K hK 1 (FixedSubring₂ σ K).one_mem).1, sub_self]))
  th a ha := (hD.sec K hK a ha).1
  ker := hD.ker
  nzd := hD.nzd

theorem coe_cyclotomicCharacterUnit (g : Γ p) : (chU Λ g : Λ) = algebraMap ℂ_[p] Λ ((epsL g : Qp p) : ℂ_[p]) := rfl

theorem cyclotomicCharacterUnit_mem_fixedSubring (hA : IsIsometricSemilinearAction σ) (K : Subgroup (Γ p)) (g : Γ p) : (chU Λ g : Λ) ∈ FixedSubring₂ σ K := fun k _ => by
  rw [coe_cyclotomicCharacterUnit, hA.alg, σC_coe, cyclotomicCharacter_val_eq_algebraMap, galois_apply_algebraMap_padicInt]

theorem th_eps (hD : IsAdicThickening B σ τ θ t j ℓ) (g : Γ p) : θ (j (epsL g)) = chU Λ g := hD.θj _

theorem j_eps (hA : IsIsometricSemilinearAction σ) (hD : IsAdicThickening B σ τ θ t j ℓ) {K : Subgroup (Γ p)}
    (hK : IsOpen (K : Set (Γ p))) (g : Γ p) : j (epsL g) = ℓ (chU Λ g) :=
  sub_eq_zero.1 (hD.uq K hK _ (fun k hk => by
    rw [map_sub, hD.τj, tau_ell hD hK (cyclotomicCharacterUnit_mem_fixedSubring hA K g) hk, cyclotomicCharacter_val_eq_algebraMap, galois_apply_algebraMap_padicInt]) (by
    rw [map_sub, th_eps hD, (hD.sec K hK _ (cyclotomicCharacterUnit_mem_fixedSubring hA K g)).1, sub_self]))

theorem eps_inf {H : Subgroup (Γ p)} {h : Γ p} (hh : h ∈ CyclotomicKernelSubgroup₃ H) : epsL h = 1 :=
  Units.ext (by simp [cyclotomicCharacter_val_eq_algebraMap, (mem_cyclotomicKernelSubgroup_iff.1 hh).2])

theorem cyclotomicCharacterUnit_eq_one_of_mem_kernel {H : Subgroup (Γ p)} {h : Γ p} (hh : h ∈ CyclotomicKernelSubgroup₃ H) : (chU Λ h : Λ) = 1 := by
  rw [chU, eps_inf hh, map_one, Units.val_one]

theorem tau_t_inf (hD : IsAdicThickening B σ τ θ t j ℓ) {H : Subgroup (Γ p)} {h : Γ p} (hh : h ∈ CyclotomicKernelSubgroup₃ H) :
    τ h t = t := by
  rw [hD.τt, eps_inf hh, Units.val_one, map_one, one_mul]

end

section
variable {B : Type} [CommRing B] {n : ℕ}

def MatrixDivisibleBy₂ (s : B) (X : Matrix (Fin n) (Fin n) B) : Prop := ∃ Q : Matrix (Fin n) (Fin n) B, X = s • Q

theorem matrixDivisibleBy_iff {s : B} {X : Matrix (Fin n) (Fin n) B} : MatrixDivisibleBy₂ s X ↔ ∀ i k, s ∣ X i k := by
  constructor
  · rintro ⟨Q, rfl⟩ i k
    exact ⟨Q i k, rfl⟩
  · intro h
    choose Q hQ using h
    exact ⟨Matrix.of Q, by ext i k; exact hQ i k⟩

theorem matrixDivisibleBy_add {s : B} {X Y : Matrix (Fin n) (Fin n) B} (h : MatrixDivisibleBy₂ s X) (k : MatrixDivisibleBy₂ s Y) : MatrixDivisibleBy₂ s (X + Y) := by
  obtain ⟨Q, rfl⟩ := h
  obtain ⟨Q', rfl⟩ := k
  exact ⟨Q + Q', by rw [smul_add]⟩

theorem matrixDivisibleBy_sub {s : B} {X Y : Matrix (Fin n) (Fin n) B} (h : MatrixDivisibleBy₂ s X) (k : MatrixDivisibleBy₂ s Y) : MatrixDivisibleBy₂ s (X - Y) := by
  obtain ⟨Q, rfl⟩ := h
  obtain ⟨Q', rfl⟩ := k
  exact ⟨Q - Q', by rw [smul_sub]⟩

theorem matrixDivisibleBy_mul_left {s : B} (A : Matrix (Fin n) (Fin n) B) {X : Matrix (Fin n) (Fin n) B} (h : MatrixDivisibleBy₂ s X) :
    MatrixDivisibleBy₂ s (A * X) := by
  obtain ⟨Q, rfl⟩ := h
  exact ⟨A * Q, by rw [Matrix.mul_smul]⟩

theorem matrixDivisibleBy_mul_right {s : B} (A : Matrix (Fin n) (Fin n) B) {X : Matrix (Fin n) (Fin n) B} (h : MatrixDivisibleBy₂ s X) :
    MatrixDivisibleBy₂ s (X * A) := by
  obtain ⟨Q, rfl⟩ := h
  exact ⟨Q * A, by rw [Matrix.smul_mul]⟩

theorem matrixDivisibleBy_of_dvd {s s' : B} (hs : s' ∣ s) {X : Matrix (Fin n) (Fin n) B} (h : MatrixDivisibleBy₂ s X) : MatrixDivisibleBy₂ s' X :=
  matrixDivisibleBy_iff.2 fun i k => hs.trans (matrixDivisibleBy_iff.1 h i k)

theorem matrixDivisibleBy_smul_self (s : B) (Q : Matrix (Fin n) (Fin n) B) : MatrixDivisibleBy₂ s (s • Q) := ⟨Q, rfl⟩

theorem matrixDivisibleBy_zero (s : B) : MatrixDivisibleBy₂ s (0 : Matrix (Fin n) (Fin n) B) := ⟨0, by simp⟩

theorem matrixDivisibleBy_map {s s' : B} (f : B →+* B) (hf : ∃ u, f s = u * s') {X : Matrix (Fin n) (Fin n) B}
    (h : MatrixDivisibleBy₂ s X) : MatrixDivisibleBy₂ s' (X.map f) := by
  obtain ⟨u, hu⟩ := hf
  refine matrixDivisibleBy_iff.2 fun i k => ?_
  obtain ⟨c, hc⟩ := matrixDivisibleBy_iff.1 h i k
  refine ⟨u * f c, ?_⟩
  rw [Matrix.map_apply, hc, map_mul, hu]; ring

end

section
variable {B Λ : Type} [CommRing B] [CommRing Λ] {t : B} {n : ℕ}

theorem mem_pow_top (κ : ℕ) (x : B) :
    x ∈ (Ideal.span {t} ^ κ • ⊤ : Submodule B B) ↔ t ^ κ ∣ x := by
  rw [Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top]
  exact Ideal.mem_span_singleton

theorem eq_zero_of_dvd (hc : IsAdicComplete (Ideal.span {t}) B) {x : B} (h : ∀ κ, t ^ κ ∣ x) :
    x = 0 := by
  have := hc.toIsHausdorff
  refine IsHausdorff.haus this x fun κ => ?_
  rw [SModEq.zero]
  exact (mem_pow_top κ x).2 (h κ)

theorem lim_dvd (hc : IsAdicComplete (Ideal.span {t}) B) (f : ℕ → B)
    (h : ∀ κ, t ^ κ ∣ f (κ + 1) - f κ) : ∃ L, ∀ κ, t ^ κ ∣ L - f κ := by
  have := hc.toIsPrecomplete
  have hd : ∀ a b, a ≤ b → t ^ a ∣ f b - f a := fun a b hab => by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hb ih =>
      rw [show f (b + 1) - f a = (f (b + 1) - f b) + (f b - f a) by ring]
      exact dvd_add ((pow_dvd_pow t hb).trans (h b)) ih
  obtain ⟨L, hL⟩ := IsPrecomplete.prec this (f := f) fun {a b} hab => by
    rw [SModEq.sub_mem, mem_pow_top, ← dvd_neg, neg_sub]
    exact hd a b hab
  refine ⟨L, fun κ => ?_⟩
  have := (mem_pow_top κ _).1 (SModEq.sub_mem.1 (hL κ))
  rwa [← dvd_neg, neg_sub] at this

theorem unit_of_th (hc : IsAdicComplete (Ideal.span {t}) B) (θ : B →+* Λ)
    (hs : Function.Surjective θ) (hk : ∀ y, θ y = 0 ↔ t ∣ y) {x : B} (h : IsUnit (θ x)) : IsUnit x := by
  obtain ⟨u, hu⟩ := h.exists_right_inv
  obtain ⟨y, rfl⟩ := hs u
  have h1 : θ (x * y - 1) = 0 := by rw [map_sub, map_mul, hu, map_one, sub_self]
  have h2 : x * y - 1 ∈ Ideal.span {t} := Ideal.mem_span_singleton.2 ((hk _).1 h1)
  have h3 := (IsAdicComplete.le_jacobson_bot (Ideal.span {t}) h2)
  have h4 := (Ideal.mem_jacobson_bot.1 h3) 1
  have h5 : IsUnit (x * y) := by simpa using h4
  exact isUnit_of_mul_isUnit_left h5

theorem gl_lift (hc : IsAdicComplete (Ideal.span {t}) B) (θ : B →+* Λ)
    (hs : Function.Surjective θ) (hk : ∀ y, θ y = 0 ↔ t ∣ y) (M : Matrix (Fin n) (Fin n) B)
    (h : IsUnit (M.map θ).det) : ∃ G : GL (Fin n) B, G.val = M := by
  have e : θ M.det = (M.map θ).det := RingHom.map_det θ M
  have := unit_of_th hc θ hs hk (e ▸ h)
  exact ⟨Matrix.GeneralLinearGroup.mk'' M this, rfl⟩

end

end GeneralLinearLift
end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix Filter PowerSeries

namespace PhiModuleTheory.T
noncomputable section
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime]

namespace TwistedCocycleCyclotomicFixed
open SubringExpansionSeries TruncatedExpansion GeneralLinearLift FixedMatricesTower

variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ] {B : Type} [CommRing B]
  [TopologicalSpace B] {σ : Γ p → Λ →+* Λ} {τ : Γ p → B →+* B} {θ : B →+* Λ} {t : B}
  {j : Qp p →+* B} {ℓ : Λ → B} {n : ℕ} {H : Subgroup (Γ p)}

def cj (τ : Γ p → B →+* B) (P : GL (Fin n) B) (V : Γ p → Matrix (Fin n) (Fin n) B) (g : Γ p) :
    Matrix (Fin n) (Fin n) B := P⁻¹.val * V g * P.val.map (τ g)

theorem map_tau_mul (hD : IsAdicThickening B σ τ θ t j ℓ) (g h : Γ p) (X : Matrix (Fin n) (Fin n) B) :
    X.map (τ (g * h)) = (X.map (τ h)).map (τ g) := by
  ext i k; simp [hD.mul]

theorem map_tau_one (hD : IsAdicThickening B σ τ θ t j ℓ) (X : Matrix (Fin n) (Fin n) B) : X.map (τ 1) = X := by
  ext i k; simp [hD.one]

theorem map_one' {A C : Type} [CommRing A] [CommRing C] (f : A →+* C) :
    (1 : Matrix (Fin n) (Fin n) A).map f = 1 := Matrix.map_one _ (map_zero _) (map_one _)

theorem matrix_map_ringHom_smul {A C : Type} [CommRing A] [CommRing C] (f : A →+* C) (c : A)
    (X : Matrix (Fin n) (Fin n) A) : (c • X).map f = f c • X.map f := by
  ext i k; simp

theorem matrix_map_ringHom_sub {A C : Type} [CommRing A] [CommRing C] (f : A →+* C)
    (X Y : Matrix (Fin n) (Fin n) A) : (X - Y).map f = X.map f - Y.map f := by
  ext i k; simp

theorem map_ad {A C : Type} [CommRing A] [CommRing C] (f : A →+* C)
    (X Y : Matrix (Fin n) (Fin n) A) : (X + Y).map f = X.map f + Y.map f := by
  ext i k; simp

theorem map_th_tau (hD : IsAdicThickening B σ τ θ t j ℓ) (g : Γ p) (X : Matrix (Fin n) (Fin n) B) :
    (X.map (τ g)).map θ = (X.map θ).map (σ g) := by
  ext i k; simp [hD.θτ]

theorem P_mul_inv (P : GL (Fin n) B) : P.val * P⁻¹.val = 1 := P.mul_inv
theorem P_inv_mul (P : GL (Fin n) B) : P⁻¹.val * P.val = 1 := P.inv_mul

theorem mul_twistedConj_eq (P : GL (Fin n) B) (V : Γ p → Matrix (Fin n) (Fin n) B) (g : Γ p) :
    P.val * cj τ P V g = V g * P.val.map (τ g) := by
  rw [cj, Matrix.mul_assoc, ← Matrix.mul_assoc, P_mul_inv, Matrix.one_mul]

theorem continuousOn_twistedConj (hD : IsAdicThickening B σ τ θ t j ℓ) (P : GL (Fin n) B) {V : Γ p → Matrix (Fin n) (Fin n) B}
    {S : Set (Γ p)} (hV : ContinuousOn V S) : ContinuousOn (cj τ P V) S := by
  have := hD.ring
  have c1 : Continuous fun g => P.val.map (τ g) :=
    continuous_matrix fun i k => hD.cont _
  rw [continuousOn_iff_continuous_restrict] at hV ⊢
  exact (continuous_const.matrix_mul hV).matrix_mul (c1.comp continuous_subtype_val)

theorem isContinuousCocycle_cj (hD : IsAdicThickening B σ τ θ t j ℓ) (P : GL (Fin n) B) {V : Γ p → Matrix (Fin n) (Fin n) B}
    (hV : IsContinuousMatrixOneCocycle τ H V) : IsContinuousMatrixOneCocycle τ H (cj τ P V) where
  one := by rw [cj, hV.one, map_tau_one hD, Matrix.mul_one, P_inv_mul]
  mul g hg h hh := by
    have e : P.val.map (τ g) * P⁻¹.val.map (τ g) = 1 := by
      rw [← Matrix.map_mul, P_mul_inv, map_one']
    simp only [cj, Matrix.map_mul, hV.mul g hg h hh, map_tau_mul hD, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (P.val.map (τ g)), e, Matrix.one_mul]
  cont := continuousOn_twistedConj hD P hV.cont

theorem twistedConj_mul₃ (M P : GL (Fin n) B) (V : Γ p → Matrix (Fin n) (Fin n) B) (g : Γ p) :
    cj τ (M * P) V g = cj τ P (cj τ M V) g := by
  simp only [cj, _root_.mul_inv_rev, Units.val_mul, Matrix.map_mul, Matrix.mul_assoc]

theorem tau_t_pow_eq (hD : IsAdicThickening B σ τ θ t j ℓ) (g : Γ p) (κ : ℕ) :
    τ g (t ^ κ) = j (epsL g) ^ κ * t ^ κ := by
  rw [map_pow, hD.τt, mul_pow]

theorem twistedConj_sub_self_eq_pow_smul (hD : IsAdicThickening B σ τ θ t j ℓ) (κ : ℕ) (P : GL (Fin n) B)
    (Z : Matrix (Fin n) (Fin n) B) (hP : P.val = 1 + t ^ κ • Z) (V : Γ p → Matrix (Fin n) (Fin n) B)
    (g : Γ p) : cj τ P V g - V g =
      t ^ κ • (j (epsL g) ^ κ • (V g * Z.map (τ g)) - Z * cj τ P V g) := by
  have e := mul_twistedConj_eq (τ := τ) P V g
  rw [hP, map_ad, map_one', matrix_map_ringHom_smul, tau_t_pow_eq hD, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, mul_smul] at e
  linear_combination (norm := module) e

theorem map_theta_eq_of_matrixDivisibleBy_sub (hD : IsAdicThickening B σ τ θ t j ℓ) {X Y : Matrix (Fin n) (Fin n) B} (h : MatrixDivisibleBy₂ t (X - Y)) :
    X.map θ = Y.map θ := by
  ext i k
  obtain ⟨c, hc⟩ := matrixDivisibleBy_iff.1 h i k
  have := (hD.ker (X i k - Y i k)).2 ⟨c, by simpa using hc⟩
  simpa [sub_eq_zero] using this

theorem matrixDivisibleBy_sub_of_map_theta_eq (hD : IsAdicThickening B σ τ θ t j ℓ) {X Y : Matrix (Fin n) (Fin n) B}
    (h : X.map θ = Y.map θ) : MatrixDivisibleBy₂ t (X - Y) := matrixDivisibleBy_iff.2 fun i k => by
  have := congrFun (congrFun h i) k
  refine (hD.ker _).1 ?_
  simpa [sub_eq_zero] using this

theorem map_theta_twistedConj (hD : IsAdicThickening B σ τ θ t j ℓ) {κ : ℕ} (hκ : 1 ≤ κ) (P : GL (Fin n) B)
    (Z : Matrix (Fin n) (Fin n) B) (hP : P.val = 1 + t ^ κ • Z) (V : Γ p → Matrix (Fin n) (Fin n) B)
    (g : Γ p) : (cj τ P V g).map θ = (V g).map θ := by
  refine map_theta_eq_of_matrixDivisibleBy_sub hD (matrixDivisibleBy_of_dvd (dvd_pow_self t (show κ ≠ 0 by omega)) ?_)
  rw [twistedConj_sub_self_eq_pow_smul hD κ P Z hP]
  exact matrixDivisibleBy_smul_self _ _

theorem map_theta_twist_first_order_term (hD : IsAdicThickening B σ τ θ t j ℓ) {κ : ℕ} (Z : Matrix (Fin n) (Fin n) B)
    (V V' : Matrix (Fin n) (Fin n) B) (g : Γ p) :
    (j (epsL g) ^ κ • (V * Z.map (τ g)) - Z * V').map θ =
      (chU Λ g : Λ) ^ κ • (V.map θ * (Z.map θ).map (σ g)) - Z.map θ * V'.map θ := by
  rw [matrix_map_ringHom_sub, matrix_map_ringHom_smul, map_pow, th_eps hD, Matrix.map_mul, Matrix.map_mul, map_th_tau hD]

theorem Md_cj_sub_cj (hD : IsAdicThickening B σ τ θ t j ℓ) (κ : ℕ) (M M' : GL (Fin n) B)
    (h : MatrixDivisibleBy₂ (t ^ κ) (M.val - M'.val)) (V : Γ p → Matrix (Fin n) (Fin n) B) (g : Γ p) :
    MatrixDivisibleBy₂ (t ^ κ) (cj τ M V g - cj τ M' V g) := by
  have e1 : M⁻¹.val - M'⁻¹.val = M⁻¹.val * (-(M.val - M'.val)) * M'⁻¹.val := by
    rw [neg_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, P_mul_inv, Matrix.mul_one,
      P_inv_mul, Matrix.one_mul]
  have e2 : cj τ M V g - cj τ M' V g = (M⁻¹.val - M'⁻¹.val) * V g * M.val.map (τ g) +
      M'⁻¹.val * V g * (M.val - M'.val).map (τ g) := by
    rw [matrix_map_ringHom_sub, cj, cj, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have h1 : MatrixDivisibleBy₂ (t ^ κ) (-(M.val - M'.val)) := by
    rw [← zero_sub]; exact matrixDivisibleBy_sub (matrixDivisibleBy_zero _) h
  rw [e2, e1]
  refine matrixDivisibleBy_add (matrixDivisibleBy_mul_right _ (matrixDivisibleBy_mul_right _ (matrixDivisibleBy_mul_right _ (matrixDivisibleBy_mul_left _ h1)))) (matrixDivisibleBy_mul_left _ ?_)
  exact matrixDivisibleBy_map _ ⟨_, tau_t_pow_eq hD g κ⟩ h

theorem cyc_fix (hD : IsAdicThickening B σ τ θ t j ℓ) {V : Γ p → Matrix (Fin n) (Fin n) B} (hV : IsContinuousMatrixOneCocycle τ H V)
    {κ : ℕ} (hi : ∀ h ∈ CyclotomicKernelSubgroup₃ H, MatrixDivisibleBy₂ (t ^ κ) (V h - 1)) {g h : Γ p} (hg : g ∈ H) (hh : h ∈ CyclotomicKernelSubgroup₃ H) :
    MatrixDivisibleBy₂ (t ^ κ) ((V g).map (τ h) - V g) := by
  have h0 := conj_mem hg hh
  have e : V (h * g) = V (g * (g⁻¹ * h * g)) := by congr 1; group
  rw [hV.mul h (cyclotomicKernelSubgroup_le H hh) g hg, hV.mul g hg _ (cyclotomicKernelSubgroup_le H h0)] at e
  have e2 : (V g).map (τ h) - V g = -((V h - 1) * (V g).map (τ h)) +
      V g * (V (g⁻¹ * h * g) - 1).map (τ g) := by
    rw [matrix_map_ringHom_sub, map_one', Matrix.mul_sub, ← e, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  rw [e2]
  refine matrixDivisibleBy_add ?_ (matrixDivisibleBy_mul_left _ (matrixDivisibleBy_map _ ⟨_, tau_t_pow_eq hD g κ⟩ (hi _ h0)))
  rw [← zero_sub]
  exact matrixDivisibleBy_sub (matrixDivisibleBy_zero _) (matrixDivisibleBy_mul_right _ (hi h hh))

end TwistedCocycleCyclotomicFixed
end
end PhiModuleTheory.T
end
