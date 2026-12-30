import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.FlatFields.OptimalConstant
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.FlatFields.QuotientSystems
import Gln.GaussianModel.MaassForms.RichFields.SubspaceComparison

noncomputable section
namespace SteinbergForms.Absolute.Flat
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology

theorem exists_steady {f : ℕ → ℕ → ℝ} (a : ∀ j t, f j t ≤ f (j + 1) t) (b : ∀ j t, f j t ≤ f (j + 1) (t + 1)) (pos : 0 < f 0 0)
    (slow : ∀ r : ℝ, 1 < r → ∃ C, ∀ j t, t ≤ j → f j t ≤ C * r ^ j) (N : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∃ j t, ∃ u > 0, ∀ n ≤ N, u ≤ f j (t + n) ∧ f (j + 1) (t + n) ≤ (1 + ε) * u := by
  have cone {j t j' t'} (l : t ≤ t') (l' : j + t' ≤ j' + t) : f j t ≤ f j' t' := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le l
    exact (monotone_nat_of_le_succ (f := fun n => f (j + n) (t + n)) (fun _ => b ..) n.zero_le).trans
      (monotone_nat_of_le_succ (f := (f · (t + n))) (fun _ => a ..) (by omega))
  obtain ⟨m, h⟩ : ∃ m, f ((2 * N + 1) * (m + 1)) (N * (m + 1)) ≤ (1 + ε) * f ((2 * N + 1) * m) (N * m) := by
    by_contra! h
    have low (m) : (1 + ε) ^ m * f 0 0 ≤ f ((2 * N + 1) * m) (N * m) := by
      induction m with
      | zero => simp
      | succ m l => exact le_trans (by grw [← l, pow_succ', mul_assoc]) (h m).le
    obtain ⟨r, s, l : 1 < r⟩ := ((((continuous_pow (2 * N + 1)).tendsto' (1 : ℝ) 1 (by simp)).eventually_lt_const (lt_add_of_pos_right 1 e)).filter_mono
      (nhdsWithin_le_nhds (s := .Ioi 1)) |>.and self_mem_nhdsWithin).exists
    obtain ⟨C, c⟩ := slow r l
    have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one (by positivity)).2 s)).const_mul C
    refine pos.not_ge (ge_of_tendsto' (mul_zero C ▸ t) fun m => ?_)
    rw [div_pow, ← mul_div_assoc, le_div_iff₀' (by positivity), ← pow_mul]; exact (low m).trans (c _ _ (by nlinarith))
  exact ⟨(2 * N + 1) * m + N, N * m, f ((2 * N + 1) * m) (N * m), pos.trans_le (cone (by simp) (by nlinarith)),
    fun n l => ⟨cone (by simp) (by omega), (cone (by nlinarith) (by nlinarith)).trans h⟩⟩

variable {K : Lin} [Tensor K] {ι : Type} [Finite ι] {k : SubField K} {H : Set Site} {A P T : K.Sub Unit} {ε : ℝ}

theorem exists_perm_pair (i : Indep P A) {g h} (i' : Indep (perm g P) (perm h A)) : ∃ σ, perm σ P = perm g P ∧ perm σ A = perm h A := by
  have i' := i'.perm g⁻¹
  simp only [← perm_mul, inv_mul_cancel, perm_one] at i'
  obtain ⟨S, U, cS, cU, d, o, a⟩ := i.exists_countable
  obtain ⟨V, o', a'⟩ := i'
  obtain ⟨σ, x, y⟩ := Site.exists_glue₂ (cS.mono (Set.inter_subset_left (t := V))) (cU.mono (Set.inter_subset_left (t := ⇑(g⁻¹ * h) ⁻¹' Vᶜ))) 1 (g⁻¹ * h)
    (d.mono Set.inter_subset_left Set.inter_subset_left) (disjoint_compl_right (a := V) |>.mono (by simp) (Set.image_subset_iff.2 Set.inter_subset_right))
  exact ⟨g * σ, by rw [perm_mul, On.fixed (On.inter o o') x], by rw [perm_mul, On.congr (On.inter a (on_perm.1 a')) y, ← perm_mul, mul_inv_cancel_left]⟩

theorem exists_spread {S : Set Site} (c : S.Countable) : ∃ g, Spread g S := by
  obtain ⟨g, h, -⟩ := exists_copies ℕ Set.countable_empty c Set.countable_empty (by simp)
  exact ⟨g, by cases h; assumption⟩

theorem exists_into {S : Set Site} (c : S.Countable) (big : H.Infinite) : ∃ g : Equiv.Perm Site, g '' S ⊆ H := by
  obtain ⟨f, i⟩ := Set.countable_iff_exists_injOn.1 c
  obtain ⟨g, e⟩ := Site.exists_extend c ((Subtype.val_injective.comp big.natEmbedding.injective).comp_injOn i)
  exact ⟨g, Set.image_subset_iff.2 fun s m => by simp [e s m]⟩

variable [ValuedField K] [IsConst k]

theorem exists_system (big : H.Infinite) {s : Finset (K.Sub Unit)} (slow : ∀ A ∈ s, Slow k A) (m : T ∈ s) (sh : Shifts k T) (q : Ratio) (N : ℕ) (e : 0 < ε) :
    ∃ P, On H P ∧ ∃ p > 0, ∃ u > 0, ∀ n ≤ N, u ≤ value k q P (p / q.val ^ n) ∧
      ∀ A ∈ s, On Hᶜ A → value k q (P ⊔ A) (p / q.val ^ n) ≤ (1 - rk A) * ((1 + ε) * u) := by
  obtain ⟨S, B, b, dvd⟩ := exists_multiple s slow
  obtain ⟨g, sp⟩ : ∃ g, Spread g S := exists_spread b.countable
  have q0 := q.pos; have u0 := q.unit_pos
  have pos (j) : 0 < 1 - rk (power g B j) := sp.rk_power b.on j ▸ pow_pos (sub_pos.2 b.proper) j
  let U (P : K.Sub Unit) (t : ℕ) := value k q P (q.unit⁻¹ / q.val ^ t) / (1 - rk P)
  have cork {P A : K.Sub Unit} (i : Indep P A) : 1 - rk (P ⊔ A) = (1 - rk A) * (1 - rk P) := by rw [i.rk_sup]; ring
  have of_le {P A : K.Sub Unit} (i : Indep P A) (h : 0 < 1 - rk (P ⊔ A)) {t t'}
      (l : (1 - rk A) * value k q P (q.unit⁻¹ / q.val ^ t) ≤ value k q (P ⊔ A) (q.unit⁻¹ / q.val ^ t')) : U P t ≤ U (P ⊔ A) t' := by
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right l h.le)
    rw [cork i] at h ⊢; rw [mul_div_mul_left _ _ (left_ne_zero_of_mul h.ne')]
  have mono {P A : K.Sub Unit} (i : Indep P A) (h : 0 < 1 - rk (P ⊔ A)) (t) : U P t ≤ U (P ⊔ A) t :=
    of_le i h (by rw [value_sup (by positivity) i]; exact le_add_of_nonneg_right (mul_nonneg (by positivity) (wt_nonneg ..)))
  have step (j) {A} (m : A ∈ s) : ∃ σ, Indep (power g B j) (perm σ A) ∧ 0 < 1 - rk (power g B j ⊔ perm σ A) ∧
      ∀ t, U (power g B j ⊔ perm σ A) t ≤ U (power g B (j + 1)) t := by
    obtain ⟨σ, C, a, c, i, e⟩ := dvd A m
    have o := on_power b.on g j
    have e : power g B (j + 1) = power g B j ⊔ perm (g j) (perm σ A) ⊔ perm (g j) C := by rw [power_succ, sup_assoc, ← Hom.map_sup, ← e]
    refine ⟨g j * σ, ?_⟩
    rw [perm_mul, e]
    exact ⟨On.indep o (On.image a _) (sp.disjoint j), (e ▸ pos (j + 1)).trans_le (sub_le_sub_left (rk_mono le_sup_left) 1),
      mono ((On.indep o (On.image c _) (sp.disjoint j)).sup_left (i.perm _)) (e ▸ pos (j + 1))⟩
  obtain ⟨j, t, u, up, st⟩ := exists_steady (f := fun j => U (power g B j)) (fun j t => have ⟨_, i, h, l⟩ := step j m; (mono i h t).trans (l t))
    (fun j t => by
      obtain ⟨σ, i, h, l⟩ := step j m
      refine (of_le i h (le_trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (rk_le_one _))) ((sh.perm σ).le_value (by positivity) i))).trans (l _)
      rw [show q.unit⁻¹ / q.val ^ t = q.val * (q.unit⁻¹ / q.val ^ (t + 1)) by field, value_mul]
      exact mul_le_mul_of_nonneg_left (wt_mono le_sup_left le_rfl (by within)) (by positivity))
    (by simp [U, value_bot]) (fun r l => by
      obtain ⟨C, c⟩ := b.growth l
      refine ⟨C + |C|, fun j t le => ?_⟩
      obtain ⟨R, m, -, x, y⟩ := c g sp j
      rw [← sp.rk_power b.on] at x y
      have : q.unit⁻¹ / q.val ^ t * q.unit ≤ 2 ^ j := calc
        _ = q.val⁻¹ ^ t := by rw [inv_pow]; field
        _ ≤ 2 ^ t := by gcongr; exact inv_le_of_inv_le₀ two_pos q.half_le
        _ ≤ _ := pow_le_pow_right₀ one_le_two le
      have z : C ≤ |C| * r ^ j := (le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ l.le))
      refine (div_le_iff₀ (pos j)).2 ((value_le (by positivity) m).trans ?_)
      nlinarith [exc_nonneg R (power g B j), pos j]) N e
  obtain ⟨V, c, o⟩ := exists_on (power g B j)
  obtain ⟨τ, into⟩ := exists_into c big
  refine ⟨perm τ (power g B j), On.mono (On.image o τ) into, q.unit⁻¹ / q.val ^ t, by positivity, _, mul_pos up (pos j), fun n l => ?_⟩
  rw [div_div, ← pow_add, value_perm (by positivity)]
  refine ⟨(le_div_iff₀ (pos j)).1 (st n l).1, fun A m a => ?_⟩
  obtain ⟨σ, i, h, le⟩ := step j m
  obtain ⟨ρ, x, y⟩ := exists_perm_pair i (g := τ) (h := σ⁻¹) (by simpa using On.indep_compl (On.mono (On.image o τ) into) a)
  have := (div_le_iff₀ h).1 ((le _).trans (st n l).2)
  rw [← value_perm (by positivity) ρ, Hom.map_sup, x, y, cork i, ← perm_mul, inv_mul_cancel, perm_one, Emb.rk_eq] at this
  linarith

variable (k H) in
structure Stage where
  q : Ratio
  P : K.Sub Unit
  p : ℝ
  on_P : On H P
  p_pos : 0 < p
  value_pos : 0 < value k q P p

namespace Stage
variable (σ : Stage k H)

def R (n : ℤ) (A : K.Sub Unit := ⊥) : K.Sub Unit := best k σ.q (sub (σ.P ⊔ A)) (σ.p / σ.q.val ^ n)

def unit : ℝ := (1 - σ.q.val) * value k σ.q σ.P σ.p

def w (Y Z : K.Mod ι) : ℝ := σ.p / σ.unit * wt σ.q Y (Z ⊔ sub (σ.P.pow ι))

omit [IsConst k] in
theorem unit_pos : 0 < σ.unit := mul_pos (sub_pos.2 σ.q.lt_one) σ.value_pos

end Stage

theorem exists_stage (big : H.Infinite) {s : Finset (K.Sub Unit)} (slow : ∀ A ∈ s, Slow k A) (off : ∀ A ∈ s, On Hᶜ A) (m : T ∈ s) (sh : Shifts k T)
    (q : Ratio) (N : ℕ) (e : 0 < ε) : ∃ σ : Stage k H, σ.q = q ∧ ∀ n : ℤ, n.natAbs ≤ N →
      σ.w (twist 1 (lat (σ.R n))) (lat (σ.R (n + 1))) ≤ q.val ^ (n + 1) * ε ∧ σ.w (lat (σ.R (n + 1))) (twist 1 (lat (σ.R n))) ≤ q.val ^ (n + 1) * ε ∧
        ∀ A ∈ s, σ.w (lat (σ.R n A)) (lat (σ.R n) ⊔ sub A) ≤ q.val ^ n * ε := by
  have q0 := q.pos; have q1 := sub_pos.2 q.lt_one
  obtain ⟨P, o, p, p0, u, u0, h⟩ := exists_system big slow m sh q (2 * N + 1) (mul_pos e q1)
  replace h (n : ℤ) (a : -N ≤ n) (b : n ≤ N + 1) := (show p / q.val ^ (N + n).toNat = p / q.val ^ N / q.val ^ n by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_add₀ q0.ne', zpow_natCast, div_div]) ▸ h (N + n).toNat (by omega)
  replace p0 : 0 < p / q.val ^ N := by positivity
  generalize p / q.val ^ N = p at h p0
  have v : u ≤ value k q P p := by simpa using (h 0 (by omega) (by omega)).1
  let σ : Stage k H := ⟨q, P, p, o, p0, u0.trans_le v⟩
  have key {Y Z : K.Mod Unit} {n : ℤ} (l : p / q.val ^ n * wt q Y (Z ⊔ sub P) ≤ ε * (1 - q.val) * u) : σ.w Y Z ≤ q.val ^ n * ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀' (by positivity)] at l
    rw [Stage.w, div_mul_eq_mul_div, div_le_iff₀ σ.unit_pos, pow_unit]
    exact l.trans (by grw [v]; simp [σ, Stage.unit, mul_assoc])
  refine ⟨σ, rfl, fun n l => ?_⟩
  obtain ⟨a, a'⟩ := h n (by omega) (by omega)
  obtain ⟨b, b'⟩ := h (n + 1) (by omega) (by omega)
  have c := le_of_mul_le_mul_left ((sh.le_value (by positivity) ⟨H, o, off T m⟩).trans (b' T m (off T m))) (sub_pos.2 (slow T m).choose_spec.proper)
  have e : q.val * (p / q.val ^ (n + 1)) = p / q.val ^ n := by rw [zpow_add_one₀ q0.ne']; field
  have d := value_mul (k := k) (q := q) (P := P) (p := p / q.val ^ (n + 1))
  rw [e] at c d; rw [value] at b
  refine ⟨key ?_, key ?_, fun A m => key ?_⟩ <;> simp only [Stage.R, σ, sup_bot_eq]
  · rw [wt_sup _ _ _ _ (by within) (lat_within_ball ..)] at c; linarith
  · rw [sup_comm, wt_sup _ _ _ _ (lat_within_ball ..) (by within)] at c; linarith
  have := a' A m (off A m)
  rw [value_sup (by positivity) ⟨H, o, off A m⟩] at this
  rw [sup_assoc, ← Hom.map_sup, sup_comm A]
  nlinarith [rk_le_one A, mul_nonneg (rk_nonneg A) (show 0 ≤ ε * (1 - q.val) * u by positivity)]

end SteinbergForms.Absolute.Flat
