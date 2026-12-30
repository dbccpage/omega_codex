import Gln.GaussianModel.RankTwo.Planes.Polynomials.Jets

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Filter Polynomial Finset Topology
open GaussianFoundations.Motives (Qbar)
attribute [local irreducible] modByMonic divByMonic
variable {τ : Scale} {κ κ' : Type} [Finite κ] [Finite κ'] {R : (τ → Qbar) → Prop} {Q : Width τ} {v ε : ℝ} {z w : Qbar} {g h : Matrix (Fin 2) (Fin 2) Qbar}
  {n : ℕ} {f f' : Qbar[X]}

def moebiusPoly (g : Matrix (Fin 2) (Fin 2) Qbar) (n : ℕ) (f : Qbar[X]) : Qbar[X] :=
  ∑ j ∈ range (n + 1), C (f.coeff j) * ((C (g 0 0) * X + C (g 0 1)) ^ j * (C (g 1 0) * X + C (g 1 1)) ^ (n - j))

namespace moebiusPoly

theorem natDegree_le : (moebiusPoly g n f).natDegree ≤ n := natDegree_sum_le_of_forall_le _ _ fun _ m => (natDegree_C_mul_le ..).trans
  ((natDegree_mul_le_of_le (natDegree_pow_le_of_le _ natDegree_linear_le) (natDegree_pow_le_of_le _ natDegree_linear_le)).trans (by grind))

theorem eval_eq (l : f.natDegree ≤ n) (d : g 1 0 * z + g 1 1 ≠ 0) :
    (moebiusPoly g n f).eval z = (g 1 0 * z + g 1 1) ^ n * f.eval ((g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1)) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le l), moebiusPoly, eval_finsetSum, mul_sum]
  refine sum_congr rfl fun j m => ?_
  rw [← pow_sub_mul_pow (_ + _ : Qbar) (mem_range_succ_iff.1 m)]
  simp only [eval_mul, eval_pow, eval_add, eval_C, eval_X, div_pow]
  generalize g 1 0 * z + g 1 1 = u at d; field

theorem ext (d : g.det ≠ 0) (d' : h.det ≠ 0) (e : ∀ z, g 1 0 * z + g 1 1 ≠ 0 → h 1 0 * z + h 1 1 ≠ 0 → f.eval z = f'.eval z) : f = f' := by
  have k {g : Matrix (Fin 2) (Fin 2) Qbar} (d : g.det ≠ 0) : ∀ᶠ z in cofinite, g 1 0 * z + g 1 1 ≠ 0 :=
    (eventually_cofinite_ne (-g 1 1 / g 1 0)).mono fun z n e => by rw [Matrix.det_fin_two] at d; grind
  exact eq_of_infinite_eval_eq _ _ (frequently_cofinite_iff_infinite.1 (((k d).and (k d')).mono fun z h => e z h.1 h.2).frequently)

theorem one (l : f.natDegree ≤ n) : moebiusPoly 1 n f = f := Polynomial.funext fun z => by rw [eval_eq l] <;> simp

theorem comp (l : f.natDegree ≤ n) (d : g.det ≠ 0) (d' : h.det ≠ 0) : moebiusPoly g n (moebiusPoly h n f) = moebiusPoly (h * g) n f := by
  refine ext (h := h * g) d (by simp [d, d']) fun z a b => ?_
  have e k : h k 0 * ((g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1)) + h k 1 = ((h * g) k 0 * z + (h * g) k 1) / (g 1 0 * z + g 1 1) := by
    rw [eq_div_iff a, add_mul, mul_assoc, div_mul_cancel₀ _ a]; simp only [Matrix.mul_apply, Fin.sum_univ_two]; ring
  rw [eval_eq natDegree_le a, eval_eq l b, eval_eq l (e 1 ▸ div_ne_zero b a), e, e, div_div_div_cancel_right₀ a, ← mul_assoc, ← mul_pow, mul_div_cancel₀ _ a]

theorem dvd {k : ℕ} (l : f.natDegree ≤ n) (d : g.det ≠ 0) (e : g 0 0 * z + g 0 1 = w * (g 1 0 * z + g 1 1)) (h : (X - C w) ^ k ∣ f) :
    (X - C z) ^ k ∣ moebiusPoly g n f := by
  have t : moebiusPoly g n f = moebiusPoly !![g 0 0 - w * g 1 0, g 0 1 - w * g 1 1; g 1 0, g 1 1] n (taylor w f) := ext d d fun z a _ => by
    rw [eval_eq l a, eval_eq (by rwa [natDegree_taylor]) (by simpa), taylor_eval, div_add' _ _ _ (by simpa)]
    simp only [Matrix.of_apply, Matrix.cons_val]; ring_nf
  have o : X ^ k ∣ taylor w f := by obtain ⟨q, rfl⟩ := h; simp [taylor_apply]
  rw [t]
  refine dvd_sum fun j _ => (lt_or_ge j k).elim (fun l => by simp [X_pow_dvd_iff.1 o j l]) fun l =>
    ((pow_dvd_pow_of_dvd_of_le (dvd_iff_isRoot.2 ?_) l).mul_right _).mul_left _
  simp; linear_combination e

end moebiusPoly

theorem IsOper.moebius [PolyClosed R] {n : τ → ℕ} (p : ∀ a b, Powers R (g a b)) (s : Short n) : IsOper R fun i => moebiusPoly g (n i) :=
  have m a := add_mem (mul_mem (p a 0).mem X_mem_powerRing) (p a 1).mem
  ⟨fun _ => ⟨by simp [moebiusPoly, add_mul, sum_add_distrib], by simp [moebiusPoly, smul_eq_C_mul, mul_sum, mul_assoc]⟩,
    fun h => .sum s fun j k => .mul (.const (h.2 j)) ((m 0 k).mul (m 1 (s.mono (.of_forall fun _ => Nat.sub_le ..))))⟩

namespace Acts
variable {L : Lin} (𝒜 : Acts Q R L) {x : κ → L.M} {Y : L.Sub Unit}

variable (κ) in
def moebius (v : ℝ) (g : Matrix (Fin 2) (Fin 2) Qbar) : L.Map κ κ := 𝒜.oper κ κ fun i => moebiusPoly g (Q.len v i)

variable [PolyClosed R] [Q.Linear] [Ranked L]

theorem ratio_len_succ (o : 0 ≤ v) : Q.Ratio (fun i => Q.len v i + 1) v := by simpa only [add_zero] using Q.ratio_add (Q.ratio_len o) (Q.ratio_const 1)

theorem natDegree_le_of_lt (l : f.degree < (n + 1 : ℕ)) : f.natDegree ≤ n := natDegree_le_iff_coeff_eq_zero.2 ((degree_lt_iff_coeff_zero ..).1 l)

theorem degree_moebius_lt : (moebiusPoly g n f).degree < (n + 1 : ℕ) := degree_le_natDegree.trans_lt (Nat.cast_lt.2 (Nat.lt_succ_of_le moebiusPoly.natDegree_le))

theorem moebius_one (o : 0 ≤ v) (m : x ∈ 𝒜.polys κ v) : 𝒜.moebius κ v 1 x = x :=
  (𝒜.oper_congr_on (.moebius (g := 1) (by simp) (Q.short_len v)) .id m (ratio_len_succ o) (.of_forall fun _ _ l => moebiusPoly.one (natDegree_le_of_lt l))).trans (by simp)

variable (p : ∀ a b, Powers R (g a b)) (o : 0 ≤ v)
include p o

theorem moebius_mem_polys (m : x ∈ 𝒜.polys κ v) : 𝒜.moebius κ v g x ∈ 𝒜.polys κ v :=
  𝒜.oper_mem_polys (.moebius p (Q.short_len v)) m (ratio_len_succ o) (ratio_len_succ o) (.of_forall fun _ _ _ => degree_moebius_lt)

variable (l : v ≤ Nat.card κ)
include l

theorem oper_moebius {T} (t : IsOper R T) (m : x ∈ 𝒜.polys κ v) :
    𝒜.oper κ κ' T (𝒜.moebius κ v g x) = 𝒜.oper κ κ' (fun i f => T i (moebiusPoly g (Q.len v i) f)) x :=
  𝒜.oper_oper_on t (.moebius p (Q.short_len v)) m (ratio_len_succ o) (ratio_len_succ o) (.of_forall fun _ _ _ => degree_moebius_lt) l

theorem moebius_moebius (p' : ∀ a b, Powers R (h a b)) (d : g.det ≠ 0) (d' : h.det ≠ 0) (m : x ∈ 𝒜.polys κ v) :
    𝒜.moebius κ v h (𝒜.moebius κ v g x) = 𝒜.moebius κ v (g * h) x := by
  have s := Q.short_len v
  rw [moebius, 𝒜.oper_moebius p o l (.moebius p' s) m]
  exact 𝒜.oper_congr_on ((IsOper.moebius p' s).comp (.moebius p s))
    (.moebius (fun a b => by rw [Matrix.mul_apply, Fin.sum_univ_two]; exact ((p ..).mul (p' ..)).add ((p ..).mul (p' ..))) s) m (ratio_len_succ o)
    (.of_forall fun _ _ l => moebiusPoly.comp (natDegree_le_of_lt l) d' d)

theorem moebius_inv (p' : ∀ a b, Powers R (h a b)) (i : g * h = 1) (m : x ∈ 𝒜.polys κ v) : 𝒜.moebius κ v h (𝒜.moebius κ v g x) = x := by
  rw [𝒜.moebius_moebius p o l p' (Matrix.det_ne_zero_of_right_inverse i) (Matrix.det_ne_zero_of_left_inverse i) m, i, 𝒜.moebius_one o m]

variable (pz : Powers R z) (pw : Powers R w) (e : g 0 0 * z + g 0 1 = w * (g 1 0 * z + g 1 1)) (o' : 0 ≤ ε)
include pz pw e o'

theorem jet_moebius (d : g.det ≠ 0) (m : x ∈ 𝒜.polys κ v) : 𝒜.jet κ z ε (𝒜.moebius κ v g (𝒜.rem κ (Q.root w ε) x)) = 𝒜.jet κ z ε (𝒜.moebius κ v g x) := by
  have q : IsMonic R Q _ _ := .root pw o'
  have a := IsOper.moebius p (Q.short_len v)
  have j := IsOper.jet pz (Q.len ε)
  have k : 𝒜.rem κ _ x ∈ _ := 𝒜.oper_mem_of_le q.rem (fun _ _ => degree_modByMonic_le_left) o m
  rw [jet, 𝒜.oper_moebius p o l j k, 𝒜.oper_moebius p o l j m, 𝒜.oper_rem (j.comp a) q]
  refine 𝒜.oper_congr_on ((j.comp a).comp q.rem) (j.comp a) m (ratio_len_succ o) (.of_forall fun i f l => ?_)
  replace l := natDegree_le_of_lt l
  have h := moebiusPoly.dvd ((natDegree_sub_le ..).trans (max_le (natDegree_modByMonic_le_left.trans l) l)) d e (dvd_modByMonic_sub f ((X - C w) ^ Q.len ε i))
  rw [(a.1 i).map_sub] at h
  rw [(taylor_div_mod ..).2, (taylor_div_mod ..).2, Width.root, modByMonic_eq_of_dvd_sub ((monic_X_sub_C z).pow _) h]

theorem jet_moebius_mem (d : g.det ≠ 0) (m : x ∈ 𝒜.polys κ v) (s : 𝒜.Stable Y) (k : 𝒜.jet κ w ε x ∈ Y.pow κ) : 𝒜.jet κ z ε (𝒜.moebius κ v g x) ∈ Y.pow κ := by
  rw [← 𝒜.jet_moebius p o l pz pw e o' d m]
  exact 𝒜.jet_mem pz ε s (𝒜.oper_mem (.moebius p (Q.short_len v)) s ((𝒜.jet_mem_iff pw o' s).1 k))

theorem jet_moebius_mem_iff (p' : ∀ a b, Powers R (h a b)) (i : g * h = 1) (m : x ∈ 𝒜.polys κ v) (s : 𝒜.Stable Y) :
    𝒜.jet κ z ε (𝒜.moebius κ v g x) ∈ Y.pow κ ↔ 𝒜.jet κ w ε x ∈ Y.pow κ := by
  refine ⟨fun k => ?_, 𝒜.jet_moebius_mem p o l pz pw e o' (Matrix.det_ne_zero_of_right_inverse i) m s⟩
  rw [← 𝒜.moebius_inv p o l p' i m]
  refine 𝒜.jet_moebius_mem p' o l pw pz ?_ o' (Matrix.det_ne_zero_of_left_inverse i) (𝒜.moebius_mem_polys p o m) s k
  have j := mul_eq_one_comm.1 i
  simp [← Matrix.ext_iff, Matrix.mul_apply] at j
  clear * - j e; grind

theorem image_moebius_kernel (p' : ∀ a b, Powers R (h a b)) (i : g * h = 1) : (𝒜.moebius κ v g).image (𝒜.kernel κ v w ε) = 𝒜.kernel κ v z ε := by
  have k x m := 𝒜.jet_moebius_mem_iff (x := x) p o l pz pw e o' p' i m (Class.bot _)
  ext x; simp only [kernel, Lin.Map.mem_image, Lin.Sub.mem_inf, Lin.Map.mem_preimage, Lin.Sub.mem_bot, mem_bot_pow] at k ⊢
  refine ⟨by rintro ⟨y, m, rfl⟩; exact ⟨𝒜.moebius_mem_polys p o m.1, (k y m.1).2 m.2⟩, fun m => ?_⟩
  have a := 𝒜.moebius_mem_polys p' o m.1
  have b := 𝒜.moebius_inv p' o l p (mul_eq_one_comm.1 i) m.1
  exact ⟨_, ⟨a, (k _ a).1 (by rw [b, m.2])⟩, b⟩

end Acts
end RankTwoForms.Planes
