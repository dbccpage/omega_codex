import Gln.GaussianModel.SteinbergRankThree.Adic.Douglas
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.Sites

noncomputable section

namespace SteinbergRankThree.Bop
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {a b e u v : Bop K} {θ θ' t : ℝ} {S : Set Site}

protected def len (a : Bop K) (θ : ℝ) : ℝ := len a.lattice (ball θ)

protected theorem len_nonneg (a : Bop K) (θ) : 0 ≤ a.len θ := len_nonneg ..

theorem len_add_le (a b : Bop K) (θ) : (a + b).len θ ≤ a.len θ + b.len θ :=
  have := a.lattice_within
  have := b.lattice_within
  (len_mono_left (lattice_add_le a b) (ball θ)).trans (len_sup_le a.lattice b.lattice (ball θ))

theorem lattice_power_mul (t) (a : Bop K) : (power K t * a).lattice = twist t a.lattice := by simp [lattice_mul]

theorem len_power_mul (a : Bop K) (t θ) : (power K t * a).len (t + θ) = a.len θ := by
  have := a.lattice_within
  rw [Bop.len, lattice_power_mul, ← twist_ball, len_twist t a.lattice (ball θ)]; rfl

theorem tendsto_len (a : Bop K) : Tendsto (fun θ => a.len θ / θ) atTop (𝓝 a.rank) := by
  simpa only [span_lattice, Bop.len, rank] using tendsto_len_div_atTop a.lattice a.lattice_within

theorem len_mul (u a : Bop K) (θ) : (u * a).len θ = len a.lattice ((val u).submodulePreimage (ball θ)) := by
  rw [Bop.len, lattice_mul, len_act_eq _ _ _ ((u.act_within a.lattice_within).trans (ball_within_ball ..))]

variable [Datum]

theorem ball_le_preact (h : ‖u‖ ≤ 1) (θ) : ball θ ≤ (val u).submodulePreimage (ball θ) := by
  simpa [act_le_iff] using Divisible.act_le (norm_le_one_iff.1 h) θ

theorem lattice_mul_le_left (h : ‖v‖ ≤ 1) (a : Bop K) : (a * v).lattice ≤ a.lattice := lattice_le_iff.2 ⟨v, h, rfl⟩

theorem len_mul_le_right (h : ‖u‖ ≤ 1) (a : Bop K) (θ) : (u * a).len θ ≤ a.len θ :=
  have := a.lattice_within
  (len_mul ..).trans_le (len_mono_right a.lattice (ball_le_preact h θ))

theorem len_mul_le_left (h : ‖v‖ ≤ 1) (a : Bop K) (θ) : (a * v).len θ ≤ a.len θ :=
  have := a.lattice_within
  len_mono_left (lattice_mul_le_left h a) (ball θ)

theorem len_le_rank (h : ‖a‖ ≤ (ℓ : ℝ) ^ (-t)) (l : t ≤ θ) : a.len θ ≤ (θ - t) * a.rank := by
  rw [rank, ← span_lattice]
  exact len_le_mul_rk (sub_nonneg.2 l) (((twist (θ - t)).mono (norm_le_iff.1 h)).trans (by simp))

theorem len_congr (h : ‖a - b‖ ≤ (ℓ : ℝ) ^ (-θ)) : a.len θ = b.len θ := by
  have k (a b : Bop K) (h : ‖a - b‖ ≤ (ℓ : ℝ) ^ (-θ)) : a.len θ ≤ b.len θ := by
    have := len_add_le (a - b) b θ
    grw [len_le_rank h le_rfl] at this; simpa
  exact (k a b h).antisymm (k b a (by rwa [norm_sub_rev]))

theorem len_idem (n : ‖e‖ ≤ 1) (h : e * e = e) (p : 0 ≤ θ) : e.len θ = θ * e.rank := by
  have n' : ‖1 - e‖ ≤ 1 := norm_le_one_iff.2 (Divisible.one.sub (norm_le_one_iff.1 n))
  have x := len_le_rank (a := e) (t := 0) (by simpa) p
  have y := len_le_rank (a := 1 - e) (t := 0) (by simpa) p
  have z := len_add_le e (1 - e) θ
  rw [add_sub_cancel, Bop.len, lattice_one, len_ball_ball p] at z
  simp [rank_one_sub h] at x y z; linarith

theorem len_idem_mul (n : ‖e‖ ≤ 1) (h : e * e = e) (o : e.On S) (k : a.On Sᶜ) (θ) : (e * a).len θ = e.rank * a.len θ := by
  have := len_act_pow (α := Unit) (J := ball θ) (e := val e) k.lattice (by sites) (a.lattice_within.trans (ball_within_ball ..))
    (by rwa [compl_compl]) (norm_le_one_iff.1 n) (by rw [← map_mul, h])
  simpa [Bop.len, lattice_mul, rank] using this

theorem len_frobenius (h : ‖u‖ ≤ 1) (k : ‖v‖ ≤ 1) (a : Bop K) (θ) : (u * a).len θ + (a * v).len θ ≤ a.len θ + (u * a * v).len θ := by
  have e (a : Bop K) : a.len θ = (u * a).len θ + len (a.lattice ⊓ (val u).submodulePreimage (ball θ)) (ball θ) := by
    have := a.lattice_within
    rw [len_mul]; exact len_eq_of_le_right a.lattice (ball_le_preact h θ)
  have := a.lattice_within
  rw [mul_assoc]
  linarith [e a, e (a * v), len_mono_left (inf_le_inf_right ((val u).submodulePreimage (ball θ)) (lattice_mul_le_left k a)) (ball θ)]

theorem sub_len_le {e' : Bop K} {c : ℕ} (p : 0 ≤ θ) (n : ‖e‖ ≤ 1 ∧ ‖e'‖ ≤ 1 ∧ ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖u‖ ≤ 1) (nv : ‖v‖ ≤ (ℓ : ℝ) ^ c)
    (h : e * e = e ∧ e' * e' = e' ∧ u * e = u ∧ e * a = a ∧ b * e' = b) (i : ‖u * v - e'‖ ≤ (ℓ : ℝ) ^ (-θ))
    (d : ‖b * u - u * a‖ ≤ (ℓ : ℝ) ^ (-(c + θ))) : θ * e'.rank - b.len θ ≤ (c + θ) * e.rank - a.len (c + θ) := by
  obtain ⟨ne, ne', na, nb, nu⟩ := n
  have x := len_frobenius nu na e (c + θ)
  have y := len_frobenius nb (v := (power K c).1 * v) (by grw [norm_mul_le, nv]; simp [inv_mul_le_one]) u (c + θ)
  have k : (b * u * v).len θ = (b * e').len θ := len_congr (by grw [mul_assoc, ← mul_sub, norm_mul_le, nb, i, one_mul])
  rw [← ((on_power ∅ c).central _).left_comm, ← ((on_power ∅ c).central _).left_comm, len_power_mul, len_power_mul, len_congr d, len_congr i, k,
    len_idem ne' h.2.1 p] at y
  rw [len_idem ne h.1 (by positivity)] at x
  simp only [h] at x y; linarith

theorem sum_len_le {α : Type} (s : Finset α) (w : α → ℕ) {u v : α → Bop K} (h : ∀ x, ‖u x‖ ≤ 1) (k : ∀ x, ‖v x‖ ≤ 1)
    (z : ∀ x y, x ≠ y → w x ≤ w y → u x * a * v y = 0) (θ) : ∑ x ∈ s, (u x * a * v x).len θ ≤ a.len θ := by
  classical
  have l (s : Finset α) : (s.sup fun x => (a * v x).lattice) ≤ a.lattice := Finset.sup_le fun x _ => lattice_mul_le_left (k x) a
  have := a.lattice_within
  refine le_trans ?_ (len_mono_left (l s) (ball θ))
  induction s using Finset.induction_on_min_value w with
  | empty => simp
  | insert x s n m ih =>
    have := l s
    have := (a * v x).lattice_within
    rw [Finset.sum_insert n, Finset.sup_insert, len_sup_eq (a * v x).lattice (s.sup fun x => (a * v x).lattice) (ball θ), mul_assoc, len_mul]
    refine add_le_add (len_mono_right _ (sup_le (Finset.sup_le fun y c => act_le_iff.1 ?_) (ball_le_preact (h x) θ))) ih
    rw [← lattice_mul, ← mul_assoc, z x y (by grind) (m y c)]; simp

theorem exists_inverse (c : S.Countable) (o : a.On Sᶜ) {ε : ℝ} (p : 0 < ε) : ∃ b : Bop K, b.On Sᶜ ∧ (1 - b * a).rank ≤ 1 - a.rank + ε := by
  suffices ∃ b : Bop K, (1 - b * a).rank ≤ 1 - a.rank + ε by
    obtain ⟨b, h⟩ := this
    obtain ⟨g, e, k⟩ := exists_perm_off c (fun _ : Unit => a) (fun _ => o) fun _ : Unit => b
    exact ⟨_, k (), by rwa [← rank_perm g, smul_sub, smul_mul', smul_one, e ()] at h⟩
  obtain ⟨t, h⟩ := ((tendsto_lead_atTop a.lattice).eventually_const_lt (sub_lt_self _ p)).exists
  obtain ⟨X, l, r⟩ := exists_lat_le_lead t a.lattice
  obtain ⟨e, n, i, rfl⟩ := exists_proj X
  have : e.lattice ≤ lat (val e).range := le_inf (span_le_iff.1 (span_lattice e).le) (norm_le_one_iff.1 n)
  obtain ⟨b, -, k⟩ := lattice_le_iff.1 ((lattice_power_mul t e).trans_le (((twist t).mono this).trans l))
  obtain ⟨b, k⟩ : ∃ b, a * b = e := ⟨b * ↑(power K t)⁻¹, by rw [← mul_assoc, ← k, (on_power ∅ t).central e, Units.mul_inv_cancel_right]⟩
  have x : b * e * a * (b * e * a) = b * e * a := by
    rw [show b * e * a * (b * e * a) = b * (e * (a * b) * e) * a by simp only [mul_assoc], k, i, i]
  have y : a * (b * e * a) * b = e := by rw [show a * (b * e * a) * b = a * b * e * (a * b) by simp only [mul_assoc], k, i, i]
  have z := (rank_mul_le_left (a * (b * e * a)) b).trans (rank_mul_le_right ..)
  have h : a.rank - ε < e.rank := by simpa [← r, rank] using h
  exact ⟨b * e, by rw [rank_one_sub x]; rw [y] at z; linarith⟩

structure IsSize (φ : Bop K → ℝ) : Prop where
  nonneg (a : Bop K) : 0 ≤ φ a
  mul_le {u v : Bop K} (a : Bop K) : ‖u‖ ≤ 1 → ‖v‖ ≤ 1 → φ (u * a * v) ≤ φ a
  idem_mul {e a : Bop K} {S : Set Site} : ‖e‖ ≤ 1 → e * e = e → e.On S → a.On Sᶜ → φ (e * a) = e.rank * φ a

theorem IsSize.zero {φ : Bop K → ℝ} (h : IsSize φ) : φ 0 = 0 := by simpa using @h.idem_mul 0 0 ∅

theorem isSize_len (θ) : IsSize fun a : Bop K => a.len θ :=
  ⟨(·.len_nonneg θ), fun a h k => (len_mul_le_left k ..).trans (len_mul_le_right h a θ), fun n h o k => len_idem_mul n h o k θ⟩

theorem isSize_rank : IsSize fun a : Bop K => a.rank :=
  ⟨rank_nonneg, fun _ _ _ => (rank_mul_le_left ..).trans (rank_mul_le_right ..), fun _ _ o k => o.rank_mul k disjoint_compl_right⟩

end SteinbergRankThree.Bop
