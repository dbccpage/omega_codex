import Gln.GaussianModel.QuaternionForms.Ramification.LocalFields.UpperNumbering

noncomputable section
namespace QuaternionForms.Local
open WeilGroup MulAction Subgroup Polynomial Fields
open scoped commutatorElement
variable {p : ℕ} [hp : Fact p.Prime] {J : Subgroup (WeilGroup p)} {θ : WeilGroup p} {e f n : ℕ}

theorem exists_tame (o : IsOpen (J : Set (WeilGroup p))) (le : J ≤ ramificationGroup p 0) (cop : ¬p ∣ e) : ∃ K, OneBreak (up (ramificationGroup p) J) K 1 ∧
    K.relIndex J = e ∧ normalizer (J : Set (WeilGroup p)) ≤ normalizer (K : Set (WeilGroup p)) := by
  have j : Inertial J := ⟨o, le.trans inf_le_left⟩
  have ne : e ≠ 0 := by rintro rfl; simp at cop
  obtain ⟨π, u⟩ := j.exists_uniformiser
  obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq π (Nat.pos_of_ne_zero ne)
  have root (w) (m : w ∈ J) : (w • x) ^ e = x ^ e := by simpa using mem_fixed.1 u.mem w m
  obtain ⟨v, i, -⟩ := j.eisenstein u (x := x) (y := x) (P := X ^ e - C (x ^ e)) ⟨natDegree_X_pow_sub_C, monic_X_pow_sub_C _ ne⟩
    (fun w m => by simp [root w m]) (mem_fixed.2 fun _ m => m.1) (norm_pow _ _).symm
  have key (w) (m : w ∈ J) (l : ‖w • x - x‖ < ‖x‖) : w • x = x := eq_of_div_eq_one <|
    (teich_iff.2 (.inr ⟨e, cop, by rw [div_pow, root w m, div_self u.ne]⟩)).eq ⟨1, one_pos, one_pow _⟩
      (by rwa [div_sub_one v.ne, norm_div, div_lt_one v.pos])
  refine ⟨_, ((j.adjoin x).oneBreak_iff v j inf_le_right).2 fun w m n => ?_, i, le_normalizer_of_conj fun g n a m =>
    ⟨key _ (conj_mem n m.2) ?_, conj_mem n m.2⟩⟩
  · rw [Real.rpow_one]; exact (sub_le (by simp) le_rfl).eq_of_not_lt fun l => n ⟨key w m l, m⟩
  have := inertia_near (j.le m.2) (x := g⁻¹ • x / x) (by simp [v.ne])
  rwa [smul_div₀', show a • x = x from m.1, ← sub_div, norm_div, div_lt_one v.pos, ← dist_act g, smul_inv_smul, ← mul_smul, ← mul_smul] at this

theorem Fields.schreier_monic (pos : 0 < f) (a c : 𝕂) : (X ^ p ^ f - (C a * X + C c)).IsMonicOfDegree (p ^ f) :=
  (isMonicOfDegree_X_pow _ _).sub (natDegree_linear_le.trans_lt (one_lt_q pos))

theorem Fields.exists_schreier (pos : 0 < f) (a c : 𝕂) : ∃ x, x ^ p ^ f - a * x = c := by
  have h := schreier_monic pos a c
  simpa [← sub_sub, sub_eq_zero] using IsAlgClosed.exists_root _ (degree_ne_of_natDegree_ne (n := 0) (h.natDegree_eq.trans_ne (pow_ne_zero _ hp.1.ne_zero)))

theorem Fields.schreier_apart (pos : 0 < f) {x y : 𝕂} (e : y ^ p ^ f - y = x ^ p ^ f - x) (l : ‖y‖ ≤ ‖x‖)
    (small : ‖(p : 𝕂)‖ * ‖x‖ ^ (p ^ f - 1) < 1) (ne : y ≠ x) : ‖y - x‖ = 1 ∧ ‖(y - x) ^ p ^ f - (y - x)‖ < 1 := by
  have z := norm_sub_pos_iff.2 ne
  have h : ‖(y - x) ^ p ^ f - (y - x)‖ < ‖y - x‖ := by
    refine rev_lt (lt_of_le_of_lt (le_of_eq_of_le ?_ (add_pow_near le_rfl (sub_le l le_rfl) f)) (by nlinarith))
    rw [add_sub_cancel]; congr 1; linear_combination -e
  have k := norm_eq_of_near h
  rw [norm_pow, ← pow_sub_one_mul (pow_ne_zero _ hp.1.ne_zero), mul_eq_right₀ z.ne',
    pow_eq_one_iff_of_nonneg z.le (Nat.sub_ne_zero_of_lt (one_lt_q pos))] at k
  exact ⟨k, k ▸ h⟩

theorem exists_wild (o : IsOpen (J : Set (WeilGroup p))) (le : J ≤ ramificationGroup p 0) (t : θ ∈ normalizer (J : Set (WeilGroup p))) (d : deg θ = f)
    (pos : 0 < f) (cop : ¬p ∣ n) (small : n ≤ J.relIndex (ramificationGroup p 0)) :
    ∃ K, OneBreak (up (ramificationGroup p) J) K (n + 1) ∧ K.relIndex J = p ^ f ∧ Centralises θ J K ∧ ∀ a ∈ J, Centralises a J K := by
  have j : Inertial J := ⟨o, le.trans inf_le_left⟩
  have q := one_lt_q (p := p) pos
  obtain ⟨π, u, fix⟩ := j.exists_uniformiser_fixed t d pos
  have πpos := u.pos
  obtain ⟨x, h⟩ := exists_schreier pos 1 (π ^ n)⁻¹
  rw [one_mul] at h
  have root (w : 𝕎) (m : w • π = π) : (w • x) ^ p ^ f - w • x = (π ^ n)⁻¹ := by simpa [smul_sub, m] using congrArg (w • ·) h
  have big : 1 < ‖x‖ := not_le.1 fun l => (sub_le (pow_le l (p ^ f)) l).not_gt <| by
    rw [h, norm_inv, norm_pow, one_lt_inv₀ (by positivity)]; exact pow_lt_one₀ πpos.le u.lt (by rintro rfl; simp at cop)
  have size : ‖x‖ ^ p ^ f = (‖π‖ ^ n)⁻¹ := by
    simpa [h] using (norm_eq_of_near (x := x ^ p ^ f - x) (y := x ^ p ^ f) (by simpa using lt_self_pow₀ big q)).symm
  have apart (v w : 𝕎) (a : v • π = π) (b : w • π = π) := schreier_apart pos ((root v a).trans (root w b).symm) (by simp) <| by
    rw [norm_act, ← j.pow_index u, ← mul_inv_cancel₀ (pow_pos πpos n).ne', ← size]
    exact mul_lt_mul' (pow_le_pow_of_le_one πpos.le u.lt.le (by rwa [ram_zero] at small)) (pow_lt_pow_right₀ big (by omega)) (by positivity) (by positivity)
  have ne : x ≠ 0 := norm_pos_iff.1 (one_pos.trans big)
  obtain ⟨a, -, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime ((hp.1.coprime_iff_not_dvd.2 cop).pow_left f).symm q
  obtain ⟨b, e⟩ : ∃ b, n * a = p ^ f * b + 1 := ⟨_, (ha ▸ Nat.div_add_mod _ _).symm⟩
  have fixes := mem_fixed.1 u.mem
  have prime : ‖(x ^ a)⁻¹ / π ^ b‖ ^ p ^ f = ‖π‖ := by
    rw [norm_div, norm_inv, norm_pow, norm_pow, div_pow, inv_pow, pow_right_comm, size, inv_pow, inv_inv, ← pow_mul, e, ← pow_mul', pow_succ]; field_simp
  obtain ⟨v, i, -⟩ := j.eisenstein u (x := x) (schreier_monic pos 1 (π ^ n)⁻¹) (fun w m => by simp [← root w (fixes w m)])
    (mem_fixed.2 fun w m => by simp [smul_div₀', fixes w m.2, show w • x = x from m.1]) prime
  have central (g : 𝕎) (t : g ∈ normalizer (J : Set 𝕎)) (fix : g • π = π) (res : ∀ z : 𝕂, ‖z‖ ≤ 1 → ‖z ^ p ^ f - z‖ < 1 → ‖g • z - z‖ < 1) :
      Centralises g J (stabilizer 𝕎 x ⊓ J) := fun w m => by
    refine ⟨by_contra fun ne => ?_, J.mul_mem (conj_mem t m) (inv_mem m)⟩
    obtain ⟨c, hc, e, k⟩ : ∃ c : 𝕎, c • π = π ∧ g * w * c = ⁅g, w⁆ ∧ w * g * c = 1 :=
      ⟨(w * g)⁻¹, by rw [inv_smul_eq_iff, mul_smul, fix, fixes w m], by group, by group⟩
    have z (g : 𝕎) (fix : g • π = π) : ‖(g * c) • x - c • x‖ ≤ 1 ∧ ‖((g * c) • x - c • x) ^ p ^ f - ((g * c) • x - c • x)‖ < 1 :=
      by_cases (fun e => by simp [e, hp.1.ne_zero]) fun ne => (apart (g * c) c (by simp [mul_smul, hc, fix]) hc ne).imp_left le_of_eq
    refine (apart (g * w * c) (w * g * c) (by simp [mul_smul, hc, fix, fixes w m]) (by simp [k]) (by rwa [e, k, one_smul])).1.not_lt ?_
    convert sub_lt (res _ (z w (fixes w m)).1 (z w (fixes w m)).2) (inertia_near (j.le m) (z g fix).1) using 2
    simp only [mul_smul, smul_sub]; ring
  refine ⟨_, ((j.adjoin x).oneBreak_iff v j inf_le_right).2 fun w m k => ?_, i, central θ t fix fun z l => near_lt (frobenius_near d l),
    fun g m => central g (le_normalizer m) (fixes g m) fun z l _ => inertia_near (j.le m) l⟩
  have one : ‖x / w • x - 1‖ = ‖x‖⁻¹ := by
    rw [div_sub_one ((smul_ne_zero_iff_ne w).2 ne), norm_div, norm_act, norm_sub_rev, ← one_div]
    congr 1; simpa using (apart w 1 (fixes w m) (one_smul _ _) fun e => k ⟨e, m⟩).1
  have power : ‖(x ^ a)⁻¹ / π ^ b‖ ^ n = ‖x‖⁻¹ := by
    rw [← pow_left_inj₀ (n := p ^ f) (by positivity) (by positivity) (by omega), pow_right_comm, prime, inv_pow, size, inv_inv]
  rw [Real.rpow_add_one v.pos.ne', Real.rpow_natCast, power, ← one, ← norm_pow_sub_one (n := a) (one ▸ inv_lt_one_of_one_lt₀ big), ← norm_mul]
  · congr 1; simp only [smul_div₀', smul_inv'', smul_pow', fixes w m, div_pow]; field_simp
  exact fun c => hp.1.not_dvd_one ((Nat.dvd_add_right ((dvd_pow_self p pos.ne').mul_right b)).1 (e ▸ c.mul_left n))

end QuaternionForms.Local
