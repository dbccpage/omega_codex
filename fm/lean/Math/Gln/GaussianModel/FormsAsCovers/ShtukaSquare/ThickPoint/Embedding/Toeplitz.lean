import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.RationalValues
import Gln.GaussianModel.QuaternionForms.ValuedField.Law.Tensor

noncomputable section

namespace FormsAsCovers.Blur.Thick.Embed
open GaussianFoundations.Laurent QuaternionForms Function Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True Finset

variable {K R A W I S N : Type} [OpField K] [OpField R] [AddCommGroup A] [AddCommGroup W] [Fintype S] [Fintype N] [DecidableEq N] {U : Ultrafilter I} {χ : I → A → ℚ} {ε : ℝ}

theorem generic_comp (h : IsGenericChar U χ) {f : W →+ A} (inj : Injective f) : IsGenericChar U fun i w => χ i (f w) := by
  classical exact ⟨fun _ _ => by simpa using h.add _ _, by simp [h.zero], fun k c e w => by simpa [inj.eq_iff] using h.ind (f <| k ·) c e (f w)⟩

theorem vandermonde (h : IsGenericChar U χ) {w : N → A} (inj : Injective w) {P : I → Prop} (most : ∀ᶠ i in U, P i) : ∃ (J : Type) (_ : Fintype J) (ω : J → I) (c : N → J → ℚ),
    Fintype.card J ≤ Fintype.card N ∧ (∀ j, P (ω j)) ∧ ∀ a b, ∑ j, c a j * χ (ω j) (w b) = if b = a then 1 else 0 := by
  have := Classical.decEq A
  obtain ⟨J, ω, -, sp, li⟩ := exists_linearIndependent' ℚ fun (ω : {i // P i}) k => χ ω (w k)
  have := li.finite
  have := Fintype.ofFinite J
  have top : Submodule.span ℚ (.range fun (ω : {i // P i}) k => χ ω (w k)) = ⊤ := by_contra fun n => by
    obtain ⟨u, n, k⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have z (a) : u (fun l => if a = l then 1 else 0) = 0 := by
      simpa [inj.eq_iff, sum_filter] using h.ind w (fun k => u fun l => if k = l then 1 else 0)
        (most.mono fun ω m => (u.pi_apply_eq_sum_univ _).symm.trans (k (Submodule.subset_span ⟨⟨ω, m⟩, rfl⟩))) (w a)
    exact n (LinearMap.ext fun v => by simp [u.pi_apply_eq_sum_univ v, z])
  choose c e using fun a => (Submodule.mem_span_range_iff_exists_fun ℚ).1 ((sp.trans top).ge (x := Pi.single a 1) trivial)
  exact ⟨J, ‹_›, (ω ·), c, by simpa using li.fintype_card_le_finrank, (ω · |>.2), fun a b => by simpa [Pi.single_apply] using congrFun (e a) b⟩

structure IsUnits (e : N → N → R) : Prop where
  mul : ∀ i j k l, e i j * e k l = if j = k then e i l else 0
  sum : ∑ i, e i i = 1
  norm : ∀ i j, ‖e i j‖ = (Fintype.card N : ℝ)⁻¹

theorem IsUnits.map {e : N → N → K} (h : IsUnits e) (j : K →+* R) : IsUnits fun a b => j (e a b) :=
  ⟨by simp [← map_mul, h.mul, apply_ite j], by rw [← map_sum, h.sum, map_one], fun _ _ => (norm_hom j _).trans (h.norm ..)⟩

variable [Algebra ℚ R] [Algebra ℚ K] [Module ℚ A]

set_option maxHeartbeats 400000 in
theorem exists_toeplitz (h : IsGenericChar U χ) (j : K →ₒ R) (k : S → A) (f : S → R) (p : 0 < ε) :
    ∃ (N ι : Type) (_ : Fintype N) (_ : DecidableEq N) (_ : Fintype ι) (w : N → A) (e : N → N → K) (r c : ι → N) (s : ι → S), IsUnits e ∧ (∀ a b s, j (e a b) ⫫ f s) ∧ (∀ p, w (r p) = w (c p) + k (s p)) ∧
      (∀ t, (∀ᶠ i in U, t ≤ ‖∑ s, χ i (k s) • f s‖) → t - ε ≤ ‖∑ p, j (e (r p) (c p)) * f (s p)‖) ∧
      ∀ {E : Type} [VField E] (z : R →ₒ E), (∀ a, 0 ≤ v (z (j a))) → ∀ θ t, (∀ᶠ i in U, rks θ (z (∑ s, χ i (k s) • f s)) ≤ t) → rks θ (z (∑ p, j (e (r p) (c p)) * f (s p))) ≤ t := by
  classical
  obtain ⟨B, B', ⟨o, mo⟩, sub, add, big⟩ : ∃ B B' : Finset A, B'.Nonempty ∧ B ⊆ B' ∧ (∀ b ∈ B, ∀ s, b + k s ∈ B') ∧ 1 - ε ≤ (#B / #B' : ℝ) := by
    obtain ⟨r, g, mem⟩ := exists_any_grid (univ.image k)
    obtain ⟨b, mem⟩ := (eventually_all.2 fun s => g.mem (mem (k s) (by simp))).exists
    obtain ⟨J, l⟩ := ((g.tendsto 0 b).eventually_const_le (sub_lt_self 1 p)).exists
    exact ⟨g.box J, g.box (b + J), by simpa using g.card_pos (b + J), g.mono (by omega), fun _ m s => add_comm b J ▸ g.add m (mem s), by simpa using l⟩
  lift o to B' using mo
  have : Nonempty B' := ⟨o⟩
  obtain ⟨e₀, units, apart⟩ : ∃ e : B' → B' → K, IsUnits e ∧ ∀ a b s, j (e a b) ⫫ f s := by
    obtain ⟨e, mul, sum, r⟩ := GaussianFoundations.Laurent.exists_matrix_units K B'
    obtain ⟨g, a⟩ := Volume.exists_sep (univ.image fun p : B' × B' => j (e p.1 p.2)) (univ.image f)
    exact ⟨_, IsUnits.map ⟨mul, sum, r⟩ (MulSemiringAction.toRingHom 𝔖 K g), fun x y s => by
      simpa using a _ (smul_mem_smul_finset (mem_image_of_mem _ (mem_univ (x, y)))) (f s) (by simp)⟩
  let i : B ↪ B' := ⟨fun b => ⟨b, sub b.2⟩, fun _ _ e => Subtype.ext (Subtype.mk.inj e)⟩
  let r (p : B × S) : B' := ⟨_, add _ p.1.2 p.2⟩
  refine ⟨B', B × S, inferInstance, inferInstance, inferInstance, (↑), e₀, r, (i ·.1), (·.2), units, apart, fun _ => rfl, ?_⟩
  obtain ⟨e, he, u⟩ : ∃ e : B' → B' → R, (∀ a b, j (e₀ a b) = e a b) ∧ IsUnits e := ⟨_, fun _ _ => rfl, units.map j.toRingHom⟩
  simp only [he] at apart ⊢
  generalize hτ : ∑ p : B × S, e (r p) (i p.1) * f p.2 = τ
  obtain ⟨σ, hσ⟩ : ∃ σ : I → R, ∀ ω, ∑ s, χ ω (k s) • f s = σ ω := ⟨_, fun _ => rfl⟩
  have off (a b ω) : e a b ⫫ σ ω := hσ ω ▸ Finset.sum_induction _ (e a b ⫫ ·) (fun _ _ x y => (Apart.add x.symm y.symm).symm) (Apart.of_fixed (by simp)).symm fun s _ => by
    rw [Algebra.smul_def]; exact (Apart.mul (.of_fixed fun g => (MulSemiringAction.toRingHom 𝔖 R g).map_rat_algebraMap _) (apart a b s).symm).symm
  have eval : ∀ᶠ ω in U, (∑ a : B', χ ω a • e o a) * τ = σ ω * ∑ b : B, χ ω b • e o (i b) := (eventually_all.2 fun p : B × S => h.add p.1 (k p.2)).mono fun ω add => by
    rw [← hτ, ← hσ, mul_sum, Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun b _ => .trans (sum_congr rfl fun s _ => ?_) (sum_mul ..).symm
    simp only [← mul_assoc, sum_mul, smul_mul_assoc, u.mul, ite_mul, zero_mul, smul_ite, smul_zero, sum_ite_eq', mem_univ, ite_true, mul_smul_comm, smul_smul]
    rw [(apart ..).commute.eq, ← add (b, s)]
  have left {J : Type} [Fintype J] {ω : J → I} {c : B' → J → ℚ} (inv : ∀ a b, ∑ j, c a j * χ (ω j) b.1 = if b = a then 1 else 0) (b : B') :
      ∑ j, (∑ a, c a j • e a o) * χ (ω j) b • e o b = e b b := by
    simp only [sum_mul, smul_mul_smul_comm, u.mul, ite_true]
    rw [sum_comm]; simp only [← sum_smul, inv]; simp
  have corner (ω) : e o o * ∑ b : B, χ ω b • e o (i b) = ∑ b : B, χ ω b • e o (i b) := by simp [mul_sum, u.mul]
  have total {J : Type} [Fintype J] (l : Fintype.card J ≤ Fintype.card B') {x : J → ℝ} {t} (z : 0 ≤ t) (k : ∀ j, x j ≤ ‖e o o‖ * t) : ∑ j, x j ≤ t := by
    grw [sum_le_card_nsmul _ _ _ fun j _ => k j, card_univ, nsmul_eq_mul, l, u.norm, mul_inv_cancel_left₀ (by positivity)]
  simp only [hσ]
  refine ⟨fun t most => ?_, fun z int θ t most => ?_⟩ <;> obtain ⟨J, _, ω, c, card, good, inv⟩ := vandermonde h (w := ((↑) : B' → A)) Subtype.val_injective (most.and eval)
  · obtain ⟨x, ker, sum⟩ := Volume.exists_exact τ 1
    have part (j) : ‖(∑ b : B, χ (ω j) b • e o (i b)) * x‖ ≤ ‖e o o‖ * (1 - t) := by
      obtain ⟨y, k, sum⟩ := Volume.exists_exact (σ (ω j)) (e o o)
      obtain ⟨q, eq⟩ := (k ((∑ b : B, χ (ω j) b • e o (i b)) * x)).2 ⟨.mul_right ⟨_, (corner _).symm⟩ _, by rw [← mul_assoc, ← (good j).2, mul_assoc, ((ker x).1 dvd_rfl).2, mul_zero]⟩
      rw [(OpField.tensor (off o o (ω j)).symm).2] at sum
      grw [eq, rank_mul_le_left]; nlinarith [(good j).1, norm_nonneg (e o o)]
    have near : ‖(∑ b ∈ univ.map i, e b b) * x‖ ≤ 1 - t := by
      rw [sum_map]; simp only [← left inv]
      rw [sum_comm, sum_mul]; simp only [← mul_sum, mul_assoc]
      exact (norm_sum_le ..).trans (total card (sub_nonneg.2 (most.exists.choose_spec.trans (rank_le_one _))) fun j => (rank_mul_le_right ..).trans (part j))
    have far : ‖(∑ b ∈ (univ.map i)ᶜ, e b b) * x‖ ≤ ε := by
      grw [rank_mul_le_left, norm_sum_le]
      simp only [u.norm, sum_const, nsmul_eq_mul, card_compl, card_map, card_univ, Fintype.card_coe]
      rw [Nat.cast_sub (card_le_card sub), sub_mul, mul_inv_cancel₀ (by simpa using ne_empty_of_mem o.2), ← div_eq_mul_inv]; linarith
    have := (norm_add_le ..).trans (add_le_add near far)
    rw [← add_mul, sum_add_sum_compl, u.sum, one_mul] at this
    rw [mul_one, norm_one] at sum; linarith
  have whole {T : Type} [Fintype T] (c : T → ℚ) (a b : T → B') : 0 ≤ v (z (∑ t, c t • e (a t) (b t))) := by
    simpa only [map_sum, map_rat_smul, he] using int (∑ t, c t • e₀ (a t) (b t))
  have : τ = ∑ j, (∑ a, c a j • e a o) * (e o o * σ (ω j) * ∑ b : B, χ (ω j) b • e o (i b)) := by
    simp only [(off ..).commute.eq, mul_assoc, corner, ← (good _).2]
    simp only [← mul_assoc, ← sum_mul]; simp only [mul_sum]
    rw [sum_comm]; simp only [left inv, u.sum, one_mul]
  rw [this, map_sum]
  refine (rks_sum_le ..).trans (total card ((rks_nonneg ..).trans most.exists.choose_spec) fun j => ?_)
  simp only [map_mul]
  grw [rks_int_mul_le (whole ..), rks_mul_int_le (whole ..), rks_idem_mul (z.apart_iff.2 (z.apart_iff.2 (off o o (ω j)).symm).symm) (by simp [← map_mul, u.mul]) (he o o ▸ int _), (good j).1, OpHom.rank_map]

end FormsAsCovers.Blur.Thick.Embed
