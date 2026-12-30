import Gln.Reciprocity.FontaineMazur.Automorphy.Kirillov.Lemmas

noncomputable section

open NumberField Filter MeasureTheory Set Real
open FontaineMazurTheory.Automorphy.Hecke (act push HasMass away algebra IsSpherical)
open scoped Matrix

namespace FontaineMazurTheory.Automorphy.Kirillov

variable {K : Type} [Field K] [NumberField K] {n m N : ℕ} {w Θ : G K n → ℂ} {S δ : ℝ} {ε : Adele K} {u : Fin n → Adele K}

def shifted (u : Fin n → Adele K) (g : G K n) (w : G K n → ℂ) (y : G K n) : ℂ := w (y * g) * psi K (lastRow y ⬝ᵥ u)

theorem shifted_mul (u : Fin n → Adele K) (g r y : G K n) : shifted u g w (y * r) = shifted (r.val *ᵥ u) (r * g) w y := by
  rw [shifted, shifted, lastRow_mul, Matrix.dotProduct_mulVec, mul_assoc]

structure IsVector (w : G K n → ℂ) : Prop where
  isWhittaker : IsWhittaker w
  continuous : Continuous w
  integrable : Integrable w (quotientMeasure (unipotent n K))

private theorem fixedBy_of {f : G K n → ℂ} (h : ∀ x y, psi K (superSum x) = 1 → f (upper x * y) = f y) :
    FixedBy (unipotent n K) f := fun γ hγ y => by
  obtain ⟨q, rfl⟩ := mem_unipotent_iff_exists.1 hγ
  rw [rat_upper, h]; rw [← map_superSum, psi_rat]

namespace IsVector

theorem of_seed (h : IsSeed N m w) (hm : 0 < m) (hN : 0 < N) : IsVector w := by
  have cont := h.osc.continuous hm hN
  obtain ⟨C, hC⟩ := exists_tube_volumes K n
  obtain ⟨M, ⟨vol, -⟩, sub⟩ := (hC.and (eventually_subset_ball (isCompact_ball (K := K) (n := n) hN))).exists
  exact ⟨h.whittaker, cont, (Measure.integrableOn_of_bounded (ne_top_of_le_ne_top (by simp) vol) cont.aestronglyMeasurable
    (.of_forall h.osc.norm_le)).integrable_of_forall_notMem_eq_zero fun y hy =>
      of_not_not fun k => hy (tube_mono sub (mem_tube'.2 (h.support y k)))⟩

variable (h : IsVector w)
include h

theorem fixedBy : FixedBy (unipotent n K) w := fixedBy_of fun x y e => by rw [h.1, e, one_mul]

theorem right (g : G K n) : IsVector fun y => w (y * g) :=
  ⟨fun x y => by simp only [mul_assoc, h.1 x], h.2.comp (by fun_prop), h.fixedBy.integrable_mul_right h.3 g⟩

theorem integrable_mul (cont : Continuous Θ) (le : ∀ y, ‖Θ y‖ ≤ S) :
    Integrable (fun y => w y * Θ y) (quotientMeasure (unipotent n K)) :=
  h.3.mul_bdd cont.aestronglyMeasurable (.of_forall le)

theorem shift (u : Fin n → Adele K) (g : G K n) : IsVector (shifted u g w) :=
  have cont := continuous_psi.comp (continuous_lastRow.dotProduct (continuous_const (y := u)))
  ⟨fun x y => by simp only [shifted, mul_assoc, h.1 x, lastRow_unipotent_mul (upper_mem x)], (h.right g).2.mul cont,
    (h.right g).integrable_mul cont fun _ => (norm_psi _).le⟩

theorem hecke (t : Hecke.Alg (G K n)) : IsVector (act t w) := by
  induction t using Hecke.induction with
  | point r => exact (funext (Hecke.act_point r w)).symm ▸ h.right r
  | add s t a b => exact ⟨Hecke.isWhittaker_act _ h.1, map_add act s t ▸ a.2.add b.2, map_add act s t ▸ a.3.add b.3⟩
  | smul c t a => exact ⟨Hecke.isWhittaker_act _ h.1, map_smul act c t ▸ a.2.const_smul c, map_smul act c t ▸ a.3.smul c⟩

theorem norm_integral_le (hΘ : IsAutomorphic Θ) (cont : Continuous Θ) (le : ∀ y, ‖Θ y‖ ≤ 1) {A : ℕ} {g : G K n}
    (vol : quotientMeasure ⊤ {y | Θ y ≠ 0} ≤ A) (δ0 : 0 ≤ δ) (small : ∀ y, Θ y ≠ 0 → ‖series w ((g⁻¹).val *ᵥ u) (y * g)‖ ≤ δ) :
    ‖∫ y, shifted u g w y * Θ y ∂quotientMeasure (unipotent n K)‖ ≤ δ * A := by
  have v := h.shift u g
  rw [← v.fixedBy.integral_cosetSum_mul hΘ (v.2.mul cont).measurable (v.integrable_mul cont le),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {y | Θ y ≠ 0}) fun y hy => mul_eq_zero_of_right _ (of_not_not hy)]
  refine (norm_setIntegral_le_of_norm_le_const (vol.trans_lt (by simp)) fun y hy => ?_).trans
    (mul_le_mul_of_nonneg_left (by simpa [Measure.real] using ENNReal.toReal_mono (by simp) vol) δ0)
  grw [norm_mul, le, mul_one, ← small y hy]
  refine le_of_eq (congrArg _ (tsum_congr fun γ => ?_))
  rw [shifted, Matrix.dotProduct_mulVec, ← lastRow_mul, ← mul_assoc, mul_inv_cancel_right]

theorem integral_act (sw : IsSpherical N w) (hΘ : IsAutomorphic Θ) (cont : Continuous Θ) (le : ∀ y, ‖Θ y‖ ≤ 1)
    (sΘ : IsSpherical N Θ) (hε : IsPart N ε) (hu : ε • u = u) {g : G K n} (hg : g ∈ Hecke.unitsOff K n N)
    {t : Hecke.Alg (G K n)} (ht : t ∈ algebra K n N) (mass : HasMass (away K n N) S t) :
    ∫ y, shifted u g w y * act t Θ y ∂quotientMeasure (unipotent n K) =
      ∫ y, shifted u g (act (push dual t) w) y * Θ y ∂quotientMeasure (unipotent n K) := by
  have keep {r} (hr : r ∈ away K n N) (y) : shifted u g w (y * r) = w (y * r * g) * psi K (lastRow y ⬝ᵥ u) := by
    have := congr($(hε.smul_eq_zero (Hecke.displacement_eq_zero.2 hr.1) fun v hv => hr.2.1 v (norm_natCast_lt_one_iff.1 hv)) *ᵥ u)
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_smul, hu, Matrix.sub_mulVec, Matrix.zero_mulVec, sub_eq_zero, Matrix.one_mulVec] at this
    rw [shifted_mul, this, shifted, mul_assoc]
  have sph : IsSpherical N (shifted u g w) := fun v hv k hk y =>
    (keep (Hecke.single_mem_away hv k) y).trans (congrArg (· * _) (sw.right hg v hv k hk y))
  have eq (y) : shifted u g (act (push dual t) w) y = act (push dual t) (shifted u g w) y := by
    rw [shifted, Hecke.act_right (Hecke.dual_mem_algebra ht) sw hg, ← Hecke.act_mul_const]
    exact (mass.push dual (u := away K n N) fun _ => Hecke.dual_mem_away).act_congr fun r hr => (keep hr y).symm
  simp only [eq]
  have v := h.shift u g
  generalize shifted u g w = f at v sph
  obtain ⟨ι, _, c, r, hr, -, rfl⟩ := mass
  simp only [map_sum, map_smul, Hecke.push_point, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
    Hecke.act_point, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm (f _) (c _)]
  rw [integral_finsetSum _ fun i _ => (v.integrable_mul (Θ := fun y => Θ (y * r i)) (by fun_prop) fun _ => le _).const_mul _,
    integral_finsetSum _ fun i _ => ((v.right _).integrable_mul cont le).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_const_mul]
  exact congrArg _ (sph.transpose sΘ (fun F => ∫ y, F y ∂quotientMeasure (unipotent n K))
    (fun x y => ((v.right y).fixedBy.mul hΘ.fixedBy).integral_mul_right x) (hr i)).symm

end IsVector

variable (K n) in
theorem isDomain_unipotent : IsDomain ((unipotent n K).map (rat K)) (domain (unipotent n K)) := by
  have : Countable K := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable (GL (Fin n) K) := Function.Injective.countable (β := Fin n → Fin n → K)
    (Units.val_injective (α := Matrix (Fin n) (Fin n) K))
  let e := (unipotent n K).equivMapOfInjective (rat K) injective_rat
  exact ⟨e.surjective.countable, measurableSet_domain, fun y => e.bijective.existsUnique_iff.2 (existsUnique_domain _ y)⟩

variable (K) in
theorem exists_norm_whittaker_le (hn : 0 < n) : ∃ c > 0, ∃ C : ℕ, ∀ m > 0, ∀ᶠ N : ℕ in divisible,
    ∀ (ε : Adele K) (w F : G K n → ℂ) S δ, IsPart N ε → IsSeed N m w → IsAutomorphic F → HasOscillation N m S F → 0 < S → 0 ≤ δ →
      (∀ g ∈ ball K n (N ^ c), ∀ u, ε • u = u → (∀ b, IsBounded (N ^ c) (u b)) →
        ‖∫ y, shifted u g w y * F y ∂quotientMeasure (unipotent n K)‖ ≤ δ) → ‖whittaker F 1‖ ≤ N ^ C * (δ + S / N ^ m) := by
  let a : Fin n := ⟨n - 1, by omega⟩
  obtain ⟨c, c0, h⟩ := controls (isDomain_unipotent K n)
    (by rintro _ ⟨γ, hγ, rfl⟩; exact mem_unip.2 (mem_unipotent_iff_exists.1 (rat_mem_unipotent hγ))) a
  obtain ⟨C, hC⟩ := exists_tube_volumes K n
  refine ⟨c + c, by positivity, 1 + c + 2 * c * C, fun m hm => ?_⟩
  filter_upwards [h m hm, (tendsto_pow_divisible c0.ne').eventually hC, eventually_ge_nat 1]
    with N h vol pos ε w F S δ hε hw hF osc S0 δ0 small
  have cont := osc.continuous hm pos
  have v := IsVector.of_seed hw hm pos
  have equi := whittaker_equivariant hF cont
  have fix : FixedBy (unipotent n K) (whittaker F) := fixedBy_of fun x y e => by rw [← equi x y, e, one_mul]
  have key := h ε _ (groupMeasure K n) w _ (S⁻¹ * δ) hε
    ⟨⟨inferInstance, fun q _ => measurePreserving_mul_left _ q,
      .of_forall fun _ => rowGroup_mono (show n ≤ n - 1 + 1 by omega) mem_rowGroup_self⟩, vol.1, vol.2⟩
    ⟨hw.whittaker, fun x g => by rw [mul_left_comm, equi], hw.osc, (osc.whittaker cont).normalize,
      fun y hy => mem_tube'.2 (hw.support y hy)⟩ (by positivity) fun g hg g' hg' u hu => by
    have part : ε • front ε a u = front ε a u := funext fun b => by simp [front, ← mul_assoc, hε.mul_self]
    rw [pow_add] at small
    have le := small _ (mul_mem_ball (inv_mem_ball hg') hg) _ (by rw [← Matrix.mulVec_smul, part])
      (isBounded_mulVec (inv_mem_ball hg') fun b => hε.isBounded_aux_vector_of_isPart (a := a) (hu b))
    have v' := v.shift ((g'⁻¹).val *ᵥ front ε a u) (g'⁻¹ * g)
    rw [v'.1.integral_mul hF.fixedBy (v'.2.mul cont).measurable (v'.integrable_mul cont osc.norm_le),
      ← (v'.fixedBy.mul fix).integral_mul_right g'] at le
    refine le_of_eq_of_le ?_ (norm_mul_le_of_le (Complex.norm_of_nonneg (inv_pos.2 S0).le).le le)
    rw [← integral_const_mul]; congr 2; ext y
    rw [← shifted_mul, mul_inv_cancel_right, shifted, show lastRow y = y.val a from rfl]
    push_cast; ring
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_of_nonneg S0.le] at key
  push_cast at key
  have one : (1 : ℝ) ≤ ((N : ℝ) ^ c) ^ C := one_le_pow₀ (one_le_pow₀ (mod_cast pos))
  calc _ ≤ N * ‖w 1‖ * ‖whittaker F 1‖ := le_mul_of_one_le_left (norm_nonneg _) hw.large
    _ = N * S * (‖w 1‖ * (S⁻¹ * ‖whittaker F 1‖)) := by field_simp
    _ ≤ N * S * (N ^ c * (N ^ c) ^ C * (S⁻¹ * ((N ^ c) ^ C * δ) + (N ^ c) ^ C / N ^ m)) := by
      grw [key]; gcongr; exact le_mul_of_one_le_left δ0 one
    _ = _ := by field_simp; ring

theorem exists_norm_pairing_le {l : ℕ} {a : Place K → Fin l → ℂ} (ha : IsUnitary a) (hn : 0 < n) :
    ∃ k > 0, ∀ c : ℕ, ∃ C : ℕ, ∀ m > 0, ∀ᶠ M : ℕ in divisible, ∀ N (w Θ : G K n → ℂ) δ, N ∣ M → IsSeed M m w →
      IsSpherical N w → IsAutomorphic Θ → HasOscillation M m 1 Θ → (∀ y, Θ y ≠ 0 → degree y ∈ Icc 0 (c * log M)) → 0 ≤ δ →
      (∀ r ∈ ball K n (M ^ k), ∀ u : Fin n → Adele K, (∀ b, IsBounded (M ^ k) (u b)) → ∀ y, Θ y ≠ 0 →
        ‖series (lower (off N a) w) u (y * r)‖ ≤ δ) → ‖whittaker (raise (off M a) Θ) 1‖ ≤ M ^ C * (δ + 1 / M ^ m) := by
  obtain ⟨k, k0, C, main⟩ := exists_norm_whittaker_le K hn
  obtain ⟨R, remove⟩ := exists_removal n ha
  obtain ⟨d, deg⟩ := exists_abs_degree_ball_le K n
  refine ⟨k + R + k, by positivity, fun c => ?_⟩
  obtain ⟨V, vol⟩ := exists_slab_volume_le_pow K hn c
  obtain ⟨H, form⟩ := exists_finite_form n ha (c + d * (k + R + 1))
  refine ⟨C + (R + V + H), fun m hm => ?_⟩
  filter_upwards [main m hm, remove, vol, form, eventually_ge_nat 2]
    with M main remove vol form two N w Θ δ dvd hw sw hΘ osc supp δ0 small
  have pos : 0 < M := by omega
  have cont := osc.continuous hm pos
  have v := IsVector.of_seed hw hm pos
  have sΘ := Hecke.isSpherical_of_oscillation osc hm
  have low (y) (hy : w y ≠ 0) : -(d * log M) ≤ degree y := by
    obtain ⟨x, hx⟩ := hw.support y hy
    simpa [degree_mul] using (abs_le.1 (deg M two _ hx)).1
  have span {y r} (hy : Θ y ≠ 0) (hr : r ∈ ball K n (M ^ (k + R))) (z) (hz : w z ≠ 0) :
      degree (y * r) - (c + d * (k + R + 1) : ℕ) * log M ≤ degree z := by
    have := le_of_abs_le (deg _ (two.trans (Nat.le_self_pow (by omega) M)) r hr)
    rw [Nat.cast_pow, log_pow] at this
    rw [degree_mul]; push_cast at this ⊢
    linarith [low z hz, (supp y hy).2]
  obtain ⟨ε, hε⟩ := exists_isPart K M
  obtain ⟨t₀, -, -, eq₀⟩ := form N
  obtain ⟨t, ht, mass, eq⟩ := form M
  obtain ⟨_, ⟨ι, _, b, r, hr, total, rfl⟩, removed⟩ := remove N w _ dvd sw low
  have same : whittaker (raise (off M a) Θ) 1 = whittaker (act t Θ) 1 :=
    integral_congr_ae <| .of_forall fun x => congrArg (· * _) <| (eq Θ _ sΘ).1 fun y hy => by
      grw [(supp y hy).2, mul_one, degree_upper, zero_add]; gcongr; omega
  rw [same]
  refine (main ε w _ _ (M ^ R * (δ * (M ^ V : ℕ))) hε hw (Hecke.isAutomorphic_act t hΘ) (Hecke.oscillation_heckeAct ht mass sΘ osc)
    (by positivity) (by positivity) fun g hg u part hu => ?_).trans ?_
  · have mem (i) : g * r i ∈ ball K n (M ^ (k + R)) := pow_add M k R ▸ mul_mem_ball hg (hr i)
    have sum (y) : shifted u g (act (push dual t) w) y * Θ y =
        ∑ i, b i * (shifted u (g * r i) (act (push dual t₀) w) y * Θ y) := by
      by_cases hy : Θ y = 0
      · simp [hy]
      rw [shifted, ← (eq w _ (sw.of_dvd dvd)).2 (span hy (ball_pow_mono pos (by omega) hg)), removed]
      simp [shifted, Finset.sum_mul, mul_assoc, fun i => (eq₀ w _ sw).2 (span hy (mem i))]
    rw [v.integral_act (sw.of_dvd dvd) hΘ cont osc.norm_le sΘ hε part (Hecke.mem_unitsOff_of_ball_pow hg) ht mass,
      funext sum, integral_finsetSum _ fun i _ => (((v.hecke _).shift _ _).integrable_mul cont osc.norm_le).const_mul _]
    grw [← total, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [integral_const_mul]
    refine norm_mul_le_of_le le_rfl <| (v.hecke _).norm_integral_le hΘ cont osc.norm_le ((measure_mono supp).trans vol) δ0
      fun y hy => le_of_eq_of_le (congrArg _ (tsum_congr fun γ => ?_)) (small _ (ball_pow_mono pos (by omega) (mem i)) _
        (pow_add M (k + R) k ▸ isBounded_mulVec (inv_mem_ball (mem i)) hu) y hy)
    rw [← mul_assoc _ y, (eq₀ w _ sw).2 (span (by rwa [hΘ]) (mem i))]
  · have one : (1 : ℝ) ≤ M := mod_cast pos
    calc _ = (M : ℝ) ^ C * (M ^ (R + V) * δ + M ^ H / M ^ m) := by push_cast; ring
      _ ≤ M ^ C * (M ^ (R + V + H) * δ + M ^ (R + V + H) / M ^ m) := by gcongr _ * (_ ^ ?_ * _ + _ ^ ?_ / _) <;> omega
      _ = _ := by ring

end FontaineMazurTheory.Automorphy.Kirillov
