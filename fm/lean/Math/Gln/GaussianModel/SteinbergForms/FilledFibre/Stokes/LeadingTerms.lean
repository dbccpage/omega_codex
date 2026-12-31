import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.AnnulusSections

namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology
variable {K K' : Lin} [Tensor K] [ValuedField K] [Tensor K'] [ValuedField K'] {ι κ : Type} [Finite ι] [Finite κ] {M M' : K.Mod ι} {N : K'.Mod κ} {t θ x v ε : ℝ}

theorem rk_fib_add_le (h : ∀ᶠ θ in 𝓝[>] 0, rk (fib (M ⊓ (M' ⊔ ball θ))) ≤ 0) : rk (fib M) + rk (fib M') ≤ rk (fib (M ⊔ M')) := by
  obtain ⟨A, a, ea⟩ := exists_lat_le_lead 0 M
  obtain ⟨B, b, eb⟩ := exists_lat_le_lead 0 M'
  simp only [twist_zero, lead_zero] at a b ea eb
  refine le_trans ?_ (rk_mono ((lead_mono le_rfl (sup_le_sup a b)).trans (lead_zero _).le))
  rw [← ea, ← eb, red.rk_eq, red.rk_eq]
  refine ge_of_tendsto (tendsto_rk_lead _ 0) ?_
  filter_upwards [h, self_mem_nhdsWithin] with θ h (p : 0 < θ)
  let Z := lat A ⊓ (lat B ⊔ ball θ)
  refine sub_nonpos.1 (le_trans (ge_of_tendsto (tendsto_len_div (Y := Z) (inf_le_left.trans (lat_le_ball A))) ?_) (le_trans (rk_mono (by
    simpa only [lead_zero] using lead_mono (le_refl 0) (inf_le_inf a (sup_le_sup_right b (ball θ))))) h))
  filter_upwards [Ioo_mem_nhdsGT p] with δ ⟨o, l⟩
  have f {t} (p : 0 ≤ t) : len (lat A ⊔ lat B) (ball t) = len (lat A) (sub B ⊔ ball t) + t * rk B := by
    rw [len_sup_eq (lat A) (lat B) (ball t), len_lat_ball _ p, ← len_inf_of_le (lat_le_ball A) (Z := sub B ⊔ _), sup_comm (sub B), sup_inf_assoc_of_le _ (ball_le_ball p), sup_comm]; rfl
  have u := (slope_len_ball (lat A ⊔ lat B) (sub_lt_self θ o)).2
  rw [f p.le, f (sub_pos.2 l).le, sub_sub_cancel, div_le_iff₀ o] at u
  have le := twist_le (lat A) o.le
  have v := len_eq_of_le_left le (sub B ⊔ ball θ)
  rw [len_twist_left δ (lat A) (sub B ⊔ ball θ), (twist _).map_sup, twist_ball, twist_sub, neg_add_eq_sub] at v
  have w := len_eq_of_le_left (inf_le_left : Z ≤ _) (ball δ)
  have : len (lat A) (Z ⊔ ball δ) ≤ len (lat A) (twist δ (lat A) ⊔ (sub B ⊔ ball θ)) := by
    rw [← len_inf_of_le le_rfl (Z := twist δ _ ⊔ _), sup_inf_assoc_of_le _ le, sup_comm]
    refine len_mono_right _ (sup_le_sup (by simpa using (twist δ).mono (lat_le_ball A)) (le_inf inf_le_right ((inf_le_inf_left _ (lat_le_ball A)).trans ?_))) ⟨δ, le_sup_left⟩
    rw [sup_comm, sup_inf_assoc_of_le _ (ball_le_ball p.le), sup_comm]; rfl
  rw [len_lat_ball _ o.le] at w; rw [le_div_iff₀ o]; linarith

theorem Side.of_bounds [SteinbergRankThree.Datum] {n} {A : Stokes.Ring n} {v : A.B →+* SteinbergRankThree.Bop K} {S} {w k : ℝ} {i} {R : BaseWeightSlopes w → Divisor n → K.Mod Unit} (k0 : 0 ≤ k)
    (int : A.Keeps v fun _ => ball 0) (keeps : ∀ β, A.Keeps v (R β)) (le : ∀ β D, R β D ≤ ball 0)
    (up : ∀ {D θ}, D ∈ S → 0 ≤ θ → ∀ (t : Finset (BaseWeightSlopes w)) (γ : BaseWeightSlopes w), (∀ β ∈ t, γ.lo i ≤ β.lo i ∧ β.hi i ≤ γ.hi i) →
      len (t.sup (R · D)) (ball θ) ≤ θ * (k * (D.volume * (γ.hi i - γ.lo i + 2 * θ))))
    (rank : ∀ {D}, D ∈ S → ∀ β : BaseWeightSlopes w, k * (β.hi i - β.lo i) * Divisor.volume D ≤ rk (fib (R β D)))
    (apart : ∀ {D} {α β : BaseWeightSlopes w}, D ∈ S → α.hi i = β.lo i → ∀ᶠ θ in 𝓝[>] 0, rk (fib (R α D ⊓ (R β D ⊔ ball θ))) ≤ 0) :
    Side A v S (k * 4) (fun β : BaseWeightSlopes w => β.lo i) (·.hi i) R := by
  classical
  have both {D θ} {α β : BaseWeightSlopes w} (m : D ∈ S) (p : 0 ≤ θ) (e : α.hi i = β.lo i) : θ * (k * (β.hi i - α.lo i) * D.volume) ≤ len (R α D ⊔ R β D) (ball θ) :=
    (mul_rk_fib_le _ p (sup_le (le α D) (le β D)).within).trans' (mul_le_mul_of_nonneg_left ((rk_fib_add_le (apart m e)).trans' (by linarith [e ▸ rank m α, rank m β])) p)
  have nn (θ) (D : Divisor n) : 0 ≤ k * θ ^ 2 * D.volume := by have := volume_nonneg D; positivity
  refine ⟨by positivity, int, keeps, le, fun {t γ θ} p k D m => ?_, fun {α β γ θ} p a b c D m => ?_, fun {α β θ} p e D m => ?_⟩
  · have x := le γ D; have y := Finset.sup_le (s := t) fun β _ => le β D
    have u := up m p (insert γ t) γ (by simpa)
    rw [Finset.sup_insert, sup_comm, len_sup_eq (t.sup (R · D)) (R γ D) (ball θ)] at u
    rw [Finset.sup_apply]; linarith [mul_rk_fib_le (R γ D) p, mul_le_mul_of_nonneg_left (rank m γ) p, nn θ D]
  · have x := le γ D; have y := le α D; have z := le β D
    have u := up m p {γ, α, β} γ (by simpa [a, c] using ⟨by linarith [β.mem i], by linarith [α.mem i]⟩)
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton, len_sup_eq (R γ D) (R α D ⊔ R β D) (ball θ), a, ← c] at u
    linarith [both m p b, nn θ D]
  have x := le α D; have y := le β D
  have u (β) := up m p {β} β (by simp)
  simp only [Finset.sup_singleton] at u
  linarith [e ▸ u α, u β, both m p e, len_sup_eq (R α D) (R β D) (ball θ), len_eq_of_le_right (R α D) (le_sup_right (a := R β D) (b := ball θ))]

theorem len_sub_le (m : M ≲ ball 0) (n : N ≲ ball 0) (p : 0 ≤ θ) {T} (big : t + θ < T)
    (h : ∀ a b : ℚ, t ≤ a → a < b → b ≤ T → rk (lead a M) ≤ x * rk (lead b N) + ε) :
    len M (ball (t + θ)) - len M (ball t) ≤ x * (len N (ball (t + θ)) - len N (ball t)) + θ * ε := by
  have l := le_add_of_nonneg_right (a := t) p
  have i := (intervalIntegrable_rk_lead N t (t + θ)).const_mul x
  simpa [len_ball_add M l, len_ball_add N l, intervalIntegral.integral_add i] using intervalIntegral.integral_mono_on l (intervalIntegrable_rk_lead M ..)
    (i.add (intervalIntegrable_const (c := ε))) fun u k => ge_of_tendsto (((tendsto_rk_lead N u).const_mul x).add_const ε) <| by
      filter_upwards [Ioo_mem_nhdsGT (k.2.trans_lt big)] with w j
      obtain ⟨a, ua, aw⟩ := exists_rat_btwn j.1
      obtain ⟨b, -, lt, lim⟩ := Real.exists_seq_rat_strictAnti_tendsto w
      exact (monotone_rk_lead M ua.le).trans (ge_of_tendsto ((((tendsto_rk_lead N w).const_mul x).add_const ε).comp (tendsto_nhdsWithin_iff.2 ⟨lim, .of_forall lt⟩))
        ((lim.eventually_le_const j.2).mono fun n => h a _ (k.1.trans ua.le) (Rat.cast_lt.1 (aw.trans (lt n)))))

theorem len_sub_mem (m : M ≲ ball 0) (o : 0 ≤ t) (p : 0 < θ) (h : len M (ball (2 * (t + θ))) ≤ (t + θ) * v) :
    len M (ball (t + θ)) - len M (ball t) ∈ Set.Icc 0 (θ * v) := by
  have a := slope_len_ball M (lt_add_of_pos_right t p)
  have b := (slope_len_ball M (show t + θ < 2 * (t + θ) by linarith)).1
  rw [add_sub_cancel_left, Set.mem_Icc, le_div_iff₀ p, div_le_iff₀' p] at a
  exact ⟨(mul_nonneg (rk_nonneg _) p.le).trans a.1, a.2.trans (by gcongr; exact b.trans ((div_le_iff₀' (by linarith)).2 (by linarith [len_nonneg M (ball (t + θ))])))⟩

theorem abs_len_sub_le {k u E : ℝ} (m : M ≲ ball 0) (n : N ≲ ball 0) (t0 : 0 ≤ t) (θ0 : 0 < θ) (k0 : 0 < k) (x0 : 0 < x) (u0 : 0 < u) (v0 : 0 ≤ v) (ε0 : 0 ≤ ε) (E0 : 0 ≤ E)
    (a : ∀ θ > 0, len M (ball θ) ≤ k * θ * (x + 2 * θ) * v) (b : ∀ θ > 0, len N (ball θ) / u ≤ θ * v) (h : ∀ a b : ℚ, 0 ≤ a → a < b → E * b ≤ x →
      rk (lead a M) / (k * x) ≤ rk (lead b N) / u + ε * v ∧ rk (lead a N) / u ≤ rk (lead b M) / (k * x) + ε * v) :
    |len M (ball (t + θ)) - len M (ball t) - k * x * (len N (ball (t + θ)) / u - len N (ball t) / u)| ≤ k * θ * v * (ε * x + (4 * E + 16) * (t + θ)) := by
  rw [← sub_div]
  obtain l | l := le_or_gt x (E * (t + θ))
  · obtain ⟨p, q⟩ := len_sub_mem (v := 2 * k * (x + 4 * (t + θ)) * v) m t0 θ0 ((a _ (by positivity)).trans (by linarith))
    obtain ⟨r, s⟩ := len_sub_mem (v := 2 * v * u) n t0 θ0 (((div_le_iff₀ u0).1 (b _ (by positivity))).trans (by linarith))
    grw [abs_sub, abs_of_nonneg p, abs_of_nonneg (by positivity), q, s, ← mul_nonneg ε0 x0.le, l]; field_simp; nlinarith [show 0 ≤ v * (t + θ) by positivity]
  obtain ⟨T, big, le⟩ := (((continuous_const_mul E).tendsto _).eventually_le_const l).exists_gt
  replace h (a b : ℚ) (p : t ≤ a) (q) (r : b ≤ T) := h a b (by exact_mod_cast t0.trans p) q (by grw [r, le])
  have p := len_sub_le (x := k * x / u) (ε := k * x * (ε * v)) m n θ0.le big fun a b p q r => by have := (h a b p q r).1; field_simp at this ⊢; linarith
  have q := len_sub_le (x := u / (k * x)) (ε := u * (ε * v)) n m θ0.le big fun a b p q r => by have := (h a b p q r).2; field_simp at this ⊢; linarith
  grw [← show 0 ≤ (4 * E + 16) * (t + θ) by positivity, abs_le]
  constructor <;> field_simp at p q ⊢ <;> linarith

end SteinbergForms.Filling.Stokes
