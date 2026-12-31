import Gln.GaussianModel.QuaternionForms.Spectral.Lattice.Dissection

noncomputable section
namespace QuaternionForms.Plain
open GaussianFoundations.Laurent Set Function Filter Topology

variable {K R : Type} [OpField K] [NRing R] {γ : Type*} [MulAction 𝔖 γ] [Nominal γ]

section
variable {I : Type*} {F : Filter I} {x x' : I → K} {a b e e' f : K} {d : ℝ}

structure Fits (F : Filter I) (x : I → K) (e : K) : Prop where
  idem : e * e = e
  left (l) : Tendsto (fun i => ‖l * x i‖) F (𝓝 ‖l * e‖)
  right (r) : Tendsto (fun i => ‖x i * r‖) F (𝓝 ‖e * r‖)

theorem Fits.natural [F.NeBot] (h : Fits F x e) (k : Fits F x' e') (c : ∀ᶠ i in F, x' i * f = f * x i) : e' * f = f * e := by
  have p := le_of_tendsto_of_tendsto (h.left ((1 - e') * f)) (k.left (1 - e')) (c.mono fun i c => by
    simpa only [mul_assoc, c] using rank_mul_le_left ((1 - e') * x' i) f)
  have q := le_of_tendsto_of_tendsto (k.right (f * (1 - e))) (h.right (1 - e)) (c.mono fun i c => by
    simpa only [← mul_assoc, c] using rank_mul_le_right f (x i * (1 - e)))
  rw [IsIdempotentElem.one_sub_mul_self k.idem, norm_zero, norm_le_zero_iff] at p
  rw [IsIdempotentElem.mul_one_sub_self h.idem, norm_zero, norm_le_zero_iff] at q
  linear_combination (norm := noncomm_ring) q - p

theorem near_of_commute (c : Commute a b) (h : d ≤ ‖a * b‖) (l : K) : ‖l * a‖ ≤ ‖l * b‖ + (‖a‖ - d) ∧ ‖a * l‖ ≤ ‖b * l‖ + (‖a‖ - d) := by
  have p := rank_frobenius l a b
  have q := rank_frobenius b a l
  rw [c.right_comm] at p
  rw [← c.eq, mul_assoc] at q
  constructor <;> linarith [rank_mul_le_left (l * b) a, rank_mul_le_right a (b * l)]

theorem exists_near_idem (a : K) : ∃ e : K, e * e = e ∧ ∀ l, ‖l * e‖ ≤ ‖l * a‖ ∧ ‖e * l‖ ≤ ‖a * l‖ ∧
    ‖l * a‖ ≤ ‖l * e‖ + (‖a‖ - ‖a * a‖) ∧ ‖a * l‖ ≤ ‖e * l‖ + (‖a‖ - ‖a * a‖) := by
  obtain ⟨y, p, q⟩ : ∃ y, a * (a * y * a) * a = a * a ∧ y * (a * a) * y = y := by
    obtain ⟨y, q⟩ := OpField.regular (a * a)
    exact ⟨y * (a * a) * y, by linear_combination (norm := noncomm_ring) q * (y * a * a + 1),
      by linear_combination (norm := noncomm_ring) y * q * (y * a * a + 1) * y⟩
  refine ⟨a * y * a, by linear_combination (norm := noncomm_ring) a * q * a, fun l => ?_⟩
  have := p ▸ rank_mul_le_mid a (a * y * a) a
  have := rank_frobenius l a (y * a)
  have := rank_frobenius (a * y) a l
  have := rank_mul_le_left (l * a) (y * a)
  have := rank_mul_le_right (a * y) (a * l)
  simp only [mul_assoc] at *
  and_intros <;> linarith

theorem exists_fits [F.NeBot] (t : Tendsto (‖x ·‖) F (𝓝 d)) (c : ∀ᶠ i in F, ∀ᶠ j in F, Commute (x i) (x j) ∧ d ≤ ‖x i * x j‖) : ∃ e, Fits F x e := by
  choose E idem h using fun i => exists_near_idem (x i)
  have sq : ∀ᶠ i in F, d ≤ ‖x i * x i‖ := c.mono fun i c => by
    simpa using ge_of_tendsto ((t.sub_const d).const_add _) (c.mono fun j c => c.2.trans (near_of_commute c.1.symm (c.1.eq ▸ c.2) (x i)).1)
  obtain ⟨e, l⟩ : ∃ e, Tendsto E F (𝓝 e) := by
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε p => ?_⟩)
    have s := sq.and (t.eventually_lt_const (show d < d + ε / 8 by linarith))
    obtain ⟨i, c, _, _⟩ := (c.and s).exists
    refine ⟨Metric.ball (E i) (ε / 2), mem_map.2 ?_, fun a (m : dist _ _ < _) b (n : dist _ _ < _) => by linarith [dist_triangle_right a b (E i)]⟩
    filter_upwards [c, s] with j ⟨c, r⟩ ⟨_, _⟩
    have u := (h i (1 - E i)).2.2.1
    have w := (h j (1 - E j)).2.2.2
    rw [IsIdempotentElem.one_sub_mul_self (idem i), norm_zero] at u
    rw [IsIdempotentElem.mul_one_sub_self (idem j), norm_zero] at w
    rw [mem_preimage, mem_ball_iff_norm, show E j - E i = (1 - E i) * E j - E i * (1 - E j) by noncomm_ring]
    refine (norm_sub_le ..).trans_lt ?_
    linarith [(h j (1 - E i)).1, (h i (1 - E j)).2.1, (near_of_commute c r (1 - E j)).2, (near_of_commute c.symm (c.eq ▸ r) (1 - E i)).1]
  have k {u w : I → ℝ} {r} (l : Tendsto u F (𝓝 r)) (p : ∀ i, u i ≤ w i) (q : ∀ i, w i ≤ u i + (‖x i‖ - ‖x i * x i‖)) : Tendsto w F (𝓝 r) :=
    l.squeeze' (by simpa using l.add (t.sub_const d)) (.of_forall p) (sq.mono fun i _ => by linarith [q i])
  exact ⟨e, tendsto_nhds_unique ((l.mul l).congr idem) l, fun a => k (l.const_mul a).norm (fun i => (h i a).1) fun i => (h i a).2.2.1,
    fun a => k (l.mul_const a).norm (fun i => (h i a).2.1) fun i => (h i a).2.2.2⟩

end

variable {ρ ρ' ρ'' τ : Act R K} {a b c : R} {f : K} {m n : ℕ}

def powers (a : R) : Filter R where
  sets := {s | ∃ z : Frame, ∀ᶠ n in atTop, ∀ b, IsPow a n b → b ⫫ z → b ∈ s}
  univ_sets := by simp
  sets_of_superset h l := h.imp fun _ h => h.mono fun _ h b p q => l (h b p q)
  inter_sets := fun ⟨z, h⟩ ⟨w, k⟩ => (exists_frame (z, w)).imp fun _ l => (h.and k).mono fun _ h b p q =>
    (apart_prod.1 (l.of_frame q)).imp (h.1 b p) (h.2 b p)

instance : (powers a).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨z, h⟩ => let ⟨n, h⟩ := h.exists; ⟨_, h _ (isPow_tensorPower z n a) (by simp)⟩

theorem powers_apart (z : γ) : ∀ᶠ b in powers a, b ⫫ z := (exists_frame z).imp fun _ l => .of_forall fun _ _ _ => l.of_frame
theorem powers_isPow : ∀ᶠ b in powers a, ∃ n, IsPow a n b := ⟨default, .of_forall fun n _ p _ => ⟨n, p⟩⟩

theorem rank_pow_le (h : IsPow a m b) (k : IsPow a n c) (p : b ⫫ ρ) (q : c ⫫ ρ) (l : m ≤ n) : ‖ρ c‖ ≤ ‖ρ b‖ := by
  obtain ⟨n, rfl⟩ := exists_add_of_le l
  obtain ⟨c, d, o, -, -, rfl, q, -⟩ := k.split q
  obtain ⟨g, rfl⟩ := h.exists_smul o
  obtain ⟨k, e, f⟩ := p.exists_glue (g := g) (h := 1) (by simpa)
  rw [map_mul, ← e, Act.smul_eq_iff.1 (f.trans (one_smul ..))]
  exact (rank_mul_le_left ..).trans (by simp)

def ranks (ρ : Act R K) (a : R) : Set ℝ := {r | ∃ n b, IsPow a n b ∧ b ⫫ ρ ∧ r = ‖ρ b‖}

theorem sInf_ranks_le (h : IsPow a n b) (p : b ⫫ ρ) : sInf (ranks ρ a) ≤ ‖ρ b‖ :=
  csInf_le ⟨0, fun _ ⟨_, _, _, _, e⟩ => e ▸ norm_nonneg _⟩ ⟨n, b, h, p, rfl⟩

theorem eventually_near_sInf {ε : ℝ} (p : 0 < ε) : ∀ᶠ n in atTop, ∀ b, IsPow a n b → b ⫫ ρ → dist ‖ρ b‖ (sInf (ranks ρ a)) < ε := by
  obtain ⟨_, ⟨m, b, h, p, rfl⟩, l⟩ := Real.lt_sInf_add_pos (s := ranks ρ a) ⟨_, 0, 1, .zero, one_apart, rfl⟩ p
  filter_upwards [eventually_ge_atTop m] with n o c k q
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (sInf_ranks_le k q))]
  linarith [rank_pow_le h k p q o]

theorem tendsto_sInf : Tendsto (‖ρ ·‖) (powers a) (𝓝 (sInf (ranks ρ a))) := Metric.tendsto_nhds.2 fun _ p =>
  (exists_frame ρ).imp fun _ l => (eventually_near_sInf p).mono fun _ h b p q => h b p (l.of_frame q)

theorem exists_fits_powers (ρ : Act R K) (a : R) : ∃ e, Fits (powers a) ρ e := exists_fits tendsto_sInf <| by
  filter_upwards [powers_isPow, powers_apart ρ] with b ⟨_, h⟩ p
  filter_upwards [powers_isPow, powers_apart ρ, powers_apart b] with c ⟨_, k⟩ q r
  exact ⟨r.symm.comm.map ρ, map_mul ρ b c ▸ sInf_ranks_le (h.mul k r.symm) (mul_apart p q)⟩

def fittingProjection (ρ : Act R K) (a : R) : K := (exists_fits_powers ρ a).choose

theorem fits (ρ : Act R K) (a : R) : Fits (powers a) ρ (fittingProjection ρ a) := (exists_fits_powers ρ a).choose_spec
theorem tendsto_norm_powers_fitting (ρ : Act R K) (a : R) : Tendsto (‖ρ ·‖) (powers a) (𝓝 ‖fittingProjection ρ a‖) := by simpa using (fits ρ a).left 1
theorem norm_fitting_eq_sInf_ranks : ‖fittingProjection ρ a‖ = sInf (ranks ρ a) := tendsto_nhds_unique (tendsto_norm_powers_fitting ρ a) tendsto_sInf
@[simp] theorem fitting_mul_self : fittingProjection ρ a * fittingProjection ρ a = fittingProjection ρ a := (fits ρ a).idem

theorem tendsto_pow {p : ℕ → R} (h : ∀ n, IsPow a n (p n)) (k : ∀ n, p n ⫫ ρ) : Tendsto (fun n => ‖ρ (p n)‖) atTop (𝓝 ‖fittingProjection ρ a‖) :=
  norm_fitting_eq_sInf_ranks (ρ := ρ) ▸ Metric.tendsto_nhds.2 fun _ p => (eventually_near_sInf p).mono fun n e => e _ (h n) (k n)

theorem fitting_mul_of_maps (m : ρ.Maps τ f) : fittingProjection τ a * f = f * fittingProjection ρ a :=
  let ⟨z, h⟩ := m.exists_frame; (fits ρ a).natural (fits τ a) ((powers_apart z).mono h)

@[simp] theorem act_one_mul_fitting : ρ 1 * fittingProjection ρ a = fittingProjection ρ a := by simpa [sub_mul, sub_eq_zero, eq_comm (a := (0 : ℝ))] using (fits ρ a).left (ρ 1 - 1)
@[simp] theorem fitting_mul_act_one : fittingProjection ρ a * ρ 1 = fittingProjection ρ a := by simp [fitting_mul_of_maps (.refl ρ)]

theorem act_mul_fitting_comm (b) : ρ b * fittingProjection ρ a = fittingProjection ρ a * ρ b := ((fits ρ a).natural (fits ρ a) ((powers_apart b).mono fun _ p => p.comm.map ρ)).symm
theorem maps_fitting : ρ.Maps ρ (fittingProjection ρ a) := .of () act_one_mul_fitting fun b _ => act_mul_fitting_comm b

theorem fittingProjection_summand (d : ρ.IsSummandQuotient ρ' ρ'') : fittingProjection ρ' a = fittingProjection ρ a * ρ' 1 := by simp [fitting_mul_of_maps d.sub]
theorem fitting_quotient (d : ρ.IsSummandQuotient ρ' ρ'') : fittingProjection ρ'' a = ρ'' 1 * fittingProjection ρ a := by simp [← fitting_mul_of_maps d.quot]

theorem norm_fitting_eq_add (d : ρ.IsSummandQuotient ρ' ρ'') : ‖fittingProjection ρ a‖ = ‖fittingProjection ρ' a‖ + ‖fittingProjection ρ'' a‖ := by
  refine le_antisymm ?_ ?_
  · have : fittingProjection ρ a = fittingProjection ρ' a * fittingProjection ρ a + fittingProjection ρ a * fittingProjection ρ'' a := by simp [fittingProjection_summand d, fitting_quotient d, ← mul_assoc, ← add_mul, ← mul_add, d.add]
    exact this ▸ norm_add_le_of_le (rank_mul_le_left ..) (rank_mul_le_right ..)
  · have := rank_frobenius (ρ'' 1) (fittingProjection ρ a) (ρ' 1)
    rw [show ρ'' 1 * fittingProjection ρ a * ρ' 1 = 0 by rw [mul_assoc, fitting_mul_of_maps d.sub, ← mul_assoc, d.quot_mul_sub, zero_mul]] at this
    simpa [fittingProjection_summand d, fitting_quotient d, add_comm] using this

end QuaternionForms.Plain
