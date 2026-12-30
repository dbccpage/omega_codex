import Gln.Reciprocity.FontaineMazur.Local.Transport.Lie
import Gln.Reciprocity.FontaineMazur.Local.Transport.AlmostEveryPlace
import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.OneVariableHypotheses

noncomputable section

open MeasureTheory Set Real Filter Topology Function NumberField
open scoped NNReal

namespace FontaineMazurTheory.Local.Tower

open Transport Principle

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ} (T : Tower K Ω G) {q : ℕ} {v : T.Place} {𝔔 : Ideal (𝓞 Ω)} {x : Pt K} {j : K}

variable (𝔔) in
def adicInertia : Subgroup K := T.rep.ker ⊓ (𝔔.inertia Gal(Ω/ℚ)).comap T.gal

variable {T}

theorem mem_adicInertia : j ∈ T.adicInertia 𝔔 ↔ T.rep j = 1 ∧ T.gal j ∈ 𝔔.inertia Gal(Ω/ℚ) := Iff.rfl

open Classical in
theorem len_of_mem_adicInertia (h : j ∈ T.adicInertia 𝔔) (N M) :
    (T.gauge N M).len ⟨0, j⟩ = if T.gal j ∈ N then 0 else 1 := by
  simp [(T.lieDist_eq_zero j 1).2 (by simpa using h.1)]

namespace IsCentre

variable (centre : T.IsCentre q v 𝔔)
include centre

theorem exists_degree (mem : x ∈ localSet (T.kernel v)) (nonneg : 0 ≤ x.u) : ∃ d : ℕ, x.u = d * log q := by
  obtain ⟨d, e⟩ := centre.isPrimeKernel.exists_degree x mem
  lift d to ℕ using Int.cast_nonneg_iff.1 (nonneg_of_mul_nonneg_left (e ▸ nonneg) centre.isPrimeKernel.log_pos)
  exact ⟨d, mod_cast e⟩

theorem conj_mem (mem : x ∈ localSet (T.kernel v)) (nonneg : 0 ≤ x.u) (h : j ∈ T.adicInertia 𝔔) :
    x.sheet * j * x.sheet⁻¹ ∈ T.adicInertia 𝔔 ∧ x.sheet⁻¹ * j * x.sheet ∈ T.adicInertia 𝔔 := by
  obtain ⟨d, e⟩ := centre.exists_degree mem nonneg
  have := centre.isMaximal
  have keep (y : 𝓞 Ω) := (centre.isFrobeniusPow x mem d e).smul_mem_iff (x := y) (one_pos.trans centre.isPrimeKernel.one_lt)
  refine ⟨⟨T.rep.normal_ker.conj_mem _ h.1 _, fun y => ?_⟩, T.rep.normal_ker.conj_mem' _ h.1 _, fun y => (keep _).1 ?_⟩
  · simpa [smul_sub, mul_smul] using (keep _).2 (h.2 ((T.gal x.sheet)⁻¹ • y))
  · simpa [smul_sub, mul_smul] using h.2 (T.gal x.sheet • y)

theorem exists_mass : ∃ c > (0 : ℝ), ∃ r₀ > (0 : ℝ), ∀ (N : Level Ω) (M : ℝ≥0) {x} {r θ : ℝ}, x ∈ localSet (T.kernel v) →
    0 < r → r ≤ r₀ → M * (2 * r) < θ → ∀ᶠ φ in recurrenceFilter₂ (T.kernel v), ∀ᶠ w in T.near v,
      .ofReal (4 * (c / r) ^ T.rank ^ 2)⁻¹ ≤
        T.kernel w {ψ | ∃ j ∈ T.adicInertia 𝔔, (T.gauge N M).dist (⟨0, j⟩ * (.central φ.u * x⁻¹)) ψ ≤ θ} := by
  obtain ⟨r₀, pos, lift⟩ := T.exists_radius_lift
  obtain ⟨c, c0, net⟩ := T.exists_lie_net
  have H := centre.isPrimeKernel
  refine ⟨c, c0, min r₀ 1, by positivity, fun N M x r θ mem r0 le small => ?_⟩
  obtain ⟨s, sub, card, cover⟩ := net {h | h ∈ localSet (T.kernel v) ∧ h.u = 0} Pt.sheet r0 (le.trans (min_le_right ..))
  have s0 : 0 < s.card := Finset.card_pos.2 ((cover 1 ⟨.inl rfl, rfl⟩).imp fun _ => And.left)
  obtain ⟨d₀, mass⟩ := eventually_atTop.1 <| H.eventually_le_measure (O := {h | T.lieDist h.sheet 1 < r})
    (isOpen_lt (by fun_prop) continuous_const) s id (fun _ h => sub h) fun h a b =>
      (cover h ⟨a, b⟩).imp fun g hg => ⟨hg.1, by simpa [← T.lieDist_mul_left _ 1 g.sheet] using hg.2⟩
  have one : ∀ᶠ k : K in 𝓝 1, T.gal k ∈ N ∧ T.lieDist k 1 < r :=
    ((N.isOpen.preimage T.continuous_gal).inter (isOpen_lt (f := fun k => T.lieDist k 1) (by fun_prop) continuous_const)).mem_nhds
      ⟨by simp, by simpa⟩
  filter_upwards [inter_mem_inf (mem_principal_self _) (inter_mem_inf
    (preimage_mem_comap (Ici_mem_atTop (d₀ * log q + x.u))) (preimage_mem_comap one))] with φ ⟨hφ, (large : _ ≤ φ.u), level, lie⟩
  have mem' := H.mul_mem hφ (H.inv_mem mem)
  have far : d₀ * log q ≤ (φ * x⁻¹).u := by simpa [← sub_eq_add_neg, le_sub_iff_add_le]
  obtain ⟨d, degree⟩ := centre.exists_degree mem' (far.trans' (by positivity))
  replace mass := mass d (Nat.cast_le.1 (le_of_mul_le_mul_right (degree ▸ far) H.log_pos)) _ mem' degree
  let O := ⋃ j ∈ T.adicInertia 𝔔, {ψ | (T.gauge N M).dist (⟨0, j⟩ * (.central φ.u * x⁻¹)) ψ < θ}
  have hO : IsOpen O := isOpen_biUnion fun _ _ =>
    isOpen_lt ((T.gauge N M).continuous.comp (continuous_const.mul continuous_id)) continuous_const
  refine mem_of_superset (mem_generate_of_mem ⟨O, .ofReal (4 * (c / r) ^ T.rank ^ 2)⁻¹, hO, ?_, rfl⟩) fun w hw =>
    hw.out.le.trans (measure_mono (iUnion₂_subset fun j hj ψ h => ⟨j, hj, h.out.le⟩))
  refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_) ((ENNReal.ofReal_le_of_le_toReal mass).trans ?_)
  · gcongr ?_⁻¹
    linarith [(Nat.cast_pos (α := ℝ)).2 s0]
  rw [← measure_inter_localSet]
  refine measure_mono fun ψ ⟨⟨eq, near⟩, hψ⟩ => ?_
  have hh := H.mul_mem hψ (H.inv_mem mem')
  obtain ⟨h, rfl⟩ := mul_right_surjective (φ * x⁻¹) ψ
  simp only [mem_setOf_eq, mul_inv_cancel_right] at near hh
  have zero : h.u = 0 := by simpa [← degree] using eq
  obtain ⟨j, rep, gal⟩ := lift _ (near.trans_le (le.trans (min_le_left ..)))
  refine mem_iUnion₂.2 ⟨j, mem_adicInertia.2 ⟨rep, gal ▸ isFrobeniusPow_zero.1 (centre.isFrobeniusPow h hh 0 (by simpa))⟩, ?_⟩
  have conj : (⟨0, j⟩ * (.central φ.u * x⁻¹) : Pt K)⁻¹ * (h * (φ * x⁻¹)) = x * (⟨0, j⁻¹ * (h.sheet * φ.sheet)⟩ * x⁻¹) := by
    ext <;> simp [zero, mul_assoc]
  rw [mem_setOf_eq, Gauge.dist, conj, Gauge.len_comm, inv_mul_cancel_right, gauge_len, if_pos (by simpa [gal])]
  have : T.lieDist (j⁻¹ * (h.sheet * φ.sheet)) 1 ≤ 2 * r := by
    rw [← T.lieDist_mul_left _ _ j, mul_inv_cancel_left, mul_one]
    have := T.lieDist_mul_left φ.sheet 1 h.sheet
    rw [mul_one] at this
    linarith [T.lieDist_triangle (h.sheet * φ.sheet) h.sheet j, T.lieDist_triangle h.sheet 1 j,
      (T.lieDist_eq_zero 1 j).2 (by simp [rep])]
  simpa using (mul_le_mul_of_nonneg_left this M.coe_nonneg).trans_lt small

theorem eventually_isMove (N : ℕ → Level Ω) {M' M : ℕ → ℝ≥0} (le : ∀ k, M' k ≤ M k) (one_le : ∀ k, 1 ≤ M k) {x : ℕ → Pt K}
    (mem : ∀ k, x k ∈ localSet (T.kernel v)) (nonneg : ∀ k, 0 ≤ (x k).u)
    (far : ∀ᶠ k in atTop, (M k : ℝ) ^ T.rank ^ 2 ≤ (x k).freq) (C : ℕ) {b : ℝ} (hb : 1 ≤ b) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ φ in recurrenceFilter₂ (T.kernel v), ∀ᶠ A in (T.near v).smallSets,
      (∀ w ∈ A, IsPrimeKernel q (T.kernel w) ∧ T.kernel w (T.nontrivialOnLevelPoints (N k)) ≤ .ofReal (exp (margin k))) →
      ∀ r ≥ (0 : ℝ), IsMove T.toSites (T.gauge (N k) (M' k)) A (T.adicInertia 𝔔) (x k) (.central φ.u) ((k : ℝ) ^ C)⁻¹
        (b * exp (-r - 2 * margin k)) (b * exp (φ.u - r)) := by
  obtain ⟨c, c0, r₀, pos, mass⟩ := centre.exists_mass
  generalize T.rank ^ 2 = n at *
  filter_upwards [far, tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 : ℝ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop r₀⁻¹, eventually_le_exp_margin (4 * b * c ^ n) (C + (C + 1) * n)]
    with k far two large poly
  have M1 : (1 : ℝ) ≤ M k := one_le k
  have k1 : (1 : ℝ) ≤ k := by linarith
  replace mass := mass (N k) (M' k) (r := (M k * k ^ (C + 1) : ℝ)⁻¹) (θ := ((k : ℝ) ^ C)⁻¹) (mem k) (by positivity)
    (inv_le_of_inv_le₀ pos (by grw [large, ← M1, one_mul]; exact le_self_pow₀ k1 (by omega)))
    ((mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (le k)) (by positivity)).trans_lt (by rw [pow_succ]; field_simp; exact two))
  filter_upwards [mass, mem_inf_of_right (mem_inf_of_left (preimage_mem_comap (Ici_mem_atTop ((x k).u + 1 / 2))))]
    with φ mass apart
  filter_upwards [mass.smallSets] with A mass nice r r0
  have w0 := margin_nonneg k
  refine ⟨fun j hj => ?_, fun j hj => by simpa using (centre.conj_mem (mem k) (nonneg k) hj).1, apart,
    exp (-r - margin k), _, exp (margin k), exp_pos _, exp_le_one_iff.2 (by linarith), (exp_pos _).le, ?_, ?_,
    fun w hw => ⟨mass w hw, (nice w hw).2.trans' ?_⟩⟩
  · rw [len_of_mem_adicInertia hj]; split_ifs <;> simp
  · rw [show -r - 2 * margin k = -r - margin k - margin k by ring, exp_sub _ (margin k)]
    calc _ ≤ b * (exp (-r - margin k) / (4 * b * c ^ n * k ^ (C + (C + 1) * n))) := by gcongr
      _ ≤ _ := by
        grw [← far]
        rw [div_inv_eq_mul, mul_pow, mul_pow, ← pow_mul, pow_add]
        apply le_of_eq; field_simp
  · grw [← hb, one_mul, Pt.freq, ← exp_add, ← exp_add]
    simp
  rw [← measure_inter_localSet]
  refine measure_mono fun ψ ⟨⟨j, hj, long, near⟩, hψ⟩ => ⟨(nice w hw).1.u_eq (φ := 1) (.inl rfl) hψ ?_, fun level => ?_⟩
  · have two : log 2 ≤ log q := log_le_log two_pos (mod_cast centre.isPrimeKernel.one_lt)
    have := ((Gauge.abs_u_le _ _).trans_lt near).trans_le (two.trans' (by linarith [log_two_gt_d9]))
    simpa using this
  · have out : T.gal j ∉ N k := fun h => by rw [len_of_mem_adicInertia hj, if_pos h] at long; linarith
    rw [Gauge.dist, gauge_len, if_neg (by simpa [mul_mem_cancel_right level] using out)] at near
    exact near.not_ge (le_add_of_nonneg_of_le
      (add_nonneg (by positivity) (mul_nonneg (M' k).coe_nonneg (T.lieDist_nonneg ..))) (by norm_num))

end IsCentre

end FontaineMazurTheory.Local.Tower
