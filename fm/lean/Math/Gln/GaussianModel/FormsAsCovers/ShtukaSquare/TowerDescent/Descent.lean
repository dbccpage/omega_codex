import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Tower
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.Automorphisms

namespace FormsAsCovers.Blur.True
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety
open scoped Pointwise ENNReal

variable {K F σ : Type} [OpField K] [OpField F] [Consts K F] [Serves K F] [Fintype σ] {d : ℕ} [NeZero d]

theorem exists_killer (a : F) : ∃ y, a * y * a = a ∧ ‖1 - a * y‖ = 1 - ‖a‖ ∧ ‖1 - y * a‖ = 1 - ‖a‖ := by
  obtain ⟨y, e⟩ := OpField.regular a
  refine ⟨y, e, ?_, ?_⟩
  · rw [rank_one_sub (show a * y * (a * y) = _ by rw [← mul_assoc, e]), (rank_mul_le_left a y).antisymm (by simpa only [e] using rank_mul_le_left (a * y) a)]
  · rw [mul_assoc] at e
    rw [rank_one_sub (show y * a * (y * a) = _ by rw [mul_assoc, e]), (rank_mul_le_right y a).antisymm (by simpa only [e] using rank_mul_le_right a (y * a))]

theorem mem_span_of_rank {a b : F} (h : ‖b‖ ≤ ‖a * b‖) : b ∈ Ideal.span {a * b} := by
  obtain ⟨y, e, -, r⟩ := exists_killer (a * b)
  obtain ⟨z, f, -, s⟩ := exists_killer b
  have zero : b * (1 - z * b) = 0 := by linear_combination (norm := noncomm_ring) -f
  have same : (1 - y * (a * b)) * (1 - z * b) = 1 - z * b := by linear_combination (norm := noncomm_ring) -(y * a * zero)
  obtain ⟨c, k⟩ := mul_dvd_of_rank (a := 1 - y * (a * b)) (b := 1 - z * b) (by rw [same]; linarith)
  rw [same] at k
  exact Ideal.mem_span_singleton'.2 ⟨b * y, by linear_combination (norm := noncomm_ring) -(b * k) - zero * c⟩

variable (K) in
theorem exists_stack (a b : F) : ∃ γ δ, a ∈ Ideal.span {emb K F γ * a + emb K F δ * b} ∧ b ∈ Ideal.span {emb K F γ * a + emb K F δ * b} := by
  obtain ⟨y, -, -, r⟩ := exists_killer a
  obtain ⟨e, i, rank⟩ := exists_idempotent (R := K) (norm_nonneg a) (GaussianFoundations.Laurent.rank_le_one a)
  obtain ⟨γ, p⟩ := exists_rank_mul_const K (emb K F e) a
  obtain ⟨δ, q⟩ := exists_rank_mul_const K (emb K F (1 - e)) (b * (1 - y * a))
  refine ⟨e * γ, (1 - e) * δ, ?_⟩
  have m := Ideal.mem_span_singleton_self (emb K F (e * γ) * a + emb K F ((1 - e) * δ) * b)
  generalize Ideal.span {emb K F (e * γ) * a + emb K F ((1 - e) * δ) * b} = I at m
  have j : emb K F e * emb K F e = emb K F e := by rw [← map_mul]; exact congrArg _ i
  have first : a ∈ I := (Ideal.span_singleton_le_iff_mem _).2 (by
    convert I.mul_mem_left (emb K F e) m using 1
    simp only [map_mul, map_sub, map_one]; linear_combination (norm := noncomm_ring) j * (emb K F δ * b - emb K F γ * a))
    (mem_span_of_rank (p.ge.trans' (by simp [rank])))
  have second : b * (1 - y * a) ∈ I := (Ideal.span_singleton_le_iff_mem _).2 (by
    convert I.sub_mem m (I.mul_mem_left (emb K F (e * γ) + emb K F ((1 - e) * δ) * b * y) first) using 1
    simp only [map_mul]; noncomm_ring)
    (mem_span_of_rank (q.ge.trans' (le_min (by rw [OpHom.rank_map, rank_one_sub i, rank, ← r]; exact rank_mul_le_right ..) le_rfl)))
  exact ⟨first, by convert I.add_mem second (I.mul_mem_left (b * y) first) using 1; noncomm_ring⟩

namespace Tower
variable (X : Tower K F late σ d) {a b t e : σ → ℝ} {s τ : UltraPower F late} {ε u : ℝ}
local notation "R" => UltraPower F late

omit [Serves K F] in
theorem Rk_unit (m : τ ∈ X.𝒜 e) (i : IsUnit τ) (s t) : Rk (X.im s t) (X.im (s * τ) (t - e)) ≤ .ofReal (X.len t - X.len (t - e)) := by
  rw [im_mul, ENNReal.ofReal_sub _ (X.len_nonneg _), ← Rk_Γ, ← Rk_Γ]
  refine (Rk.map_le ..).trans (ENNReal.le_sub_of_add_le_right (Rk_ne_top (X.fg_Γ _) _) ?_)
  rw [← X.Rk_map i (X.Γ (t - e))]; exact (Rk.add_of_le (Y := X.im τ (t - e)) (by simpa using X.mem_𝒜.1 m (t - e)) bot_le).le

theorem Rk_small (m : s ∈ X.𝒜 a) (p : Pos (a + t)) : Rk (X.im s t) ⊥ ≤ .ofReal (‖s‖ * X.len (a + t)) := by
  obtain ⟨y, e, r, -⟩ := exists_killer s
  have l := (Diagonal.le_Rk_im X (1 - s * y) p).trans <| le_trans (Rk.anti_right (by
    rw [← im_mul, sub_mul, e, one_mul, sub_self]; rintro _ ⟨_, -, rfl⟩; exact zero_smul R _)) (Rk.map_le (X.act (1 - s * y)) (X.Γ (a + t)) (X.im s t))
  have sum := (add_le_add l le_rfl).trans (Rk.add_of_le (X.mem_𝒜.1 m t) bot_le).le
  refine (ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top sum).trans ?_
  rw [Rk_Γ, ← ENNReal.ofReal_sub _ (mul_nonneg (norm_nonneg _) (X.len_nonneg _)), r]; exact ENNReal.ofReal_le_ofReal (by linarith)

theorem exists_point {a t : σ → ℚ} {C : Set F} [Fintype C] (sub : C ⊆ X.scalars a) (p : 0 < u)
    (h : ∀ c < 1, ∀ᶠ i in late, c ≤ excess K (X.κ i * u) (C * X.pad t i) ∅) (w z : R) :
    ∃ P ∈ X.𝒜 (real a), ‖P * z‖ ≤ ‖z‖ / Fintype.card C ∧ .ofReal (‖w‖ / Fintype.card C * u) ≤ Rk (X.im (P * w) (real t)) ⊥ := by
  classical
  have := (nonempty_of h).to_subtype
  obtain ⟨o⟩ := id this
  have scalar (c : C) := isScalar_mk (c := fun _ => c.1) (.of_forall fun _ => X.scalar (sub c.2))
  have lower (s : R) : .ofReal (‖s‖ * u) ≤ Rk (X.image (fun c : C => s * .mk late fun _ => c.1) fun _ => real t) ⊥ := by
    obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s
    simp only [← map_mul]
    refine Diagonal.le_Rk_image X p fun ε q => ((UltraPower.tendsto_rank late s).eventually_const_le (sub_lt_self _ (half_pos q))).mono fun n l =>
      (h _ (sub_lt_self 1 (half_pos q))).mono fun i k => le_trans ?_ ((le_excess_single (K := K) (C.toFinite.mul (X.finite t i)) (mul_pos (Nat.cast_pos.2 (X.κ_pos i)) p) (s n)).trans
        (excess_mono le_rfl (tens_subset.2 ?_) subset_rfl))
    · nlinarith [norm_nonneg (s n), GaussianFoundations.Laurent.rank_le_one (s n)]
    rintro _ rfl _ ⟨c, m, y, k, rfl⟩
    exact mem_iUnion.2 ⟨⟨c, m⟩, mem_tens.2 ⟨_, rfl, y, by simpa, by simp only [Pi.mul_apply, map_mul, (X.scalar (sub m)).odd_eq_self, (X.scalar (sub m)).ev_eq, mul_assoc]⟩⟩
  obtain ⟨E, mem, mul, rank, apart⟩ : ∃ E : C → C → R, (∀ i j, E i j ∈ X.𝒜 0) ∧ (∀ i j k l, E i j * E k l = if j = k then E i l else 0) ∧ ‖E o o‖ = (Fintype.card C : ℝ)⁻¹ ∧
      ∀ i j, E i j ⫫ w ∧ E i j ⫫ z := by
    obtain ⟨E, mul, -, r⟩ := GaussianFoundations.Laurent.exists_matrix_units (UltraPower K late) C
    obtain ⟨g, k⟩ := Volume.exists_sep (Finset.univ.image fun i : C × C => emb _ R (E i.1 i.2)) {w, z}
    refine ⟨fun i j => emb _ R (g • E i j), fun _ _ => X.const_mem _, fun i j k l => ?_, by rw [OpHom.rank_map, rank_smul, r], fun i j => ?_⟩
    · rw [← map_mul, ← smul_mul', mul]; split <;> simp only [smul_zero, map_zero]
    have := k _ (Finset.smul_mem_smul_finset (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))))
    dsimp only; rw [map_smul]; exact ⟨this w (by simp), this z (by simp)⟩
  obtain ⟨P, eq⟩ : ∃ P, P = ∑ c : C, (UltraPower.mk late fun _ => c.1) * E o c := ⟨_, rfl⟩
  refine ⟨P, eq ▸ sum_mem fun c _ => by simpa only [add_zero] using X.mul_mem (X.scalar_mem (a := real a) (.of_forall fun n => (approx_rat a n).symm ▸ sub c.2)) (mem o c), ?_, ?_⟩
  · have e : E o o * P = P := by simp only [eq, Finset.mul_sum, ← ((scalar _).commute _).left_comm, mul, ite_true]
    have c : Commute P z := eq ▸ .sum_left _ _ _ fun c _ => ((scalar c).commute z).mul_left (apart o c).2.commute
    rw [← e, mul_assoc, c.eq, ← mul_assoc]
    exact (rank_mul_le_left ..).trans (by rw [(apart o o).2.rank_mul, rank, inv_mul_eq_div])
  refine le_trans (by rw [(apart o o).1.rank_mul, rank, inv_mul_eq_div]) ((lower (E o o * w)).trans (Rk.mono_left (iSup_le fun c => ?_)))
  have e : P * E c o = (UltraPower.mk late fun _ => c.1) * E o o := by simp only [eq, Finset.sum_mul, mul_assoc, mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  dsimp only
  rw [← ((scalar c).commute _).eq, ← mul_assoc, ← e, (apart c o).1.commute.right_comm, im_mul]
  exact Submodule.map_mono (by simpa only [zero_add] using X.mem_𝒜.1 (mem c o) (real t))

omit [Serves K F] [NeZero d] in
theorem exists_thin (t) (p : 0 < ε) : ∃ e : σ → ℚ, Pos e ∧ X.len t - X.len (t - real e) ≤ ε := by
  obtain ⟨e, l, z⟩ := exists_below ((Continuous.tendsto' (f := fun e => X.len t - X.len (t + e)) (by fun_prop) 0 0 (by simp)).eventually_le_const p)
  exact ⟨-e, fun j => by simpa [real] using z j, by convert l; ext; simp [real]⟩

set_option maxHeartbeats 1000000 in
theorem descent [Nonempty σ] (t) (p : Pos e) (z : 0 < ε) : ∃ e₀ : σ → ℚ, Pos e₀ ∧ ∃ δ > 0, ∀ Y : Tower K F late σ d, Y.Above X → Y.v = X.v → ∀ b, ∀ q ∈ X.𝒜 (b + t), ∀ s ∈ X.𝒜 b,
    ∀ τ ∈ Y.𝒜 (real e₀), ∀ β ∈ Y.𝒜 (t + real e₀), IsUnit τ → ‖q * τ - s * β‖ ≤ δ → ∃ τ ∈ X.𝒜 e, ∃ β ∈ X.𝒜 (t + e), 1 - ε ≤ ‖τ‖ ∧ ‖q * τ - s * β‖ ≤ ε := by
  have room := half_pos (mul_pos z (Diagonal.len_pos X p))
  obtain ⟨e₀, p₀, thin⟩ := X.exists_thin e room
  obtain ⟨h, eh⟩ : ∃ h, h = X.len (e + real 1) + X.len (t + e + real 1) := ⟨_, rfl⟩
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt room (h / ε * (2 * 2 ^ (d * Fintype.card σ)))
  refine ⟨e₀, p₀, δ, δ0, fun Y above v b q mq s ms τ mτ β mβ unit near => ?_⟩
  have len : Y.len = X.len := by ext; simp only [Tower.len, v]
  obtain ⟨T, T0, large⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun j => (@tendsto_natCast_atTop_atTop ℝ _ _ _ _).eventually_gt_atTop |(b + t + e) j|)).exists
  have pos : Pos (const σ (T : ℚ)) := fun _ => Nat.cast_pos.2 T0
  have one : Pos (1 : σ → ℚ) := fun _ => one_pos
  have deg : real (const σ T) + (b + t + real e₀) + (e - real e₀) = fun j => T + (b + t + e) j := by ext; simp [real]; ring
  have wide : Pos fun j => T + (b + t + e) j := fun j => by linarith [abs_lt.1 (large j)]
  obtain ⟨u, u0, lt, top⟩ : ∃ u > 0, u < X.v * monomial d (const σ (T : ℚ) + 1) ∧ X.len (fun j => T + (b + t + e) j) ≤ u * (2 * 2 ^ (d * Fintype.card σ)) := by
    have w := mul_pos X.v_pos ((pos.add one).monomial d)
    refine ⟨_, half_pos w, half_lt_self w, le_trans (b := X.v * monomial d ((2 : ℚ) • (const σ (T : ℚ) + 1))) ?_ (by rw [monomial_smul]; push_cast; linarith)⟩
    rw [X.len_of_pos wide, monomial]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun j _ => (pow_pos (wide j) d).le) fun j _ => pow_le_pow_left₀ (wide j).le ?_ d) X.v_pos.le
    simp only [Pi.smul_apply, Pi.add_apply (const σ _), const_apply, Pi.one_apply, smul_eq_mul]; push_cast; linarith [abs_lt.1 (large j)]
  obtain ⟨C, sub, fin, gen⟩ := X.generate pos one u0 lt
  have := fin.fintype
  have := (nonempty_of gen).to_subtype
  have card : (0 : ℝ) < Fintype.card C := by positivity
  let M := X.im q (e + real 1) ⊔ X.im s (t + e + real 1)
  have bound {x Z} (l : .ofReal x ≤ Rk M Z) : x ≤ h := by
    have k (s t) : Rk (X.im s t) Z ≤ .ofReal (X.len t) := by rw [im, Rk.map_left, ← Rk_Γ]; exact Rk.anti_right bot_le
    rw [eh, ← ENNReal.ofReal_le_ofReal_iff (add_nonneg (X.len_nonneg _) (X.len_nonneg _)), ENNReal.ofReal_add (X.len_nonneg _) (X.len_nonneg _)]
    exact l.trans ((Rk.sup_le_add ..).trans (add_le_add (k ..) (k ..)))
  by_contra! no
  suffices ∀ k : ℕ, ∃ P ∈ X.𝒜 (real (const σ T)), ‖P * (q * τ - s * β)‖ ≤ k * (δ / Fintype.card C) ∧ .ofReal (k * (ε / Fintype.card C * u)) ≤ Rk M (X.act P).ker by
    obtain ⟨k, l⟩ := exists_nat_gt (h / (ε / Fintype.card C * u))
    exact l.not_ge ((le_div_iff₀ (by positivity)).2 (bound (this k).choose_spec.2.2))
  refine Nat.rec ⟨0, zero_mem _, by simp, by simp⟩ fun k ⟨P, mP, cost, gain⟩ => ?_
  have mw : q * τ - s * β ∈ Y.𝒜 (b + t + real e₀) := sub_mem (Y.mul_mem (above.mem mq) mτ) (add_assoc b t _ ▸ Y.mul_mem (above.mem ms) mβ)
  have few := Y.Rk_small (t := e - real e₀) (Y.mul_mem (above.mem mP) mw) (deg ▸ wide)
  rw [deg, len] at few
  replace few := few.trans <| ENNReal.ofReal_le_ofReal (q := ε * X.len e / 2) <| (mul_le_mul cost top (X.len_nonneg _) (by positivity)).trans <| le_trans (by
    grw [← bound gain]; exact le_of_eq (by field_simp)) small.le
  have up : Rk (Y.im (P * q) e) (Y.im (P * s) (t + e)) ≤ .ofReal (ε * X.len e) := by
    rw [← add_halves (ε * _), ENNReal.ofReal_add room.le room.le]
    refine (Rk.triangle ..).trans (add_le_add ((Y.Rk_unit mτ unit ..).trans (ENNReal.ofReal_le_ofReal (len ▸ thin))) ?_)
    refine (Rk.mono_left (X' := Y.im (P * (q * τ - s * β)) (e - real e₀) ⊔ Y.im (P * s) (t + e)) ?_).trans ((Rk.sup_le_add ..).trans ?_)
    · rintro _ ⟨ξ, m, rfl⟩
      refine Submodule.mem_sup.2 ⟨_, ⟨ξ, m, rfl⟩, _, ⟨β • ξ, by simpa only [add_add_sub_cancel] using! mβ _ _ m, rfl⟩, ?_⟩
      simp only [DistribSMul.toLinearMap_apply, ← mul_smul, ← add_smul]; congr 1; noncomm_ring
    · rw [Rk.eq_zero le_rfl, add_zero]; exact (Rk.anti_right bot_le).trans few
  replace up : Rk (X.im (P * q) e) (X.im (P * s) (t + e)) ≤ .ofReal (ε * X.len e) := by
    have a : P * q ∈ X.𝒜 (real (const σ T) + b + (t + e) - e) := by convert X.mul_mem mP mq using 2; ring
    have c : P * s ∈ X.𝒜 (real (const σ T) + b + (t + e) - (t + e)) := by simpa only [add_sub_cancel_right] using X.mul_mem mP ms
    have x := above.Rk_eq (s := fun i => bif i then P * s else P * q) (t := fun i => bif i then t + e else e) (Bool.rec a c)
    have y := above.Rk_eq (s := fun _ : Unit => P * s) fun _ => c
    simp only [v, div_self X.v_pos.ne', ENNReal.ofReal_one, one_mul, image, iSup_bool_eq, iSup_const, Bool.cond_true, Bool.cond_false] at x y
    rw [Rk.sup_left, Rk.sup_left, y, sup_bot_eq, sup_bot_eq] at x
    exact ((ENNReal.add_right_inj (Rk_ne_top ((X.fg_Γ _).map _) _)).1 x).ge.trans up
  obtain ⟨τ', ⟨m, -⟩, rank, β', m', eq⟩ := Diagonal.exists_narrow X (g := fun _ : Unit => P * s) (D := fun _ => t + e) p z.le (by rwa [image_unit])
  rw [Fintype.sum_unique] at eq
  obtain ⟨Q, mQ, cheap, sees⟩ := X.exists_point sub u0 gen (q * τ' - s * β' ()) (q * τ - s * β)
  obtain ⟨γ, γ', x, y⟩ := exists_stack (UltraPower K late) P Q
  have ker {P Q : R} (m : P ∈ Ideal.span {Q}) : (X.act Q).ker ≤ (X.act P).ker := fun ξ (e : Q • ξ = 0) => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 m; exact (mul_smul c Q ξ).trans (by rw [e, smul_zero])
  refine ⟨emb _ R γ * P + emb _ R γ' * Q, by simpa only [zero_add] using add_mem (X.mul_mem (X.const_mem γ) mP) (X.mul_mem (X.const_mem γ') mQ), ?_, ?_⟩
  · rw [add_mul, mul_assoc, mul_assoc, Nat.cast_succ, add_one_mul]
    exact (norm_add_le ..).trans (add_le_add ((rank_mul_le_right ..).trans cost) ((rank_mul_le_right ..).trans (cheap.trans (by gcongr))))
  rw [Nat.cast_succ, add_one_mul]
  refine ENNReal.ofReal_add_le.trans (le_trans ?_ (Rk.anti_right (le_inf (ker x) (ker y))))
  rw [← Rk.self_inf, ← inf_assoc, ← Rk.add_of_le (Y := M ⊓ (X.act P).ker) inf_le_left inf_le_left, Rk.self_inf, Rk.self_inf]
  rw [im_mul, Rk.map_bot] at sees
  refine add_le_add gain (le_trans (by gcongr; exact (no τ' m _ (m' ()).1 rank).le) (sees.trans (Rk.mono_left ?_)))
  rintro _ ⟨ξ, i, rfl⟩
  refine ⟨?_, (mul_smul P _ ξ).symm.trans (by rw [mul_sub, ← mul_assoc, ← mul_assoc, eq, sub_self, zero_smul])⟩
  rw [DistribSMul.toLinearMap_apply, sub_smul, mul_smul, mul_smul]
  exact Submodule.sub_mem_sup ⟨_, m _ _ i, rfl⟩ ⟨_, (m' ()).1 _ _ i, rfl⟩

end Tower
end FormsAsCovers.Blur.True
