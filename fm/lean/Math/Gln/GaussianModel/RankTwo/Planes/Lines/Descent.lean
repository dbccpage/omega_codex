import Gln.GaussianModel.RankTwo.Planes.FarLineRegularity
import Gln.GaussianModel.RankTwo.Lattices.ShortIntegerMatrices

noncomputable section
namespace RankTwoForms.Planes.Lines
open GaussianFoundations Maass Lattices Real Filter Topology Finset
open scoped MatrixGroups
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {h : ℝ}

theorem uniformly {α : Type*} {f : Filter α} {P : α → G → Prop} (R : ℝ) (H : ∀ B, ∃ U ∈ 𝓝 B, ∀ᶠ a in f, ∀ B ∈ U, P a B) :
    ∀ᶠ a in f, ∀ B, size B ≤ R → P a B :=
  (isCompact_size_le R).induction_on (p := fun U => ∀ᶠ a in f, ∀ B ∈ U, P a B) (by simp) (fun _ _ s h => h.mono fun _ h _ m => h _ (s m))
    (fun _ _ a b => (a.and b).mono fun _ h B m => m.elim (h.1 B) (h.2 B)) fun B _ => (H B).imp fun _ h => ⟨nhdsWithin_le_nhds h.1, h.2⟩

def Descends (f : Problem → ℝ) (h ε : ℝ) : Prop := ∀ ⦃J : Type⦄ (S : Finset J) (V : J → L.Div) (P : Problem) (Q : J → Problem),
  (S : Set J).Pairwise (fun j k => V j ⊓ V k = 0) → P.Size (h * ∑ j ∈ S, ddeg (V j)) →
    (∀ j ∈ S, Modulus W (V j) ∧ Exact W (V j) h P (Q j)) → ∃ j ∈ S, f (Q j) ≤ f P + ε

theorem descend_short (k : 0 < h) : ∃ M > 0, ∀ f ε, Descends W f h ε → ∀ r ≥ 1, ∀ᶠ ζ : ℕ in atTop, ∃ B, size B ≤ M * fldRoot r ∧
    (∀ v, Leg.maxSkew * fldRoot r ≤ markAt (mark B) v) ∧ f ⟨B, .real r, 1, 0⟩ ≤ f ⟨upper (ζ : Adele), .real r, 1, 0⟩ + ε := by
  obtain ⟨c, c0, C, C0, slopes⟩ := exists_slopes
  obtain ⟨M, M0, skew, many, slopes⟩ := ((eventually_gt_atTop 0).and <| (eventually_ge_atTop Leg.maxSkew).and <|
    (((tendsto_pow_atTop (mul_pos two_pos fldDeg_pos).ne').const_mul_atTop (show 0 < h * h * c by positivity)).eventually_ge_atTop 32).and
      (eventually_forall_ge_atTop.2 slopes)).exists
  refine ⟨C * M, by positivity, fun f ε H r l => ?_⟩
  have r0 := one_pos.trans_le l
  have o : ((1 : Leg) : ℝ) ≤ Leg.real r := by rwa [Leg.coe_one, Leg.coe_real r0]
  obtain ⟨J, card, ne, z⟩ := slopes _ (le_mul_of_one_le_right M0.le (one_le_fldRoot l))
  replace card : 32 * r ≤ h * #J * h := by grw [← card, mul_pow, fldRoot_pow r0, many]; exact le_of_eq (by ring)
  have n (j : J) : j.1 1 1 ≠ 0 := fun e => not_le_of_gt (show 0 < M * fldRoot r by positivity) (by simpa [e] using (z j j.2).2.1 (Classical.arbitrary _))
  obtain ⟨C, gen⟩ := exists_generic W (fun j : J => j.1) n (fun i j d e => d (Subtype.ext (ne i.2 j.2 (by
    rw [div_eq_div_iff (by simpa using n i) (by simpa using n j), mul_comm (j.1 0 1 : Fld)]; exact mod_cast e.symm)))) o k
  have t := tendsto_atTop_add_const_right _ (-C) (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  simp only [Function.comp, ← sub_eq_add_neg] at t
  filter_upwards [gen, eventually_ge_atTop 2, t.eventually_ge_atTop |C|] with ζ ⟨V, d, c⟩ two big
  rw [Leg.coe_one, mul_one] at c
  obtain ⟨j, -, le⟩ := H univ V ⟨upper (ζ : Adele), .real r, 1, 0⟩ (fun j => ⟨ofInt j, .real r, 1, 0⟩) (d.set_pairwise _) ((Problem.size_line o).mono (by
      have : log (size (upper (ζ : Adele))) ≤ log (ζ ^ 2) := log_le_log (size_pos _) (by rw [size_upper, Adele.norm_natCast]; norm_cast; nlinarith)
      rw [log_pow, Nat.cast_two] at this
      grw [← sum_le_sum fun j _ => (c j).2.1, sum_const, card_univ, nsmul_eq_mul, Fintype.card_coe, Leg.coe_real r0]
      nlinarith [mul_le_mul_of_nonneg_right card ((abs_nonneg C).trans big), le_abs_self C]))
    fun j _ => ⟨(c j).1, by simpa using ((c j).2.2 1).symm⟩
  exact ⟨_, by linarith [(z j j.2).1], fun v => le_max_of_le_right (le_trans (by gcongr) (((z j j.2).2.1 v).trans_eq
    (by simp [mark, ofInt_apply, IntMat.leg, (z j j.2).2.2]))), le⟩

theorem exact_stretch (k : 0 < h) (B : G) (p : RayPrime) [z : p.Principal] (i : ℕ) (j : FldInt) {s : Leg} (o : (1 : ℝ) ≤ s) :
    Exact W (power W p (h * s)) h ⟨B * dil (p.leg ^ i) * slide (j : Adele), s, 1, 0⟩ ⟨B, p.leg ^ i * s, 1, 0⟩ := by
  have := Exact.frobenius (W := W) (g := B * dil (p.leg ^ i) * dil (s / 1)) (s := s) (w := 1) (c := (s / 1).cls) p i 0 k.le (fun _ => le_rfl) nofun
  rw [Problem.ofPoint_mul_dil, Problem.ofPoint_mul_dil', show (p.leg ^ 0 / p.leg ^ i).cls = 0 by simp [Leg.cls, z.1]] at this
  simpa [dil_inv] using (Exact.near (.lower (by rwa [Leg.coe_one]) j)).trans this

theorem exists_window (T : ℝ) : ∃ U ≥ Leg.maxTurn, ∀ᶠ a : ℝ in atTop, ∃ S : Finset RayPrime,
    (∀ p ∈ S, a < log p ∧ log p ≤ a + U) ∧ (∀ p ∈ S, p.Principal) ∧ T ≤ ∑ p ∈ S, log p / p := by
  obtain ⟨U, z, m, l⟩ := ((eventually_ge_atTop 0).and ((eventually_ge_atTop Leg.maxTurn).and
    ((tendsto_id.atTop_div_const (r := (Fintype.card RayClass : ℝ)) (by positivity)).eventually_gt_atTop T))).exists
  refine ⟨U, m, (((RayPrime.tendsto_window_principal (one_le_exp z)).comp tendsto_exp_atTop).eventually_const_le (u := T) (by rwa [log_exp])).mono fun a H =>
    ⟨_, fun p m => ?_, by simp +contextual, H⟩⟩
  rw [lt_log_iff_exp_lt (prime_pos p), log_le_iff_le_exp (prime_pos p), add_comm a, exp_add _ a]
  simpa [and_comm] using (mem_filter.1 m).1

theorem descend_bounded (k : 0 < h) : ∃ R, ∀ f ε, Descends W f h ε → ∀ᶠ r in atTop, ∀ᶠ ζ : ℕ in atTop,
    ∃ (B : G) (s : Leg), s.cls = 0 ∧ size B ≤ R ∧ (1 : ℝ) ≤ s ∧ ‖s‖ ≤ R ∧ f ⟨B, s, 1, 0⟩ ≤ f ⟨upper (ζ : Adele), .real r, 1, 0⟩ + 2 * ε := by
  obtain ⟨M, o, short⟩ := descend_short W k
  obtain ⟨C, -, reduced⟩ := exists_reduced
  have := classDeg_pos; have := Leg.one_le_maxSkew
  obtain ⟨T, e⟩ : ∃ T, 4 * log (2 + M) = h * h / classDeg * T := ⟨_, (mul_div_cancel₀ _ (by positivity)).symm⟩
  obtain ⟨U, turn, window⟩ := exists_window T
  refine ⟨max (C * (Leg.maxSkew * M * fldRoot (exp U))) U, fun f ε H => ?_⟩
  filter_upwards [(tendsto_atTop_add_const_right _ (-U) tendsto_log_atTop).eventually window, eventually_ge_atTop 1] with r ⟨S, mem, principal, mass⟩ l
  filter_upwards [short f ε H r l] with ζ ⟨B, z, y, le⟩
  have r0 := one_pos.trans_le l
  let s (p : RayPrime) := p.leg⁻¹ * .real r
  have eq p : (s p).log = (-log p + log r, -p.leg.log.2) := by ext <;> simp [s]
  have one p (m : p ∈ S) : (1 : ℝ) ≤ s p := one_le_exp (by rw [eq]; linarith [(mem p m).2])
  have top p (m : p ∈ S) : (s p).log.1 ≤ U := by rw [eq]; linarith [(mem p m).1]
  have (p) (m : p ∈ S) : ∃ k : FldInt, size (B * dil p.leg * slide (k : Adele)) ≤ C * (Leg.maxSkew * M * fldRoot (exp U)) := by
    have root : fldRoot (s p) = fldRoot (p.leg⁻¹ : Leg) * fldRoot r := by rw [Leg.coe_mul, Leg.coe_real r0, fldRoot_mul (Leg.pos _) r0]
    have := p.leg.skew_pos
    apply reduced <;> intro v <;> rw [mark_mul_dil, markAt_smul]
    · grw [← y, ← (Leg.norm_root_apply _ v).1, Leg.skew_inv, p.skew_le]
      exact (one_le_fldRoot (one p m)).trans_eq (by rw [root]; field)
    · have : markAt (mark B) v ≤ size B := by apply max_le <;> exact (Adele.norm_apply_le ..).trans (abs_le_size ..)
      grw [this, z, (Leg.norm_root_apply _ v).2, Leg.skew_inv, p.skew_le, ← fldRoot_le_fldRoot (s p).pos (exp_le_exp.2 (top p m)), root]
      exact le_of_eq (by ring)
  choose! n small using this
  have d p := mul_pos k (s p).pos
  obtain ⟨p, m, le'⟩ := H S (fun p => power W p (h * s p)) ⟨B, .real r, 1, 0⟩ (fun p => ⟨B * dil p.leg * slide (n p : Adele), s p, 1, 0⟩)
    (fun p _ q _ => power_inf (d p).le (d q).le) ((Problem.size_short (R := M) (by rwa [Leg.coe_one, Leg.coe_real r0])
      (by rwa [Leg.coe_one, Leg.coe_real r0, div_one])).mono (by
        grw [mul_right_comm, e, mass]; simp only [mul_sum, sum_mul, divisorDegree_power, s, Leg.coe_mul, Leg.coe_inv, RayPrime.coe_leg]
        exact sum_le_sum fun _ _ => le_of_eq (by ring)))
    fun p m => have := principal p m; ⟨modulus_power (d p), by simpa only [s, pow_one, mul_inv_cancel_left] using (exact_stretch W k B p 1 (n p) (one p m)).symm⟩
  refine ⟨_, s p, by simp [s, Leg.cls, (principal p m).1], le_max_of_le_left (small p m), one p m, le_max_of_le_right (norm_prod_le_iff (x := (s p).log) |>.2 ⟨?_, ?_⟩), by linarith⟩
  · exact (norm_of_nonneg (one_le_exp_iff.1 (one p m))).trans_le (top p m)
  · rw [eq, norm_neg]; linarith [p.norm_turn_le]

theorem descend (k : 0 < h) : ∃ R, ∀ f ε, Descends W f h ε → ∀ᶠ r in atTop, ∀ᶠ ζ : ℕ in atTop, ∃ (B : G) (γ : IntMat) (s : Leg),
    s.cls = 0 ∧ size B ≤ 3 ∧ γ 1 1 ≠ 0 ∧ (1 : ℝ) ≤ s ∧ ‖s‖ ≤ R ∧ f ⟨B * ofInt γ, s, 1, 0⟩ ≤ f ⟨upper (ζ : Adele), .real r, 1, 0⟩ + 3 * ε := by
  obtain ⟨R, down⟩ := descend_bounded W k
  have shape : ∀ᶠ p : RayPrime in cofinite, ∀ B, size B ≤ R → p.Principal → ∃ (u : G) (γ : IntMat) (j : FldInt),
      size u ≤ 3 ∧ γ 1 1 ≠ 0 ∧ u * (ofInt γ * dil (p.leg ^ 6) * slide (j : Adele)) = B := uniformly R fun B => by
    obtain ⟨U, o, m, s⟩ := exists_nhds_square (x := B) ((isOpen_lt (f := fun z : G × G => size (z.1 * z.2⁻¹)) (g := fun _ => 3)
      (by fun_prop) (by fun_prop)).mem_nhds (by norm_num))
    exact ⟨U, o.mem_nhds m, (eventually_shape o ⟨B, m⟩).mono fun p H B i z =>
      let ⟨γ, j, n, m⟩ := H z; ⟨_, γ, j, le_of_lt (s (Set.mk_mem_prod i m)), n, inv_mul_cancel_right ..⟩⟩
  obtain ⟨p, principal, shape, big⟩ := (RayPrime.frequently_principal.and_eventually (shape.and (((tendsto_divisorDegree_power W k).const_mul_atTop k).eventually_ge_atTop (8 * log R)))).exists
  refine ⟨‖p.leg ^ 6‖ + R, fun f ε H => (down f ε H).mono fun r a => a.mono fun ζ ⟨B, s, cls, z, o, l, le⟩ => ?_⟩
  obtain ⟨u, γ, j, small, n, e⟩ := shape B z principal
  obtain ⟨-, -, le'⟩ := H {()} (fun _ => power W p (h * s)) ⟨B, s, 1, 0⟩ (fun _ => ⟨u * ofInt γ, p.leg ^ 6 * s, 1, 0⟩) (by simp)
    ((Problem.size_line (by rwa [Leg.coe_one])).mono (by
      grw [mul_right_comm, log_le_log (size_pos B) z, big, sum_singleton, divisorDegree_power, divisorDegree_power]; exact le_of_eq (by ring)))
    fun _ _ => ⟨modulus_power (by positivity), by simpa only [← e, mul_assoc] using exact_stretch W k (u * ofInt γ) p 6 j o⟩
  exact ⟨u, γ, p.leg ^ 6 * s, by simp [Leg.cls, principal.1, cls], small, n, by rw [Leg.coe_mul, Leg.coe_pow, p.coe_leg]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_lt_prime p).le) o,
    by grw [norm_mul_le', l], by linarith⟩

end RankTwoForms.Planes.Lines
