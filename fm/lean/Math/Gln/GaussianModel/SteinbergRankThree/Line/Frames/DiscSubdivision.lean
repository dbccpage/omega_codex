import Gln.GaussianModel.SteinbergRankThree.Line.Frames.StandardFrames

noncomputable section
namespace SteinbergRankThree.Line
open Maass GaussianFoundations Adic Filter Topology Polynomial Matrix Fractions
open GaussianFoundations.Ideles (Place pnorm)
variable {K : Type} [Field K] [NumberField K] {v : Place K} {σ : Scale} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E] (F : Embedding v E)
  {k : Lin} [Tensor k] [Complete k] (𝒜 : Adic σ E k) {r : σ → ℤ} {w W : ℝ} {ι : σ → Type} [∀ i, Fintype (ι i)] {d : σ → ℕ}

theorem Fractions.exists_cosets (r : ℤ) : ∃ c : Fin (pnorm v) → K, (∀ t, c t ∈ disc v (r + 1)) ∧ (∀ t, ∀ a ∈ centres v 0 r, a + c t ∈ centres v 0 (r + 1)) ∧
    (0 ≤ r → ∀ s t, c s - c t ∈ disc v r → s = t) := by
  obtain l | l := lt_or_ge r 0
  · exact ⟨0, by simp, by simp [centres_of_le l.le, zero_mem_centres], (absurd · l.not_ge)⟩
  have e : Fin (pnorm v) ≃ centres v r (r + 1) := (Finset.equivFinOfCardEq (by simp [card_centres])).symm
  exact ⟨(e ·), fun t => mem_disc_of_centre (e t).2, fun t a m => add_mem_centres l (by omega) m (e t).2,
    fun _ s t h => e.injective (Subtype.ext (centre_unique (e s).2 (e t).2 h))⟩

namespace Poles
variable {r' : σ → ℤ} {κ : σ → Type} [∀ i, Fintype (κ i)] (P : Poles v r' W ι) (Q : Poles v r w κ)

theorem gauss_outside {i x b} {M : ℕ} (s : ∀ a, Q.order i a ≠ 0 → a ∈ disc v (r i)) (deg : (Q.numerator F i x).degree < ((Q.order i).degree - M : ℕ))
    (m : b ∈ disc v (r i + 1)) (n : b ∉ disc v (r i)) (p : 0 ≤ r i) : F.gauss b 0 (Q.numerator F i x) ≤ ‖x‖ / F.base ^ M * F.gauss b 0 (F.zeros (Q.order i)) := by
  have _ := F.base_pos
  by_cases z : Q.numerator F i x = 0
  · rw [z, map_zero]; positivity
  have deg := (natDegree_lt_iff_degree_lt z).2 deg
  have e : F.gauss b 0 (F.zeros (Q.order i)) = _ := F.gauss_zeros_eq_pow (t := F.base ^ (r i + 1)) fun a h => by
    rw [← map_sub, (F.norm_pos_le.2 (sub_mem m (disc_mono (by omega) (s a h)))).antisymm (F.le_norm_pos.2 fun d => n (by simpa using add_mem d (s a h)))]
    exact max_eq_right (zpow_le_zpow_right₀ F.one_lt.le (by omega))
  have q := F.base_pos
  grw [e, F.gauss_mono (r := r i + 1) (c := 0) (by omega) (by simpa), F.gauss_succ_le deg.le, numerator_eq, F.gauss_numer_le Q.mem_range p,
    F.gauss_zeros_of_disc (c := 0) (by simpa using s), max_eq_left (by simp [(F.radius_pos _).le]), pow_sub₀ _ q.ne' (by omega), zpow_add_one₀ q.ne']
  apply le_of_eq; ring

theorem exists_numerator_extend {i c} (e : κ i ↪ ι i) (h : ∀ u, P.coord i (e u) = ((Q.coord i u).1 + c, (Q.coord i u).2)) : ∃ H,
    taylor (F.pos c) (F.zeros (P.order i)) = F.zeros (Q.order i) * H ∧ ∀ x, taylor (F.pos c) (P.numerator F i (Function.extend e x 0)) = Q.numerator F i x * H := by
  obtain ⟨H, q⟩ : F.zeros (Q.order i) ∣ taylor (F.pos c) (F.zeros (P.order i)) := by
    rw [taylor_apply, F.zeros_comp_add, F.zeros_dvd_zeros]
    exact fun a => le_of_forall_lt fun j l => let ⟨u, m⟩ := Q.mem_range.2 l; P.mem_range.1 ⟨e u, by simp [h, m]⟩
  refine ⟨H, q, fun x => ?_⟩
  simp only [numerator, Fintype.linearCombination_apply, map_sum, Finset.sum_mul, map_smul, smul_mul_assoc]
  refine (Fintype.sum_of_injective e e.injective _ _ (fun u n => by simp [Function.extend_apply' _ _ _ n]) fun u => ?_).symm
  rw [e.injective.extend_apply]; congr 1
  apply mul_right_cancel₀ (pow_ne_zero ((Q.coord i u).2 + 1) (X_sub_C_ne_zero (F.pos (Q.coord i u).1)))
  rw [mul_right_comm, F.zeros_sub_mul (a := (Q.coord i u).1) (j := (Q.coord i u).2 + 1) (Q.mem_range.1 ⟨u, rfl⟩), ← q, ← F.zeros_sub_mul (P.mem_range.1 ⟨e u, h u⟩), h]
  simp [taylor_mul]

theorem exists_piece (h : IsLevel v σ r) (p : 0 < w) (P : Poles v (fun i => r i + 1) W ι) (R : Chart ι) {c : σ → K} (e : ∀ i, κ i ↪ ι i)
    (m : ∀ i, c i ∈ disc v (r i + 1)) (q : ∀ i u, P.coord i (e i u) = ((Q.coord i u).1 + c i, (Q.coord i u).2)) (n : 𝒜.top (R.comap e) ≠ ⊥) :
    ∃ g d T, Reduces F 𝒜 (Q.coords F (R.comap e)) r g d T ∧ T.width = w ∧ T.unit = rk (𝒜.top (R.comap e)) / w ∧
      ∀ D, T.K D ≤ 𝒜.top (R.comap e) ⊓ 𝒜.ker R (Kills (P.jets F D)) := by
  have _ := F.base_pos
  classical
  obtain ⟨M, t, deep⟩ := exists_deep F h.tendsto
  obtain ⟨T, red, a, b⟩ := Q.exists_reduces F 𝒜 _ h p n (g := fun i => shift (-addr v (c i))) (w := w) (d := fun i => (Q.order i).degree - M i)
    (by simpa [p.le] using Density.tsub (Q.tendsto_degree h.tendsto) t) (.of_forall fun _ => degreeLT_mono (by simp))
    fun D l x d => Q.narrow F h.tendsto _ D l x fun i => Q.degree_numerator F i _
  refine ⟨_, _, T, red, a, b, fun D => ?_⟩
  rw [red.K_eq, 𝒜.top_comap_inf R e (isCond_kills (P.bounded_jets F D))]
  refine 𝒜.sub_le_ker _ fun x mod mem C => ?_
  obtain ⟨A, a⟩ := moderate_iff.1 mod
  obtain ⟨B, b⟩ := P.jets_le F D
  filter_upwards [a, b, deep (B + A) C, Q.mem_disc, h.tendsto.eventually_ge_atTop 0] with i a b deep s pos u
  grw [← deep, add_mul, Real.exp_add, mul_div_assoc, ← a]
  refine b _ _ (fun b v' l => ?_) u
  obtain ⟨b, rfl⟩ := add_right_surjective (c i) b
  obtain ⟨H, y, z⟩ := P.exists_numerator_extend F Q (e i) (q i)
  obtain ⟨deg, dvd⟩ := mem_multiples.1 (mem i)
  by_cases d : b ∈ disc v (r i)
  · rw [← filter_orders (by omega) (m i)] at dvd
    rw [map_add, ← taylor_taylor, z, pow_dvd_iff_taylor.1 ((F.zeros_dvd_iff.1 dvd b).mul_right H) v' (by simpa [d] using l), norm_zero]; positivity
  · grw [F.coeff_le_gauss, ← F.gauss_taylor, ← F.gauss_taylor, y, z, map_mul, map_mul, ← mul_assoc,
      Q.gauss_outside F s deg (by simpa using sub_mem (of_orders_ne_zero (Nat.ne_zero_of_lt l)).1 (m i)) d pos]

end Poles

theorem exists_cut (h : IsLevel v σ r) (p : 0 < w) {S : Set Site} (c : S.Countable) :
    ∃ B d T, Reduces F 𝒜 B (fun i => r i + 1) 1 d T ∧ T.width = w ∧ Disjoint S T.sites ∧ ∃ U : Fin (pnorm v) → Frame k (Shift v) (Away v),
      (∀ t, (U t).width = w ∧ (U t).sites = T.sites ∧ (U t).unit = T.unit / pnorm v ∧ ∃ B g d, Reduces F 𝒜 B r g d (U t)) ∧
      ∀ D, T.K D = Finset.univ.sup fun t => (U t).K D := by
  let P := Poles.standard (h.add 1) (tendsto_floor p.le)
  let Q := Poles.standard h (tendsto_floor p.le)
  have pos := Ideles.pnorm_pos v
  obtain ⟨R, dis, n⟩ := P.exists_chart 𝒜 (h.add 1) p c
  obtain ⟨T, red, width, ker⟩ := P.exists_frame F 𝒜 (h.add 1) p R n
  choose c mem add inj using fun i => exists_cosets (v := v) (r i)
  let e (t i) : Slots (Q.order i) ↪ Slots (P.order i) := .subtypeMap (.prodMap (addRightEmbedding (c i t)) (.refl _)) fun ⟨a, j⟩ l => by
    simp only [P, Q, Poles.standard_order, standardOrder_apply] at l ⊢
    split at l <;> simp_all
  have top (t) : rk (𝒜.top (R.comap (e t))) = T.unit * w / pnorm v := by
    have := T.rk_K 0
    rw [ker, 𝒜.ker_eq_top R fun _ _ _ => .of_forall fun _ p => by simpa using p.2] at this
    refine tendsto_nhds_unique (𝒜.tendsto_top_comap R (e t)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [h.tendsto.eventually_ge_atTop 0, (tendsto_floor p.le).eventually_ne p.ne'] with i l z
    have z := (div_ne_zero_iff.1 z).1
    rw [card_slots, card_slots]
    simp [this, width, p.le, Q, degree_standardOrder, Int.toNat_add l zero_le_one, mul_add, pow_add]; field_simp
  choose g d U redU wU uU le using fun t => Q.exists_piece F 𝒜 h p P R (e t) (mem · t) (fun _ _ => rfl)
    fun z => (top t ▸ by have := T.unit_pos; positivity : rk (𝒜.top (R.comap (e t))) ≠ 0) (rk_eq_zero.2 z)
  have unit (t) : (U t).unit = T.unit / pnorm v := (uU t).trans ((congrArg (· / w) (top t)).trans (by field_simp))
  refine ⟨_, _, T, red, width, red.sites ▸ dis, U, fun t => ⟨wU t, (redU t).sites.trans red.sites.symm, unit t, _, _, _, redU t⟩, fun D => ?_⟩
  have sum (s : Finset _) : rk (s.sup fun t => (U t).K D) = ∑ t ∈ s, rk ((U t).K D) := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons t s m ih =>
      have : (U t).K D ⊓ s.sup (fun t => (U t).K D) ≤ 𝒜.ker (R.comap (e t)) Null := by
        rw [𝒜.ker_comap R (e t) isCond_null]
        refine inf_le_inf ((le t D).trans inf_le_left) (Finset.sup_le fun v' z => ((le v' D).trans inf_le_left).trans ?_)
        refine (𝒜.top_comap R (e v')).trans_le (𝒜.ker_mono R fun x _ n C => ?_)
        filter_upwards [n C, h.tendsto.eventually_ge_atTop 0, Q.mem_disc] with i n l d a
        refine n ⟨_, fun ⟨b, q⟩ => m (inj i l v' t ?_ ▸ z)⟩
        have q : b.1.1 + c i v' = a.1.1 + c i t := congrArg (·.1.1) q
        convert sub_mem (d _ (Nat.ne_zero_of_lt a.2)) (d _ (Nat.ne_zero_of_lt b.2)) using 1; linear_combination q
      rw [Finset.sup_cons, Finset.sum_cons, ← ih, ← rk_sup_add_inf, le_bot_iff.1 (this.trans_eq (𝒜.ker_eq_bot _ fun _ _ => id)), rk_bot, add_zero]
  exact (eq_of_le_of_rk_le (Finset.sup_le fun t _ => ker D ▸ (le t D).trans inf_le_right) (le_of_eq (by simp [sum, Frame.rk_K, unit, wU, width]; field_simp))).symm

end SteinbergRankThree.Line
