import Gln.GaussianModel.Ramanujan.Labels.Mixtures.Product
import Gln.GaussianModel.Ramanujan.Labels.Mixtures.WeakTests

noncomputable section

namespace RamanujanBound.Labels

open GaussianFoundations Maass MeasureTheory Finset Filter Topology

variable {L : Lin} [Tensor L] {m : ℕ}

theorem sum_le_integral {g : ℝ → ℝ} (anti : Antitone g) (l : 0 ≤ g) (i : IntegrableOn g (.Ioi 0)) {M : ℝ} (pos : 0 < M) (N : ℕ) :
    ∑ r ∈ range N, g ((r + 1) / M) ≤ M * ∫ t in .Ioi 0, g t := by
  have := AntitoneOn.sum_le_integral (x₀ := 0) (a := N) (f := fun t => g (t / M)) fun _ _ _ _ _ => anti (by gcongr)
  simp only [zero_add, Nat.cast_succ, intervalIntegral.integral_comp_div _ pos.ne', zero_div] at this
  rw [intervalIntegral.integral_of_le (by positivity)] at this
  exact this.trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set i (.of_forall l) (.of_forall Set.Ioc_subset_Ioi_self)) pos.le)

namespace Density

variable (ψ φ : Density L)

def round (m : ℕ) : Whole L where
  step r := if r < m * m then ψ.step ((r + 1) / m) else ⊥
  antitone a b l := by dsimp only; split_ifs; exacts [ψ.antitone (by gcongr), by omega, bot_le, bot_le]
  N := m * m
  last := by simp

theorem round_le (m r) : (ψ.round m).step r ≤ ψ.step ((r + 1) / m) := by simp only [round]; split_ifs <;> simp

theorem integrable {X : ℝ → L.Sub Unit} (h : Antitone X) : IntegrableOn (fun t => rk (ψ.step t ⊓ X t)) (.Ioi 0) :=
  (integrable_of_integral_eq_one ψ.total).mono' (rk_strictMono.monotone.comp_antitone (ψ.antitone.inf h)).measurable.aestronglyMeasurable
    (.of_forall fun _ => (Real.norm_of_nonneg (rk_nonneg _)).trans_le (rk_mono inf_le_left))

theorem round_piece (pos : 0 < m) {F F'} (l : F ≤ F') : (ψ.round m).mass F' - (ψ.round m).mass F ≤ m * (ψ.mass F' - ψ.mass F) := by
  rw [mass, mass, ← integral_sub (ψ.integrable antitone_const) (ψ.integrable antitone_const), Whole.mass, Whole.mass, ← sum_sub_distrib]
  exact (sum_le_sum fun r _ => piece_le l (inf_le_left.trans (le_sup_of_le_left (ψ.round_le m r)))).trans
    (sum_le_integral (g := fun t => rk (ψ.step t ⊓ F') - rk (ψ.step t ⊓ F)) (fun _ _ k => piece_le l (inf_le_left.trans (le_sup_of_le_left (ψ.antitone k))))
      (fun _ => sub_nonneg.2 (by gcongr)) ((ψ.integrable antitone_const).sub (ψ.integrable antitone_const)) (by positivity) _)

theorem eventually_round {c : ℝ} (l : c < 1) : ∀ᶠ m : ℕ in atTop, c * m ≤ (ψ.round m).mass ⊤ := by
  have := (intervalIntegral_tendsto_integral_Ioi 0 (integrable_of_integral_eq_one ψ.total) tendsto_natCast_atTop_atTop).sub tendsto_inv_atTop_nhds_zero_nat
  rw [ψ.total, sub_zero] at this
  filter_upwards [this.eventually_const_le l, eventually_gt_atTop 0] with m h pos
  have a := AntitoneOn.integral_le_sum (x₀ := 0) (a := m * m) (f := fun t => rk (ψ.step (t / m))) fun _ _ _ _ _ => rk_mono (ψ.antitone (by gcongr))
  rw [intervalIntegral.integral_comp_div (fun t => rk (ψ.step t)) (by positivity)] at a
  have b := sum_range_sub' (fun r : ℕ => rk (ψ.step (r / m))) (m * m)
  rw [show (ψ.round m).mass ⊤ = ∑ r ∈ range (m * m), rk (ψ.step ((r + 1) / m)) from sum_congr rfl (by simp +contextual [round])]
  grw [h]; rw [sub_mul, inv_mul_cancel₀ (by positivity)]; simp at a b; linarith [rk_le_one (ψ.step 0), rk_nonneg (ψ.step m)]

theorem sum_excess_step_le {α β : Whole L} {M : ℝ} (pos : 0 < M) (a : ∀ r : ℕ, α.step r ≤ ψ.step ((r + 1) / M)) (b : ∀ r : ℕ, β.step r ≤ φ.step ((r + 1) / M))
    {N : ℕ} (l : β.N ≤ N) : ∑ r ∈ range N, exc (α.step r) (β.step r) ≤ M * (1 + φ.distance ψ) - β.mass ⊤ := by
  have i := integrable_of_integral_eq_one φ.total
  have j : IntegrableOn (fun t => rk (φ.step t ⊔ ψ.step t)) (.Ioi 0) := ((i.add (integrable_of_integral_eq_one ψ.total)).sub (φ.integrable ψ.antitone)).congr
    (.of_forall fun _ => (eq_sub_of_add_eq (rk_sup_add_inf ..)).symm)
  have : ∫ t in .Ioi 0, rk (φ.step t ⊔ ψ.step t) ≤ 1 + φ.distance ψ := by
    simp only [distance, dist_eq_rk, integral_sub j (φ.integrable ψ.antitone)]
    linarith [φ.total, integral_mono (φ.integrable ψ.antitone) i fun _ => rk_mono inf_le_left]
  grw [← this, ← sum_le_integral (g := fun t => rk (φ.step t ⊔ ψ.step t)) (fun _ _ l => rk_mono (φ.antitone.sup ψ.antitone l)) (fun _ => rk_nonneg _) j pos N,
    β.mass_eq l, ← sum_sub_distrib]
  exact sum_le_sum fun r _ => by rw [exc, inf_top_eq, sup_comm]; gcongr; exacts [b r, a r]

end Density

theorem Test.part_add (T : Test L) (ψ : Density L) : T.part ψ.mass false = 1 - T.part ψ.mass true := by
  rw [eq_sub_iff_add_eq, part, part, ← sum_add_distrib, sum_congr rfl (g := fun i => ψ.mass (T.F (i + 1)) - ψ.mass (T.F i)) (by grind), sum_range_sub (ψ.mass <| T.F ·)]
  simp [T.zero, T.last, Density.mass, ψ.total]

namespace Family

variable {Γ Ω G V κ κ' : Type} [SMul Γ Ω] [MeasurableSpace Ω] [Group G] {a : Γ → Ω → G} {S : Finset G} {Ω₀ : Set Ω} {ε : ℝ} {n j : ℕ}
  (Φ : Family L a S Ω₀ ε n) (m : ℕ) (y : Φ.Y) (u : Φ.U)

def power : ℕ → Whole L
  | 0 => ⟨fun r => if r = 0 then ⊤ else ⊥, antitone_nat_of_succ_le (by simp), 1, rfl⟩
  | j + 1 => (power j).mul ((Φ.ψ y u j).round m)

theorem power_on {i} (l : j ≤ i) (l' : i < n) (r) : On (Φ.sites i)ᶜ ((Φ.power m y u j).step r) := by
  induction j generalizing r with
  | zero => simp only [power]; split_ifs <;> in_class
  | succ j ih =>
    dsimp only [power, Whole.mul]; refine (On _).finsetSup fun b _ => (On _).inf (ih (by omega) _) ?_
    simp only [Density.round]; split_ifs; exacts [On.compl (Φ.on _ _ _ j (by omega)) (Φ.disjoint j i l l').symm, (On _).bot]

theorem round_on (l : j < n) (r) : On (Φ.sites j)ᶜᶜ (((Φ.ψ y u j).round m).step r) := by
  simp only [Density.round, compl_compl]; split_ifs; exacts [Φ.on _ _ _ j l, (On _).bot]

theorem power_mass (l : j ≤ n) : (Φ.power m y u j).mass ⊤ = ∏ i ∈ range j, ((Φ.ψ y u i).round m).mass ⊤ := by
  induction j with
  | zero => simp [power, Whole.mass]
  | succ j ih => rw [prod_range_succ, ← ih (by omega)]; exact Whole.mass_mul (Φ.power_on m y u le_rfl l) (Φ.round_on m y u l)

variable {m} (pos : 0 < m)
include pos

theorem power_le (l : j ≤ n) (r : ℕ) : (Φ.power m y u j).step r ≤ (Φ.prod y u j).step ((r + 1) / m ^ j) := by
  induction j generalizing r with
  | zero => simp only [power]; split_ifs with h <;> simp [h, Φ.prod_zero]
  | succ j ih =>
    dsimp only [power, Whole.mul]; refine Finset.sup_le fun b _ => ?_
    grw [ih (by omega), Density.round_le, Φ.prod_succ y u j l _ (by positivity) _ (by positivity)]
    refine (Φ.prod ..).antitone ?_
    rw [div_mul_div_comm, pow_succ]; gcongr; norm_cast; rw [mul_comm]; exact Nat.lt_mul_div_succ r b.succ_pos

theorem power_mass_le (l : j ≤ n) : (Φ.power m y u j).mass ⊤ ≤ m ^ j := by
  rw [Φ.power_mass m y u l, pow_eq_prod_const]; gcongr with i
  · exact fun _ _ => (Whole.isMass _).nonneg _
  · simpa [(Whole.isMass _).bot, Density.mass, Density.total] using (Φ.ψ y u i).round_piece pos (bot_le (a := ⊤))

variable [Complete L] [IsRich L] [Fintype V] (π : V → Φ.U)

omit pos in
variable (m) in
def δ (j : ℕ) (p : V → ℝ) : ℝ := deficiency (fun v => Φ.power m y (π v) j) fun v => p v * (m ^ j : ℝ)⁻¹

theorem step (l : j < n) (T : Test L) (o : ∀ k, On (Φ.sites j) (T.F k)) : ∃ q : V → ℝ, 0 ≤ q ∧ q ≤ 1 ∧ (∀ v, q v = T.chance (Φ.ψ y (π v) j)) ∧
    ∀ p ≥ 0, Φ.δ m y π (j + 1) p ≤ Φ.δ m y π j (q * p) + Φ.δ m y π j ((1 - q) * p) := by
  have le (ψ : Density L) (c) : T.part (ψ.round m).mass c ≤ m * T.part ψ.mass c := by
    simp only [Test.part, mul_sum]; gcongr with i; split_ifs; exacts [ψ.round_piece pos (T.mono i.le_succ), by simp]
  have lo (ψ : Density L) (c) := T.part_nonneg (ψ.round m).isMass.mono c T.n
  have lo' (ψ c) := nonneg_of_mul_nonneg_right ((lo ψ c).trans (le ψ c)) (by positivity)
  refine ⟨fun v => T.part (Φ.ψ y (π v) j).mass true, fun _ => lo' .., fun _ => sub_nonneg.1 (T.part_add _ ▸ lo' _ false), fun _ => (sum_filter ..).symm, fun p k => ?_⟩
  have w (v) : 0 ≤ p v * (m ^ (j + 1) : ℝ)⁻¹ := mul_nonneg (k v) (by positivity)
  refine (deficiency_mul_le (fun v => Φ.power_on m y (π v) le_rfl l) (fun v => Φ.round_on m y (π v) l) T (by simpa) w).trans ((sum_le_sum fun c _ =>
    deficiency_mono _ (fun v => mul_nonneg (w v) (lo ..)) fun v => mul_le_mul_of_nonneg_left (le ..) (w v)).trans_eq ?_)
  rw [Fintype.sum_bool, δ, δ]; congr! 3 <;> simp [T.part_add, pow_succ] <;> field_simp

theorem δ_le {i} (l : i ≤ j) (l' : j ≤ n) {p : V → ℝ} (k : 0 ≤ p) : Φ.δ m y π j p ≤ Φ.δ m y π i p := by
  induction j, l using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    obtain ⟨q, lo, hi, -, h⟩ := Φ.step y pos π l' ⟨1, fun k => if k = 0 then ⊥ else ⊤, monotone_nat_of_le_succ (by simp), rfl, rfl, fun _ => true⟩
      fun k => by dsimp only; split_ifs <;> in_class
    refine (h p k).trans ((deficiency_add _ (fun v => mul_nonneg (mul_nonneg lo k v) (by positivity))
      fun v => mul_nonneg (mul_nonneg (sub_nonneg.2 hi) k v) (by positivity)).trans (le_trans (le_of_eq ?_) (ih (by omega))))
    unfold δ; congr 1; ext; simp; ring

variable [Fintype κ] [DecidableEq κ] [Fintype κ'] [Nonempty κ']

theorem exists_power (P : V → κ) (Q : V → κ') {r K B : ℕ} (B0 : 0 < B) (room : B * (K * r) ≤ n)
    (tells : ∀ v v', P v ≠ P v' → ∀ y j, j + r ≤ n → ∃ i ∈ Set.Ico j (j + r), ∃ T : Test L, (∀ k, On (Φ.sites i) (T.F k)) ∧
      (∀ w, Q w = Q v → 2 / 3 ≤ T.chance (Φ.ψ y (π w) i)) ∧ ∀ w, Q w = Q v' → T.chance (Φ.ψ y (π w) i) ≤ 1 / 3) {p : V → ℝ} (l : 0 ≤ p) (one : ∑ v, p v ≤ 1) :
    ∃ j ≤ n, ∀ [Fintype Φ.Y], ∑ y, (gibbs (fun Z => ∑ v, p v * (Φ.power m y (π v) j).mass Z) -
      ∑ A, gibbs fun Z => ∑ v with P v = A, p v * (Φ.power m y (π v) j).mass Z) ≤ m ^ j * (Fintype.card Φ.Y * ((1 + Real.log (Fintype.card V)) / B +
        Fintype.card (κ' × κ') * (2 * Fintype.card κ) * (1 - 1 / (18 * Fintype.card (κ' × κ'))) ^ K)) := by
  classical
  have i := Fintype.ofFinite Φ.Y
  have mass {j} (l : j ≤ n) (y v) : (m ^ j : ℝ)⁻¹ * (Φ.power m y (π v) j).mass ⊤ ≤ 1 := inv_mul_le_one_of_le₀ (Φ.power_mass_le y _ pos l) (by positivity)
  obtain ⟨b, mem, fall⟩ := exists_le_of_sum_le (nonempty_range_iff.2 B0.ne') (g := fun _ => Fintype.card Φ.Y * ((1 + Real.log (Fintype.card V)) / B))
    (f := fun b => ∑ y, Φ.δ m y π (b * (K * r)) p - ∑ y, Φ.δ m y π ((b + 1) * (K * r)) p) (by
      rw [sum_range_sub' fun b => ∑ y, Φ.δ m y π (b * (K * r)) p]
      refine (sub_le_self _ (sum_nonneg fun y _ => deficiency_nonneg _ fun v => mul_nonneg (l v) (by positivity))).trans
        ((sum_le_sum fun y _ => deficiency_le_log (by positivity) (mass (by simp) y) l one).trans_eq (by simp; field_simp)))
  have le {k} (h : k ≤ K) : b * (K * r) + k * r ≤ n := by grw [h, ← add_one_mul, ← room]; gcongr; exact mem_range.1 mem
  refine ⟨_, le K.zero_le, fun {i'} => ?_⟩
  cases Subsingleton.elim i i'
  have rounds (y) : Rounds (fun k => Φ.δ m y π (b * (K * r) + k * r))
      (fun e : κ' × κ' => {w | Q w = e.1 ∧ ∃ v v', P v ≠ P v' ∧ e = (Q v, Q v')}) (fun e => {w | Q w = e.2 ∧ ∃ v v', P v ≠ P v' ∧ e = (Q v, Q v')}) K := fun k h e => by
    by_cases c : ∃ v v', P v ≠ P v' ∧ e = (Q v, Q v')
    · obtain ⟨v, v', ne, rfl⟩ := c
      have top := le h; simp only [Nat.succ_mul, ← add_assoc] at top ⊢
      obtain ⟨i, mem, T, o, yes, no⟩ := tells v v' ne y _ top
      obtain ⟨q, lo, hi, e, s⟩ := Φ.step y pos π (mem.2.trans_le top) T o
      exact ⟨q, lo, hi, fun w i => e w ▸ yes w (mem_filter.1 i).2.1, fun w i => e w ▸ no w (mem_filter.1 i).2.1, fun p l => (Φ.δ_le y pos π mem.2 top l).trans ((s p l).trans
        (add_le_add (Φ.δ_le y pos π mem.1 (mem.2.le.trans top) (mul_nonneg lo l)) (Φ.δ_le y pos π mem.1 (mem.2.le.trans top) (mul_nonneg (sub_nonneg.2 hi) l))))⟩
    refine ⟨1, zero_le_one, le_rfl, by simp only [c]; simp, by simp only [c]; simp, fun p l => ?_⟩
    rw [one_mul]; exact (Φ.δ_le y pos π (by gcongr; simp) (le h) l).trans (le_add_of_nonneg_right (deficiency_nonneg _ fun _ => by simp))
  rw [← inv_mul_le_iff₀ (by positivity), mul_sum]
  refine (sum_le_sum fun y _ => (rounds y).gain_le (by positivity) (mass (le K.zero_le) y) (fun _ => rfl) P
    (fun v v' ne => ⟨(Q v, Q v'), mem_filter.2 ⟨mem_univ _, rfl, v, v', ne, rfl⟩, mem_filter.2 ⟨mem_univ _, rfl, v, v', ne, rfl⟩⟩) l one).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, zero_mul, add_zero, ← add_one_mul b, sum_const, card_univ, nsmul_eq_mul]; linarith

end Family

end RamanujanBound.Labels
