import Gln.GaussianModel.RankTwo.GenericSurface.Degree.FinitelyManyDirections

namespace RankTwoForms.Degree
open GaussianFoundations Maass Planes Polynomial Filter Finset
open Real (log)
open Planes.Degree (Divides)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {ι : Type} [Finite ι] {F : Frame W (.N τ)} {v n m θ δ M x : ℝ} {Z S : Finset ℤ} {A : ℤ → L.Sub ι}

variable (W) in
def Agrees (A : ℤ → L.Sub ι) (Z : Finset ℤ) (θ δ : ℝ) : Prop := ∃ C : ℕ, ∀ᶠ ζ : ℕ in atTop, ∃ V : Z → L.Div, Pairwise (fun z u => V z ⊓ V u = 0) ∧
  ∀ z, Modulus W (V z) ∧ Divides W (V z) θ (ζ - z) ∧ θ * (log ζ - C) ≤ ddeg (V z) ∧ distAt (V z) (A z) (A ζ) ≤ δ

theorem Agrees.mono (a : Agrees W A Z θ δ) (l : S ⊆ Z) : Agrees W A S θ δ :=
  a.imp fun _ h => h.mono fun _ ⟨V, d, h⟩ => ⟨fun z => V ⟨z, l z.2⟩, fun _ _ n => d (by simpa), fun _ => h _⟩

theorem eventually_log (C) (o : 0 < δ) : ∀ᶠ ζ : ℕ in atTop, C < δ * log ζ :=
  ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop o).eventually_gt_atTop C

theorem exists_multiplier {ζ : ℕ} {A : L.Sub ι} (c : Clear F A) (v) (l : n ≤ m) (new : ∀ z ∈ Z, z.natAbs + 2 ≤ ζ) : ∃ H : τ → ℤ[X], Small H ∧
    (∀ i, major 1 (H i) ≤ (8 * ζ) ^ (#Z * dim m i)) ∧ (∀ z ∈ Z, ∀ i, H i * (X + C (ζ - z : ℤ)) ^ dim n i ∈ null ((ζ - z) ^ (dim n i + dim m i)) (dim m i)) ∧
    ∀ y, (admissibleAction F).op v m (fun i f => H i * taylor (ζ : ℤ) f) y ∈ (admissibleAction F).polys m A → (admissibleAction F).jet v m ζ y ∈ (admissibleAction F).polys m A := by
  induction Z using cons_induction with
  | empty => exact ⟨_, .const 1, by simp, by simp, by simp⟩
  | cons z Z _ H => ?_
  obtain ⟨big, new⟩ := (forall_mem_cons ..).1 new
  obtain ⟨H, s, le, zero, unit⟩ := H new
  obtain ⟨h, small, bound, dvd⟩ := exists_small (X + C (ζ - z : ℤ)) (-X) (short_dim (τ := τ) n) (short_dim m)
  replace dvd i := (pow_dvd_pow_of_dvd (dvd_neg.2 dvd_rfl) _).trans (dvd i)
  rw [add_neg_cancel_comm] at dvd
  refine ⟨_, small.mul s, fun i => ?_, (forall_mem_cons ..).2 ⟨fun i => ?_, fun z k i => by rw [mul_assoc]; exact Ideal.mul_mem_left _ _ (zero z k i)⟩, fun y k => unit y ?_⟩
  · grw [major_mul, le, card_cons, add_one_mul, pow_add, mul_comm, bound, dim_mono l, major_line, major_neg, major_X, pow_add, ← mul_pow, ← mul_pow]
    gcongr _ * ?_ ^ _; omega
  · rw [mul_right_comm]; exact Ideal.mul_mem_right _ _ ((Submodule.sub_mem_iff_right _ (null_of_C_dvd C_pow.dvd)).1 (null_of_dvd (dvd i)))
  have sum := (short_dim (τ := τ) n).add (short_dim m)
  have p := Small.pow (X + C (ζ - z : ℤ)) (short_dim (τ := τ) n)
  have t := (Tame.taylor ζ).mul s
  have u := (Tame.taylor ζ).mul (small.mul s)
  refine c.cancel (g := C (ζ - z : ℤ)) (by rw [coeff_C_zero]; omega) sum t ?_
  rw [Act.op_congr _ (t.mul (.pow _ sum)) (u.mul p) fun i k _ => ?_]
  · exact Act.mul_mem _ c.stable p u k
  · simp only [← mul_assoc, ← sub_mul, mul_comm _ (h i)]; exact ((dvd i).mul_right _).mul_right _

variable (c : ∀ z, Clear F (A z)) (v0 : 0 ≤ v) (n0 : 0 < n) (δ0 : 0 < δ)
include c v0 n0 δ0

theorem Agrees.excess_jet_image_le {z K} (a : Agrees W A Z θ δ) (o : 0 < θ) (l : n + θ < m) (i : z ∈ Z) (k : Bdl K) : ∀ᶠ ζ : ℕ in atTop,
    exc (((admissibleAction F).jet v n z).image K) ((admissibleAction F).polys n (A z)) ≤ exc (((admissibleAction F).jet v m ζ).image K) ((admissibleAction F).polys m (A ζ)) + 2 * n * δ := by
  obtain ⟨C, a⟩ := a
  obtain ⟨D, H⟩ : ∃ D, ∀ {V} (u : Modulus W V), ddeg V * (exc (((admissibleAction F).jet v n z).image K) ((admissibleAction F).polys n (A z)) -
      exc (((residues F u).jet v n z).image (red V K)) (red V ((admissibleAction F).polys n (A z)))) ≤ D := ⟨_, fun u => le_trans' (zeros_le (α := Unit)
    (mor_jet F v0 (lt_add_one z.natAbs)) (by positivity) (fun _ => u) Subsingleton.pairwise (fun _ => lifts F u (.taylor z)) k ((c z).bdl_ints_polys (n := n))) (by rw [Fintype.sum_unique])⟩
  filter_upwards [a, eventually_gt_atTop z.natAbs, eventually_log (D / (n * δ) + θ * C) o] with ζ ⟨V, _, h⟩ new big
  obtain ⟨u, d, deep, near⟩ := h ⟨z, i⟩
  dsimp only at d near
  generalize V _ = V at *
  have le : ((residues F u).jet v m ζ).preimage ((residues F u).polys m (red V (A ζ))) ≤ ((residues F u).jet v n z).preimage ((residues F u).polys n (red V (A ζ))) :=
    fun y h => by
    simpa [taylor_taylor] using (kills F u (by omega) (ratio_dim o.le) d).mem (m := n) ((c ζ).stable_mod u) (.taylor (z - ζ)) (.taylor ζ) (Lin.Map.mem_preimage.1 h) <|
      (eventually_dim (k := 1) (m := m) n0.le o.le (by simpa)).mono fun i l g => by
        rw [taylor_mul, taylor_X_pow]; exact Ideal.mul_mem_right _ _ (pow_null (by simpa using dvd_sub_comm.1 dvd_rfl) ((one_mul _).ge.trans l))
  have h := lt_of_mul_lt_mul_left ((H u).trans_lt ((div_lt_iff₀ (mul_pos n0 δ0)).1 (by linarith))) u.pos.le
  grw [excess_image_eq_preimage (L := Red V), excess_triangle₄ (red V K) (red V (((admissibleAction F).jet v m ζ).preimage ((admissibleAction F).polys m (A ζ)))), Spec.excess_spec_le, ← excess_image_eq_preimage _ K,
    (lifts F u (.taylor ζ)).preimage, (c z).red_polys u, (c ζ).red_polys u, le, Lin.Map.excess_preimage_le₄, (c ζ).rankModulo_residues_polys_le_distAt (c z) u n0.le, distAt_comm u.1, near] at h
  linarith

theorem Agrees.slopes (a : Agrees W A Z (n + m) δ) (l : n ≤ m) (l' : m ≤ 2 * n) (o : 0 < M) (mass : #Z * n ≤ M) : ∀ᶠ ζ : ℕ in atTop, ∃ I, Bdl I ∧ I ≤ (admissibleAction F).polys m ⊤ ∧
    exc (((admissibleAction F).jet v m ζ).image ((admissibleAction F).kern v n Z A)) ((admissibleAction F).polys m (A ζ)) ≤ exc I ((admissibleAction F).polys m (A ζ)) ∧
    ∀ B, Bdl B → exc ((admissibleAction F).polys m (A ζ)) B ≤ 2 * n * δ → (#Z * n - v) * log ζ * exc I B ≤ ht B - ht (I ⊔ B) + 13 * M * n * δ * log ζ := by
  obtain ⟨D, a⟩ := a
  have m0 := n0.trans_le l
  filter_upwards [a, Z.eventually_all.2 fun z _ => eventually_ge_atTop (z.natAbs + 2), eventually_gt_atTop 0, eventually_log D one_pos,
    eventually_log (δ := M * n * δ) ((#Z * (n + m) * D + (v + #Z * m) * log 8) * Nat.card (Blocks m × ι) + ht ((admissibleAction F).kern v n Z A)) (by positivity)]
    with ζ ⟨V, dis, H⟩ new pos large big
  choose u d deep near using H
  obtain ⟨h, s, bound, zero, unit⟩ := exists_multiplier (c ζ) v l new
  have t := (Tame.taylor ζ).mul s
  refine ⟨_, (hasMap_op_of_tame F t).image (bdl_ints_kern (v := v) (n := n) (Z := Z) c), Lin.Map.image_le_iff.2 fun _ _ => Lin.Map.mem_preimage.2 (Act.op_top _ t), ?_, fun B b e => ?_⟩
  · simp only [excess_image_eq_preimage]
    exact excess_mono₃ le_rfl fun y k => Lin.Map.mem_preimage.2 (unit y (Lin.Map.mem_preimage.1 k))
  have H := zeros_le (mor_op F (v := v) (n := m) (b := 8 * ζ) (e := fun i => dim v i + #Z * dim m i) (t := v + #Z * m) (by omega)
    (Width.ratio_add _ (ratio_dim v0) (by simpa [Width.Ratio, mul_div_assoc] using (ratio_dim (τ := τ) m0.le).const_mul (#Z : ℝ))) fun i k lt => ?_) (by positivity)
    u dis (fun z => lifts F (u z) t) (bdl_ints_kern (n := n) (Z := Z) c) b; swap
  · grw [major_mul, bound, taylor_X_pow, major_pow, major_line, pow_add, mul_comm]
    gcongr <;> omega
  have r := (excess_le_rk₂ (((admissibleAction F).op v m fun i f => h i * taylor (ζ : ℤ) f).image ((admissibleAction F).kern v n Z A)) B).trans (rk_le_card _)
  generalize E : exc _ B = ρ at H r ⊢
  replace H := (sum_le_sum (f := fun _ => (n + m) * (log ζ - D) * (ρ - 4 * n * δ)) fun z _ => ?_).trans H
  · rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, Nat.cast_mul, Real.log_mul (by simp) (by positivity)] at H
    grw [← r] at big
    have : 0 ≤ #Z * (n + m) * D * n * δ := by positivity
    have z : 0 ≤ log ζ := by positivity
    push_cast at H
    linear_combination H + big + 4 * this + 12 * n * δ * log ζ * mass + 4 * #Z * n * δ * log ζ * l'
  refine mul_le_mul_of_nonneg (deep z) (sub_le_sub_left ?_ _) (mul_nonneg (by positivity) (by linarith)) ?_; swap
  · grw [sub_nonneg, ← E, excess_image_eq_preimage, excess_image_eq_preimage, ← (lifts F (u z) t).preimage, Spec.excess_spec_le]
  grw [show Lin.Map.image _ _ ≤ (residues F (u z)).polys m (red _ (A z)) from ?_, excess_triangle₄ _ (red _ ((admissibleAction F).polys m (A ζ))), Spec.excess_spec_le, e,
    (c ζ).red_polys (u z), (c z).rankModulo_residues_polys_le_distAt (c ζ) _ m0.le, near, l']
  · linarith
  grw [Act.kern, inf_le_right, inf_le z.2, (lifts F (u z) (.taylor z)).preimage, (c z).red_polys (u z)]
  refine Lin.Map.image_le_iff.2 fun y k => ?_
  simpa [taylor_taylor] using (kills F (u z) (by have := new z z.2; omega) (Width.ratio_add _ (ratio_dim n0.le) (ratio_dim m0.le)) (d z)).mem (m := m) ((c z).stable_mod _)
    ((Tame.taylor (ζ - z)).mul s) (.taylor z) (Lin.Map.mem_preimage.1 k) <| .of_forall fun i g => by
      rw [taylor_mul, taylor_X_pow, ← mul_assoc]; exact Ideal.mul_mem_right _ _ (zero z z.2 i)

theorem bezout (a : ∀ θ > 0, θ ≤ 3 * n → Agrees W A Z θ δ) (l : δ ≤ 1) (o : 0 < M) (mass : #Z * n ≤ M) (x0 : 0 < x) :
    ∀ᶠ ζ : ℕ in atTop, ∀ B, Clear F B → dist (A ζ) B ≤ δ →
      (admissibleAction F).rank v n Z A ≤ (1 + δ) * (ht B / log ζ + (v + x + n) * (Nat.card ι - rk B)) + M * δ * (4 + 13 * M / x) := by
  obtain ⟨m, e⟩ : ∃ m, m = (1 + δ) * n := ⟨_, rfl⟩
  have p := mul_pos n0 δ0
  have m0 : 0 ≤ m := by linarith
  have m2 : m ≤ 2 * n := by nlinarith
  have sub {B : L.Sub ι} (b : Clear F B) : IsSubbundlePair ((admissibleAction F).polys m B) ((admissibleAction F).polys m ⊤) := ⟨b.bdl_ints_polys, (neutral_polys F).1, Act.polys_mono _ le_top⟩
  suffices H : ∀ᶠ ζ : ℕ in atTop, ∀ B, Clear F B → dist (A ζ) B ≤ δ → letI h := h0 ((admissibleAction F).polys m B) ((admissibleAction F).polys m ⊤)
      n * log ζ * (admissibleAction F).rank v n Z A + h ((v + x + n - #Z * n) * log ζ) ≤ h ((v + x + n) * log ζ) + n * log ζ * (#Z * n * δ * (4 + 13 * M / x)) by
    filter_upwards [H, eventually_gt_atTop 1] with ζ H one B b near
    have pos : 0 < log ζ := Real.log_pos (mod_cast one)
    specialize H B b near
    grw [← h0_nonneg (sub b) ((_ - _) * _), h0_le_ht (sub b), max_eq_left (by positivity), b.ht_polys m0, b.rk_polys m0, Act.rk_polys_top _ m0, mass, add_zero] at H
    exact le_of_mul_le_mul_left (H.trans_eq (by rw [e]; field)) (by positivity)
  refine Z.induction_on' (by simp) fun z S i s out H => ?_
  filter_upwards [H, eventually_gt_atTop 1, (a _ (half_pos p) (by linarith)).excess_jet_image_le c v0 n0 δ0 (m := m) (half_pos p) (by linarith) i (bdl_ints_kern (n := n) (Z := S) c),
    ((a (n + m) (by linarith) (by linarith)).mono s).slopes c v0 n0 δ0 (by linarith) m2 o (by grw [s, mass])] with ζ H one new ⟨I, bdl, top, le, h⟩ B b near
  have pos : 0 < log ζ := Real.log_pos (mod_cast one)
  specialize H B b near
  replace near : dist ((admissibleAction F).polys m (A ζ)) ((admissibleAction F).polys m B) ≤ 2 * n * δ := by grw [(c ζ).dist_polys b m0, near, m2]
  have q := sub b
  have convex := h0_add_le q ((v + x + n - (#S + 1) * n) * log ζ) ((v + x + n - #S * n) * log ζ)
  generalize E : -((v + x + n - (#S + 1) * n) * log ζ) = t at convex
  have slope := slopesLe_zero.1 (slopesLe_step q t) _ (Bdl.sup bdl (bundle_step q t)) le_sup_right (sup_le top (step_le q t))
  specialize h _ (bundle_step q t) ((excess_mono₃ le_rfl (le_step q t)).trans ((excess_le_dist₂ ..).trans near))
  have small : exc I (step ((admissibleAction F).polys m B) ((admissibleAction F).polys m ⊤) t) ≤ 13 * M * n * δ / x :=
    (le_div_iff₀ x0).2 (le_of_mul_le_mul_left (by subst E; unfold exc at h ⊢; linarith) pos)
  rw [Act.rank_insert, card_insert_of_notMem out]
  grw [new, le, excess_triangle₄ I (step ((admissibleAction F).polys m B) ((admissibleAction F).polys m ⊤) t), small, excess_triangle₄ _ ((admissibleAction F).polys m B), excess_of_ge₂ (le_step q t),
    excess_le_dist₂, dist_comm, near]
  push_cast; linear_combination H + convex

end RankTwoForms.Degree
