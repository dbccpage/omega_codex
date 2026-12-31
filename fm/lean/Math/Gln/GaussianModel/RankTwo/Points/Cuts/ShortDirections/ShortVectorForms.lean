import Gln.GaussianModel.RankTwo.Points.Cuts.ShortDirections.SmallPrimeValues
import Gln.GaussianModel.RankTwo.Points.Cuts.ShortDirections.FareyShortDirections
import Gln.GaussianModel.RankTwo.Lattices.Mertens
import Mathlib.NumberTheory.Primorial

noncomputable section
namespace RankTwoForms.Points.Knives.Short
open GaussianFoundations Maass Planes Points.Rows Finset Real Lin.Sub
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Reduction (Reduces)
variable {τ : Scale} {Q : Width τ} {α : Type} [Fintype α] {a b : α → FldInt} {c X : ℕ} {ε ρ : ℝ}

theorem mertens_succ : ∃ C, ∀ x ≥ 1, log x - C ≤ ∑ q ∈ SplitPrime.upTo x, log q.1 / (q.1 + 1) := by
  obtain ⟨C, -, h⟩ := SplitPrime.mertens
  have s : Summable fun q : ℕ => 2 * (q : ℝ) ^ (1 / 2 - 2 : ℝ) := (summable_nat_rpow.2 (by norm_num)).mul_left 2
  refine ⟨C + fldDeg * ∑' q : ℕ, 2 * (q : ℝ) ^ (1 / 2 - 2 : ℝ), fun x o => ?_⟩
  have h := (abs_le.1 (h x o)).1
  have k := SplitPrime.sum_le (SplitPrime.upTo x) (f := fun q => 2 * (q : ℝ) ^ (1 / 2 - 2 : ℝ)) fun _ _ => by positivity
  grw [s.sum_le_tsum _ fun _ _ => by positivity] at k
  have l (q : SplitPrime) : log q.1 / q.1 ≤ log q.1 / (q.1 + 1) + 2 * (q.1 : ℝ) ^ (1 / 2 - 2 : ℝ) := by
    have p : (0 : ℝ) < q.1 := mod_cast q.2.pos
    have := log_natCast_nonneg q
    grw [rpow_sub p, rpow_two, ← mul_div_assoc, ← show log q.1 ≤ 2 * (q.1 : ℝ) ^ (1 / 2 : ℝ) by linarith [log_le_rpow_div p.le one_half_pos]]
    field_simp; nlinarith
  linarith [(sum_le_sum (s := SplitPrime.upTo x) fun q _ => l q).trans_eq sum_add_distrib]

section
variable {R : (τ → Qbar) → Prop} {L : Lin} (𝒜 : Acts Q R L)

def forms (a b : α → FldInt) (c : ℕ) (ε : ℝ) : L.Map Unit (α × Unit) :=
  .tuple fun j => (𝒜.cut Unit ε).comp (𝒜.moebius Unit 1 !![c, intEmb (a j); 0, intEmb (b j)])

variable [Ranked L] [PolyClosed R] [Q.Linear] (int : ∀ a, Powers R (intEmb a))
include int

theorem reduces_forms {R' : (τ → Qbar) → Prop} {L' : Lin} [Ranked L'] {ℬ : Acts Q R' L'} {φ : Spec L' L}
    (h : ∀ {T}, IsOper R T → Reduces φ (ℬ.oper Unit Unit T) (𝒜.oper Unit Unit T)) : Reduces φ (forms ℬ a b c ε) (forms 𝒜 a b c ε) := by
  have r (j : α) := (h (.jet .zero (Q.len ε))).comp (h (.moebius (powers_matrix (.nat c) (int (a j)) .zero (int (b j))) (Q.short_len 1)))
  convert Reduces.blocks (φ := φ) (ι := Unit) (u := fun j _ x => forms ℬ a b c ε (fun _ => x) j) (u' := fun j _ x => forms 𝒜 a b c ε (fun _ => x) j)
    fun j _ => r j.1 using 1 <;> simp <;> rfl

theorem preimage_forms {S : Finset Qbar} {a b : S → FldInt} {A : Qbar → L.Sub Unit} (s : ∀ z, 𝒜.Stable (A z)) (o : 0 ≤ ε) (hc : c ≠ 0 ∧ Powers R (c : Qbar)⁻¹)
    (hb : ∀ j, intEmb (b j) ≠ 0 ∧ Powers R (intEmb (b j))⁻¹) (e : ∀ j, j.1 = intEmb (a j) / intEmb (b j)) :
    (forms 𝒜 a b c ε).preimage (pi fun j => 𝒜.polys Unit ε ⊓ A j) = zeros 𝒜 Unit A S ε := by
  ext x
  rw [Lin.Map.mem_preimage, mem_zeros, Lin.Sub.mem_pi, Subtype.forall']
  refine forall_congr' fun j => ?_
  simp only [forms, Lin.Map.tuple_apply, Lin.Map.comp_apply, Lin.Sub.mem_inf, 𝒜.jet_mem_polys .zero ε, true_and]
  have u : (c : Qbar) ≠ 0 := mod_cast hc.1
  have v := (hb j).1
  have p : Powers R j := by rw [e, div_eq_mul_inv]; exact (int _).mul (hb j).2
  rw [← 𝒜.jet_moebius_mem_iff (powers_matrix (.nat c) (int (a j)) .zero (int (b j))) zero_le_one (by simp) .zero p (by simp [e j, v]) o
    (powers_matrix hc.2 (hc.2.mul p).neg .zero (hb j).2) (by simp [Matrix.one_fin_two, u, v, e j, div_eq_mul_inv]) (mem_polys_one 𝒜 x) (s j), pow_unit]

theorem rk_forms {S : Finset Qbar} {a b : S → FldInt} (n : Nodes R S) (o : 0 ≤ ε) (m : 1 ≤ #S * ε) (hc : c ≠ 0 ∧ Powers R (c : Qbar)⁻¹)
    (hb : ∀ j, intEmb (b j) ≠ 0 ∧ Powers R (intEmb (b j))⁻¹) (e : ∀ j, j.1 = intEmb (a j) / intEmb (b j)) : rk (forms 𝒜 a b c ε).range = 1 := by
  have k : (forms 𝒜 a b c ε).ker = ⊥ := le_bot_iff.1 fun x h => Lin.Sub.mem_bot.2 <|
    𝒜.eq_zero_of_jets (c := id) (ε := fun _ => ε) n.integral (fun _ _ => o) n.distinct (𝒜.polys_mono (by simpa) (mem_polys_one 𝒜 x)) <|
    fun z m => Acts.mem_bot_pow.1 ((mem_zeros 𝒜).1 ((preimage_forms 𝒜 int (A := fun _ => ⊥) (fun _ => 𝒜.Stable.bot) o hc hb e).le (Lin.Map.preimage_mono _ bot_le h)) z m)
  simpa [k] using (forms 𝒜 a b c ε).rk_ker_add_range

end

variable {L : Lin} [World L] {W : AllFields τ L} [Q.Linear] (F : Frame W Q)

omit [Q.Linear] in
theorem sizeOn_int {k : τ → FldInt} {n t} (p : 0 < ρ) (h : (Width.N τ).Ratio n t) (l : ∀ᶠ i in τ.𝒰, ‖(k i : Adele)‖ ≤ ρ ^ n i) :
    W.SizeOn .univ ((t * log ρ) • W.infty) fun i => intEmb (k i) := .of_house datum.emb (y := fun i => k i) fun d e => by
  filter_upwards [l, (h.mul_const _).eventually_le_const e] with i l e
  refine ⟨(k i).2, le_trans ?_ (l.trans (le_exp_of_log_le (by rwa [log_pow, ← div_le_iff₀ (Nat.cast_pos.2 (τ.N_pos i)), mul_div_right_comm])))⟩
  exact (NumberField.canonicalEmbedding.norm_le_iff ..).2 fun φ => (norm_toArch_apply _ (.mk φ)).ge.trans (Adele.norm_apply_le (k i) _)

open _root_.Polynomial hiding X in
theorem mor_forms (ha : ∀ j, ‖(a j : Adele)‖ ≤ ρ) (hb : ∀ j, ‖(b j : Adele)‖ ≤ ρ) (x : 1 ≤ ρ) (p : 0 < c) (o : 0 ≤ ε) :
    (forms F.toActs a b c ε).Mor 0 fun _ => (Q.scale * (log 2 + log ρ + ε * log c)) • W.infty := .tuple fun j => by
  have m := IsOper.moebius (R := Adm) (g := !![c, intEmb (a j); 0, intEmb (b j)]) (fun _ _ => .adm _) (Q.short_len 1)
  have k := IsOper.jet (R := Adm) .zero (Q.len ε)
  have r := Q.ratio_N (Q.ratio_len zero_le_one)
  have r' := Acts.ratio_len_succ (Q := Q) zero_le_one
  refine (F.mor_oper (κ := Unit) (κ' := Unit) (v := 1) (k.comp m) fun n l d => ?_).congr fun y => by
    simp only [Lin.Map.comp_apply, F.mem_polys.1 (mem_polys_one _ y)]
    exact (F.oper_oper_on k m (mem_polys_one _ y) r' r' (.of_forall fun _ _ _ => Acts.degree_moebius_lt) (by simp)).symm
  have u := sizeOn_int (W := W) (k := fun i => a j ^ (n i - d i) * b j ^ (Q.len 1 i - n i)) (one_pos.trans_le x) r <| l.mono fun i l => by
    grw [map_mul, map_pow, map_pow, norm_mul_le, norm_pow_le, norm_pow_le, ha, hb, ← pow_add]; exact pow_le_pow_right₀ x (by omega)
  have v := AllFields.SizeOn.int (W := W) (Z := .univ) (k := fun i => if d i < Q.len ε i then c ^ d i else 0) (Nat.cast_pos.2 p) (Q.ratio_N (Q.ratio_len o)) <|
    .of_forall fun i => by
      split_ifs with h
      · exact mod_cast Nat.pow_le_pow_right p h.le
      · simp
  refine ((((AllFields.SizeOn.choose r l d).mul u).mul v).mono (le_of_eq (by module))).congr (l.mono fun i l => ?_)
  have e : moebiusPoly !![c, intEmb (a j); 0, intEmb (b j)] (Q.len 1 i) (.X ^ n i) =
      ((.X + C (intEmb (a j))) ^ n i).comp (C (c : Qbar) * .X) * C (intEmb (b j) ^ (Q.len 1 i - n i)) := by
    rw [moebiusPoly, sum_eq_single_of_mem _ (mem_range_succ_iff.2 l) fun _ _ h => by simp [h]]; simp
  rw [coeff_modByMonic_X_pow, taylor_zero, e, coeff_mul_C, comp_C_mul_X_coeff, coeff_X_add_C_pow, map_mul, map_pow, map_pow]
  split_ifs <;> push_cast <;> ring

theorem powers_split {q : SplitPrime} {θ} (a) (m : a ∈ q.ideal.asIdeal) : Powers (W.Integral (powerAt W datum.emb q.ideal θ)) (intEmb a / q.1) := .of_size fun z n => by
  rw [show intEmb a / q.1 = datum.emb (a / q.1) by simp [intEmb], W.size_eq, AllFields.divisor_apply (v := some q.ideal) (right_ne_zero_of_mul n)]
  refine mul_nonpos_of_nonpos_of_nonneg (log_nonpos (Spot.abs_nonneg ..) ((map_div₀ ..).trans_le (div_le_one_of_le₀ ?_ (apply_nonneg ..)))) ((W.wide _).div_nonneg _ z)
  refine (abs_le_of_mem (j := 1) (by simpa)).trans (le_trans (by simp [q.2.factorization_self]) (abs_natCast_ge q.2 q.absNorm_ideal ?_ q.2.ne_zero))
  rw [q.mem_ideal_pow, map_natCast, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt q.2.pos (lt_self_pow₀ q.2.one_lt one_lt_two)

variable [Reductions L]

theorem ht_forms : ∃ C, ∀ {Q : Width τ} [Q.Linear] (F : Frame W Q) {α : Type} [Fintype α] {a b : α → FldInt} {X : ℕ} {ε : ℝ}, 0 < X → 0 ≤ ε → 0 < Q.scale →
    (∀ j, ‖(a j : Adele)‖ ≤ fldRoot (X ^ 2)) → (∀ j, ‖(b j : Adele)‖ ≤ fldRoot (X ^ 2)) → (∀ j, intEmb (b j) ≠ 0) →
    rk (forms F.toActs a b (primorial (X ^ 2)) ε).range = 1 → ht (forms F.toActs a b (primorial (X ^ 2)) ε).range ≤ Q.scale * (C + 3 * (ε * X ^ 2)) := by
  obtain ⟨C, M⟩ := mertens_succ
  refine ⟨log 2 + C / (2 * fldDeg), fun {Q} _ F α _ a b X ε x o σ ha hb n one => ?_⟩
  replace x : (1 : ℝ) ≤ X ^ 2 := one_le_pow₀ (mod_cast x)
  have m := mor_forms F ha hb (one_le_fldRoot x) (primorial_pos (X ^ 2)) o
  set J := forms F.toActs a b (primorial (X ^ 2)) ε
  let V (q : SplitPrime) := powerAt W datum.emb q.ideal (1 / (q.1 + 1) * Q.scale)
  have pos (q) : PosDiv (V q) := (modulus_powerAt (by positivity)).toPosDiv
  let P := SplitPrime.upTo (X ^ 2)
  have half (q) (h : q ∈ P) : lenAt (V q) .snd J.graph ≤ ddeg (V q) * (1 / 2) := by
    have le : V q ≤ (1 / (q.1 + 1) * Q.scale * log q.1) • W.splitting.div ⟨q.1, q.2⟩ := by
      simp only [V, powerAt, q.absNorm_ideal]
      exact smul_le_smul_of_nonneg_left (div_le_part.trans (part_le_splitting (by simp [q.mem_ideal]))) (by positivity)
    have : Fact (W.infty ⊓ V q = 0) := fact_infty (pos q).nonneg le
    obtain ⟨K, k, z⟩ := exists_vanishing (F.mod (V q)) (θ := 1 / (q.1 + 1)) powers_split (by simpa using F.kills_prime ⟨q.1, q.2⟩ (pos q) (by positivity) le .one)
      (by positivity) (div_le_one_of_le₀ (by simp) (by positivity))
    let J' := forms (F.mod (V q)) a b (primorial (X ^ 2)) ε
    have r : Reduces (red (V q)) J J' := reduces_forms _ (fun a => .of_isIntegral (.map_of_comp_eq (.id ℤ) datum.emb (Subsingleton.elim ..) a.2)) F.reduces_oper
    have l : K ≤ J'.ker := fun y i => by
      simp [J', forms, funext_iff, z y i _ _ _ ((q.2.dvd_primorial_iff (n := X ^ 2)).2 (mod_cast SplitPrime.mem_upTo.1 h)) (primorial_pos _).ne' (n _)]
    rw [← mul_rk_map_red (pos q).nonneg, show (red (V q) J.graph).map .snd = J'.range by
      ext; simp [mem_map_snd, -Lin.Sub.mem_map, r.rel_iff fun _ _ => Lin.Map.rel_graph]]
    refine mul_le_mul_of_nonneg_left ?_ (pos q).pos.le
    rw [excess_eq_rank_sub_rank_inf₂, top_inf_eq, show (q.1 + 1 : ℝ) * (1 / (q.1 + 1) / 2) = 1 / 2 by field_simp] at k
    linarith [rk_mono l, J'.rk_ker_add_range, rk_top (L := Red (V q)) (ι := Unit)]
  have L := lenAt_liouville .snd (∑ q ∈ P, V q) m.bundle_graph₃
  rw [lenAt_sum _ _ (fun q _ => (pos q).nonneg) fun q _ q' _ n => powerAt_inf (by positivity) (by positivity) (SplitPrime.ideal_injective.ne n), map_sum,
    show J.graph.map .snd = J.range by ext; simp [mem_map_snd, -Lin.Sub.mem_map], one] at L
  have H := (sum_le_sum half).trans_eq (sum_mul ..).symm
  have S : Q.scale * (2 * log (fldRoot (X ^ 2)) - 2 * (C / (2 * fldDeg))) ≤ ∑ q ∈ P, ddeg (V q) := calc
    _ = Q.scale / fldDeg * (log (X ^ 2) - C) := by rw [log_exp]; ring
    _ ≤ _ := by grw [M _ x, mul_sum]; exact sum_le_sum fun q _ => (degree_powerAt.trans (by rw [q.absNorm_ideal]; ring)).ge
  have z := log_nonneg (one_le_fldRoot x)
  generalize log (fldRoot (X ^ 2)) = y at *
  have g : deg (Sum.elim 0 _) J.graph = _ := m.deg_eq.trans (deg_zero _)
  have v := vol_sub_le_of_le (D := Sum.elim 0 fun _ => (Q.scale * (log 2 + y + ε * log (primorial (X ^ 2)))) • W.infty)
    (V := (Q.scale * (log 2 + y + ε * log (primorial (X ^ 2)))) • W.infty) (Sum.rec (fun _ => Places.smul_div_nonneg (by positivity) W.infty_nonneg) fun _ => le_rfl) (bot_le (a := J.graph))
  have c : log (primorial (X ^ 2)) ≤ 3 * X ^ 2 := by
    grw [log_le_log (mod_cast primorial_pos _) (Nat.cast_le.2 (primorial_le_four_pow _))]
    push_cast; grw [log_pow, log_le_sub_one_of_pos four_pos]; push_cast; linarith
  simp only [deg, vol_zero, vol_bot, ht_top, rk_bot, Lin.Map.rk_graph, map_smul, W.degree_infty, smul_eq_mul, Nat.card_unique, Nat.cast_one] at g v
  linarith [ht_nonneg (show Bdl (J.graph ⊓ ker .snd) from Bdl.inf m.bundle_graph₃ (Bdl.comap Bdl.bot)), mul_le_mul_of_nonneg_left c (mul_nonneg σ.le o)]

variable [Sheaves L] [Places L]

theorem exists_pair : ∃ C, ∀ {Q : Width τ} [Q.Linear] (F : Frame W Q) {S : Finset Qbar} {A : Qbar → L.Sub Unit} {X : ℕ} {ε : ℝ}, 0 < X → 0 ≤ ε → 0 < Q.scale →
    (∀ z ∈ S, IsFarey X z) → 1 ≤ #S * ε → (∀ z, On F.sitesᶜ (A z)) → (∀ z, Bdl (A z)) → ∃ I Z : L.Sub (S × Unit), Bdl I ∧ Bdl Z ∧
    ht I + ht Z ≤ Q.scale * (C + 3 * (ε * X ^ 2)) + ε * ∑ z ∈ S, ht (A z) ∧ ∀ D : Depth W, X ^ 2 < D.p →
      exc ⊤ (zeros F.toActs Unit A S ε) - exc ⊤ (zeros (D.acts F) Unit (D.red <| A ·) S ε) ≤ exc I Z - exc (D.red I) (D.red Z) := by
  obtain ⟨C, H⟩ := ht_forms (W := W)
  refine ⟨C, fun {Q} _ F S A X ε x o σ f m on bdl => ?_⟩
  choose γ s ne e using fun j : S => f j j.2
  let a j := (γ j).1 0 1
  let b j := (γ j).1 1 1
  have n j : intEmb (b j) ≠ 0 := by simpa [intEmb] using ne j
  have le i j := (Lattices.abs_le_size _ i 1).trans (le_root (Lattices.size_pos _) (s j))
  have c := primorial_pos (X ^ 2)
  have one := rk_forms F.toActs (fun _ => .adm _) (a := a) ⟨fun _ _ => .adm _, fun _ _ _ _ => distinct_adm.2⟩ o m ⟨c.ne', .adm _⟩ (fun j => ⟨n j, .adm _⟩) e
  have P : Neutral (F.polys Unit ε) := F.neutral_polys
  have Z (j : S) := Bdl.inf P.1 (bdl j)
  refine ⟨(forms F.toActs a b (primorial (X ^ 2)) ε).range, pi fun j => F.polys Unit ε ⊓ A j, Bdl.relImage (mor_forms F (le 0) (le 1) (one_le_fldRoot (one_le_pow₀ (mod_cast x))) c o).bundle_graph₃ Bdl.top, Bdl.pi Z,
    add_le_add (H F x o σ (le 0) (le 1) n one) ?_, fun D l => sub_le_sub ?_ ?_⟩
  · rw [ht_pi Z, ← sum_coe_sort S, mul_sum]
    refine sum_le_sum fun j _ => ?_
    have h := ht_inf_pow P.1 (bdl j) (Line.indep_polys F (on j))
    rw [pow_unit, P.2, mul_zero, zero_add] at h
    exact h.trans_le (mul_le_mul_of_nonneg_right (Line.rk_polys_le _ o) (ht_nonneg (bdl j)))
  · rw [← preimage_forms F.toActs (fun _ => .adm _) (fun z => F.stable (on z)) o ⟨c.ne', .adm _⟩ (fun j => ⟨n j, .adm _⟩) e]
    exact excess_le_of_map₂ (forms F.toActs a b _ ε) fun y h => ⟨Lin.Map.mem_image.2 ⟨y, h, rfl⟩, Lin.Map.mem_preimage.2⟩
  have u : primorial (X ^ 2) ≠ 0 ∧ Powers (IntegralAtPrime W D.p) (primorial (X ^ 2) : Qbar)⁻¹ :=
    ⟨c.ne', mod_cast powers_inv (W := W) (u := primorial (X ^ 2)) (mod_cast mt D.p.2.dvd_primorial_iff.1 l.not_ge)⟩
  have v (j) : intEmb (b j) ≠ 0 ∧ Powers (IntegralAtPrime W D.p) (intEmb (b j))⁻¹ := ⟨n j, powers_intEmb_inv (not_dvd_entry (s j) (ne j) l)⟩
  let J := forms (D.acts F) a b (primorial (X ^ 2)) ε
  have r : Reduces D.red (forms F.toActs a b (primorial (X ^ 2)) ε) J := reduces_forms _ powers_intEmb (F.reducesAt_oper _ _ _)
  have I : J.range = D.red (forms F.toActs a b (primorial (X ^ 2)) ε).range :=
    eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun y _ => Lin.Map.mem_preimage.2 (r.mapsTo (X := ⊤) (by simp) y (by simp)))
      (by rw [Spec.rk_eq, one, rk_forms _ powers_intEmb (nodes_farey f l) o m u v e])
  rw [← I, ← preimage_forms (D.acts F) powers_intEmb (fun z => D.stable F (Motives.on_redAt (on z))) o u v e]
  simp only [Lax.map_pi, Motives.redAt_inf_indep (Line.indep_polys F (on _)), D.red_polys F o]
  exact (excess_mono₃ le_rfl (J.gc.l_u_le _)).trans (J.excess_image_le₄ ..)

end RankTwoForms.Points.Knives.Short
