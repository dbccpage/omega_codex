import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaKoszul.Corona
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaKoszul.WebExactness

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Filter MeasureTheory Torus
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H ι : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] {p : Polarisation P Γ} {j : Cocycle σ P Γ} {ρ : σ → H → P → ℝ≥0} {t δ : ℝ}
  [IsLamination P Γ H] {d : ℕ} {f : ι → Clˣ → Cl}

theorem _root_.SteinbergRankThree.Lam.Jets.times_sum (J : Jets K P) (S : Finset ι) {F : ι → σ → P → Cl} (h : ∀ a, IsNearMult (F a)) :
    J.times (fun i z => ∑ a ∈ S, F a i z) = ∑ a ∈ S, J.times (F a) := by
  choose f m n using h
  rw [Jets.times_eq (.sum (s := S) fun a _ => m a) (by simpa using IsNull.sum (s := S) fun a _ => n a)]
  simp only [Jets.times_eq (m _) (n _), Jets.mul, ← Jets.app_sum (F := S) fun a _ => (m a).isOper]
  congr 1; ext; simp [Finset.sum_mul]

variable [TatePeriod] (L : Label K P Γ H)

def Character.orbit (u : Character P Γ) (t : ℝ) (B : σ → Clˣ → Cl) (b : ℤ) (i : σ) (z : P) : Cl :=
  (Torus.polarisation.cocycle t).orbit B (Period.int.symm b) i (u z)

theorem Character.raises_orbit (u : Character P Γ) (four : ∀ γ, 4 ∣ (u.hom γ).int) {B : σ → Clˣ → Cl} (h : IsMult B) {n C : ℕ} (pos : 0 < t)
    (lt : C * t < δ) (l : ∀ R, ∀ᶠ i in σ.𝒰, ∀ w ∈ region _ R, LogLe (B i w) (expo t i * (C + (n - 1) * val w ^ 2))) (c : ℤ) :
    IsScalar (fun _ => .univ (α := H)) (fun b => u.orbit (n * t) B (4 * b + c)) ∧
      L.Raises (L.scalar (fun _ => .univ) fun b => u.orbit (n * t) B (4 * b + c)) (u.cocycle (n * t)) (bulk δ * u.weight (n * t)) := by
  replace l (b : ℤ) (R) : ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R,
      LogLe (u.orbit (n * t) B b i z) (expo t i * (C + n * val (u z) ^ 2 - (val (u z) - b) ^ 2)) := by
    obtain ⟨R', r⟩ := ((LeafAction.isFn (Period.int.symm b)⁻¹).comp u.isFn).exists_mapsTo R
    filter_upwards [l R', eventually_exponent_nat_mul n t] with i l e z m
    simp only [orbit, Cocycle.orbit, Polarisation.cocycle_toFun, Torus.polarisation, ← Units.val_pow_eq_pow_val]
    refine ((LogLe.unit _).mul (l _ (r m))).mono (le_of_eq ?_)
    simp only [e, val_pow, val_mul, val_zpow, val_nome_eq_one, val_smul, Period.int_inv, Equiv.apply_symm_apply]; push_cast; ring
  have s : IsScalar (fun _ => .univ (α := H)) (u.orbit (n * t) B) := by
    refine ⟨fun _ => .univ, fun _ => (h.orbit _ _).comp u.isFn, h.isFn.imp fun _ h _ => h.mono fun i h =>
      (((Cocycle.isFn _ _ i).mono bot_le).mul (h.comp ((LeafAction.isFn _).mono bot_le))).comp (u.isFn.mono bot_le), fun R T _ => ?_⟩
    obtain ⟨M, k⟩ := exists_nat_gt (-T / t)
    obtain ⟨V, v⟩ := u.exists_val_le R
    filter_upwards [u.eventually_far R (M + C + n * V ^ 2)] with b far _
    filter_upwards [l b R, eventually_exponent_nat_mul M t, inv_pow_exponent_le_size (neg_lt.1 ((div_lt_iff₀ pos).1 k))] with i l e k z m
    refine le_trans ?_ k
    rw [inv_pow, ← NNReal.rpow_natCast, ← NNReal.rpow_neg, e, Nat.cast_mul, ← neg_mul, mul_comm (-_)]
    have : n * val (u z) ^ 2 ≤ n * V ^ 2 := by grw [← sq_abs, v z m]
    exact (l z m).mono (mul_le_mul_of_nonneg_left (by linarith [far z m]) (by simp))
  replace s := s.comp (e := fun b => 4 * b + c) fun _ _ => by simp
  refine ⟨s, L.raises_scalar s ((u.isMetric _).1.bulk δ) (fun γ => ?_) fun b R => ?_⟩
  · obtain ⟨k, e⟩ := four γ
    refine ⟨.addLeft k, fun b => ⟨by simp, .of_forall fun i z => ?_⟩⟩
    have : Period.int.symm (4 * (k + b) + c) = u.hom γ * Period.int.symm (4 * b + c) := Period.int.injective (by simp [e, mul_add, add_assoc])
    simp only [orbit, Equiv.coe_addLeft, this, Cocycle.orbit, Cocycle.mul, u.smul, map_inv, mul_inv_rev, mul_smul]
    exact mul_assoc ..
  · filter_upwards [l (4 * b + c) R, eventually_exponent_nat_mul n t, eventually_exponent_nat_mul C t, pow_exponent_le_size (lt.trans_le' (by positivity)) lt] with i l e e' k _ _ z m
    simp only [Pi.mul_apply, bulk_apply, weight]
    grw [← k, ← NNReal.rpow_natCast, ← NNReal.rpow_add ell_ne]
    refine (l z m).mono ?_
    grw [e, e', sub_le_self _ (sq_nonneg _)]; push_cast; linarith

namespace IsSystem
variable [Fintype ι] (y : IsSystem d f)
include y

theorem exists_coeffs : ∃ n C : ℕ, 0 < n ∧ ∀ (k : ℕ) (t : ℝ), (k ^ 2 : ℕ) * t = 1 → ∃ B : ι → σ → Clˣ → Cl, (∀ a, IsMult (B a)) ∧
    (∀ a R, ∀ᶠ i in σ.𝒰, ∀ w ∈ region _ R, LogLe (B a i w) (expo t i * (C + (n - 1) * val w ^ 2))) ∧ ∀ γ : Period, IsNull fun i w =>
      ∑ a, f a (w ^ (sqrtN i / k)) * (Torus.polarisation.cocycle (n * t)).orbit (B a) γ i w - (peak γ.int w).1 ^ expo ((n + d : ℕ) * t) i := by
  obtain ⟨𝕜, C, h⟩ := y.corona
  choose A bd near using fun i : σ => h (sqrtN i * σ.N i) _ (size_pos (-σ.N i) i)
  refine ⟨C + 2, (C + 2 + d) ^ 2 + C, by simp, fun k t e => ?_⟩
  have k0 : k ≠ 0 := by rintro rfl; simp at e
  obtain ⟨m, hm⟩ : ∃ m : σ → ℕ, ∀ i, sqrtN i / k = m i := ⟨_, fun _ => rfl⟩
  have E : ∀ᶠ i in σ.𝒰, expo t i = m i ^ 2 ∧ 1 ≤ (m i : ℝ) ^ 2 := by
    filter_upwards [eventually_exponent_nat_mul (k ^ 2) t, eventually_sqrtN_sq, eventually_dvd_sqrtN k0, eventually_sqrtN_pos] with i a b c p
    rw [e, ← b, ← Nat.mul_div_cancel' c, mul_pow, hm] at a
    exact ⟨mul_left_cancel₀ (pow_ne_zero 2 k0) a.symm, one_le_pow₀ (mod_cast hm i ▸ Nat.div_pos (Nat.le_of_dvd p c) (by omega))⟩
  have reg (R) : ∀ᶠ i in σ.𝒰, ∀ w ∈ region Clˣ R, w ^ m i ∈ region _ (sqrtN i * σ.N i) := (σ.tendsto_N.eventually_ge_atTop R).mono fun i l w r =>
    region_mono (Nat.mul_le_mul (hm i ▸ Nat.div_le_self ..) l) (IsTorus.pow_mem _ r)
  have le (a R) : ∀ᶠ i in σ.𝒰, ∀ w ∈ region _ R, LogLe (A i a (w ^ m i)) (expo t i * (C * (1 + val w ^ 2))) := by
    filter_upwards [reg R, E] with i r E w o
    refine LogLe.mono ((bd i a).2 _ (r w o)) ?_
    rw [E.1, val_pow]; push_cast; linarith [mul_le_mul_of_nonneg_left E.2 C.cast_nonneg]
  have mult (a) : IsMult fun i w => A i a (w ^ m i) := ⟨⟨𝕜, .of_forall fun i => (bd i a).1.comp ((IsTorus.isFn_pow _).mono bot_le)⟩, fun R =>
    ((((IsCount.expo (σ := σ) t).mul_const C).mul_const ((R + 1) ^ 2)).pow_le_size ℓ).imp fun _ l => (l.and (le a R)).mono fun i l w r =>
      (((l.2 w r).mono (by simp [mul_assoc])).on_region r).trans l.1⟩
  have pk (b) : IsMult fun (i : σ) w => (peak b w).1 ^ expo ((C + 2 + d : ℕ) * t) i := (isPeak b).isFn.isMult_pow (.expo _)
  refine ⟨_, fun a => (pk 0).mul (mult a), fun a R => ?_, fun γ => ?_⟩
  · filter_upwards [le a R, eventually_exponent_nat_mul (C + 2 + d) t] with i l e w r
    rw [← Units.val_pow_eq_pow_val, e]
    refine ((LogLe.unit _).mul (l w r)).mono ?_
    simp only [Torus.peak, val_pow, val_mul, val_zpow, val_nome_eq_one]; push_cast
    linarith [(by positivity : 0 ≤ expo t i * ((val w - (C + 2 + d)) ^ 2 + val w ^ 2 + (C + 2 + d) ^ 2))]
  have null : IsNull fun i w => 1 - ∑ a, f a (w ^ m i) * A i a (w ^ m i) := fun R T => by
    filter_upwards [reg R, σ.tendsto_N.eventually_ge_atTop ⌈-T⌉₊] with i r o w m
    exact (near i _ (r w m)).trans (size_mono (neg_le.1 (Nat.ceil_le.1 o)))
  refine ((null.comp (LeafAction.isFn γ⁻¹)).mul_left (pk γ.int)).neg.congr ?_
  choose n p s using fun a => (y.theta a).shift
  filter_upwards [E, eventually_exponent_nat_mul (C + 2 + d) t, eventually_exponent_nat_mul (C + 2) t, eventually_all.2 fun a => eventually_dvd_sqrtN (mul_ne_zero k0 (p a).ne')] with i E e e' dv
  ext w
  simp only [mul_one_sub, neg_sub, sub_left_inj, Finset.mul_sum, hm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : tatePeriodUnit ^ (-γ.int * m i) * w ^ m i = (γ⁻¹ • w) ^ m i := by simp [smul_def, mul_pow, zpow_mul]
  rw [← s a (-γ.int * m i) (.mul_left (mod_cast hm i ▸ Nat.dvd_div_of_mul_dvd (dv a)) _) (w ^ m i), this]
  have key (p c j q : Clˣ) (x y : Cl) (e : p = c * j * q) : p * (x * y) = c * x * (j * (q * y)) := by rw [e]; push_cast; ring
  simp only [Cocycle.orbit, Polarisation.cocycle_toFun, Torus.polarisation, ← Units.val_pow_eq_pow_val]
  refine key _ _ _ _ _ _ (Additive.ofMul.injective ?_)
  simp only [e, e', E.1, Torus.peak, smul_def, Period.int_inv, ofMul_mul, ofMul_zpow, ofMul_pow]; module

variable (u : Character P Γ)

theorem exists_web_mem_lattice (pos : 0 < δ) : ∃ W : BasePointFreeSections P Γ H, ∃ w > 0, ∀ c, ∃ B : ι → L.End, (∀ a b, Commute (L.fineMul u (f a)) (B b)) ∧
    (∀ s, ∑ a, L.fineMul u (f a) (B a s) = (W.sect c).scalar L.toCuts w s) ∧ ∀ a j ρ, IsNearWeight ρ →
      ∀ s ∈ L.lat (j * u.cocycle d) (bulk (-δ) * (ρ * u.weight d)), B a s ∈ L.lat (j * W.line.cocycle w) (ρ * W.line.weight w) := by
  lamination_instances P Γ H
  obtain ⟨n, C, n0, h⟩ := y.exists_coeffs (σ := σ)
  obtain ⟨k, t, four, e, o, lt⟩ : ∃ (k : ℕ) (t : ℝ), 4 ∣ k ∧ (k ^ 2 : ℕ) * t = 1 ∧ 0 < t ∧ C * t < δ := by
    obtain ⟨k, l, o⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (C : ℝ)).eventually_lt_const pos).and (eventually_gt_atTop 0)).exists
    refine ⟨4 * k, _, by simp, mul_inv_cancel₀ (by positivity), by positivity, lt_of_le_of_lt ?_ l⟩
    rw [div_eq_mul_inv]; gcongr; nlinarith
  replace four (γ) : 4 ∣ ((u ^ k).hom γ).int := by simpa using (Int.natCast_dvd_natCast.2 four).mul_right (u.hom γ).int
  obtain ⟨B, m, l, null⟩ := h k t e
  have q : 0 < (n + d : ℕ) * t := by positivity
  refine ⟨(u ^ k).sectionSystem H four, _, q, fun c => ?_⟩
  choose sc r using fun a => (u ^ k).raises_orbit L four (m a) o lt (l a) c.1
  refine ⟨_, fun a b => (Jets.commute_fine (fun _ => (sc b).commute_mul) _ _).symm, fun s => ?_, fun a j ρ w s m => ?_⟩
  · refine (hasSum_sum fun a _ => ((sc a).hasSum s).map (L.fineMul u (f a)) (Jets.continuous_times _)).unique
      (((((u ^ k).sect H four c.1).isScalar q).hasSum s).congr_fun fun b => ?_)
    have near (a) := (y.theta a).isGaussian.near (σ := σ) u.isFn
    have := (null (Period.int.symm (4 * b + c.1))).comp (u ^ k).isFn
    rw [← Jets.times_eq ((((u ^ k).sect H four c.1).isScalar q).isMult b)
      (F := fun i z => ∑ a, f a (u z ^ sqrtN i) * (u ^ k).orbit (n * t) (B a) (4 * b + c.1) i z),
      L.times_sum _ fun a => (near a).mul ((sc a).isMult b).near, LinearMap.sum_apply, map_sum]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Jets.times_mul (near a) ((sc a).isMult b).near, Jets.times_of_isMult ((sc a).isMult b)]
      exact (LinearMap.congr_fun ((L.off_cut _).commute_fine u (f a)) _).symm
    · exact this.congr ((eventually_dvd_sqrtN (m := k) (by rintro rfl; simp at e)).mono fun i v => by
        simp only [Character.orbit, Character.pow_apply, ← pow_mul, Nat.mul_div_cancel' v, Equiv.apply_symm_apply])
  have m := (r a).lat ((IsNearWeight.bulk _).mul (w.mul (u.isMetric d).1.near)) m
  have D : (d : ℝ) = (k ^ 2 : ℕ) * (d * t) := by rw [mul_left_comm, e, mul_one]
  have S : (n + d : ℕ) * t = d * t + n * t := by push_cast; ring
  rw [mul_mul_mul_comm, ← bulk_add, neg_add_cancel, bulk_zero, one_mul, mul_assoc, mul_assoc, D,
    L.lat_congr (.mul (.refl j) (((u.cocycle_pow k _).mul (.refl _)).trans ((u ^ k).cocycle_add (by positivity) (by positivity)).symm))
      (.mul (.refl ρ) (((u.weight_pow k _).mul (.refl _)).trans ((u ^ k).weight_add (by positivity) (by positivity)).symm)), ← S] at m
  refine L.lat_mono (.of_forall fun i g z => mul_le_mul_right ?_ _) m
  rw [Line.weight, Line.ω, ← NNReal.rpow_mul_natCast, mul_comm (Line.log ..)]
  exact rpow_le_iff.2 (mul_le_mul_of_nonneg_left (sq_le_parabola _) (Nat.cast_nonneg _))

theorem exact [LinearOrder ι] (h : IsGood p j ρ) :
    KosExact (fun a => L.fineMul u (f a)) fun S => L.lat (j * u.cocycle d ^ S.card) (ρ * u.weight d ^ S.card) := .of_below fun n => by
  induction n using Nat.strong_induction_on generalizing j ρ with | _ n ih
  intro x m z e
  obtain ⟨δ, pos, small⟩ := L.exists_mem_lat m
  obtain ⟨W, w, o, gen⟩ := y.exists_web_mem_lattice L u pos
  have good (n : ℕ) := h.mul ((W.nef_line.isFair_of_nef w).pow n)
  have near (m n : ℕ) := ((good m).mul ((u.isFair_character d).pow n)).near
  refine (KosExact.boundary (r := fun c => (W.sect c).scalar L.toCuts w)
    (M := fun T S => L.lat (j * W.line.cocycle w ^ T.card * u.cocycle d ^ S.card) (ρ * W.line.weight w ^ T.card * u.weight d ^ S.card))
    (fun _ _ => Jets.commute_fine_fine ..) (fun _ _ => (Sect.commute_fine _ o _ _).symm) (fun _ _ => Sect.commute _ _ o o) (fun S => ?_)
    (fun T S a k s m => ?_) (fun T S c k s m => ?_) (fun k l _ => ih k l (good _)) (by simpa using m) z fun c => ?_).imp fun _ h => by simpa using h
  · simpa only [mul_right_comm j, mul_right_comm ρ] using W.exact_pow L (h.mul ((u.isFair_character d).pow S.card)) o
  · simpa only [← Finset.card_erase_add_one k, pow_succ, mul_assoc] using ((y.theta a).raises L u).lat (near _ _) m
  · have := ((W.sect c).raises L o).lat (near _ _) m
    rw [W.line_sect] at this; rw [← Finset.card_erase_add_one k, pow_succ, pow_succ]
    rwa [mul_right_comm (j * _), mul_right_comm (ρ * _), mul_assoc j, mul_assoc ρ] at this
  obtain ⟨B, com, sum, mem⟩ := gen c
  refine ⟨_, fun S => ?_, fun S => (kos_homotopy com e S).trans (sum _)⟩
  rw [Finset.card_singleton, pow_one, pow_one, mul_right_comm j, mul_right_comm ρ]
  refine sum_mem fun a k => zsmul_mem (mem a _ _ (h.mul ((u.isFair_character d).pow _)).near _ ?_) _
  simpa only [Finset.card_insert_of_notMem (Finset.mem_compl.1 k), pow_succ, mul_assoc] using small (insert a S)

variable {L} {s : L.Fun}

theorem isometry (h : IsGood p j ρ) (m : s ∈ L.lat j (bulk t * ρ)) (e : ∀ a, L.fineMul u (f a) s ∈ L.lat (j * u.cocycle d) (ρ * u.weight d)) :
    s ∈ L.lat j ρ :=
  let _ := IsWellOrder.linearOrder (WellOrderingRel (α := ι))
  mem_lat_of_exact (fun _ _ => Jets.commute_fine_fine ..) (fun t => y.exact L u (h.bulk t)) m e

theorem middle (h : IsGood p j ρ) {x : ι → L.Fun} (m : ∀ a, x a ∈ L.lat (j * u.cocycle d) (ρ * u.weight d))
    (e : ∀ a b, L.fineMul u (f a) (x b) = L.fineMul u (f b) (x a)) : ∃ s ∈ L.lat j ρ, ∀ a, L.fineMul u (f a) s = x a := by
  let _ := IsWellOrder.linearOrder (WellOrderingRel (α := ι))
  simpa using (y.exact L u h).one (by simpa) e

theorem onto (h : IsGood p j ρ) {n : ℕ} (l : Fintype.card ι ≤ n + 1) (m : s ∈ L.lat (j * u.cocycle d ^ (n + 1)) (ρ * u.weight d ^ (n + 1))) :
    ∃ x : ι → L.Fun, (∀ a, x a ∈ L.lat (j * u.cocycle d ^ n) (ρ * u.weight d ^ n)) ∧ ∑ a, L.fineMul u (f a) (x a) = s := by
  let _ := IsWellOrder.linearOrder (WellOrderingRel (α := ι))
  obtain ⟨k, e⟩ := Nat.exists_eq_add_of_le' l
  have := y.exact L u (h.mul ((u.isFair_character d).pow k))
  simp only [mul_assoc, ← pow_add] at this
  refine (this.top (x := s) (by rwa [Finset.card_univ, ← e])).imp fun x h => ⟨fun a => ?_, h.2⟩
  have := Finset.card_erase_add_one (Finset.mem_univ a)
  rw [Finset.card_univ] at this
  exact (by omega : k + (Finset.univ.erase a).card = n) ▸ h.1 a

end IsSystem
end SteinbergRankThree.Bundles
