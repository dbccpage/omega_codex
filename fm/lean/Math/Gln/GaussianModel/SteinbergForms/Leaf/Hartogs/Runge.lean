import Gln.GaussianModel.SteinbergForms.Leaf.Hartogs.Main

noncomputable section
namespace SteinbergForms.Leaf.Runge
open Filter Finset Matrix
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Roots (log fn)
open scoped NNReal Topology
variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {Y U : Set (Pt n)}

def minor (y : Pt n) (p : Fin n × Fin n × Fin n) : Fin n → Cl := Pi.single p.2.1 (y.log p.1 p.2.2) - Pi.single p.2.2 (y.log p.1 p.2.1)

def periodDistance (l : Fin 2 → Fin n → ℚ_[ℓ]) (y : Pt n) : Pt n → ℝ≥0 :=
  (univ.sup fun p z => ‖minor y p ⬝ᵥ z.period‖₊ / z.wall 0 (l 0)) ⊔ univ.sup fun i z => z.base.leg (y.mat i ⬝ᵥ z.kernel) / z.wall 1 (l 1)

variable {l : Fin 2 → Fin n → ℚ_[ℓ]} (s : Steady U) (p : ∀ k, ∀ z ∈ U, 0 < z.wall k (l k)) (b : Bounded Y)

theorem isPeriod_rungeFunction (p : ∀ k, Above U (·.wall k (l k))) (y) : IsPeriod U (periodDistance l y) :=
  .sup (sup_induction (.const 0) (fun _ h _ => h.sup) fun _ _ => .first _ (p 0)) (sup_induction (.const 0) (fun _ h _ => h.sup) fun _ _ => .second _ (p 1))

include p in
theorem loweredWeight_le {y z c} (m : z ∈ U) : periodDistance l y z ≤ c ↔ (∀ i j k, ‖z.period j * log (y.entry i k) - z.period k * log (y.entry i j)‖₊ ≤ c * z.wall 0 (l 0)) ∧
    ∀ i, z.base.leg (y.mat i ⬝ᵥ z.kernel) ≤ c * z.wall 1 (l 1) := by
  simp [periodDistance, div_le_iff₀ (p _ z m), minor, Shtuka.log, mul_comm]

include s p b in
theorem exists_rungeFunction_le : ∃ C, ∀ y ∈ Y, ∀ z ∈ U, ∀ c, (∀ k, C ≤ c * z.wall k (l k)) → periodDistance l y z ≤ c := by
  obtain ⟨⟨r, o, _, -, B⟩, a, q, d, S⟩ := And.intro b s.size
  obtain ⟨C, -, H⟩ := Roots.exists_height_le Cl o
  obtain ⟨c, L⟩ := NormedField.exists_lt_nnnorm ℚ_[ℓ] (C / (Roots.unity : Roots Cl).height)
  rw [div_lt_iff₀ Roots.height_unity_pos, ← Roots.height_smul] at L
  generalize c • (Roots.unity : Roots Cl) = x at L
  refine ⟨max C (max (gauss a (fn x)) (gauss d (fn x))), fun y i z m c h => ?_⟩
  replace H (j k) := H _ ((y.norm_entry_le j k).trans (B y i).1)
  refine (loweredWeight_le p m).2 ⟨fun _ _ _ => ?_, fun i => Valuation.map_sum_le _ fun j _ => ?_⟩
  · apply nn_sub_le <;> grw [nnnorm_mul, z.nnnorm_period_le, Roots.nnnorm_log_le, H, ← h] <;> simp
  grw [map_mul, (z.isDual_kernel (s.log_ne m)).le, Roots.leg_le_gauss _ (Roots.ne_of_log (s.log_ne m)), Shtuka.mat_apply,
    (Roots.gauss_fn_le_iff (q.trans_le (S z m).1)).2 (Roots.height_le_iff.1 ((H i j).trans L.le)), Curve.maximum q (S z m).1 (S z m).2, ← h, mul_one]
  exact le_sup_right

include b in
theorem tame {𝒰 : Ultrafilter ℕ} {z : ℕ → Pt n} (m : ∀ i, z i ∈ Y) : (¬Null 𝒰 fun i => ‖log (z i).base‖₊) ∧ Tame 𝒰 fun i => (z i).base := by
  obtain ⟨r, o, c, p, B⟩ := b
  obtain ⟨C, -, H⟩ := Roots.exists_height_le Cl o
  have o : ¬Null 𝒰 fun i => ‖log (z i).base‖₊ := not_null.2 ⟨⟨c, p.le⟩, p, .of_forall fun s => (B _ (m s)).2⟩
  exact ⟨o, ⟨_, fun s => Shtuka.height_base_le fun i j => H _ (((z s).norm_entry_le i j).trans (B _ (m s)).1)⟩, fun h => o (Null.mono h fun _ => Roots.nnnorm_log_le _)⟩

include b in
theorem rungeFunction_le_of_norm_sub_le (p : ∀ k, Above U (·.wall k (l k))) (sub : Y ⊆ U) {c} (o : 0 < c) : ∃ r > 0, ∀ y : Pt n, ∀ z ∈ Y, ‖z.entry - y.entry‖ ≤ r → periodDistance l y z ≤ c := by
  by_contra! H
  obtain ⟨δ, -, q, T⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose y z m d H using fun s => H _ (q s)
  obtain ⟨𝒰, u⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have S (i j) : Null 𝒰 fun s => ((z s).entry i j - (y s).entry i j).height := null_iff.2 fun ε e => by
    obtain ⟨r, p, l⟩ := Roots.exists_le_norm Cl e
    filter_upwards [u (T.eventually_lt_const p)] with s h
    exact lt_of_not_ge fun k => LT.lt.not_ge h ((l _ k).trans ((pi_norm_le_iff_of_nonempty _).1 ((pi_norm_le_iff_of_nonempty _).1 (d s) i) j))
  choose a A L using id p
  obtain ⟨s, h⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => (null_iff.1 (S i j) _ (mul_pos o (A 0))).and <|
    null_iff.1 ((tame b m).2.leg_null (x := fun s => Roots.up ((z s).entry i j - (y s).entry i j)) ((S i j).mono fun _ => Roots.height_up.le)) _ (mul_pos o (A 1))).exists
  replace L (k) := mul_le_mul_right (L k _ (sub (m s))) c
  refine (H s).not_ge ((loweredWeight_le (fun k _ => (p k).pos) (sub (m s))).2 ⟨fun i j k => ?_, fun i => ?_⟩)
  · have this (j k) : ‖(z s).period j * log ((z s).entry i k - (y s).entry i k)‖₊ ≤ c * (z s).wall 0 (l 0) := by
      grw [nnnorm_mul, Shtuka.nnnorm_period_le, Roots.nnnorm_log_le, (h i k).1, L, one_mul]
    obtain ⟨α, e⟩ := (z s).period_spec.2.2
    simp only [Shtuka.log] at e
    convert nn_sub_le (this k j) (this j k) using 2; simp only [map_sub, e]; ring
  have D := Shtuka.isDual_kernel (b.log_ne (m s))
  simpa [sub_mul, dotProduct, Shtuka.mat] using Valuation.map_sub_le _ ((D.kills i).trans_le zero_le) <| Valuation.map_sum_le _ (s := univ) fun j _ =>
    (Valuation.map_mul ..).trans_le (mul_le_of_le_of_le_one ((h i j).2.le.trans (L 1)) (D.le j))

include p b in
theorem near_orbit {r : ℝ≥0} (o : 0 < r) : ∃ c > 0, ∀ y ∈ Y, ∀ z ∈ Y, z ∈ U → periodDistance l y z ≤ c → ∀ i, ∃ v, ‖z.entry i - y.site v‖₊ < r := by
  by_contra! H
  obtain ⟨δ, -, q, T⟩ := exists_seq_strictAnti_tendsto (0 : ℝ≥0)
  choose y x z m u d I H using fun s => H _ (q s)
  obtain ⟨𝒰, F⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have N (k) : Null 𝒰 fun i => δ i * (z i).wall k (l k) := 
    Null.mul (T.mono_left F) (((vertical_wall k (l k) 0).exists_le b).imp fun _ h => .of_forall fun i => le_sup_right.trans (h.2 _ (m i)))
  replace d (i) := (loweredWeight_le p (u i)).1 (d i)
  have ⟨_, R, _, _, B⟩ := b
  obtain ⟨C, -, R⟩ := Roots.exists_height_le Cl R
  replace R {z} (m : z ∈ Y) (i j) := R _ ((z.norm_entry_le i j).trans (B z m).1)
  choose a A using fun i => Shtuka.exists_small_site (fun s => R (m s)) (fun s => R (x s) i) (tame b m).1 ((N 0).mono fun s => by simpa only [pi_nnnorm_le_iff] using (d s).1 i)
    fun k => ((N 1).mul ((b.gens_factor 1 k).exists_le.imp fun _ h => .of_forall fun s => h.2 _ (m s))).mono fun s => by
      rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]
      exact (Shtuka.leg_column (b.log_ne (m s)) 1 k ((y s).mat i)).trans_le (mul_le_mul_left ((Roots.nnnorm_sharp _).trans_le ((d s).2 i)) _)
  have S (v j) : (fun s => (y s).site v j - (z s).site (v ᵥ* of a) j) ∈ small 𝒰 Cl := by
    convert sum_mem (t := univ) fun i _ => Submodule.smul_mem _ (v i) (A i j) using 1; ext1 s; simp [vecMul_eq_sum, (y s).site_apply, smul_sub]; rfl
  have E (v) {r : ℝ≥0} (p : 0 < r) : ∀ᶠ s in 𝒰, ‖(y s).site v - (z s).site (v ᵥ* of a)‖₊ < r := by
    obtain ⟨c, q, l⟩ := Roots.exists_le_height Cl (r := r) p
    exact (eventually_all.2 fun j => null_iff.1 (S v j) c q).mono fun s h => (pi_nnnorm_lt_iff p).2 fun j => lt_of_not_ge fun k => (h j).not_ge (l _ k)
  have D : (of a).det ≠ 0 := fun e => by
    obtain ⟨⟨v, o, e⟩, R, L⟩ := And.intro (exists_vecMul_eq_zero_iff.2 e) (b.site_large (powNeg_lt_one_iff.2 one_pos))
    obtain ⟨c, l⟩ := NormedField.exists_lt_norm ℚ_[ℓ] (R / ‖v‖)
    obtain ⟨s, k⟩ := (E (c • v) (negPower_pos 1)).exists
    exact (L (c • v) (by rwa [norm_smul, ← div_lt_iff₀ (by simpa)]) _ (x s)).not_gt (by simpa [smul_vecMul, e] using k)
  obtain ⟨s, k⟩ := (eventually_all.2 fun i => E (Pi.single i 1 ᵥ* (of a)⁻¹) o).exists
  refine (k (I s)).not_ge ((H s (Pi.single (I s) 1 ᵥ* (of a)⁻¹)).trans_eq ?_)
  rw [vecMul_vecMul, nonsing_inv_mul _ D.isUnit, vecMul_one, ← nnnorm_neg, neg_sub]; congr 2; ext1; simp [Shtuka.site_apply, Pi.single_apply]

omit [NeZero n] in
variable (n) in
theorem exists_radius {r : ℝ≥0} (o : 0 < r) : ∃ a > 0, ∀ y : Pt n, ∃ q : ℚ, pw q ∈ Set.Icc a r ∧ ∀ v, ‖y.site v‖₊ ≠ pw q := by
  obtain ⟨k, l⟩ := exists_nat_negPower_le o
  refine ⟨pw ((2 * n + 4 + 2 * n) * ℓ ^ k), negPower_pos _, fun y => ?_⟩
  obtain ⟨j, a, g⟩ := Gap.exists_gap y
  refine ⟨(2 * n + 4 + 2 * j) * ℓ ^ k, ⟨by push_cast; grw [Nat.le_of_lt_succ a], le_trans (negPower_anti ?_) l⟩, fun v e => ?_⟩
  · exact_mod_cast (Nat.lt_pow_self ell_prime.one_lt).le.trans (Nat.le_mul_of_pos_left _ (by omega))
  have s : ‖y.site (((ℓ : ℚ_[ℓ]) ^ k)⁻¹ • v)‖₊ = pw (2 * n + 4 + 2 * j : ℚ) := (pow_left_inj₀ zero_le zero_le (pow_ne_zero k ell_ne)).1 <| by
    refine Eq.trans ?_ (e.trans (by simp [negPower_pow]))
    rw [Pi.nnnorm_def, Pi.nnnorm_def, apply_sup_eq_sup_comp_of_linearOrder _ (pow_left_mono (M := ℝ≥0) _) (by simp)]
    refine sup_congr rfl fun j _ => NNReal.eq ?_
    simpa [Roots.norm_smul] using Real.rpow_inv_natCast_pow (norm_nonneg (y.site v j)) (pow_ne_zero k ell_ne)
  have := g.trans (Gap.gap_le _ (((ℓ : ℚ_[ℓ]) ^ k)⁻¹ • v) y)
  rw [Gap.clamp, s, max_eq_right (negPower_anti (by simp)), min_eq_right (negPower_anti (Rat.cast_le.2 (half_le_self (by positivity))))] at this; norm_num at this

theorem vertical_apart (y : Pt n) (q : ℚ) : Vertical fun z : Pt n => max (pw q) ‖z.entry - y.entry‖₊ := by
  obtain ⟨k, l⟩ := exists_level (negPower_pos q)
  refine (Vertical.sup' (ι := Fin n × Fin n) univ_nonempty (w := fun p z => max (pw q) ‖z.entry p.1 p.2 - y.entry p.1 p.2‖₊) fun p _ => ?_).congr fun z _ =>
    eq_of_forall_ge_iff (by simp [pi_nnnorm_le_iff, forall_and])
  refine (Vertical.of_leading (fun Y _ => .of_analytic (pow_mem (sub_mem ((analytic Y).smul_mem (analytic_entry p.1 p.2 ((ℓ : ℚ_[ℓ])⁻¹ ^ k))
    (y.entry p.1 p.2 ((ℓ : ℚ_[ℓ])⁻¹ ^ k))⁻¹) (one_mem _)) (ℓ ^ k))) q).congr fun z _ => ?_
  rw [← Roots.nnnorm_up, ← Roots.max_level _ k l]; simp [div_eq_inv_mul]

include p b in
theorem exists_ball {r : ℝ≥0} (o : 0 < r) : ∃ a > 0, ∃ c > 0, ∀ y ∈ Y, ∃ q : ℚ, pw q ∈ Set.Icc a r ∧ ∀ z ∈ Y, z ∈ U → ‖z.entry - y.entry‖₊ = pw q → c ≤ periodDistance l y z := by
  obtain ⟨a, o, h⟩ := exists_radius n o
  obtain ⟨c, q, k⟩ := near_orbit p b o
  refine ⟨a, o, c, q, fun y x => (h y).imp fun q h => ⟨h.1, fun z m u e => le_of_not_ge fun d => ?_⟩⟩
  obtain ⟨i, -, f⟩ := exists_mem_eq_sup univ univ_nonempty (‖(z.entry - y.entry) ·‖₊)
  obtain ⟨v, l⟩ := k y x z m u d i
  rw [Pi.nnnorm_def, f] at e
  refine h.2 (v - Pi.single i 1) ((nn_eq_of_lt (lt_of_eq_of_lt ?_ (e ▸ l.trans_le h.1.1))).trans e)
  rw [map_sub, show y.site (Pi.single i 1) = y.entry i by ext1; simp [Shtuka.site_apply, Pi.single_apply]]; simp

include s in
theorem exists_wall_le (k a) : ∃ C, ∀ z ∈ U, z.wall k a ≤ C := (s.leg_le k (algebraMap _ _ ∘ a)).imp fun _ b z m =>
  ((z.wall_eq (s.log_ne m) k a).trans (Roots.nnnorm_sharp _)).trans_le <|
    Valuation.map_sum_le _ fun j _ => (Valuation.map_mul ..).trans_le (mul_le_of_le_of_le_one (b z m j) (z.leg_vector_le (s.log_ne m) k j))

end SteinbergForms.Leaf.Runge

namespace SteinbergForms.Leaf.Setting
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Finset
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open scoped NNReal Pointwise MatrixGroups Topology
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} [NeZero n] {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K n Γ G}

variable (L) in
theorem exists_wandering {B : Set (Pt n)} (b : Bounded B) : ∃ U ∈ 𝓝 (1 : G), ∀ (g : G) γ, ∀ h ∈ g • U ∩ L.window, ∀ z ∈ B,
    h ∈ L.toG γ • (g • U ∩ L.window) → z ∈ L.toSL γ • B → γ = 1 := by
  classical
  have := L.topGroup; have := L.t2
  obtain ⟨t, T⟩ := L.exists_moves b b
  obtain ⟨U, u, H⟩ := mem_prod_self_iff.1 <| nhds_prod_eq (x := (1 : G)) (y := (1 : G)) ▸ (t.erase 1).eventually_all.2 fun γ m =>
    L.isCompact_window.eventually_forall_of_forall_eventually (P := fun (u : G × G) h => L.toG γ * h ≠ h * u.1⁻¹ * u.2) fun h _ =>
      (isOpen_ne_fun (by fun_prop) (by fun_prop)).mem_nhds (by simpa [map_eq_one_iff _ L.injective] using ne_of_mem_erase m)
  refine ⟨U, u, ?_⟩; rintro g γ _ ⟨⟨v, V, rfl⟩, w⟩ z m ⟨_, ⟨⟨u, U, rfl⟩, x⟩, e⟩ k
  by_contra o; exact @H (u, v) ⟨U, V⟩ γ (mem_erase.2 ⟨o, T γ _ w z m ⟨_, x, e⟩ k⟩) _ (subset_closure x) (by simpa using e)

open Runge in
variable (L) in
theorem runge (three : 3 ≤ n) (l : Fin 2 → Fin n → ℚ_[ℓ]) {U Y : Set (Pt n)} (s : Steady U) (b : Bounded Y) {r : ℝ} (o : 0 < r) :
    ∃ C : ℝ≥0, ∃ O ∈ 𝓝 (1 : G), ∀ t ≥ (0 : ℝ), ∀ d > (0 : ℝ≥0), ∃ r' > (0 : ℝ),
      ∀ (A : Annulus) W c c' μ, 0 < c → c < c' → 0 < μ → (∀ k, (k, l k) ∈ W) → A.zone 0 W c ⊆ U →
      ∀ w, IsPeriod (A.zone 0 W c) w → Above (A.zone 0 W c) w → ∀ y ∈ Y, ∀ φ : L.Fun,
      φ.Analytic {z ∈ A.zone 0 W c | ‖z.entry - y.entry‖ ≤ r} → φ.IsBoundedByPow .univ {z ∈ A.zone 0 W c | ‖z.entry - y.entry‖ ≤ r} w →
      ∀ (g : G) Ω, Bounded Ω → Ω ⊆ A.zone μ W c' → ∀ θ : ℝ, ∀ ε > (0 : ℝ), ∀ η > 0, ∃ (x : Bop K) (S : L.Fun), Shrinks x η ∧ S.IsSection Ω θ ∧
        S.IsBoundedByPow .univ Ω (fun z => w z * (C / (z.wall 0 (l 0) * z.wall 1 (l 1))) ^ ε) ∧
        (S - op x • φ).IsBoundedByPow (g • O) {z ∈ Ω | ‖z.entry - y.entry‖ ≤ r' ∧ ∀ k, d ≤ z.wall k (l k)} fun z => w z * pw (t * ε) := by
  classical
  have := L.topGroup; have := L.borel
  lift r to ℝ≥0 using o.le
  obtain ⟨B, aff, YB, ball⟩ : ∃ B, Affinoid B ∧ Y ⊆ B ∧ ∀ y ∈ Y, ∀ z ∈ U, ‖z.entry - y.entry‖₊ ≤ pw 1 → z ∈ B := by
    have ⟨⟨R, l, _, _, h⟩, _, _, c, p, k⟩ := And.intro b s.1
    obtain ⟨B, a, i⟩ := (b.union (V := {z ∈ U | ‖z.entry‖ ≤ max R (pw 1)}) ⟨_, max_lt l (powNeg_lt_one_iff.2 one_pos), c, p, fun z m => ⟨m.2, (k z m.1).2⟩⟩).exists_affinoid
    exact ⟨B, a, fun _ m => i (.inl m), fun y m z u d => i (.inr ⟨u, by
      simpa only [sub_add_cancel] using norm_add_le' (le_sup_of_le_right (NNReal.coe_le_coe.2 d)) (le_sup_of_le_left (h y m).1)⟩)⟩
  have s' : Steady {z ∈ U | ∀ k, 0 < z.wall k (l k)} :=
    ⟨let ⟨r, l, c, p, k⟩ := s.1; ⟨r, l, c, p, fun z m => k z m.1⟩, fun γ z m => ⟨s.2 γ z m.1, by simpa only [z.wall_sl_smul (s.log_ne m.1)] using m.2⟩⟩
  obtain ⟨C, le⟩ := exists_rungeFunction_le s' (fun k _ m => m.2 k) b
  obtain ⟨a, a0, e, e0, gap⟩ := exists_ball (U := {z | ∀ k, 0 < z.wall k (l k)}) (fun k _ m => m k) aff.1 (lt_min (a := 0) (b := r) o (negPower_pos 1))
  choose D up using fun k => exists_wall_le s k (l k)
  obtain ⟨O, u, wander⟩ := L.exists_wandering aff.1
  refine ⟨D 0 * D 1 + C / e * (D 0 + D 1), _, interior_mem_nhds.2 u, fun t t0 d d0 => ?_⟩
  obtain ⟨r', r0, small⟩ := rungeFunction_le_of_norm_sub_le (U := {z | ∀ k, d ≤ z.wall k (l k)}) (aff.1.subset Set.inter_subset_left) (fun k => ⟨d, d0, fun _ m => m k⟩)
    Set.inter_subset_right (mul_pos (negPower_pos t) e0)
  refine ⟨min r' a, lt_min r0 a0, fun A W c c' μ c0 cc μ0 sides sub w per ⟨f, f0, F⟩ y m φ an bd g Ω bΩ iΩ θ ε ε0 η η0 => ?_⟩
  obtain ⟨q, ⟨aq, qr⟩, gap⟩ := gap y (YB m)
  rw [le_min_iff] at qr
  have p (k) : Above (A.zone 0 W c) (·.wall k (l k)) := ⟨c, c0, fun _ m => m.2 _ (sides k)⟩
  have v := vertical_apart y (q + 1)
  let w' (z) := w z * max (pw t) (periodDistance l y z * e⁻¹) ^ ε
  obtain ⟨ψ, same, zero, cpt, near⟩ := Fun.LocallyNear.exists_cut (φ := φ) (w := w') (U := A.zone 0 W c) (V := B ∩ {z | ‖z.entry - y.entry‖₊ ≤ pw q})
    (V' := {z | pw q ≤ ‖z.entry - y.entry‖₊}) (an.subset fun z m => by exact ⟨m.1, m.2.2.trans qr.1⟩).near.locally (aff.1.subset Set.inter_subset_left)
    (.inter (fun V a => ⟨{V ∩ B}, by simp, by simpa using a.inter aff⟩) (by simpa using v.special (.pw q))) (by simpa [zero_lt_one.not_ge] using (Vertical.pw q).special v)
    (fun z i => (le_total ‖z.entry - y.entry‖₊ (pw q)).imp_left fun l => ⟨ball y m z (sub i) (l.trans qr.2), l⟩) <| bd.mono le_top (fun z m => ⟨m.1.1, m.1.2.2.trans qr.1⟩) fun z m =>
      le_mul_of_one_le_right' (NNReal.one_le_rpow (le_sup_of_le_right ((one_le_div₀ e0).2 (gap z m.1.2.1 (fun k => (p k).pos m.1.1) (le_antisymm m.1.2.2 m.2)))) ε0.le)
  have Z : MeasurableSet (g • interior O ∩ L.window) := ((isOpen_interior.smul g).inter L.isOpen_window).measurableSet
  obtain ⟨x, S, X, sec, H⟩ := hartogs three c0 cc μ0 (fun k => ⟨_, sides k⟩) (w := w') (per.mul (((IsPeriod.const _).sup ((isPeriod_rungeFunction p y).mul (.const _))).rpow ε0))
    ⟨f * pw t ^ ε, mul_pos f0 (NNReal.rpow_pos (negPower_pos _)), fun z m => mul_le_mul' (F z m) (by gcongr; simp)⟩ (cpt.imp fun _ h => ⟨h.1, h.2.only Z⟩) (near.only Z) bΩ iΩ θ η0
  obtain ⟨T, H, one⟩ := (H.and (eventually_ge_atTop {1})).exists
  simp only [map_smul, ← smul_sum] at H
  replace iΩ := iΩ.trans (A.zone_mono μ0.le cc.le)
  have st := A.steady W c
  have big (z) (m : z ∈ Ω) : max 1 (periodDistance l y z * e⁻¹) ≤ (D 0 * D 1 + C / e * (D 0 + D 1)) / (z.wall 0 (l 0) * z.wall 1 (l 1)) := by
    have u := sub (iΩ m); have P (k) := (p k).pos (iΩ m); have := P 0; have := P 1
    refine max_le ((one_le_div₀ (by positivity)).2 (le_add_right (mul_le_mul' (up 0 z u) (up 1 z u)))) ((mul_inv_le_iff₀ e0).2 (le y ‹_› z ⟨u, P⟩ _ ?_))
    rw [Fin.forall_fin_two]; constructor
    · grw [← le_add_self (a := C / e * _), ← le_add_self (a := D 1), ← up 1 z u]; apply le_of_eq; field_simp
    · grw [← le_add_self (a := C / e * _), ← le_self_add (a := D 0), ← up 0 z u]; apply le_of_eq; field_simp
  refine ⟨x, S, X, sec, ?_, (H.mono le_top (fun _ => And.left) fun z k => ?_).tri ?_⟩
  · have : ψ.IsBoundedByPow .univ (A.zone 0 W c) w := ((sub_add_cancel ψ φ ▸ (same.of_zero (V := A.zone 0 W c ∩ _) le_rfl Set.inter_subset_right).add
      (bd.subset fun z m => by exact ⟨m.1, m.2.2.trans qr.1⟩)).union (zero.of_zero le_rfl le_rfl)).subset fun _ m => (em _).imp_left (.intro m)
    refine sub_add_cancel S _ ▸ (H.mono le_top le_rfl fun z m => by grw [← big z m, ← negPower_le_one.2 t0]).add (.integral (.sum fun γ _ => ((this.only Z).act γ).mono (by simp)
      (fun z m => Set.mem_smul_set_iff_inv_smul_mem.2 (st.2 _ z (iΩ m))) fun z m => ?_) X.1)
    rw [(per.approximable st).inv _ (iΩ m) (st.2 _ z (iΩ m))]; exact le_mul_of_one_le_right' (NNReal.one_le_rpow (le_sup_left.trans (big z m)) ε0.le)
  · obtain ⟨i, j⟩ := le_min_iff.1 k.2.1
    simp only [w', max_eq_left ((mul_inv_le_iff₀ e0).2 (small y z ⟨ball y m z (sub (iΩ k.1)) (le_trans (b := a) j (aq.trans qr.2)), k.2.2⟩ i)), negPower_rpow, le_rfl]
  rw [← smul_sub, ← sum_erase_add _ _ (one (mem_singleton_self 1)), add_sub_assoc, act_one]
  refine .integral (.of_zero (Y := B ∩ {z | ‖z.entry - y.entry‖₊ ≤ pw q}) (.add (.sum fun γ i => ?_) ?_) le_rfl fun z k =>
    have := le_trans (a := ‖z.entry - y.entry‖₊) (le_min_iff.1 k.2.1).2 aq; ⟨ball y m z (sub (iΩ k.1)) (this.trans qr.2), this⟩) X.1
  · by_cases! h : ∃ z ∈ B, z ∈ L.toSL γ • B
    · obtain ⟨z, u, v⟩ := h
      have j : g • interior O ∩ L.window ⊆ g • O ∩ L.window := by gcongr; exact interior_subset
      rw [← Module.End.mul_apply, act_only γ Z]
      exact (Fun.le_only (Z.const_smul _)).2 (Fun.IsBoundedByPow.empty_left.mono (v := 0)
        (fun h k => ne_of_mem_erase i (wander g γ h (j ⟨k.1.1, k.2⟩) z u (Set.smul_set_mono j k.1.2) v)) le_rfl (by simp))
    exact Fun.IsBoundedByPow.of_zero ((zero.only Z).act γ) (by simp) fun z i => Set.smul_set_compl.ge fun j => h z i.1 (Set.smul_set_mono Set.inter_subset_left j)
  refine .tri (((Fun.le_only (Z := .univ) (w := 0) Z).1 ?_).mono (by simp) le_rfl (by simp)) (same.of_zero le_top le_rfl)
  rw [map_sub, Module.End.one_apply, ← Module.End.mul_apply, ← only_inter Z Z]; simpa using .zero

end SteinbergForms.Leaf.Setting
