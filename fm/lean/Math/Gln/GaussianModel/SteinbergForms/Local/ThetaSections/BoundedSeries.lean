import Gln.GaussianModel.SteinbergForms.Local.UniversalCoverEstimates
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.FormalMaps

noncomputable section
namespace SteinbergForms.Local.LocalThetaSections
open MvPowerSeries Abelian Filter Topology IsUltrametricDist
open SteinbergRankThree.Datum (ℓ)
open Fintype (card)

section
variable {ι κ K : Type} [CommRing K] {S T : Subring K} {F : MvPowerSeries ι K}

variable (ι S) in
def within : Subring (MvPowerSeries ι K) where
  carrier := {f | ∀ d, coeff d f ∈ S}
  mul_mem' a b d := by classical rw [coeff_mul]; exact sum_mem fun p _ => mul_mem (a _) (b _)
  one_mem' d := by classical rw [coeff_one]; split_ifs <;> simp
  add_mem' a b d := add_mem (a d) (b d)
  zero_mem' _ := zero_mem _
  neg_mem' a d := neg_mem (a d)

theorem mem_within : F ∈ within ι S ↔ ∀ d, coeff d F ∈ S := .rfl
theorem within_mono (l : S ≤ T) : within ι S ≤ within ι T := fun _ h d => l (h d)
theorem C_within {c} (h : c ∈ S) : C c ∈ within ι S := fun d => by classical rw [coeff_C]; split_ifs <;> simp [h]
theorem X_within (j : ι) : X j ∈ within ι S := fun d => by classical rw [coeff_X]; split_ifs <;> simp
theorem smul_within {c} (h : c ∈ S) (m : F ∈ within ι S) : c • F ∈ within ι S := fun d => mul_mem h (m d)
theorem pull_within [Finite ι] {ψ : Germ κ ι K} (h : ∀ j, ψ j ∈ within κ S) (m : F ∈ within ι S) : ψ.pull F ∈ within κ S := fun e => by
  rw [Germ.coeff_pull]; exact sum_mem fun d _ => mul_mem (m d) ((prod_mem fun i _ => pow_mem (h i) _ : ψ.mono d ∈ within κ S) e)
theorem ofMatrix_within [Fintype κ] {B : Matrix ι κ K} (h : ∀ i j, B i j ∈ S) (i) : Germ.ofMatrix B i ∈ within κ S :=
  sum_mem fun j _ => smul_within (h i j) (X_within j)

theorem mean_pow {K : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] {m : ℕ} (p : m ≠ 0) {w : ι → K} (h : ∀ j, w j ^ m = 1) [Decidable (∀ j, w j = 1)] :
    ((m : K) ^ card ι)⁻¹ * ∑ u : ι → Fin m, ∏ j, w j ^ (u j).1 = if ∀ j, w j = 1 then 1 else 0 := by
  rw [← Fintype.prod_sum fun j (u : Fin m) => w j ^ u.1]
  split_ifs with e
  · simp [e, p]
  · obtain ⟨j, e⟩ := not_forall.1 e
    rw [Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
    simp [Fin.sum_univ_eq_sum_range (w j ^ ·), geom_sum_eq e, h]
end

variable [SteinbergRankThree.Datum] {ι κ α : Type} {F G : MvPowerSeries ι ℂ_[ℓ]} {B ε : ℝ}

instance instNonarchimedeanRingPadicComplexℓ : NonarchimedeanRing ℂ_[ℓ] := ⟨NonarchimedeanAddGroup.is_nonarchimedean⟩

def unitBallSubring₈ : Subring ℂ_[ℓ] where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' a b := (norm_mul_le_of_le a b).trans (one_mul _).le
  one_mem' := norm_one.le
  add_mem' a b := (norm_add_le_max ..).trans (max_le a b)
  zero_mem' := by simp
  neg_mem' := by simp
@[simp] theorem mem_unitBallSubring {x : ℂ_[ℓ]} : x ∈ unitBallSubring₈ ↔ ‖x‖ ≤ 1 := .rfl

variable (ι) in
abbrev integral := within ι unitBallSubring₈

theorem near_trans {a b c : ℂ_[ℓ]} (h : ‖a - b‖ ≤ ε) (k : ‖b - c‖ ≤ ε) : ‖a - c‖ ≤ ε := by simpa using (norm_add_le_max ..).trans (max_le h k)
theorem le_of_near {a b : ℂ_[ℓ]} (h : ‖a - b‖ ≤ ε) (k : ‖b‖ ≤ ε) : ‖a‖ ≤ ε := by simpa using (norm_add_le_max ..).trans (max_le h k)

variable (ι) in
def bounded : Subalgebra ℂ_[ℓ] (MvPowerSeries ι ℂ_[ℓ]) where
  carrier := {F | ∃ B, ∀ d, ‖coeff d F‖ ≤ B}
  mul_mem' := fun ⟨B, a⟩ ⟨C, b⟩ => ⟨B * C, fun d => by
    classical
    rw [coeff_mul]; exact sum_le ((norm_nonneg _).trans (norm_mul_le_of_le (a 0) (b 0))) fun _ _ => norm_mul_le_of_le (a _) (b _)⟩
  add_mem' := fun ⟨B, a⟩ ⟨C, b⟩ => ⟨B + C, fun d => norm_add_le_of_le (a d) (b d)⟩
  algebraMap_mem' c := ⟨‖c‖, fun d => by classical change ‖coeff d (C c)‖ ≤ _; rw [coeff_C]; split_ifs <;> simp⟩

theorem bdd (h : F ∈ integral ι) : F ∈ bounded ι := ⟨1, h⟩
theorem coe_bounded (p : MvPolynomial ι ℂ_[ℓ]) : (p : MvPowerSeries ι ℂ_[ℓ]) ∈ bounded ι := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.coe_C]; exact (bounded ι).algebraMap_mem c
  | add p q a b => simpa using add_mem a b
  | mul_X p i a => simpa using mul_mem a (bdd (X_within i))

variable [Fintype ι] [Fintype κ] {t : ι → ℂ_[ℓ]}

def ev (F : MvPowerSeries ι ℂ_[ℓ]) (t : ι → ℂ_[ℓ]) : ℂ_[ℓ] := ∑' d : ι →₀ ℕ, coeff d F * ∏ j, t j ^ d j

theorem norm_mono_le (t : ι → ℂ_[ℓ]) (d : ι →₀ ℕ) : ‖∏ j, t j ^ d j‖ ≤ ‖t‖ ^ d.degree := by
  rw [norm_prod, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  gcongr with j; rw [norm_pow]; gcongr; exact norm_le_pi_norm t j

theorem tendsto_degree : Tendsto (fun d : ι →₀ ℕ => d.degree) cofinite atTop :=
  tendsto_atTop.2 fun N => (Finsupp.finite_of_degree_le N).eventually_cofinite_notMem.mono fun _ h => le_of_not_ge h

theorem hasSum_ev (h : F ∈ bounded ι) (l : ‖t‖ < 1) : HasSum (fun d : ι →₀ ℕ => coeff d F * ∏ j, t j ^ d j) (ev F t) := by
  obtain ⟨B, h⟩ := h
  refine (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (fun d => norm_mul_le_of_le (h d) (norm_mono_le t d)) ?_)).hasSum
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg t) l).comp (tendsto_degree (ι := ι))).const_mul B

theorem ev_le (h : ∀ d, ‖coeff d F‖ * ‖∏ j, t j ^ d j‖ ≤ B) : ‖ev F t‖ ≤ B := norm_tsum_le_of_forall_le fun d => (norm_mul ..).trans_le (h d)

theorem ev_le_of_coeff (l : ‖t‖ ≤ 1) (h : ∀ d, ‖coeff d F‖ ≤ B) : ‖ev F t‖ ≤ B :=
  ev_le fun d => (mul_le_of_le_one_right (norm_nonneg _) ((norm_mono_le t d).trans (pow_le_one₀ (norm_nonneg _) l))).trans (h d)

theorem ev_le_of_low (h : F ∈ integral ι) (l : ‖t‖ ≤ 1) {N} (p : ‖t‖ ^ N ≤ ε) (low : ∀ d : ι →₀ ℕ, d.degree < N → ‖coeff d F‖ ≤ ε) : ‖ev F t‖ ≤ ε := ev_le fun d => by
  grw [norm_mono_le]
  obtain u | u := lt_or_ge d.degree N
  · exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) l)).trans (low d u)
  · exact (mul_le_of_le_one_left (by positivity) (h d)).trans ((pow_le_pow_of_le_one (norm_nonneg _) l u).trans p)

theorem ev_deep (h : F ∈ integral ι) (l : ‖t‖ ≤ 1) {N} (m : F ∈ deep ι _ N) : ‖ev F t‖ ≤ ‖t‖ ^ N :=
  ev_le_of_low h l le_rfl fun d u => by rw [mem_deep.1 m d u, norm_zero]; positivity

@[simp] theorem ev_coe (p : MvPolynomial ι ℂ_[ℓ]) (t) : ev p t = p.eval t := by
  rw [ev, tsum_eq_sum (s := p.support) (by simp +contextual), MvPolynomial.eval_eq']; rfl
@[simp] theorem ev_C (c) (t : ι → ℂ_[ℓ]) : ev (C c) t = c := by simpa using ev_coe (.C c) t
@[simp] theorem ev_X (j) (t : ι → ℂ_[ℓ]) : ev (X j) t = t j := by simpa using ev_coe (.X j) t
@[simp] theorem ev_zero : ev 0 t = 0 := by simp [ev]
@[simp] theorem ev_one : ev 1 t = 1 := by simpa using ev_C 1 t
@[simp] theorem ev_smul (c : ℂ_[ℓ]) (F) (t : ι → ℂ_[ℓ]) : ev (c • F) t = c * ev F t := by simp [ev, mul_assoc, tsum_mul_left]
@[simp] theorem ev_at_zero (F : MvPowerSeries ι ℂ_[ℓ]) : ev F 0 = constantCoeff F := by
  rw [ev, tsum_eq_single 0 fun d z => ?_]; · simp
  obtain ⟨j, z⟩ := Finsupp.ne_iff.1 z
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow z), mul_zero]

theorem ev_add (a : F ∈ bounded ι) (b : G ∈ bounded ι) (l : ‖t‖ < 1) : ev (F + G) t = ev F t + ev G t :=
  HasSum.tsum_eq (by simpa [add_mul] using (hasSum_ev a l).add (hasSum_ev b l))
theorem ev_sub (a : F ∈ bounded ι) (b : G ∈ bounded ι) (l : ‖t‖ < 1) : ev (F - G) t = ev F t - ev G t :=
  HasSum.tsum_eq (by simpa [sub_mul] using (hasSum_ev a l).sub (hasSum_ev b l))
theorem ev_sum {s : Finset α} {F : α → MvPowerSeries ι ℂ_[ℓ]} (a : ∀ i, F i ∈ bounded ι) (l : ‖t‖ < 1) : ev (∑ i ∈ s, F i) t = ∑ i ∈ s, ev (F i) t :=
  HasSum.tsum_eq (by simpa [Finset.sum_mul] using hasSum_sum fun i _ => hasSum_ev (a i) l)
theorem ev_mul (a : F ∈ bounded ι) (b : G ∈ bounded ι) (l : ‖t‖ < 1) : ev (F * G) t = ev F t * ev G t := by
  classical
  have a := hasSum_ev a l; have b := hasSum_ev b l
  refine .trans (tsum_congr fun d => ?_) (a.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal b.summable (a.mul_of_nonarchimedean b).summable).symm
  rw [coeff_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun p m => ?_
  simp only [← Finset.HasAntidiagonal.mem_antidiagonal.1 m, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]; ring

theorem exists_trunc (h : F ∈ integral ι) (N) : ∃ p : MvPolynomial ι ℂ_[ℓ], ↑p ∈ integral ι ∧ F - p ∈ deep ι _ N := by
  refine ⟨truncTotal N F, fun d => ?_, mem_deep.2 fun d l => by simp [coeff_truncTotal _ l]⟩
  rw [MvPolynomial.coeff_coe, coeff_truncTotal_eq_ite]; split; exacts [h d, zero_mem _]

theorem ev_germ_le {ψ : Germ ι κ ℂ_[ℓ]} (h : ∀ j, ψ j ∈ integral ι) (l : ‖t‖ < 1) : ‖fun j => ev (ψ j) t‖ ≤ ‖t‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by simpa using ev_deep (h j) l.le (mem_deep_one.2 (ψ.const j))

theorem ev_pull {ψ : Germ ι κ ℂ_[ℓ]} (h : ∀ j, ψ j ∈ integral ι) {F} (m : F ∈ integral κ) (l : ‖t‖ < 1) : ev (ψ.pull F) t = ev F fun j => ev (ψ j) t := by
  have k (p : MvPolynomial κ ℂ_[ℓ]) : ψ.pull p ∈ bounded ι ∧ ev (ψ.pull p) t = p.eval fun j => ev (ψ j) t := by
    induction p using MvPolynomial.induction_on with
    | C c => simpa using coe_bounded (.C c)
    | add p q a b => simp [ev_add a.1 b.1 l, a.2, b.2, add_mem a.1 b.1]
    | mul_X p i a => simp [ev_mul a.1 (bdd (h i)) l, a.2, mul_mem a.1 (bdd (h i))]
  have u := ev_germ_le h l
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg t) l) fun N => ?_))
  obtain ⟨p, a, b⟩ := exists_trunc m N
  have c := ev_deep (pull_within h (sub_mem m a)) l.le (ψ.pull_deep b)
  have d := (ev_deep (sub_mem m a) (u.trans l.le) b).trans (pow_le_pow_left₀ (norm_nonneg _) u N)
  rw [map_sub, ev_sub (bdd (pull_within h m)) (k p).1 l, (k p).2] at c
  rw [ev_sub (bdd m) (bdd a) (u.trans_lt l), ev_coe, norm_sub_rev] at d
  exact near_trans c d

theorem tendsto_ev {f : Filter α} [f.NeBot] {G : α → MvPowerSeries ι ℂ_[ℓ]} (m : ∀ a, G a ∈ integral ι) (h : ∀ d, Tendsto (fun a => coeff d (G a)) f (𝓝 (coeff d F))) :
    F ∈ integral ι ∧ ∀ t, ‖t‖ < 1 → Tendsto (fun a => ev (G a) t) f (𝓝 (ev F t)) := by
  have i : F ∈ integral ι := fun d => le_of_tendsto' (h d).norm (m · d)
  refine ⟨i, fun t l => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_⟩
  obtain ⟨N, u⟩ := exists_pow_lt_of_lt_one p l
  filter_upwards [(Finsupp.finite_of_degree_le N).eventually_all.2 fun d _ => Metric.tendsto_nhds.1 (h d) ε p] with a h
  rw [mem_closedBall_iff_norm, ← ev_sub (bdd (m a)) (bdd i) l]
  exact ev_le_of_low (sub_mem (m a) i) l.le u.le fun d l => by simpa [dist_eq_norm] using (h d l.le).le

theorem term_le (m : F ∈ bounded ι) (l : ‖t‖ < 1) (h : ∀ z : ι → ℂ_[ℓ], (∀ j, ‖z j‖ = ‖t j‖) → ‖ev F z‖ ≤ B) (d) : ‖coeff d F * ∏ j, t j ^ d j‖ ≤ B := by
  classical
  refine le_of_forall_gt_imp_ge_of_dense fun ε u => ?_
  have p : 0 < ε := ((norm_nonneg _).trans (h t fun _ => rfl)).trans_lt u
  obtain ⟨N, b⟩ := ((eventually_cofinite.1 ((hasSum_ev m l).summable.tendsto_cofinite_zero.norm.eventually_le_const (by simpa using p))).insert d).bddAbove
  let M := ℓ * N.degree + 1
  have lt {e} (k : e ≤ N) (j) : e j < M := Nat.lt_succ_of_le ((k j).trans ((N.le_degree j).trans (Nat.le_mul_of_pos_left _ (Fact.out : ℓ.Prime).pos)))
  have one : ‖(M : ℂ_[ℓ])‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[ℓ] _), norm_algebraMap', Padic.norm_natCast_eq_one_iff]; simp [M]
  have : NeZero (M : ℂ_[ℓ]) := ⟨Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)⟩
  obtain ⟨ζ, r⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[ℓ] M
  have z : ‖ζ‖ = 1 := (r.isOfFinOrder (Nat.succ_ne_zero _)).norm_eq_one
  have z₀ : ζ ≠ 0 := r.ne_zero (Nat.succ_ne_zero _)
  have n (u : ι → Fin M) (j) : ‖ζ ^ (u j).1 * t j‖ = ‖t j‖ := by simp [z]
  have s := (hasSum_sum (s := .univ) fun (u : ι → Fin M) _ => (hasSum_ev m (t := fun j => ζ ^ (u j).1 * t j)
    ((pi_norm_lt_iff one_pos).2 fun j => (n u j).trans_lt ((norm_le_pi_norm t j).trans_lt l))).div_const (∏ j, (ζ ^ d j) ^ (u j).1)).mul_left ((M : ℂ_[ℓ]) ^ card ι)⁻¹
  replace s := s.congr_fun (g := fun e => (coeff e F * ∏ j, t j ^ e j) * if ∀ j, ζ ^ e j / ζ ^ d j = 1 then 1 else 0) fun e => by
    rw [← mean_pow (m := M) (Nat.succ_ne_zero _) fun j => by rw [div_pow, pow_right_comm, pow_right_comm ζ (d j), r.pow_eq_one]; simp, mul_left_comm, Finset.mul_sum]
    refine congrArg _ (Fintype.sum_congr _ _ fun u => ?_)
    simp only [div_pow, mul_pow, Finset.prod_div_distrib, Finset.prod_mul_distrib, pow_right_comm ζ (e _)]; ring
  refine le_of_near (((hasSum_ite_eq d _).sub s).tsum_eq ▸ norm_tsum_le_of_forall_le fun e => ?_) ?_
  swap
  · obtain rfl | k := eq_or_ne e d
    · simp [z₀, p.le]
    rw [ite_eq_right k]
    split_ifs with c
    · by_contra x
      exact k (Finsupp.ext fun j => r.pow_inj (lt (b (.inr (by simpa using x))) j) (lt (b (.inl rfl)) j) (eq_of_div_eq_one (c j)))
    · simp [p.le]
  · rw [norm_mul, norm_inv, norm_pow, one, one_pow, inv_one, one_mul]
    exact sum_le p.le fun v _ => by simpa [z] using (h _ (n v)).trans u.le

theorem coeff_le (m : F ∈ bounded ι) {r : ι → ℝ} (p : ∀ j, 0 < r j) (l : ∀ j, r j ≤ 1) (h : ∀ t : ι → ℂ_[ℓ], (∀ j, ‖t j‖ < r j) → ‖ev F t‖ ≤ B) (d) :
    ‖coeff d F‖ * ∏ j, r j ^ d j ≤ B := by
  have c : Continuous fun q : ℝ => ‖coeff d F‖ * ∏ j, (q * r j) ^ d j := by fun_prop
  have c := (c.tendsto 1).mono_left (nhdsWithin_le_nhds (s := .Iio 1))
  simp only [one_mul] at c
  refine le_of_tendsto c (mem_of_superset (Ioo_mem_nhdsLT one_pos) ?_)
  rintro q ⟨a, b⟩
  choose t u v using fun j => exists_norm_btwn ℂ_[ℓ] (mul_pos a (p j)) (mul_lt_of_lt_one_left (p j) b)
  refine le_trans ?_ (term_le m (t := t) ((pi_norm_lt_iff one_pos).2 fun j => (v j).trans_le (l j)) (fun z e => h z fun j => e j ▸ v j) d)
  simp only [norm_mul, norm_prod, norm_pow]
  have z (j : ι) := (mul_pos a (p j)).le
  gcongr with j; exacts [fun j _ => pow_nonneg (z j) _, z j, (u j).le]

theorem coeff_le_sup (m : F ∈ bounded ι) (h : ∀ t, ‖t‖ < 1 → ‖ev F t‖ ≤ B) (d) : ‖coeff d F‖ ≤ B := by
  simpa using coeff_le m (r := 1) (fun _ => one_pos) (fun _ => le_rfl) (fun t l => h t ((pi_norm_lt_iff one_pos).2 l)) d

theorem poly_coeff_le {p : MvPolynomial ι ℂ_[ℓ]} (h : ∀ t, ‖t‖ < 1 → ‖p.eval t‖ ≤ B) (d) : ‖p.coeff d‖ ≤ B := coeff_le_sup (coe_bounded p) (by simpa using h) d

theorem ext_ev (a : F ∈ bounded ι) (b : G ∈ bounded ι) (h : ∀ t, ‖t‖ < 1 → ev F t = ev G t) : F = G :=
  sub_eq_zero.1 (MvPowerSeries.ext fun d => norm_le_zero_iff.1 (coeff_le_sup (sub_mem a b) (fun t l => by simp [ev_sub a b l, h t l]) d))

end SteinbergForms.Local.LocalThetaSections
