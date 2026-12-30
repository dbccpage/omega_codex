import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.ComplementVolumeBound
import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.FrobeniusSheetReading
import Gln.Reciprocity.FontaineMazur.FineMarks.Trace.SeedComplexAction
import Gln.Reciprocity.FontaineMazur.Boxes.Digits.Levels

noncomputable section

open Function Filter Topology Real NumberField FontaineMazurTheory.Boxes FontaineMazurTheory.Registers FontaineMazurTheory.Monodromy FontaineMazurTheory.Character FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Fine

theorem IsCrudeSubgroupUpTo.mono {P : Points} {A B : Type} [AddCommGroup A] [Finite A] [AddCommGroup B] [Finite B] {e e' d : ℝ}
    {ι : A →+ B} {x : P.Point B} (h : IsCrudeSubgroupUpTo e d ι x) (le : e ≤ e') : IsCrudeSubgroupUpTo e' d ι x :=
  ⟨h.zero.trans le, h.self.trans le, h.neg.trans le, by linarith [h.large]⟩

theorem frequently_good (bad : Finset ℕ) : ∃ᶠ p : ℕ in atTop, p.Prime ∧ p ∉ bad :=
  (frequently_atTop.2 Nat.exists_infinite_primes).and_eventually (eventually_notMem bad)

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {bad : Finset ℕ} {Λ : DepthSpace} {G : Ground Λ} [Registers G]
  {V : Places Λ} {p : ℕ} {K : Type} [Group K] [CompactGroup K] {F : Frobenius V.primes K} {q : Filter ℕ}
  {B : Base} {W : FrobeniusSetting Gal(Ω/ℚ)} {T : Member B W} {w : InfinitePlace B.E} {Cov : Set (K → ℝ → RealFiltration G.Sub)}
  {proj : ∀ U : OpenNormalSubgroup Gal(Ω/ℚ), K →* Gal(Ω/ℚ) ⧸ U.toSubgroup} {ε : ℝ}

theorem Member.norm_normalised_le {φ} (h : W.IsFrob p φ) (i : ℕ) : ‖T.normalised w p i φ‖ ≤ T.bound := by
  have pos : 0 < √p := sqrt_pos.2 (mod_cast (W.prime_of_isFrob h).pos)
  have eq : √((p : ℝ) ^ i) = √p ^ i := by
    rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity), pow_right_comm, sq_sqrt p.cast_nonneg]
  rw [normalised, norm_div, norm_pow, Complex.norm_of_nonneg pos.le, div_le_iff₀ (by positivity), pow_mul, ← eq]
  exact (norm_le_pi_norm _ w).trans (T.trace_pow_spec h i).2

variable (bad V T w Cov proj) in
structure Probe (ε : ℝ) where
  (t n : ℕ)
  X : K → ℝ → Point G (T.Reg n × B.Digits t)
  l : ℝ → Point G (T.Reg t × B.Digits t)
  y : K → ℝ → RealFiltration G.Sub
  e : ℝ
  U : OpenNormalSubgroup Gal(Ω/ℚ)
  pos : 0 < ε
  le_one : ε ≤ 1
  le : t ≤ n
  large : ε⁻¹ ≤ t
  mem : y ∈ Cov
  near : ∀ κ u, dist (y κ u) (X κ u).filt ≤ 1
  e_eq : 9 * e = ε * (ε * t)
  reads : T.Reads (G := G) bad V w ⊤ e (X 1) l
  sound : ∀ u v, IsSound (P := G.points) e (T.bound + ε⁻¹) (t * (2 * log ‖B.radix w‖)) (seedMul B w t) (B.shift t n) (X 1 v) (l u)
  norm : 10 * ε⁻¹ * testNorm (T.Reg t) (B.Digits t) ≤ e
  inertia_le : inertiaOutside Ω bad ≤ U.toSubgroup
  le_kernel : U.toSubgroup ≤ T.kernel t

theorem Member.HasSheets.nonempty_sheetsAndForm (h : T.HasSheets bad V w Cov) (S : IsSteadyCoverFamily bad Cov F proj)
    (level : ∀ t, ∃ U, IsLevel bad U ∧ U ≤ T.kernel t) (pos : 0 < ε) (le_one : ε ≤ 1) :
    Nonempty (Probe bad V T w Cov ε) := by
  have := T.one_le_bound
  obtain ⟨δ, hδ, sound⟩ := exists_isSound B w T.M (C := T.bound + ε⁻¹) (ε := ε * ε / 9) (by positivity) (by positivity)
  have top : Tendsto (fun t : ℕ => (t : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have norm := ((Scale.bounded_of_le (S := .littleO atTop _ Nat.cast_nonneg top)
    (f := fun t => log (Nat.card (T.Reg t × B.Digits t × B.Digits t))) ((T.rank + 2) * B.unit) fun t => by
      grw [Nat.card_prod, Scale.log_natCast_mul_le, Nat.card_prod, Scale.log_natCast_mul_le, B.log_card_digits,
        B.log_card_level, Scale.littleO_size, AdicRep.rank]
      linarith).small_sqrt.const_mul (10 * ε⁻¹)) (ε * ε / 9) (by positivity)
  obtain ⟨t, ⟨n, le, x, l, reads, y, mem, near⟩, sound, norm, large⟩ :=
    ((h (min δ (ε * ε / 9)) (by positivity)).and_eventually (sound.and (norm.and (top.eventually_ge_atTop ε⁻¹)))).exists
  obtain ⟨𝒮, steady, all⟩ := S.steady
  have (k : K) (u : ℝ) : ∃ X : Point G (T.Reg n × B.Digits t), dist (y k u) X.filt ≤ 1 ∧ (k = 1 → X = x u) := by
    obtain rfl | ne := eq_or_ne k 1
    · exact ⟨x u, by linarith [near u], fun _ => rfl⟩
    · simpa [ne] using steady.exists_point (all y mem u) (x u) (ε := 1 / 5) (by simpa using near u) k⁻¹
  choose X near' one using this
  obtain rfl : X 1 = x := funext (one 1 · rfl)
  obtain ⟨U, hU, ker⟩ := level t
  have a := mul_le_mul_of_nonneg_right (min_le_left δ (ε * ε / 9)) t.cast_nonneg
  have b := mul_le_mul_of_nonneg_right (min_le_right δ (ε * ε / 9)) t.cast_nonneg
  exact ⟨t, n, X, l, y, ε * ε / 9 * t, ⟨⟨U, hU.isOpen⟩, hU.normal⟩, pos, le_one, le, large, mem, near', by ring,
    ⟨fun u => IsCrudeSubgroupUpTo.mono (reads.vector u) b, fun u => IsCrudeSubgroupUpTo.mono (reads.form u) b,
      fun hp good θ hθ => (reads.pole hp good θ hθ).mono fun _ h => ⟨h.1.trans b, h.2.trans b⟩,
      fun hp good i => (reads.agrees hp good i).mono fun _ h => h.mono fun _ h =>
        h.trans (mul_le_mul_of_nonneg_right b (by positivity))⟩,
    fun u v => sound n le G.points _ _ (IsCrudeSubgroupUpTo.mono (reads.vector v) a) (IsCrudeSubgroupUpTo.mono (reads.form u) a),
    norm, hU.inertia_le, ker⟩

namespace Probe

variable (R : Probe bad V T w Cov ε) (u : ℝ)

theorem t_pos : (0 : ℝ) < R.t := (inv_pos.2 R.pos).trans_le R.large

theorem e_pos : 0 < R.e := by linarith [R.e_eq, mul_pos R.pos (mul_pos R.pos R.t_pos)]

theorem e_le : 9 * R.e ≤ ε * R.t := R.e_eq.trans_le (mul_le_of_le_one_left (mul_pos R.pos R.t_pos).le R.le_one)

include R in
theorem one_le_inv : 1 ≤ ε⁻¹ := (one_le_inv₀ R.pos).2 R.le_one

theorem norm_le : 10 * testNorm (T.Reg R.t) (B.Digits R.t) ≤ R.e :=
  R.norm.trans' (mul_le_mul_of_nonneg_right (by linarith [R.one_le_inv]) (sqrt_nonneg _))

include R in
theorem le_bound {c : ℝ} (h : c ≤ T.bound ∨ c ≤ ε⁻¹) : c ≤ T.bound + ε⁻¹ := by
  rcases h with h | h <;> linarith [R.one_le_inv, T.one_le_bound]

include R in
theorem inv_bound_le : (T.bound + ε⁻¹)⁻¹ ≤ ε := inv_le_of_inv_le₀ R.pos (R.le_bound (.inr le_rfl))

variable (proj) in
def act (k : K) : T.Reg R.t →+ T.Reg R.t := (T.rep R.t (proj R.U k).out).toAddMonoidHom

theorem act_eq {k : K} {φ : Gal(Ω/ℚ)} (h : proj R.U k = φ) : R.act proj k = (T.rep R.t φ).toAddMonoidHom := by
  obtain ⟨g, eq⟩ := QuotientGroup.mk_out_eq_mul R.U.toSubgroup φ
  refine AddMonoidHom.ext fun a => ?_
  have : T.rep R.t g a = a := DFunLike.congr_fun (MonoidHom.mem_ker.1 (R.le_kernel g.2).2) a
  simp [act, h, eq, this]

theorem act_eq_id {k : K} (h : proj R.U k = 1) : R.act proj k = .id _ := by rw [R.act_eq (φ := 1) h, map_one]; rfl

theorem act_act (k κ : K) (a) : R.act proj k (R.act proj κ a) = R.act proj (k * κ) a := by
  rw [R.act_eq (k := k * κ) (φ := (proj R.U k).out * (proj R.U κ).out) (by simp), map_mul]; rfl

variable (proj) in
def error (k : K) (b : ℂ) : ℝ :=
  miss G.points.innerPairing ((B.shift R.t R.n).comp (R.act proj k)) (R.X k⁻¹ u) (R.l u) (seedMul B w R.t b)

theorem pole_le (hp : p.Prime) (good : p ∉ bad) {θ : ℝ} (hθ : 0 < θ) :
    vectorPole (G.pairingAt (θ • V.primes p)) (B.shift R.t R.n) (R.X 1 u) ≤ R.e ∧
      formPole (G.pairingAt (θ • V.primes p)) (R.l u) ≤ R.e := by
  have := eventually_top.1 (R.reads.pole hp good (θ / exp u) (by positivity)) u
  rwa [div_mul_cancel₀ _ (exp_ne_zero u)] at this

theorem generic_pole_le : vectorPole G.points.innerPairing (B.shift R.t R.n) (R.X 1 u) ≤ R.e ∧
    formPole G.points.innerPairing (R.l u) ≤ R.e := by
  obtain ⟨p, hp, good⟩ := (frequently_good bad).exists
  simp only [vectorPole, formPole, Points.innerPairing_pair]
  exact (R.pole_le u hp good one_pos).imp (Points.Pairing.inner_le_pair ..).trans (Points.Pairing.inner_le_pair ..).trans

theorem miss_one_le :
    miss G.points.innerPairing (B.shift R.t R.n) (R.X 1 u) (R.l u) (seedMul B w R.t (B.emb (T.trace 1) w)) ≤ R.e := by
  refine le_of_forall_pos_le_add fun η pos => ?_
  obtain ⟨p, ⟨hp, good⟩, lt⟩ := ((frequently_good bad).and_eventually (eventually_inf_principal.1
    ((tendsto_miss V.primes (exp_pos u) (B.shift R.t R.n) (R.X 1 u) (R.l u)
      (seedMul B w R.t (B.emb (T.trace 1) w))).eventually_lt_const pos))).exists
  obtain ⟨U, h, l⟩ := ((R.reads.agrees hp good 0).and (eventually_isLevel bad)).exists
  have h := eventually_top.1 h u
  have id : (B.shift R.t R.n).comp (T.rep R.t 1).toAddMonoidHom = B.shift R.t R.n := by rw [map_one]; rfl
  simp only [Member.normalised, pow_zero, zero_mul, div_one, Nat.cast_zero, add_zero, id] at h
  rw [(Averages.miss (exp_pos u) _ _ _ _).sum_eq (divides_spot V l hp good), V.primes.size_eq hp, mul_comm] at h
  linarith [le_of_mul_le_mul_right h (log_pos (mod_cast hp.one_lt)), lt hp]

theorem error_one_le : R.error proj u 1 (B.emb (T.trace 1) w) ≤ R.e := by
  rw [error, R.act_eq_id (map_one _), inv_one]; exact R.miss_one_le u

theorem usually (S : IsSteadyCoverFamily bad Cov F proj) (frob : W.IsFrob = IsGoodFrobenius bad) (h : ActsAlong bad Cov F proj q)
    {i : ℕ} (le : i ≤ ε⁻¹) : Usually bad F q (ε + ε) fun p k φ =>
      (∀ c, ‖c‖ ≤ ε⁻¹ → ε ≤ ‖T.normalised w p i φ - c‖ → R.t * (2 * log ‖B.radix w‖) - ε * R.t ≤ R.error proj u (k ^ i) c) ∧
      (q ≤ atTop → R.error proj u (k ^ i) (T.normalised w p i φ) ≤ ε * R.t) := by
  filter_upwards [h.above R.U R.inertia_le ε R.pos, eventually_atMost R.near u (S.continuous _ R.mem u) (h.congruent _ R.mem) i
    R.e_pos (mul_pos R.pos R.t_pos) (R.sound u)
    (R.norm.trans' (mul_le_mul_of_nonneg_right (by linarith [R.one_le_inv]) (sqrt_nonneg _))) R.e_eq.le] with p above most hp good
  filter_upwards [above hp good, R.reads.agrees hp good i, eventually_isLevel bad] with U above agrees l
  have div := divides_spot V l hp good
  have most := most hp (fun θ hθ => ⟨(R.pole_le _ hp good hθ).1, (R.pole_le _ hp good hθ).2⟩)
    (s := fun v : Spot U p => (T.rep R.t (spotFrob v ^ i)).toAddMonoidHom) (b := fun v => T.normalised w p i (spotFrob v)) div
    (fun v => (T.act R.t _).bijective)
    (fun v => R.le_bound (.inl (T.norm_normalised_le (frob ▸ isGoodFrobenius_spot l hp good v) i))) (eventually_top.1 agrees u)
  refine (above.and div most).mono le_rfl fun k v ⟨eq, far, near⟩ => ?_
  simp only [error, R.act_eq (proj := proj) (k := k ^ i) (φ := spotFrob v ^ i) (by rw [map_pow, eq]; rfl)]
  exact ⟨fun c hc le => far c (R.le_bound (.inr hc)) (R.inv_bound_le.trans le), near⟩

omit R u in
theorem exists_error_le (S : IsSteadyCoverFamily bad Cov F proj) : ∃ C ≥ (0 : ℝ), ∀ {ε} (R : Probe bad V T w Cov ε) u,
    ∀ x ∈ closure {x : K × ℂ | R.error proj u x.1 x.2 ≤ ε * R.t}, R.error proj u x.1 x.2 ≤ C * (ε * R.t) := by
  obtain ⟨C, hC⟩ := exists_dist_seedMul_le B w
  refine ⟨4 + |C|, by positivity, fun {ε} R u ⟨k, b⟩ mem => ?_⟩
  have same : ∀ᶠ κ in 𝓝 k, k⁻¹ * κ ∈ (proj R.U).ker :=
    ((S.isOpen _ R.inertia_le).preimage (continuous_const.mul continuous_id)).mem_nhds (by simp)
  have close := Metric.tendsto_nhds.1 (((S.continuous _ R.mem u).comp continuous_inv).tendsto k) 1 one_pos
  obtain ⟨⟨κ, c⟩, le, ⟨same, close⟩, seed⟩ :=
    ((mem_closure_iff_frequently.1 mem).and_eventually ((same.and close).prod_nhds (hC G.points R.t b))).exists
  simp only [Set.mem_setOf_eq, comp_apply] at le same close seed ⊢
  have d : dist (R.X κ⁻¹ u) (R.X k⁻¹ u) ≤ 3 := by
    grw [← Point.dist_filt, dist_triangle4 _ (R.y κ⁻¹ u) (R.y k⁻¹ u), R.near, close, dist_comm, R.near]; norm_num
  have eq : R.act proj κ = R.act proj k := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at same
    rw [act, act, same]
  rw [error, eq] at le
  have small : testNorm (T.Reg R.t) (B.Digits R.t) ≤ ε * R.t := by linarith [R.norm_le, R.e_le, R.e_pos]
  have := miss_le_add G.points.innerPairing ((B.shift R.t R.n).comp (R.act proj k)) (R.X k⁻¹ u) (R.X κ⁻¹ u) (R.l u)
    (seedMul B w R.t b) (seedMul B w R.t c)
  have n : 0 ≤ testNorm (T.Reg R.t) (B.Digits R.t) := sqrt_nonneg _
  grw [d, seed, le_abs_self C, small] at this
  rw [error]; linarith

theorem size_le_defect {δ : Λ} (pos : 0 < δ) {k : K} (trivial : proj R.U k = 1) {c : ℂ} (hc : ‖c‖ ≤ ε⁻¹)
    (hb : ‖B.emb (T.trace 1) w‖ ≤ ε⁻¹) (far : ε ≤ ‖B.emb (T.trace 1) w - c‖) (small : 3 * ε ≤ log ‖B.radix w‖)
    (reads : R.error proj u k⁻¹ c ≤ log ‖B.radix w‖ * R.t)
    (poles : vectorPole (G.pairingAt δ) (B.shift R.t R.n) (R.X 1 u) + formPole (G.pairingAt δ) (R.l u) ≤ 2 * R.e + ε * R.t) :
    size δ ≤ defect δ (R.y 1 u) (R.y k u) := by
  by_contra! lt
  have link := abs_miss_sub_le pos (R.near 1 u) (R.near k u) (B.shift R.t R.n) (R.l u) (seedMul B w R.t c)
  have n : 0 ≤ testNorm (T.Reg R.t) (B.Digits R.t) := sqrt_nonneg _
  grw [(div_le_one (size_pos pos)).2 lt.le] at link
  have sound := (R.sound u u).le_add (G.pairingAt δ) (s := .id _) bijective_id (R.le_bound (.inr hb)) (R.le_bound (.inr hc))
    (R.inv_bound_le.trans far)
  rw [error, R.act_eq_id (by simpa), inv_inv] at reads
  rw [AddMonoidHom.comp_id] at reads sound
  linarith [(miss_le_inner (G.pairingAt δ) _ _ _ _).trans reads, (miss_le_inner (G.pairingAt δ) _ _ _ _).trans (R.miss_one_le u),
    abs_le.1 link, R.norm_le, R.e_le, R.e_pos, (R.sound u u).form (G.pairingAt δ), mul_le_mul_of_nonneg_right small R.t_pos.le]

end Probe

end FontaineMazurTheory.Fine
