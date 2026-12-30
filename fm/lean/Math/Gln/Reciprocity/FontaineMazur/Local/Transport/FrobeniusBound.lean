import Gln.Reciprocity.FontaineMazur.Local.Transport.Boxes
import Gln.Reciprocity.FontaineMazur.Local.Transport.Count
import Gln.Reciprocity.FontaineMazur.Local.Transport.Main
import Gln.Reciprocity.FontaineMazur.Local.Transport.RegularFamilies

noncomputable section

open NumberField Real Filter MeasureTheory Function FontaineMazurTheory.Boxes FontaineMazurTheory.Fine FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Local.Transport

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ} [Registers G] {T : Tower K Ω G} {q : ℕ} {B : Base} {r w : ℕ}
  {R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) B.Adic} {C : ℕ → Type} [∀ k, AddCommGroup (C k)] [∀ k, Finite (C k)]
  {𝔔 : Ideal (𝓞 Ω)} {s : Situation T.toSites q} {v : T.Place} {N : ℕ → Level Ω} {P : Situation T.toSites q → Prop}
  {j : ℕ → ℕ} {ε : ℝ} {D : Radii B}

theorem eventually_le_of_hasRate (rate : ∀ S, HasRate S j ε) (lt : ε < 1) : ∀ᶠ k in atTop, j k ≤ k :=
  (rate (.littleO atTop (fun k => k) (fun k => k.cast_nonneg) tendsto_natCast_atTop_atTop) (1 - ε) (sub_pos.2 lt)).mono
    fun k h => (Nat.cast_le (α := ℝ)).1 (by linarith [(abs_le.1 h).2])

variable (s) in
theorem exists_model_pos : ∃ E : s.Model G, 0 < E.value fun k => k := by
  refine (s.exists_model G).imp fun E h => not_le.1 fun le => ?_
  obtain ⟨k, h, pos⟩ := (((h _).1 le 2⁻¹ (by norm_num)).and (s.le_atTop (eventually_gt_atTop 0))).exists
  linarith [(Nat.cast_pos (α := ℝ)).2 pos, show (k : ℝ) ≤ 2⁻¹ * k from h]

theorem exists_place [IsAlgClosed Ω] (hq : q.Prime) {p : T.Place → Prop} (h : ∀ᵐ v, T.prime v = q → p v) :
    ∃ v 𝔔, T.IsCentre q v 𝔔 ∧ p v := by
  obtain ⟨v, e, a, b⟩ := ((frequently_ae_iff.2 (T.isBand_over hq).ne_zero).and_eventually
    ((T.ae_exists_isCentre hq).and h)).exists
  exact ⟨v, (a e).imp fun _ h => ⟨h, b e⟩⟩

theorem map_acts_eq_zero {E : s.Model G} {γ : ℕ → Gal(Ω/ℚ)} {m} : E.map (fun k => acts k R (γ k)) m = 0 ↔ m = 0 :=
  map_eq_zero_iff _ (E.map_injective fun k => (bijective_acts k R _).1)

theorem degree_growth_nonneg : 0 ≤ degree (growth q B w) := by
  rw [degree_apply]; unfold growth; positivity

variable [∀ k, Module B.Adic (C k)] {Φ : ∀ k, Module.End B.Adic (C k)}
  {y : ∀ k, Pt K → G.points.Point (C k × AdicReg B r k)}

variable (T q R Φ) in
def HasPeriod : Prop :=
  ∃ (N : ℕ → Level Ω) (P : Situation T.toSites q → Prop), T.IsMild q N ∧ (∀ᶠ s in T.generic q, P s) ∧
    ∀ 𝔔 : Ideal (𝓞 Ω), 𝔔.IsMaximal → (q : 𝓞 Ω) ∈ 𝔔 →
      ∃ y, T.IsRegularFamily N 1 y ∧ ∀ s, P s → T.IsFrobeniusPeriod s (fun k => acts k R) 𝔔 Φ y

section Map

variable (h : T.IsFrobeniusPeriod s (fun k => acts k R) 𝔔 Φ y) (E : s.Model G)

def periodMap : E.El C →+ E.El (AdicReg B r) := (h.exists_map E).choose

instance : E.IsDefHom (periodMap h E) := (h.exists_map E).choose_spec.1

theorem injective_periodMap : Injective (periodMap h E) := (h.exists_map E).choose_spec.2.1

theorem periodMap_smul (a : ℕ → B.Adic) (c) : periodMap h E (a • c) = a • periodMap h E c :=
  (h.exists_map E).choose_spec.2.2.1 a c

theorem smul_mem_range (a : ℕ → B.Adic) : ∀ x ∈ (periodMap h E).range, a • x ∈ (periodMap h E).range := by
  rintro _ ⟨c, rfl⟩; exact ⟨_, periodMap_smul h E a c⟩

theorem mem_period_iff (centre : T.IsCentre q v 𝔔) {φ : ℕ → Pt K} (le : ∀ᶠ k in atTop, j k ≤ k)
    (mem : ∀ k, φ k ∈ localSet (T.kernel v)) (deg : ∀ k, (φ k).u = j k * log q) {c m} :
    (E.pair c m ∈ E.group fun k => y k (s.point k * φ k)) ↔
      E.map (fun k => acts k R (T.gal (φ k).sheet)) m = periodMap h E (E.map (fun k => (Φ k ^ j k).toAddMonoidHom) c) :=
  (h.exists_map E).choose_spec.2.2.2 j φ le deg (fun k => centre.isFrobeniusPow _ (mem k) _ (deg k)) c m

theorem periodMap_mem (centre : T.IsCentre q v 𝔔) (c) : E.pair c (periodMap h E c) ∈ E.group fun k => y k (s.point k) := by
  have := (mem_period_iff h E centre (j := fun _ => 0) (φ := fun _ => 1) (c := c) (m := periodMap h E c) (by simp)
    (fun _ => Set.mem_insert _ _) (by simp)).2 <| by
      rw [← smul_eq_map E (1 : ℕ → B.Adic) _ (by simp) c, ← smul_eq_map E (1 : ℕ → B.Adic) _ (by simp), one_smul, one_smul]
  simpa only [mul_one] using this

theorem le_dim_range [s.scale.Moderate C] {ν : ℝ} (big : ∀ k : ℕ, ν * B.unit * k ≤ log (Nat.card (C k))) :
    len E (ν * B.unit) ≤ E.dim (periodMap h E).range := by
  rw [AddMonoidHom.range_eq_map, E.dim_map _ _ fun _ _ => (map_eq_zero_iff _ (injective_periodMap h E)).1, E.dim_top]
  exact E.value_mono big

end Map

namespace FarBoxes

variable [∀ s : Situation T.toSites q, s.scale.Moderate C] (Z : FarBoxes T q w R)

theorem stable_moves (centre : T.IsCentre q v 𝔔) (conductor : T.rank = 0 ∨ T.LogConductor)
    (regular : T.IsRegularFamily N 1 y) (finer : ∀ k, N k ≤ Z.level k)
    (period : ∀ s, P s → T.IsFrobeniusPeriod s (fun k => acts k R) 𝔔 Φ y) (far : ∀ s, P s → ∀ k, Z.start k ≤ s.u k)
    (rate : ∀ S, HasRate S j ε) (lt : ε < 1) (fits : Fits D) (fits' : Fits (D + ε • growth q B w)) :
    ∀ᶠ s in T.stable v N P, ∀ (h : P s) (E : s.Model G) c, periodMap (period s h) E c ∈ (Z.system (far s h) E).box D →
      periodMap (period s h) E (E.map (fun k => (Φ k ^ j k).toAddMonoidHom) c) ∈
        (Z.system (far s h) E).box (D + ε • growth q B w) := by
  choose φ mem deg using fun k => centre.isPrimeKernel.exists_mem (j k)
  have le := eventually_le_of_hasRate rate lt
  refine (centre.transport_coarse (P := P) conductor (fun k => bijective_acts k R) regular ((Z.regular fits).mono finer fun _ => le_rfl)
    φ mem (fun k => by rw [deg]; positivity) (fun s h => (period s h).toIsPeriod) (fun s h => Z.isBoxFamily (far s h) fits)
    fun s h E m z zero _ => ⟨?_, noDigits_eq E z⟩).mono fun s move h E c box => ?_
  · rwa [mem_period_iff (period s h) E centre le mem deg, map_zero, map_zero, map_acts_eq_zero] at zero
  · obtain ⟨z, m, a, b⟩ := move E c _ 0 (periodMap_mem (period s h) E centre c) ((Z.mem_box _ E).1 box)
    rw [← (mem_period_iff (period s h) E centre le mem deg).1 a]
    exact Z.acts_mem_box _ E fits fits' (rate _) deg b

variable [IsAlgClosed Ω] (hq : q.Prime) (conductor : T.rank = 0 ∨ T.LogConductor)
  (period : HasPeriod T q R Φ) {α : B.Adic} (scalar : ∀ k c, Φ k c = α • c)
  (big : ∀ k : ℕ, B.unit * k ≤ log (Nat.card (C k)))

include Z hq conductor period scalar big

theorem exists_line {good : ℕ → Prop} (often : ∃ᶠ k in atTop, good k) {𝒟 : Set (Radii B)} (finite : 𝒟.Finite)
    (rate : ∀ S, HasRate S j ε) (lt : ε < 1) (fits : ∀ D ∈ 𝒟, Fits D) (fits' : ∀ D ∈ 𝒟, Fits (D + ε • growth q B w)) :
    ∃ (s : Situation T.toSites q) (E : s.Model G) (𝔅 : BoxSystem B E (AdicReg B r) (r ^ 2)) (L : AddSubgroup _),
      E.IsDef L ∧ (∀ᶠ k in s.filter, good k) ∧ (0 < E.value fun k => k) ∧ len E B.unit ≤ E.dim L ∧
      (∀ (c : ℕ → B.Adic), ∀ x ∈ L, c • x ∈ L) ∧ (∀ D ∈ 𝒟, 𝔅.Good D) ∧
      ∀ D ∈ 𝒟, ∀ y ∈ L ⊓ 𝔅.box D, (fun k => α ^ j k) • y ∈ 𝔅.box (D + ε • growth q B w) := by
  obtain ⟨N, P, mild, generic, period⟩ := period
  obtain ⟨v, 𝔔, centre, stable⟩ := exists_place hq <| T.ae_frequently_stable hq (mild.inf Z.mild)
    (generic.and <| (T.generic_le q Z.start).and <| finite.eventually_all.2 fun D h => Z.eventually_good (fits D h)) often
  obtain ⟨y, regular, period⟩ := period 𝔔 centre.isMaximal centre.mem
  obtain ⟨s, good, h, moves⟩ := (stable.and_eventually <| (T.stable_self ..).and <| finite.eventually_all.2 fun D mem =>
    Z.stable_moves (P := fun s => P s ∧ (∀ k, Z.start k ≤ s.u k) ∧ ∀ D ∈ 𝒟, ∀ far (E : s.Model G), (Z.system far E).Good D)
      centre conductor (regular.mono (fun _ => inf_le_left) fun _ => le_rfl) (fun _ => inf_le_right)
      (fun s h => period s h.1) (fun s h => h.2.1) rate lt (fits D mem) (fits' D mem)).exists
  obtain ⟨E, pos⟩ := exists_model_pos s
  refine ⟨s, E, Z.system h.2.1 E, (periodMap (period s h.1) E).range, inferInstance, good, pos,
    by simpa using le_dim_range (period s h.1) E (ν := 1) (by simpa using big), smul_mem_range _ E,
    fun D mem => h.2.2 D mem _ E, ?_⟩
  rintro D mem _ ⟨⟨c, rfl⟩, box⟩
  rw [← periodMap_smul, smul_eq_map E _ (fun k => (Φ k ^ j k).toAddMonoidHom) fun k c => by
    simp [show Φ k = α • 1 from LinearMap.ext (scalar k), smul_pow]]
  exact moves D mem h E c box

theorem isAlgebraic : IsAlgebraic ℤ α := by
  by_contra h
  obtain ⟨m, two, large⟩ : ∃ m : ℕ, 2 < m ∧ 2 * r ^ 2 < m := ⟨2 * r ^ 2 + 3, by omega, by omega⟩
  obtain ⟨v⟩ := nonempty_smallValues h (m := m) (by omega)
  have t0 : 0 < (m : ℝ)⁻¹ := by positivity
  have t1 : 2 * (m : ℝ)⁻¹ < 1 := by rw [mul_inv_lt_iff₀ (by positivity), one_mul]; exact_mod_cast two
  have fits : ∀ D ∈ ({(1 - (m : ℝ)⁻¹) • logs B.ϖ, (1 - 2 * (m : ℝ)⁻¹) • logs B.ϖ} : Set _), Fits D := by
    rintro _ (rfl | rfl) <;> exact fits_smul (by linarith) (by linarith)
  obtain ⟨s, E, 𝔅, L, _, often, pos, dim, stable, good, moves⟩ := Z.exists_line hq conductor period scalar big v.frequently
    (Set.toFinite _) (fun _ => hasRate_const 1) one_pos fits (by simpa only [zero_smul, add_zero] using fits)
  refine dim.not_gt (𝔅.dim_lt_of_smallValues pos L v two (by exact_mod_cast large) ?_ (good _ (.inl rfl))
    fun y hy => ⟨stable _ y hy.1, by simpa using moves _ (.inr rfl) y hy⟩)
  refine s.small_of_eventually (s.scale.small_const 0) (often.mono fun k e => ?_)
  rw [congrArg (Nat.cast (R := ℝ)) e, Nat.cast_mul, inv_mul_cancel_left₀ (by positivity), sub_self, abs_zero]

theorem not_shrinking {n : ℕ} {H : Radii B} (σ : Shrinking (α ^ n) ((n : ℝ) • growth q B w) H) : False := by
  obtain ⟨ε, 𝒟, ladder, -, margin⟩ := σ.exists_isLadder (r ^ 2) (n * B.unit) one_pos
  have lt : n * ε < 1 := by
    obtain ⟨D, _, -, mem⟩ := ladder.rungs
    have mem := (mem _ le_rfl).1
    nlinarith [(margin _ mem).1, (ladder.fits _ mem).2, B.unit_pos]
  have e : (n * ε) • growth q B w = ε • (n : ℝ) • growth q B w := by rw [mul_comm, mul_smul]
  obtain ⟨s, E, 𝔅, L, _, -, pos, dim, stable, good, moves⟩ := Z.exists_line hq conductor period scalar big
    (.of_forall fun _ => trivial) ladder.finite (fun _ => (hasRate_ceil ladder.pos.le).const_mul n) lt ladder.fits
    (e ▸ ladder.fits_add)
  simp only [e, pow_mul] at moves
  exact dim.not_gt <| by simpa using (𝔅.dim_lt_of_ladder pos L ladder (hasRate_ceil ladder.pos.le) le_rfl stable good
    fun D mem => ⟨L ⊓ 𝔅.box D, inferInstance, le_rfl, moves D mem, by simp⟩)

theorem exists_integer (field : IsAlgebraic ℤ α → ∃ a d : 𝓞 B.E, d ≠ 0 ∧ algebraMap _ _ d * α = algebraMap _ _ a) :
    ∃ a : 𝓞 B.E, algebraMap _ _ a = α ∧ ∀ ι : InfinitePlace B.E, ι a ^ 2 ≤ (q : ℝ) ^ w := by
  obtain ⟨b, d, ne, eq⟩ := field (Z.isAlgebraic hq conductor period scalar big)
  obtain ⟨a, rfl⟩ : d ∣ b := by_contra fun h =>
    have ⟨_, _, σ⟩ := exists_shrinking_pow ne h eq
    Z.not_shrinking hq conductor period scalar big (σ _).some
  obtain rfl := mul_left_cancel₀ (algebraMap_ne_zero B ne) (eq.trans (map_mul ..))
  refine ⟨a, rfl, fun ι => ?_⟩
  have le : ι a ≤ exp (growth q B w ι) := not_lt.1 fun lt => by
    have pos := (exp_pos _).trans lt
    have := shrinking_of_le (a := a) (ι := ι) (Δ := growth q B w) (sub_pos.2 ((lt_log_iff_exp_lt pos).2 lt))
      (by rw [sub_add_cancel, exp_log pos])
    exact Z.not_shrinking hq conductor period scalar big (n := 1) (by rw [pow_one, Nat.cast_one, one_smul]; exact this.some)
  refine (pow_le_pow_left₀ (by positivity) le 2).trans_eq ?_
  rw [← exp_log (pow_pos (Nat.cast_pos.2 hq.pos) w), ← exp_nat_mul, log_pow, growth]
  congr 1; ring

end FarBoxes

end FontaineMazurTheory.Local.Transport
