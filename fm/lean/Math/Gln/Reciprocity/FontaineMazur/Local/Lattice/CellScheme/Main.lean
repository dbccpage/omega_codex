import Gln.Reciprocity.FontaineMazur.Local.Lattice.CellScheme.BalancedWeights
import Gln.Reciprocity.FontaineMazur.Local.Lattice.CellScheme.CommonFibre
import Gln.Reciprocity.FontaineMazur.Local.Lattice.CellScheme.RegularStability
import Gln.Reciprocity.FontaineMazur.Local.Fibres.SharpCells.MarkingValues

open Real MeasureTheory Filter CatZeroCone EuclideanCone
open scoped NNReal

namespace FontaineMazurTheory.Local.Lattice

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} [Registers G] {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

variable (G) in
theorem Scheme.isMarkValue_datum (s : ℕ) {c₀ : ℝ} (pos : 0 < c₀) : ∃ a ≥ (0 : ℝ), ∀ {A : Type} [Finite A] [Nonempty A] {M : ℝ},
    0 < M → log (Nat.card A) ≤ M → ∀ {c : ℝ≥0}, c ≤ c₀ → ∀ kind (f : A → ℕ) u₀,
    IsMarkValue u₀ (a * M) (Registers.Point.filt (c • datum G.points s kind (G.points.noise f))) := by
  have one := one_le_tailConstant
  refine ⟨2 * (c₀ * (3 * s + 1) * tailConstant) ^ 2, by positivity, fun {A _ _ M} hM le c hc kind f u₀ => ?_⟩
  have p := sqrt_pos.2 hM
  rw [← sq_sqrt hM.le] at le
  have : HasTails ((3 * s + 1) * (tailConstant * √M)) (datum G.points s kind (G.points.noise f)) := by
    cases kind
    · exact ((((hasTails_infoSubWhole_for_noise G p le f).coneAdd (hasTails_whole G p le)).smul s).coneAdd (hasTails_neg G p le)).mono
        (by push_cast; linarith)
    · exact ((hasTails_infoSubWhole_for_noise G p le f).smul s).mono (by
        push_cast; linarith [show 0 ≤ (s + 1) * (tailConstant * √M) by positivity])
  exact ((this.smul c).mono (mul_le_mul_of_nonneg_right hc (by positivity))).isMarkValue (by positivity)
    (by simp only [mul_pow, sq_sqrt hM.le]; linarith) u₀

theorem Scheme.boundedBy_of_le {T : Sites K Λ} {g : Gauge K} {𝒞 : T.Curves G g} {M M' : ℝ} (h : 𝒞.BoundedBy M) (le : M ≤ M') :
    𝒞.BoundedBy M' :=
  ⟨h.two_le.trans le, fun p m => (h.bad_le p m).trans le, fun r a b => (h.doubling r a b).trans (by gcongr),
    fun a b c x => le_trans (by gcongr) (h.conductor a b c x)⟩

theorem exists_scheme (T : Tower K Ω G) (Q : Classes K ι) {N : Level Ω} (coarse : ∀ k, k ∈ Q.coarse ↔ T.gal k ∈ N)
    (distinct : ∀ j l, (Q.base j)⁻¹ * Q.base l ∈ Q.coarse → j = l) :
    ∃ C : ℕ, ∀ {g : Gauge K} {𝒞 : T.Curves G g} {M : ℝ}, 𝒞.BoundedBy M → (∀ x, g.len x < 1 → x.sheet ∈ Q.coarse) →
      ∀ (A : Type) [Finite A] [Nonempty A], log (Nat.card A) ≤ M → ∀ bad, 𝒞.bad ⊆ bad → (∀ p ∈ bad, (p : ℝ) ≤ M) →
      ∀ far ≥ C * log M, ∃ X : Scheme T.toSites G Q A, X.gauge = g ∧ X.bad = bad ∧ X.far = far ∧
        ∀ (kind : Bool) (κ : X.Cell → A → ℕ) (y : Pt K), ∀ M' ≥ M, T.IsRegular g M'⁻¹ (M' ^ C) fun x =>
          Registers.Point.filt (bary (X.cells x y).apart fun k => datum G.points (Fintype.card (ι × ι)) kind (G.points.noise (κ k))) := by
  obtain ⟨t, ht, a₀, balanced⟩ := Scheme.exists_balanced T Q coarse distinct
  obtain ⟨a₁, ha₁, value⟩ := Scheme.isMarkValue_datum G (Fintype.card (ι × ι)) (exp_pos t)
  obtain ⟨C₁, fibres⟩ := exists_stepFibres
  obtain ⟨C₂, regular⟩ := isRegular_stepEta
  obtain ⟨a₂, -, ha₂, vol⟩ := ENNReal.lt_iff_exists_real_btwn.1 <| IsOpen.measure_pos volume
    (((N.isOpen.preimage T.continuous_gal).preimage (f := (Pt.sheet : Pt K → K)) (by fun_prop)).inter
      ((isOpen_Ioo (a := 0) (b := 1)).preimage (f := (Pt.u : Pt K → ℝ)) (by fun_prop))) ⟨.central (1 / 2), by simp, by norm_num⟩
  obtain ⟨n, big⟩ := pow_unbounded_of_one_lt (200 ⊔ exp t ⊔ exp a₀ ⊔ (a₁ + 1) ⊔ a₂⁻¹ ⊔ (2 * Fintype.card (ι × ι)) ^ 2) one_lt_two
  have power {M : ℝ} (h : 2 ≤ M) : 2 ^ n * M ≤ M ^ (n + 1) := by rw [pow_succ]; gcongr
  generalize (2 : ℝ) ^ n = a at big power
  simp only [max_lt_iff, and_assoc] at big
  obtain ⟨ha, b₁, b₂, b₃, b₄, b₅⟩ := big
  refine ⟨(n + 1) * (5 * C₁ + 5 * C₂ + 130), fun {g 𝒞 M} bounded fine A _ _ card bad sub le far large => ?_⟩
  have two := bounded.two_le
  have hM : 0 < M := by linarith
  obtain ⟨τ⟩ := Scheme.nonempty_tiling bounded.doubling fine distinct
  let z kind (κ : τ.Cell → A → ℕ) k := datum G.points (Fintype.card (ι × ι)) kind (G.points.noise (κ k))
  let mark kind κ (y : Pt K) := τ.marking (y * .central (-t)) fun k => Registers.Point.filt ((exp t).toNNReal • z kind κ k)
  have step {Y} (h : a * M ≤ Y) kind κ y : 𝒞.BoundedBy (Y ^ 5) ∧ IsStepMarking g (y.u - t) (Y ^ 5) (mark kind κ y) := by
    have k : 200 * M ≤ Y := le_trans (by gcongr) h
    have one : 1 ≤ Y := by linarith
    have up := le_self_pow₀ (n := 5) one (by norm_num)
    have v : a₁ * M ≤ Y ^ 5 := le_trans (by gcongr; linarith) (h.trans up)
    refine ⟨Scheme.boundedBy_of_le bounded (by linarith), τ.isStepMarking (y * .central (-t)) ?_ (by linarith) ?_
      fun k => (value hM card (by simp [exp_nonneg]) ..).mono v⟩
    · linarith [pow_le_pow_right₀ one (show 2 ≤ 5 by norm_num), pow_le_pow_left₀ (by positivity) k 2, pow_le_pow_left₀ zero_le_two two 2]
    · simpa [EuclideanCone.zero_smul] using (value hM card (c := 0) (exp_nonneg t) kind 0 (y * .central (-t)).u).mono v
  obtain ⟨Y, eY⟩ : ∃ Y, Y = a * M := ⟨_, rfl⟩
  have aY : a ≤ Y := eY ▸ le_mul_of_one_le_right (by linarith) (by linarith)
  have MY : 200 * M ≤ Y := by rw [eY]; gcongr
  have one : 1 ≤ Y := by linarith
  have hY : 0 < Y := by linarith
  have norm kind κ x y : ‖bary (τ.probe T.toSites (log M) x y).apart (z kind κ)‖ ≤ Y - 1 :=
    Scheme.norm_bary_le _ (by linarith) fun k => by
      have := (value hM card (c := 1) (one_le_exp ht) kind (κ k) 0).norm_le (by positivity)
      rw [one_smul, Registers.Point.norm_filt] at this
      exact this.trans (by linarith [mul_le_mul_of_nonneg_right b₃.le hM.le])
  have near kind κ {x y : Pt K} {θ} (k : y.u + log M < x.u) (pos : 0 < θ) (half : θ ≤ 1 / 2) (k' : y.u + a₀ - 20 * log θ ≤ x.u) :
      dist (Registers.Point.filt (bary (τ.probe T.toSites (log M) x y).apart (z kind κ)))
        (T.stepEta (mark kind κ y) (x * .central (-t))) ≤ θ * Y := by
    obtain ⟨p, q⟩ := balanced τ k pos half k'
    rw [τ.dist_stepEta _ x y (z kind κ) t k q.1]
    exact mul_le_mul p (by linarith [norm kind κ x y]) (EuclideanCone.norm_nonneg _) pos.le
  have l₁ : 1 ≤ log Y := (le_log_iff_exp_le hY).2 (by linarith [exp_one_lt_d9])
  have l₂ : a₀ ≤ log Y := (le_log_iff_exp_le hY).2 (by linarith)
  have l₃ : t ≤ log Y := (le_log_iff_exp_le hY).2 (by linarith)
  have l₄ : log M ≤ log Y := log_le_log hM (by linarith)
  have pow m (h : m ≤ 5 * C₁ + 5 * C₂ + 130) : Y ^ m ≤ exp far := by
    grw [pow_le_pow_right₀ one h, eY.trans_le (power two), ← pow_mul]
    rwa [← log_le_iff_le_exp (by positivity), log_pow]
  have l₅ : 130 * log Y ≤ far := by simpa using (log_le_iff_le_exp (by positivity)).2 (pow 130 (by omega))
  have up := le_self_pow₀ (n := 6) one (by norm_num)
  have half : (Y ^ 6)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos (by linarith)
  have lθ : log (Y ^ 6)⁻¹ = -(6 * log Y) := by simp
  have weights {x y : Pt K} (h : y.u + far ≤ x.u) :=
    balanced τ (b := log M) (x := x) (y := y) (by linarith) (by positivity) half (by linarith)
  refine ⟨{
    gauge := g, bad, far, Cell := τ.Cell, pt := τ.pt, cls := τ.cls, abs_u_le := τ.abs_u_le, cls_mem := τ.cls_mem
    cells := τ.probe T.toSites (log M)
    two_le := by linarith
    card_le := by linarith [pow 1 (by omega)]
    rep_eq := fun _ _ _ => rfl
    fits := fun x y => τ.fits _ x y (by rwa [exp_log hM])
    total := fun {x y} h => ?_
    balanced := fun h => ⟨(weights h).2.1, fun j => ((weights h).2.2 j).trans ?_⟩
    fibre := fun kind κ x₀ y η e V V' _ _ C C' => ?_
    node := fun kind κ x₀ y η e V _ C j top => ?_ }, rfl, rfl, rfl, fun kind κ y M' hM' => ?_⟩
  · obtain ⟨p, q, -⟩ := weights h
    obtain ⟨lo, hi⟩ := abs_le.1 (p.trans half)
    have k₁ := log_le_log (x := 2⁻¹) (by norm_num) (le_trans (by norm_num) (le_sub_iff_add_le.1 lo))
    have k₂ := log_le_log (y := 2) (by positivity) ((sub_le_iff_le_add.1 hi).trans (by norm_num))
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) q.ne', Pt.freq, log_exp, log_exp] at k₁ k₂
    rw [abs_le]
    constructor <;> linarith [log_two_lt_d9, log_inv 2]
  · rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  · obtain ⟨p, q⟩ := step eY.ge kind κ y
    obtain ⟨h, H⟩ := fibres p q (x₀.u - t)
    refine Scheme.exists_fibre (C := C) (C' := C') (g := g) (sub := Q.sub)
      (B := (2 * Fintype.card (ι × ι)) ^ 2 * log (Nat.card A)) (H _ le_rfl) sub
      (τ.forall_marking _ (0 : Registers.Point G A).isPoint fun _ => Registers.Point.isPoint _) (by linarith)
      (one_le_pow₀ (one_le_pow₀ one)) ht (by linarith) (by rw [← pow_mul, ← pow_add]; exact pow _ (by omega))
      (by rw [sq Y]; exact mul_le_mul (b₅.le.trans aY) (by linarith) (by positivity) hY.le) ?_ (fun X => e X ▸ norm kind κ X y) fun X hX => ?_
    · exact (ENNReal.ofReal_le_ofReal (inv_le_of_inv_le₀ (ENNReal.ofReal_pos.1 ha₂) (by linarith))).trans
        (vol.le.trans (measure_mono fun w m => ⟨Q.le ((coarse _).2 m.1), m.2.1.le, m.2.2.le⟩))
    · rw [e]
      exact (near kind κ (by linarith) (by positivity) half (by linarith)).trans_eq (by field_simp)
  · obtain ⟨p, q⟩ := step eY.ge kind κ y
    obtain ⟨h, H⟩ := fibres p q (x₀.u - t)
    refine Scheme.exists_node (Y := Y) (C := C) (g := g) (sub := Q.sub) (H _ le_rfl) sub (by linarith)
      (one_le_pow₀ (one_le_pow₀ one)) (by linarith) (by rw [← pow_mul, ← pow_add]; exact pow _ (by omega))
      (by linarith) ?_ (fun X => e X ▸ norm kind κ X y) fun X hX => ?_
    · exact (ENNReal.ofReal_le_ofReal (inv_le_of_inv_le₀ (ENNReal.ofReal_pos.1 ha₂) (by linarith))).trans
        (vol.le.trans (measure_mono fun w m => ⟨Q.le ((coarse _).2 m.1), m.2.1.le, m.2.2.le⟩))
    · rw [e]
      exact (near kind κ (by linarith) (by positivity) half (by linarith)).trans_eq (by field_simp)
  have k : a * M ≤ a * M' := by gcongr
  obtain ⟨p, q⟩ := step k kind κ y
  have pos : 0 < M' := by linarith
  have one' : 1 ≤ a * M' := by linarith
  refine Scheme.isRegular_of_near (regular p q) ht ?_ ?_ (fun x => (Registers.Point.norm_filt _).trans_le (norm kind κ x y)) fun d hd => ?_
  · rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) pos]
    linarith [le_self_pow₀ (n := 5) one' (by norm_num), mul_le_mul_of_nonneg_right ha.le pos.le]
  · grw [show exp t ≤ a * M' by linarith, ← pow_mul, ← pow_succ', pow_le_pow_right₀ one' (show 5 * C₂ + 1 ≤ 5 * C₁ + 5 * C₂ + 130 by omega),
      power (two.trans hM'), ← pow_mul]
  · refine ⟨max (y.u + log M + 1) (y.u + a₀ - 20 * log (min (1 / 2) (d / Y))), fun x hx => ?_⟩
    exact (near kind κ (by linarith [le_of_max_le_left hx]) (by positivity) (min_le_left ..) (le_of_max_le_right hx)).trans
      ((le_div_iff₀ hY).1 (min_le_right ..))

theorem Probe.Fits.coarser {T : Sites K Λ} {V : Type} [Fintype V] {C : Probe T V} {bad bad' g g' j top} (h : C.Fits bad g j top)
    (sub : bad' ⊆ bad) (le : ∀ x, Gauge.len g' x ≤ g.len x) : C.Fits bad' g' j top := fun k v ne =>
  let ⟨a, b, c, d⟩ := h k v ne
  ⟨a, fun m => b (sub m), c, (le _).trans_lt d⟩

end FontaineMazurTheory.Local.Lattice
