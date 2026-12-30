import Gln.Reciprocity.FontaineMazur.Gaussian.DiscPairing

noncomputable section

open NumberField Function Discrete CatZeroCone EuclideanCone ModP DigitProfile Filter Topology
  Module LatticeBox FiltrationCone LocalFrame ResiduePoint
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Gaussian

variable {F R κ : Type} [Field F] [NumberField F] [CommRing R] [Fintype κ] [DecidableEq κ]
  {A : FiltrationCone F} {Φ : LocalFrame A R κ κ}
  {a c : κ → DigitProfile} {m n : ℕ} {V U : SampleSpace → R} {ε s : ℝ≥0} {t t' : ℝ}

local notation "ζ" => SplittingHoms.digitPoint (toSplittingHoms Φ) A
local notation "red" => ResiduePoint.red (place Φ)

theorem shear (hε : ε ≠ 0) (ram : (ε : ℝ) ≤ Φ.ideal.ord (Φ.p : F))
    (covers : HasWindowModulus Φ.p m a) {lo : ℝ}
    (pos : 0 < lo) (step : AddsDigitOn a c (Set.Ioc lo (Φ.p * lo)))
    (uniform : UniformMod (Φ.basis.prod Φ.basis) m (pair V U)) :
    (Φ.scaledPairing A hε).SamePairing (ζ a (V - Φ.p • U) ∔ ζ c U) (ζ a V ∔ ζ c U) := by
  lift lo to ℝ≥0 using pos.le
  obtain ⟨θ, fills, full⟩ := id covers
  intro η
  let B := Φ.scaledPairing A hε
  have continuous : Continuous fun y => B.pair η (y ∔ ζ c U) :=
    (LipschitzWith.of_le_add_mul' ‖η‖ fun x x' => by
      linarith [B.pair_sub_pair_le_mul_dist_right η x x']).continuous.comp (by fun_prop)
  have limit (W) : Tendsto (fun s => B.pair η (ζ (cutBelow a c s) W ∔ ζ c U)) (𝓝[>] lo)
      (𝓝 (B.pair η (ζ a W ∔ ζ c U))) :=
    (continuous.tendsto _).comp (A.tendsto_digitPoint_cutBelow
      covers.isCompactlySupported step.le (fun _ _ _ ne => (step.mem ne).1) _)
  refine tendsto_nhds_unique_of_eventuallyEq (limit _) (limit _)
    (eventually_mem_nhdsWithin.mono fun s lt => ?_)
  obtain ⟨g⟩ := fills.nonempty_narrowPencil full uniform step lt
  have sheared : g.pencil.fibre (-Φ.p : 𝓞 F) = ζ (cutBelow a c s) (V - Φ.p • U) ∔ ζ c U := by
    simpa only [neg_smul, Nat.cast_smul_eq_nsmul, sub_eq_add_neg] using
      g.pencil_fibre (r := -Φ.p) (u := -Φ.p) (by simp)
  have plain : g.pencil.fibre (0 : 𝓞 F) = ζ (cutBelow a c s) V ∔ ζ c U := by
    simpa using g.pencil_fibre (r := 0) (by simp)
  simp only [← sheared, ← plain, B,
    Φ.pair_fibre_eq_smallDisc hε g.degree_le_degree_redBundleFiltration g.hasFullContact]
  rw [Φ.smallDisc_congr hε (s := 0) (by simpa using ram)]

variable (κ) in
def stair (s : ℝ≥0) (lo hi : ℝ) : ℕ → κ → DigitProfile
  | 0 => 0
  | n + 1 => stair s lo hi n + s • fun _ => window (n + 1) lo hi

omit [Fintype κ] [DecidableEq κ] in
theorem stair_apply (lo hi : ℝ) (k j μ) :
    stair κ s lo hi n k j μ = if lo < μ ∧ μ ≤ hi then s * ((n - j : ℕ) : ℝ≥0) else 0 := by
  induction n with
  | zero => simp [stair, -Nat.cast_tsub]
  | succ n ih =>
    have step : n + 1 - j = (n - j) + if j < n + 1 then 1 else 0 := by grind
    by_cases mem : lo < μ ∧ μ ≤ hi <;>
      simp [stair, ih, window_apply, mem, step, mul_add, -Nat.cast_tsub]

omit [Fintype κ] [DecidableEq κ] in
theorem stair_supported (lo hi : ℝ) (k) : (stair κ s lo hi n k).IsSupportedIn n lo hi := by
  intro j μ ne
  rw [stair_apply] at ne
  split_ifs at ne with mem
  · exact ⟨by by_contra le; simp [Nat.sub_eq_zero_of_le (not_lt.1 le)] at ne, mem⟩
  · exact (ne rfl).elim

omit [Fintype κ] [DecidableEq κ] in
theorem period_windowSum (ht : 0 < t) (n) : IsWindowSum Φ.p (Φ.p ^ n) (window n t (Φ.p * t)) := by
  simpa using isWindowSum_window Φ.prime.out ht n 1

theorem stair_droppable (ht : 0 < t) {N} (le : n ≤ N) :
    Φ.IsPairingNonincreasing (Φ.p ^ N) (stair κ s t (Φ.p * t) n) := by
  have covers {n} (le : n ≤ N) : HasWindowModulus Φ.p (Φ.p ^ N) (stair κ s t (Φ.p * t) n) :=
    ⟨_, period_windowSum ht N,
      eqOneOnSupport_window fun k => (stair_supported _ _ k).mono le le_rfl le_rfl⟩
  induction n with
  | zero => exact .zero (covers le)
  | succ n ih =>
    exact (ih (by omega)).add ((period_windowSum ht (n + 1)).isCentral.smul s) (pow_dvd_pow _ le)
      (eqOneOnSupport_window fun k => (stair_supported _ _ k).mono n.le_succ le_rfl le_rfl)
      (covers le)

omit [DecidableEq κ] in
theorem drop_red {β : Type} {Z : SampleSpace → β} (hb : Φ.IsPairingNonincreasing m a)
    (hV : UniformMod Φ.basis m V Z) {y : A} [IsCentered y] (hy : DependsOnVar y Z) :
    ⟪red y, red (ζ a V)⟫ ≤ 0 := by
  simpa [reducedPairing_pair] using hb.pairing_le (Φ.reducedPairing A) hV (.zero _) hy

theorem drop_eq (B : LocalPairing A Φ.place) {β : Type} {Z : SampleSpace → β}
    (hb : Φ.IsPairingNonincreasing m a) (hV : UniformMod Φ.basis m V Z) {x y : A} [IsCentered x] [IsCentered y]
    (hx : DependsOnVar x Z) (hy : DependsOnVar y Z) (fx : IsFinitelySupported x)
    (fy : IsFinitelySupported y) : B.pair y (x ∔ ζ a V) = B.pair y x := by
  refine le_antisymm (hb.pairing_le B hV hx hy) ?_
  have kept : Φ.PreservesInner x (ζ a V) := (drop_red hb hV hx).trans
    (inner_comm _ x ▸ hb.hasWindowModulus.inner_digitPoint_nonneg hV fx)
  have acute : 0 ≤ ⟪y, ζ a V⟫ := inner_comm _ y ▸ hb.hasWindowModulus.inner_digitPoint_nonneg hV fy
  linarith [B.le_pairing_coneAdd_right y kept]

variable (hε : ε ≠ 0) (ram : (ε : ℝ) ≤ Φ.ideal.ord (Φ.p : F))

local notation "β(" y ", " x ")" => BusemannPairing.pair
  (LocalPairing.toBusemannPairing (ResiduePoint.scaledPairing A (place Φ) hε)) y x
local infix:50 " ∼ " => LocalPairing.SamePairing (ResiduePoint.scaledPairing A (place Φ) hε)

include ram in
theorem periodic (ht : 0 < t) (hs : s ≤ t) (hV : UniformMod Φ.basis (Φ.p ^ n) V) {T}
    (hT : IsLocal T) :
    ζ (stair κ s t (Φ.p * t) n) V ∼ ζ (stair κ s t (Φ.p * t) n) (V + Φ.p ^ n • T) := by
  induction n generalizing V with
  | zero => simp [stair, LocalPairing.SamePairing, Φ.digitPoint_zero]
  | succ n ih =>
  set a := stair κ s t (Φ.p * t) (n + 1) with ha
  set b := stair κ s t (Φ.p * t) n with hb
  set V' := V + Φ.p ^ (n + 1) • T
  have step : AddsDigitOn a b (Set.Ioc t (Φ.p * t)) := by
    refine ⟨fun k => ⟨le_def.2 fun j μ => ?_, le_def.2 fun j μ => ?_⟩, fun k j μ pos => ?_, ?_⟩
    · rw [ha, hb, stair_apply, stair_apply]
      split_ifs
      · gcongr
        omega
      · rfl
    · have eq : ((a k).drop 1) j μ = a k (j + 1) μ := rfl
      rw [eq, ha, hb, stair_apply, stair_apply, Nat.add_sub_add_right]
    · rw [ha, hb, stair_apply, stair_apply]
      split_ifs with mem
      · have le : ((n + 1 - j : ℕ) : ℝ) ≤ ((n - j : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega)
        simp only [NNReal.coe_mul, NNReal.coe_natCast]
        nlinarith [mem.1, s.coe_nonneg]
      · simpa using pos.le
    · intro k j μ ne
      by_contra out
      rw [Set.mem_Ioc] at out
      exact ne (by simp only [ha, hb, stair_apply, out, ite_false])
  have drops : Φ.IsPairingNonincreasing (Φ.p ^ (n + 1)) a := stair_droppable ht le_rfl
  have drops' : Φ.IsPairingNonincreasing (Φ.p ^ (n + 1)) b := stair_droppable ht n.le_succ
  have covers := drops.hasWindowModulus
  obtain ⟨Y, hY, fresh⟩ := hV.exists_independent (hV.isLocal.prodMk hT)
  let Y' := Y + Φ.p ^ n • T
  let G := V - Φ.p • Y
  have G_eq : V' - Φ.p • Y' = G := by
    simp only [V', Y', G, pow_succ]
    module
  have on_V := factorsThrough_pair_left V T
  have on_T := factorsThrough_pair_right V T
  have on_V' : V'.FactorsThrough (pair V T) := fun _ _ eq => by simp [V', on_V eq, on_T eq]
  have hY' : UniformMod Φ.basis _ Y' (pair V T) := hY.add (on_T.comp_left _)
  have same : ζ b Y ∼ ζ b Y' := ih (hY.unconditional.mono (pow_dvd_pow _ n.le_succ) .rfl)
  have hG : UniformMod Φ.basis _ G Y :=
    (hV.of_independent fresh.of_pair_left.symm).sub (.comp_left .rfl _)
  have apart : ⟪red (ζ a G), red (ζ b Y)⟫ ≤ 0 := by
    rw [inner_comm]
    exact drop_red drops hG Φ.dependsOnVar_digitPoint
  have kept {U} (hU : IsLocal U) (same : ζ b Y ∼ ζ b U) : Φ.PreservesInner (ζ a G) (ζ b U) := by
    grw [PreservesInner, ← same.red_eq, apart]
    exact covers.inner_digitPoint_nonneg hG (Φ.isFinitelySupported_digitPoint hU)
  have exchange : ζ a G ∔ ζ b Y ∼ ζ a G ∔ ζ b Y' := by
    simpa only [coneAdd_comm (ζ a G)] using
      same.coneAdd (kept hY.isLocal fun _ => rfl).symm (kept hY'.isLocal same).symm
  have sheared {W U} {y : A} [IsCentered y] (hW : UniformMod Φ.basis (Φ.p ^ (n + 1)) W)
      (on_W : W.FactorsThrough (pair V T)) (hU : UniformMod Φ.basis (Φ.p ^ (n + 1)) U (pair V T))
      (hy : DependsOnVar y (pair V T)) (fy : IsFinitelySupported y) :
      β(y, ζ a W) = β(y, ζ a (W - Φ.p • U) ∔ ζ b U) :=
    (drop_eq _ drops' hU (Φ.dependsOnVar_digitPoint.mono on_W) hy
      (Φ.isFinitelySupported_digitPoint hW.isLocal) fy).symm.trans
      (shear hε ram covers ht step (hW.prodMk hU on_W) y).symm
  have hV' : UniformMod Φ.basis (Φ.p ^ (n + 1)) V' := hV.add_smul_self hT
  have equal {W} (hW : IsLocal W) (on_W : W.FactorsThrough (pair V T)) :
      β(ζ a W, ζ a V) = β(ζ a W, ζ a V') := by
    have hy : DependsOnVar (ζ a W) (pair V T) := Φ.dependsOnVar_digitPoint.mono on_W
    have fy : IsFinitelySupported (ζ a W) := Φ.isFinitelySupported_digitPoint hW
    rw [sheared hV on_V hY hy fy, sheared hV' on_V' hY' hy fy, G_eq, exchange]
  have full (x : A) : ‖x‖ ^ 2 ≤ β(x, x) := by grw [← LocalPairing.inner_le_pairing, inner_self]
  exact LocalPairing.samePairing_of_norm_sq_le _ ((full _).trans_eq (equal hV.isLocal on_V))
    ((full _).trans_eq (equal hV'.isLocal on_V').symm)

variable (Φ) in
def vertical (s : ℝ≥0) (V : SampleSpace → R) : ℕ → A
  | 0 => 0
  | n + 1 => vertical s V n ∔ s • info A (coordMod Φ.basis (Φ.p ^ (n + 1)) ∘ V)

instance : IsCentered (vertical Φ s V n) := by
  induction n with
  | zero => unfold vertical; infer_instance
  | succ n ih => unfold vertical; infer_instance

omit [DecidableEq κ] in
theorem vertical_dependsOn {N} (hV : IsLocal V) (le : n ≤ N) :
    DependsOnVar (vertical Φ s V n) (coordMod Φ.basis (Φ.p ^ N) ∘ V) := by
  induction n with
  | zero => exact .zero _
  | succ n ih =>
    have factors : (coordMod Φ.basis (Φ.p ^ (n + 1)) ∘ V).FactorsThrough
        (coordMod Φ.basis (Φ.p ^ N) ∘ V) := fun o o' eq => by
      simp only [comp_apply] at eq ⊢
      rw [← sub_eq_zero, ← map_sub, coordMod_eq_zero_iff] at eq ⊢
      exact (Nat.cast_dvd_cast (pow_dvd_pow _ le)).trans eq
    rw [vertical]
    exact (ih (by omega)).coneAdd (((dependsOnVar_info (hV.comp _)).mono factors).nnreal_smul s)

include ram in
theorem stair_vertical (ht : 0 < t) (hs : s ≤ t) (hV : UniformMod Φ.basis (Φ.p ^ n) V) :
    ζ (stair κ s t (Φ.p * t) n) V ∼ vertical Φ s V n := by
  induction n with
  | zero => simp [stair, vertical, LocalPairing.SamePairing, Φ.digitPoint_zero]
  | succ n ih =>
  let E := coordMod Φ.basis (Φ.p ^ (n + 1)) ∘ V
  let W := boxRep Φ.basis ∘ E
  let T := boxDiv Φ.basis (Φ.p ^ (n + 1)) ∘ V
  have hW : UniformMod Φ.basis (Φ.p ^ (n + 1)) W := uniformMod_boxRep _ hV.uniform hV.independent
  have hT : IsLocal T := hV.isLocal.comp _
  have split : W + Φ.p ^ (n + 1) • T = V := boxRep_add_smul_boxDiv_comp ..
  have dvd := pow_dvd_pow Φ.p n.le_succ
  have lower : ζ (stair κ s t (Φ.p * t) n) W ∼ vertical Φ s V n := fun y => by
    rw [periodic hε ram ht hs (hW.mono dvd .rfl) (T := Φ.p • T) (hT.comp (Φ.p • ·)) y, smul_smul,
      ← pow_succ, split, ih (hV.mono dvd .rfl) y]
  have sum : ζ (stair κ s t (Φ.p * t) (n + 1)) W =
      ζ (stair κ s t (Φ.p * t) n) W ∔ s • info A E := by
    have covers := (stair_droppable (Φ := Φ) (s := s) ht (le_refl (n + 1))).hasWindowModulus
    rw [stair] at covers ⊢
    rw [covers.digitPoint_add hW, Φ.digitPoint_smul,
      (period_windowSum ht (n + 1)).digitPoint_eq_info _ hV.uniform]
  have kept {x : A} [IsCentered x] (hx : DependsOnVar x E) : Φ.PreservesInner x (s • info A E) := by
    obtain ⟨o, reads⟩ := hV.uniform.exists_isOppositeInfo A
    exact (preservesInner_of_splits (Φ.isOpposite_red reads) (reads.splits hx)).smul s
  intro y
  calc β(y, ζ (stair κ s t (Φ.p * t) (n + 1)) V) = β(y, ζ (stair κ s t (Φ.p * t) (n + 1)) W) := by
        rw [periodic hε ram ht hs hW hT y, split]
    _ = _ := by
        rw [sum]
        exact lower.coneAdd (kept (Φ.dependsOnVar_digitPoint.mono (.comp_left .rfl _)))
          (kept (vertical_dependsOn hV.isLocal n.le_succ)) y

omit [DecidableEq κ] in
theorem inner_eq_zero_of_disjoint (zero : ∀ k j μ, a k j μ ≠ 0 → c k j μ = 0) :
    profileInner a c = 0 := by
  have eq (k j μ) : (a k j μ * c k j μ : ℝ) = 0 := by
    by_cases ne : a k j μ = 0 <;> simp [ne, zero k j μ]
  simp [profileInner, logInner, eq]

variable (κ) in
def above (s : ℝ≥0) (t' : ℝ) : κ → Profile :=
  fun _ => s • (1 : Profile).indicator (Set.Ioi t') measurableSet_Ioi

omit [Fintype κ] [DecidableEq κ] in
theorem above_apply (k μ) : above κ s t' k μ = if t' < μ then s else 0 := by
  simp [above, Set.indicator_apply]

omit [Fintype κ] [DecidableEq κ] in
theorem stair_mono {lo hi lo' hi' : ℝ} (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    stair κ s lo hi n ≤ stair κ s lo' hi' n := fun k => le_def.2 fun j μ => by
  simp only [stair_apply]
  split_ifs with first second
  · rfl
  · exact (second ⟨hlo.trans_lt first.1, first.2.trans hhi⟩).elim
  all_goals exact zero_le

variable {φ : Frobenius κ Φ.p} (h : Φ.IsFrobenius φ)

include h in
theorem add_central (B : LocalPairing A Φ.place) (ht : 0 < t) {M γ}
    (hV : UniformMod Φ.basis (Φ.p ^ Multiset.card M) V)
    (ha : EqOneOnSupport (φ.periodDigits ht M) a) (hc : EqOneOnSupport (φ.periodDigits ht M) c)
    (zero : ∀ k j μ, a k j μ ≠ 0 → φ.weightedDigits ht M γ k j μ = 0) :
    B.pair (ζ a V) (ζ (c + φ.weightedDigits ht M γ) V) = B.pair (ζ a V) (ζ c V) := by
  simpa [inner_eq_zero_of_disjoint zero] using
    (h.isCentral_weightedDigits ht M γ).pairing_add hV B (.zero _) (.zero _) hc ha

include h ram in
theorem stair_frobenius (ht : 0 < t) (hs : s ≤ t) (le : t ≤ t') (le' : t' ≤ Φ.p * t)
    (hV : UniformMod Φ.basis (Φ.p ^ (n + n)) V) :
    ζ (stair κ s t t' n) V ∼ ζ (stair κ s (Φ.p * t) (Φ.p * t') n) V := by
  have one := φ.one_lt_cast
  have ht' := ht.trans_le le
  have up : Φ.p * t ≤ Φ.p * t' := by gcongr
  have up' : Φ.p * t' ≤ Φ.p * (Φ.p * t) := by gcongr
  let M := Multiset.replicate n 0 + Multiset.replicate n 1
  have card : M.card = n + n := by simp [M]
  have count0 : M.count 0 = n := by simp [M, Multiset.count_replicate]
  have count1 : M.count 1 = n := by simp [M, Multiset.count_replicate]
  have mem0 {μ} (lo : t < μ) (hi : μ ≤ Φ.p * t) : μ ∈ period Φ.p t 0 := by simp [lo, hi]
  have mem1 {μ} (lo : Φ.p * t < μ) (hi : μ ≤ Φ.p * t') : μ ∈ period Φ.p t 1 := by
    simp [lo, hi.trans up']
  let u := φ.weightedDigits ht M (above κ (s * n) t')
  have under {lo hi} (hlo : t ≤ lo) (hhi : hi ≤ Φ.p * t') :
      EqOneOnSupport (φ.periodDigits ht M) (stair κ s lo hi n) := fun k j μ ne => by
    obtain ⟨lt, lower, upper⟩ := (stair_supported lo hi k).mono le_rfl hlo hhi ne
    rw [φ.periodDigits_apply]
    obtain first | second := le_or_gt μ (Φ.p * t)
    · simp [lower, ((φ.mem_period_iff ht).1 (mem0 lower first)).2, count0, lt]
    · simp [lower, ((φ.mem_period_iff ht).1 (mem1 second upper)).2, count1, lt]
  have middle (k j μ) (lo : t' < μ) (hi : μ ≤ Φ.p * t) : s * ((n - j : ℕ) : ℝ≥0) ≤ u k j μ := by
    simp only [u]
    rw [Frobenius.weightedDigits_apply_of_mem (mem0 (le.trans_lt lo) hi), count0, above_apply]
    by_cases lt : j < n
    · simp only [lt, pow_zero, div_one, lo, ite_true]
      gcongr
      omega
    · simp [Nat.sub_eq_zero_of_le (not_lt.1 lt)]
  have key {a b c c' : κ → DigitProfile} (ha : EqOneOnSupport (φ.periodDigits ht M) a)
      (hb : EqOneOnSupport (φ.periodDigits ht M) b) (hc : Φ.IsPairingNonincreasing (Φ.p ^ (n + n)) c)
      (hc' : Φ.IsPairingNonincreasing (Φ.p ^ (n + n)) c') (same : ζ c V ∼ ζ c' V) (lower : a ≤ c)
      (upper : c' ≤ b + u) (zero : ∀ k j μ, a k j μ ≠ 0 → u k j μ = 0) :
      ‖ζ a V‖ ^ 2 ≤ β(ζ a V, ζ b V) := by
    have full : A.HasFullNorm c (Φ.hom ∘ V) := hc.hasWindowModulus.hasFullNorm_hom hV
    calc ‖ζ a V‖ ^ 2 = profileInner a a := (full.of_le lower).norm_sq_eq
      _ ≤ profileInner a c := profileInner_mono (full.of_le lower).isCompactlySupported le_rfl lower
      _ = ⟪ζ a V, ζ c V⟫ := (full.inner_digitPoint_of_le lower le_rfl).symm
      _ ≤ β(ζ a V, ζ c V) := LocalPairing.inner_le_pairing ..
      _ = β(ζ a V, ζ c' V) := same _
      _ ≤ β(ζ a V, ζ (b + u) V) := hc'.pairing_mono _ (hasWindowModulus_of_periodDigits ht card.le
          (hb.add (φ.eqOneOnSupport_weightedDigits ht le_rfl _))) upper hV
          (Φ.isFinitelySupported_digitPoint hV.isLocal)
      _ = _ := add_central h _ ht (card ▸ hV) ha hb zero
  have low : UniformMod Φ.basis (Φ.p ^ n) V := hV.mono (pow_dvd_pow _ le_self_add) .rfl
  have same : ζ (stair κ s t (Φ.p * t) n) V ∼ ζ (stair κ s t' (Φ.p * t') n) V := fun y =>
    (stair_vertical hε ram ht hs low y).trans (stair_vertical hε ram ht' (hs.trans le) low y).symm
  have ha := under le_rfl (le'.trans up)
  have hb := under (le.trans le') le_rfl
  have hc := stair_droppable (Φ := Φ) (s := s) ht (n.le_add_right n)
  have hc' := stair_droppable (Φ := Φ) (s := s) ht' (n.le_add_right n)
  refine LocalPairing.samePairing_of_norm_sq_le _
    (key ha hb hc hc' same (stair_mono le_rfl le') (fun k => le_def.2 fun j μ => ?_)
      fun k j μ ne => ?_)
    (key hb ha hc' hc same.symm (stair_mono le' le_rfl) (fun k => le_def.2 fun j μ => ?_)
      fun k j μ ne => ?_)
  · change _ ≤ stair κ s _ _ n k j μ + u k j μ
    simp only [stair_apply]
    split_ifs with first second
    · exact le_self_add
    · exact (middle k j μ first.1 (not_lt.1 fun lt => second ⟨lt, first.2⟩)).trans le_add_self
    all_goals exact zero_le
  · obtain ⟨-, lo, hi⟩ := stair_supported _ _ k ne
    simp [u, Frobenius.weightedDigits_apply_of_mem (mem0 lo (hi.trans le')), above_apply,
      not_lt.2 hi]
  · change _ ≤ stair κ s _ _ n k j μ + u k j μ
    simp only [stair_apply]
    split_ifs with first second
    · exact le_self_add
    · exact (middle k j μ (not_le.1 fun le => second ⟨first.1, le⟩) first.2).trans le_add_self
    all_goals exact zero_le
  · obtain ⟨-, lo, hi⟩ := stair_supported _ _ k ne
    have down : μ / Φ.p ≤ t' := (div_le_iff₀' (by linarith)).2 hi
    simp [u, Frobenius.weightedDigits_apply_of_mem (mem1 lo hi), above_apply, not_lt.2 down]

include h in
theorem stair_orthogonal (ht : 0 < t) (le : t ≤ t') (le' : t' ≤ Φ.p * t)
    (hV : UniformMod Φ.basis (Φ.p ^ n) V) :
    ⟪red (ζ (stair κ s t t' n) V), red (ζ (stair κ s t' (Φ.p * t) n) V)⟫ ≤ 0 := by
  have eq (n) : stair κ s t' (Φ.p * t) n = φ.stairs ht (above κ s t') n (.replicate n 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [stair, ih, Frobenius.stairs, List.tail_replicate, Multiset.coe_replicate]
      congr 1
      funext k
      refine DigitProfile.ext fun j => Profile.ext fun μ => ?_
      change s * window _ _ _ j μ = _
      rw [Frobenius.weightedDigits_replicate_apply, window_apply, above_apply]
      simp only [Set.mem_Ioc]
      by_cases lt : t' < μ
      · simp [lt, le.trans_lt lt]
      · simp [lt]
  let M := Multiset.replicate n 0
  let u := φ.weightedDigits ht M ((n : ℝ≥0) • above κ s t')
  have mono := (h.isDroppable_stairs ht (γ := above κ s t') (r := n) (A := .replicate n 0) (n := n)
    (by simp)).pairing_mono (Φ.reducedPairing A) (a := u)
    (h.isDroppable ht (by simp [M])).hasWindowModulus (φ.stairs_le ht le_rfl) hV
    (Φ.isFinitelySupported_digitPoint (a := stair κ s t t' n) hV.isLocal)
  have central := add_central h (Φ.reducedPairing A) ht (M := M) (V := V) (a := stair κ s t t' n)
    (c := 0) (γ := (n : ℝ≥0) • above κ s t') (by simpa [M] using hV)
    (φ.eqOneOnSupport_periodDigits ht (fun k => (stair_supported _ _ k).mono le_rfl le_rfl le')
      (by simp [M])) (by simp [EqOneOnSupport]) fun k j μ ne => by
      obtain ⟨-, -, hi⟩ := stair_supported _ _ k ne
      simp [M, Frobenius.weightedDigits_replicate_apply, above_apply, not_lt.2 hi]
  rw [zero_add] at central
  rw [eq, ← reducedPairing_pair]
  exact mono.trans (central.le.trans (by simp [reducedPairing_pair, Φ.digitPoint_zero]))

include h in
theorem tight_red {ι : Type} [Fintype ι] (ht : 0 < t) {γ : ι → κ → Profile} {K : ι → Multiset ℕ}
    {K₀ M : Multiset ℕ} (le₀ : K₀ ≤ M) (le : ∀ i, K i ≤ M) (card : ∀ i, K₀.card = (K i).card)
    (small : ∀ i k, ∀ μ > t, γ i k μ ≤ μ) (apart : ∀ i i' k μ, i ≠ i' → γ i k μ ≠ 0 → γ i' k μ = 0)
    (total : ∑ i, γ i = s • 1) (hV : UniformMod Φ.basis (Φ.p ^ M.card) V) :
    red (ζ (∑ i, φ.weightedDigits ht (K i) (γ i)) V) =
      s • red (info A (coordMod Φ.basis (Φ.p ^ K₀.card) ∘ V)) := by
  classical
  have low : UniformMod Φ.basis (Φ.p ^ K₀.card) V :=
    hV.mono (pow_dvd_pow _ (Multiset.card_le_card le₀)) .rfl
  have covers {a} (ha : EqOneOnSupport (φ.periodDigits ht M) a) :
    HasWindowModulus Φ.p (Φ.p ^ M.card) a := hasWindowModulus_of_periodDigits ht le_rfl ha
  have claim (S : Finset ι) :
      EqOneOnSupport (φ.periodDigits ht M) (∑ i ∈ S, φ.weightedDigits ht (K i) (γ i)) ∧
      red (ζ (∑ i ∈ S, φ.weightedDigits ht (K i) (γ i)) V) =
        red (ζ (φ.weightedDigits ht K₀ (∑ i ∈ S, γ i)) V) := by
    induction S using Finset.induction with
    | empty => simp [EqOneOnSupport]
    | insert i S new ih =>
      obtain ⟨under, ih⟩ := ih
      have under' := φ.eqOneOnSupport_weightedDigits ht (le i) (γ i)
      have one := (h.samePairing_weightedDigits ht (le i) le₀ hV (card i) (small i)).red_eq
      have both := covers ((φ.eqOneOnSupport_weightedDigits ht le₀ (γ i)).add
        (φ.eqOneOnSupport_weightedDigits ht le₀ (∑ i ∈ S, γ i)))
      have kept₀ := (h.isCentral_weightedDigits ht K₀ (∑ i ∈ S, γ i)).preservesInner low
        (φ.eqOneOnSupport_weightedDigits ht le_rfl (γ i))
      have kept : Φ.PreservesInner (ζ (φ.weightedDigits ht (K i) (γ i)) V)
          (ζ (∑ i ∈ S, φ.weightedDigits ht (K i) (γ i)) V) := by
        rw [PreservesInner, one, ih, kept₀.inner_red_eq, both.inner_digitPoint_eq_profileInner hV,
          inner_eq_zero_of_disjoint]
        · exact (covers under').inner_digitPoint_nonneg hV
            (Φ.isFinitelySupported_digitPoint hV.isLocal)
        · intro k j μ ne
          rw [φ.weightedDigits_apply] at ne ⊢
          rw [Finset.sum_apply, Profile.sum_apply, Finset.sum_eq_zero, zero_mul]
          exact fun i' mem => apart i i' _ _ (fun eq => new (eq ▸ mem)) (left_ne_zero_of_mul ne)
      rw [Finset.sum_insert new, Finset.sum_insert new, map_add]
      refine ⟨under'.add under, ?_⟩
      rw [(covers (under'.add under)).digitPoint_add hV, both.digitPoint_add hV, kept.red_coneAdd,
        kept₀.red_coneAdd, one, ih]
  rw [(claim .univ).2, total, map_smul, φ.weightedDigits_one, Φ.digitPoint_smul, red_smul]
  exact congrArg _ ((φ.isWindowSum_periodDigits ht K₀).reducedDigitPoint_digitPoint low)

theorem full_of_red {α β : Type} (P : ResiduePoint (𝓞 F)) {V H : SampleSpace → κ → 𝓞 F}
    {E : SampleSpace → α} {Z : SampleSpace → β} (full : A.HasFullNorm a V)
    (reads : P.red (A.digitPoint a V) = s • P.red (info A E)) (joint : Uniform (pair E Z))
    (hH : H.FactorsThrough Z) (local_H : IsLocal H) : A.HasFullNorm a (V + H) := by
  obtain ⟨ϱ, le⟩ := exists_le_smul_one a
  have indep : Independent E Z := ⟨_, _, E, Z, joint, .rfl, .rfl⟩
  have zero : ⟪P.red (info A E), P.red (info A Z)⟫ = 0 := by
    have norms := congrArg (‖·‖ ^ 2) (P.red_info_pair (X := A) joint)
    simp only [P.norm_red, info_pair indep, norm_coneAdd_sq] at norms
    linarith [indep.inner_eq_zero (X := A) (dependsOnVar_info indep.left)
      (dependsOnVar_info indep.right)]
  have obtuse : ⟪A.digitPoint a V, ϱ • info A Z⟫ ≤ 0 := (P.inner_le_inner_red ..).trans (by
    simp [reads, red_smul, EuclideanCone.inner_smul_left, EuclideanCone.inner_smul_right, zero])
  have eq := full.digitPoint_add_coneAdd_of_absorbsTranslation
    (A.absorbsTranslation_info indep.right hH le) local_H obtuse
  have norms := congrArg (dist · (ϱ • info A Z)) eq
  simp only [dist_coneAdd_self] at norms
  exact (hasFullNorm_and_reduce_eq full.isCompactlySupported (full.isLocal.add local_H)
    (by rw [norms, full.norm_sq_eq])).1

include h in
theorem tight_full {ι : Type} [Fintype ι] (ht : 0 < t) {γ : ι → κ → Profile} {K : ι → Multiset ℕ}
    (card : ∀ i, (K i).card = n) (small : ∀ i k, ∀ μ > t, γ i k μ ≤ μ)
    (apart : ∀ i i' k μ, i ≠ i' → γ i k μ ≠ 0 → γ i' k μ = 0)
    (total : ∑ i, γ i = s • 1) (hV : UniformMod Φ.basis (Φ.p ^ n) V) :
    A.HasFullNorm (∑ i, φ.weightedDigits ht (K i) (γ i)) (Φ.hom ∘ V) := by
  obtain ⟨K₀, rfl⟩ : ∃ K₀ : Multiset ℕ, K₀.card = n := ⟨.replicate n 0, by simp⟩
  let M := K₀ + ∑ i, K i
  have le (i) : K i ≤ M :=
    (Finset.single_le_sum (fun _ _ => Multiset.zero_le _) (Finset.mem_univ i)).trans le_add_self
  obtain ⟨E, hE, fresh⟩ := hV.isLocal.exists_uniform_independent (κ → ZMod (Φ.p ^ M.card))
  let U := boxRep Φ.basis ∘ E
  have hU : UniformMod Φ.basis (Φ.p ^ M.card) U V := uniformMod_boxRep _ hE fresh
  let W := V + Φ.p ^ K₀.card • U
  have low : UniformMod Φ.basis (Φ.p ^ K₀.card) W E :=
    (hV.of_independent fresh.symm).add_smul_self hU.isLocal
  let π : R × R →+ κ → ZMod (Φ.p ^ M.card) :=
    (coordMod Φ.basis _).comp (AddMonoidHom.fst R R + Φ.p ^ K₀.card • AddMonoidHom.snd R R)
  have value (x y) : π (x, y) = coordMod Φ.basis _ (x + Φ.p ^ K₀.card • y) := rfl
  have uniform : Uniform (π ∘ pair V U) := hV.uniform_comp_pair hU
    (fun z => ⟨(boxRep Φ.basis z, 0), by rw [value, _root_.smul_zero, add_zero, coordMod_boxRep]⟩)
    (fun x => ⟨-x, by rw [AddMonoidHom.mem_ker, value, smul_neg, add_neg_cancel, map_zero]⟩)
    fun y => by rw [AddMonoidHom.mem_ker, value, zero_add, smul_comm, coordMod_smul_self]
  have hW : UniformMod Φ.basis (Φ.p ^ M.card) W :=
    ⟨low.isLocal, uniform, (low.isLocal.comp _).independent_unit⟩
  have under : EqOneOnSupport (φ.periodDigits ht M) (∑ i, φ.weightedDigits ht (K i) (γ i)) :=
    Finset.sum_induction _ _ (fun _ _ => .add) (by simp [EqOneOnSupport])
      fun i _ => φ.eqOneOnSupport_weightedDigits ht (le i) _
  have full := full_of_red (A := A) Φ.place
    (H := (fun z => -Φ.hom (Φ.p ^ K₀.card • boxRep Φ.basis z)) ∘ E)
    ((hasWindowModulus_of_periodDigits ht le_rfl under).hasFullNorm_hom hW)
    (tight_red h ht le_self_add le (fun i => (card i).symm) small apart total hW)
    (low.uniform_pair_of_factorsThrough hE .rfl) (.comp_left .rfl _) (fresh.left.comp _)
  convert full using 1
  funext o
  simp [W, U]

include h in
theorem residue_contact (ht : 0 < t) (hV : UniformMod Φ.basis (Φ.p ^ n) V) {r : ℕ} {t' : ℝ≥0}
    (inside : ∀ k, (a k).IsSupportedIn r t t') (short : t' ≤ Φ.p * t) (hr : r ≤ n)
    (hs : n * t' ≤ s) {y : A} [IsCentered y] (hy : IsFinitelySupported y)
    (absorbs : A.AbsorbsTranslation a (Φ.hom ∘ V) (A.reduce y)) :
    (n - r) * ∑ k, lebesgueWeight (a k) ≤
      Φ.pairing.pair y (s • info A (coordMod Φ.basis (Φ.p ^ n) ∘ V)) := by
  let γ (_ : κ) := Profile.ramp t'
  let e := φ.weightedDigits ht (.replicate r 0) γ
  let N : ℝ≥0 := (n - r : ℕ)
  let b := φ.weightedDigits ht (.replicate r 0) (N • γ)
  have value {k j μ} (ne : a k j μ ≠ 0) : (e k j μ : ℝ) = μ := by
    obtain ⟨lt, lower, upper⟩ := inside k ne
    simp [e, γ, φ.weightedDigits_replicate_apply, Profile.ramp, lt, lower, upper,
      upper.trans short, (ht.trans lower).le]
  have full : A.HasFullNorm b (Φ.hom ∘ V) :=
    (h.isDroppable ht (n := n) (by simpa)).hasWindowModulus.hasFullNorm_hom hV
  have small (k μ) (lt : μ > t) : γ k μ ≤ μ := by simp [γ, Profile.ramp, (ht.trans lt).le]
  have bounded : N • γ ≤ s • 1 := fun _ _ =>
    (mul_le_mul' (Nat.cast_le.2 (n.sub_le r)) (min_le_right ..)).trans (by simpa)
  calc _ = profileInner a b := by
        simp [b, N, profileInner, logInner_smul_right, Finset.mul_sum, hr,
          logInner_eq_lebesgueWeight fun _ _ => value, e]
    _ ≤ ⟪y, ζ b V⟫ := by
        grw [profileInner_comm, inner_comm,
          full.profileInner_le_inner absorbs fun k => (inside k).isCompactlySupported ht,
          ← full.reduce_digitPoint, A.isConeEmbedding_reduce.map_inner]
        rfl
    _ ≤ Φ.pairing.pair y (ζ b V) := Φ.pairing.inner_le_pairing ..
    _ ≤ _ := h.pairing_digitPoint_le_pairing_info ht small hV (by omega) bounded hy

include h in
theorem residue_contact_vector (ht : 0 < t) (hV : UniformMod Φ.basis (Φ.p ^ n) V) {r : ℕ} {t' : ℝ≥0}
    {b : DigitProfile} (inside : b.IsSupportedIn r t t') (short : t' ≤ Φ.p * t) (hr : r ≤ n)
    (hs : n * t' ≤ s) {ι : Type} [Fintype ι] [DecidableEq ι] {W : SampleSpace → ι → 𝓞 F}
    (full : A.HasFullNorm (fun _ => b) W) (T : (ι → 𝓞 F) →ₗ[𝓞 F] κ → 𝓞 F)
    (eq : T ∘ W = Φ.hom ∘ V) :
    (n - r) * ∑ _ : κ, lebesgueWeight b ≤ Φ.pairing.pair (A.digitPoint (fun _ => b) W)
      (s • info A (coordMod Φ.basis (Φ.p ^ n) ∘ V)) :=
  residue_contact h ht hV (fun _ => inside) short hr hs
    (dependsOnVar_digitPoint.isFinitelySupported full.isLocal)
    (eq ▸ full.absorbsTranslation.comp T fun _ _ _ => le_rfl)

theorem fermat (P : ResiduePoint (𝓞 F)) {e : ℕ} (he : e = P.ideal.ord (P.p : F))
    {V : SampleSpace → κ → ℤ} (ht : 0 < t) (hs : s ≤ t) (le : t ≤ t') (le' : t' ≤ P.p * t)
    (hV : UniformMod (Pi.basisFun ℤ κ) (P.p ^ (n + n)) V) (y : A) :
    (limitLatticePairing P.ideal).pair y
        ((e : ℝ≥0) • A.digitPoint (stair κ s t t' n) fun o k => (V o k : 𝓞 F)) =
      (limitLatticePairing P.ideal).pair y
        ((e : ℝ≥0) • A.digitPoint (stair κ s (P.p * t) (P.p * t') n) fun o k => (V o k : 𝓞 F)) := by
  obtain rfl | ne := eq_or_ne e 0
  · simp only [Nat.cast_zero, EuclideanCone.zero_smul]
  have hε : (e : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 ne
  have same := stair_frobenius (A := A) (Φ := ⟨.intCoordinates F κ, P, Pi.basisFun ℤ κ⟩) hε
    (by simp [← he]) (isFrobenius_intCoordinates P) ht hs le le' hV y
  rw [scaledPairing_pair, scaledPairing_pair] at same
  exact mul_left_cancel₀ (by simpa using ne) same

end FontaineMazurTheory.Gaussian
