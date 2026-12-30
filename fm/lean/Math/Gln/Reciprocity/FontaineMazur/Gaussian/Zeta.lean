import Gln.Reciprocity.FontaineMazur.Gaussian.Full
import Gln.Reciprocity.FontaineMazur.Gaussian.BoxCarries

noncomputable section

open Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP DigitProfile FiltrationCone
  LatticeBox HeightUpperBound FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Gaussian

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {D D' : ℝ → ℝ} {a b : ℝ → ℝ → ℝ}
  {V : Vec} {z c : ℝ} {A : Index → ℕ} {E S : ∀ i : Index, SampleSpace → Fin i.m → ZMod (A i)} {p : ℕ}

theorem Fits.mono (h : Fits z D) (step : IsStep D') (nonneg : 0 ≤ D') (le : D' ≤ D) : Fits z D' :=
  ⟨step, nonneg, h.fold_le.imp fun _ hp =>
    ⟨hp.1, fun u => (fold_mono step.regular h.isStep.regular le hp.1.two_le u).trans (hp.2 u)⟩⟩

theorem IsSide.tendsto_entropy (hA : IsSide z A) (hE : ∀ i, Uniform (E i)) :
    Tendsto (fun i => entropy (E i) / (i.m * i.N)) stages (𝓝 z) :=
  hA.tendsto.congr fun i => by simp [entropy_eq_card_mul_log (hE i), mul_div_mul_left, i.m_pos.ne']

variable (X) in
theorem IsSide.rep_info (hA : IsSide z A) (hE : ∀ i, Uniform (E i)) :
    Rep (fun i => info X (E i)) (information X (box E)) := by
  simp only [information, box, info_comp_of_injective leastResidue_injective]
  exact rep_of_tendsto (fun i => (norm_info_sq (hE i).isLocal).le) (hA.tendsto_entropy hE)

theorem HasSize.norm_information_sq (h : HasSize z V) : ‖information X V‖ ^ 2 = z := by
  obtain ⟨A, hA, E, hE, near⟩ := h
  have := (hA.rep_info X hE).tendsto_inner (hA.rep_info X hE)
  simp only [inner_self, norm_info_sq (hE _).isLocal] at this
  rw [near.information_eq]
  exact tendsto_nhds_unique this (hA.tendsto_entropy hE)

theorem HasSize.heightAtMost_information (h : HasSize z V) : HeightAtMost (information X V) 0 := by
  obtain ⟨A, hA, E, hE, near⟩ := h
  rw [near.information_eq]
  exact (hA.rep_info X hE).heightAtMost_zero (.of_forall fun _ => inferInstance)
    (.of_forall fun _ => heightLE_info_zero _)

theorem dependsOnVar_digit_box (α : DigitProfile) (i : Index) : DependsOnVar (digit X α (box E i)) (E i) :=
  dependsOnVar_digitPoint.mono fun _ _ eq => by simp only [box, Function.comp_apply, eq]

variable (X) in
theorem HasSize.exists_isFull (h : HasSize z V) (hD : Fits z D) : ∃ A, IsSide z A ∧
    ∃ E : ∀ i : Index, SampleSpace → Fin i.m → ZMod (A i),
      (∀ i, Uniform (E i)) ∧ Near V (box E) ∧ IsFull X D (box E) := by
  obtain ⟨p, hp, le⟩ := hD.fold_le
  obtain ⟨E, hE, near⟩ := h.exists_box (isSide_pow hp h.nonneg)
  exact ⟨_, isSide_pow hp h.nonneg, E, hE, near, isFull_of_fold hD.isStep hD.nonneg hp le
    (.of_forall fun i => uniformMod_leastResidue dvd_rfl (hE i))⟩

theorem HasSize.inner_zeta (h : HasSize z V) (hD : Fits z D) (ha : Under D a) (hb : Under D b) :
    ⟪zeta X V a, zeta X V b⟫ = mass (a * b) := by
  obtain ⟨A, -, E, -, near, full⟩ := h.exists_isFull X hD
  rw [near.zeta_eq ha, near.zeta_eq hb, full.inner_zeta ha hb]

theorem HasSize.zeta_add (h : HasSize z V) (hD : Fits z D) (ha : Under D a) (hb : Under D b) :
    zeta X V (a + b) = zeta X V a ∔ zeta X V b := by
  obtain ⟨A, -, E, -, near, full⟩ := h.exists_isFull X hD
  rw [near.zeta_eq ha, near.zeta_eq hb, near.zeta_eq (ha.add hb), full.zeta_add ha hb]

theorem HasSize.tendsto_zeta (h : HasSize z V) (hD : Fits z D) {ι : Type*} {l : Filter ι}
    {b : ι → ℝ → ℝ → ℝ} {ε : ι → ℝ} (ha : Under D a) (small : Tendsto ε l (𝓝 0))
    (hb : ∀ᶠ k in l, Under D (b k) ∧ ∀ j > 0, ∀ u, |b k j u - a j u| ≤ ε k) :
    Tendsto (fun k => zeta X V (b k)) l (𝓝 (zeta X V a)) := by
  obtain ⟨A, -, E, -, near, full⟩ := h.exists_isFull X hD
  have lim := ((small.pow 2).mul_const (mass (count D))).sqrt
  rw [zero_pow two_ne_zero, zero_mul, Real.sqrt_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (hb.mono fun k hb => Real.le_sqrt_of_sq_le ?_) lim
  rw [near.zeta_eq ha, near.zeta_eq hb.1]
  exact full.dist_zeta_sq_le hb.1 ha hb.2

theorem HasSize.inner_zeta_information (h : HasSize z V) (hD : Fits z D) (ha : Under D a) :
    ⟪zeta X V a, information X V⟫ = mass a := by
  obtain ⟨A, hA, E, hE, near, full⟩ := h.exists_isFull X hD
  rw [near.zeta_eq ha, near.information_eq]
  exact tendsto_nhds_unique_of_eventuallyEq ((ha.rep X _).tendsto_inner (hA.rep_info X hE))
    ha.tendsto_profileMass <| (full.full ha).mono fun i h => congrArg (· / _) <|
      h.inner_digitPoint_info (hE i) fun _ _ eq => by simp only [box, Function.comp_apply, eq]

theorem HasSize.inner_count_information (h : HasSize z V) (hD : Fits z D) :
    ⟪zeta X V (count D), information X V⟫ = deg D := by
  rw [h.inner_zeta_information hD (under_count hD.isStep), mass_count hD.isStep hD.nonneg]

theorem HasSize.inner_count_of_le (h : HasSize z V) (hD : Fits z D) (hD' : Fits z D') (le : D' ≤ D) :
    ⟪zeta X V (count D'), zeta X V (count D)⟫ = deg D' := by
  have under := (under_count hD'.isStep).mono hD.isStep le
  rw [h.inner_zeta hD under (under_count hD.isStep), under.mass_mul_count, mass_count hD'.isStep hD'.nonneg]

theorem HasSize.norm_count_sq (h : HasSize z V) (hD : Fits z D) : ‖zeta X V (count D)‖ ^ 2 = deg D := by
  rw [← inner_self, h.inner_count_of_le hD hD le_rfl]

theorem HasSize.zeta_eq_information (h : HasSize z V) (hD : Fits z D) (eq : deg D = z) :
    zeta X V (count D) = information X V := by
  apply eq_of_norm_sq_add_norm_sq_le_two_mul_inner
  rw [h.norm_count_sq hD, h.norm_information_sq, h.inner_count_information hD]
  linarith

theorem HasSize.inner_zeta_nonneg_of_rep (h : HasSize z V) (hD : Fits z D) (ha : Under D a)
    {y : Index → X} {η : Cone X} (hy : Rep y η) [∀ i, IsCentered (y i)]
    (finite : ∀ i, IsFinitelySupported (y i)) : 0 ≤ ⟪η, zeta X V a⟫ := by
  obtain ⟨A, -, E, -, near, full⟩ := h.exists_isFull X hD
  rw [near.zeta_eq ha]
  exact hy.inner_nonneg (ha.rep X _) ((full.full ha).mono fun i h => h.inner_digitPoint_nonneg (finite i))

theorem HasSize.inner_zeta_nonneg (h : HasSize z V) (hD : Fits z D) (ha : Under D a) (hb : Under D' b) :
    0 ≤ ⟪zeta X V b, zeta X V a⟫ := by
  obtain ⟨A, -, E, hE, near⟩ := id h
  rw [near.zeta_eq hb]
  exact h.inner_zeta_nonneg_of_rep hD ha (hb.rep X _) fun i =>
    (dependsOnVar_digit_box _ i).isFinitelySupported (hE i).isLocal

theorem centred_of_isOppositeInfo {α : Type} {Z : SampleSpace → α} {o : X} (h : IsOppositeInfo Z o) :
    IsCentered o := by
  obtain ⟨g, I, -, rfl⟩ := h
  infer_instance

variable (X) in
theorem HasSize.exists_opposite_information (h : HasSize z V) : ∃ o, HeightAtMost o 0 ∧
    IsOpposite (information X V) o ∧ ∀ {D a}, Under D a → Splits (information X V) o (zeta X V a) := by
  obtain ⟨A, hA, E, hE, near⟩ := h
  choose o ho using fun i => (hE i).exists_isOppositeInfo X
  have hI := hA.rep_info X hE
  have rep := hI.of_norm_le (y := o) (.of_forall fun i => (ho i).isOpposite.norm_eq.le)
  rw [near.information_eq]
  refine ⟨_, rep.heightAtMost_zero (.of_forall fun i => centred_of_isOppositeInfo (ho i))
    (.of_forall fun i => (ho i).heightLE), hI.isOpposite rep (.of_forall fun i => (ho i).isOpposite),
    fun ha => ?_⟩
  rw [near.zeta_eq ha]
  exact hI.splits rep (ha.rep X _) (.of_forall fun i => (ho i).splits (dependsOnVar_digit_box _ i))

theorem dist_le_dist_coneAdd_info {α β : Type} {Z : SampleSpace → α} {S S' : SampleSpace → β}
    (h : Uniform (pair Z S)) (h' : Uniform (pair Z S')) (eq : info X (pair Z S') = info X (pair Z S))
    {x y : X} [IsCentered x] [IsCentered y] (hx : DependsOnVar x Z) (hy : DependsOnVar y Z) :
    dist x y ≤ dist (x ∔ info X S) (y ∔ info X S') := by
  have key {S : SampleSpace → β} (h : Uniform (pair Z S)) {x : X} [IsCentered x] (hx : DependsOnVar x Z) :
      x ∔ info X S ∔ info X Z = x ∔ info X (pair Z S) := by
    have hS := dependsOnVar_info (X := X) h.snd.isLocal
    have hZ := dependsOnVar_info (X := X) h.fst.isLocal
    rw [info_pair h.independent, h.independent.coneAdd_right_comm hx hS hZ, coneAdd_comm x,
      ← h.independent.coneAdd_right_comm hZ hS hx, coneAdd_comm x]
  obtain ⟨o, ho⟩ := h.exists_isOppositeInfo X
  refine le_trans ?_ (dist_coneAdd_right_le _ _ (info X Z))
  rw [key h hx, key h' hy, eq, (ho.splits (hx.mono (factorsThrough_pair_left ..))).dist_coneAdd
    ho.isOpposite (ho.splits (hy.mono (factorsThrough_pair_left ..)))]

theorem IsFull.zeta_add_coneAdd_information (full : IsFull X D (box E)) (hD : IsStep D) (hA : IsSide z A)
    (h : ∀ i, Uniform (pair (E i) (S i))) : zeta X (box (E + S)) (count D) ∔ information X (box S) =
      zeta X (box E) (count D) ∔ information X (box S) := by
  have hI := hA.rep_info X fun i => (h i).snd
  rw [(near_box_add hA.pos h).zeta_eq (under_count hD)]
  refine (((under_count hD).rep X _).coneAdd hI).unique (((under_count hD).rep X _).coneAdd hI)
    (full.mono fun i full => ?_)
  have := full.digitPoint_add_coneAdd_info (Z := S i) (V' := fun o k => (box S i o k : 𝓞 F)) (ϱ := 1)
    ((h i).independent.comp_left fun x k => (leastResidue x k : 𝓞 F))
    (fun _ _ eq => by simp only [box, Function.comp_apply, eq])
    fun _ => by simpa using atDigits_count_le_one hD i.N_pos
  rw [one_smul] at this
  simp only [digit, Pi.add_apply, Int.cast_add]
  exact this

theorem HasSize.le_inner_count (h : HasSize z V) (hp : p.Prime) (hD : Fits z D) (hD' : Fits z D')
    (le : ∀ u, fold p D u ≤ z / Real.log p) (le' : ∀ u, fold p D' u ≤ z / Real.log p) :
    deg D + deg D' - z ≤ ⟪zeta X V (count D), zeta X V (count D')⟫ := by
  have hA := isSide_pow hp h.nonneg
  obtain ⟨E, hE, near⟩ := h.exists_box hA
  have : NeZero p := ⟨hp.ne_zero⟩
  choose S hS fresh using fun i : Index =>
    (hE i).isLocal.exists_uniform_independent (Fin i.m → ZMod (p ^ ⌊z / Real.log p * i.N⌋₊))
  have ES (i) : Uniform (pair (E i) (S i)) := uniform_pair_iff.2 ⟨hE i, hS i, (fresh i).symm⟩
  obtain ⟨T, rfl⟩ : ∃ T, E = T + S := ⟨E - S, by simp⟩
  have TS (i) : Uniform (pair (T i) (S i)) := by
    convert (ES i).shear (- ·) using 2
    ext; simp
  have ET (i) : Uniform (pair ((T + S) i) (T i)) := add_comm S T ▸ (TS i).swap.shear id
  have hT (i) := (TS i).fst
  have IS := hA.rep_info X hS
  have IT := hA.rep_info X hT
  have x := (under_count hD.isStep).rep X
  have y := (under_count hD'.isStep).rep X
  have key := le_of_tendsto_of_tendsto' ((x (box (T + S))).tendsto_dist (y (box (T + S))))
    (((x _).coneAdd IS).tendsto_dist ((y _).coneAdd IT)) fun i => div_le_div_of_nonneg_right
      (dist_le_dist_coneAdd_info (ES i) (ET i)
        (info_congr (fun o o' eq => by simp only [pair, Pi.add_apply, Prod.mk.injEq] at eq ⊢; grind)
          fun o o' eq => by simp only [pair, Pi.add_apply, Prod.mk.injEq] at eq ⊢; grind)
        (dependsOnVar_digit_box _ i) (dependsOnVar_digit_box _ i)) i.unit.coe_nonneg
  have first := (isFull_of_fold (X := X) (V := box T) hD.isStep hD.nonneg hp le (.of_forall fun i =>
    uniformMod_leastResidue dvd_rfl (hT i))).zeta_add_coneAdd_information hD.isStep hA TS
  have second := (isFull_of_fold (X := X) (V := box S) hD'.isStep hD'.nonneg hp le' (.of_forall fun i =>
    uniformMod_leastResidue dvd_rfl (hS i))).zeta_add_coneAdd_information hD'.isStep hA fun i => (TS i).swap
  rw [add_comm] at second
  rw [first, second, ← near.zeta_eq (under_count hD.isStep), ← near.zeta_eq (under_count hD'.isStep)] at key
  have orth {u v : Index → X} {ξ η} (hu : Rep u ξ) (hv : Rep v η) [∀ i, IsCentered (u i)]
      [∀ i, IsCentered (v i)] (onT : ∀ i, DependsOnVar (u i) (T i)) (onS : ∀ i, DependsOnVar (v i) (S i)) :
      ⟪ξ, η⟫ = 0 ∧ ⟪η, ξ⟫ = 0 := by
    simpa [fun i => (TS i).independent.inner_eq_zero (onT i) (onS i), inner_comm η, eq_comm (a := (0 : ℝ))]
      using hu.tendsto_inner hv
  have onS (i) := dependsOnVar_info (X := X) (hS i).isLocal
  have onT (i) := dependsOnVar_info (X := X) (hT i).isLocal
  have sq := pow_le_pow_left₀ dist_nonneg key 2
  simp only [dist_sq_eq, norm_coneAdd_sq] at sq
  grw [← le_inner_coneAdd_coneAdd] at sq
  simp only [orth (x _) IS (dependsOnVar_digit_box _ ·) onS, orth IT (y _) onT (dependsOnVar_digit_box _ ·),
    orth IT IS onT onS, orth (x _) (y _) (dependsOnVar_digit_box _ ·) (dependsOnVar_digit_box _ ·),
    h.norm_count_sq hD, h.norm_count_sq hD', (hA.hasSize hT).norm_count_sq hD,
    (hA.hasSize hS).norm_count_sq hD', (hA.hasSize hT).norm_information_sq,
    (hA.hasSize hS).norm_information_sq, (hA.hasSize hT).inner_count_information hD,
    (inner_comm ..).trans ((hA.hasSize hS).inner_count_information (X := X) hD')] at sq
  linarith

end FontaineMazurTheory.Gaussian
