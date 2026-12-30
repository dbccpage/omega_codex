import Gln.Reciprocity.FontaineMazur.Zeros.FarGround.Basic
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Integral

noncomputable section

open MeasureTheory Real Set Topology MetricLattice
open Filter hiding map_sup map_inf map_top map_bot

namespace FontaineMazurTheory.Zeros.Far

open Cover Bundle

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {E : Bundle Λ} [IsSpace E] {Q : Form K}
  {c : Chart Λ (volume : Measure (Pt K))} {old far : (Pt K → ℝ) → E.Sub} {D D' F ψ : Pt K → ℝ}
  {S S' T T' U U' Y Z Z' : E.Sub} {δ : Λ} {a b s ε η : ℝ}

section Product

variable (t : Tensor E E E)

theorem val_cross (S T : E.Sub) : val (t.left S ⊔ t.right T) = val S + val T - val S * val T := by
  have := val_sup_add_val_inf (t.left S) (t.right T)
  rw [t.val_inf, t.val_left, t.val_right, IsSpace.dim_eq] at this
  linarith

theorem cross_inf_cross (S S' T : E.Sub) :
    t.left (S ⊓ S') ⊔ t.right T = (t.left S ⊔ t.right T) ⊓ (t.left S' ⊔ t.right T) := by
  refine eq_of_le_of_val_le (by rw [map_inf]; exact le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _)) ?_
  have := val_sup_add_val_inf (t.left S ⊔ t.right T) (t.left S' ⊔ t.right T)
  rw [← sup_sup_distrib_right, ← map_sup, val_cross, val_cross, val_cross] at this
  rw [val_cross]
  have m := val_sup_add_val_inf S S'
  linarith [congrArg (· * val T) m]

theorem degGE_left_sup_right (hS : S.DegGE 0) (hT : T.DegGE 0) : (t.left S ⊔ t.right T).DegGE 0 :=
  ((t.leftEmbedding IsSpace.dim_eq).degGE_sub hS).sup_zero ((t.rightEmbedding IsSpace.dim_eq).degGE_sub hT)

theorem red_cross_le (hδ : 0 ≤ δ) (hS : S.red δ ≤ S'.red δ) (hT : T.red δ ≤ T'.red δ) :
    (t.left S ⊔ t.right T).red δ ≤ (t.left S' ⊔ t.right T').red δ := by
  rw [t.red_sup hδ, t.red_sup hδ]
  exact sup_le_sup ((t.leftEmbedding IsSpace.dim_eq).red_sub_le.2 hS) ((t.rightEmbedding IsSpace.dim_eq).red_sub_le.2 hT)

theorem slopesLE_cross (hS : SlopesLE Sub.deg S ⊤ a) (hT : SlopesLE Sub.deg T' T b) :
    SlopesLE Sub.deg (t.left S ⊔ t.right T') (t.left S ⊔ t.right T) (a + b) := by
  have p : SlopesLE Sub.deg _ _ _ := t.slopesLE hS hT
  simp only [map_top, top_inf_eq] at p
  have fA := t.finDeg_left hS.finDeg_left
  have le : t.right T' ≤ t.right T := OrderHomClass.mono _ hT.le
  refine ⟨sup_le_sup_left le _, fA.sup (t.finDeg_right hT.finDeg_left), fA.sup p.finDeg_right, fun {X} hX h₁ h₂ => ?_⟩
  have b₁ := p.bound (hX.inf p.finDeg_right) (le_inf ((sup_le_sup_right inf_le_left _).trans h₁) p.le) inf_le_right
  have s₁ := Morphism.refl Sub.deg ⊤ ⊥ hX p.finDeg_right le_top bot_le
  have s₂ := Morphism.refl Sub.deg ⊤ ⊥ fA p.finDeg_left le_top bot_le
  have v₁ := val_sup_add_val_inf X (t.right T)
  have v₂ := val_sup_add_val_inf (t.left S) (t.left S ⊓ t.right T ⊔ t.right T')
  have v₃ := val_sup_add_val_inf (t.left S) (t.right T)
  have m := t.lat_deg_sup E.o E.o hS.finDeg_left hT.finDeg_right
  simp only [t.lat_o, Lat.deg, Lat.vol, sub_self, val_o, add_zero] at m
  have e₁ : X ⊔ t.right T = t.left S ⊔ t.right T :=
    le_antisymm (sup_le h₂ le_sup_right) (sup_le_sup_right (le_sup_left.trans h₁) _)
  have e₂ : t.left S ⊔ (t.left S ⊓ t.right T ⊔ t.right T') = t.left S ⊔ t.right T' := by rw [← sup_assoc, sup_inf_self]
  have e₃ : t.left S ⊓ (t.left S ⊓ t.right T ⊔ t.right T') = t.left S ⊓ t.right T :=
    le_antisymm (inf_le_inf_left _ p.le) (le_inf inf_le_left le_sup_left)
  rw [e₁] at s₁ v₁
  rw [e₂, e₃] at s₂ v₂
  rw [show val X - val (t.left S ⊔ t.right T') = val (X ⊓ t.right T) - val (t.left S ⊓ t.right T ⊔ t.right T') by linarith]
  linarith

end Product

theorem red_sup_le_of_neutral {A : E.Lat} (hδ : 0 ≤ δ) (hS : S.DegGE 0) (hT : T.DegGE 0) (h : S.red δ ≤ A) (h' : T.red δ ≤ A) :
    (S ⊔ T).red δ ≤ A := by
  rw [(contact_eq_zero_iff_sup hδ).1 (contact_eq_zero_of_degGE hδ hS hT)]; exact sup_le h h'

omit [IsSpace E] in
theorem val_le_of_red_depth (hF : IsBump F) (pos : 0 < deg F) (h : S.red (c F) ≤ T.red (c F)) : val S ≤ val T := by
  have := val_mono h
  rw [Sub.val_red (depth_nonneg c hF), Sub.val_red (depth_nonneg c hF), size_depth c hF] at this
  nlinarith

theorem val_le_one' (S : E.Sub) : val S ≤ 1 := (val_mono le_top).trans (IsSpace.dim_eq (W := E)).le

theorem thinAt_left (h : ThinAt η 1 ψ) (y : Pt K) : ThinAt η y (left y ψ) := fun z hz =>
  (h _ hz).imp_left fun le => by rwa [← dist_mul_left y⁻¹, inv_mul_cancel]

def Values (t : Tensor E E E) (far : (Pt K → ℝ) → E.Sub) (U Y : E.Sub) : Prop :=
  ∀ᶠ Δ in thin K, IsTest Δ → U ≤ t.left (far Δ) ⊔ t.right Y

variable (c) in
def Vanishes (t : Tensor E E E) (far : (Pt K → ℝ) → E.Sub) (U Z : E.Sub) (D : Pt K → ℝ) : Prop :=
  ∀ ε > 0, ∃ F, IsBump F ∧ F ≤ D ∧ deg D ≤ deg F + ε ∧
    ∀ᶠ Δ in thin K, IsTest Δ → U.red (c F) ≤ (t.left (far Δ) ⊔ t.right Z).red (c F)

variable (c) in
def HasNearlyNeutralFibres (Z : E.Sub) : Prop :=
  ∀ ε > 0, ∃ η > 0, ∀ y, ∃ Z' : E.Sub, Z'.DegGE 0 ∧ val Z ≤ val Z' + ε ∧
    ∀ f, IsBump f → ThinAt η 1 f → Z'.red (c (left y f)) ≤ Z.red (c (left y f))

variable {t : Tensor E E E}

section

omit [IsSpace E]

theorem Values.mono (v : Values t far U Y) (le : U' ≤ U) : Values t far U' Y :=
  Eventually.mono v fun _ h test => le.trans (h test)

theorem Values.of_hasValues (v : HasValues (fun D => t.left (far D)) U (t.right Y)) : Values t far U Y := by
  obtain ⟨η, pos, v⟩ := v
  filter_upwards [eventually_thinAt pos, thin_isBump, thin_admissible (by norm_num : (0 : ℝ) < 2⁻¹)] with Δ thin bump adm test
  exact v Δ ⟨⟨test, bump.1⟩, adm⟩ thin

theorem Vanishes.mono (v : Vanishes c t far U Z D) (le : U' ≤ U) : Vanishes c t far U' Z D := fun ε pos =>
  let ⟨F, hF, below, near, ev⟩ := v ε pos
  ⟨F, hF, below, near, ev.mono fun _ h test => (Sub.red_mono le _).trans (h test)⟩

theorem Vanishes.sup (v : Vanishes c t far U Z D) (v' : Vanishes c t far U Z D') (hD : IsBump D) (hD' : IsBump D')
    (apart : D ⊓ D' ≤ 0) : Vanishes c t far U Z (D ⊔ D') := fun ε pos => by
  obtain ⟨F, hF, below, near, ev⟩ := v _ (half_pos pos)
  obtain ⟨F', hF', below', near', ev'⟩ := v' _ (half_pos pos)
  refine ⟨_, hF.sup hF', sup_le_sup below below', ?_, ?_⟩
  · rw [deg_sup_of_apart hD hD' apart, deg_sup_of_apart hF hF' ((inf_le_inf below below').trans apart)]; linarith
  · filter_upwards [ev, ev'] with Δ a b test
    rw [c.map_sup hF.integrable hF'.integrable]
    exact Sub.red_le_depth_sup (a test) (b test)

end

namespace IsFar

variable (h : IsFar c Q old far)
include h

theorem hasOldFibres (hF : IsSlight F) : HasNearlyNeutralFibres c (far F) := fun ε pos => by
  have bump := hF.1.isBump
  obtain ⟨F₁, h₁, -, -, near, -, θ, hθ, above⟩ := bump.exists_test_above pos
  obtain ⟨R, -, lives⟩ := bump.exists_livesNear
  refine ⟨min θ (θ * exp (-R)), by positivity, fun y => ⟨old (left y F₁), h.degGE _,
    h.roch_far.val_le h.riemannRoch_copy bump.isDivisor (h₁.left y).isDivisor pos.le (by simpa), fun f hf thin => ?_⟩⟩
  have := h.up (h₁.left y).isBump .zero bump (by simpa using admissible_one hF) (hf.left y) fun z u hz hu => by
    obtain ⟨close, low⟩ := thin _ hz.ne'
    have a := above u (y⁻¹ * z * u) hu.ne' (by
      have := dist_mul_right (y⁻¹ * z) 1 u
      rw [one_mul] at this
      exact this.trans_le (close.trans (min_le_left _ _)))
    have b : f (y⁻¹ * z) / u.freq ≤ θ := (div_le_iff₀ u.frequency_pos₂).2 <| (low.trans (min_le_right _ _)).trans <|
      mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [(abs_le.1 (lives u hu.ne')).1])) hθ.le
    simp only [left_apply, ← mul_assoc]
    linarith
  simpa [h.roch_far.zero] using this

variable (t) in
theorem vanishes (hD : IsBump D) (le : Z'.red (c D) ≤ Z.red (c D)) :
    Vanishes c t far (t.left (old D) ⊔ t.right Z') Z D := fun ε pos => by
  obtain ⟨f, hf, below, near, η, hη, up⟩ := h.exists_up hD 1 pos
  have below : f ≤ D := by simpa using below
  refine ⟨f, hf, below, by simpa using near, ?_⟩
  filter_upwards [eventually_thinAt hη, thin_isBump, thin_admissible one_pos] with Δ thin bump adm _
  exact red_cross_le t (depth_nonneg c hf) (by simpa [h.roch_far.zero] using up .zero bump (by simpa) thin)
    (Sub.red_le_of_depth_le le (c.mono hf.integrable hD.integrable below))

theorem values_harderNarasimhanStep (van : Vanishes c t far U Z D) (v : Values t far U Y) (hU : U.DegGE 0) (fin : FinLE Z Y)
    (lt : s < deg D - 1) : Values t far U (harderNarasimhanStep Sub.deg Z Y s) := by
  have pos : 0 < (deg D - 1 - s) / 3 := by linarith
  obtain ⟨F, hF, -, near, ev⟩ := van _ pos
  filter_upwards [ev, v, h.eventually_slopesLE pos] with Δ red le slopes test
  refine (Morphism.of_red_le (depth_nonneg c hF) ((red test).trans
    (Sub.red_mono (sup_le_sup_left (OrderHomClass.mono t.right (le_harderNarasimhanStep fin)) _) _))).le_of_lt (a := 0)
    ⟨bot_le, .bot, hU.1, fun hX _ _ => by linarith [IsNeutral.deg_nonpos hX, hU.2]⟩
    (slopesLE_cross t (slopes test) (slopesLE_harderNarasimhanStep _ fin s)) bot_le (le test) ?_
  rw [size_depth c hF]; linarith

theorem exists_red_le (v : Values t far U Y) (pos : 0 < η) : ∃ ψ f, IsBump ψ ∧ IsBump f ∧ 0 < deg ψ ∧ 0 < deg f ∧
    ThinAt η 1 ψ ∧ ThinAt η 1 f ∧
    ∀ y, U.red (c (left y f)) ≤ (t.left (old (left y ψ)) ⊔ t.right Y).red (c (left y f)) := by
  obtain ⟨Δ, hΔ, le, dpos, thin⟩ :=
    (frequently_thin_isTestDivisor.and_eventually (Eventually.and v (thin_deg_pos.and (eventually_thinAt pos)))).exists
  obtain ⟨ψ, hψ, below, near, η', pos', fits⟩ := exists_fits hΔ.isBump (half_pos dpos)
  obtain ⟨f, hf, fpos, t₁, t₂⟩ :=
    ((thin_isBump (K := K)).and (thin_deg_pos.and ((eventually_thinAt pos).and (eventually_thinAt pos')))).exists
  exact ⟨ψ, f, hψ.isBump, hf, by linarith, fpos, thinAt_of_le thin hψ.nonneg below, t₁, fun y =>
    (Sub.red_mono (le hΔ.1) _).trans (red_cross_le t (depth_nonneg c (hf.left y))
      (h.red_far_le (hψ.left y).isBump hΔ.isBump (hf.left y) (fits y _ (thinAt_left t₂ y))) le_rfl)⟩

theorem exists_condition (v : Values t far U Y) (hU : U.DegGE 0) (le : Z ≤ Y) (fibres : HasNearlyNeutralFibres c Z) (pos : 0 < ε) :
    ∃ ψ, IsBump ψ ∧ 0 < deg ψ ∧ ∀ χ, IsBump χ → χ ≤ ψ → ∀ y, ∃ C : E.Sub, C.DegGE 0 ∧
      Vanishes c t far C Z (left y χ) ∧ relVal U C ≤ deg χ * (val Y - val Z + ε) := by
  obtain ⟨η, hη, fibres⟩ := fibres ε pos
  obtain ⟨ψ, f, hψ, hf, ψpos, fpos, t₁, t₂, red⟩ := h.exists_red_le v hη
  refine ⟨ψ, hψ, ψpos, fun χ hχ below y => ?_⟩
  obtain ⟨Z', hZ', near, inside⟩ := fibres y
  have hC := degGE_left_sup_right t (h.degGE (left y χ)) hZ'
  have hδ := depth_nonneg c (hf.left y)
  refine ⟨_, hC, h.vanishes t (hχ.left y) (inside χ hχ (thinAt_of_le t₁ hχ.nonneg below)), ?_⟩
  have bound := val_le_of_red_depth (hf.left y) (by simpa) <| red_sup_le_of_neutral hδ hU hC
    ((red y).trans (red_cross_le t hδ (Sub.red_mono
      (h.riemannRoch_copy.anti (hχ.left y).isDivisor (hψ.left y).isDivisor (left_mono y below)) _) le_rfl))
    (red_cross_le t hδ le_rfl ((inside f hf t₂).trans (Sub.red_mono le _)))
  have low : 1 - deg χ ≤ val (old (left y χ)) := by rw [h.riemannRoch_copy.val_eq (hχ.left y).isDivisor, deg_left]; exact le_max_left _ _
  rw [val_cross] at bound
  rw [relVal_eq_val_sup_sub, val_cross]
  nlinarith [mul_nonneg (sub_nonneg.2 (val_le_one' (old (left y χ)))) (sub_nonneg.2 near),
    mul_nonneg (sub_nonneg.2 low) (add_nonneg (sub_nonneg.2 (val_mono le)) pos.le)]

theorem exists_batch (van : Vanishes c t far U Z D) (hD : IsBump D) (v : Values t far U Y) (hU : U.DegGE 0) (le : Z ≤ Y)
    (fibres : HasNearlyNeutralFibres c Z) (hb : 0 < b) (pos : 0 < ε) : ∃ U' D', U' ≤ U ∧ U'.DegGE 0 ∧ IsBump D' ∧
      deg D' = deg D + b ∧ Vanishes c t far U' Z D' ∧ val U - val U' ≤ b * (val Y - val Z + ε) := by
  obtain ⟨ψ, hψ, ψpos, cond⟩ := h.exists_condition v hU le fibres pos
  obtain ⟨n, χ, hχ, below, rfl⟩ : ∃ (n : ℕ) (χ : Pt K → ℝ), IsBump χ ∧ χ ≤ ψ ∧ b = n * deg χ := by
    obtain ⟨n, hn⟩ := exists_nat_gt (b / deg ψ)
    have npos : (0 : ℝ) < n := (div_pos hb ψpos).trans hn
    exact ⟨n, (b / deg ψ / n) • ψ, hψ.smul (by positivity),
      fun x => mul_le_of_le_one_left (hψ.nonneg x) ((div_le_one npos).2 hn.le), by rw [deg_smul]; field_simp⟩
  clear hb
  induction n with
  | zero => exact ⟨U, D, le_rfl, hU, hD, by simp, van, by simp⟩
  | succ n ih =>
    obtain ⟨U', D', sub, hU', hD', e, van', cost⟩ := ih
    obtain ⟨u, apart⟩ := (eventually_apart hD' hχ).exists
    obtain ⟨C, hC, vanC, small⟩ := cond χ hχ below (.central u)
    refine ⟨U' ⊓ C, _, inf_le_left.trans sub, hU'.inf_zero hC, hD'.sup (hχ.left _), ?_,
      (van'.mono inf_le_left).sup (vanC.mono inf_le_right) hD' (hχ.left _) apart, ?_⟩
    · rw [deg_sup_of_apart hD' (hχ.left _) apart, e, deg_left]; push_cast; ring
    · have : val U' - val (U' ⊓ C) ≤ relVal U C := relVal_mono sub le_rfl
      push_cast; linarith

theorem exists_values (van : Vanishes c t far U Z D) (hD : IsBump D) (v : Values t far U Y) (hU : U.DegGE 0)
    (slopes : SlopesLE Sub.deg Z Y a) (fibres : HasNearlyNeutralFibres c Z) (pos : 0 < ε) :
    ∃ U' : E.Sub, U'.DegGE 0 ∧ Values t far U' Z ∧ relVal U U' ≤ slopeExcess Sub.deg Z Y (deg D - 1) + ε := by
  have fin : FinLE Z Y := ⟨slopes.1, slopes.2, slopes.3⟩
  have cont := continuous_slopeExcess Sub.deg fin
  obtain ⟨b, hb, start⟩ : ∃ b > 0, slopeExcess Sub.deg Z Y (deg D - 1 - 2 * b) < slopeExcess Sub.deg Z Y (deg D - 1) + ε :=
    Eventually.exists_gt (ContinuousAt.eventually_lt (cont.comp' (by fun_prop)).continuousAt continuousAt_const (by simpa))
  have key (n : ℕ) : ∃ U' D', U' ≤ U ∧ U'.DegGE 0 ∧ IsBump D' ∧ deg D' = deg D + n * b ∧ Vanishes c t far U' Z D' ∧
      val U - val U' + slopeExcess Sub.deg Z Y (deg D' - 1 - 2 * b) < slopeExcess Sub.deg Z Y (deg D - 1) + ε := by
    induction n with
    | zero => exact ⟨U, D, le_rfl, hU, hD, by simp, van, by simpa⟩
    | succ n ih =>
      obtain ⟨U₁, D₁, sub, h₁, b₁, e, van₁, cost⟩ := ih
      obtain ⟨η, hη, small⟩ := exists_pos_mul_lt (sub_pos.2 cost) b
      obtain ⟨U₂, D₂, sub', h₂, b₂, e', van₂, cost'⟩ := h.exists_batch van₁ b₁
        (h.values_harderNarasimhanStep van₁ (v.mono sub) h₁ fin (sub_lt_self _ hb)) h₁ (le_harderNarasimhanStep fin) fibres hb hη
      refine ⟨U₂, D₂, sub'.trans sub, h₂, b₂, by push_cast; linarith, van₂, ?_⟩
      rw [show deg D₂ - 1 - 2 * b = deg D₁ - 1 - b by linarith]
      linarith [val_harderNarasimhanStep_le Sub.deg fin (deg D₁ - 1 - 2 * b) (deg D₁ - 1 - b)]
  obtain ⟨n, hn⟩ := exists_nat_gt ((a + 2 - deg D) / b)
  rw [div_lt_iff₀ hb] at hn
  obtain ⟨U', D', sub, hU', -, e, van', cost⟩ := key n
  have v' := h.values_harderNarasimhanStep (s := a + 1) van' (v.mono sub) hU' fin (by linarith)
  rw [slopes.harderNarasimhanStep_eq (lt_add_one a)] at v'
  exact ⟨U', hU', v', (relVal_of_ge sub).trans_le ((le_add_of_nonneg_right slopeExcess_nonneg).trans cost.le)⟩

theorem le_right_of_values (v : Values t far U Z) (hU : U.DegGE 0) (hZ : Z.DegGE 0) : U ≤ t.right Z := by
  obtain ⟨ψ, f, hψ, hf, pos, fpos, -, -, red⟩ := h.exists_red_le v one_pos
  have le (y) : U ≤ t.left (old (left y ψ)) ⊔ t.right Z := by
    rw [← relVal_nonpos_iff, relVal_eq_val_sup_sub, sub_nonpos]
    exact val_le_of_red_depth (hf.left y) (by simpa)
      (red_sup_le_of_neutral (depth_nonneg c (hf.left y)) hU (degGE_left_sup_right t (h.degGE _) hZ) (red y) le_rfl)
  have key (n : ℕ) : ∃ F, IsBump F ∧ deg F = n * deg ψ ∧ U ≤ t.left (old F) ⊔ t.right Z := by
    induction n with
    | zero => exact ⟨0, .zero, by simp, by simp [h.riemannRoch_copy.zero]⟩
    | succ n ih =>
      obtain ⟨F, hF, e, le'⟩ := ih
      obtain ⟨u, apart⟩ := (eventually_apart hF hψ).exists
      have hu := hψ.left (.central u)
      refine ⟨_, hF.sup hu, by simp [deg_sup_of_apart hF hu apart, e, add_mul], ?_⟩
      rw [h.riemannRoch_copy.sup hF.isDivisor hu.isDivisor, cross_inf_cross]
      exact le_inf le' (le _)
  obtain ⟨n, hn⟩ := exists_nat_ge (1 / deg ψ)
  obtain ⟨F, hF, e, le⟩ := key n
  have : old F = ⊥ := CompleteMetricLattice.eq_bot_of_val_nonpos (by
    simpa [h.riemannRoch_copy.val_eq hF.isDivisor, e] using (div_le_iff₀ pos).1 hn)
  simpa [this] using le

theorem relVal_right_le (van : Vanishes c t far U Z D) (hD : IsBump D) (v : Values t far U Y) (hU : U.DegGE 0)
    (hZ : Z.DegGE 0) (hY : Y.FinDeg) (le : Z ≤ Y) : relVal U (t.right Z) ≤ slopeExcess Sub.deg Z Y (deg D - 1) :=
  le_of_forall_pos_le_add fun ε pos => by
    obtain ⟨U', hU', v', cost⟩ := h.exists_values (a := 0) van hD v hU
      ⟨le, hZ.1, hY, fun hX _ _ => by linarith [IsNeutral.deg_nonpos hX, hZ.2]⟩
      (fun ε pos => ⟨1, one_pos, fun _ => ⟨Z, hZ, by linarith, fun _ _ _ => le_rfl⟩⟩) pos
    exact (relVal_mono le_rfl (h.le_right_of_values v' hU' hZ)).trans cost

theorem le_of_values (v : Values t far U Y) (hU : U.DegGE 0) (hZ : Z.DegGE 0) (hD : IsBump D)
    (le : Y.red (c D) ≤ Z.red (c D)) : U ≤ t.left (old D) ⊔ t.right Z := by
  have hC := degGE_left_sup_right t (h.degGE D) hZ
  have van : Vanishes c t far (U ⊔ (t.left (old D) ⊔ t.right Z)) Z D := fun ε pos => by
    obtain ⟨F, hF, below, near, ev⟩ := h.vanishes t (Z := Z) hD le_rfl ε pos
    refine ⟨F, hF, below, near, ?_⟩
    filter_upwards [ev, v] with Δ a b test
    exact red_sup_le_of_neutral (depth_nonneg c hF) hU hC ((Sub.red_mono (b test) _).trans (red_cross_le t
      (depth_nonneg c hF) le_rfl (Sub.red_le_of_depth_le le (c.mono hF.integrable hD.integrable below)))) (a test)
  have bound := h.relVal_right_le (Y := ⊤) van hD (Eventually.of_forall fun _ _ => by simp) (hU.sup_zero hC) hZ .top le_top
  have low : 1 - deg D ≤ val (old D) := by rw [h.riemannRoch_copy.val_eq hD.isDivisor]; exact le_max_left _ _
  have excess : slopeExcess Sub.deg Z ⊤ (deg D - 1) ≤ val (old D) * (1 - val Z) :=
    slopeExcess_le ⟨le_top, hZ.1, .top⟩ fun X hX ge _ => by
      nlinarith [IsNeutral.deg_nonpos hX, hZ.2, mul_nonneg (sub_nonneg.2 low) (sub_nonneg.2 (val_mono ge)),
        mul_nonneg (CompleteMetricLattice.val_nonneg (old D)) (sub_nonneg.2 (val_le_one' X))]
  rw [relVal_of_ge (le_sup_right.trans le_sup_right), t.val_right, IsSpace.dim_eq] at bound
  rw [← relVal_nonpos_iff, relVal_eq_val_sup_sub, val_cross]
  linarith

end IsFar

end FontaineMazurTheory.Zeros.Far
