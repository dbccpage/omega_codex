import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.RiemannRoch
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Tensor

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ} {d ε η θ : ℝ} {S : (Pt K → ℝ) → E.Sub} {L D F f ψ : Pt K → ℝ}

theorem deg_sup_left_le (t : Tensor E W T) {A : E.Sub} {Y : W.Sub} {U : T.Sub} {a : ℝ} (hA : SlopesLE Bundle.Sub.deg A ⊤ a)
    (hY : Y.FinDeg) (hU : U.FinDeg) (s m : ℝ) :
    (U ⊔ t.left A).deg - (t.left A).deg ≤ (a + s) * relVal U (t.left A) + (m - s) * relVal U (t.left A ⊔ t.right Y) +
      (E.dim - val A) * (slopeExcess Bundle.Sub.deg ⊥ Y s + slopeExcess Bundle.Sub.deg Y ⊤ m) := by
  have low := t.slopeExcess_le Bundle.Sub.deg Bundle.Sub.deg hA.finLE (.bot hY) a s
  have high := t.slopeExcess_top_le Bundle.Sub.deg Bundle.Sub.deg hA.finDeg_left hY a m
  simp only [hA.slopeExcess_eq, TopHomClass.map_top, BotHomClass.map_bot, top_inf_eq, sup_bot_eq, Bundle.val_top] at low high
  have low := (le_slopeExcess Bundle.Sub.deg (X := (U ⊔ t.left A) ⊓ t.right Y) _ (by fin_deg)
    (inf_le_inf_right _ le_sup_right) inf_le_right).trans low
  have high := (le_slopeExcess Bundle.Sub.deg (X := U ⊔ t.left A ⊔ t.right Y) _ (by fin_deg)
    (sup_le_sup_right le_sup_right _) le_top).trans high
  have super := IsDegree.supermodular Bundle.Sub.deg (S := U ⊔ t.left A) (T := t.right Y) (by fin_deg) (by fin_deg)
  have modular := t.lat_deg_sup E.o W.o hA.finDeg_left hY
  rw [t.lat_o, Bundle.Lat.o_deg] at modular
  rw [relVal_eq_val_sup_sub, relVal_eq_val_sup_sub, ← sup_assoc]
  linear_combination low + high + super + modular +
    (a + s) * (val_sup_add_val_inf (U ⊔ t.left A) (t.right Y) - val_sup_add_val_inf (t.left A) (t.right Y))

namespace IsWeakCurve

variable (h : IsWeakCurve V d S) {X : Scales ℕ} [X.IsFar] (t : Tensor E W T) {U U' : T.Sub} {Y Y' : (X.farBundle W).Sub}
  {m : ℝ}
include h

theorem relVal_right_far_le (hψ : IsDivisor ψ) (Y Y') : relVal ((X.farTensor t).right Y')
    ((X.farTensor t).left (X.farSections S ψ) ⊔ (X.farTensor t).right Y) ≤ relVal Y' Y * (deg ψ / d) := by
  rw [Tensor.relVal_right_sup, X.dim_farBundle, h.dim_eq, mul_comm]
  exact mul_le_mul_of_nonneg_left (h.one_sub_val_farSections_le X hψ) (relVal_nonneg ..)

theorem relVal_far_le_add (hψ : IsDivisor ψ) (A Y Y') :
    relVal A ((X.farTensor t).left (X.farSections S ψ) ⊔ (X.farTensor t).right Y) ≤
      relVal A ((X.farTensor t).left (X.farSections S ψ) ⊔ (X.farTensor t).right Y') + relVal Y' Y * (deg ψ / d) := by
  refine (relVal_triangle _ _ _).trans (add_le_add le_rfl ?_)
  rw [sup_comm _ ((X.farTensor t).right Y'), relVal_sup_eq_of_le le_sup_left]
  exact h.relVal_right_far_le t hψ Y Y'

theorem relVal_far_le_codim (hψ : IsDivisor ψ) (A Y) :
    relVal A ((X.farTensor t).left (X.farSections S ψ) ⊔ (X.farTensor t).right Y) ≤ (W.dim - val Y) * (deg ψ / d) := by
  simpa [relVal_eq_zero_iff.2 (le_top (a := A)), relVal_of_ge (le_top (a := Y))] using h.relVal_far_le_add t hψ A Y ⊤

theorem farRank_le_iff : X.farRank d S t U Y ≤ η ↔ ∀ ε > 0, ∀ᶠ ψ in thin K,
    relVal (X.old U) ((X.farTensor t).left (X.farSections S ψ) ⊔ (X.farTensor t).right Y) ≤ (η + ε) * (deg ψ / d) := by
  have key {ψ : Pt K → ℝ} (pos : 0 < deg ψ) {a b : ℝ} : d / deg ψ * a ≤ b ↔ a ≤ b * (deg ψ / d) := by
    rw [← inv_div, inv_mul_le_iff₀' (div_pos pos h.pos)]
  rw [Scales.farRank, limsup_le_iff'
    (isCoboundedUnder_le_of_eventually_le _ (thin_deg_pos.mono fun ψ pos => mul_nonneg (div_pos h.pos pos).le (relVal_nonneg ..)))
    (isBoundedUnder_of_eventually_le ((thin_deg_pos.and thin_isBump).mono fun ψ hψ =>
      (key hψ.1).2 (h.relVal_far_le_codim t hψ.2.isDivisor _ Y)))]
  refine ⟨fun le ε pos => ?_, fun le a lt => ?_⟩
  · filter_upwards [thin_deg_pos, le _ (lt_add_of_pos_right η pos)] with ψ pos using (key pos).1
  · filter_upwards [thin_deg_pos, le _ (sub_pos.2 lt)] with ψ pos le
    exact (key pos).2 (by rwa [add_sub_cancel] at le)

theorem eventually_relVal_far_le (U Y) (pos : 0 < ε) : ∀ᶠ ψ in thin K,
    relVal (X.old U) ((X.farTensor t).left (X.farSections S ψ) ⊔ (X.farTensor t).right Y) ≤
      (X.farRank d S t U Y + ε) * (deg ψ / d) := (h.farRank_le_iff t).1 le_rfl ε pos

theorem farRank_le_of_eventually (le : ∀ᶠ ψ in thin K,
    relVal (X.old U) ((X.farTensor t).left (X.farSections S ψ) ⊔ (X.farTensor t).right Y) ≤ η * (deg ψ / d)) :
    X.farRank d S t U Y ≤ η := (h.farRank_le_iff t).2 fun ε pos => by
  filter_upwards [le, thin_deg_pos] with ψ le posψ
  linarith [mul_pos pos (div_pos posψ h.pos)]

theorem farRank_nonneg (U Y) : 0 ≤ X.farRank d S t U Y := le_of_forall_pos_le_add fun _ pos =>
  let ⟨_, le, posψ⟩ := ((h.eventually_relVal_far_le t U Y pos).and thin_deg_pos).exists
  nonneg_of_mul_nonneg_left ((relVal_nonneg ..).trans le) (div_pos posψ h.pos)

theorem farRank_le_codim (U Y) : X.farRank d S t U Y ≤ W.dim - val Y :=
  h.farRank_le_of_eventually t (thin_isBump.mono fun _ hψ => h.relVal_far_le_codim t hψ.isDivisor _ Y)

theorem farRank_mono (hU : U ≤ U') (hY : Y' ≤ Y) : X.farRank d S t U Y ≤ X.farRank d S t U' Y' :=
  (h.farRank_le_iff t).2 fun _ pos => (h.eventually_relVal_far_le t U' Y' pos).mono fun _ =>
    (relVal_mono (OrderHomClass.mono _ hU) (sup_le_sup_left (OrderHomClass.mono _ hY) _)).trans

theorem farRank_le_add (U Y Y') : X.farRank d S t U Y ≤ X.farRank d S t U Y' + relVal Y' Y :=
  (h.farRank_le_iff t).2 fun _ pos => by
    filter_upwards [h.eventually_relVal_far_le t U Y' pos, thin_isBump] with ψ le hψ
    linarith [h.relVal_far_le_add t hψ.isDivisor (X.old U) Y Y']

theorem farRank_sup_le (U U' Y) : X.farRank d S t (U ⊔ U') Y ≤ X.farRank d S t U Y + X.farRank d S t U' Y :=
  (h.farRank_le_iff t).2 fun _ pos => by
    filter_upwards [h.eventually_relVal_far_le t U Y (half_pos pos), h.eventually_relVal_far_le t U' Y (half_pos pos)] with ψ a b
    have := le_of_add_le_of_nonneg_right ((relVal_inf_add_relVal_sup_le ..).trans (add_le_add a b)) (relVal_nonneg ..)
    rw [sup_idem, ← SupHomClass.map_sup] at this
    linarith

theorem farRank_inf_le (U Y Y') : X.farRank d S t U (Y ⊓ Y') ≤ X.farRank d S t U Y + X.farRank d S t U Y' :=
  (h.farRank_le_iff t).2 fun _ pos => by
    filter_upwards [h.eventually_relVal_far_le t U Y (half_pos pos), h.eventually_relVal_far_le t U Y' (half_pos pos)] with ψ a b
    rw [Tensor.left_sup_right_inf]
    linarith [(relVal_inf_le ..).trans (add_le_add a b)]

theorem farRank_right_le (Z : W.Sub) (Y) : X.farRank d S t (t.right Z) Y ≤ relVal (X.old Z) Y :=
  h.farRank_le_of_eventually t (thin_isBump.mono fun _ hψ => X.farSubspace_right t Z ▸ h.relVal_right_far_le t hψ.isDivisor Y _)

theorem farRank_le_of_subLim {Z : ℕ → W.Sub} (lim : (X.farLimit W).SubLim Z Y)
    (le : ∀ ε > 0, ∀ᶠ ψ in thin K, ∀ᶠ n in X.filter,
      relVal U (t.left (S (Cover.left (X.point n) ψ)) ⊔ t.right (Z n)) ≤ (η + ε) * (deg ψ / d)) :
    X.farRank d S t U Y ≤ η := (h.farRank_le_iff t).2 fun ε pos => by
  filter_upwards [le ε pos, thin_isBump] with ψ le hψ
  exact ((X.farLimit T).subLim_constLimit U).relVal_le (((X.tensorLimit_farTensor t).left (h.subLim_farSections X hψ.isDivisor)).sup
    ((X.tensorLimit_farTensor t).right lim)) le

variable [law.Along X]

theorem eventually_relVal_le_farRank (U Y) (pos : 0 < ε) : ∀ᶠ ψ in thin K, ∀ L, IsDivisor L → ∀ y Z η,
    X.Specialises V Y y Z η → relVal (U ⊓ t.left (S L)) (t.left (S (L + Cover.left y ψ)) ⊔ t.right Z) ≤
      (X.farRank d S t U Y + η + ε) * (deg ψ / d) := by
  filter_upwards [h.eventually_relVal_far_le t U Y pos, thin_isBump] with ψ le hψ L hL y Z η hY
  linarith [h.relVal_le_far_of_specialises X t hψ hL hY U]

variable [IsSpace W]

theorem relVal_le_mul_farRank (hL : IsDivisor L) (hD : IsDivisor D) (U Y) :
    d * relVal (U ⊓ t.left (S L)) (t.left (S (L + D))) ≤ deg D * (val Y + X.farRank d S t U Y) := by
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨κ, hκ, small⟩ := exists_pos_mul_lt pos (deg D + d)
  obtain ⟨ψ, hψ, posψ, rank, main⟩ := (thin_isBump.and <| thin_deg_pos.and <| (h.eventually_relVal_far_le t U Y hκ).and
    ((h.tensorLeft t).eventually_relVal_le_mul_far X hD hκ)).exists
  have a := (h.relVal_far_le_add t hψ.isDivisor (X.old U) ⊥ Y).trans (add_le_add rank le_rfl)
  rw [BotHomClass.map_bot, sup_bot_eq, relVal_of_ge bot_le, Bundle.val_bot, ← h.farSections_left X t hψ.isDivisor] at a
  have hd := h.pos
  refine (mul_le_mul_of_nonneg_left ((main L hL U).trans (add_le_add
    (mul_le_mul_of_nonneg_left a (div_nonneg hD.deg_nonneg posψ.le)) le_rfl)) hd.le).trans ?_
  field_simp
  linarith

theorem val_le_slopeExcess (hD : IsDivisor D) (le : U ≤ t.left (S D)) (hY : Y.FinDeg) (hm : 0 ≤ m) :
    d * val U ≤ slopeExcess Bundle.Sub.deg ⊥ Y (deg D - d) + (d + m) * X.farRank d S t U Y +
      slopeExcess Bundle.Sub.deg Y ⊤ m := by
  refine le_of_forall_pos_le_add fun ε pos => ?_
  have third : 0 < ε / 3 := by positivity
  have hT := h.tensorLeft t
  have hd := h.pos
  have degD := hD.deg_nonneg
  obtain ⟨C, hC, main⟩ := hT.exists_le_deg_sup X (X.farDepth_nonneg V hD) third
  have hB : 0 ≤ slopeExcess Bundle.Sub.deg ⊥ Y (deg D - d) + slopeExcess Bundle.Sub.deg Y ⊤ m :=
    add_nonneg slopeExcess_nonneg slopeExcess_nonneg
  obtain ⟨κ, hκ, small⟩ := exists_pos_mul_lt (lt_min third one_pos)
    (C + deg D + 2 + 2 * (d + m) + (slopeExcess Bundle.Sub.deg ⊥ Y (deg D - d) + slopeExcess Bundle.Sub.deg Y ⊤ m))
  rw [lt_min_iff] at small
  have one : κ ≤ 1 := (le_mul_of_one_le_left hκ.le (by linarith)).trans small.2.le
  obtain ⟨ψ, hψ, posψ, main, len, rank, A, hA⟩ := (thin_isBump.and <| thin_deg_pos.and <| main.and <|
    (hT.eventually_lengthMod_le X hD third).and <| (h.eventually_relVal_far_le t U Y hκ).and
    (h.eventually_exists_isFibre X hκ)).exists
  have hz : 0 < deg ψ / d := by positivity
  have main := main U _ ((X.farTensor t).finDeg_left hA.slopesLE.finDeg_left)
  have len := (lengthMod_mono le_rfl (OrderHomClass.mono X.old le) le_rfl).trans len
  have full := hT.relVal_farSections_le X hψ.isDivisor (X.old U)
  rw [h.farSections_left X t hψ.isDivisor] at main len full
  rw [lengthMod_eq, X.size_farDepth V hD.2] at len
  have upper := deg_sup_left_le (X.farTensor t) hA.slopesLE hY ((X.farLimit T).finDeg_constLimit U) (deg D - d) m
  rw [X.dim_farBundle, h.dim_eq] at upper
  have near : dist ((X.farTensor t).left A) ((X.farTensor t).left (X.farSections S ψ)) ≤ κ * (deg ψ / d) := by
    rw [Tensor.dist_left, IsSpace.dim_eq, mul_one]; exact hA.dist_le
  have rel := le_of_add_le_of_nonneg_right ((dist_eq_relVal_add_relVal ..).symm.trans_le near) (relVal_nonneg ..)
  have r := (relVal_triangle (X.old U) _ _).trans (add_le_add le_rfl rel)
  have ρ := (relVal_triangle _ _ _).trans (add_le_add rank ((relVal_sup_sup_le _ _ _).trans rel))
  refine le_of_mul_le_mul_right ?_ hz
  linarith [mul_le_mul_of_nonneg_left near hC, mul_le_mul_of_nonneg_left r (add_nonneg degD hκ.le),
    mul_le_mul_of_nonneg_left ρ (add_nonneg hd.le hm), mul_le_mul_of_nonneg_left full hκ.le,
    mul_nonneg degD (relVal_nonneg (X.old U) ((X.farTensor t).left A ⊔ (X.farTensor t).right Y)),
    mul_le_mul_of_nonneg_left (abs_le.1 hA.abs_codim_sub_le).2 hB, mul_le_mul_of_nonneg_left one (mul_pos hκ hz).le,
    mul_lt_mul_of_pos_right small.1 hz]

theorem val_le_of_slopesGE (hD : IsDivisor D) (le : U ≤ t.left (S D)) (ge : SlopesGE Bundle.Sub.deg ⊥ Y (deg D - d))
    (hm : 0 ≤ m) :
    d * val U ≤ (d - deg D) * val Y + Y.deg + (d + m) * X.farRank d S t U Y + slopeExcess Bundle.Sub.deg Y ⊤ m := by
  have := h.val_le_slopeExcess t hD le ge.finDeg_right hm
  rw [ge.slopeExcess_eq (.refl ge.finDeg_right), Bundle.Sub.deg_bot, Bundle.val_bot] at this
  linarith

theorem val_le_of_slopes (hD : IsDivisor D) (le : U ≤ t.left (S D)) (ge : SlopesGE Bundle.Sub.deg ⊥ Y (deg D - d))
    (top : SlopesLE Bundle.Sub.deg Y ⊤ m) (hm : 0 ≤ m) :
    d * val U ≤ (d - deg D) * val Y + Y.deg + (d + m) * X.farRank d S t U Y := by
  simpa [top.slopeExcess_eq] using h.val_le_of_slopesGE t hD le ge hm

theorem val_le_of_farRank_nonpos (hD : IsDivisor D) (le : U ≤ t.left (S D))
    (ge : SlopesGE Bundle.Sub.deg ⊥ Y (deg D - d)) (rank : X.farRank d S t U Y ≤ 0) :
    d * val U ≤ (d - deg D) * val Y + Y.deg := by
  refine sub_nonpos.1 (ge_of_tendsto (tendsto_slopeExcess Bundle.Sub.deg (.top ge.finDeg_right)) ?_)
  filter_upwards [eventually_ge_atTop 0] with m hm
  linarith [h.val_le_of_slopesGE t hD le ge hm, mul_le_mul_of_nonneg_left rank (add_nonneg h.pos.le hm)]

theorem relVal_right_le_farRank (U) (Z : W.Sub) : relVal U (t.right Z) ≤ X.farRank d S t U (X.old Z) := by
  have zero := (X.farLimit W).degGE_zero_copy Z
  have a := h.val_le_of_slopes t (U := U ⊔ t.right Z) .zero (by simp [h.map_zero])
    ((zero.slopesGE .bot bot_le).mono (by simpa using h.pos.le)) (zero.slopesLE .top le_top) le_rfl
  have b := (h.farRank_sup_le t U _ _).trans (add_le_add le_rfl (h.farRank_right_le t Z (X.old Z)))
  rw [relVal_eq_zero_iff.2 le_rfl] at b
  rw [deg_zero, Scales.BundleLimit.val_constLimit, zero.deg_eq_zero] at a
  rw [relVal_eq_val_sup_sub, t.val_right, h.dim_eq]
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left b h.pos.le]) h.pos

end IsWeakCurve

end FontaineMazurTheory.Cover
