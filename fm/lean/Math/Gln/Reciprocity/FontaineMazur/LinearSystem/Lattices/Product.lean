import Gln.Reciprocity.FontaineMazur.LinearSystem.Lattices.Presentation

noncomputable section

open MetricLattice ValuedModule Matrix
open scoped Kronecker

namespace FontaineMazurTheory.System.Presentation

variable {Λ : DepthSpace} {M : System Λ} (P Q : M.Presentation)

abbrev cross : M.Presentation := ⟨prodTwist P.twist Q.twist, onFst Q.ι P.source ⊓ onSnd P.ι Q.source,
  .of fun _ p => P.row () p.1 * Q.row () p.2, P.finDeg.onFst.inf Q.finDeg.onSnd⟩

abbrev mul : M.Presentation := (P.act (.rename IndexRelabelling.even)).cross (Q.act (.rename IndexRelabelling.odd))

theorem row_cross (x : P.ι × Q.ι → M.Carrier) :
    (P.cross Q).row.onTuples _ x = Q.row.onTuples _ fun k => P.row.onTuples _ (fun i => x (i, k)) () := by
  funext ⟨⟩
  simp [onTuples_apply, Fintype.sum_prod_type_right, Finset.smul_sum, smul_smul, mul_comm]

theorem act_cross (m) : (P.cross Q).act m = (P.act m).cross (Q.act m) := by
  simp only [act, cross, Hom.app_inf, app_onFst, app_onSnd]

theorem cross_comm : (P.cross Q).Maps (Q.cross P) :=
  .of_equiv (.prodComm ..) (fun _ => add_comm ..) (fun _ => mul_comm ..) (by simp +contextual)

variable {P Q} {P' Q' : M.Presentation}

theorem Maps.cross_left : P.Maps P' → (P.cross Q).Maps (P'.cross Q) := by
  classical
  rintro ⟨t, ht, h⟩
  refine ⟨t ⊗ₖ 1, fun ⟨j, k⟩ ⟨i, l⟩ ne => ?_, fun x hx => ?_⟩
  · obtain ⟨rfl, ne'⟩ : k = l ∧ t j i ≠ 0 := by simpa [one_apply] using ne
    exact add_le_add (ht j i ne') le_rfl
  obtain ⟨l, r⟩ := Sub.mem_inf.1 hx
  have (k : Q.ι) := h _ (mem_onFst.1 l k)
  refine ⟨Sub.mem_inf.2 ⟨?_, Sub.mem_hom.1 (kronecker_one_mem_hom _ t) x r⟩, ?_⟩
  · simpa only [mem_onFst, onTuples_kronecker_one] using fun k => (this k).1
  · rw [row_cross, row_cross]
    simp only [onTuples_kronecker_one, this]

theorem Maps.mul (h : P.Maps P') (h' : Q.Maps Q') : (P.mul Q).Maps (P'.mul Q') :=
  (((h.act _).cross_left.trans (cross_comm ..)).trans (h'.act _).cross_left).trans (cross_comm ..)

variable (M) in
abbrev prod (S T : M.finiteSub) : M.finiteSub := M.moveSub (.rename IndexRelabelling.even) S ⊓ M.moveSub (.rename IndexRelabelling.odd) T

theorem coe_prod (S T : M.finiteSub) :
    (prod M S T).1 = reindexSub (.prodPUnit Unit) (M.left Unit S.1 ⊓ M.right Unit T.1) := by
  ext x
  obtain ⟨w, rfl⟩ : ∃ w, x = fun _ => w := ⟨x (), rfl⟩
  simp [left, right]

variable (mult : M.IsMultiplicative) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {A : M.Sub ι} {B : M.Sub κ}
include mult

theorem val_prod (S T : M.finiteSub) : val (prod M S T) = val S * val T := by
  rw [val_finiteSub, coe_prod, val_reindexSub, mult.independent T.2 S.2]; rfl

theorem map_left [DecidableEq κ] (hA : M.FinDeg A) (hB : M.FinDeg B) (t : Matrix μ ι ℚ) :
    (M.left κ A ⊓ M.right ι B).map (t ⊗ₖ 1) = M.left κ (A.map t) ⊓ M.right μ B := by
  refine eq_of_le_of_val_le ((Sub.map_inf_le ..).trans (inf_le_inf ?_ ?_)) ?_
  · simp [left, Sub.map, Hom.app_mapSup, onFst_mapSup]
  · exact Sub.mapSup_le_iff.2 ⟨kronecker_one_mem_hom _ t, bot_le⟩
  have ker : (M.left κ A ⊓ M.right ι B).infKer (t ⊗ₖ (1 : Matrix κ κ ℚ)) = M.left κ (A.infKer t) ⊓ M.right ι B := by
    simp only [left, Sub.infKer, Hom.app_infComap, onFst_infComap, Reduction.app_bot, onFst_bot]
    simp only [Sub.infComap_eq_inf_comap, inf_right_comm]
  have h := RankModule.dim_map_add_dim_infKer (t ⊗ₖ (1 : Matrix κ κ ℚ)) (M.left κ A ⊓ M.right ι B)
  have h' := RankModule.dim_map_add_dim_infKer t A
  simp only [← RankModule.val_eq_dim, ker, mult.independent hB hA, mult.independent hB (hA.infKer t)] at h h'
  rw [mult.independent hB (hA.map t)]
  rw [← h'] at h
  linarith

theorem map_right [DecidableEq ι] (hA : M.FinDeg A) (hB : M.FinDeg B) (t : Matrix μ κ ℚ) :
    (M.left κ A ⊓ M.right ι B).map (1 ⊗ₖ t) = M.left μ A ⊓ M.right ι (B.map t) := by
  refine eq_of_le_of_val_le ((Sub.map_inf_le ..).trans (inf_le_inf ?_ ?_)) ?_
  · exact Sub.mapSup_le_iff.2 ⟨one_kronecker_mem_hom _ t, bot_le⟩
  · simp [right, Sub.map, Hom.app_mapSup, onSnd_mapSup]
  have ker : (M.left κ A ⊓ M.right ι B).infKer ((1 : Matrix ι ι ℚ) ⊗ₖ t) = M.left κ A ⊓ M.right ι (B.infKer t) := by
    simp only [right, Sub.infKer, Hom.app_infComap, onSnd_infComap, Reduction.app_bot, onSnd_bot]
    simp only [Sub.infComap_eq_inf_comap, inf_assoc]
  have h := RankModule.dim_map_add_dim_infKer ((1 : Matrix ι ι ℚ) ⊗ₖ t) (M.left κ A ⊓ M.right ι B)
  have h' := RankModule.dim_map_add_dim_infKer t B
  simp only [← RankModule.val_eq_dim, ker, mult.independent hB hA, mult.independent (hB.infKer t) hA] at h h'
  rw [mult.independent (hB.map t) hA]
  rw [← h'] at h
  linarith

variable (P Q) in
theorem span_mul : (P.mul Q).span = prod M P.span Q.span := by
  classical
  refine Subtype.ext ?_
  rw [coe_prod, reindexSub_eq_map]
  simp only [span]
  rw [← map_right mult (P.finDeg.map _) Q.finDeg, ← map_left mult P.finDeg Q.finDeg, Sub.map_map, Sub.map_map]
  refine Sub.ext fun y => ?_
  simp only [Sub.mem_map]
  refine exists_congr fun x => and_congr .rfl (Eq.congr_left ((row_cross P Q x).trans (funext fun ⟨⟩ => ?_)))
  simp [onTuples_mul, onTuples_one_kronecker, onTuples_kronecker_one]

variable {S T : M.finiteSub} (hS : S ≤ P.span) (hT : T ≤ Q.span)
include hS hT

theorem stair_le : prod M S Q.span ⊔ prod M P.span T ≤ (P.mul Q).span := span_mul P Q mult ▸
  sup_le (inf_le_inf_right _ (OrderHomClass.mono _ hS)) (inf_le_inf_left _ (OrderHomClass.mono _ hT))

theorem preimage_stair : (P.mul Q).source.infComap (P.mul Q).row (prod M S Q.span ⊔ prod M P.span T).1 =
    M.left Q.ι (P.restrict S).source ⊓ M.right P.ι Q.source ⊔
      M.left Q.ι P.source ⊓ M.right P.ι (Q.restrict T).source := by
  have l := Sub.infComap_le_left P.source P.row S
  have r := Sub.infComap_le_left Q.source Q.row T
  refine (eq_of_le_of_val_le ?_ ?_).symm
  · rw [Sub.infComap_eq_inf_comap (P.mul Q).source]
    refine sup_le (le_inf (inf_le_inf_right _ (left_mono l)) (Sub.map_le_iff_le_comap.1 ?_))
      (le_inf (inf_le_inf_left _ (right_mono r)) (Sub.map_le_iff_le_comap.1 ?_))
    · change ((P.restrict S).mul Q).span ≤ prod M S Q.span ⊔ prod M P.span T
      rw [span_mul _ _ mult, span_restrict, inf_eq_left.2 hS]; exact le_sup_left
    · change (P.mul (Q.restrict T)).span ≤ prod M S Q.span ⊔ prod M P.span T
      rw [span_mul _ _ mult, span_restrict, inf_eq_left.2 hT]; exact le_sup_right
  · have whole : val P.source * val Q.source = _ :=
      (mult.independent Q.finDeg P.finDeg).symm.trans (P.mul Q).val_source
    have inf : prod M S Q.span ⊓ prod M P.span T = prod M S T := by
      rw [inf_inf_inf_comm, ← map_inf, ← map_inf, inf_eq_left.2 hS, inf_eq_right.2 hT]
    have sum := val_sup_add_val_inf (prod M S Q.span) (prod M P.span T)
    rw [val_preimage (stair_le mult hS hT),
      mult.val_sup (P.restrict S).finDeg P.finDeg (Q.restrict T).finDeg Q.finDeg l r, whole]
    simp only [inf, val_prod mult] at sum
    simp only [val_preimage hS, val_preimage hT, P.val_source, Q.val_source, span_mul _ _ mult, val_prod mult]
    linarith

theorem deg_quotient : (P.mul Q).deg - ((P.mul Q).restrict (prod M S Q.span ⊔ prod M P.span T)).deg =
    (val Q.span - val T) * (P.deg - (P.restrict S).deg) + (val P.span - val S) * (Q.deg - (Q.restrict T).deg) := by
  have whole : M.deg (P.mul Q).twist (P.mul Q).source = _ := mult.deg_inf P.twist Q.twist P.finDeg Q.finDeg
  rw [deg_restrict, deg_restrict, deg_restrict, preimage_stair mult hS hT, deg, whole,
    mult.deg_sup _ _ (P.restrict S).finDeg P.finDeg (Q.restrict T).finDeg Q.finDeg
      (Sub.infComap_le_left _ _ _) (Sub.infComap_le_left _ _ _)]
  simp only [val_preimage hS, val_preimage hT, P.val_source, Q.val_source, deg]
  ring

omit hS hT in
variable (P Q) in
theorem deg_mul : (P.mul Q).deg = val Q.span * P.deg + val P.span * Q.deg := by
  have zero (P : M.Presentation) : (P.restrict ⊥).deg = 0 := (P.deg_restrict ⊥).trans (sub_self _)
  have bot : val (⊥ : M.finiteSub) = 0 := val_bot_sub
  have := deg_quotient (P := P) (Q := Q) mult bot_le bot_le
  rwa [show prod M ⊥ Q.span ⊔ prod M P.span ⊥ = ⊥ by simp, zero, zero, zero, bot, sub_zero, sub_zero, sub_zero,
    sub_zero, sub_zero] at this

omit mult hT in
theorem excessLE_iff {a h : ℝ} : M.ExcessLE P.twist (P.source.infComap P.row S) P.source a h ↔
    ∀ X, S ≤ X → X ≤ P.span → (P.restrict X).deg - (P.restrict S).deg - a * (val X - val S) ≤ h := by
  simp only [deg_restrict]
  refine ⟨fun e X ge le => ?_, fun e => ⟨(P.restrict S).finDeg, P.finDeg, Sub.infComap_le_left _ _ _, ?_⟩⟩
  · have := e.bound (P.restrict X).finDeg (Sub.infComap_mono le_rfl ge) (Sub.infComap_le_left _ _ _)
    simp only [val_preimage le, val_preimage hS] at this
    linarith
  intro U hU ge le
  let X : M.finiteSub := ⟨U.map P.row, hU.map _⟩
  have hX : X ≤ P.span := Sub.map_mono _ le
  have eq : P.source.infComap P.row X = U := by
    refine Sub.ext fun x => Sub.mem_infComap.trans ⟨fun ⟨hx, h⟩ => ?_, fun h => ⟨le h, Sub.mem_map_of_mem h⟩⟩
    obtain ⟨u, hu, e⟩ := Sub.mem_map.1 h
    simpa using add_mem hu (Sub.le_def.1 ge (x - u) (Sub.mem_infComap.2 ⟨sub_mem hx (le hu), by simp [e]⟩))
  have := e X (le_trans (b := (P.restrict S).span) (by simpa) (Sub.map_mono _ ge)) hX
  rw [← eq, val_preimage hX, val_preimage hS]
  linarith

end FontaineMazurTheory.System.Presentation
