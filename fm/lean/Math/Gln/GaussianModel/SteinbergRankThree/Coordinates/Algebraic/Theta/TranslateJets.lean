import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.Cell
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.Weight

noncomputable section

namespace SteinbergRankThree.Coordinates.Theta
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam MeasureTheory
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {L : Lam.Label K AffineLeaf Aff AffineTransversal} {s : L.Fun} {S : Set AffineTransversal} {Z : Set G}
  {z : Hs} {η r w₀ w : ℝ} {A : Addr → ℝ} {y : Bop K} {j : Cocycle σ AffineLeaf Aff} {R : ℕ}

namespace Avoids
variable (h : Avoids L.toCuts y)
include h

theorem left_act (a s) : L.left y (L.act j a s) = L.act j a (L.left y s) := by
  refine (LinearMap.congr_fun (h.off.commute_app (j.isMult a).isOper) (L.push a s)).trans (congrArg (L.mul (j a)) (Jets.Fun.ext fun z => ?_))
  simp only [h.off.left_apply, Lam.Label.push_apply, (Bop.On.commute h (L.on_move ..) disjoint_compl_left).left_comm]

theorem left_mem_sections (m : s ∈ L.sections j) : L.left y s ∈ L.sections j := by
  simp_all only [Lam.Label.mem_sections, ← h.left_act, ← h.left_only, implies_true, and_self]

theorem le_left {ρ} (b : L.Le s ρ) (n : ‖y‖ ≤ 1) : L.Le (L.left y s) ρ :=
  ⟨by rw [← h.left_only, b.1], b.2.imp fun _ b => by simpa using b.left h.off (fun S _ => (h.commute_cut S).symm) (t := 0) (by simpa)⟩

theorem left_mem_thetas (m : s ∈ thetas L w₀ w) : L.left y s ∈ thetas L w₀ w := by
  obtain ⟨m, t, b⟩ := mem_thetas.1 m
  obtain ⟨n, l⟩ := pow_unbounded_of_one_lt ‖y‖ RowVol.one_lt
  exact mem_thetas.2 ⟨h.left_mem_sections m, n + t, by rw [← h.left_only, b.1], b.2.imp fun _ b => by
    simpa only [Lam.size_add, mul_assoc] using b.left h.off (fun S _ => (h.commute_cut S).symm) (t := n) (by simpa using l.le)⟩

end Avoids

theorem only_app_act {c : Aff} {B B'} (o : IsOper B) (o' : IsOper B')
    (k : ∀ᶠ 𝕜 in atTop, ∀ (i : σ) (f g : AffineLeaf → Cl), IsFn 𝕜 f → IsFn 𝕜 g → (B' i fun y => g y * (f - B i f) (c⁻¹ • y)) = 0)
    (m : MeasurableSet S) (e : L.only S (L.app B s) = 0) : L.only (c • S) (L.app B' (L.act j c s)) = 0 := by
  have := Lam.Label.app_act_app (j := j) c (B := fun i f => f - B i f) o' (IsOper.id.sub o) (k.mono fun _ => .of_forall) (L.only S s)
  rwa [Jets.app_sub .id o, LinearMap.sub_apply, ← Cuts.only_app _ o, e, sub_zero, Jets.app_id, Module.End.one_apply, Lam.Label.act_only _ m,
    ← Cuts.only_app _ o'] at this

theorem box_act_ofLin (m : MeasurableSet S) (h : box L.toCuts S z η r s = 0) (γ : Γ) :
    box L.toCuts (Aff.ofLin γ • S) (γ • z) η r (L.act j (.ofLin γ) s) = 0 := by
  refine only_app_act (isOper_boxPoly ..) (isOper_boxPoly ..) ((Coef.eventually_has z).mono fun 𝕜 k i f g a b => ?_) m h
  have c : IsFn 𝕜 (f - _) := a.sub ((isLinear_boxPoly k (expo η i) (expo r i)).isFn a)
  rw [← map_inv]
  exact boxPoly_mul_eq_zero b (c.comp ((LeafAction.isFn _).mono bot_le)) (boxPoly_ofLin_eq_zero c (by rw [inv_smul_smul, boxPoly_sub_boxPoly a]))

theorem ofLin_smul_prod (γ : Γ) (Z : Set G) (U : Set Addr) : Aff.ofLin γ • Z ×ˢ U = (γ • Z) ×ˢ U := by
  ext; simp only [Set.mem_smul_set_iff_inv_smul_mem, ← map_inv, ofLin_smul_affineTransversal, Set.mem_prod]

theorem act_mem_cell (m : MeasurableSet Z) (a : Measurable A) (h : s ∈ cell L.toCuts Z z η A) (γ : Γ) :
    L.act j (.ofLin γ) s ∈ cell L.toCuts (γ • Z) (γ • z) η A :=
  mem_cell.2 fun r => ofLin_smul_prod γ Z _ ▸ box_act_ofLin (measurableSet_above m a r) (mem_cell.1 h r) γ

theorem mem_cell_smul (k : s ∈ L.sections j) (m : MeasurableSet Z) (a : Measurable A) (l : Z ×ˢ {u | 0 < A (-u)} ⊆ L.window)
    (h : s ∈ cell L.toCuts Z z η A) (γ : Γ) : s ∈ cell L.toCuts (γ • Z) (γ • z) η A := by
  have u : MeasurableSet (γ • Z) := m.const_smul γ
  refine (mem_cell_iff u a).2 fun r p S v w c => ?_
  have := (mem_cell_iff u a).1 (act_mem_cell (j := j) m a h γ) r p S v w c
  rwa [(Lam.Label.mem_sections.1 k).2, box_only v (L.measurable_smul_window _), Set.inter_eq_left.2] at this
  grw [← l, ofLin_smul_prod]; exact fun x i => ⟨(c x i).1, p.trans_le (c x i).2⟩

theorem mem_cell_smul_iff (k : s ∈ L.sections j) (m : MeasurableSet Z) (a : Measurable A) {γ : Γ} (l : Z ×ˢ {u | 0 < A (-u)} ⊆ L.window)
    (l' : (γ • Z) ×ˢ {u | 0 < A (-u)} ⊆ L.window) : s ∈ cell L.toCuts (γ • Z) (γ • z) η A ↔ s ∈ cell L.toCuts Z z η A :=
  ⟨fun h => by simpa using mem_cell_smul k (m.const_smul γ) a l' h γ⁻¹, fun h => mem_cell_smul k m a l h γ⟩

theorem box_act_ofShift (m : MeasurableSet S) {a} (h : box L.toCuts S z η r (substitutionOp _ a s) = 0) (b : D) :
    box L.toCuts (Aff.ofShift b • S) z η r (substitutionOp _ (b + a) (L.act j (.ofShift b) s)) = 0 := by
  have o (a) := (isOper_boxPoly (σ := σ) η r z).comp (isOper_slide a)
  rw [box_substitutionOp] at h ⊢
  refine only_app_act (isOper_boxPolyAt (matL a) η r z) (o _) ((Coef.eventually_has z).mono fun 𝕜 k i f g u v => ?_) m ?_
  · replace u := u.comp (isFn_slide (matL a))
    refine .trans (congrArg _ (funext fun y => ?_)) (boxPoly_mul_eq_zero (v.comp (isFn_slide (matL (b + a))))
      (u.sub ((isLinear_boxPoly k ..).isFn u)) (boxPoly_sub_boxPoly u ..))
    simp [ofShift_inv, ofShift_smul, boxPolyAt]
  · have := congrArg (substitutionOp L.toCuts (-a)) h
    rwa [← only_substitutionOp, map_zero, ← Module.End.mul_apply (substitutionOp ..), substitutionOp, ← Jets.app_comp (isOper_slide _) (o _), map_neg] at this

theorem box_substitutionOp_act (k : s ∈ L.sections j) (m : MeasurableSet S) (l : S ⊆ L.window) (c : Aff) (a) :
    box L.toCuts (c • S) z η r (substitutionOp _ a (L.act j c s)) = box L.toCuts (c • S) z η r (substitutionOp _ a s) := by
  rw [(Lam.Label.mem_sections.1 k).2, ← only_substitutionOp, box_only (L.measurable_smul m _) (L.measurable_smul_window _),
    Set.inter_eq_left.2 (Set.smul_set_mono l)]

theorem box_ofShift_smul (k : s ∈ L.sections j) (m : MeasurableSet S) (l : S ⊆ L.window) {a} (h : box L.toCuts S z η r (substitutionOp _ a s) = 0) (b : D) :
    box L.toCuts (Aff.ofShift b • S) z η r (substitutionOp _ (b + a) s) = 0 :=
  (box_substitutionOp_act k m l ..).symm.trans (box_act_ofShift m h b)

theorem box_substitutionOp_eq_zero_iff (k : s ∈ L.sections j) (m : MeasurableSet S) {a} (l : S ⊆ L.window) (l' : Aff.ofShift (-a) • S ⊆ L.window) :
    box L.toCuts S z η r (substitutionOp _ a s) = 0 ↔ box L.toCuts (Aff.ofShift (-a) • S) z η r s = 0 :=
  ⟨fun h => by simpa using box_ofShift_smul k m l h (-a), fun h => by
    simpa [← ofShift_inv] using box_ofShift_smul (a := 0) (z := z) (η := η) (r := r) k (L.measurable_smul m _) l' (by simpa) a⟩

theorem le_substitutionOp {L : Cuts K AffineLeaf AffineTransversal} {s ρ} (h : L.Le s ρ) (k : IsWeight ρ) (a) : L.Le (substitutionOp L a s) fun i x y => ρ i x (slide (matL a) y) :=
  h.app k (isOper_slide _) <| .of_forall fun _ R _ p => (exists_mapsTo_region (isFn_slide (𝕜 := ⊥) (matL a)) R).imp fun _ u =>
    .of_forall fun _ _ _ _ m y v => le_mul_of_one_le_of_le (one_le_size.2 p.le) (m.2 _ (u y v))

theorem le_substitutionOp_act {ρ a} (h : L.Le (substitutionOp L.toCuts a s) ρ) (k : IsWeight ρ) (b : D) :
    L.Le (substitutionOp L.toCuts (b + a) (L.act (bundle w₀) (.ofShift b) s)) fun i x => ρ i (Aff.ofShift (-b) • x) := by
  have u (a) := k.comp continuous_id measurable_id (isFn_slide (𝕜 := ⊥) (matL a))
  have := le_substitutionOp (Lam.Label.le_act (j := bundle w₀) (γ := .ofShift b) (le_substitutionOp h k (-a)) (u _) fun _ => .of_forall fun _ _ _ _ _ _ => le_rfl)
    ((u _).translate ..) (b + a)
  simpa [Cocycle.translate, ofShift_inv, ofShift_smul] using this

theorem bdd_substitutionOp_act {a t} (h : L.Bdd (R + 1) t (substitutionOp L.toCuts a s)) (e : L.only .univ s = s) (b : D) :
    L.Bdd R t (substitutionOp L.toCuts (b + a) (L.act (bundle w₀) (.ofShift b) s)) := by
  choose c k using (substitutionOp L.toCuts a s).exists_bdd
  refine (le_substitutionOp_act ⟨by rw [only_substitutionOp, e], ⊥, Cuts.leOver_stair (b := fun n => if n ≤ R then t else c (n + 1)) fun n => ?_⟩
    (isMetric_stair _).1 b).bdd (.of_forall fun _ _ _ _ m => by simp [stair, Lam.level_le.2 m])
  split_ifs; exacts [h.mono (by omega) le_rfl, k _]

variable (L) in
theorem exists_bdd_box_act (h : z ∈ region Hs R) (η r₀ : ℝ) (R') : ∃ C, ∀ r ≤ r₀, ∀ (w₀ t) (a b : D) S (s : L.Fun), MeasurableSet S →
    L.Bdd (R + 1) t (box L.toCuts S z η r (substitutionOp _ a s)) →
      L.Bdd R' (t + C) (box L.toCuts (Aff.ofShift b • S) z η r (substitutionOp _ (b + a) (L.act (bundle w₀) (.ofShift b) s))) := by
  obtain ⟨⟨C, c⟩, C', c'⟩ := And.intro (exists_bdd_boxes L.toCuts h η r₀ (R + 2)) (exists_bdd_boxes L.toCuts h η r₀ R')
  refine ⟨C + C', fun r l w₀ t a b S s m k => ?_⟩
  have := box_act_ofShift (j := bundle w₀) (s := s - substitutionOp _ (-a) (box _ S z η r (substitutionOp _ a s))) (z := z) (η := η) (r := r) (a := a) m
    (by simp [box_box m m]) b
  simp only [map_sub, sub_eq_zero] at this
  rw [this, ← add_assoc]
  exact c' r l _ _ _ (bdd_substitutionOp_act (by simpa [box_box m m] using c r l S _ _ k) (by rw [only_substitutionOp, only_box .univ m, Set.univ_inter]) b)

variable (L) in
theorem exists_bdd_box_smul (h : z ∈ region Hs R) (η r₀ : ℝ) (R') : ∃ C, ∀ r ≤ r₀, ∀ (w₀ t) (a b : D) S, ∀ s ∈ L.sections (bundle w₀), MeasurableSet S →
    S ⊆ L.window → L.Bdd (R + 1) t (box L.toCuts S z η r (substitutionOp _ a s)) →
      L.Bdd R' (t + C) (box L.toCuts (Aff.ofShift b • S) z η r (substitutionOp _ (b + a) s)) :=
  (exists_bdd_box_act L h η r₀ R').imp fun _ c r l w₀ t a b S s k m u v => box_substitutionOp_act k m u .. ▸ c r l w₀ t a b S s m v

end SteinbergRankThree.Coordinates.Theta
