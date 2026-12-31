import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.Crossing.Length
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.Crossing.Places
import Gln.GaussianModel.QuaternionForms.GlobalCurve.PolynomialRules.Kernels

noncomputable section
namespace QuaternionForms.Global.Export.Crossing
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Integers Lin.Sub Filter Topology
open GaussianFoundations.Sheaf (sheaf sat height)
open scoped Classical ENNReal
variable {Λ : Lin} [World Λ] {Θ : Theta Λ} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {L : Type} [CField L] {φ : OpsIn L Λ} {α : Translations L Z}
  {M : Model N} {j k w : ℕ} {B C : Profile Z} {S T : Λ.Sub (Fin k × Fin w)} {d : Poly₂ (Const L)} {F G : Λ.Sheaf (Fin w)}
  {J : Submodule (Entire L)ᵐᵒᵖ (Poly (Entire L))}

def pad : (Fin k × Fin w → Const L) →ₗ[(Const L)ᵐᵒᵖ] Poly₂ (Const L) where
  toFun x n := .onFinset (.range k) (fun m => if h : m < k ∧ n < w then x (⟨m, h.1⟩, ⟨n, h.2⟩) else 0) (by simp +contextual)
  map_add' _ _ := by ext n m : 2; by_cases h : m < k ∧ n < w <;> simp [h]
  map_smul' _ _ := by ext n m : 2; by_cases h : m < k ∧ n < w <;> simp [h]

@[simp] theorem pad_apply (x : Fin k × Fin w → Const L) (n m) : pad x n m = if h : m < k ∧ n < w then x (⟨m, h.1⟩, ⟨n, h.2⟩) else 0 := rfl

variable (φ) in
def polys (T : Λ.Sub (Fin k × Fin w)) : Submodule (Const L)ᵐᵒᵖ (Poly₂ (Const L)) := (vecs φ.consts T).map pad

theorem mem_polys : d ∈ polys φ T ↔ (∀ n, d n ∈ width _ k) ∧ (∀ n, w ≤ n → d n = 0) ∧ (fun q : Fin k × Fin w => d q.2 q.1) ∈ vecs φ.consts T := by
  refine ⟨?_, fun ⟨a, b, m⟩ => ⟨_, m, ?_⟩⟩
  · rintro ⟨x, m, rfl⟩
    exact ⟨fun _ => mem_width.2 fun _ l => by simp [l.not_gt], fun _ l => Finsupp.ext (by simp [l.not_gt]), by simpa⟩
  · ext n m : 2
    rw [pad_apply]; split; rfl
    obtain l | l : k ≤ m ∨ w ≤ n := by omega
    exacts [(mem_width.1 (a n) m l).symm, by simp [b n l]]

@[gcongr] theorem polys_mono (l : S ≤ T) : polys φ S ≤ polys φ T := Submodule.map_mono (vecs_mono l)

theorem eventually_width (v : Poly (Const L)) : ∀ᶠ k in atTop, v ∈ width _ k :=
  (eventually_all_finset v.support).2 (fun n _ => eventually_gt_atTop n) |>.mono fun _ h => h

theorem eventually_rows (h : ∀ n, w ≤ n → d n = 0) : ∀ᶠ k in atTop, ∀ n, d n ∈ width _ k :=
  (eventually_all.2 fun n : Fin w => eventually_width (d n)).mono fun _ e n => (lt_or_ge n w).elim (e ⟨n, ·⟩) fun l => by simp [h n l]

variable (φ M) in
def Under (F : Λ.Sheaf (Fin w)) (Y : ℕ → Submodule (Const L)ᵐᵒᵖ (Poly₂ (Const L))) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (X : Λ.Sub κ) (f : Mat κ (Fin w)), Bdl X ∧ M.Off X ∧ (sheaf X).map f = F ∧
    ∀ᶠ k in atTop, ∃ S : Λ.Sub (Fin k × κ), Neutral S ∧ M.Values S X ∧ Y k ≤ polys φ (S.map (f.right _))

namespace Under
variable {Y Y' : ℕ → Submodule (Const L)ᵐᵒᵖ (Poly₂ (Const L))}

theorem of_good {X : Λ.Sub (Fin w)} (g : M.Good X) (o : M.Off X) : Under φ M (sheaf X) fun k => polys φ (M.Γ k X) :=
  ⟨_, inferInstance, X, 1, g.bdl, o, by simp, .of_forall fun k => ⟨_, (g.sections o k).neutral, (g.sections o k).values, polys_mono fun x m => ⟨x, m, by simp⟩⟩⟩

theorem mono (h : Under φ M F Y) (l : Y' ≤ Y) : Under φ M F Y' :=
  let ⟨κ, _, X, f, b, o, e, h⟩ := h; ⟨κ, _, X, f, b, o, e, h.mono fun k ⟨S, n, v, m⟩ => ⟨S, n, v, (l k).trans m⟩⟩

theorem sup : Under φ M F Y → Under φ M G Y' → Under φ M (F ⊔ G) (Y ⊔ Y') := by
  rintro ⟨κ, _, X, f, b, o, rfl, h⟩ ⟨μ, _, X', g, b', o', rfl, h'⟩
  refine ⟨_, inferInstance, X.prod X', f.copair g, Bdl.prod b b', Class.prod _ o o', ?_, ?_⟩
  · rw [Sheaf.sheaf_prod b b']
    refine le_antisymm (map_le_iff.2 fun t m => Lin.Sub.mem_sup.2 ⟨_, ⟨_, (mem_prod.1 m).1, rfl⟩, _, ⟨_, (mem_prod.1 m).2, rfl⟩, by simp⟩)
      (sup_le (map_le_iff.2 fun t m => ⟨Sum.elim t 0, by simpa⟩) (map_le_iff.2 fun t m => ⟨Sum.elim 0 t, by simpa⟩))
  filter_upwards [h, h'] with k ⟨S, n, v, l⟩ ⟨S', n', v', l'⟩
  refine ⟨S.map (Mat.inl.right _) ⊔ S'.map (Mat.inr.right _), by in_class,
    ((v.map _).mono le_rfl (map_le_iff.2 fun _ m => by simpa)).sup ((v'.map _).mono le_rfl (map_le_iff.2 fun _ m => by simpa)),
    sup_le (l.trans (polys_mono ?_)) (l'.trans (polys_mono ?_))⟩
  · grw [← le_sup_left]; exact map_le_iff.2 fun x m => ⟨_, ⟨x, m, rfl⟩, by simp⟩
  · grw [← le_sup_right]; exact map_le_iff.2 fun x m => ⟨_, ⟨x, m, rfl⟩, by simp⟩

theorem rank (h : Under φ M F Y) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ k in atTop, ∃ T : Λ.Sub (Fin k × Fin w), Neutral T ∧ Y k ≤ polys φ T ∧ rk T ≤ k * w - height F + ε := by
  obtain ⟨κ, _, X, f, b, o, rfl, h⟩ := h
  filter_upwards [h, ((tendsto_h1 (isSubbundlePair_bot b)).comp tendsto_natCast_atTop_atTop).eventually_le_const p] with k ⟨S, n, v, l⟩ (e : h1 _ _ _ ≤ _)
  refine ⟨_, Neutral.map n, l, ?_⟩
  have a := h0_sub_h1 ⊥ X k; have c := GaussianFoundations.Rules.le_h0_bot (Bdl.inf b (Y := ker f) (by in_class)) le_rfl k
  have r := rk_le_card (X.map f)
  simp only [ht_bot, rk_bot, Nat.card_fin] at a r
  rw [Sheaf.height_map_sheaf f b]
  linear_combination v.rk_map_le n b o f + a + c + e + (k : ℝ) * r - (k : ℝ) * rk_exact f X

end Under

theorem Pair.rank (h : Pair M w B C) {ε : ℝ} (p : 0 < ε) : ∀ᶠ k in atTop,
    Neutral (M.D k w B ⊔ M.D k w C) ∧ k * w - height (cross M w B C) - ε ≤ rk (M.D k w B ⊔ M.D k w C) := by
  have b := (h.left.good w).copy M.swap; have c := (h.right.good w).copy M.swap; have o := M.off_K w
  filter_upwards [((tendsto_h1 (isSubbundlePair_bot (b.inf c).bdl)).comp tendsto_natCast_atTop_atTop).eventually_le_const p] with k (e : h1 _ _ _ ≤ _)
  refine ⟨Neutral.sup (b.sections (o _) k).neutral (c.sections (o _) k).neutral, ?_⟩
  have r := rk_sup_add_inf (M.D k w B) (M.D k w C); have r' := rk_sup_add_inf (perm M.swap (M.K w B)) (perm M.swap (M.K w C))
  have a := h0_sub_h1 ⊥ (perm M.swap (M.K w B) ⊓ perm M.swap (M.K w C)) k
  unfold Model.D at *
  rw [← b.Γ_inf c (o _) (o _), b.rk_Γ (o _), c.rk_Γ (o _), (b.inf c).rk_Γ (Class.inf _ (o _) (o _))] at r
  rw [← Hom.map_sup, h.sup_K, Lax.map_top, rk_top, Nat.card_fin] at r'; rw [ht_bot, rk_bot] at a
  rw [cross, Sheaf.height_sheaf_sup b.bdl c.bdl]
  linear_combination GaussianFoundations.Rules.le_h0_bot b.bdl le_rfl k + GaussianFoundations.Rules.le_h0_bot c.bdl le_rfl k + a + e - r + (k : ℝ) * r'

variable [Large Λ] (p : φ.PresentsCover N α)

include p in
theorem rk_polys (s : Neutral S) (t : Neutral T) : Rk (polys φ S) (polys φ T) = .ofReal (exc S T) :=
  (Gauge.map_eq _ (fun x y e => funext fun q => by simpa using congrArg (· q.2 q.1) e) ..).trans (p.onto_consts.rk_vecs s t)

theorem Pair.colength_le (h : Pair M w B C) :
    (M.kernels p).colength w ((M.kernels p).lat B w ⊔ (M.kernels p).lat C w) ≤ .ofReal (height (cross M w B C)) := by
  refine Gauge.le_of_fg _ fun Y l ⟨s, e⟩ => ENNReal.le_of_forall_pos_le_add fun ε q _ => ?_
  have z (d : Poly₂ (Const L)) (m : d ∈ s) n (k : w ≤ n) : d n = 0 := Finsupp.ext fun i =>
    let ⟨v, m, e⟩ := (mem_box.1 (l (e ▸ Submodule.subset_span m))).1 i; e n ▸ mem_width.1 m n k
  obtain ⟨k, ⟨n, r⟩, m⟩ := ((h.rank (ε := ε) q).and ((eventually_all_finset s).2 fun d m => eventually_rows (z d m))).exists
  have le {P J} (m : M.Mild P) (l : (M.kernels p).lat P w ≤ J) : polys φ (M.D k w P) ≤ (M.kernels p).sections J := fun d h =>
    Submodule.span_mono (by exact fun _ ⟨m, v, s, a, b⟩ => ⟨m, v, s, fun i => l (a i), b⟩) ((M.mem_D p m (mem_polys.1 h).1).2 (mem_polys.1 h).2)
  refine (Gauge.mono _ (X' := polys φ (⊤ : Λ.Sub (Fin k × Fin w))) (Y' := polys φ (M.D k w B ⊔ M.D k w C))
    (e ▸ Submodule.span_le.2 fun d i => mem_polys.2 ⟨m d i, z d i, by simp⟩) ?_).trans ?_
  · rw [polys, p.onto_consts.vecs_sup (((h.left.good w).copy _).sections (M.off_K ..) k).neutral
      (((h.right.good w).copy _).sections (M.off_K ..) k).neutral (X := M.D k w B) (Y := M.D k w C), Submodule.map_sup]
    exact sup_le (le h.left le_sup_left) (le h.right le_sup_right)
  · grw [rk_polys p (by simp) n, ← ENNReal.ofReal_coe_nnreal (p := ε), ← ENNReal.ofReal_add_le]
    apply ENNReal.ofReal_le_ofReal; simp [exc]; linarith

theorem exists_under (h : ∀ v ∈ J, v ∈ width _ w ∧ (fun i : Fin w => v i) ∈ lifts φ F) {Y} (g : Submodule.FG Y) (l : Y ≤ (M.kernels p).sections J) :
    ∃ G, Almost G F ∧ Under φ M G fun _ => Y := by
  let Q (Y : Submodule (Const L)ᵐᵒᵖ (Poly₂ (Const L))) := ∃ G, Almost G F ∧ Under φ M G fun _ => Y
  have sup {Y Y'} : Q Y → Q Y' → Q (Y ⊔ Y') := fun ⟨_, a, u⟩ ⟨_, b, v⟩ => ⟨_, a.sup b, u.sup v⟩
  have mono {Y Y'} (l : Y' ≤ Y) : Q Y → Q Y' := fun ⟨_, a, u⟩ => ⟨_, a, u.mono fun _ => l⟩
  induction Y, g using Submodule.fg_induction with
  | sup _ _ _ _ a b => exact sup (a (le_sup_left.trans l)) (b (le_sup_right.trans l))
  | singleton d =>
  rw [Submodule.span_singleton_le_iff_mem] at l
  induction l using Submodule.span_induction with
  | zero => exact ⟨sheaf ⊥, .of_le (by simp), (Under.of_good (M.good_neutral (by simp)) (by simp)).mono fun _ => by simp⟩
  | add _ _ _ _ a b =>
    exact mono (by simpa using Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) (Submodule.mem_span_singleton_self _)) (sup a b)
  | smul _ _ _ a => exact mono (Submodule.span_singleton_smul_le ..) a
  | mem d m =>
  obtain ⟨m, v, s, mem, t, van⟩ := m
  let u (j : Fin m) (i : Fin w) := v j i
  have tame r i : eqns u r i ∈ (M.kernels p).tame := by
    cases i
    · simp only [eqns, Sum.elim_inl]; split; exacts [one_mem _, zero_mem _]
    · exact neg_mem (t ..).1
  have off r i : eqns u r i ⫫ M.frame := by
    cases i
    · exact ite_apart one_apart zero_apart
    · exact neg_apart (CSubring.Ty.coe_apart (t ..).2)
  have b := Op.null_mem fun r i => Model.Tame.isBundle_of_tame ((M.mem_tame p).1 (tame r i))
  have z n (l : w ≤ n) : d n = 0 := Kernels.Vanishes.eq_zero (T := M.kernels p) (by simpa [fun i => mem_width.1 (h _ (mem i)).1 n l] using van n)
  refine ⟨_, almost_graph p (fun j => (h _ (mem j)).2) b, _, _, _, _, b, Op.null_mem fun r i => M.off_graph.2 (off r i), rfl, ?_⟩
  filter_upwards [eventually_rows z, eventually_all.2 fun j => eventually_width (s j)] with k a c
  refine ⟨_, p.onto_consts.mem_col _, (M.values_null p off (s := Sum.elim (d ·) s) (Sum.rec (a ·) c)).2 fun r => ?_,
    (Submodule.span_singleton_le_iff_mem ..).2 (mem_polys.2 ⟨a, z, fun x => ⟨_, mem_col.2 ⟨x, fun _ => rfl⟩, by simp⟩⟩)⟩
  simpa [eqns, u, sub_eq_add_neg] using van r

theorem Pair.le_colength (h : Pair M w B C) (le : cross M w B C ≤ F) (m : ∀ v ∈ J, v ∈ width _ w ∧ (fun i : Fin w => v i) ∈ lifts φ F) :
    area F ≤ (M.kernels p).colength w J := by
  refine ENNReal.le_of_forall_pos_le_add fun ε q _ => ?_
  have q : (0 : ℝ) < ε / 3 := by simpa
  obtain ⟨j, few⟩ := h.exists_width q
  let X := polys φ (⊤ : Λ.Sub (Fin j × Fin w))
  have key Y (l : Y ≤ X ⊓ (M.kernels p).sections J) (g : Y.FG) : Rk Y ⊥ + area F ≤ .ofReal (j * w + ε) := by
    obtain ⟨G, a, u⟩ := exists_under p m g (l.trans inf_le_right)
    replace u : Under φ M (G ⊔ cross M w B C) _ :=
      u.sup ((Under.of_good ((h.left.good w).copy _) (M.off_K ..)).sup (.of_good ((h.right.good w).copy _) (M.off_K ..)))
    obtain ⟨k, jk, ⟨n, r⟩, T, t, i, r'⟩ := ((eventually_ge_atTop j).and ((h.rank q).and (u.rank q))).exists
    simp only [Pi.sup_apply, sup_le_iff] at i
    have sub {P} (m : M.Mild P) (l : polys φ (M.D k w P) ≤ polys φ T) : M.D k w P ≤ T := excess_eq_zero₂.1 <| le_antisymm (ENNReal.ofReal_eq_zero.1 <|
      (rk_polys p (((m.good w).copy _).sections (M.off_K ..) k).neutral t).symm.trans (Gauge.eq_zero _ l)) (by simp)
    have y : Y ≤ polys φ (T.comap ((Mat.widen jk).left _)) := fun d m => by
      obtain ⟨a, b, -⟩ := mem_polys.1 (l m).1
      refine mem_polys.2 ⟨a, b, fun x => (congrArg (· ∈ T) (funext fun q => ?_)).mp ((mem_polys.1 (i.1 m)).2.2 x)⟩
      obtain c | c := lt_or_ge q.1.1 j
      · simp [c]
      · simp [mem_width.1 (a _) _ c]
    have e := (rk_le_rk_add_excess _ _).trans (add_le_add (few k jk) (excess_comap_le₄ _ T _))
    rw [excess_of_ge₂ (sup_le (sub h.left i.2.1) (sub h.right i.2.2))] at e
    grw [y, show ⊥ = polys φ (⊥ : Λ.Sub (Fin j × Fin w)) by simp [polys], rk_polys p (Neutral.comap t) (by simp), (a.sup (.of_le le)).area_le,
      Crossing.area_eq (by simp [h.full]), ← ENNReal.ofReal_add (by simp) (sub_nonneg.2 (Places.hiddenDegree_le_height _)), excess_bot₂]
    exact ENNReal.ofReal_le_ofReal (by linarith [Places.hiddenDegree_nonneg (G ⊔ cross M w B C)])
  have a := add_le_of_le_tsub_right_of_le (by simpa using key ⊥ bot_le Submodule.fg_bot) <| Gauge.le_of_fg Rk fun Y l g =>
    ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans (key Y l g))) (key Y l g)
  have e : Rk X ⊥ = .ofReal (j * w) := by
    rw [show ⊥ = polys φ (⊥ : Λ.Sub (Fin j × Fin w)) by simp [polys], rk_polys p (by simp) (by simp)]; simp
  have s := Rk.inf_right X ((M.kernels p).sections J) ⊥
  rw [inf_bot_eq, e] at s
  grw [ENNReal.ofReal_add_le, s, add_right_comm, add_comm, ENNReal.ofReal_coe_nnreal] at a
  refine (ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans s.ge)) a).trans
    (add_le_add (Gauge.mono_left _ fun d m => mem_box.2 ⟨fun i => ?_, by simp⟩) le_rfl)
  have z := (mem_polys.1 m).2.1
  exact ⟨.onFinset (.range w) (d · i) fun n => by contrapose; simp +contextual [z], mem_width.2 (by simp +contextual [z]), fun _ => rfl⟩

end QuaternionForms.Global.Export.Crossing
