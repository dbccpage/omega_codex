import Gln.GaussianModel.SteinbergForms.Cycles.RelationLimits.ApproximateRelation
import Gln.GaussianModel.SteinbergForms.Cycles.BundleApproximation.Main
import Gln.GaussianModel.SteinbergForms.Cycles.TermBundle
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles
import Gln.GaussianModel.SteinbergForms.Cycles.EulerCharacteristics

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory SteinbergForms.Cycle
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι κ n n' : Type} [MulAction G P] [Fintype ι] [Fintype κ] [Finite n] [Finite n']
  {S : Variety Ω G P} {F : S.Ground} {U : Set Site} {v : ℝ} {e : G → ℝ} {c : (κ ⊕ κ ≃ ι) → ℝ}
set_option linter.unusedSectionVars false

namespace Cycle

theorem Term.abs_number_sub {Y Y' : Term Ω G P ι n} (s : Y.toStop = Y'.toStop) (M : Tuple Ω G P κ) (π g) :
    |Y.number M π g - Y'.number M π g| ≤ (2 * dist Y.top Y'.top + dist Y.rel Y'.rel) / M.unit := by
  have := M.unit_pos
  rw [number, number, ← sub_div, abs_div, abs_of_pos this, null, null, s]; gcongr
  have k (A B A' B' : Ω.Sub n) : |exc A B - exc A' B'| ≤ dist A A' + dist B B' := by
    rw [abs_sub_le_iff, dist_eq_excess_add_excess, dist_eq_excess_add_excess]; constructor
    · linarith [excess_triangle₄ A A' B, excess_triangle₄ A' B' B, exc_nonneg A' A, exc_nonneg B B']
    · linarith [excess_triangle₄ A' A B', excess_triangle₄ A B B', exc_nonneg A A', exc_nonneg B' B]
  grw [k, dist_sup, dist_inf, dist_inf, dist_inf]; simp; linarith

theorem Term.number_prod_bot (Y : Term Ω G P ι n) (M : Tuple Ω G P κ) :
    (Term.mk Y.toStop (Y.source.prod (⊥ : Ω.Sub n')) (Y.rel.prod ⊥)).number M = Y.number M := by
  ext π g; simp [number, null, top, prod_inf_pow, prod_sup_prod', excess_prod₂]

theorem Complex.Valid.coker_along {Y : Complex Ω G P ι n} (y : Y.Valid F U) (s : Y.IsSlim F v) {l a} (p : IsPath F v U l) :
    (Y.along l).coker a = (Y.coker a).along l := by
  induction l generalizing Y U with
  | nil => rfl
  | cons T l i =>
    rw [along_cons, i (y.hang s p.1 p.2.1) p.1 p.2.2]; refine congr((Term.mk T (Y.top a) $(?_)).along l)
    have k {n} [Finite n] {X : Ω.Sub n} (o : On U X) := On.indep o T.on_space p.2.1
    have d := On.mono (y.on_d a) Set.sdiff_subset
    change _ ⊔ (Y.d a).image (Y.top (a + 1) ⊓ T.space.pow n) = (Y.rel a ⊔ (Y.d a).image (Y.top (a + 1))) ⊓ T.space.pow n ⊔ _
    rw [image_inf_pow (k d) (k (X := Y.top _) (y.term _).on_top), sup_inf_pow (k (X := Y.rel a) (y.term a).on_rel)
      (k (Class.HasMap.image (X := Y.top _) d (y.term _).on_top)), hang_rel, sup_right_comm]; rfl

variable (G κ) in
def InequalityConstants.Sound (q : InequalityConstants ι) : Prop := 0 < q.C ∧ (∀ u ∈ q.W, ∀ i a, q.v ≤ u i a) ∧ ∀ p : MvPolynomial (κ × Fin 2) ℝ, (∀ k, p.degreeOf k ≤ G.m) →
  ∀ x, ∑ j, q.weight j * p.eval (fun s => x s + (q.w' + j.1)) = p.eval x

variable (G ι κ) in
theorem exists_sum_matched (β v t : ℝ) : ∃ w ≥ (1 : ℝ), t ≤ w ∧ ∃ (N : ℕ) (a : Fin N → ℝ),
    (∀ p : MvPolynomial (κ × Fin 2) ℝ, (∀ k, p.degreeOf k ≤ G.m) → ∀ x, ∑ j, a j * p.eval (fun s => x s + (w + j.1)) = p.eval x) ∧
    ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P n : Type} [MulAction G P] [Finite n]
    [Nonempty n] {S : Variety Ω G P} [S.Smooth] {F : S.Ground} {e} {c : (κ ⊕ κ ≃ ι) → ℝ} {Y : Term Ω G P ι n} {U} {M : Fin N → Tuple Ω G P κ}, S.bound = β → Integrable e →
      F.Obeys e c → Y.IsGood F v → Y.Valid F U → U.Countable → (∀ j, (M j).IsFresh F U fun _ _ => w + j.1) → ∑ j, a j * matched e c (Y.number (M j)) = 0 := by
  obtain ⟨w, h⟩ := Sheaf.exists_reach G ι κ (reach G ι (max v β))
  obtain ⟨N, a, k⟩ := exists_weights (κ × Fin 2) G.m (max 1 (max t w))
  refine ⟨max 1 (max t w), le_max_left .., by simp, N, a, k, ?_⟩
  rintro Ω _ _ _ P n _ _ _ S _ F e c Y U M rfl i o good y u f
  obtain ⟨B, V, b, -, d, r⟩ := good.exists_bundle y u (Set.countable_iUnion fun j => (M j).countable) (Set.disjoint_iUnion_right.2 fun j => (f j).off)
  replace d := Set.disjoint_iUnion_right.1 d
  rw [← matched_sum i a fun j => Term.isNice ((f j).joins (fun _ _ => le_add_of_le_of_nonneg (le_max_left ..) (by positivity)) good.slim y.sites),
    ← mul_zero (Nat.card n * B.unit), ← Variety.Ground.obeys_iff.1 o B _ b, ← matched_mul]
  congr 1; ext π g
  rw [Sheaf.euler, ← k _ (h b π g).2, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  rw [r.number (d j), (h b π g).1 _ (fun k => F.subset ((f j).mem k)) (fun k _ => (f j).width k ▸ le_add_of_le_of_nonneg (by simp) (by positivity))
    (r.liesOn.mono (d j).subset_compl_right), mul_left_comm]; simp [(f j).width]

set_option maxHeartbeats 800000 in
variable (G ι κ) in
theorem exists_inequalityConstants (β : ℝ) : ∃ k L, ∀ v, ∃ w, ∀ v' ≥ v, ∀ t, ∃ q : InequalityConstants ι, q.k = k ∧ q.L = L ∧ q.v = v ∧ q.w = w ∧ q.v' = v' ∧ t ≤ q.w' ∧ q.Sound G κ ∧
    ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {F : S.Ground} {e}
      {c : (κ ⊕ κ ≃ ι) → ℝ}, S.bound = β → Integrable e → (∀ 𝒰 (X : F.Power 𝒰), X.ground.Obeys e c) → Nearly F e c q := by
  obtain ⟨k, L, near⟩ := exists_near G ι β
  refine ⟨k, L, fun v => ?_⟩
  obtain ⟨w, W, wide, near⟩ := near v (2 * k + 2)
  refine ⟨w, fun v' le t => ?_⟩
  obtain ⟨C, pos, size, near⟩ := near v' le
  obtain ⟨w', one, big, N, a, sound, zero⟩ := exists_sum_matched G ι κ β (max size (pathSize G ι v' (2 * k + L + 4))) t
  refine ⟨⟨k, L, N, v, w, v', w', C, W, a, le, one, fun u m i a => le_of_max_le_left (wide u m i a)⟩, rfl, rfl, rfl, rfl, rfl, big,
    ⟨pos, fun u m i a => le_of_max_le_right (wide u m i a), sound⟩, ?_⟩
  intro Ω _ _ _ P _ S _ F e c hβ i obeys
  obtain ⟨X⟩ : Nonempty (F.Power (hyperfilter ℕ)) := inferInstance
  obtain ⟨X'⟩ : Nonempty (X.ground.Power (hyperfilter ℕ)) := inferInstance
  replace obeys : X'.ground.Obeys e c := have ⟨_, Y, ⟨f⟩⟩ := X.exists_flatten X'
    f.obeys rfl (by rw [Y.ext.bound_eq, X'.ext.bound_eq, X.ext.bound_eq]) (by rw [Y.ext.nhd_eq, X'.ext.nhd_eq, X.ext.nhd_eq]) (obeys _ Y)
  obtain ⟨K, _, _, _, 𝒜, tied⟩ := Small.exists_serves (ι := ι) X Nat.hyperfilter_le_atTop
  refine .of_power X i ?_
  generalize X.ground = F₁ at X' 𝒜
  rintro ⟨Y, p, l, Ns, M⟩ U η h pη small gap b lb
  have path := h.path; have slim := h.slim.mono le; have u := h.countable.union (countable_sitesOf (p ++ l))
  obtain ⟨cU, y, s, hp, hl, ⟨lp, ll⟩, hw, narrow, turns, hN, hM⟩ := h
  unfold Config.value Config.cost Term.part; dsimp only at *
  obtain lb | rfl := lb.lt_or_eq
  · rw [ite_eq_left lb, zero (X.ext.bound_eq.trans hβ) i (X'.hom.obeys rfl X'.ext.bound_eq X'.ext.nhd_eq obeys) (((y.piece_onPath slim path).isGood (V := ∅)
      ⟨slim, by simp, path.anti (by simpa using y.sites)⟩ (by simp; omega)).mono (le_max_right ..)) (y.piece slim path) u hM, abs_zero]
    exact mul_nonneg (Finset.sum_nonneg fun j _ => by have := (M j).unit_pos; unfold mass; positivity) pη.le
  obtain _ | ⟨T, _ | ⟨T', l⟩⟩ := l; simp at ll; simp at ll
  obtain ⟨Z, V, cV, z, good, t, lim, -, d₁, d₂⟩ := near 𝒜 X' (p := Y.toStop :: p) (hβ ▸ tied) Nat.hyperfilter_le_atTop (cU.union (countable_sitesOf p)) (y.koszul s hp)
    ⟨s, by simp, hp.anti (by simpa using y.sites)⟩ (by simp [lp]) (Set.union_subset_union_left _ y.sites) (fun a => by simpa using y.piece_onPath s hp) hl
    (by simpa using ll) (hw T rfl) narrow turns pη small fun u m => ⟨_, (hN ⟨u, m⟩).off, fun i => ⟨(hN _).mem i, (hN _).width i⟩, fun a l => (gap _ a l).le⟩
  generalize T :: T' :: l = l at *
  grw [rk_le_one] at d₁ d₂
  have eq : ((Y.koszul p).along l).coker b = Y.syzygy (p ++ l) b := by
    rw [(y.koszul s hp).coker_along ((y.along s hp).2.mono le) hl, y.koszul_coker s hp (by omega)]; exact (Term.after_append (by omega)).symm
  have yv := y.syzygy (a := b) slim path
  rw [ite_eq_right (lt_irrefl b)]; rw [← eq] at yv ⊢; generalize (Y.koszul p).along l = B at *
  obtain ⟨g, fix, off⟩ := GaussianFoundations.exists_copy u (Set.countable_iUnion fun j => (M j).countable) cV (Set.disjoint_iUnion_right.2 fun j => (hM j).off)
  choose M' m f using fun j => X'.exists_isFresh (M := (M j).move g) (U := V) ⟨fun k => F₁.move_mem ((hM j).mem k) g, (hM j).width,
    off.mono_right (by rw [Tuple.move_sites]; exact Set.image_mono (Set.subset_iUnion (fun j => (M j).sites) j))⟩
  rw [← sub_zero (Finset.sum ..), ← zero (X'.ext.bound_eq.trans (X.ext.bound_eq.trans hβ)) i obeys (good.mono (le_max_left ..)) z cV f, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
  have o := (f j).joins (fun _ _ => le_add_of_le_of_nonneg one (by positivity)) t z.sites
  let Z₀ : Term _ G _ ι (Unit ⊕ Unit) := ⟨Z.toStop, udiag _ _ ((B.source b).prod ⊥), udiag _ _ ((B.bounds b).prod ⊥)⟩
  have l₀ : Term.IsLim (fun _ => F₁) (fun _ => ⟨(B.coker b).toStop, (B.coker b).source.prod ⊥, (B.coker b).rel.prod ⊥⟩) Z₀ :=
    ⟨lim, ⟨inferInstance, ulim_const_eq_ultrapowerDiagonal ..⟩, inferInstance, ulim_const_eq_ultrapowerDiagonal ..⟩
  have e₀ := tendsto_const_nhds_iff.1 (l₀.matched (c := c) i X'.isLim (m j) o)
  rw [Term.number_prod_bot, funext₂ (yv.number_move fix (M j))] at e₀
  have top : Z₀.top = udiag _ _ ((B.top b).prod ⊥) := l₀.top.congr ⟨inferInstance, ulim_const_eq_ultrapowerDiagonal ..⟩ (.of_forall fun _ => by rw [Term.top, prod_inf_pow, bot_inf_eq]; rfl)
  rw [← mul_sub, abs_mul, mul_assoc, mul_assoc, e₀, abs_sub_comm]; gcongr
  refine abs_matched_sub i (Term.isNice o) (Term.isNice (Y := Z₀) o) fun π g => (Term.abs_number_sub (Y := Z) (Y' := Z₀) rfl ..).trans ?_
  rw [← tendsto_const_nhds_iff.1 (m j).unit, Tuple.move_unit, div_mul_eq_mul_div, top]
  exact div_le_div_of_nonneg_right (by linarith) (M j).unit_pos.le

end Cycle
end SteinbergForms
