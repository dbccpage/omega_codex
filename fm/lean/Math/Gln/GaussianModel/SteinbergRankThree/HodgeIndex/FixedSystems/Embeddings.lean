import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.Width
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.Petridis

noncomputable section

namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Fixed

variable {Ω Ω' Ω'' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] [Tensor Ω''] [Complete Ω''] {V : Variety Ω} {V' : Variety Ω'}
  {V'' : Variety Ω''} {X Y : Sys Ω} {ε t : ℝ} {ξ h : V.Cl}

theorem ext_cls {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : V.Cl →L[ℝ] E} (h : ∀ X, V.Finite X → f (V.cls X) = g (V.cls X)) : f = g :=
  ContinuousLinearMap.ext_on dense_cls (by rintro _ ⟨X, rfl⟩; by_cases x : V.Finite X <;> simp [h, cls_of_not, x])

theorem exists_base_pair {X Y : ℕ → Sys Ω} {u v : ℝ} (x : V.powers.Over X) (y : V.powers.Over Y) (a : ∀ {Λ}, 0 ≤ Λ → V.powers.hull X Λ = min u Λ)
    (b : ∀ {Λ}, 0 ≤ Λ → V.powers.hull Y Λ = min v Λ) : ∃ (P : _) (κ : ℕ → ℝ), V.powers.Null P ∧ (∀ᶠ n in hyperfilter ℕ, 0 < κ n) ∧
      (∀ Λ ≥ 0, Tendsto (fun n => (P n * X n).hull V.const (κ n * Λ) / κ n) (hyperfilter ℕ) (𝓝 (min u Λ))) ∧
        ∀ Λ ≥ 0, Tendsto (fun n => (P n * Y n).hull V.const (κ n * Λ) / κ n) (hyperfilter ℕ) (𝓝 (min v Λ)) := by
  obtain ⟨p, h, late⟩ := V.powers.exists_base (X := ![X, Y]) (Fin.forall_fin_two.2 ⟨x, y⟩)
  refine ⟨_, fun n => (p n).2 * V.powers.unit n ^ 2, h.null, h.pos.mono fun n k => mul_pos k (V.powers.sq_unit_pos n), fun Λ l => ?_, fun Λ l => ?_⟩
  · rw [← a l, ← Family.Late.hull_eq (X := X) (late 0) l]; exact Family.tendsto_hullIn (h.null.over.mul x) h.pos l
  · rw [← b l, ← Family.Late.hull_eq (X := Y) (late 1) l]; exact Family.tendsto_hullIn (h.null.over.mul y) h.pos l

namespace PreHom
variable (φ : PreHom V V')

omit [Complete Ω] [Complete Ω'] in
theorem «over» (x : X.Over V.const V.field) : (X.map φ.emb.toPPoint).Over V'.const V'.field := x.map φ.emb V.le (fun _ => φ.const) fun _ => φ.field

theorem narrow (e : 0 < ε) : ∃ δ > 0, ∃ C > 0, ∀ X, ∀ w > 0, V.Narrow X w δ → V'.Narrow (X.map φ.emb.toPPoint) (C * w) ε := by
  obtain ⟨δ, d, C, c, h⟩ := exists_covers_map V.toPolarised φ.emb (fun _ => φ.const) V'.polarised_const_rich (half_pos e)
  obtain ⟨D, k⟩ := φ.bounded _ (half_pos e)
  refine ⟨δ, d, max D 1 * C, by positivity, fun X w p x => ?_⟩
  obtain ⟨G, g, h⟩ := h X w p x
  obtain ⟨G', g, k⟩ := k G _ (mul_pos c p) g
  exact ⟨φ.over x.1, G', V'.width_mono g (by rw [mul_assoc]; gcongr; simp), add_halves ε ▸ k.trans h⟩

theorem finite (x : V.Finite X) : V'.Finite (X.map φ.emb.toPPoint) := ⟨φ.over x.over, fun ε e => by
  obtain ⟨δ, d, C, -, h⟩ := φ.narrow e
  obtain ⟨D, k⟩ := x.covered δ d
  refine ⟨C * max D 1, ?_⟩
  filter_upwards [k, eventually_gt_atTop 0] with n k p
  rw [← Sys.map_pow _ V.le x.over, mul_assoc]
  exact (h _ _ (by positivity) (Polarised.Narrow.mono ⟨x.over.pow n, k⟩ (by gcongr; simp) le_rfl)).2⟩

theorem null {X : ℕ → Sys Ω} (x : V.powers.Null X) : V'.powers.Null fun n => (X n).map φ.emb.toPPoint := fun ε e => by
  obtain ⟨δ, d, C, c, h⟩ := φ.narrow e
  refine (x (min δ (ε / C)) (by positivity)).mono fun n x => ?_
  have := V.powers.unit_pos n
  exact (h _ (ε / C * V.powers.unit n) (by positivity) (x.mono (by gcongr; simp) (min_le_left ..))).mono (by rw [← mul_assoc, mul_div_cancel₀ _ c.ne']; rfl) le_rfl

theorem le_of_hulls {u v w Λ : ℝ} (x : V.Finite X) (y : V.Finite Y) (t0 : 0 < t) (u0 : 0 ≤ u) (v0 : 0 < v) (w0 : 0 ≤ w) (l : u < t * v)
    (hv : ∀ {L}, 0 ≤ L → V.powers.hull (up X) L = min v L) (hu : ∀ {L}, 0 ≤ L → V.powers.hull (up (X * Y)) L = min u L)
    (hw : ∀ {L}, 0 ≤ L → V'.powers.hull (up (X.map φ.emb.toPPoint)) L = min w L)
    (hy : ∀ {L}, 0 ≤ L → V'.powers.hull (up (Y.map φ.emb.toPPoint)) L = min (t * Λ) L) : Λ ≤ w := by
  have o := (rational_up (φ.finite x)).over
  obtain ⟨P, κ, p, k, tx, tz⟩ := exists_base_pair (rational_up x).over (rational_up (x.mul y)).over hv hu
  obtain ⟨Q, κ', q, k', tx', ty'⟩ := exists_base_pair (u := w) ((φ.null p).over.mul o) (rational_up (φ.finite y)).over
    (fun z => by rw [mul_comm, (φ.null p).hull_mul o z, hw z]) hy
  by_contra! lt
  have l0 := w0.trans lt.le
  have gap : 0 < t * Λ - t * w := sub_pos.2 (by gcongr)
  refine (mul_pos (sub_pos.2 ((div_lt_iff₀' t0).2 l)) gap).not_ge (ge_of_tendsto (tendsto_id.const_div_atTop (v * t * Λ * u)) ?_)
  filter_upwards [eventually_gt_atTop u] with L lu
  have L0 := u0.trans_lt lu
  replace tx := tx _ v0.le; replace tz := tz _ L0.le; replace ty' := (ty' _ (mul_nonneg t0.le l0)).sub_const (t * w)
  rw [min_self] at tx ty'; rw [min_eq_left lu.le] at tz
  refine (le_of_tendsto_of_tendsto ((tx.sub (tz.div_const t)).mul ty')
    (((((tx' _ l0).sub (tx' _ w0)).add ((tz.div_const L).const_mul Λ)).const_mul t).const_mul v) ?_).trans_eq (by simp [lt.le]; ring)
  filter_upwards [k, k', p.over, q.over, ty'.eventually_const_le gap] with n k k' o o' a
  simp only [Pi.mul_apply, up_apply] at a ⊢
  generalize n + 1 = m at a ⊢
  rw [← Sys.map_pow _ V.le y.over] at a ⊢
  rw [← Sys.map_pow _ V.le x.over, ← Sys.map_mul _ V.le o (x.over.pow m), mul_pow, ← mul_assoc (P n)]
  exact hull_map_le (k' := V'.const) φ.emb V.le (fun _ c => φ.const c) V.polarised_const_rich V'.polarised_const_rich (o.mul (x.over.pow m)) (y.over.pow m) o'.top t0 L0 k k' v0 w0 lt.le a

theorem sq_le (x : V.Finite X) (y : V.Finite Y) (v0 : 0 < V.cls X ⬝ V.cls X) (l : V.cls (X * Y) ⬝ V.cls (X * Y) < t * (V.cls X ⬝ V.cls X)) :
    V'.cls (Y.map φ.emb.toPPoint) ⬝ V'.cls (Y.map φ.emb.toPPoint) ≤ t * (V'.cls (X.map φ.emb.toPPoint) ⬝ V'.cls (X.map φ.emb.toPPoint)) :=
  have t0 : 0 < t := pos_of_mul_pos_left ((cls_dot_nonneg ..).trans_lt l) v0.le
  (div_le_iff₀' t0).1 <| φ.le_of_hulls x y t0 (cls_dot_nonneg ..) v0 (cls_dot_nonneg ..) l (hull_up x) (hull_up (x.mul y)) (hull_up (φ.finite x))
    fun z => by rw [mul_div_cancel₀ _ t0.ne', hull_up (φ.finite y) z]

theorem sq_mul_le (x : V.Finite X) (y : V.Finite Y) (p : 0 < V.cls X ⬝ V.cls X) : V'.cls (Y.map φ.emb.toPPoint) ⬝ V'.cls (Y.map φ.emb.toPPoint) ≤
    V.cls Y ⬝ V.cls Y / (V.cls X ⬝ V.cls X) * (V'.cls (X.map φ.emb.toPPoint) ⬝ V'.cls (X.map φ.emb.toPPoint)) := by
  have c : Continuous fun s : ℝ => (s • V.cls X + V.cls Y) ⬝ (s • V.cls X + V.cls Y) + s := by fun_prop
  refine ge_of_tendsto ((((c.tendsto' 0 _ (by simp)).comp tendsto_inv_atTop_nhds_zero_nat).div_const _).mul_const _) ?_
  filter_upwards [eventually_gt_atTop 0] with n z
  have := φ.sq_le (t := n ^ 2 * ((((n : ℝ)⁻¹ • V.cls X + V.cls Y) ⬝ ((n : ℝ)⁻¹ • V.cls X + V.cls Y) + (n : ℝ)⁻¹) / (V.cls X ⬝ V.cls X))) x (y.pow n) p (by
    simp only [cls_mul x (y.pow n), cls_pow y, dot_add, add_dot, smul_dot, dot_smul]
    field_simp; linarith [(Nat.cast_pos (α := ℝ)).2 z])
  rw [Sys.map_pow _ V.le y.over, cls_pow (φ.finite y), smul_dot, dot_smul, ← mul_assoc, ← sq, mul_assoc] at this
  exact le_of_mul_le_mul_left this (by positivity)

theorem exists_scale : ∃ c ≥ 0, ∀ X Y, V.Finite X → V.Finite Y →
    V'.cls (X.map φ.emb.toPPoint) ⬝ V'.cls (Y.map φ.emb.toPPoint) = c * (V.cls X ⬝ V.cls Y) := by
  obtain ⟨Z, _, z, p, -⟩ := V.exists_timelike
  replace z := Polarised.Finite.of_width z
  obtain ⟨c, p, h⟩ : ∃ c ≥ 0, ∀ X, V.Finite X → V'.cls (X.map φ.emb.toPPoint) ⬝ V'.cls (X.map φ.emb.toPPoint) = c * (V.cls X ⬝ V.cls X) := by
    refine ⟨_, div_nonneg (cls_dot_nonneg (V := V') (Z.map φ.emb.toPPoint) (Z.map φ.emb.toPPoint)) p.le, fun X x =>
      ((φ.sq_mul_le z x p).trans_eq (by ring)).antisymm ?_⟩
    obtain q | q := (cls_dot_nonneg (V := V) X X).eq_or_lt
    · simp [← q, cls_dot_nonneg]
    · grw [φ.sq_mul_le x z q]; field_simp; rfl
  refine ⟨c, p, fun X Y x y => ?_⟩
  have := h _ (x.mul y)
  simp only [Sys.map_mul _ V.le x.over y.over, cls_mul x y, cls_mul (φ.finite x) (φ.finite y), dot_add, add_dot, h X x, h Y y,
    dot_comm (V.cls Y) (V.cls X), dot_comm (V'.cls (Y.map _)) (V'.cls (X.map _))] at this
  linarith

@[simps toPreHom] def toHom (ψ : PreHom V' V) (e : ∀ A : Ω'.Sub Unit, V'.field A → φ.emb (ψ.emb A) = A) : Hom V V' where
  toPreHom := φ
  big := by
    obtain ⟨Z, _, z, p, -⟩ := V'.exists_timelike
    have ⟨n, a, _⟩ := V'.width_over z
    have : (Z.map ψ.emb.toPPoint).map φ.emb.toPPoint = Z :=
      (Sys.map_sys _ (ψ.field (V'.le n)) (ψ.field a)).trans (congr(sys $(e _ (V'.le n)) $(e _ a)).trans Z.sys_source)
    exact ⟨_, ψ.finite (.of_width z), by rwa [this]⟩

end PreHom

namespace Hom
variable (φ : Hom V V') (ψ : Hom V' V'')

theorem exists_cl : ∃ (f : V.Cl →L[ℝ] V'.Cl) (c : ℝ), 0 < c ∧ (∀ a b, f a ⬝ f b = c * (a ⬝ b)) ∧
    ∀ X, V.Finite X → f (V.cls X) = V'.cls (X.map φ.emb.toPPoint) := by
  classical
  obtain ⟨c, -, h⟩ := φ.exists_scale
  obtain ⟨Z, z, p⟩ := φ.big
  let i := Finsupp.linearCombination ℝ V.cls
  let j := Finsupp.linearCombination ℝ fun X => if V.Finite X then V'.cls (X.map φ.emb.toPPoint) else 0
  have e (a b) : j a ⬝ j b = c * (i a ⬝ i b) := by
    simp only [i, j, Finsupp.linearCombination_apply, Finsupp.sum, sum_dot, dot_sum, Finset.mul_sum]
    congr! 2 with Y - X -
    by_cases x : V.Finite X <;> by_cases y : V.Finite Y <;> simp [x, y, h, cls_of_not, mul_left_comm c]
  have d : DenseRange i := by simpa only [← Finsupp.range_linearCombination] using! dense_cls (V := V)
  obtain ⟨C, q, k⟩ := ((nef_cls _).timelike p).exists_norm_le
  have b : ∃ C, ∀ a, ‖j a‖ ≤ C * ‖i a‖ := ⟨√(3 * C * c ^ 2 * ‖V.cls Z‖ ^ 2), fun a => by
    refine abs_norm (j a) ▸ abs_le_of_sq_le_sq ((k _).trans ?_) (by positivity)
    have u : V'.cls (Z.map φ.emb.toPPoint) ⬝ j a = c * (V.cls Z ⬝ i a) := by simpa [i, j, z] using e (.single Z 1) a
    have : 2 * (V.cls Z ⬝ i a) ^ 2 - V.cls Z ⬝ V.cls Z * (i a ⬝ i a) ≤ 3 * ‖V.cls Z‖ ^ 2 * ‖i a‖ ^ 2 := by
      grw [sub_eq_add_neg, neg_le_abs, abs_mul, ← sq_abs, abs_dot_le, abs_dot_le, abs_dot_le]; linarith
    rw [u, e, h Z Z z z, mul_pow √_, Real.sq_sqrt (by positivity)]
    linarith [mul_le_mul_of_nonneg_left this (show 0 ≤ C * c ^ 2 by positivity)]⟩
  have f := LinearMap.extendOfNorm_eq d b
  exact ⟨j.extendOfNorm i, c, pos_of_mul_pos_left (h Z Z z z ▸ p) (cls_dot_nonneg ..),
    d.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) fun a b => by rw [f, f, e], fun X x => by simpa [i, j, x] using f (.single X 1)⟩

@[irreducible] def cl : V.Cl →L[ℝ] V'.Cl := φ.exists_cl.choose
@[irreducible] def scale : ℝ := φ.exists_cl.choose_spec.choose

theorem scale_pos : 0 < φ.scale := by unfold scale; exact φ.exists_cl.choose_spec.choose_spec.1
theorem scale_nonneg : 0 ≤ φ.scale := φ.scale_pos.le
@[simp] theorem cl_dot (a b : V.Cl) : φ.cl a ⬝ φ.cl b = φ.scale * (a ⬝ b) := by unfold scale cl; exact φ.exists_cl.choose_spec.choose_spec.2.1 a b
theorem finite (x : V.Finite X) : V'.Finite (X.map φ.emb.toPPoint) := φ.toPreHom.finite x
theorem cl_cls (x : V.Finite X) : φ.cl (V.cls X) = V'.cls (X.map φ.emb.toPPoint) := by unfold cl; exact φ.exists_cl.choose_spec.choose_spec.2.2 X x

theorem nef (n : Nef ξ) : Nef (φ.cl ξ) :=
  n.induction (isClosed_nef.preimage φ.cl.continuous) fun X x t p => by simpa [φ.cl_cls x] using (nef_cls _).smul p

theorem timelike (t : Timelike h) : Timelike (φ.cl h) := ((φ.nef nef_axis).timelike (by simpa using φ.scale_pos)).of_pos
  (φ.cl_dot h h ▸ mul_pos φ.scale_pos t.pos) (φ.cl_dot axis h ▸ (mul_pos φ.scale_pos t.forward).le)

theorem cl_injective : Function.Injective φ.cl := (injective_iff_map_eq_zero _).2 fun a z =>
  eq_zero_of_dot fun b => by simpa [z, φ.scale_pos.ne'] using (φ.cl_dot a b).symm

theorem scale_eq : φ.scale = φ.cl axis ⬝ φ.cl axis := by simp

theorem cl_congr {φ φ' : Hom V V'} (e : ∀ A : Ω.Sub Unit, V.field A → φ.emb A = φ'.emb A) : φ.cl = φ'.cl := ext_cls fun X x => by
  rw [φ.cl_cls x, φ'.cl_cls x]; exact congr(V'.cls (sys $(e _ (V.le x.over.source)) $(e _ x.over.kernel)))

variable (V) in
protected def id : Hom V V :=
  let φ : PreHom V V := ⟨.refl _, id, id, fun _ e => ⟨1, fun X w _ x =>
    ⟨X, by simpa, by rw [show X.map (PartialFieldEmb.refl V.field).toPPoint = X from X.sys_source]; exact (Sys.Covers.refl _ _).mono e.le⟩⟩⟩
  φ.toHom φ fun _ _ => rfl

@[simp] theorem id_apply {ι : Type} [Finite ι] (A : Ω.Sub ι) : (Hom.id V).emb A = A := rfl

@[simp] theorem cl_id : (Hom.id V).cl = .id ℝ _ := ext_cls fun X x => (cl_cls _ x).trans (congrArg _ X.sys_source)

@[simp] theorem scale_id : (Hom.id V).scale = 1 := by rw [scale_eq]; simp

def compEmb : PartialFieldEmb V.field Ω'' where
  toFun A := ψ.emb (φ.emb A)
  map_inf x y := by rw [φ.emb.map_inf x y, ψ.emb.map_inf (φ.field x) (φ.field y)]
  map_map f _ x := by rw [φ.emb.map_map f x, ψ.emb.map_map f (φ.field x)]
  map_comap f _ x := by rw [φ.emb.map_comap f x, ψ.emb.map_comap f (φ.field x)]
  rk_eq x := (ψ.emb.rk_eq (φ.field x)).trans (φ.emb.rk_eq x)
  map_perm g _ x := by rw [φ.emb.map_perm g x, ψ.emb.map_perm g (φ.field x)]

theorem map_compEmb (x : X.Over V.const V.field) : X.map (compEmb φ ψ).toPPoint = (X.map φ.emb.toPPoint).map ψ.emb.toPPoint :=
  (Sys.map_sys ψ.emb.toPPoint (φ.field (V.le x.source)) (φ.field x.kernel)).symm

def comp (ψ : Hom V' V'') (φ : Hom V V') : Hom V V'' where
  emb := compEmb φ ψ
  const x := ψ.const (φ.const x)
  field x := ψ.field (φ.field x)
  bounded ε e := by
    obtain ⟨δ, d, C, -, h⟩ := ψ.narrow e
    obtain ⟨δ, d, D, p, k⟩ := φ.narrow d
    refine ⟨C * D, fun X w q x => ?_⟩
    rw [map_compEmb φ ψ (V.width_over x), mul_assoc]
    exact (h _ _ (mul_pos p q) (k X w q (.of_width x d.le))).2
  big := let ⟨X, x, p⟩ := φ.big; ⟨X, x, by rw [map_compEmb φ ψ x.over, ← ψ.cl_cls (φ.finite x), cl_dot]; exact mul_pos ψ.scale_pos p⟩

@[simp] theorem comp_apply {ι : Type} [Finite ι] (A : Ω.Sub ι) : (ψ.comp φ).emb A = ψ.emb (φ.emb A) := rfl

@[simp] theorem cl_comp : (ψ.comp φ).cl = ψ.cl.comp φ.cl := ext_cls fun X x => by
  rw [cl_cls _ x, ContinuousLinearMap.comp_apply, cl_cls _ x, cl_cls _ (φ.finite x), ← map_compEmb φ ψ x.over]; rfl

@[simp] theorem scale_comp : (ψ.comp φ).scale = ψ.scale * φ.scale := by rw [scale_eq]; simp

end Hom
end SteinbergRankThree.Hodge.Variety
