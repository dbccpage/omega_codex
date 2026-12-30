import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Bogomolov.VanishingSections
import Gln.GaussianModel.MaassForms.RichFields.CompleteLattice
noncomputable section
namespace SteinbergRankThree.Isogeny.Sheaf.Bogomolov
open GaussianFoundations Lin.Sub Filter Matrix Topology
open Code (slide)
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] [Complete K] {ν ι α : Type} [Fintype ν] [Fintype ι] [Fintype α] {τ : Bool → ℍ} {f : Bool} {t v w : ν → ℤ}
  {Z : Cls ν} {D : ℕ} {V : ι → Twist τ ν} {n : ℤ} {U : Subsheaf K ν ι} {X : Finset (ℂ × Subsheaf K ν ι)} {T u δ δ' ε : ℝ} {F : α → Subsheaf K ν ι}
  {P : ℝ → Subsheaf K ν ι}

variable (V U X) in
def Above : Prop := ∀ p ∈ X, Algebraic V p.2 ∧ U ≤ p.2

namespace Frame
variable (Φ : Frame f t D V n w)

def all (U : Subsheaf K ν ι) : Subsheaf K ν Φ.κ := ⨅ b, Φ.cond (0, b) U

variable (Z U δ) in
def Reaches : Prop := ∀ Y : Finset ℂ, ∃ X, Above V U X ∧ (∀ b ∈ Y, (b, U) ∈ X) ∧ D ^ 2 * δ ≤ against Z (cls Φ.W (Φ.cut X))

variable (T F u) in
def weight (S : Subsheaf K ν Φ.κ) : ℝ := T * ∑ a, rk (S ⊓ Φ.all (F a)) - u * rk S

variable {Φ} in
theorem Reaches.mono (h : Φ.Reaches Z U δ) (l : δ' ≤ δ) : Φ.Reaches Z U δ' := fun Y => (h Y).imp fun _ k => ⟨k.1, k.2.1, by grw [l, k.2.2]⟩

theorem cond_inf (l) (A B : Subsheaf K ν ι) : Φ.cond l (A ⊓ B) = Φ.cond l A ⊓ Φ.cond l B := by simp [cond, up, preimage_inf _ _ (Φ.entire l)]

theorem all_inf (A B : Subsheaf K ν ι) : Φ.all (A ⊓ B) = Φ.all A ⊓ Φ.all B := by simp only [all, cond_inf, iInf_inf_eq]

theorem all_le_cut (h : ∀ p ∈ X, U ≤ p.2) : Φ.all U ≤ Φ.cut X :=
  Finset.le_inf fun p m => iInf_le_of_le p.1 (Monotone.of_map_inf (Φ.cond_inf _) (h p m))

theorem tendsto_cut (U : Subsheaf K ν ι) : Tendsto (fun Y : Finset ℂ => rk (Φ.cut (Y ×ˢ {U}))) atTop (𝓝 (rk (Φ.all U))) := by
  simpa [cut, Finset.inf_map, Function.comp_def, all] using (continuous_rk.tendsto _).comp (Maass.tendsto_finsetInf fun b => Φ.cond (0, b) U)

theorem dim_eq (U : Subsheaf K ν ι) :
    ∀ᶠ x in generic _, dim (sections V U f t ((times D).toFun x) n (Code.eval f (w, 0) ((times D).toFun x))) = rk (Φ.all U) := by
  have a (r : ℚ) : ∀ᶠ x in generic _, rk (Φ.all U) < r → dim (sections V U f t ((times D).toFun x) n (Code.eval f (w, 0) ((times D).toFun x))) ≤ r :=
    eventually_imp_distrib_left.2 fun l => ((Φ.tendsto_cut U).eventually_le_const l).exists.elim fun Y y =>
      (Φ.dim_le (X := Y ×ˢ {U}) (U := U) 0 (by aesop)).mono fun _ h => h.trans ((rk_mono inf_le_left).trans y)
  choose Y b using fun k : ℕ => Φ.exists_rk_le U (Nat.one_div_pos_of_nat (n := k))
  filter_upwards [eventually_countable_forall.2 a, eventually_countable_forall.2 b] with x a b
  refine (le_of_forall_lt_rat_imp_le a).antisymm (le_of_forall_pos_le_add fun ε p => ?_)
  obtain ⟨k, l⟩ := exists_nat_one_div_lt p
  grw [← l, ← b k]; exact rk_mono (Φ.all_le_cut (by aesop))

theorem le_rk_all (h : Algebraic V U) : n * rk U + degree V U f t ≤ rk (Φ.all U) :=
  ((Φ.dim_eq U).and (Φ.generic_base h.le_dim)).exists.elim fun _ k => k.1 ▸ k.2 ..

theorem rk_all_le (U : Subsheaf K ν ι) {m : ℤ} (h : m + 2 ≤ n) : rk (Φ.all U) ≤ count f t V m U + (n - m) * rk U :=
  ((Φ.dim_eq U).and (Φ.generic_base ((dim_eq_count f t V m U).and (dim_sections_le V U)))).exists.elim fun _ k => k.1 ▸ k.2.1 ▸ k.2.2 _ _ _ _ _ _ h

theorem exists_near {p : _ → Prop} (h : ∀ᶠ S in 𝓝 (Φ.all U), p S) : ∃ Y : Finset ℂ, ∀ X, Above V U X → (∀ b ∈ Y, (b, U) ∈ X) → p (Φ.cut X) := by
  obtain ⟨ε, e, h⟩ := Metric.eventually_nhds_iff.1 h
  obtain ⟨Y, y⟩ := ((Φ.tendsto_cut U).eventually_lt_const (lt_add_of_pos_right _ e)).exists
  refine ⟨Y, fun X a k => h ?_⟩
  have : Φ.cut X ≤ Φ.cut (Y ×ˢ {U}) := Finset.inf_mono fun _ => by aesop
  linarith [rk_mono this, dist_of_le (Φ.all_le_cut fun p m => (a p m).2), dist_comm (Φ.all U) (Φ.cut X)]

private theorem le_cond (h : IsWeightedMaximiser V Z T F P) (x : ∀ p ∈ X, Algebraic V p.2) (b : ℂ) (u) :
    against Z (cls Φ.W (Φ.cut X)) + D ^ 2 * Φ.weight T u F (Φ.cut X) ≤
      against Z (cls Φ.W (Φ.cut X ⊓ Φ.cond (0, b) (P u))) + D ^ 2 * Φ.weight T u F (Φ.cut X ⊓ Φ.cond (0, b) (P u)) := by
  obtain ⟨I, i, e⟩ := Φ.exists_up x b
  have z : Z.Nonneg := fun f => (h.pos f).posSemidef
  have d := (Φ.algebraic_cut x).super_map (Φ.algebraic_up (0, b) (h.algebraic u)) (A := Φ.ev (0, b)) (Φ.isMap _) z
  rw [← e, show Φ.up (0, b) I ⊔ Φ.up (0, b) (P u) = Φ.up (0, b) (I ⊔ P u) by simp [up], ← cond] at d
  simp only [← against_apply, Φ.against_up (h.algebraic u) z, Φ.against_up (i.sup (h.algebraic u)) z] at d
  have k (S) : rk S - rk (S ⊓ Φ.cond (0, b) (P u)) = exc (image (Φ.ev (0, b)) S) (Φ.up (0, b) (P u)) := by rw [excess_image_eq_excess_preimage₃ _ _ (Φ.entire _), excess_eq_rank_sub_rank_inf₂, cond]
  have r : rk (Φ.cut X ⊓ Φ.cond (0, b) (P u)) = rk (Φ.cut X) - (rk (I ⊔ P u) - rk (P u)) := by
    rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', k, ← e]; simp [up]; rfl
  have s (a) : rk (Φ.cut X ⊓ Φ.all (F a)) - rk (Φ.cut X ⊓ Φ.cond (0, b) (P u) ⊓ Φ.all (F a)) ≤ rk ((I ⊔ P u) ⊓ F a) - rk (P u ⊓ F a) := by
    have l : image (Φ.ev (0, b)) (Φ.cut X ⊓ Φ.all (F a)) ≤ Φ.up (0, b) ((I ⊔ P u) ⊓ F a) := by
      rw [show Φ.up (0, b) ((I ⊔ P u) ⊓ F a) = (Φ.up (0, b) I ⊔ Φ.up (0, b) (P u)) ⊓ Φ.up (0, b) (F a) by simp [up], e]
      exact le_inf (le_sup_of_le_left (image_mono (Φ.entire _) inf_le_left)) ((image_le_iff (Φ.entire _)).2 (inf_le_of_right_le (iInf_le _ b)))
    grw [inf_right_comm, k, l, show exc (Φ.up (0, b) ((I ⊔ P u) ⊓ F a)) (Φ.up (0, b) (P u)) = exc ((I ⊔ P u) ⊓ F a) (P u) by simp only [up, Emb.excess_hom_eq],
      excess_eq_rank_sub_rank_inf₂, inf_right_comm, inf_of_le_right (le_sup_right (a := I))]
  have s := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := .univ) fun a _ => s a) h.nonneg
  have g := h.best u _ (i.sup (h.algebraic u))
  simp only [weighted, ← against_apply, Finset.sum_sub_distrib] at g s
  rw [weight, weight, r]
  linear_combination d + (D : ℝ) ^ 2 * (g + s)

variable {Φ} in
theorem Reaches.step (h : IsWeightedMaximiser V Z T F P) (r : Φ.Reaches Z U δ) (l : P u ≤ U)
    (k : δ' + Φ.weight T u F (Φ.all (P u)) < δ + Φ.weight T u F (Φ.all U)) : Φ.Reaches Z (P u) δ' := fun Y => by
  classical
  obtain ⟨c, k, k'⟩ := exists_between k
  have t (δ S) := (show Continuous fun S => δ + Φ.weight T u F S by unfold weight; fun_prop).tendsto S
  obtain ⟨Y₁, h₁⟩ := Φ.exists_near ((t _ _).eventually_const_lt k')
  obtain ⟨Y₂, h₂⟩ := Φ.exists_near ((t _ _).eventually_lt_const k)
  have (Y : Finset ℂ) : ∃ X, Above V (P u) X ∧ (∀ b ∈ Y, (b, P u) ∈ X) ∧ D ^ 2 * c ≤ against Z (cls Φ.W (Φ.cut X)) + D ^ 2 * Φ.weight T u F (Φ.cut X) := by
    induction Y using Finset.induction with
    | empty =>
      obtain ⟨X, a, m, d⟩ := r Y₁
      exact ⟨X, fun p m => (a p m).imp_right l.trans, by simp, by grw [h₁ X a m, mul_add, d]⟩
    | insert b Y _ i =>
      obtain ⟨X, a, m, d⟩ := i
      refine ⟨insert (b, P u) X, (Finset.forall_mem_insert ..).2 ⟨⟨h.algebraic u, le_rfl⟩, a⟩, by grind, ?_⟩
      rw [cut, Finset.inf_insert, inf_comm]
      exact d.trans (Φ.le_cond h (fun p m => (a p m).1) b u)
  obtain ⟨X, a, m, d⟩ := this (Y ∪ Y₂)
  exact ⟨X, a, by grind, by linear_combination d + (D : ℝ) ^ 2 * (h₂ X a (by grind)).le⟩

private theorem exists_values (Ψ : Frame f t D V (n + 1) (w + v)) (z : Z.Nonneg) (nz : v ≠ 0) (a : Above V U X) (d s) :
    ∃ I, Algebraic (fun i => (V i).comp (slide f t (-v, 0))) I ∧ rk (Φ.cut X) + rk I = rk (Ψ.cut X) ∧
      exc I (pull (slide f t (-v, 0)) d s U) ≤ rk (Ψ.cut X) - rk (Ψ.all U) ∧
      against Z (cls Ψ.W (Ψ.cut X)) ≤ against Z (cls Φ.W (Φ.cut X)) + D ^ 2 * (against Z (cls (fun i => (V i).comp (slide f t (-v, 0))) I) +
        ((n + 1) * rk I - rk (Φ.cut X)) * (real v ⬝ᵥ Z f *ᵥ real v) - 2 * rk I * (real v ⬝ᵥ Z f *ᵥ real (w + v))) := by
  have x p m := (a p m).1
  obtain ⟨k, k'⟩ := Φ.kernel Ψ nz x Z
  obtain ⟨I, i, e⟩ := Ψ.exists_down (-v, 0) x
  have bot : Ψ.cond (-v, 0) (⊥ : Subsheaf K ν ι) = preimage (Ψ.ev (-v, 0)) ⊥ := by simp [cond, up]
  refine ⟨I, i, ?_, ?_, ?_⟩
  · rw [← rk_image (Ψ.cut X) (Ψ.entire (-v, 0)), ← bot, k, ← e, Emb.rk_eq]
  · obtain ⟨_, a, b⟩ := ((Ψ.dim_eq U).and (Ψ.dim_le (-v, 0) fun p m => (a p m).2)).exists
    have s := excess_image_eq_excess_preimage₃ (Ψ.cut X) (Ψ.up (-v, 0) U) (Ψ.entire (-v, 0))
    rw [← e, ← cond, excess_eq_rank_sub_rank_inf₂ (Ψ.cut X), up, Emb.excess_hom_eq] at s
    grw [s, ← a, b]
  · have s := (Ψ.algebraic_cut x).super_map algebraic_bot (A := Ψ.ev (-v, 0)) (Ψ.isMap _) z
    simp only [← against_apply, ← bot, k', sup_bot_eq, ← e, Ψ.against_down _ i z, cls_bot, map_zero] at s
    simp only [real_neg, mulVec_neg, dotProduct_neg, neg_dotProduct, Int.cast_add, Int.cast_one] at s
    linear_combination s

end Frame

theorem le_count (h : Algebraic V U) : degree V U f t ≤ count f t V n U - n * rk U := by
  obtain ⟨x, a, b⟩ := (h.le_dim.and (dim_eq_count f t V n U)).exists
  linarith [a f t n 0]

theorem tendsto_count (h : Algebraic V U) : Tendsto (fun n => count f t V n U - n * rk U) atTop (𝓝 (degree V U f t)) := by
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (le_count h), fun c l => ?_⟩
  obtain ⟨m, k⟩ := h.dim_le f t (half_pos (sub_pos.2 l))
  filter_upwards [eventually_ge_atTop m] with n g
  obtain ⟨x, a, b⟩ := (k.and (dim_eq_count f t V n U)).exists
  linarith [a n g 0]

variable (f t) in
theorem eventually_rk_all (h : Algebraic V U) (p : 0 < ε) : ∀ᶠ n in atTop, ∀ {D w} (Φ : Frame f t D V n w), rk (Φ.all U) < n * rk U + degree V U f t + ε := by
  obtain ⟨m, k⟩ := ((tendsto_count (f := f) (t := t) h).eventually_lt_const (lt_add_of_pos_right _ p)).exists
  filter_upwards [eventually_ge_atTop (m + 2)] with n g D w Φ
  linarith [Φ.rk_all_le U g]

variable (f w) in
theorem eventually_reaches (h : Algebraic V U) (hZ : Z.Pos) (nz : v ≠ 0) (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {D δ} (Φ : Frame f t D V n w) (Ψ : Frame f t D V (n + 1) (w + v)),
      Ψ.Reaches Z U (δ + against Z (cls V U) - tilt V Z f (real t) (real (w + v)) U + ε) → Φ.Reaches Z U (δ - tilt V Z f (real t) (real w) U) := by
  classical
  have z : Z.Nonneg := fun f => (hZ f).posSemidef
  by_cases o : (-v) ⬝ᵥ t + 1 = 0
  · exact .of_forall fun _ _ _ Φ => (Φ.odd _ o).elim
  let U' := pull _ (Affine.differentiable _) (slide_onto (f := f) (l := (-v, 0)) o) U
  let c := real v ⬝ᵥ Z f *ᵥ real v
  have pos : 0 ≤ c := by simpa using (z f).dotProduct_mulVec_nonneg (real v)
  have q : 0 < ε / 3 := by positivity
  obtain ⟨η, q', near⟩ := Metric.eventually_nhds_iff.1 (((h.pull _ _ _ : Algebraic _ U').semicontinuous hZ q).and
    (((continuous_rk.tendsto U').mul_const (-2 * (real v ⬝ᵥ Z f *ᵥ real (w + v)))).eventually_le_const (lt_add_of_pos_right _ q)))
  have big := eventually_rk_all f t h (show 0 < η / 4 by positivity)
  filter_upwards [big, (tendsto_atTop_add_const_right _ 1 tendsto_id).eventually big, eventually_ge_atTop 0] with n b₁ b₂ n₀ D δ Φ Ψ r Y
  obtain ⟨Y₁, h₁⟩ := Φ.exists_near ((continuous_rk.tendsto _).eventually_lt_const (b₁ Φ))
  obtain ⟨Y₂, h₂⟩ := Ψ.exists_near (((continuous_rk.tendsto _).eventually_lt_const (b₂ Ψ)).and
    (((continuous_rk.tendsto (Ψ.all U)).mul_const ((n + 1) * c)).eventually_le_const (lt_add_of_pos_right _ q)))
  obtain ⟨X, a, m, d⟩ := r (Y ∪ Y₁ ∪ Y₂)
  simp only [Finset.forall_mem_union] at m
  refine ⟨X, a, m.1.1, ?_⟩
  specialize h₁ X a m.1.2; specialize h₂ X a m.2
  obtain ⟨I, i, e, out : exc I U' ≤ _, s⟩ := Φ.exists_values Ψ z nz a (Affine.differentiable _) (slide_onto o)
  have l₁ := (Φ.le_rk_all h).trans (rk_mono (Φ.all_le_cut fun p m => (a p m).2))
  have l₂ := Ψ.le_rk_all h
  have r : rk U' = rk U := Emb.rk_eq ..
  simp only [id, Int.cast_add, Int.cast_one] at h₂ l₂
  obtain ⟨usc, small⟩ := near (show dist I U' < η by linarith only [dist_eq_two_mul_excess I U', h₂.1, h₁, l₂, e, out, r, q'])
  specialize usc i
  rw [h.cls_pull, ← against_apply, ← against_apply] at usc
  change _ ≤ against Z (back _ _) + _ at usc
  rw [against_slide z (isSymm_cls f), ← h.degree_eq] at usc
  have large := mul_le_mul_of_nonneg_right ((rk_le_rk_add_excess I U').trans (add_le_add_right out _)) (show 0 ≤ (n + 1) * c by positivity)
  rw [r] at small large
  have : tilt V Z f (real t) (real (w + v)) U =
      tilt V Z f (real t) (real w) U + 2 * (real v ⬝ᵥ Z f *ᵥ cls V U f *ᵥ real t) + rk U * (2 * (real v ⬝ᵥ Z f *ᵥ real (w + v)) - c) := by
    simp only [tilt, c, real_add, mulVec_add, dotProduct_add, add_dotProduct, swap (symm z f) (real w) (real v)]; ring
  simp only [real_neg, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg] at usc
  linear_combination d + s + (D : ℝ) ^ 2 * (usc + small + large + mul_le_mul_of_nonneg_right l₁ pos + h₂.2 + this)
