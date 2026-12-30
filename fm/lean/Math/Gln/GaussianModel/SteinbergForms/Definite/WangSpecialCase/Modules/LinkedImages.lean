import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Modules.CycleBound

noncomputable section
namespace SteinbergForms.Minors.Modules.TranslatedGraphModules
open SteinbergRankThree.Half SteinbergRankThree.Picard SteinbergRankThree.Picard.Relations Finset Filter MvPolynomial Topology Definite.Wang
open SteinbergRankThree.Bundles (IsUnitFn)
open Definite.Wang.Slide (moves pts)
open scoped NNReal
variable [Datum] {ι α : Type} [Fintype ι] {M : Mesh (ι × Fin 2) (Fin (m + 1))} {k : ℕ} (τ : ι → Slide) {χ : Poly ι →ₗ[ℝ] ℝ}

theorem exists_unit (μ) : ∃ f, IsUnitFn f ∧ ∀ g z, (pull τ μ).1.ω g z = ‖f z‖₊ * μ.1.ω (moves τ g) (pts τ z) := Slide.exists_unit τ μ

theorem exists_pull_one {μ} (p : Minors.Positive μ) : ∃ ν, Minors.Positive ν ∧ ν.1 = pull τ μ ∧ pull 1 ν = pull τ μ :=
  ⟨⟨_, Minors.admissible_of_below (below_of_pos (ν := Slide.line τ μ) (μ := μ.1) rfl (Slide.line_pos τ p)) μ.2⟩, Slide.line_pos τ p, rfl, Subtype.ext (Slide.line_one _)⟩

namespace Germ
variable (o : Germ ι)

def slide : Minors.Germ ι := ⟨o.𝒰.map (moves τ), o.bounded.elim fun _ h => ⟨_, image_mem_map h.1, h.2.image (Slide.continuous_moves τ)⟩, o.v⟩

theorem exists_hom (q : Minors.Germ ι) (t : Tendsto (moves τ) o.𝒰 q.𝒰) (v : o.star ⊆ q.star) : ∃ φ : q.R →ₐ[ℝ] o.R, ∀ x, φ (q.res x) = o.res (rename (pull τ) x) := by
  refine ⟨Ideal.Quotient.liftₐ q.ideal (o.res.comp (rename (pull τ))) (Ideal.span_le (I := RingHom.ker (o.res.comp (rename (pull τ))))|>.2 fun x r => ?_), fun _ => rfl⟩
  refine o.res_eq_zero.2 (Ideal.subset_span (?_ : o.Relation (rename (pull τ) x)))
  obtain ⟨μ, ν⟩ | ⟨μ, ν, f, fn, kind, h⟩ := r; · simpa using .add ..
  choose u unit e using exists_unit τ
  have quot (i) := (unit (μ i)).mul (unit (ν i)).inv
  simp only [map_prod, map_sub, rename_X]
  refine .apart _ _ (fun i z => f i (pts τ z) * (u (μ i) z * (u (ν i) z)⁻¹)) (fun i => ((fn i).comp (Slide.isFn_pts τ)).mul (quot i).1)
    (fun i => (kind i).imp (Slide.line_pos τ) fun k => (k.comp (Slide.isFn_pts τ)).mul (quot i)) ((t.eventually h).mono fun g h z s => ?_)
  have k (i) : ‖f i (pts τ z) * (u (μ i) z * (u (ν i) z)⁻¹)‖₊ * (pull τ (ν i)).1.ω g z = ‖u (μ i) z‖₊ * (‖f i (pts τ z)‖₊ * (ν i).1.ω (moves τ g) (pts τ z)) := by
    have := nnnorm_ne_zero_iff.2 ((unit (ν i)).3 z)
    simp only [e, nnnorm_mul, nnnorm_inv]; field_simp
  simp only [k, e (μ _)]
  exact (h _ (v (Slide.pts_mem_star τ s))).imp (fun l i => mul_le_mul_right (l i) _) (.imp fun _ => congrArg _)

def incl : o.toGerm.R →ₐ[ℝ] o.R := (o.exists_hom 1 o.toGerm tendsto_id .rfl).choose
theorem incl_res (x) : o.incl (o.toGerm.res x) = o.res (rename (pull 1) x) := (o.exists_hom 1 o.toGerm tendsto_id .rfl).choose_spec x

def back : (o.slide τ).R →ₐ[ℝ] o.R := (o.exists_hom τ (o.slide τ) tendsto_map .rfl).choose
theorem back_res (x) : o.back τ ((o.slide τ).res x) = o.res (rename (pull τ) x) := (o.exists_hom τ (o.slide τ) tendsto_map .rfl).choose_spec x

theorem exists_has {ρ c} (h : (o.slide τ).Has 0 ρ c) : ∃ d, o.incl d = o.back τ c ∧ o.Has 0 (ρ <| pts τ ·) d := by
  obtain ⟨μ, ν, q, p, -, -, rfl, h⟩ := h
  obtain ⟨μ', p, a, x⟩ := exists_pull_one τ (p rfl)
  obtain ⟨ν', q, b, y⟩ := exists_pull_one τ q
  choose u unit e using exists_unit τ
  have quot := (unit μ).mul (unit ν).inv
  obtain ⟨c, k⟩ := Minors.Germ.exists_has_zero (o := o.toGerm) (fun R => .of_nef (quot.1.nef R)) fun z => nnnorm_pos.2 (quot.3 z)
  obtain rfl := k.eq_of_unit .one quot (by simp)
  refine ⟨_, ?_, .div ⟨μ', ν', q, fun _ => p, .of_positive p .zero, .of_positive .zero p, rfl, (eventually_map.1 h).mono fun g h z s => ?_⟩ k⟩
  · simp only [sub_zero, map_sub, ← Minors.Germ.res_X, incl_res, back_res, rename_X, x, y]
  have := nnnorm_ne_zero_iff.2 ((unit ν).3 z)
  simp only [a, b, e, h _ (Slide.pts_mem_star τ s), Pi.mul_apply, nnnorm_mul, nnnorm_inv]; field_simp

theorem exists_deg {x} (h : x ∈ (o.slide τ).deg M k) :
    ∃ d, o.incl d = o.back τ x.2 ∧ (fun γ : o.stab => x.1 ⟨_, Slide.conjs_mem τ γ.2⟩, d) ∈ o.deg M k := by
  induction h using Submodule.pow_induction_on_left' with
  | algebraMap r => exact ⟨algebraMap _ _ r, by simp, Submodule.algebraMap_mem r⟩
  | add _ _ _ _ _ a b => obtain ⟨_, x, a⟩ := a; obtain ⟨_, y, b⟩ := b; exact ⟨_, by simp [x, y], add_mem a b⟩
  | mem_mul y h i _ _ b =>
    obtain ⟨_, e, b⟩ := b
    suffices ∃ d, o.incl d = o.back τ y.2 ∧ (fun γ : o.stab => y.1 ⟨_, Slide.conjs_mem τ γ.2⟩, d) ∈ o.deg M 1 by
      obtain ⟨_, x, a⟩ := this
      rw [Nat.succ_eq_one_add]; exact ⟨_, by simp [x, e], Minors.Germ.mul_mem_deg a b⟩
    induction h using Submodule.span_induction with
    | mem y h =>
      obtain ⟨l, f, h, e⟩ := h
      exact (o.exists_has τ h).imp fun d h => ⟨h.1, Minors.Germ.lin_le ⟨fun _ => l _, _, h.2, fun γ z p a => e _ _ _ (Slide.pts_smul τ .. ▸ Slide.above_pts τ a)⟩⟩
    | zero => exact ⟨0, by simp, zero_mem _⟩
    | add _ _ _ _ a b => obtain ⟨_, x, a⟩ := a; obtain ⟨_, y, b⟩ := b; exact ⟨_, by simp [x, y], add_mem a b⟩
    | smul c _ _ a => obtain ⟨_, x, a⟩ := a; exact ⟨_, by simp [x], Submodule.smul_mem _ c a⟩

end Germ

variable (M k) in
def families : AddSubgroup (((ι → LeafGroup) → (ι × Fin 2 → Fin (m + 1)) → Spot ι → ℝ) × Poly ι) where
  carrier := {x | ∀ o : Germ ι, ∀ᶠ g in o.𝒰, ∃ d, o.incl d = o.res x.2 ∧ (fun γ => x.1 (γ.1 • g) o.corner, d) ∈ o.deg M k}
  zero_mem' o := .of_forall fun _ => ⟨0, by simp, zero_mem _⟩
  add_mem' a b o := ((a o).and (b o)).mono fun _ ⟨⟨c, x, a⟩, d, y, b⟩ => ⟨c + d, by simp [x, y], add_mem a b⟩
  neg_mem' a o := (a o).mono fun _ ⟨c, x, a⟩ => ⟨-c, by simp [x], neg_mem a⟩

theorem pull_mem {x} (h : x ∈ Minors.families M k) : (x.1 ∘ moves τ, rename (pull τ) x.2) ∈ families M k := fun o =>
  (eventually_map.1 (h (o.slide τ))).mono fun g h => by simpa only [Function.comp_apply, Slide.moves_smul, Germ.back_res] using! o.exists_deg τ h

theorem Bounded.exists_le [Fintype α] (h : Bounded χ) (t : α → Poly ι) : ∃ C, ∀ x, ∀ ε > 0,
    (∀ o : Germ ι, ∃ c : α → ℝ, ∑ a, |c a| ≤ ε ∧ o.res x = ∑ a, c a • o.res (t a)) → |χ x| ≤ ε * C := by
  classical
  refine (h (univ.image t)).imp fun C h x ε p k => (inv_mul_le_iff₀ p).1 ?_
  simpa [abs_of_pos p] using h (ε⁻¹ • x) fun o => by
    obtain ⟨c, l, e⟩ := k o
    refine ⟨fun y => ε⁻¹ * ∑ a with t a = y, c a, fun y => ?_, ?_⟩
    · grw [abs_mul, abs_sum_le_sum_abs, sum_le_univ_sum_of_nonneg (by simp), l]; simp [abs_of_pos p, p.ne']
    · simp only [map_smul, mul_smul, ← smul_sum, e, sum_smul]
      rw [← sum_fiberwise_of_maps_to (g := t) (fun _ => mem_image_of_mem t) fun a => c a • o.res (t a)]
      exact congrArg _ (sum_congr rfl fun _ _ => sum_congr rfl (by simp +contextual))

theorem Bounded.tendsto (h : Bounded χ) {L : Filter α} {x : α → _} (f : ∀ a, x a ∈ families M (k + 1))
    (t : ∀ v p, Tendsto (fun y : α × _ => (x y.1).1 y.2 v p) (L.comap Prod.fst) (𝓝 0)) : Tendsto (fun a => χ (x a).2) L (𝓝 0) := by
  obtain ⟨X, _, T, q, e⟩ := exists_expansion M k
  obtain ⟨C, le⟩ := h.exists_le fun i => rename (pull 1) (T i)
  replace t (v) : Tendsto (fun y : α × (X → _) => ∑ i, |ryserPolarForm (q i) ((x y.1).1 (y.2 i) v)|) (L.comap Prod.fst) (𝓝 0) := by
    simp only [ryserPolarForm_apply]
    exact (tendsto_finsetSum _ fun i _ => (tendsto_finsetSum _ fun S _ => ((t v _).comp (f := fun y : α × (X → _) => (y.1, y.2 i))
      (tendsto_comap_iff.2 tendsto_comap)).const_smul _).abs).mono_right (by simp)
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt p C
  filter_upwards [eventually_comap.1 (eventually_all.2 fun v => (t v).eventually_le_const p)] with a small
  grw [Real.dist_0_eq_abs, le _ δ p fun o => ?_]; linarith
  obtain ⟨⟨g, c, eq, d⟩, γ, e⟩ := And.intro (f a o).exists (e o.toGerm)
  exact ⟨_, small (a, fun i => (γ i).1 • g) rfl o.corner, eq.symm.trans ((congrArg o.incl (e _ d)).trans (by simp only [map_sum, map_smul, o.incl_res]))⟩

variable (χ) in
def push : Minors.Poly ι →ₗ[ℝ] ℝ := χ ∘ₗ (rename (pull τ)).toLinearMap

theorem IsCycle.push (h : IsCycle χ) : Minors.IsCycle (push τ χ) := by
  refine ⟨fun T => ?_, fun {μ ν} l x => by simpa [TranslatedGraphModules.push] using h.vertical (μ := pull τ μ) (ν := pull τ ν) ⟨Slide.line_below τ l.1, Slide.line_below τ l.2⟩ _⟩
  obtain ⟨C, le⟩ := h.bounded.exists_le fun t : T => rename (pull τ) t.1
  refine ⟨_, fun x k => le _ (#T + 1) (by positivity) fun o => ?_⟩
  obtain ⟨c, l, e⟩ := k (o.slide τ)
  refine ⟨(c ·), (sum_le_sum fun _ _ => l _).trans (by simp), ?_⟩
  simpa only [map_sum, map_smul, o.back_res, ← sum_coe_sort T] using! congrArg (o.back τ) e

theorem IsCycle.linked [Fintype α] (h : IsCycle χ) (τ : α → ι → Slide) : Linked (fun j => TranslatedGraphModules.push (τ j) χ) (moves <| τ ·) := by
  refine ⟨fun _ => h.push _, fun {M k F x} fam ⟨y, vert, small⟩ t => ?_⟩
  refine (h.bounded.tendsto (fun i => sub_mem (sum_mem (t := univ) fun j _ => pull_mem (τ j) (fam i)) (pull_mem 1 (vert i).1)) fun v p => ?_).congr fun i => ?_
  · simpa [Prod.fst_sum] using (t v p).sub (small v p)
  simpa [Prod.snd_sum, TranslatedGraphModules.push] using (h.push 1).eq_zero_of_mem_verticalIdeal (vert i).2

end SteinbergForms.Minors.Modules.TranslatedGraphModules
