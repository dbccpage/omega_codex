import Gln.GaussianModel.Varieties.Descent.Model
import Gln.GaussianModel.Varieties.Descent.Regular
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent Filter Finset
variable {F R σ : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {S : Blocks} {g g' : S.ι → ℤ} {f f' v : S.Ring}

def proj (g : S.ι → ℤ) : S.Ring →ₗ[Qbar] S.Ring := (S.var Qbar).O.proj g

theorem proj_mem : proj g f ∈ S.sections g := (S.var Qbar).O.proj_mem g f
theorem proj_eq (m : f ∈ S.sections g) : proj g' f = if g = g' then f else 0 := by convert! (S.var Qbar).O.proj_eq_ite (h := g) m g'
theorem mul_mem_sections (a : f ∈ S.sections g) (b : f' ∈ S.sections g') : f * f' ∈ S.sections (g + g') := (S.var Qbar).mul_mem (g := g) a b rfl
theorem axis_mem (n j) : axis S n j ∈ S.sections ((1 : ℤ) • unit S n) := ⟨_, by rw [one_smul]; exact S.axes_mem .., rfl⟩
theorem unit_pos {n} (h : 0 < n) (k) : 0 < unit S n k := Nat.cast_pos.2 (S.units_pos h k)

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem proj_mem_mark {m : S.Mark} {n} (h : f ∈ markSpace m n) : proj g f ∈ markSpace m n := by
  suffices (S.var Qbar).Homog ((m.ideal (S.units n)).map S.reduce) from this.out g h
  rw [Blocks.Mark.ideal, Ideal.map_iSup]
  suffices ∀ i, (S.var Qbar).Homog (.map S.reduce (((m i).ideal (S.units n i)).map (MvPolynomial.rename (R := Qbar) (⟨i, ·⟩)))) from inferInstance
  intro i
  have a : ((m i).product (S.units n i)).IsHomogeneous (MvPolynomial.homogeneousSubmodule _ Qbar) :=
    let H : Submonoid (Ideal (MvPolynomial (S.factor i).Var Qbar)) := ⟨⟨{I | I.IsHomogeneous (MvPolynomial.homogeneousSubmodule _ Qbar)}, .mul⟩, by simpa using .top _⟩
    H.list_prod_mem (List.forall_mem_map.2 fun _ _ => H.pow_mem (Ideal.homogeneous_span _ _ fun _ => And.right) _)
  replace a := a.sup (Ideal.homogeneous_span _ (MvPolynomial.map (Int.castRingHom Qbar) '' (S.factor i).eqs)
    (Set.forall_mem_image.2 fun _ m => (Factor.homogeneous _ m).imp fun _ h => h.map _))
  obtain ⟨s, e⟩ := (Ideal.IsHomogeneous.iff_exists (MvPolynomial.homogeneousSubmodule _ Qbar) ((m i).ideal (S.units n i))).1 fun d f h j => (h j).imp fun k h =>
    DirectSum.coe_decompose_mul_add_of_left_mem (MvPolynomial.homogeneousSubmodule _ Qbar) (MvPolynomial.isHomogeneous_X_pow j k) (b := f) ▸ a (k + d) h
  rw [e, Ideal.map_span, Ideal.map_span]
  exact RamanujanBound.Variety.homog_span _ (by rintro _ ⟨_, ⟨_, ⟨⟨f, d, h⟩, -, rfl⟩, rfl⟩, rfl⟩; exact ⟨_, _, Blocks.aeval_mem_forms (A := Qbar) h, congrArg _ congr($(MvPolynomial.rename_eq_aeval _) f).symm⟩)

theorem Var.HasDeg.mul {N : Type} [Ring N] {v : Var σ N} {d e o p} (h : v.HasDeg d o) (k : v.HasDeg e p) : v.HasDeg (d + e) (o * p) :=
  ⟨fun a => by rw [← mul_assoc, h.1, mul_assoc, k.1, mul_assoc, add_assoc], fun j => (h.2 j).mul_right (k.2 j)⟩

theorem Var.HasDeg.add {N : Type} [Ring N] {v : Var σ N} {d o p} (h : v.HasDeg d o) (k : v.HasDeg d p) : v.HasDeg d (o + p) :=
  ⟨fun a => by rw [mul_add, add_mul, h.1, k.1], fun j => (h.2 j).add_right (k.2 j)⟩

theorem Var.HasDeg.zero {N : Type} [Ring N] {v : Var σ N} {d} : v.HasDeg d 0 := ⟨by simp, by simp⟩

def Var.lim (𝒰 : Ultrafilter ℕ) (v : ℕ → Var σ R) : Var σ (UltraPower R 𝒰) := .map ⟨fun j i => (v i).x j, fun a i => (v i).e a⟩ (UltraPower.mk 𝒰)

theorem Var.hasDeg_lim {𝒰} {v : ℕ → Var σ R} {d} {o : ℕ → R} (h : ∀ i, (v i).HasDeg d (o i)) : (lim 𝒰 v).HasDeg d (.mk 𝒰 o) :=
  .map (v := ⟨fun j i => (v i).x j, fun a i => (v i).e a⟩) (o := o) ⟨fun a => funext fun i => (h i).1 a, fun j => funext fun i => (h i).2 j⟩ _

variable (R S) in
structure Window (n : ℕ → ℕ) extends Model R S n where
  a : S.ι → ℝ
  L : ℕ
  n_pos (i) : 0 < n i
  eq (i) : Γ i = ⨆ s ∈ Icc (0 : ℤ) L, S.sections (rounded a (n i) + s • unit S (n i))

theorem exists_window (γ : Germs F R) (l : Frame) (a : S.ι → ℝ) (L : ℕ) : ∀ᶠ C in atTop, ∃ M : Window R S γ.n, M.sites = .range l ∧ M.a = a ∧ M.L = L ∧ M.C = C := by
  obtain ⟨c, le⟩ : ∃ c, ∀ i, ∃ _ : Module.Finite Qbar ↥(⨆ s ∈ Icc (0 : ℤ) L, S.sections (rounded a (γ.n i) + s • unit S (γ.n i))),
      Module.finrank Qbar ↥(⨆ s ∈ Icc (0 : ℤ) L, S.sections (rounded a (γ.n i) + s • unit S (γ.n i))) ≤ c * S.volume (γ.n i) := by
    induction Icc (0 : ℤ) L using Finset.induction with
    | empty => exact ⟨0, fun i => by rw [← Finset.sup_eq_iSup, sup_empty]; exact ⟨inferInstance, by simp⟩⟩
    | insert s t _ ih =>
      obtain ⟨c, ih⟩ := ih
      obtain ⟨c', h⟩ := (γ.eventually_finrank_le (a · + s)).exists
      refine ⟨c' + c, fun i => ?_⟩
      obtain ⟨_, l⟩ := ih i
      rw [Finset.iSup_insert, ← rounded_add, add_mul]
      exact ⟨inferInstance, (Submodule.finrank_add_le_finrank_add_finrank ..).trans (add_le_add (h i) l)⟩
  refine (eventually_gt_atTop c).mono fun C h => ⟨⟨⟨_, Set.countable_range l, fun i => ⨆ s ∈ Icc (0 : ℤ) L, S.sections (rounded a (γ.n i) + s • unit S (γ.n i)), C,
    fun i => Nonempty.some ?_⟩, a, L, γ.pos, fun _ => rfl⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨_, le⟩ := le i
  exact Real.nonempty R _ l (mul_pos h.bot_lt (by simpa using γ.volume_pos S i)) (le.trans (by gcongr))

namespace Window
variable {n : ℕ → ℕ} (M : Window R S n) (i : ℕ) {s t d e : ℤ} {x : R} {l : Module.Dual Qbar R} {φ ψ : Module.End Qbar S.Ring}

abbrev copy (g : Sym) : Window R S n := { M with toModel := M.toModel.copy g }
abbrev degree (s : ℤ) := rounded M.a (n i) + s • unit S (n i)
def cut : Module.End Qbar S.Ring := ∑ s ∈ Icc (0 : ℤ) M.L, proj (M.degree i s)

def op : Module.End Qbar S.Ring →ₗ[Qbar] R where
  toFun φ := (M.real i).op (M.cut i * φ)
  map_add' _ _ := by simp [Real.op, Real.test, add_smul, sum_add_distrib, add_mul]
  map_smul' _ _ := by simp [Real.op, Real.test, smul_sum, sum_mul, mul_smul]

def form : S.Ring →ₗ[Qbar] R := M.op i ∘ₗ (LinearMap.mul Qbar S.Ring).flip
def varAt : Var (Fin (S.width + 1)) R := ⟨fun j => M.form i (axis S (n i) j), fun s => M.op i (proj (M.degree i s))⟩
def var (𝒰 : Ultrafilter ℕ) := Var.lim 𝒰 M.varAt

variable {i}

theorem sections_le (m : s ∈ Icc (0 : ℤ) M.L) : S.sections (M.degree i s) ≤ M.Γ i := (le_biSup (fun s => S.sections (M.degree i s)) m).trans (M.eq i).ge
theorem has (m : s ∈ Icc (0 : ℤ) M.L) : M.Has (M.a · + s) := fun _ => by rw [rounded_add]; exact M.sections_le m
theorem cut_mem : M.cut i v ∈ M.Γ i := by rw [cut, LinearMap.sum_apply]; exact sum_mem fun s m => M.sections_le m proj_mem
theorem slice_op : (M.real i).slice l (x * M.op i φ) = M.cut i (φ ((M.real i).slice l x)) := Real.slice_op _ M.cut_mem
theorem op_top : M.op i φ * (M.real i).top = M.op i φ := Real.op_top ..
theorem lies_op : Lies M.sites (M.op i φ) := Real.lies_op ..
theorem op_mul : M.op i φ * M.op i ψ = M.op i (ψ * M.cut i * φ) := (M.real i).ext (by rw [mul_assoc, op_top]) M.op_top fun l => by
  rw [← one_mul (M.op i φ), ← one_mul (M.op i (_ * φ))]; simp only [slice_op]; rfl

theorem op_congr (h : ∀ s ∈ Icc (0 : ℤ) M.L, ∀ v ∈ S.sections (M.degree i s), φ v = ψ v) : (M.real i).op φ = (M.real i).op ψ := by
  have e p : φ ((M.real i).b p) = ψ _ := (M.eq i).trans_le (c := LinearMap.eqLocus φ ψ) (iSup₂_le h) ((M.real i).mem p)
  simp [Real.op, Real.test, e]

theorem keeps_mark {m} (h : ∀ v ∈ markSpace m (n i), φ v ∈ markSpace m (n i)) : M.op i φ ∈ keeping ((M.real i).cond (markSpace m (n i))) := fun x k =>
  (Real.mem_cond _).2 fun l => by rw [slice_op, cut, LinearMap.sum_apply]; exact sum_mem fun s _ => proj_mem_mark (h _ ((Real.mem_cond _).1 k l))

variable [Nonempty S.ι]

theorem proj_apply (m : v ∈ S.sections (M.degree i s)) : proj (M.degree i t) v = if s = t then v else 0 := by
  have k := Classical.arbitrary S.ι
  rw [proj_eq m]; exact if_congr ⟨fun e => mul_right_cancel₀ (unit_pos (M.n_pos i) k).ne' (congrFun (add_left_cancel e) k), congrArg _⟩ rfl rfl

theorem cut_apply (m : v ∈ S.sections (M.degree i s)) : M.cut i v = if s ∈ Icc (0 : ℤ) M.L then v else 0 := by simp only [cut, LinearMap.sum_apply, M.proj_apply m, sum_ite_eq]

theorem mul_mem (a : v ∈ S.sections (M.degree i s)) (b : f ∈ S.sections (d • unit S (n i))) : v * f ∈ S.sections (M.degree i (s + d)) := by
  simpa only [degree, add_smul, add_assoc] using mul_mem_sections a b

theorem form_one : M.form i 1 = (M.real i).top := (M.op_congr fun s m v k => by simp [M.cut_apply k, m]).trans (Real.op_id _)

theorem form_mul (a : f ∈ S.sections (d • unit S (n i))) (b : f' ∈ S.sections (e • unit S (n i))) : M.form i (f * f') = M.form i f * M.form i f' := by
  have pos {f} {d : ℤ} (a : f ∈ S.sections (d • unit S (n i))) (z : f ≠ 0) : 0 ≤ d := by
    obtain ⟨f, m, rfl⟩ := a
    obtain ⟨c, z⟩ := MvPolynomial.ne_zero_iff.1 (ne_zero_of_map z)
    have k := Classical.arbitrary S.ι
    refine nonneg_of_mul_nonneg_left (le_of_le_of_eq ?_ (congrFun (m z) k)) (unit_pos (M.n_pos i) k)
    exact (Finsupp.sum_nonneg' fun _ => nsmul_nonneg (by simp) _ : (0 : S.ι → ℤ) ≤ c.sum fun s n => n • Pi.single s.1 1) k
  obtain rfl | z := eq_or_ne f 0; · simp
  obtain rfl | z' := eq_or_ne f' 0; · simp
  refine .trans (M.op_congr fun s m v k => ?_) M.op_mul.symm
  have := pos a z; have := pos b z'
  change M.cut i (v * _) = M.cut i (M.cut i (v * f) * f')
  rw [← mul_assoc, M.cut_apply (M.mul_mem k a)]
  split; · rfl
  rw [M.cut_apply (M.mul_mem (M.mul_mem k a) b)]; simp; grind

theorem hasDeg (a : f ∈ S.sections (d • unit S (n i))) : (M.varAt i).HasDeg d (M.form i f) := by
  refine ⟨fun t => M.op_mul.trans (.trans (M.op_congr fun s m v k => ?_) M.op_mul.symm), fun j => ?_⟩
  · change M.cut i (M.cut i (proj _ v) * f) = M.cut i (proj _ (M.cut i (v * f)))
    have k' := M.mul_mem k a
    by_cases e : s = t <;> by_cases l : s + d ∈ Icc (0 : ℤ) M.L <;> simp only [M.proj_apply k, M.cut_apply k', l, ↓reduceIte, M.proj_apply k', add_left_inj] <;>
      simp only [iff_true_intro, *, ↓reduceIte] <;> subst_vars <;> simp [M.cut_apply k, M.cut_apply k', m, l, -mem_Icc]
  · exact (M.form_mul (axis_mem ..) a).symm.trans (mul_comm f _ ▸ M.form_mul a (axis_mem ..))

theorem validAt : (M.varAt i).Valid := ⟨fun a b => M.op_mul.trans <| by
  refine .trans (b := M.op i (if a = b then proj (M.degree i b) else 0)) ?_ (by split; exacts [rfl, map_zero _])
  refine M.op_congr fun s m v k => congrArg (M.cut i) ?_
  simp only [Module.End.mul_apply, M.proj_apply k]
  split_ifs <;> simp [M.cut_apply k, M.proj_apply k, m] <;> grind, fun _ => M.hasDeg (axis_mem ..)⟩

theorem span_eq (m : s ∈ Icc (0 : ℤ) M.L) : R ∙ (M.varAt i).e s = M.degAt (M.a · + s) i := by
  have e l x : (M.real i).slice l (x * (M.varAt i).e s) = proj (M.degree i s) ((M.real i).slice l x) := M.slice_op.trans (by simp only [M.cut_apply proj_mem, m, ite_true])
  have t x : x * (M.varAt i).e s * (M.real i).top = x * (M.varAt i).e s := (mul_assoc ..).trans (congrArg _ M.op_top)
  ext x
  rw [(M.validAt.projects s).mem_iff, Submodule.mem_inf, (projects_span (Real.top_idem _)).mem_iff, Real.mem_cond, rounded_add]
  exact ⟨fun h => h ▸ ⟨t x, fun l => e l x ▸ proj_mem⟩, fun h => Real.ext _ (t x) h.1 fun l => by simp [e, proj_eq (h.2 l)]⟩

variable {𝒰 : Ultrafilter ℕ}

theorem valid : (M.var 𝒰).Valid :=
  ⟨fun a b => (map_mul ..).symm.trans (by simp only [Pi.mul_def, M.validAt.1]; split; exacts [rfl, map_zero _]), fun j => Var.hasDeg_lim fun _ => M.validAt.2 j⟩

theorem deg_eq (m : s ∈ Icc (0 : ℤ) M.L) : (M.var 𝒰).deg s = M.deg 𝒰 (M.a · + s) := lim_span.symm.trans (congrArg _ (funext fun _ => M.span_eq m))

theorem lies_ops : ∀ o ∈ (M.var 𝒰).ops, Lies M.sites o := by rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> exact UltraPower.lies_mk _ fun _ => M.lies_op

theorem ops_keep (m) : (M.var 𝒰).ops ⊆ keeping (M.mark 𝒰 m) := by
  rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> refine keeps_lim fun _ => M.keeps_mark fun v k => ?_
  exacts [Ideal.mul_mem_right _ _ k, proj_mem_mark k]

theorem copy_var (g : Sym) : (M.var 𝒰).map (g • ·) = (M.copy g).var 𝒰 := by
  ext <;> exact (UltraPower.smul_mk ..).trans (congrArg _ (funext fun _ => Real.copy_op ..))
end Window
end GaussianVarieties.Descent
