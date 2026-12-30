import Gln.GaussianModel.Varieties.Descent.Limit
import Gln.GaussianModel.Varieties.MarkedSpace.RationalSections
import Gln.GaussianModel.Varieties.CycleClasses.ProblemProducts
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent Filter Topology TensorProduct Jets
open GaussianFoundations (Site)
variable {F R A B κ : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {S S' : Blocks}

namespace Real
variable [AddCommGroup A] [Module Qbar A] [AddCommGroup B] [Module Qbar B] {T T' : Set Site} {Γ I J : Submodule Qbar A} {Γ' I' : Submodule Qbar B} {N N' : ℕ}
  (r : Real R T Γ N) (r' : Real R T' Γ' N') (d : Disjoint T T')

abbrev copy (g : Sym) : Real R (g '' T) Γ N :=
  have f {β : Type} [DecidableEq β] {σ τ : β → R} (h : Copies T r.o σ τ) : Copies (g '' T) (g • r.o) (g • σ ·) (g • τ ·) :=
    ⟨fun p => (h.1 p).image g, fun p => (h.2 p).image g, fun p q => by rw [← smul_mul', h.3]; simp, fun p => by rw [← smul_mul', h.4]⟩
  { r with o := _, σ := _, τ := _, u := _, v := _, copies := f r.copies, units := f r.units, sum := by simpa [Finset.smul_sum] using congr(g • $r.sum) }

theorem copy_test (g : Sym) (φ) : g • r.test φ = (r.copy g).test φ := by simp only [test, Finset.smul_sum, Algebra.smul_def, smul_mul', RamanujanBound.smul_algebraMap]
theorem copy_cond (g : Sym) : g • r.cond I = (r.copy g).cond I := copy_iInf.trans (iInf_congr fun _ => by rw [copy_pre, copy_bot, copy_test])
theorem copy_top (g : Sym) : g • r.top = (r.copy g).top := by simp [top, Finset.smul_sum]
theorem copy_op (g : Sym) (f) : g • r.op f = (r.copy g).op f := by simp [op, test, Finset.smul_sum, Algebra.smul_def]

theorem lies_cond : Lies T (r.cond I) := (lies_pi.2 r.copies.2).of fun g e => by
  simp [cond, test, Finset.smul_sum, Algebra.smul_def, show ∀ p, g • r.τ p = r.τ p from congrFun e]

theorem cond_mono (l : I ≤ J) : r.cond I ≤ r.cond J := fun _ m => r.mem_cond.2 fun _ => l (r.mem_cond.1 m _)
theorem cond_inf : r.cond (I ⊓ J) = r.cond I ⊓ r.cond J := by ext; simp [mem_cond, forall_and]

theorem eval_right {φ : Module.Dual Qbar B} {l x} : TensorProduct.rid Qbar A (φ.lTensor A ((r.prod r' d).slice l x)) = r.slice l (x * r'.test φ) := by
  rw [slice_prod]
  simp [slice, test, Finset.mul_sum, Finset.sum_mul, Finset.sum_smul, smul_smul, mul_comm, fun p q => (commute_lies (r.copies.2 p) (r'.copies.2 q) d).right_comm]

theorem eval_left {φ : Module.Dual Qbar A} {l x} : TensorProduct.lid Qbar B (φ.rTensor B ((r.prod r' d).slice l x)) = r'.slice l (x * r.test φ) := by
  rw [slice_prod, Finset.sum_comm]; simp [slice, test, Finset.mul_sum, Finset.sum_mul, Finset.sum_smul, smul_smul, mul_comm]

theorem mem_of_test {X : Submodule R R} {x} (k : ∀ y, Lies T y → y ∈ keeping X) (t : x ∈ R ∙ r.top) (m : ∀ φ, x * r.test φ ∈ X) : x ∈ X := by
  rw [← (projects_span r.top_idem).mul t, top, Finset.mul_sum]
  exact sum_mem fun p _ => by simpa [mul_assoc] using k _ (r.copies.1 p) _ (m (r.co p))

theorem cond_map₂ [Module.Finite Qbar I] : (R ∙ (r.prod r' d).top) ⊓ (r.prod r' d).cond (.map₂ (TensorProduct.mk ..) I I') = (R ∙ r.top) ⊓ r.cond I ⊓ ((R ∙ r'.top) ⊓ r'.cond I') := by
  rw [inf_inf_inf_comm, top_prod, ((projects_span r.top_idem).inf (projects_span r'.top_idem) (commute_lies r.lies_top r'.lies_top)).span]
  refine Submodule.ext fun x => and_congr_right fun t => ⟨fun m => ⟨?_, ?_⟩, fun m => (mem_cond _).2 fun l => ?_⟩
  · refine r'.mem_of_test (fun _ l => r.keeps_cond (l.mono d.subset_compl_left)) t.2 fun φ => r.mem_cond.2 fun l => ?_
    exact r.eval_right r' d ▸ (Submodule.map₂_le (r := I.comap ((TensorProduct.rid ..).toLinearMap ∘ₗ φ.lTensor A))).2 (fun _ m _ _ => I.smul_mem _ m) ((mem_cond _).1 m l)
  · refine r.mem_of_test (fun _ l => r'.keeps_cond (l.mono d.subset_compl_right)) t.1 fun φ => r'.mem_cond.2 fun l => ?_
    exact r.eval_left r' d ▸ (Submodule.map₂_le (r := I'.comap ((TensorProduct.lid ..).toLinearMap ∘ₗ φ.rTensor B))).2 (fun _ _ _ m => I'.smul_mem _ m) ((mem_cond _).1 m l)
  obtain ⟨p, e⟩ := exists_retraction I
  have : (I.subtype ∘ₗ p).rTensor B ((r.prod r' d).slice l x) = (r.prod r' d).slice l x := by
    simp [slice_prod_left, fun q => e ⟨_, r.mem_cond.1 (r.keeps_cond ((r'.copies.2 q).mono d.subset_compl_left) x m.1) l⟩]
  rw [← this, slice_prod_right, map_sum]
  exact sum_mem fun q _ => Submodule.apply_mem_map₂ _ (p _).2 (r'.mem_cond.1 (r'.keeps_cond ((r.copies.2 q).mono d.subset_compl_right) x m.2) l)
end Real

abbrev markSpace (m : S.Mark) (n : ℕ) : Submodule Qbar S.Ring := ((m.ideal (S.units n)).map S.reduce).restrictScalars Qbar

abbrev rounded (a : S.ι → ℝ) (n : ℕ) (k : S.ι) : ℤ := ⌈a k * (S.units n k : ℕ)⌉

variable (S) in
abbrev unit (n : ℕ) (k : S.ι) : ℤ := (S.units n k : ℕ)

variable (S) in
abbrev axis (n : ℕ) (j : Fin (S.width + 1)) : S.Ring := S.reduce (S.axes Qbar (S.units n) j)

theorem rounded_add (a : S.ι → ℝ) (s : ℤ) (n) : rounded (a · + s) n = rounded a n + s • unit S n := funext fun k => by
  simpa only [rounded, add_mul, Int.cast_mul, Int.cast_natCast] using! Int.ceil_add_intCast (a k * (S.units n k : ℕ)) (s * (S.units n k : ℕ))

theorem right_eq (c : R) (t : R ⊗[Qbar] S.Ring) : Real.right c t = t * c ⊗ₜ 1 := by induction t <;> simp [*, add_mul]

theorem homology_problem {α : Type} [Fintype α] (W : Problem S R α) (n g) : W.homology (S.units n) g =
    homology (fun j => (LinearMap.mulRight R ((1 : R) ⊗ₜ[Qbar] axis S n j)).compLeft α) (fun k => W.sol (S.units n) (g + (k : ℤ) • unit S n)) ⊥ := by
  rw [homology_bot, Problem.homology]
  refine congrArg (fun f : Module.End R _ => _ - 2 * rdim R (Submodule.map f _)) (LinearMap.ext fun x => funext₂ fun U a => ?_)
  simp only [Problem.koszul_apply, kos_apply, RamanujanBound.Koszul.coef, map_sum, tmul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]; simp [apply_ite S.reduce, tmul_ite, -zsmul_eq_mul]

variable (R S) in
structure Model (n : ℕ → ℕ) where
  sites : Set Site
  countable : sites.Countable
  Γ : ℕ → Submodule Qbar S.Ring
  C : ℕ
  real (i) : Real R sites (Γ i) (C * S.volume (n i))

namespace Model
variable {n : ℕ → ℕ} (M : Model R S n) (𝒰 : Ultrafilter ℕ) {a : S.ι → ℝ}

abbrev copy (g : Sym) : Model R S n := ⟨_, M.countable.image g, M.Γ, M.C, fun i => (M.real i).copy g⟩

def Has (a : S.ι → ℝ) : Prop := ∀ i, S.sections (rounded a (n i)) ≤ M.Γ i

abbrev degAt (a : S.ι → ℝ) (i : ℕ) : Submodule R R := (R ∙ (M.real i).top) ⊓ (M.real i).cond (S.sections (rounded a (n i)))
abbrev deg (a : S.ι → ℝ) := lim 𝒰 (M.degAt a)
abbrev mark (m : S.Mark) := lim 𝒰 fun i => (M.real i).cond (markSpace m (n i))

theorem copy_deg (g : Sym) : g • M.deg 𝒰 a = (M.copy g).deg 𝒰 a := by simp [copy_lim, Real.copy_cond, Real.copy_top]
theorem copy_mark (g : Sym) (m) : g • M.mark 𝒰 m = (M.copy g).mark 𝒰 m := by simp [copy_lim, Real.copy_cond]

theorem lies_deg : Lies M.sites (M.deg 𝒰) := (lies_iff M.countable).2 fun g e => funext fun a => by
  simp [copy_lim, (Real.lies_cond _).fixed e, (Real.lies_top _).fixed e]

theorem lies_mark : Lies M.sites (M.mark 𝒰) := (lies_iff M.countable).2 fun g e => funext fun a => by simp [copy_lim, (Real.lies_cond _).fixed e]

theorem pos : 0 < M.C := Nat.pos_of_mul_pos_right <| (M.real 0).card ▸ Fintype.card_pos_iff.2 (not_isEmpty_iff.1 fun _ => by simpa using (M.real 0).sum)

theorem sol_eq_push (h : M.Has a) (m : κ → S.Mark) {c : κ → R} (l : ∀ k, Lies M.sitesᶜ (c k)) (i) :
    Problem.sol (.range fun k => (m k, fun _ : Unit => c k)) (S.units (n i)) (rounded a (n i)) =
      ((M.real i).unfolds.trans (LinearEquiv.funUnique Unit ..).symm).push (M.degAt a i ⊓ ⨅ k, pre ((M.real i).cond (markSpace (m k) (n i))) (c k)) := by
  have := (M.real i).push_comap (Y := (S.sections (rounded a (n i))).baseChange R ⊓ ⨅ k, ((markSpace (m k) (n i)).baseChange R).comap (Real.right (c k))) fun x o t h =>
    ⟨Real.right_mem h.1, (Submodule.mem_iInf _).2 fun k => by simpa [(commute_lies o (l k)).eq] using Real.right_mem (c := x) ((Submodule.mem_iInf _).1 h.2 k)⟩
  rw [← inf_assoc (Submodule.baseChange ..), inf_of_le_right (Submodule.baseChange_mono R (h i))] at this
  rw [Unfolds.push_trans, show M.degAt a i ⊓ _ = _ from ?_, this]
  · ext x; simp [Problem.mem_sol, right_eq, Unique.forall_iff (α := Unit)]
  · ext x; simp [Real.cond_eq, Real.vector_off _ (l _), and_assoc]

variable {𝒰} in
def sol (φ : F → UltraPower R 𝒰) (W : Problem S F Unit) := ⨅ c : W, pre (M.mark 𝒰 c.1.1) (φ (c.1.2 ()))

instance (φ : F → UltraPower R 𝒰) (W) : Module.Finite (UltraPower R 𝒰) (M.sol φ W) := by unfold sol; infer_instance

variable {𝒰} {W W' : Problem S F Unit}

omit [OpField F] [Algebra Qbar F] in
theorem mem_sol {φ : F → UltraPower R 𝒰} {x} : x ∈ M.sol φ W ↔ ∀ c ∈ W, x * φ (c.2 ()) ∈ M.mark 𝒰 c.1 := by simp only [sol, Submodule.mem_iInf, mem_pre, Subtype.forall]

omit [OpField F] [Algebra Qbar F] in
theorem sol_union {φ : F → UltraPower R 𝒰} : M.sol φ (W ∪ W') = M.sol φ W ⊓ M.sol φ W' := by ext; simp only [mem_sol, Submodule.mem_inf, Set.mem_union, or_imp, forall_and]

variable {γ : Germs F R} (M : Model R S γ.n) (l : W.LiesOn M.sitesᶜ)

omit l in
theorem tendsto_part (D : Submodule (UltraPower R γ.filter) (UltraPower R γ.filter)) [Module.Finite (UltraPower R γ.filter) D] :
    Tendsto (fun s => rdim (UltraPower R γ.filter) ↥(D ⊓ M.sol γ.emb (W.part s))) atTop
    (𝓝 (rdim (UltraPower R γ.filter) ↥(D ⊓ M.sol γ.emb W))) := by
  classical
  have := (finite_iInf (V := fun c : Option W => c.elim D fun c => pre (M.mark _ c.1.1) (γ.emb (c.1.2 ())))
    (Option.rec ‹Module.Finite _ D› fun _ => inferInstanceAs (Module.Finite _ (pre ..)))).2
  rw [iInf_option] at this
  refine (this.comp (Finset.insertNone.monotone.tendsto_atTop_atTop fun s => ⟨s.eraseNone, by simp⟩)).congr fun s =>
    congrArg (fun X : Submodule (UltraPower R γ.filter) _ => rdim (UltraPower R γ.filter) X) (Submodule.ext fun x => ?_)
  simp only [Submodule.mem_inf, mem_sol, Set.forall_mem_image]; simp [Option.forall, -Subtype.forall]

private theorem scale (x : ℝ) (i) : ↑(M.C * S.volume (γ.n i)) * x / S.vol (S.units (γ.n i)) = M.C * x := by
  rw [← S.cast_volume, Nat.cast_mul, mul_right_comm, mul_div_cancel_right₀ _ (γ.volume_pos S i).ne']

include l

theorem dim_eq (h : M.Has a) : γ.dim W a = M.C * rdim (UltraPower R γ.filter) ↥(M.deg _ a ⊓ M.sol γ.emb W) := by
  wlog fin : W.Finite generalizing W
  · have e s := this (W := W.part s) (fun c m => l c (W.part_subset s m)) (W.part_finite s)
    refine tendsto_nhds_unique (γ.tendsto_dim_part W a) ?_
    simp only [e]; exact (M.tendsto_part (W := W) (M.deg _ a)).const_mul (M.C : ℝ)
  have := fin.to_subtype
  choose x e o using fun c : W => exists_lift M.countable (γ.emb.lies_iff.2 (l c c.2 ()))
  have t := γ.tendsto_dim (fun c : W => c.1.1) (·.1.2) (fun c _ => x c) (fun c _ => e c) a
  simp only [Prod.mk.eta, Subtype.range_coe] at t
  rw [show M.deg _ a ⊓ M.sol γ.emb W = lim γ.filter fun i => M.degAt a i ⊓ ⨅ c : W, pre ((M.real i).cond (markSpace c.1.1 (γ.n i))) (x c i) by
    simp only [sol, ← e, ← lim_pre, ← lim_iInf, ← lim_inf]]
  refine tendsto_nhds_unique t (((tendsto_realDim γ.filter fun i => M.degAt a i ⊓ ⨅ c : W, pre ((M.real i).cond (markSpace c.1.1 (γ.n i))) (x c i)).const_mul (M.C : ℝ)).congr
    fun i => .symm ?_)
  refine .trans (congrArg (· / _) ?_) (M.scale _ i)
  exact (congrArg (fun X : Submodule R _ => rdim R X) (M.sol_eq_push h (fun c : W => c.1.1) (o · i) i)).trans (Unfolds.rdim_push_eq_mul _ (inf_le_left.trans inf_le_left))

theorem defect_eq (h : ∀ k ≤ S.width + 1, M.Has (a · + (k : ℤ))) {y : _ → ℕ → R} (top : ∀ j i, y j i ∈ R ∙ (M.real i).top)
    (mul : ∀ j i, ∀ k ≤ S.width, ∀ x ∈ M.degAt (a · + (k : ℤ)) i, ∀ l, (M.real i).slice l (x * y j i) = (M.real i).slice l x * axis S (γ.n i) j) :
    γ.defect W a = M.C * homology (fun j => act (UltraPower.mk γ.filter (y j))) (fun k => M.deg _ (a · + (k : ℤ)) ⊓ M.sol γ.emb W) ⊥ := by
  wlog fin : W.Finite generalizing W
  · refine tendsto_nhds_unique ((γ.tendsto_defect_part W a).congr fun s => this (fun c m => l c (W.part_subset s m)) (W.part_finite s)) (.const_mul _ ?_)
    simp only [homology_bot]
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun s => abs_homology_sub_le (Submodule.pi_mono fun _ _ =>
      inf_le_inf_left _ fun x m => M.mem_sol.2 fun c k => M.mem_sol.1 m c (W.part_subset s k)) _) ?_)
    simp only [Marked.rdim_submodule_pi_eq_sum]
    exact tendsto_sub_nhds_zero_iff.2 (tendsto_finsetSum _ fun _ _ => M.tendsto_part _)
  have := fin.to_subtype
  choose x e o using fun c : W => exists_lift M.countable (γ.emb.lies_iff.2 (l c c.2 ()))
  have t := γ.tendsto_defect (fun c : W => c.1.1) (·.1.2) (fun c _ => x c) (fun c _ => e c) a
  simp only [Prod.mk.eta, Subtype.range_coe] at t
  simp only [sol, ← e, ← lim_pre, ← lim_iInf, ← lim_inf, Pi.bot_def, ← lim_bot]
  refine tendsto_nhds_unique (t.congr fun i => .trans (congrArg (· / _) ?_) (M.scale _ i)) ((tendsto_homology ..).const_mul _)
  refine (homology_problem ..).trans (.trans ?_ (((M.real i).unfolds.trans (LinearEquiv.funUnique Unit ..).symm).homology_push
    (z := fun j => (LinearMap.mulRight R ((1 : R) ⊗ₜ[Qbar] axis S (γ.n i) j)).compLeft Unit) (fun _ => inf_le_left.trans inf_le_left) (fun _ => bot_le) (fun j u _ => Ideal.mul_mem_left _ u (top j i)) fun j k l x m => funext fun _ => ?_))
  · exact homology_congr fun k l => ⟨by rw [← rounded_add, M.sol_eq_push (h k (by simpa using l)) _ (o · i)], (Unfolds.push_bot _).symm⟩
  refine .trans ?_ ((M.real i).unfolds_map (f := .mulRight Qbar (axis S (γ.n i) j)) fun v => mul j i k (by simpa [Nat.lt_succ_iff] using l) _ (m v).1).symm
  change (M.real i).unfolds.Θ x * _ = _
  induction (M.real i).unfolds.Θ x with
  | tmul => simp
  | add _ _ a b => rw [add_mul, a, b, map_add]
end Model
end GaussianVarieties.Descent
