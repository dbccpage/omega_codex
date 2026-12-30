import Gln.GaussianModel.RationalPoints.TestFunctions.FiniteClass

noncomputable section
namespace GaussianFoundations.Zeros.Spectrum
open Filter Topology MeasureTheory Set Points Tests ComplexConjugate
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace
variable {Z : Flow} {S : Spectrum Z} {φ : Z → ℝ}

theorem exists_closed (s : Finset S.Zero) : ∃ t, s ⊆ t ∧ ∀ π ∈ t, π.bar ∈ t := by
  classical exact ⟨s ∪ s.image (·.bar), Finset.subset_union_left, by aesop⟩

theorem exists_cls_eq_trunc {s : Finset S.Zero} (c : ∀ π ∈ s, π.bar ∈ s) :
    ∃ f, Rough f ∧ (Z.Lie → Test f) ∧ (∀ z, Z.pos z < 0 → f z = 0) ∧ S.cls f = trunc s 1 := by
  let j : S.Zero ↪ (Z → ℂ) × ℝ := ⟨fun π => (π.char, π.t), fun _ _ h => Subtype.ext h⟩
  obtain ⟨f, r, t, v, h⟩ := S.exists_unit (s.map j) (Finset.forall_mem_map.2 fun π m => Finset.mem_map_of_mem j (c π m))
  refine ⟨f, r, t, v, funext fun π => ?_⟩
  have := h _ π.irreducible π.t
  rw [π.char_rep, show (π.char, π.t) = j π from rfl, Finset.mem_map'] at this
  rw [trunc_apply]; split_ifs with m; exacts [this.1 m, this.2 m π.m_pos.ne']

theorem trace_bar {x : S.Mat} (h : x ∈ S.reals) (π : S.Zero) : (x π.bar).trace = conj (x π).trace := by
  classical
  obtain ⟨y, m, e⟩ := h {π, π.bar}
  rw [← e π (by simp), ← e π.bar (by simp)]; clear e
  induction m using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨z, rfl⟩ := h
    have (π : S.Zero) : (π.rep.hom z).trace = π.char z := congrFun π.char_rep z
    simp [unit_apply, URep.twist_apply, this, ← Complex.exp_conj]
  | zero => simp
  | add _ _ _ _ a b => simp [a, b]
  | smul c _ _ a => simp [a]

namespace N
variable (x y : S.N) {π : S.Zero} {e : S.N}

def valLinearMap₂ : S.N →ₗ[ℝ] S.Mat := ⟨⟨val, val_add⟩, fun _ _ => rfl⟩

@[simp] theorem valLinearMap_apply : valLinearMap₂ x = x.val := rfl

theorem norm_val_bar (π : S.Zero) : ‖x.val π.bar‖ = ‖x.val π‖ := by
  simpa only [val_mul, val_star, Pi.mul_apply, Pi.star_apply, Matrix.star_eq_conjTranspose, trace_star_mul, Complex.conj_ofReal, Complex.ofReal_inj,
    sq_eq_sq₀, norm_nonneg] using trace_bar (star x * x).real π

def block (s : Finset S.Zero) : Submodule ℝ S.N where
  carrier := {x | ∀ π ∉ s, x.val π = 0}
  zero_mem' := by simp
  add_mem' := by simp +contextual
  smul_mem' := by simp +contextual

theorem mem_block {x : S.N} {s} (h : x.support ⊆ s) : x ∈ block s := fun _ n => val_eq_zero fun m => n (h m)

instance (s : Finset S.Zero) : FiniteDimensional ℝ (block s) :=
  .of_injective (LinearMap.pi fun π : s => .proj π.1 ∘ₗ valLinearMap₂ ∘ₗ (block s).subtype) fun x y e => Subtype.ext <| ext <| funext fun π => by
    by_cases m : π ∈ s; exacts [congrFun e ⟨π, m⟩, (x.2 π m).trans (y.2 π m).symm]

theorem exists_le_block (V : Submodule ℝ S.N) [FiniteDimensional ℝ V] : ∃ s : Finset S.Zero, (∀ π ∈ s, π.bar ∈ s) ∧ V ≤ block s := by
  classical
  obtain ⟨b, rfl⟩ := V.fg_iff_finiteDimensional.2 ‹_›
  obtain ⟨s, l, c⟩ := exists_closed (b.sup support)
  exact ⟨s, c, Submodule.span_le.2 fun x m => mem_block ((Finset.le_sup m).trans l)⟩

theorem exists_central_block {s : Finset S.Zero} (c : ∀ π ∈ s, π.bar ∈ s) :
    ∃ u ∈ block s, u.val = trunc s 1 ∧ u.Central ∧ ∀ x ∈ block s, u * x = x := by
  obtain ⟨f, r, -, -, e⟩ := exists_cls_eq_trunc c
  obtain ⟨u, e⟩ : ∃ u : S.N, u.val = trunc s 1 := ⟨⟨_, s.finite_toSet.subset fun π n => by_contra fun m => n (by simp_all [trunc_apply]), e ▸ cls_mem_reals r⟩, rfl⟩
  refine ⟨u, fun π n => by simp [e, trunc_apply, n], e, ⟨?_, ?_, fun x => ?_⟩, fun x h => ?_⟩ <;> refine ext (funext fun π => ?_) <;>
    by_cases m : π ∈ s <;> simp [e, trunc_apply, m]
  exact (h π m).symm

theorem exists_central (V : Submodule ℝ S.N) [FiniteDimensional ℝ V] : ∃ u : S.N, u.Central ∧ ∀ x ∈ V, u * x = x :=
  let ⟨_, c, l⟩ := exists_le_block V; let ⟨u, _, _, h, k⟩ := exists_central_block c; ⟨u, h, fun x m => k x (l m)⟩

@[fun_prop] theorem continuous_rot : Continuous fun p : Z × S.N => rot p.1 p.2 := by
  refine continuous_prod_of_continuous_lipschitzWith' _ 1 (fun z => (rot z).lipschitz) fun x => continuous_iff_continuous_dist.2 ?_
  have this (z u) : dist (rot z x) (rot u x) = √(∑ π ∈ x.support, π.m / 2 * ‖x.val π * π.rep.twist π.t z - x.val π * π.rep.twist π.t u‖ ^ 2) := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (rot z x - _))]
    exact congrArg _ ((hasSum_norm_sq _).unique (hasSum_sum_of_ne_finset_zero fun π n => by simp [val_eq_zero n]))
  simp only [this]; fun_prop

@[fun_prop] theorem continuous_shift : Continuous fun p : Z × S.N => shift p.1 p.2 := Z.continuous_exp.sqrt.fst'.smul continuous_rot

theorem inner_shift_eq_eval (z) : ⟪x, shift z y⟫ = (star y * x).eval z := by simp [inner_eq, eval, mul_shift]

instance finite_ideal : FiniteDimensional ℝ x.ideal :=
  Submodule.finiteDimensional_of_le (S₂ := block x.support) fun _ ⟨y, e⟩ π n => by simp [← e, val_eq_zero n]

theorem self_mem_ideal : x ∈ x.ideal :=
  let ⟨u, c, h⟩ := exists_central (ℝ ∙ x); ⟨u, (c.comm x).symm.trans (h x (Submodule.mem_span_singleton_self x))⟩

theorem continuous_eval : Continuous x.eval := by
  obtain ⟨u, c, h⟩ := exists_central x.ideal
  exact (continuous_const (y := x) |>.inner (𝕜 := ℝ) (continuous_shift.comp (Continuous.prodMk_left u))).congr fun z => by
    simp [inner_shift_eq_eval, c.star_eq, h x x.self_mem_ideal]

theorem rot_mem_ideal {x y : S.N} (h : y ∈ x.ideal) (z) : rot z y ∈ x.ideal := let ⟨u, e⟩ := h; ⟨rot z u, e ▸ mul_rot ..⟩

theorem exists_mem_span {c} (h : c ∈ S.combinations) : x.val * c ∈ (Submodule.span ℝ (range fun z => rot z x)).map valLinearMap₂ :=
  (Submodule.span_le (p := .comap (.mulLeft ℝ x.val) ((Submodule.span ℝ (range fun z => rot z x)).map valLinearMap₂))).2
    (range_subset_iff.2 fun z => ⟨_, Submodule.subset_span ⟨z, rfl⟩, rfl⟩) h

theorem ideal_eq_span : x.ideal = .span ℝ (range fun z => rot z x) := by
  refine le_antisymm ?_ (Submodule.span_le.2 (range_subset_iff.2 (rot_mem_ideal x.self_mem_ideal)))
  rintro _ ⟨y, rfl⟩
  obtain ⟨c, m, e⟩ := y.real x.support
  obtain ⟨w, m, (q : w.val = _)⟩ := x.exists_mem_span m
  suffices x * y = w by rwa [← this] at m
  refine ext (funext fun π => ?_)
  by_cases n : π ∈ x.support <;> simp [q, e, n, val_eq_zero]

theorem integral_shift (h : S.FinTest φ) (ℓ : S.N →ₗ[ℝ] ℝ) :
    (Integrable fun z => φ z * ℓ (shift z x)) ∧ ∫ z, φ z * ℓ (shift z x) = ℓ (x * S.classOf φ) := by
  obtain ⟨ℓ, rfl⟩ := LinearMap.dualMap_surjective_of_injective (f := valLinearMap₂ (S := S)) (fun _ _ => ext) ℓ
  have this (c) : x.val * trunc x.support c = x.val * c := funext fun π => by by_cases n : π ∈ x.support <;> simp [trunc_apply, n, val_eq_zero]
  simpa [this, shift_apply, h.val_classOf] using map_cls h.test.rough (ℓ ∘ₗ .mulLeft ℝ x.val) x.support

theorem exists_projection (J : Submodule ℝ S.N) [FiniteDimensional ℝ J] (h : ∀ v ∈ J, ∀ x, v * x ∈ J) : ∃ e ∈ J, star e = e ∧ ∀ v ∈ J, e * v = v := by
  obtain ⟨u, c, one⟩ := exists_central J
  obtain ⟨e, m, d, o, rfl⟩ := J.exists_add_mem_mem_orthogonal u
  have key (v) (n : v ∈ J) : star e * v = v := by
    have : star v * d = 0 := (inner_self_eq_zero (𝕜 := ℝ)).1 ((inner_mul_left ..).symm.trans (o _ (h v n _)))
    have : star d * v = 0 := by simpa using congrArg star this
    simpa [add_mul, this] using (congrArg (· * v) c.star_eq).trans (one v n)
  have s : star e = e := by rw [← key e m]; simp
  exact ⟨e, m, s, s ▸ key⟩

theorem exists_minimal (π : S.Zero) : ∃ e, Minimal π e := by
  classical
  obtain ⟨u, m, v, -⟩ := exists_central_block (s := {π, π.bar}) (by simp)
  obtain ⟨J, ⟨le, ne, mul⟩, min⟩ := exists_minimalFor_of_wellFoundedLT (fun J : Submodule ℝ S.N => J ≤ block {π, π.bar} ∧ J ≠ ⊥ ∧ ∀ v ∈ J, ∀ x, v * x ∈ J)
    (fun J => Module.finrank ℝ J) ⟨_, le_rfl, (Submodule.ne_bot_iff _).2 ⟨u, m, fun e => by
      have := π.irreducible.1; simpa [e, trunc_apply] using congrFun v π⟩, fun v m x ρ n => by simp [m ρ n]⟩
  have := Submodule.finiteDimensional_of_le le; have := Submodule.nontrivial_iff_ne_bot.2 ne
  obtain ⟨e, m, s, one⟩ := exists_projection J mul
  have supp (ρ) (a : ρ ≠ π) (b : ρ ≠ π.bar) : e.val ρ = 0 := le m ρ (by simp [a, b])
  refine ⟨e, s, one e m, fun z => ne (J.eq_bot_iff.2 fun v n => ?_), supp, fun x h => ?_⟩
  · have : e = 0 := ext <| funext fun ρ => by
      obtain rfl | a := eq_or_ne ρ π; · exact z
      obtain rfl | b := eq_or_ne ρ π.bar; exacts [by simpa [z] using e.norm_val_bar π, supp ρ a b]
    simpa [this] using (one v n).symm
  let T := (LinearMap.mulLeft ℝ (e * x * e)).restrict (p := J) fun v _ => mul _ (mul _ (mul e m x) e) v
  have sym : T.IsSymmetric := fun v w => (inner_mul_left (e * x * e) v w).trans (by simp [T, s, h, mul_assoc])
  obtain ⟨c, ev⟩ : ∃ c, Module.End.HasEigenvalue T c := ⟨_, sym.hasEigenvalue_iSup_of_finiteDimensional⟩
  obtain ⟨v, ev⟩ := ev.exists_hasEigenvector
  let K := Module.End.eigenspace (LinearMap.mulLeft ℝ (e * x * e)) c
  have mem {v} : v ∈ K ↔ e * x * e * v = c • v := Module.End.mem_eigenspace_iff
  have : J ⊓ K = J := Submodule.eq_of_le_of_finrank_le inf_le_left (min ⟨inf_le_left.trans le,
    (Submodule.ne_bot_iff _).2 ⟨v, ⟨v.2, mem.2 (congrArg Subtype.val ev.apply_eq_smul)⟩, by simpa using ev.2⟩,
    fun v n y => ⟨mul v n.1 y, mem.2 (by rw [← mul_assoc, mem.1 n.2, smul_mul_assoc])⟩⟩ (Submodule.finrank_mono inf_le_left))
  exact ⟨c, by rw [← mem.1 (this.ge m).2, mul_assoc _ e e, one e m]⟩

open Classical in
theorem Minimal.energy (h : Minimal π e) : ∃ r : ℕ, 0 < r ∧ (e.val π).trace = r ∧ (e.val π.bar).trace = r ∧
    2 * ‖e‖ ^ 2 = (if π.bar = π then 1 else 2) * r * π.m := by
  have sq : star e * e = e := by rw [h.star_eq, h.mul_self]
  obtain ⟨r, t⟩ : ∃ r : ℕ, (e.val π).trace = r := ⟨_, (Matrix.trace_toLin'_eq _).symm.trans (LinearMap.IsIdempotentElem.isProj_range _
    (IsIdempotentElem.map (e := e.val π) congr(val $h.mul_self π) Matrix.toLinAlgEquiv')).trace⟩
  have t' : (e.val π.bar).trace = r := by simp [trace_bar e.real, t]
  refine ⟨r, Nat.pos_of_ne_zero fun z => h.ne_zero ?_, t, t', ?_⟩
  · simpa [t, z] using (trace_star_mul (e.val π)).symm.trans congr((val $sq π).trace)
  rw [norm_sq, sq, τ_apply, tr_eq_sum (F := {π, π.bar}) (by simpa using h.support)]
  split_ifs with c
  · rw [c]; simp [t]; ring
  · simp [Finset.sum_pair (Ne.symm c), t, t']; ring

end N
end GaussianFoundations.Zeros.Spectrum
