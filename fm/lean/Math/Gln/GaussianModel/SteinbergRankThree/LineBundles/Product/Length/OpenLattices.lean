import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Length.Interiors

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms ValuedField Lam MulOpposite Filter
open scoped ENNReal

variable {K : Lin} [Tensor K] [ValuedField K] {M M' : Type*} [AddCommGroup M] [Module (Bop K)ᵐᵒᵖ M] [AddCommGroup M'] [Module (Bop K)ᵐᵒᵖ M']
  {ι κ α : Type} {t : ℝ}

theorem nonsingular_iff : Nonsingular K M ↔ ∀ x : M, (∀ᶠ a in denominators K, op a • x = 0) → x = 0 :=
  ⟨fun h _ m => h.full.mem m, fun h => ⟨fun _ a x m => h x (a.eventually x m)⟩⟩

theorem Nonsingular.map_eq_zero [h : Nonsingular K M'] (f : M →ₗ[(Bop K)ᵐᵒᵖ] M') {x : M} (m : ∀ᶠ a in denominators K, op a • x = 0) : f x = 0 :=
  nonsingular_iff.1 h _ (m.mono fun a e => by rw [← map_smul, e, map_zero])

instance : Nonsingular K (Bop K) := ⟨Full.ker_op .id⟩

theorem Nonsingular.of_forms {J : Type*} (f : J → M →ₗ[(Bop K)ᵐᵒᵖ] Bop K) (h : ∀ x, (∀ j, f j x = 0) → x = 0) : Nonsingular K M :=
  nonsingular_iff.2 fun x m => h x fun j => Nonsingular.map_eq_zero (f j) m

instance {M : α → Type*} [∀ a, AddCommGroup (M a)] [∀ a, Module (Bop K)ᵐᵒᵖ (M a)] [∀ a, Nonsingular K (M a)] : Nonsingular K (∀ a, M a) :=
  nonsingular_iff.2 fun _ m => funext fun a => Nonsingular.map_eq_zero (.proj a) m

instance [Nonsingular K M] [Nonsingular K M'] : Nonsingular K (M × M') :=
  nonsingular_iff.2 fun _ m => Prod.ext (Nonsingular.map_eq_zero (.fst ..) m) (Nonsingular.map_eq_zero (.snd ..) m)

instance [Nonsingular K M] (F : Submodule (Bop K)ᵐᵒᵖ M) : Nonsingular K F := nonsingular_iff.2 fun _ m => Subtype.ext (Nonsingular.map_eq_zero F.subtype m)

theorem Nonsingular.quotient {F : Submodule (Bop K)ᵐᵒᵖ M} (f : Full F) : Nonsingular K (M ⧸ F) := nonsingular_iff.2 <| F.mkQ_surjective.forall.2 fun _ m =>
  (Submodule.Quotient.mk_eq_zero F).2 (f.mem (m.mono fun _ => (Submodule.Quotient.mk_eq_zero F).1))

variable [Datum] {A B : Submodule (UnitBallSubring₆ K) M} {B' : Submodule (UnitBallSubring₆ K) M'}

structure IsKernel [Fintype ι] (x : ι → M) (e : ι → ι → Bop K) : Prop where
  norm (j k) : ‖e j k‖ ≤ 1
  zero (j) : comb K x (e j) = 0
  fixed (c) : comb K x c = 0 → colMap e c = c

theorem comb_eq_zero [Fintype ι] [h : Nonsingular K M] (x : ι → M) (c) : comb K x c = 0 ↔ (column c).range ≤ colSpan (LinearMap.ker (combine K x)) :=
  ⟨le_colSpan (A := LinearMap.ker (combine K x)), fun l => (h.full.comap (combine K x)).mem (le_colSpan_iff.1 l)⟩

theorem exists_isKernel [Fintype ι] [Nonsingular K M] (x : ι → M) : ∃ e, IsKernel (K := K) x e := by
  obtain ⟨e, -, a, b, c⟩ := exists_proj_matrix Set.countable_empty (X := colSpan (LinearMap.ker (combine K x))) (by simp)
  simp only [← comb_eq_zero] at b c
  exact ⟨e, a, b, c⟩

theorem comb_elim [Fintype ι] [Fintype κ] (x : ι → M) (y : κ → M) (c) : comb K (Sum.elim x y) c = comb K x (c ∘ .inl) + comb K y (c ∘ .inr) :=
  Fintype.sum_sum_type _

theorem IsKernel.inf_comap [Fintype ι] [Fintype κ] {x : ι → M} {y : κ → M'} {f : M →ₗ[UnitBallSubring₆ K] M'} {e} (h : IsKernel (K := K) (Sum.elim (fun i => f (x i)) y) e) :
    .span _ (.range x) ⊓ Submodule.comap f (.span _ (.range y)) = .span _ (.range fun j => comb K x (e j ∘ .inl)) := by
  refine le_antisymm (fun z m => ?_) (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ?_))
  · obtain ⟨⟨c, a, rfl⟩, d, b, k⟩ := And.intro ((map_comb x).ge m.1) ((map_comb y).ge (neg_mem (Submodule.mem_comap.1 m.2)))
    have := apply_comb (comb K x ∘ₗ LinearMap.funLeft _ _ Sum.inl) e (Sum.elim c d)
    rw [h.fixed _ (by rw [comb_elim, Sum.elim_comp_inl, Sum.elim_comp_inr, k, apply_comb, add_neg_cancel])] at this
    exact (congrArg (· ∈ _) this).mpr (comb_mem (fun j => Submodule.subset_span ⟨j, rfl⟩) (Sum.forall.2 ⟨mem_cols_zero.1 a, mem_cols_zero.1 b⟩))
  refine ⟨comb_mem (fun i => Submodule.subset_span ⟨i, rfl⟩) fun _ => h.norm .., Submodule.mem_comap.2 ?_⟩
  rw [apply_comb, eq_neg_of_add_eq_zero_left ((comb_elim ..).symm.trans (h.zero j))]
  exact neg_mem (comb_mem (fun i => Submodule.subset_span ⟨i, rfl⟩) fun _ => h.norm ..)

theorem fg_inf_comap [Nonsingular K M'] (h : A.FG) (k : B'.FG) (f : M →ₗ[UnitBallSubring₆ K] M') : (A ⊓ B'.comap f).FG := by
  rw [Submodule.fg_iff_exists_fin_generating_family] at h k
  obtain ⟨⟨m, x, rfl⟩, n, y, rfl⟩ := And.intro h k
  obtain ⟨e, h⟩ := exists_isKernel (K := K) (Sum.elim (fun i => f (x i)) y)
  exact h.inf_comap ▸ Submodule.fg_span (Set.finite_range _)

theorem map_openLat (f : M →ₗ[UnitBallSubring₆ K] M') (v : ι → M) : (openLat K v).map f = openLat K fun i => f (v i) := by
  rw [openLat, map_latticeInterior, Submodule.map_span, ← Set.range_comp]; rfl

theorem openLat_elim (v : ι → M) (w : κ → M) : openLat K (Sum.elim v w) = openLat K v ⊔ openLat K w := by
  simp only [openLat, Set.Sum.elim_range, Submodule.span_union, latticeInterior_sup]

theorem isLat_openLat [Finite ι] (v : ι → M) : IsLat (openLat K v) := ⟨_, Submodule.fg_span (Set.finite_range v), rfl⟩

namespace IsLat

theorem exists_eq (h : IsLat A) : ∃ (n : ℕ) (v : Fin n → M), openLat K v = A := by
  obtain ⟨B, f, rfl⟩ := h
  obtain ⟨n, v, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 f
  exact ⟨n, v, rfl⟩

theorem latticeInterior_eq_self_of_isLat : IsLat A → opn A = A := fun ⟨_, _, e⟩ => e ▸ latticeInterior_idem _

protected theorem bot : IsLat (⊥ : Submodule (UnitBallSubring₆ K) M) := ⟨⊥, Submodule.fg_bot, latticeInterior_bot⟩

protected theorem map (h : IsLat A) (f : M →ₗ[UnitBallSubring₆ K] M') : IsLat (A.map f) := let ⟨_, g, e⟩ := h; ⟨_, g.map f, by rw [← map_latticeInterior, e]⟩

protected theorem deep (h : IsLat A) (t) : IsLat (deep t A) := h.map _

protected theorem sup : IsLat A → IsLat B → IsLat (A ⊔ B) := fun ⟨_, f, a⟩ ⟨_, g, b⟩ => ⟨_, f.sup g, by rw [latticeInterior_sup, a, b]⟩

protected theorem iSup {J : Type*} [Finite J] {A : J → Submodule (UnitBallSubring₆ K) M} (h : ∀ a, IsLat (A a)) : IsLat (⨆ a, A a) := by
  choose B f e using h
  exact ⟨_, Submodule.fg_iSup B f, by simp only [latticeInterior_iSup, e]⟩

protected theorem pi [Finite α] {M : α → Type*} [∀ a, AddCommGroup (M a)] [∀ a, Module (Bop K)ᵐᵒᵖ (M a)] {A : ∀ a, Submodule (UnitBallSubring₆ K) (M a)}
    (h : ∀ a, IsLat (A a)) : IsLat (Submodule.pi .univ A) := by
  classical
  rw [← Submodule.iSup_map_single]; exact .iSup fun a => (h a).map _

theorem shallow (h : IsLat A) (l : ∀ x ∈ A, x ∈ Submodule.span (Bop K)ᵐᵒᵖ (B : Set M)) : Shallow A B := by
  obtain ⟨n, v, rfl⟩ := h.exists_eq
  choose t m using fun i => mem_span_iff_deep.1 (Submodule.span_le.2 l ((span_latticeInterior _).ge (Submodule.subset_span (Submodule.subset_span ⟨i, rfl⟩))))
  obtain ⟨s, k⟩ := Finite.exists_ge t
  exact ⟨-s, le_deep_iff.1 ((submoduleInterior_le _).trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => deep_mono (k i) le_rfl (m i))))⟩

theorem inf_comap [Nonsingular K M'] (h : IsLat A) (k : IsLat B') (f : M →ₗ[UnitBallSubring₆ K] M') : IsLat (A ⊓ B'.comap f) := by
  obtain ⟨⟨A, a, rfl⟩, B, b, rfl⟩ := And.intro h k
  exact ⟨_, fg_inf_comap a b f, by rw [submoduleInterior_inf, comap_latticeInterior]⟩

theorem inf_ker [Nonsingular K M'] (h : IsLat A) (f : M →ₗ[UnitBallSubring₆ K] M') : IsLat (A ⊓ LinearMap.ker f) := h.inf_comap .bot f

theorem inf_full (h : IsLat A) {F : Submodule (Bop K)ᵐᵒᵖ M} (f : Full F) : IsLat (A ⊓ F.restrictScalars _) := by
  have := Nonsingular.quotient f
  simpa only [LinearMap.ker_restrictScalars, Submodule.ker_mkQ] using h.inf_ker (F.mkQ.restrictScalars (UnitBallSubring₆ K))

theorem relLength_ne_top (h : IsLat A) (w : Shallow A B) : relLength A B ≠ ⊤ := by
  obtain ⟨n, v, rfl⟩ := h.exists_eq
  refine w.relLength_ne_top ?_
  rw [openLat, deep_latticeInterior, relLength_latticeInterior_left, relLength_latticeInterior_right, ← map_comb, ← map_deep]
  exact ne_top_of_le_ne_top (by rw [deep_cols, relLength_cols .rfl, extLength_eq]; simp) (relLength_map_le ..)

theorem dim_ne_top (h : IsLat A) : dim (.span (Bop K)ᵐᵒᵖ (A : Set M)) ≠ ⊤ := by
  obtain ⟨B, f, rfl⟩ := h
  rw [span_latticeInterior]; exact dim_ne_top_of_fg f.span

variable [Nonsingular K M]

protected theorem inf (h : IsLat A) (k : IsLat B) : IsLat (A ⊓ B) := h.inf_comap k .id

theorem rlen_deep_eq_mul_rdim (h : IsLat A) (p : 0 ≤ t) : rlen A (deep t A) = t * realModuleDim₂ (.span (Bop K)ᵐᵒᵖ (A : Set M)) := by
  obtain ⟨n, v, rfl⟩ := h.exists_eq
  have k : LinearMap.ker (comb K v) = cols (sub _) := Submodule.ext fun c => (comb_eq_zero v c).trans mem_cols_sub.symm
  rw [openLat, span_latticeInterior, Submodule.span_span_of_tower, ← range_combine, ← Submodule.map_top, realModuleDim₂, dim_map_free, colSpan_top, deep_latticeInterior, realRelLength_latticeInterior_left,
    realRelLength_latticeInterior_right, ← map_comb, ← map_deep, realLength_map, Submodule.comap_map_eq, k]
  generalize colSpan (LinearMap.ker (combine K v)) = X
  have e := len_eq_of_le_left (lat_le_ball X) (ball t)
  rw [len_ball_ball p, len_lat_ball X p] at e
  rw [← realRelLength_inf, sup_comm, ← inf_sup_assoc_of_le _ (deep_le p), inf_comm, ← cols_inf, deep_cols, twist_ball, add_zero, ← lat, ← cols_sup, realRelLength_cols,
    ENNReal.toReal_ofReal (by simp), excess_of_ge₂ le_top, rk_top]
  linarith

theorem le_of_relLength (h : IsLat A) (k : IsLat B) (e : relLength A B = 0) : A ≤ B := by
  obtain ⟨⟨n, v, rfl⟩, B, b, rfl⟩ := And.intro h.exists_eq k
  obtain ⟨Z, -, z⟩ := exists_cols (fg_inf_comap (cols_fg .rfl) b (comb K v))
  rw [openLat, relLength_latticeInterior_left, relLength_latticeInterior_right, ← map_comb, relLength_map, ← relLength_inf, ← z, relLength_cols .rfl, modRelLength_eq_zero_iff] at e
  exact openPart_mono ((map_comb v).ge.trans (Submodule.map_le_iff_le_comap.2 ((cols_mono e).trans (z.le.trans inf_le_right))))

end IsLat
end SteinbergRankThree.Bundles
