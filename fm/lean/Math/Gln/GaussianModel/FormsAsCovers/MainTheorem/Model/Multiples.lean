import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Thickness

noncomputable section
namespace FormsAsCovers.Summit.Model
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Matrix Tests.Filtration
open GaussianFoundations.TestsBoundedBy (even odd halves)
open scoped ENNReal

theorem exists_corner (K : Type) [OpField K] {w : ℝ} (p : 0 ≤ w) (l : w ≤ 1) : ∃ φ : K →ₙ+* K, (∀ c x, φ (ev c * x) = ev c * φ x) ∧
    ∀ {α β : Type} [Fintype α] [Fintype β] (A : Matrix α β K), Mx.rk (A.map φ) = w * Mx.rk A := by
  obtain ⟨e, i, rfl⟩ := exists_idempotent K p l
  obtain ⟨J, fix, free⟩ : ∃ J : Site ↪ Site, (∀ t, J (even t) = even t) ∧ ∀ s t, odd (odd t) ≠ J s :=
    ⟨halves.symm.toEmbedding.trans (.trans (.sumMap (.refl _) even) halves.toEmbedding), by simp [even],
      halves.surjective.forall.2 fun s t => by cases s <;> simp [even, odd]⟩
  have dis : Disjoint (odd '' .range odd) (J '' .univ) := Set.disjoint_left.2 fun _ ⟨_, ⟨t, a⟩, b⟩ ⟨s, _, c⟩ => free s t (by rw [a, b, c])
  have lies : Lies (odd '' .range odd) (od (od e)) := lies_move odd (lies_range_odd_oddEmbedding e)
  have com (x : K) := (lies.apart (lies_move J (Nominal.lies x)) dis).commute
  refine ⟨⟨⟨fun x => od (od e) * moveHom J x, fun x y => ?_⟩, by simp only [map_zero, mul_zero], by simp only [map_add, mul_add, implies_true]⟩, fun c x => ?_, fun A => ?_⟩
  · rw [map_mul, moveHom_apply, (com x).symm.mul_mul_mul_comm, ← map_mul od, ← map_mul od, i]
  · have k : moveHom J (ev c) = ev c := move_eq_self J (lies_ev c) (Set.forall_mem_range.2 fix)
    change od (od e) * moveHom J (ev c * x) = _; rw [map_mul, k]; exact (evenEmbedding_apart_oddEmbedding c (od e)).commute.symm.left_comm _
  · refine (Mx.rk_smul (a := A.map (moveHom J)) (lies.apart (lies_pi.2 fun _ => lies_pi.2 fun _ => lies_move J (Nominal.lies _)) dis)).trans ?_
    rw [Mx.rk_map (by simp only [rkOf_field, norm_hom, implies_true]), rkOf_field, norm_hom, norm_hom]

namespace Over
variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M N : Y.Mod H} {a b v : Deg H} {w r : ℝ} {n : Deg H → ℕ}
  {R : Matrices Y.all Y.C n}

local notation "𝐡" => Tests.Space.polar H

def IsMultiple (w : ℝ) (M N : Y.Mod H) : Prop := ∀ ⦃α β : Type⦄ [Fintype α] [Fintype β] (a : α → Deg H) (b : β → Deg H) (x), blockRank N a b x = w * blockRank M a b x

namespace IsMultiple
variable (h : IsMultiple w M N)
include h

theorem reach (a b s) : reach N a b s = w * reach M a b s := by simpa only [blockRank_unit] using! h (fun _ : Unit => a) (fun _ : Unit => b) fun _ _ => Y.all.of (b - a) s

theorem dim (a) : dim N a = w * dim M a := by simpa only [reach_one] using h.reach a a 1

theorem fault (g) : fault N g = w * fault M g := by
  simp only [Model.fault, h _ _ _, show ∀ a, (elen (N.obj a)).toReal = _ from h.dim, ← Finset.mul_sum, Model.dim]; ring

theorem kernels (p : 0 ≤ w) (k : Kernels M a v r) : Kernels N a v (w * r) := fun s m u => by
  rw [h.dim, h.reach, ← mul_add]; exact mul_le_mul_of_nonneg_left (k s m u) p

theorem kills (p : IsPlain N) {D} (k : Kills M D) : Kills N D := fun a b l => have := p.space b
  eq_zero_of_reach (by rw [h.reach, Model.reach, show M.act _ _ _ = 0 from k a b l]; simp)

end IsMultiple

theorem isOver_module (h : ∀ c, R.act a a (Y.const c) = ev (UltraPower.mk late c) • R.act a a 1) : IsOver R.module a :=
  ⟨n a, Submodule.subtype _, (R.of_module.shows a).ker, fun c v => (R.of_module.comm (const_mem_sub c a) v).symm.trans <| by
    rw [h, smul_mulVec, (R.of_module.shows a).fix v]⟩

theorem exists_even (fin : ∀ a, elen (M.obj a) ≠ ∞) : ∃ (n : Deg H → ℕ) (R : Matrices Y.all Y.C n) (ι : _), R.IsMatrixModel M ι ∧
    ∀ a, IsOver M a → ∀ c, R.act a a (Y.const c) = ev (UltraPower.mk late c) • R.act a a 1 := by
  have this (a) : ∃ (n : ℕ) (ι : M.obj a →ₗ[Y.Cᵐᵒᵖ] Fin n → Y.C), Rk ι.ker ⊥ = 0 ∧ (IsOver M a → IsEven (fun c => mul M a a (Y.const c)) (UltraPower.mk late) ι) := by
    by_cases h : IsOver M a
    · exact let ⟨n, ι, h⟩ := h; ⟨n, ι, h.1, fun _ => h⟩
    · exact (ENNReal.exists_nat_gt (fin a)).imp fun _ l => (exists_embedding l.le).imp fun _ z => ⟨z, (h · |>.elim)⟩
  choose n ι z even using this
  obtain ⟨R, h⟩ := exists_matrices z
  refine ⟨n, R, ι, h, fun a o c => ?_⟩
  rw [← R.mul_one (const_mem_sub _ a), smul_eq_diagonal_mul]
  exact (h.shows a).ext fun v => by rw [h.comm (const_mem_sub _ a), (even a o).2, diagonal_const_mulVec]

theorem exists_multiple (fin : ∀ a, elen (M.obj a) ≠ ∞) (p : 0 ≤ w) (l : w ≤ 1) :
    ∃ N, IsMultiple w M N ∧ (∀ a, IsLat Y.C (N.obj a)) ∧ ∀ a, IsOver M a → IsOver N a := by
  obtain ⟨⟨n, R, ι, h, even⟩, φ, const, rank⟩ := And.intro (exists_even fin) (exists_corner Y.C p l)
  refine ⟨(R.map φ).module, fun _ _ _ _ a b x => by rw [(R.map φ).of_module.rank, h.rank]; exact rank (R.blocks a b x), inferInstance, fun a o => isOver_module fun c => ?_⟩
  rw [Matrices.map_act, even a o]; exact Matrix.ext fun _ _ => const ..

theorem exists_hull (fin : ∀ a, elen (M.obj a) ≠ ∞) : ∃ (N : Y.Mod H) (f : M ⟶ N), IsMultiple 1 M N ∧ (∀ a, IsLat Y.C (N.obj a)) ∧ (∀ a, IsOver M a → IsOver N a) ∧
    ∀ a, Rk (f.app a).hom.ker ⊥ = 0 ∧ Rk ⊤ (f.app a).hom.range = 0 := by
  obtain ⟨n, R, ι, h, even⟩ := exists_even fin
  let f a : M.obj a →ₗ[Y.Cᵐᵒᵖ] Mx.img (R.act a a 1) := (ι a).codRestrict _ fun v => ⟨_, (h.shows a).fix v⟩
  refine ⟨R.module, ⟨fun a => ModuleCat.ofHom (f a), fun a b x => ?_⟩, fun _ _ _ _ a b x => by rw [R.of_module.rank, h.rank, _root_.one_mul], inferInstance,
    fun a o => isOver_module (even a o), fun a => ⟨(congrArg (Rk · ⊥) (LinearMap.ker_codRestrict ..)).trans (h.shows a).ker, show Rk ⊤ (f a).range = 0 from ?_⟩⟩
  · obtain ⟨s, m, e⟩ := exists_part a b x
    rw [e M, e R.module]
    exact ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext ((h.comm m v).symm.trans (R.of_module.comm m (f a v))))
  · rw [← Rk.map_eq (Submodule.injective_subtype _), Submodule.map_subtype_top, ← LinearMap.range_comp]; exact (h.shows a).dense

theorem IsRegular.exists_reduced (h : IsRegular M) (o : ∀ a : Deg H, IsConvex a.1 → IsOver M a) :
    ∃ (N : Y.Mod H) (f : M ⟶ N), (∀ a v, (∀ b : Deg H, IsConvex b.1 → ∀ x, M.act a b x v = 0) → f.app a v = 0) ∧
      (∀ a, IsOver N a) ∧ (∀ a, Function.Surjective (f.app a)) ∧ ∀ a : Deg H, IsConvex a.1 → IsIso (f.app a) := by
  obtain ⟨T, mem⟩ : ∃ T : ∀ a, Submodule Y.Cᵐᵒᵖ (M.obj a), ∀ {a v}, v ∈ T a ↔ ∀ b : Deg H, IsConvex b.1 → ∀ x, M.act a b x v = 0 :=
    ⟨fun a => ⨅ (b : Deg H) (_ : IsConvex b.1) (x), (M.act a b x).hom.ker, by simp only [Submodule.mem_iInf, LinearMap.mem_ker, implies_true]⟩
  have le {a b x} (m : x ∈ Y.all.deg H (b - a)) : T a ≤ (T b).comap (M.act a b x).hom := fun v k => mem.2 fun c z y => congr($(M.act_comp m c y) v).trans (mem.1 k c z _)
  let N : Y.Mod H := .mk' (fun a => .of _ (M.obj a ⧸ T a)) (fun _ _ _ m => ModuleCat.ofHom (Submodule.mapQ _ _ _ (le m)))
    (fun a b x y _ _ => ModuleCat.hom_ext (Submodule.quot_hom_ext _ _ _ fun v => congr(Submodule.Quotient.mk ($(map_add (M.act a b) x y) v))))
    (fun a _ => ModuleCat.hom_ext (Submodule.quot_hom_ext _ _ _ fun v => congr(Submodule.Quotient.mk ($(M.act_one a) v))))
    fun _ _ c _ y m _ _ => ModuleCat.hom_ext (Submodule.quot_hom_ext _ _ _ fun v => congr(Submodule.Quotient.mk ($((M.act_comp m c y).symm) v)))
  let f : M ⟶ N := GrMod.homMk (fun a => ModuleCat.ofHom (T a).mkQ) fun a b x m => by rw [GrMod.mk'_act m]; rfl
  refine ⟨N, f, fun _ _ z => (Submodule.Quotient.mk_eq_zero _).2 (mem.2 z), fun a => ?_, fun a => (T a).mkQ_surjective, fun a c => (ConcreteCategory.isIso_iff_bijective _).2 ⟨(injective_iff_map_eq_zero (T a).mkQ).2 fun v z =>
    by simpa [M.act_one] using mem.1 ((Submodule.Quotient.mk_eq_zero _).1 z) a c 1, (T a).mkQ_surjective⟩⟩
  obtain ⟨k, c⟩ := (Tests.Space.eventually_convex a).exists
  obtain ⟨n, ι, z, even⟩ := o _ c
  have m i : (Y.all.axes H).x i ^ k ∈ Y.all.deg H (k • 𝐡 + a - a) := (add_sub_cancel_right (k • 𝐡) a).symm ▸ SetLike.pow_mem_graded k ((Y.all.axes H).mem i)
  generalize k • 𝐡 + a = b at *
  have inj : ((T a).liftQ (.pi fun i => (M.act a b ((Y.all.axes H).x i ^ k)).hom) fun v t => funext fun _ => mem.1 t b c _).ker = ⊥ :=
    Submodule.ker_liftQ_eq_bot _ _ _ fun v z => mem.2 fun e c x => by
      obtain ⟨s, -, q⟩ := exists_part a e x
      refine eq_zero_of_nilpotent (h.ray c) fun i => ⟨k, fun g => ?_⟩
      rw [q, ← ModuleCat.comp_apply, M.act_comp (of_mem ..), (((Y.all.axes H).central i _).pow_left k).eq, ← M.act_comp (m i)]
      exact (congrArg (M.act b g _) (congrFun z i)).trans (map_zero _)
  have all := (IsEven.pi (β := Fin (d + 1)) (ρ := fun c => mul M b b (Y.const c)) (c := UltraPower.mk late) ⟨z, even⟩)
  obtain ⟨n, j, all⟩ := all
  refine ⟨n, _, all.sub (ρ' := fun c => mul N a a (Y.const c)) ((congrArg (Rk · ⊥) inj).trans (Rk.self ⊥)) fun c => (T a).mkQ_surjective.forall.2 fun v => funext fun i => ?_⟩
  rw [show mul N a a (Y.const c) ((T a).mkQ v) = (T a).mkQ _ from (map_mul_apply f v).symm]
  change (mul M a a _ ≫ M.act a b _) v = (M.act a b _ ≫ mul M b b _) v
  rw [M.act_comp (of_mem ..), M.act_comp (m i), (((Y.all.axes H).central i _).pow_left k).eq, sub_self, sub_self]

theorem IsRegular.exists_over (h : IsRegular M) (o : ∀ a : Deg H, IsConvex a.1 → IsOver M a) :
    ∃ (N : Y.Mod H) (f : M ⟶ N), (∀ a, IsOver N a) ∧ (∀ a, Function.Surjective (f.app a)) ∧ ∀ a : Deg H, IsConvex a.1 → IsIso (f.app a) :=
  let ⟨N, f, _, k⟩ := h.exists_reduced o; ⟨N, f, k⟩

theorem reach_of_iso (f : M ⟶ N) (p : IsIso (f.app a)) (q : IsIso (f.app b)) (s) : reach N a b s = reach M a b s := by
  rw [reach, reach, ← Rk.map_eq (asIso (f.app b)).toLinearEquiv.injective, Submodule.map_bot, ← LinearMap.range_comp,
    ← (asIso (f.app a)).toLinearEquiv.range_comp (N.act a b _).hom]
  exact congr((Rk $((f.comm a b _).symm).hom.range ⊥).toReal)

theorem IsRegular.of_iso (h : IsRegular M) (f : M ⟶ N) (k : ∀ a : Deg H, IsConvex a.1 → IsIso (f.app a)) : IsRegular N := fun g c => by
  have cv {g : Deg H} (c : IsConvex g.1) (n : ℕ) : IsConvex (g + n • 𝐡).1 := (convex P).Convex.add_mem c (nsmul_mem H.2 n)
  simpa using good_iff_exact.2 (fun n => (isExactAt_of_good H.2 h (cv c n)).of_iso f fun m => k _ (cv (cv c n) m)) 0

theorem IsOver.of_iso (h : IsOver M a) (f : M ⟶ N) (k : IsIso (f.app a)) : IsOver N a := h.quot f (by simp [(ModuleCat.epi_iff_range_eq_top (f.app a)).1 inferInstance])

theorem Kills.quot {D} (h : Kills M D) (p : IsPlain N) (f : M ⟶ N) (z : ∀ a, Rk ⊤ (f.app a).hom.range = 0) : Kills N D := fun a b l => have := p.space b
  ModuleCat.hom_ext (LinearMap.ker_eq_top.1 (top_unique (eq_zero_of_null (z a) fun _ ⟨v, e⟩ => e ▸ (map_mul_apply f v).symm.trans (by simp [h a b l]))))

theorem IsRegular.exists_sheaf (h : IsRegular M) (o : ∀ a : Deg H, IsConvex a.1 → IsOver M a) (k : ∀ ε > 0, ∃ θ > (0 : ℝ), Kernels M 𝐡 (θ • 𝐡) ε) :
    ∃ (E : Y.Sheaf H) (f : M ⟶ E.M), (∀ a, Rk ⊤ (f.app a).hom.range = 0) ∧ ∀ a : Deg H, IsConvex a.1 → Rk (f.app a).hom.ker ⊥ = 0 ∧
      ∀ b : Deg H, IsConvex b.1 → ∀ s, reach E.M a b s = reach M a b s := by
  obtain ⟨Q, f, all, onto, iso⟩ := h.exists_over o
  obtain ⟨N, g, same, space, lies, null⟩ := exists_hull fun a => (all a).finite
  have eq {a b : Deg H} (x : IsConvex a.1) (y : IsConvex b.1) s : reach N a b s = reach M a b s := by rw [same.reach, _root_.one_mul, reach_of_iso f (iso a x) (iso b y)]
  have reg : IsRegular N := fun g => good_of_fault (M := N) (g := g) fun g c => by rw [same.fault, (isExactAt_of_good H.2 (h.of_iso f iso) c).fault fun a => (all a).finite, mul_zero]
  have thick := reg.thick (fun a => (lies a (all a)).finite) fun ε p => (k ε p).imp fun θ ⟨z, k⟩ => ⟨z, fun s m u => by
    rw [← reach_one, eq (a := 𝐡) (b := 𝐡) H.2 H.2, eq (a := 𝐡) H.2 (isConvex_add (a := 𝐡) H.2 z.le rfl), reach_one]; exact k s m u⟩
  refine ⟨⟨N, ⟨space, fun a => lies a (all a)⟩, reg, thick⟩, f ≫ g, fun a => ?_, fun a c => ⟨?_, fun _ => eq c⟩⟩
  · exact (congrArg (Rk ⊤) (LinearMap.range_comp_of_range_eq_top (g.app a).hom (LinearMap.range_eq_top.2 (onto a)))).trans (null a).2
  · have := iso a c
    have k := Rk.comap_le (f.app a).hom (g.app a).hom.ker ⊥
    rwa [(null a).1, Submodule.comap_bot, (ModuleCat.mono_iff_ker_eq_bot (f.app a)).1 inferInstance, le_zero_iff] at k

theorem Sheaf.exists_multiple (E : Y.Sheaf H) (p : 0 ≤ w) (l : w ≤ 1) : ∃ F : Y.Sheaf H, IsMultiple w E.M F.M := by
  obtain ⟨N, same, space, lies⟩ := Over.exists_multiple E.finite p l
  replace lies a := lies a (E.plain.isOver a)
  have reg : IsRegular N := fun g => good_of_fault (M := N) (g := g) fun g c => by rw [same.fault, (isExactAt_of_good H.2 E.regular c).fault E.finite, mul_zero]
  exact ⟨⟨N, ⟨space, lies⟩, reg, reg.thick (fun a => (lies a).finite) fun ε z => (eventually_mem_nhdsWithin.and (E.eventually_kernels (a := 𝐡) (v := 𝐡) H.2 H.2 z)).exists.imp
    fun θ h => ⟨h.1, (same.kernels p h.2).mono (mul_le_of_le_one_left z.le l)⟩⟩, same⟩

end Over
end FormsAsCovers.Summit.Model
