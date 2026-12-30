import Gln.GaussianModel.Varieties.Contraction.Rounding.Functor
import Gln.GaussianModel.Varieties.Transfer.NeumannRanks

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Contract.Toric
open CategoryTheory Limits RamanujanBound Finset Round Round.Graded Function
open Jets (rlen kos)
open scoped ModuleCat.Algebra

variable {r w : ℕ} {R Λ M M' : Type} [Ring R] [Algebra ℚ R] {T : Toric r R} {v : Values} [AddCommGroup M] [AddCommGroup M']

abbrev twists (r w : ℕ) (a : Fin (w + r + 2)) : ℚ := a.1

section
variable {F G : T.graded.Window w ⥤ v.C} [F.Additive] [G.Additive]

theorem len_obj_eq_zero (h : len F = 0) (P) : len (F.obj P) = 0 := (len_nonneg _).antisymm' <| by
  rw [← rank_id, ← F.map_id, ← sum_out_into, F.map_sum]
  exact (rank_sum_le ..).trans (sum_nonpos fun i _ => F.map_comp (out P i) _ ▸ (rank_comp_le_mid ..).trans ((len_unit_le F P.a).trans h.le))

theorem ranks_eq_of_rank (f : F ⟶ G) (a : rank f = len F) (b : rank f = len G) : Round.ranks F = Round.ranks G := funext fun m => by
  have := additive_of_mono (kernel.ι f)
  have := additive_of_epi (cokernel.π f)
  have k P : rank (f.app P) = len (F.obj P) ∧ rank (f.app P) = len (G.obj P) :=
    ⟨(sub_eq_zero.1 ((len_kernel _).symm.trans ((len_congr (PreservesKernel.iso ((evaluation ..).obj P) f)).symm.trans (len_obj_eq_zero (by simp [len_kernel, a]) P)))).symm,
      (sub_eq_zero.1 ((len_cokernel _).symm.trans ((len_congr (PreservesCokernel.iso ((evaluation ..).obj P) f)).symm.trans (len_obj_eq_zero (by simp [len_cokernel, b]) P)))).symm⟩
  have x := (rank_sylvester (m.map F).hom (biproduct.map fun j => f.app (m.tgt j))).trans (add_le_add le_rfl ((congrArg rank (m.comm f)).trans_le (rank_comp_le_right ..)))
  have y := (rank_sylvester (biproduct.map fun j => f.app (m.src j)) (m.map G).hom).trans (add_le_add le_rfl ((congrArg rank (m.comm f)).ge.trans (rank_comp_le_left ..)))
  simp only [rank_biproduct_map, len_biproduct, (k _).1] at x
  simp only [rank_biproduct_map, len_biproduct, (k _).2] at y
  unfold Round.ranks; linarith

variable [Module v.R M] [Module v.R M'] {ρ : R →+* Module.End v.R M} {ρ' : R →+* Module.End v.R M'} {N : _ → Submodule v.R M} {N' : _ → Submodule v.R M'}
  (h : T.Acts (twists r w) ρ N) (h' : T.Acts (twists r w) ρ' N')

def Acts.point (a) : (h.functor.obj (T.line _ a)).obj →ₗ[v.R] M := .proj () ∘ₗ (space ρ N (T.line (twists r w) a)).subtype

theorem Acts.range_point (a) : (h.point a).range = N a :=
  le_antisymm (Set.range_subset_iff.2 fun s => s.2.1 () trivial) fun q m => ⟨⟨fun _ => q, fun _ _ => m, funext fun _ => (on_apply ..).trans (by simp)⟩, rfl⟩

theorem Acts.len_functor : len h.functor = ∑ a, rlen v.R (N a) := sum_congr rfl fun a _ =>
  (congrArg ENNReal.toReal (moduleLength_congr (.ofInjective (h.point a) fun _ _ e => Subtype.ext (funext fun _ => e)))).trans (relLength_eq (h.range_point a))

def Acts.hom (f : M →ₗ[v.R] M') (c : ∀ x q, f (ρ x q) = ρ' x (f q)) (m : ∀ a, ∀ q ∈ N a, f q ∈ N' a) : h.functor ⟶ h'.functor :=
  have k {V W : T.Obj} (g : V ⟶ W) s : apply ρ' g (f ∘ s) = f ∘ apply ρ g s := by ext; simp [on_apply, c]
  { app _ := ofLin ((f.compLeft _).restrict fun _ n => ⟨fun i _ => m _ _ (n.1 i trivial), (k ..).trans (congrArg (f ∘ ·) n.2)⟩)
    naturality _ _ _ := lin_ext fun _ => Subtype.ext (k ..).symm }

theorem Intertwines.coranks {X Y : T.graded.Window w ⥤ T.graded.Window w} [Y.Additive] (u : X ⟶ Y) {j} (k : Intertwines ρ (Y ⋙ F) j) (mem : ∀ a s, j a s ∈ N a) [X.Additive]
    (z : ∀ a s, j a (lin (F.map (u.app _)) s) = 0) (l : ∀ a, rlen v.R (j a).range = rlen v.R (N a) ∧ rank (F.map (u.app (T.line _ a))) + rlen v.R (N a) = len (F.obj (Y.obj (T.line _ a)))) :
    coranks u (Round.ranks F) = Round.ranks h.functor := by
  let d := Functor.whiskerRight u F
  have zero : d ≫ k.hom h mem = 0 := NatTrans.ext (funext fun P => lin_ext fun s => Subtype.ext (funext fun i => (congrArg (j _ <| lin · s) (d.naturality (out P i))).symm.trans (z ..)))
  have := additive_of_epi (cokernel.π d)
  have e : rank (cokernel.desc _ _ zero) = ∑ a, rlen v.R (N a) := by
    rw [← rank_epi_comp (cokernel.π d), cokernel.π_desc, rank_def]; exact sum_congr rfl fun a _ => (k.rank_app h mem a).trans (l a).1
  rw [coranks_eq u F (cokernel.π d) (congr_app (cokernel.condition d)) fun P =>
    add_eq_of_eq_sub' ((len_congr (PreservesCokernel.iso ((evaluation ..).obj P) d)).trans (len_cokernel _))]
  refine ranks_eq_of_rank _ (e.trans ?_) (e.trans h.len_functor.symm)
  rw [len_cokernel, len_def, rank_def, ← sum_sub_distrib]; exact sum_congr rfl fun a _ => eq_sub_of_add_eq' (l a).2

end

variable (T w) in
def Rounded (μ : Weight (T.graded.Window w)) (π : CatCenter T.Obj) (C ε : ℝ) : Prop := ∀ v : Values,
  (∀ (M : _ ⥤ v.C) [M.Additive], Kills (B := T.graded) π (Round.ranks M) → |μ (Round.ranks M)| ≤ (C + ε) * len M) ∧
  ∀ (M D : ℕ → _ ⥤ v.C) [∀ i, (M i).Additive] [∀ i, (D i).Additive] (m), Filtered M D m → Kills (B := T.graded) π (Round.ranks (M m)) →
    |μ (Round.ranks (M m)) - ∑ i ∈ range m, μ (Round.ranks (D i))| ≤ C * ∑ i ∈ range m, T.graded.defect w (Round.ranks (D i)) + ε * len (M m)

variable {μ : Weight (T.graded.Window w)} {π : CatCenter T.Obj} {C ε : ℝ}

open ZeroObject in
theorem filtered_two {P : (_ _ : ℕ → T.graded.Window w ⥤ v.C) → ℕ → Prop}
    (a : ∀ (M D : ℕ → T.graded.Window w ⥤ v.C) [∀ i, (M i).Additive] [∀ i, (D i).Additive] m, Filtered M D m → P M D m)
    {F G H : T.graded.Window w ⥤ v.C} [x : F.Additive] [y : G.Additive] [z : H.Additive] {f : F ⟶ G} {g : G ⟶ H} {e} (ex : (ShortComplex.mk f g e).ShortExact) :
    ∃ M D, M 2 = G ∧ D 0 = F ∧ D 1 = H ∧ P M D 2 := by
  have one := (ShortComplex.Splitting.ofIsZeroOfIsIso (.mk (0 : 0 ⟶ F) (𝟙 F) zero_comp) (isZero_zero _) (IsIso.id F)).shortExact
  have o : Functor.Additive (0 : T.graded.Window w ⥤ v.C) := inferInstance
  refine ⟨Nat.rec 0 fun j _ => j.rec F fun _ _ => G, Nat.rec F fun _ _ => H, rfl, rfl, rfl, @a _ _ ?_ ?_ 2 ⟨(size_ranks _).trans len_zero, ?_⟩⟩
  · rintro (_ | _ | _); exacts [o, x, y]
  · rintro (_ | _); exacts [x, z]
  · rintro (_ | _ | _) l
    exacts [⟨(0 : 0 ⟶ F), 𝟙 F, zero_comp, fun P => (one.map_of_exact ((evaluation _ v.C).obj P) :)⟩, ⟨f, g, e, fun P => (ex.map_of_exact ((evaluation _ v.C).obj P) :)⟩, by omega]

theorem Rounded.sub (t : T.Rounded w μ π C ε) (C0 : 0 ≤ C) (ε0 : 0 ≤ ε) {F G : T.graded.Window w ⥤ v.C} [F.Additive] [G.Additive] (f : F ⟶ G) [Mono f]
    (k : Kills (B := T.graded) π (Round.ranks G)) : |μ (Round.ranks F) - μ (Round.ranks G)| + C * T.graded.defect w (Round.ranks F) ≤
      C * (2 + 3 * terms r w) * (T.graded.defect w (Round.ranks G) + len G - len F) + 2 * ε * len G := by
  have := additive_of_epi (cokernel.π f)
  have ex : (ShortComplex.mk _ _ (cokernel.condition f)).ShortExact := ⟨ShortComplex.exact_cokernel f⟩
  obtain ⟨b, a⟩ := t v
  obtain ⟨M, D, x, y, z, a⟩ := filtered_two a ex
  simp only [sum_range_succ _ 1, sum_range_one, x, y, z, k, true_imp_iff] at a
  replace b := b (cokernel f) (k.of_le (ranks_le_of_epi (cokernel.π f)))
  have c := le_of_abs_le (defect_three (cokernel.condition f)).1
  have d := defect_le (cokernel f)
  simp only [Round.gap, rank_of_epi (cokernel.π f), len_cokernel, rank_of_mono f, abs_le] at a b c d
  have := mul_nonneg C0 (sub_nonneg.2 (len_le_of_mono f))
  have := mul_nonneg (mul_nonneg C0 (terms_pos (r := r) (w := w)).le) (defect_nonneg G)
  have := mul_nonneg ε0 (len_nonneg F)
  replace c := mul_le_mul_of_nonneg_left c C0
  replace d := mul_le_mul_of_nonneg_left d C0
  rw [← le_sub_iff_add_le, abs_le]; constructor <;> linarith

theorem Acts.kills [Module v.R M] {ρ : R →+* Module.End v.R M} {N} (h : T.Acts (twists r w) ρ N) {z} (c : ∀ y, Commute z y) (k : ∀ a, ∀ q ∈ N a, ρ z q = 0) :
    Kills (B := T.graded) (T.center c) (Round.ranks h.functor) := fun P f e => (ranks_of ..).trans <| .trans (congrArg rank <| lin_ext fun s => Subtype.ext <| funext fun j =>
  (on_apply ..).trans (sum_eq_zero fun i _ => by rw [e, entry_center, c, map_mul, Module.End.mul_apply]; exact (congrArg _ (k _ _ (s.2.1 i trivial))).trans (map_zero _))) rank_zero

theorem Rounded.chain {z} {c : ∀ y, Commute z y} (t : T.Rounded w μ (T.center c) C ε) (C0 : 0 ≤ C) (ε0 : 0 ≤ ε) [Module v.R M] {M' : ℕ → Type} [∀ j, AddCommGroup (M' j)]
    [∀ j, Module v.R (M' j)] {ρ} {ρ' : ∀ j, _} {N : ℕ → _} {D : ∀ j, _} (f : ∀ j, M →ₗ[v.R] M' j) (h : ∀ j, T.Acts (twists r w) ρ (N j)) (k : ∀ j, T.Acts (twists r w) (ρ' j) (D j))
    (comm : ∀ j x q, f j (ρ x q) = ρ' j x (f j q)) {m} (zero : ∀ a, N 0 a = ⊥) (kill : ∀ a, ∀ q ∈ N m a, ρ z q = 0) (kill' : ∀ j a, ∀ q ∈ D j a, ρ' j z q = 0)
    (step : ∀ j < m, ∀ a, N j a = N (j + 1) a ⊓ (f j).ker ∧ N (j + 1) a ≤ (D j a).comap (f j)) :
    letI x := T.ranks _ ρ (N m); letI y j := T.ranks _ (ρ' j) (D j); letI s := T.graded.size w
    s x ≤ ∑ j ∈ range m, s (y j) ∧ |μ x - ∑ j ∈ range m, μ (y j)| ≤
      C * (2 + 3 * terms r w) * (∑ j ∈ range m, (T.graded.defect w (y j) + s (y j)) - s x) + ε * (s x + 2 * ∑ j ∈ range m, s (y j)) := by
  have I j : T.Acts (twists r w) (ρ' j) fun a => (N (j + 1) a).map (f j) :=
    ⟨fun a => have := (h (j + 1)).fin a; inferInstance, fun n ⟨q, m, e⟩ => ⟨_, (h _).mem n m, e ▸ comm ..⟩⟩
  replace zero : len (h 0).functor = 0 := (h 0).len_functor.trans (sum_eq_zero fun a _ => Fibre.realLength_bot (zero a).le)
  have a := (t v).2 (h · |>.functor) (I · |>.functor) m ⟨(size_ranks _).trans zero, fun j l => ?_⟩ ((h m).kills c kill)
  · have b := sum_le_sum fun j (l : j ∈ range m) =>
      let g := (I j).hom (k j) .id (fun _ _ => rfl) fun a => Submodule.map_le_iff_le_comap.2 (step j (mem_range.1 l) a).2
      have : ∀ P, Mono (g.app P) := fun P => ConcreteCategory.mono_of_injective _ fun _ _ e => Subtype.ext (Subtype.mk.inj e)
      have := NatTrans.mono_of_mono_app g
      t.sub C0 ε0 g ((k j).kills c (kill' j))
    have e : ∑ j ∈ range m, len (I j).functor = len (h m).functor := sum_range_induction _ (fun j => len (h j).functor) zero m fun j l => by
      rw [(h _).len_functor, (h _).len_functor, (I _).len_functor, ← sum_add_distrib]; exact sum_congr rfl fun a _ => have := (h (j + 1)).fin a; (step j l a).1 ▸ rlen_eq_rlen_inf_ker_add_rlen_map ..
    replace b := (add_le_add (abs_sum_le_sum_abs ..) le_rfl).trans (sum_add_distrib.ge.trans b)
    simp only [← (h _).ranks_functor, ← (k _).ranks_functor, size_ranks, sum_add_distrib, sum_sub_distrib, ← mul_sum, e] at b ⊢
    refine ⟨e ▸ sum_le_sum fun j l => ?_, ?_⟩
    · rw [(I _).len_functor, (k _).len_functor]; exact sum_le_sum fun a _ => have := (k j).fin a; realLength_mono (Submodule.map_le_iff_le_comap.2 (step j (mem_range.1 l) a).2)
    linarith [abs_sub_le (μ (Round.ranks (h m).functor)) (∑ j ∈ range m, μ (Round.ranks (I j).functor)) (∑ j ∈ range m, μ (Round.ranks (k j).functor))]
  refine ⟨(h j).hom (h _) .id (fun _ _ => rfl) fun a q n => ((step j l a).1.le n).1, (h _).hom (I j) (f j) (comm j) fun _ q n => ⟨q, n, rfl⟩,
    NatTrans.ext (funext fun P => lin_ext fun s => Subtype.ext (funext fun i => ((step j l _).1.le (s.2.1 i trivial)).2)), fun P =>
      ShortExact.reflects_shortExact_of_faithful (ObjectProperty.ι _) (ModuleCat.shortComplex_shortExact _ (fun s => ⟨fun e => ?_, ?_⟩) 
        (fun _ _ e => Subtype.ext (Subtype.mk.inj e)) fun s => ?_)⟩
  · exact ⟨⟨s.1, fun i _ => (step j l _).1.ge ⟨s.2.1 i trivial, congrFun (Subtype.mk.inj e) i⟩, s.2.2⟩, rfl⟩
  · rintro ⟨s, rfl⟩; exact Subtype.ext (funext fun i => ((step j l _).1.le (s.2.1 i trivial)).2)
  · choose q n e using fun i => s.2.1 i trivial
    refine ⟨⟨apply ρ (𝟙 P.V) q, fun i _ => ?_, (on_comp ..).symm.trans (by rw [Category.comp_id]; rfl)⟩, Subtype.ext (.trans (funext fun i => ?_) s.2.2)⟩
    · rw [on_apply]; exact sum_mem fun _ _ => (h _).mem (cast_mem (P.V.mem _ _)) (n _)
    · change f j (apply ρ _ q i) = _; simp [on_apply, comm, e]

section
open TensorProduct
variable (Λ) [Ring Λ] [BigLength Λ] [Module Λ M] [Module Λ M']

def rational : Values := letI := Transfer.restrictLength (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := Λ)).toRingHom; ⟨ℚ ⊗[ℤ] Λ⟩

variable {Λ} (ρ : R →+* Module.End Λ M) {ρ' : R →+* Module.End Λ M'}

omit [Module Λ M'] in
theorem mlen_eq_mlen_rational [Module (rational Λ).R M'] (f : M ≃+ M') (h : ∀ (c : Λ) q, f (c • q) = (show (rational Λ).R from 1 ⊗ₜ c) • f q) {N : Submodule Λ M} {N' : Submodule (rational Λ).R M'}
    (k : ∀ q, q ∈ N ↔ f q ∈ N') : moduleLength Λ N = moduleLength (rational Λ).R N' :=
  moduleLength_congr (N := (ModuleCat.restrictScalars (S := (rational Λ).R) (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := Λ)).toRingHom).obj (.of _ N'))
    { f.subtypeEquiv k with map_add' _ _ := Subtype.ext (f.map_add ..), map_smul' _ _ := Subtype.ext (h ..) }

def Up (_ : R →+* Module.End Λ M) := M deriving AddCommGroup

instance : Module (rational Λ).R (Up ρ) := Module.compHom M (Algebra.TensorProduct.lift ((Module.toModuleEnd ℤ M).comp (ρ.comp (algebraMap ℚ R))).toIntAlgHom
  (Algebra.lsmul ℤ ℤ M) fun x (c : Λ) => LinearMap.ext ((ρ (algebraMap ℚ R x)).map_smul c)).toRingHom

variable {ρ}

def upMap (f : M →ₗ[Λ] M') (h : ∀ (c : ℚ) q, f (ρ (algebraMap _ _ c) q) = ρ' (algebraMap _ _ c) (f q)) : Up ρ →ₗ[(rational Λ).R] Up ρ' where
  toAddHom := f.toAddHom
  map_smul' c q := by
    induction c using TensorProduct.inductionOn with
    | tmul x c => exact (h x _).trans (congrArg _ (f.map_smul c q))
    | add _ _ a b => exact (congrArg f (add_smul (R := (rational Λ).R) (M := Up ρ) ..)).trans ((f.map_add ..).trans ((congrArg₂ _ a b).trans (add_smul (R := (rational Λ).R) (M := Up ρ') ..).symm))

variable (ρ) in
def upRep : R →+* Module.End (rational Λ).R (Up ρ) :=
  .mk' ⟨⟨fun x => upMap (ρ x) fun c => LinearMap.congr_fun ((Algebra.commute_algebraMap_right c x).map ρ), LinearMap.ext fun q => LinearMap.congr_fun ρ.map_one q⟩,
    fun x y => LinearMap.ext fun q => LinearMap.congr_fun (ρ.map_mul x y) q⟩ fun x y => LinearMap.ext fun q => LinearMap.congr_fun (ρ.map_add x y) q

variable {N : _ → Submodule Λ M} (h : T.Acts (twists r w) ρ N)

def Acts.up (a : Fin (w + r + 2)) : Submodule (rational Λ).R (Up ρ) where
  toAddSubmonoid := (N a).toAddSubmonoid
  smul_mem' c q m := by
    induction c using TensorProduct.inductionOn with
    | tmul x c => exact h.mem (x := algebraMap ℚ R x) (by rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ x (cast_mem T.one_mem)) ((N a).smul_mem c m)
    | add _ _ x y => exact Set.mem_of_eq_of_mem (add_smul (R := (rational Λ).R) ..) ((N a).add_mem x y)

theorem Acts.acts_up : T.Acts (twists r w) (upRep ρ) h.up :=
  ⟨fun a => ⟨(mlen_eq_mlen_rational (M' := Up ρ) (N := N a) (.refl M) (fun c q => (LinearMap.congr_fun ((ρ.comp (algebraMap ℚ R)).map_one) _).symm) fun _ => .rfl).symm.trans_ne (h.fin a).1⟩, h.mem⟩

theorem Acts.ranks_up : T.ranks _ (upRep ρ) h.up = T.ranks (twists r w) ρ N := funext fun m => by
  have k {V W : T.Obj} (f : V ⟶ W) s : apply (upRep ρ) f s = apply ρ f s := funext fun j => (on_apply ..).trans (on_apply ρ ..).symm
  refine congrArg ENNReal.toReal (mlen_eq_mlen_rational (M' := ∀ j, Shape (m.tgt j).V.shape → Up ρ)
    (.refl (∀ j, Shape (m.tgt j).V.shape → M)) (fun c q => funext₂ fun _ _ => (LinearMap.congr_fun ((ρ.comp (algebraMap ℚ R)).map_one) _).symm)
    fun t => exists_congr fun s => and_congr (forall₂_congr fun _ _ => and_congr .rfl (k ..).symm.congr_left) (Eq.congr_left (funext fun j => ?_))).symm
  exact (LinearMap.sum_apply ..).trans ((LinearMap.sum_apply (M := ∀ i, _ → Up ρ) (M₂ := _ → Up ρ) ..).trans (sum_congr rfl fun _ _ => k ..)).symm

end

end GaussianVarieties.Contract.Toric
