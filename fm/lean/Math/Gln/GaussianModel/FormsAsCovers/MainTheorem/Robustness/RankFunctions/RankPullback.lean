import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.OppositeRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.MovedModuleRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.TotalSpace.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.RuzsaCovering

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport Set
open Transport.Frame (rowModuleFunctor)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open Summit.Near (EvenSiteBaseChange)
open Products.Rough (HasLengths ex dm ex_mono constants sharp isSharp_sharp submoduleKoszulLength hilbert shift IsSlim convex_of convex_add convex_smul)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {N K : ℕ} {η : ℝ}

open Diagonal.SheafComparison (Shape Close)
open Weak (ample)
open GenericFibreTheory.Rational (Spaces)
open Ranks (IsRank IsFit)
open Tests.Filtration

section
variable {F : Type} [GaussianFoundations.Laurent.OpField F] {X₀ : Summit.Model P d} {Y₀ : X₀.Over} {H : (convex P).Convex} {a : Deg H}

theorem defect_congr₃ (𝔸 : Axes (Y₀.all.deg H) d) (𝔹 : Axes (Y.all.deg H) d) {M : GrMod (Y₀.all.deg H) (ModuleCat.{0} Fᵐᵒᵖ)} {M' : GrMod (Y.all.deg H) (ModuleCat.{0} Fᵐᵒᵖ)} [HasLengths M]
    [HasLengths M'] {b} {ψ : ℕ → Deg H} (eq : ∀ k, ψ k = b + k • 𝔹.h) {φ φ' : F →+* F} (j : ∀ k : ℕ, M.obj (a + k • 𝔸.h) →ₛₗ[φ.op] M'.obj (ψ k))
    (j' : ∀ k : ℕ, M'.obj (ψ k) →ₛₗ[φ'.op] M.obj (a + k • 𝔸.h)) (left : ∀ k v, j' k (j k v) = v) (right : ∀ k v, j k (j' k v) = v)
    (comm : ∀ k l i v, k + 1 = l → j l (M.act _ _ (𝔸.x i) v) = M'.act _ _ (𝔹.x i) (j k v)) : submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : Products.GradedSubmodules M) a = submoduleKoszulLength 𝔹.cen 𝔹.h (⊤ : Products.GradedSubmodules M') b := by
  obtain rfl := funext eq
  let u : (∀ T : Finset (Fin (d + 1)), M.obj (a + T.card • 𝔸.h)) →ₛₗ[φ.op] ∀ T : Finset (Fin (d + 1)), M'.obj (b + T.card • 𝔹.h) :=
    ⟨⟨fun v T => j _ (v T), fun _ _ => funext fun _ => map_add ..⟩, fun _ _ => funext fun _ => (j _).map_smulₛₗ ..⟩
  let u' : (∀ T : Finset (Fin (d + 1)), M'.obj (b + T.card • 𝔹.h)) →ₛₗ[φ'.op] ∀ T : Finset (Fin (d + 1)), M.obj (a + T.card • 𝔸.h) :=
    ⟨⟨fun v T => j' _ (v T), fun _ _ => funext fun _ => map_add ..⟩, fun _ _ => funext fun _ => (j' _).map_smulₛₗ ..⟩
  have l v : u' (u v) = v := funext fun _ => left ..
  have r v : u (u' v) = v := funext fun _ => right ..
  have k v : u (Products.Whole.diff M 𝔸.cen 𝔸.h a v) = Products.Whole.diff M' 𝔹.cen 𝔹.h b (u v) := funext fun T => by
    change j _ _ = _
    rw [Products.Whole.diff_apply, Products.Whole.diff_apply, map_sum]
    exact Finset.sum_congr rfl fun i m => (map_zsmul ..).trans (congrArg _ (comm _ _ i _ (Finset.card_erase_add_one m)))
  have same {U V} (x : U ≤ .comap u V) (y : V ≤ .comap u' U) : dm U = dm V := le_antisymm
    (Diagonal.SheafComparison.ex_image u' V (fun v m => Submodule.subset_span ⟨_, x m, l v⟩) bot_le) (Diagonal.SheafComparison.ex_image u U (fun v m => Submodule.subset_span ⟨_, y m, r v⟩) bot_le)
  simp only [submoduleKoszulLength, Products.Rough.homol, Products.Rough.chains_zero, Products.GradedSubmodules.top_apply, Submodule.pi_top, Submodule.map_top]
  refine congrArg₂ (· - 2 * ·) (same le_rfl le_rfl) (same ?_ ?_) <;> rintro _ ⟨v, rfl⟩
  exacts [⟨_, (k v).symm⟩, ⟨u' v, by rw [← l (Products.Whole.diff _ _ _ _ _), k, r]⟩]

theorem axis_mem (𝔸 : Axes (Y.all.deg H) d) {k l : ℕ} (e : k + 1 = l) (i) : 𝔸.x i ∈ Y.all.deg H (a + l • 𝔸.h - (a + k • 𝔸.h)) := by convert 𝔸.mem i using 2; rw [← e]; module

theorem defect_res_eq (f : Y₀.all.Map Y.all H H) {𝔸 : Axes (Y₀.all.deg H) d} {𝔹 : Axes (Y.all.deg H) d} (h : 𝔹.h = f.deg 𝔸.h) (x : ∀ i, 𝔹.x i = f.alg (𝔸.x i))
    (M : GrMod (Y.all.deg H) (Spaces Fᵐᵒᵖ)) : Ranks.koszulHomologyLength₃ 𝔸 (f.res M) a = Ranks.koszulHomologyLength₃ 𝔹 M (f.deg a) := by
  rw [← Products.Rough.koszulDefect_top_rowModule, ← Products.Rough.koszulDefect_top_rowModule]
  refine defect_congr₃ 𝔸 𝔹 (ψ := fun k => f.deg (a + k • 𝔸.h)) (by simp [h]) (φ := .id F) (φ' := .id F) (fun _ => LinearMap.id) (fun _ => LinearMap.id) (fun _ _ => rfl) (fun _ _ => rfl) fun k l i v e => ?_
  rw [x]; exact congr(((ObjectProperty.ι _ ⋙ Transport.Frame.points _).map $(M.restrict_act _ _ f.alg_mem (axis_mem (a := a) 𝔸 e i))).hom v)

theorem exists_image {f : Y₀.all.Map Y.all H H} (p : f.IsProper) (𝔸 : Axes (Y₀.all.deg H) d) [Same (Y₀.all.axes H) 𝔸] [NeZero d] (am : IsAmple (Y.all.rich H) (f.deg 𝔸.h)) :
    ∃ 𝔹, Same (Y.all.axes H) 𝔹 ∧ 𝔹.h = f.deg 𝔸.h ∧ ∀ i, 𝔹.x i = f.alg (𝔸.x i) := by
  have comm {g x} (m : x ∈ Y₀.all.deg H g) (c : ∀ y, Commute x y) : ∀ y, Commute (p.axes.ring x) y := by
    rw [← of_value m]; exact p.commute (g := g) (x := ⟨Y₀.all.value x, Transport.Frame.value_central c⟩) (value_mem m)
  let 𝔹 := am.axesOf (p.axes.ring <| 𝔸.x ·) (fun i => p.axes.mem _ _ (𝔸.mem i)) fun i => comm (𝔸.mem i) (𝔸.central i)
  refine ⟨𝔹, IsAmple.same (𝔸' := 𝔹) am fun j => Summit.Model.pow_mem_trans p.axes.central ((Y.all.axes H).central j) (p.axes.noZero j) fun i =>
    (Same.left (𝔸 := Y₀.all.axes H) (𝔸' := 𝔸) i).imp fun _ m => ?_, rfl, fun _ => rfl⟩
  have := Ideal.mem_map_of_mem p.axes.ring m
  rwa [Ideal.map_span, ← Set.range_comp, RingHom.map_pow] at this

theorem defect_le_of_change_axes {𝔸 𝔹 : Axes (Y.all.deg H) d} [Same (Y.all.axes H) 𝔹] (e : 𝔹.h = 𝔸.h) (c : IsConvex 𝔸.h.1) {M : GrMod (Y.all.deg H) (Spaces Fᵐᵒᵖ)} (pos : 0 ≤ η)
    (l : ∀ k ≤ (d + 2) * (d + 1 + 2) + (d + 1), Ranks.koszulHomologyLength₃ 𝔸 M (a + k • 𝔸.h) ≤ η) : Ranks.koszulHomologyLength₃ 𝔹 M a ≤ Hodge.flawCostConstant d (d + 1) * η := by
  refine Hodge.koszulDefect_change_axes (𝔸 := 𝔸) (s := 1) (g := 0) (fun w m => (one_mul w).symm ▸ mem_span (𝔸' := 𝔹) (A := Y.all.rich H) (e ▸ c) (by rw [e, sub_self]; exact zero_mem _) m) fun k x j y => ⟨?_, ?_⟩
  · rw [e, add_assoc, ← add_smul]; exact l _ (add_le_add x y)
  rw [add_zero, M.act_one]; exact (isoError_of_isIso _).trans_le pos

abbrev gradedRestrictionFunctor {C : Type*} [Category C] [Preadditive C] (f : Y₀.all.Map Y.all H H) : GrMod (Y.all.deg H) C ⥤ GrMod (Y₀.all.deg H) C := GrMod.restrictF C f.deg f.alg f.alg_mem

def restrictHonestHom (f : Y₀.all.Map Y.all H H) (M : GrMod (Y.all.deg H) (Spaces Fᵐᵒᵖ)) : f.res ((rowModuleFunctor _ _).obj M) ⟶ (rowModuleFunctor _ _).obj (f.res M) := GrMod.homMk (fun _ => 𝟙 _) fun _ _ _ m =>
  (Category.comp_id _).trans ((((rowModuleFunctor _ _).obj M).restrict_act _ _ f.alg_mem m).trans (((ObjectProperty.ι _ ⋙ Transport.Frame.points _).congr_map (M.restrict_act _ _ f.alg_mem m).symm).trans (Category.id_comp _).symm))

end

variable {ι : Type} {𝒰 : Ultrafilter ι}

open Limits in
theorem isRank_res {X₀ : Summit.Model P d} {Y₀ : ι → X₀.Over} {Y : ι → X.Over} {H : ι → (convex P).Convex} {c : ι → _} (f : ∀ i, (Y₀ i).all.Map (Y i).all (H i) (H i)) {h g : ∀ i, Deg (H i)} {a b σ}
    (r : IsRank 𝒰 (L := fun i => ⟨⟨(Y₀ i).all.rich (H i), c i⟩, Transport.Frame.moves _ _, h i, (a : ∀ i, IsAmple ((Y₀ i).all.rich (H i)) (h i)) i, kind _ _ ∅⟩) N σ) (e : ∀ i, (f i).deg (h i) = g i) :
    IsRank 𝒰 (L := fun i => ⟨⟨(Y i).all.rich (H i), c i⟩, Transport.Frame.moves _ _, g i, (b : ∀ i, IsAmple ((Y i).all.rich (H i)) (g i)) i, kind _ _ ∅⟩) N fun M => σ fun i => (f i).res (M i) := by
  let T i := gradedRestrictionFunctor (C := Spaces (c i).R) (f i)
  have _ i : (T i).Additive := ⟨rfl⟩
  have _ i := preservesBinaryBiproducts_of_preservesBiproducts (T i)
  have row i (n : ℕ) : (f i).deg (n • h i) = n • g i := by rw [map_nsmul, e]
  have fit {M} (m : IsFit 𝒰 (L := fun i => ⟨⟨(Y i).all.rich (H i), c i⟩, Transport.Frame.moves _ _, g i, b i, kind _ _ ∅⟩) N M) :
      IsFit 𝒰 (L := fun i => ⟨⟨(Y₀ i).all.rich (H i), c i⟩, Transport.Frame.moves _ _, h i, a i, kind _ _ ∅⟩) N fun i => (T i).obj (M i) :=
    m.imp fun _ l => l.mono fun i l n m => ⟨(congrArg (len <| (M i).obj ·) (row i n)).trans_le (l n m).1, fun _ => False.elim⟩
  refine ⟨fun {S} t u v => r.ext (T := fun i => (S i).map (T i)) (t.mono fun i t => (GrMod.shortExact_iff _).2 fun a => t.map_of_exact (GrMod.eval _ _ ((f i).deg a))) (fit u) (fit v),
    fun {M M'} u v => ?_, fun j u v l => r.near (fun i => (T i).map (j i)) (fit u) (fit v)
      (l.mono fun i => le_of_eq_of_le (Finset.sum_congr rfl fun n _ => congrArg (isoError <| (j i).app ·) (row i n)))⟩
  exact (rank_congr r (fun i => ((T i).mapBiprod (M i) (M' i)).hom) (isFit_of_le (fun _ => rfl) (fit u) (fit v) fun i _ => (Ranks.len_sum (M i) (M' i) _).le)
    (isFit_of_le (fun _ => rfl) (fit u) (fit v) fun _ _ => (Ranks.len_sum ..).le) (.of_forall fun _ _ _ => (isoError_of_isIso _).le)).trans (r.sum (fit u) (fit v))

section
variable {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange X.self} {m : Compare.Mover X} {F : Type} [GaussianFoundations.Laurent.OpField F] {a h : Deg H} {D : Set (P → ℝ)} {B : ℝ}

theorem exists_null (M : GrMod (Y.all.deg H) (ModuleCat.{0} Fᵐᵒᵖ)) [HasLengths M] :
    ∃ u : M ⟶ (rowModuleFunctor _ _).obj (spaces M), ∀ a, QuaternionForms.Rk (u.app a).hom.ker ⊥ = 0 ∧ QuaternionForms.Rk ⊤ (u.app a).hom.range = 0 := by
  open GenericFibreTheory.Rational Transport.Frame in
  have key {N : GrMod (Y.all.deg H) (Spaces Fᵐᵒᵖ)} (u : M.map (toQuot _) ⟶ N.map (isFinite _).ι) (a) (_ : IsIso (u.app a)) : IsIso ((toQuot _).map ((liftToModuleHom u).app a)) :=
    ((toQuot _).map_comp ((toPoints _).app _) ((points _).map (u.app a))).symm ▸ IsIso.comp_isIso' inferInstance ((points _ ⋙ toQuot _).map_isIso (u.app a))
  exact ⟨Transport.Frame.liftToModuleHom (N := spaces M) (𝟙 _), fun a =>
    (Products.Rough.lens_of_iso _ (key (N := spaces M) (𝟙 _) a (IsIso.id _))).imp (QuaternionForms.Rk.real_eq_zero_iff (QuaternionForms.Rk.ne_top _ _)).1 (QuaternionForms.Rk.real_eq_zero_iff (QuaternionForms.Rk.ne_top _ _)).1⟩

theorem exists_unit (M : GrMod (Y.all.deg H) (ModuleCat.{0} Fᵐᵒᵖ)) [HasLengths M] : ∃ u : M ⟶ (rowModuleFunctor _ _).obj (spaces M), ∀ a, QuaternionForms.Rk ⊤ (u.app a).hom.range = 0 :=
  (exists_null M).imp fun _ k a => (k a).2

theorem kills_spaces {M : GrMod (Y.all.deg H) (ModuleCat.{0} Fᵐᵒᵖ)} [HasLengths M] {b x} (z : M.act a b x = 0) : (spaces M).act a b x = 0 :=
  ObjectProperty.hom_ext _ (((GenericFibreTheory.Rational.toQuot _).congr_map z).trans (Functor.map_zero ..))

theorem dense_comp {U V W : ModuleCat.{0} Fᵐᵒᵖ} {f : U ⟶ V} {g : V ⟶ W} (x : QuaternionForms.Rk ⊤ f.hom.range = 0) (y : QuaternionForms.Rk ⊤ g.hom.range = 0) : QuaternionForms.Rk ⊤ (f ≫ g).hom.range = 0 :=
  le_zero_iff.1 ((congrArg (QuaternionForms.Rk ⊤) (LinearMap.range_comp ..)).trans_le ((QuaternionForms.Rk.top_map_le g.hom f.hom.range).trans_eq (by rw [x, y, add_zero])))

theorem defect_moved_of_fix_center (fix : ∀ z ∈ Subring.center X.self.Ring, m.ring z = z) (𝔸 : Axes (X.self.all.deg H) d) (M) : Ranks.koszulHomologyLength₃ 𝔸 ((m.moved (K := F)).obj M) a ≤ Ranks.koszulHomologyLength₃ 𝔸 M a := by
  refine (flaw_spaces_le_flaw_top 𝔸 a).trans_eq ((defect_congr₃ 𝔸 𝔸 (M := m.obj ((rowModuleFunctor _ _).obj M)) (M' := (rowModuleFunctor _ _).obj M) (fun _ => rfl) (fun _ => m.out _) (fun _ => m.into _) (fun _ _ => rfl)
    (fun _ _ => rfl) fun k l i v e => ?_).trans Products.Rough.koszulDefect_top_rowModule)
  have mem := axis_mem (a := a) 𝔸 e i
  rw [← of_value mem, m.act_obj (value_mem mem), fix _ (Transport.Frame.value_central (𝔸.central i))]; rfl

theorem kills_res {X₀ : Summit.Model P d} {Y₀ : X₀.Over} (f : Y₀.all.Map Y.all H H) {M : GrMod (Y.all.deg H) (Spaces Fᵐᵒᵖ)} (p : 0 ≤ h.1) (k : ∀ a b, M.act a b (Y.all.of (f.deg h) 1) = 0) (a b) :
    (f.res M).act a b (Y₀.all.of h 1) = 0 := by
  by_cases e : h + a = b; swap; exact GrMod.act_of_ne _ (of_mem ..) e
  obtain rfl := eq_sub_of_add_eq e
  rw [M.restrict_act _ _ f.alg_mem (of_mem ..), f.alg_of (Y₀.all.one p), map_one]; exact k ..

theorem kills_moved {M} (p : 0 ≤ h.1) (k : ∀ a b, GrMod.act M a b (X.self.all.of h 1) = 0) (a b) : ((m.moved (K := F)).obj M).act a b (X.self.all.of h 1) = 0 := by
  by_cases e : h + a = b; swap; exact GrMod.act_of_ne _ (of_mem ..) e
  obtain rfl := eq_sub_of_add_eq e
  exact kills_spaces (M := m.obj _) (by rw [m.act_obj (X.self.all.one p), map_one, gradedPoints_act_eq_zero (k a b)]; rfl)

theorem alg_fixed {f : Y.all.Map Y.all H H} (e : f.deg = .id _) (fix : ∀ z ∈ Subring.center Y.Ring, f.ring z = z) (𝔸 : Axes (Y.all.deg H) d) (i) : f.alg (𝔸.x i) = 𝔸.x i := by
  rw [← of_value (𝔸.mem i), f.alg_of (value_mem (𝔸.mem i)), fix _ (Transport.Frame.value_central (𝔸.central i)), e]; rfl

open Diagonal.SheafComparison Summit.Near.Second in
theorem eq_top_of_forall_toTensorProduct_mem (φ : F →+* F) {V : Type} [AddCommGroup V] [Module Fᵐᵒᵖ V] {U : Submodule Fᵐᵒᵖ (WildTensorProduct V (carrier φ).φ)} (k : ∀ v, toTensorProduct φ V v ∈ U) : U = ⊤ := by
  refine Submodule.ker_mkQ U ▸ LinearMap.ker_eq_top.2 (WildTensorProduct.ext fun v c => (Submodule.Quotient.mk_eq_zero U).2 ?_)
  exact Set.mem_of_eq_of_mem (.trans (by simp) (map_smul (WildTensorProduct.tm _ v) ..)) (U.smul_mem (MulOpposite.op (c : F)) (k v))

theorem exists_moved {M M'} (p : M' ⟶ (rowModuleFunctor _ _).obj M) (onto : ∀ a, QuaternionForms.Rk ⊤ (p.app a).hom.range = 0) :
    ∃ q : m.obj M' ⟶ (rowModuleFunctor _ _).obj ((m.moved (K := F) (H := H)).obj M), ∀ a, QuaternionForms.Rk ⊤ (q.app a).hom.range = 0 := by
  have key {N : Compare.GradedRightModule F X H} [HasLengths N] (p : M' ⟶ N) (onto : ∀ a, QuaternionForms.Rk ⊤ (p.app a).hom.range = 0) T (e : spaces (m.obj N) = T) :
      ∃ q : m.obj M' ⟶ (rowModuleFunctor _ _).obj T, ∀ a, QuaternionForms.Rk ⊤ (q.app a).hom.range = 0 := e ▸ (exists_unit (m.obj N)).elim fun u dense =>
    ⟨m.map p ≫ u, fun a => dense_comp (f := (m.map p).app a) ((m.rk_eq (U := ⊤) (W := (p.app a).hom.range) (fun _ => .rfl) fun _ => .rfl).trans (onto a)) (dense a)⟩
  exact key p onto _ rfl

theorem IsFree.moved {M} (f : IsFree (𝕋 := 𝕋) N η D h B M) (sound : m.IsSound) (fix : ∀ z ∈ Subring.center X.self.Ring, m.ring z = z) (pos : ∀ z ∈ D, 0 ≤ z) :
    IsFree N η D h B (m.moved.obj M) := by
  obtain ⟨⟨Γ, M', ι, p, free, of, bdd, onto⟩, ⟨𝔸, s, e, reg⟩, kills⟩ := f
  obtain ⟨j, of⟩ := m.of_rows of
  obtain ⟨u, dense⟩ := exists_moved (m := m) p onto
  exact ⟨⟨sound.bed Γ, _, j, u, fun _ _ g c => (sound ⟨Γ.smul, Γ.const⟩).2 (free g c), of, fun x i => (m.rows_dim _).trans_le (bdd x i), dense⟩,
    ⟨𝔸, s, e, fun n i => (defect_moved_of_fix_center fix ..).trans (reg n i)⟩, fun g i => kills_moved (pos _ i) (kills i)⟩

open Diagonal.SheafComparison Summit.Near.Second in
theorem shape_moved {M p} (s : Shape h K η M p) (fix : ∀ z ∈ Subring.center X.self.Ring, m.ring z = z) (pos : 0 ≤ h.1) : Shape h K η ((m.moved (K := F)).obj M) p := by
  let f : X.self.all.Map X.self.all H H := ⟨.id _, m.ring, m.mem⟩
  have same i : f.alg ((X.self.all.axes H).x i) = (X.self.all.axes H).x i := alg_fixed (f := f) rfl fix _ i
  have key := (s.res pos (ρ := m.ring) (mem := m.mem) ⟨f.alg_mem, rfl, fun i => (same i).symm ▸ (X.self.all.axes H).central i,
    (congrArg (fun x => (X.self.all.axes H).NoZero (.range x)) (funext same)).mpr Same.refl.1⟩).change (carrier m.values) (mlen_carrier_eq_one _)
  let T := ((rowModuleFunctor _ _).obj (f.res M)).map (WildTensorProduct.functor (carrier (m.values (K := F))).φ)
  have len a := (WildTensorProduct.length_wildTensorProduct (E := ((rowModuleFunctor _ _).obj M).obj a) (carrier (m.values (K := F)))).trans ((congrArg (· * _) (mlen_carrier_eq_one _)).trans (one_mul _))
  have : HasLengths T := fun a => ⟨(len a).trans_ne (QuaternionForms.Rk.ne_top _ _)⟩
  let j a : (m.obj ((rowModuleFunctor _ _).obj M)).obj a →ₗ[Fᵐᵒᵖ] T.obj a := ⟨(toTensorProduct m.values (((rowModuleFunctor _ _).obj M).obj a)).toAddHom, fun c v =>
    ((toTensorProduct m.values (((rowModuleFunctor _ _).obj M).obj a)).map_smulₛₗ _ v).trans (congrArg (MulOpposite.op · • _) (smul_inv_smul m.γ c.unop))⟩
  refine (key.close (close_of_hom (h := h) (k := K) (N := T) (GrMod.homMk (ModuleCat.ofHom <| j ·) fun a b x i => ?_) le_rfl fun n _ =>
    ⟨((congrArg ENNReal.toReal (m.rk_top.trans (len _).symm)).trans (add_zero _).symm).le, (QuaternionForms.Rk.real_eq_zero (le_top.trans_eq (Eq.symm (eq_top_of_forall_toTensorProduct_mem (U := (j (n • h)).range) m.values fun v => ⟨v, rfl⟩)))).le⟩)).mono le_rfl (by simp)
  rw [← of_value i, m.act_obj (value_mem i)]
  exact ModuleCat.hom_ext (LinearMap.ext fun v => .trans congr(j b (((ObjectProperty.ι _ ⋙ Transport.Frame.points _).map $(f.res_act M (value_mem i))).hom v)).symm (WildTensorProduct.map_wildTmul ..).symm)

open GaussianFoundations QuaternionForms Grand.Variety
open GaussianFoundations.Laurent hiding reach

variable {C : Whole.Charts X} {ρ : P → P}

structure IsTurn (e : Summit.Model.Shift C.model.self X.self ρ) : Prop where
  label : ∃ φ : X.F →ₒ X.F, ∀ᶠ k in atTop, ∀ s, e.ring s k = UltraPower.map late φ (s k)
  const (a : ℕ → UltraPower X.k late) : e.ring (C.model.self.const a) = X.self.const a
  smul (γ : 𝔖) (s) : e.ring (γ • s) = γ • e.ring s

variable (𝕋 C) in
abbrev slowCopier : EvenSiteBaseChange C.model.self := ⟨{ 𝕋.base with }, 𝕋.change, 𝕋.embed, 𝕋.T, 𝕋.T_ev, 𝕋.lies⟩

variable {e : Summit.Model.Shift C.model.self X.self ρ} (same : SameDegrees H H ρ)

theorem ample_turn (am : IsAmple (C.model.self.all.rich H) a) : IsAmple (X.self.all.rich H) (e.deg same a) :=
  let ⟨x, p, c⟩ := am; let ⟨y, q, k⟩ := same.ample
  ⟨x * y, mul_pos p q, (congrArg IsConvex (funext fun z => by change _ = a.1 (ρ z) - x * y * H.1 z; change a.1 (ρ z) - x * H.1 (ρ z) + x * (H.1 (ρ z) - y * H.1 z) = _; ring)).mp
    (Divisors.add_mem (e.isPull.convex c) (Divisors.smul_mem p.le k))⟩

set_option maxHeartbeats 800000 in
theorem Bed.exists_res {Γ : Bed H 𝕋} {M' ι} (free : Γ.IsFree) (of : Γ.R.IsRowMatrixModel M' ι) (turn : IsTurn e) (top : ∃ x ≥ (1 : ℝ), H.1 ∘ ρ ≤ x • H.1) :
    ∃ (Γ' : Bed H (slowCopier 𝕋 C)) (ι' : _), Γ'.IsFree ∧ Γ'.R.IsRowMatrixModel ((e.map same.mem).res M') ι' ∧ ∀ a, Γ'.R.dim a ≤ Γ.R.dim (e.deg same a) := by
  obtain ⟨φ, label⟩ := turn.label
  let Φ := UltraPower.map late (UltraPower.map late φ)
  have fn s : X.self.fn (e.ring s) = Φ (C.model.self.fn s) := .trans (UltraPower.mk_congr late (Eventually.filter_mono Nat.hyperfilter_le_atTop (label.mono fun _ k => k s))) (UltraPower.map_mk ..).symm
  let f : Pull X.self C.model.self H := ⟨e.deg same, e.ring, e.mem, fun g => ample_of (ample_turn (e := e) same g)⟩
  have hall {a v ω} (g : ample H a) (c : IsConvex v.1) (p : 0 ≤ ω) : Hall (f.rows Γ.R Γ.good) a v ω := by
    refine f.hall Γ.R Γ.good ((free (v := e.deg same v) (f.up g) (e.isPull.convex c)).weaken p) g c rfl (top.imp fun x => ?_) fun _ _ s Λ z => ?_
    · refine fun ⟨one, l⟩ => ⟨one_pos.trans_le one, fun ε p _ s ⟨τ, m, big, y, small, k⟩ => ?_⟩
      have le := le_mul_of_one_le_left p.le one
      refine ⟨e.ring τ, X.self.sec_le (by rw [mul_comm, mul_smul]; exact smul_le_smul_of_nonneg_left l p.le) (e.mem m), by rw [fn, norm_map]; linarith only [big, le],
        Φ y, (norm_map Φ y).trans_le (small.trans le), fun i => (k i).elim fun u ⟨w, k⟩ => ⟨φ u, Φ w, ?_⟩⟩
      rw [← map_mul, ← k, map_sub, map_mul, ← fn, ← fn]
      exact congrArg (_ * · - _) (.symm ((UltraPower.map_mk ..).trans (congrArg _ (funext fun _ => UltraPower.map_mk ..))))
    refine (Blur.Dense.le_excess_image Φ ((UltraPower.mk_surjective _).forall.2 fun a => ?_) (finite_range _) z).trans_eq (by rw [← range_comp]; simp only [f, fn]; rfl)
    exact (congrArg Φ (C.model.self.fn_const a).symm).trans ((fn _).symm.trans ((congrArg _ (turn.const a)).trans (X.self.fn_const a)))
  have one {a} (g : ample H a) : (f.rows Γ.R Γ.good).act a a 1 = Γ.R.act _ _ 1 := (f.act _ _ g g 1).trans (congrArg _ (map_one _))
  refine ⟨⟨f.rows Γ.R Γ.good, fun γ m => f.smul _ _ ((congrArg _ (turn.smul ..)).trans (Γ.smul γ (f.mem m))), fun _ _ => f.const _ _ ((congrArg _ (turn.const _)).trans (Γ.const ..)), hall_near hall, id⟩,
    (ι <| f.row ·), fun _ _ g c => hall g c le_rfl,
    ⟨fun g => one g ▸ of.shows (Γ.good (f.up g)), fun p q m v => ?_⟩, fun _ => f.dim_le Γ.R Γ.good⟩
  rw [(e.map same.mem).res_act M' m]
  exact (congrArg (Matrix.mulVec · _) (f.act Γ.R Γ.good p q _)).trans (of.comm (Γ.good (f.up p)) (Γ.good (f.up q)) (f.mem m) v)

theorem HasFreeCover.res {M} (bed : HasFreeCover (𝕋 := 𝕋) N (e.deg same h) B M) (turn : IsTurn e) (top : ∃ x ≥ (1 : ℝ), H.1 ∘ ρ ≤ x • H.1) :
    HasFreeCover (𝕋 := slowCopier 𝕋 C) N h B ((e.map same.mem).res M) := by
  obtain ⟨Γ, M', ι, p, free, of, bdd, onto⟩ := bed
  obtain ⟨Γ', ι', x, y, z⟩ := Γ.exists_res same free of turn top
  exact ⟨Γ', _, ι', (gradedRestrictionFunctor (e.map same.mem)).map p ≫ restrictHonestHom _ M, x, y, fun x m => (z _).trans (bdd x m), fun _ => onto _⟩

theorem IsFree.res [NeZero d] {M D₀} (f : IsFree (𝕋 := 𝕋) N η D (e.deg same h) B M) (turn : IsTurn e) (top : ∃ x ≥ (1 : ℝ), H.1 ∘ ρ ≤ x • H.1) (am : IsAmple (C.model.self.all.rich H) h)
    (maps : ∀ z ∈ D₀, 0 ≤ z ∧ z ∘ ρ ∈ D) (pos : 0 ≤ η) (le : K + ((d + 2) * (d + 1 + 2) + (d + 1)) ≤ N) :
    IsFree (𝕋 := slowCopier 𝕋 C) K ((Hodge.flawCostConstant d (d + 1) + 1) * η) D₀ h B ((e.map same.mem).res M) := by
  obtain ⟨𝔸, -, eq, reg⟩ := f.flaw
  obtain ⟨𝔹, _, x, y⟩ := exists_image (e.proper same.mem) am.axes (ample_turn (e := e) same am)
  refine ⟨(f.mono (le_self_add.trans le)).bed.res same turn top, ⟨am.axes, inferInstance, rfl, fun n m => (defect_res_eq _ x y M).trans_le
    ((defect_le_of_change_axes (x.trans eq.symm) (eq ▸ (ample_turn (e := e) same am).nef) pos fun k l => ?_).trans (by linarith only [pos]))⟩, fun g m => kills_res _ (maps _ m).1 (f.kills (g := e.deg same g) (maps _ m).2)⟩
  exact le_of_eq_of_le (congrArg _ (by rw [eq, add_smul]; rfl)) (reg (n + k) ⟨le_add_right m.1, (add_le_add m.2 l).trans le⟩)

theorem shape_res {M : GrMod (X.self.all.deg H) (Spaces Fᵐᵒᵖ)} {p} (s : Shape (e.deg same h) K η M p) (pos : 0 ≤ h.1) : Shape h K η ((e.map same.mem).res M) (p <| e.deg same ·) := by
  have key {M M' : GrMod (X.self.all.deg H) (Spaces Fᵐᵒᵖ)} {η} (c : Close (e.deg same h) K η M M') : Close h K η ((e.map same.mem).res M) ((e.map same.mem).res M') := by
    induction c with
    | hom f z l => exact .hom ((gradedRestrictionFunctor (e.map same.mem)).map f) z l
    | symm _ x => exact x.symm
    | trans _ _ x y => exact x.trans y
  obtain ⟨Q, t, rfl, c, r⟩ := s
  refine ⟨(e.cx same).obj Q, t.congr' (eventually_mem_nhdsWithin.mono fun θ (z : 0 < θ) => ?_), e.chi_directImage same Q, add_zero η ▸ (key c).trans (.iso (e.nonempty_coh_cx_iso_res same Q 0).some.symm le_rfl),
    fun n m => le_of_eq_of_le ?_ (r n m)⟩
  · exact .symm ((e.defect_directImage same Q h (g := θ • h) (C.model.self.all.one (smul_nonneg z.le pos))).trans (by rw [map_one]; rfl))
  have eq j : len ((Language.Thick.coh j ((e.cx same).obj Q)).obj (n • h)) = len ((Language.Thick.coh j Q).obj (n • e.deg same h)) := len_congr ((GrMod.eval _ _ _).mapIso (e.nonempty_coh_cx_iso_res same Q j).some)
  simp only [Transport.Frame.irreg, ← (hasSum_row ..).tsum_eq, eq]

end

variable {H : ι → (convex P).Convex} {𝕋 : ι → EvenSiteBaseChange X.self} {h : ∀ i, Deg (H i)} {D : ι → Set (P → ℝ)} {t : ∀ i, Test (H i)} {c : ℝ}

theorem Governs.moved {am σ τ} (g : Governs (𝕋 := 𝕋) (h := h) N 𝒰 am D t c σ τ) {m : Compare.Mover X} (sound : m.IsSound) (fix : ∀ z ∈ Subring.center X.self.Ring, m.ring z = z)
    (pos : ∀ᶠ i in 𝒰, 0 ≤ (h i).1 ∧ ∀ z ∈ D i, 0 ≤ z) : Governs (𝕋 := 𝕋) N 𝒰 am D t c (fun M => σ (m.moved.obj <| M ·)) fun M => τ (m.moved.obj <| M ·) :=
  ⟨m.isRank g.1 fun _ => rfl, m.isRank g.2 fun _ => rfl, fun _ _ _ p f => g.cancel p ((f.and pos).mono fun _ k => k.1.moved sound fix k.2.2),
    fun _ _ _ p f => ((g.shape p ((f.and pos).mono fun _ k => k.1.moved sound fix k.2.2)).and pos).mono fun _ k _ s => k.1 (shape_moved s fix k.2.1)⟩

set_option maxHeartbeats 800000 in
theorem Governs.res [NeZero d] {C : Whole.Charts X} {ρ am σ τ} (g : Governs (𝕋 := fun i => slowCopier (𝕋 i) C) (h := h) N 𝒰 am D t c σ τ) {e : Summit.Model.Shift C.model.self X.self ρ} (turn : IsTurn e)
    (same : ∀ i, SameDegrees (H i) (H i) ρ) {D' : ι → Set (P → ℝ)} (good : ∀ᶠ i in 𝒰, 0 ≤ (h i).1 ∧ (∃ x ≥ (1 : ℝ), (H i).1 ∘ ρ ≤ x • (H i).1) ∧ ∀ z ∈ D i, 0 ≤ z ∧ z ∘ ρ ∈ D' i)
    (l₁ : N + ((d + 2) * (d + 1 + 2) + (d + 1)) ≤ K) (l₂ : N * (Hodge.flawCostConstant d (d + 1) + 1) ≤ K) :
    Governs (𝕋 := 𝕋) K 𝒰 (fun i => ample_turn (e := e) (same i) (am i)) D' (ExactTestTheory.moved ρ <| t ·) (c * (Hodge.flawCostConstant d (d + 1) + 1))
      (fun M => σ fun i => (e.map (same i).mem).res (M i)) fun M => τ fun i => (e.map (same i).mem).res (M i) := by
  have le := le_self_add.trans l₁
  have one : (1 : ℝ) ≤ Hodge.flawCostConstant d (d + 1) + 1 := by simp
  have up {σ} (r : IsRank 𝒰 (L := fun i => stage (slowCopier (𝕋 i) C) (am i) (kind _ (H i) ∅)) N σ) := isRank_mul (c := 1) (isRank_res (Y₀ := fun _ => C.model.self) (Y := fun _ => X.self)
    (c := fun i => ⟨(𝕋 i).base.Cᵐᵒᵖ⟩) (a := am) (b := fun i => ample_turn (e := e) (same i) (am i)) (σ := σ) (fun i => e.map (same i).mem) r fun _ => rfl) zero_le_one le (by simpa)
  simp only [one_mul] at up
  have free {M : Ground H 𝕋} {B η} (p : 0 < η) (f : ∀ᶠ i in 𝒰, IsFree K η (D' i) (e.deg (same i) (h i)) B (M i)) :=
    (f.and good).mono fun i k => k.1.res (same i) turn k.2.2.1 (am i) k.2.2.2 p.le l₁
  refine ⟨up g.1, up g.2,
    fun M B η p f => (g.cancel (by positivity) (free p f)).trans ((mul_assoc ..).ge.trans (mul_le_mul_of_nonneg_right (mod_cast l₂) p.le)), fun M B η p f => ?_⟩
  filter_upwards [g.shape (by positivity) (free p f), good] with i l k q s
  rw [mul_assoc, ExactTestTheory.moved, e.relabel_eq (same i)]
  exact l ((shape_res (same i) s k.1).mono le (le_mul_of_one_le_left p.le one))

end FormsAsCovers.Summit.Robustness.Values
