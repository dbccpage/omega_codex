import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.Relations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.ComplexRows

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Matrix
open Summit.Near (EvenSiteBaseChange)
open Weak (Degrees Rows ample)
open Products.Rough (ex dm Finite' ex_map ex_eq ex_of_le ex_mono dim_submodule_mono dim_map_eq_sub_dim_inf_ker ex_triangle ex_nonneg ex_map_le ex_comap_le)
open CategoryTheory Finset Submodule Tests.Filtration
open RamanujanBound (GrMod Axes)
open Products.Rough (HasLengths submoduleKoszulLength chains chains_zero ex_pi length_map_of_injective)

variable {P K L : Type} [Divisors P] [OpField K] [OpField L] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {a b c e h : Deg H}

local notation "𝐡" => Tests.Space.polar H

section
variable {V W : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W]

def slack (Z : Submodule Kᵐᵒᵖ (V × W)) (T : Submodule Kᵐᵒᵖ W) : ℝ := ex T (fwd Z ⊤) + dm (fwd Z ⊥) + (ex ⊤ (bwd Z ⊤) + dm (bwd Z ⊥))

theorem rank_rel [Finite' K V] [Finite' K W] {Z : Submodule Kᵐᵒᵖ (V × W)} {T} (D : V →ₗ[Kᵐᵒᵖ] V) (E : W →ₗ[Kᵐᵒᵖ] W) (s : ∀ {v w}, (v, w) ∈ Z → (D v, E w) ∈ Z)
    (t : E.range ≤ .map E T) : |dm D.range - dm E.range| ≤ slack Z T := by
  have h₁ : ex ((fwd Z ⊤).map E) (fwd Z ⊥) ≤ dm D.range := le_trans (ex_mono (by rintro _ ⟨w, m, rfl⟩; exact (mem_fwd.1 m).elim fun v h => mem_fwd.2 ⟨_, ⟨v, rfl⟩, s h.2⟩) le_rfl) ex_fwd_le
  have h₂ : ex ((bwd Z ⊤).map D) (bwd Z ⊥) ≤ dm E.range := le_trans (ex_mono (by rintro _ ⟨w, m, rfl⟩; exact (mem_relationPreimage_iff.1 m).elim fun v h => mem_relationPreimage_iff.2 ⟨_, ⟨v, rfl⟩, s h.2⟩) le_rfl) excess_relationPreimage_le
  have h₃ := ex_map_le D ⊤ (bwd Z ⊤)
  rw [Submodule.map_top] at h₃
  rw [abs_sub_le_iff, slack]
  exact ⟨by linarith only [h₂, h₃, ex_triangle D.range ((bwd Z ⊤).map D) ⊥, ex_triangle ((bwd Z ⊤).map D) (bwd Z ⊥) ⊥, ex_nonneg T (fwd Z ⊤), ex_nonneg (fwd Z ⊥) ⊥],
    by linarith only [h₁, dim_submodule_mono t, ex_map_le E T (fwd Z ⊤), ex_triangle (T.map E) ((fwd Z ⊤).map E) ⊥, ex_triangle ((fwd Z ⊤).map E) (fwd Z ⊥) ⊥, ex_nonneg ⊤ (bwd Z ⊤), ex_nonneg (bwd Z ⊥) ⊥]⟩

theorem rank_pi {ι : Type} [Fintype ι] {V W : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module Kᵐᵒᵖ (V i)] [∀ i, AddCommGroup (W i)] [∀ i, Module Kᵐᵒᵖ (W i)] [∀ i, Finite' K (V i)]
    [∀ i, Finite' K (W i)] (Z : ∀ i, Submodule Kᵐᵒᵖ (V i × W i)) (T : ∀ i, Submodule Kᵐᵒᵖ (W i)) (D : Module.End Kᵐᵒᵖ (∀ i, V i)) (E : Module.End Kᵐᵒᵖ (∀ i, W i))
    (s : ∀ {v w}, (∀ i, (v i, w i) ∈ Z i) → ∀ i, (D v i, E w i) ∈ Z i) (t : E.range ≤ .map E (.pi .univ T)) : |dm D.range - dm E.range| ≤ ∑ i, slack (Z i) (T i) := by
  let Z' : Submodule Kᵐᵒᵖ ((∀ i, V i) × ∀ i, W i) := ⨅ i, (Z i).comap (.prodMap (.proj i) (.proj i))
  have mem {v w} : (v, w) ∈ Z' ↔ ∀ i, (v i, w i) ∈ Z i := mem_iInf _
  have f S : fwd Z' (.pi .univ S) = .pi .univ fun i => fwd (Z i) (S i) := by
    ext; simp only [mem_fwd, mem, Submodule.mem_pi, Set.mem_univ, true_imp_iff]; simp only [Classical.skolem, forall_and]
  have b S : bwd Z' (.pi .univ S) = .pi .univ fun i => bwd (Z i) (S i) := by
    ext; simp only [mem_relationPreimage_iff, mem, Submodule.mem_pi, Set.mem_univ, true_imp_iff]; simp only [Classical.skolem, forall_and]
  refine (rank_rel (Z := Z') D E (fun h => mem.2 (s (mem.1 h))) t).trans_eq ?_
  simp only [slack, sum_add_distrib, dm, ← ex_pi, ← f, ← b]
  simp only [pi_top, pi_univ_bot]

end

variable {A : Type} [Ring A] {F : Tests.Filtration (convex P) d A} {n : Deg H → ℕ} {η : ℝ}

section
variable {sec : (P → ℝ) → AddSubgroup A} (R : Rows K (ample H) n sec) (x : Fin (d + 1) → A)

def diff (e a : Deg H) : Module.End Kᵐᵒᵖ (∀ T : Finset (Fin (d + 1)), Fin (n (a + #T • e)) → K) :=
  .pi fun U => ∑ i ∈ U, RamanujanBound.Koszul.sign i U • Mx.lin (R.act _ (a + #U • e) (x i)) ∘ₗ .proj (φ := fun T : Finset (Fin (d + 1)) => Fin (n (a + #T • e)) → K) (U.erase i)

theorem diff_apply (v U) : diff R x e a v U = ∑ i ∈ U, RamanujanBound.Koszul.sign i U • R.act _ (a + #U • e) (x i) *ᵥ v (U.erase i) := LinearMap.sum_apply ..

def fault (e a : Deg H) : ℝ := ∑ T : Finset (Fin (d + 1)), R.dim (a + #T • e) - 2 * dm (diff R x e a).range

variable {R x} in
theorem fault_eq {B : Type} [Ring B] {sec' : (P → ℝ) → AddSubgroup B} {Q : Rows L (ample H) n sec'} {y} (φ : K →+* L) (one : ∀ a, Q.act a a 1 = (R.act a a 1).map φ)
    (eq : ∀ i a, Q.act a (a + e) (y i) = (R.act a (a + e) (x i)).map φ) : fault Q y e a = fault R x e a := by
  let c (K : Type) [OpField K] := LinearEquiv.piCurry Kᵐᵒᵖ fun (T : Finset (Fin (d + 1))) (_ : Fin (n (a + #T • e))) => K
  have conj {K : Type} [OpField K] (D : Module.End Kᵐᵒᵖ _) : dm (.map ((c K).symm.toLinearMap ∘ₗ D ∘ₗ (c K).toLinearMap) ⊤) = dm D.range := by
    rw [Submodule.map_comp, length_map_of_injective (c K).symm.injective, Submodule.map_top, LinearEquiv.range_comp]
  have top : grow φ (⊤ : Submodule Kᵐᵒᵖ ((Σ T : Finset (Fin (d + 1)), Fin (n (a + #T • e))) → K)) = ⊤ := by
    have e (K : Type) [OpField K] : Mx.img (1 : Matrix _ (Σ T : Finset (Fin (d + 1)), Fin (n (a + #T • e))) K) = ⊤ := top_unique fun v _ => ⟨v, one_mulVec v⟩
    rw [← e, grow_img, Matrix.map_one _ φ.map_zero φ.map_one, e]
  rw [fault, fault, ← conj, ← conj, ← dim_grow_of_fg φ (Module.Finite.fg_top.map _), grow_map (f' := (c L).symm.toLinearMap ∘ₗ diff Q y e a ∘ₗ (c L).toLinearMap), top]
  · simp only [Rows.dim, one, Weak.Action.rk_map]
  refine fun v => funext fun ⟨U, k⟩ => congrFun (?_ : push φ (diff R x e a (c K v) U) = diff Q y e a (c L (push φ v)) U) k
  rw [diff_apply, diff_apply, map_sum]
  refine sum_congr rfl fun i m => ?_
  have cast {b b'} (h : b + e = b') : Q.act b b' (y i) = (R.act b b' (x i)).map φ := h ▸ eq i b
  rw [map_zsmul, push_mulVec, cast (by rw [← card_erase_add_one m]; module)]; rfl

end

variable [F.IsWhole] (R : Rows K (ample H) n F.sec)

theorem fault_rel {M : GrMod (F.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (𝔸 : Axes (F.deg H) d) (g : ample H a) (c : IsConvex 𝔸.h.1) [∀ k : ℕ, Finite' K (M.obj (a + k • 𝔸.h))]
    (Z : ∀ a, Submodule Kᵐᵒᵖ (M.obj a × (Fin (n a) → K)))
    (mem : ∀ {a b : Deg H} {s v w}, ample H a → ample H b → s ∈ F.sec ↑(b - a) → (v, w) ∈ Z a → (M.act a b (F.of (b - a) s) v, R.act a b s *ᵥ w) ∈ Z b)
    (l : ∀ k ≤ d + 1, slack (Z (a + k • 𝔸.h)) (Mx.img (R.act (a + k • 𝔸.h) _ 1)) ≤ η) :
    |submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : Products.GradedSubmodules M) a - fault R (F.value <| 𝔸.x ·) 𝔸.h a| ≤ 3 * 2 ^ (d + 1) * η := by
  have step {U : Finset (Fin (d + 1))} {i} (m : i ∈ U) : 𝔸.x i ∈ F.deg H (a + #U • 𝔸.h - (a + #(U.erase i) • 𝔸.h)) := by
    convert 𝔸.mem i using 2; rw [← card_erase_add_one m]; module
  have total := sum_le_card_nsmul univ _ _ fun (T : Finset (Fin (d + 1))) _ => l #T (by simpa using T.card_le_univ)
  have h₁ := rank_pi (fun T : Finset (Fin (d + 1)) => Z (a + #T • 𝔸.h)) (fun T => Mx.img (R.act (a + #T • 𝔸.h) _ 1)) (Products.Whole.diff M 𝔸.cen 𝔸.h a) (diff R (F.value <| 𝔸.x ·) 𝔸.h a)
    (fun {v w} h U => by
      rw [Products.Whole.diff_apply, diff_apply, prod_mk_sum]
      refine sum_mem fun i m => zsmul_mem (x := (_, _)) ?_ _
      have := mem (ample_ray g c _) (ample_ray g c _) (value_mem (step m)) (h (U.erase i))
      rwa [of_value (step m)] at this) <| by
    rintro _ ⟨v, rfl⟩
    refine ⟨fun T => R.act _ _ 1 *ᵥ v T, fun T _ => ⟨v T, rfl⟩, funext fun U => ?_⟩
    rw [diff_apply, diff_apply]; exact sum_congr rfl fun i m => by rw [mulVec_mulVec, R.mul_one (value_mem (step m))]
  have h₂ := (abs_sum_le_sum_abs ..).trans <| sum_le_sum (s := univ) fun (T : Finset (Fin (d + 1))) _ =>
    rank_rel (Z := Z (a + #T • 𝔸.h)) (T := Mx.img (R.act (a + #T • 𝔸.h) _ 1)) .id (Mx.lin (R.act (a + #T • 𝔸.h) (a + #T • 𝔸.h) 1))
      (fun h => by simpa [of_one] using mem (ample_ray g c _) (ample_ray g c _) (R.one _) h) (by rw [← Mx.img_mul, R.mul_one (R.one _)]; rfl)
  simp only [sum_sub_distrib, LinearMap.range_id, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h₂ total
  have e : submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : Products.GradedSubmodules M) a = ∑ T : Finset (Fin (d + 1)), dm (⊤ : Submodule Kᵐᵒᵖ (M.obj (a + #T • 𝔸.h))) - 2 * dm (Products.Whole.diff M 𝔸.cen 𝔸.h a).range := by
    simp only [submoduleKoszulLength, Products.Rough.homol, chains_zero, dm, ← ex_pi, Products.GradedSubmodules.top_apply, pi_top, pi_univ_bot, Submodule.map_top]
  rw [e, fault, abs_le]
  change |_ - ∑ T : Finset (Fin (d + 1)), R.dim (a + #T • 𝔸.h)| ≤ _ at h₂
  constructor <;> linarith only [abs_le.1 h₁, abs_le.1 h₂, total]

def families (a : Deg H) : Submodule Kᵐᵒᵖ (∀ b : Deg H, F.sec ↑(b - a) → Fin (n b) → K) where
  carrier := {f | (∀ b s t, f b (s + t) = f b s + f b t) ∧ ∀ (b c : Deg H) s t (m : t ∈ F.sec ↑(c - b)), ample H b → R.act b c t *ᵥ f b s = f c ⟨t * s, F.mul_mem_sub s.2 m⟩}
  zero_mem' := by simp
  add_mem' p q := ⟨fun _ _ _ => by simp only [Pi.add_apply, p.1, q.1]; abel, fun _ _ _ _ m g => by simp only [Pi.add_apply, mulVec_add, p.2 _ _ _ _ m g, q.2 _ _ _ _ m g]⟩
  smul_mem' x _ p := ⟨fun _ _ _ => by simp only [Pi.smul_apply, p.1, smul_add], fun b c s t m g => by simp only [Pi.smul_apply, ← p.2 b c s t m g]; exact (Mx.lin (R.act b c t)).map_smul x _⟩

@[irreducible] def coinduce {a b : Deg H} {x} (m : x ∈ F.sec ↑(b - a)) : families R a →ₗ[Kᵐᵒᵖ] families R b where
  toFun f := ⟨fun c t => f.1 c ⟨t * x, F.mul_mem_sub m t.2⟩, fun c s t => .trans (congrArg _ (Subtype.ext (add_mul ..))) (f.2.1 c ⟨_, _⟩ ⟨_, _⟩),
    fun _ _ _ _ m g => (f.2.2 _ _ _ _ m g).trans (congrArg _ (Subtype.ext (mul_assoc ..).symm))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [F.IsWhole] in
@[simp] theorem coinduce_apply {x} (m : x ∈ F.sec ↑(b - a)) (f t) : (coinduce R m f).1 c t = f.1 c ⟨t * x, F.mul_mem_sub m t.2⟩ := by unfold coinduce; rfl

omit [F.IsWhole] in
theorem ext_families {u v : ModuleCat.of Kᵐᵒᵖ (families R a) ⟶ .of _ (families R b)} (e : ∀ (f : families R a) c t, (u.hom f).1 c t = (v.hom f).1 c t) : u = v :=
  ModuleCat.hom_ext (LinearMap.ext fun f => Subtype.ext (funext₂ (e f)))

abbrev coinduced : GrMod (F.deg H) (ModuleCat.{0} Kᵐᵒᵖ) := .mk' (fun a => .of _ (families R a)) (fun _ _ _ m => ModuleCat.ofHom (coinduce R (value_mem m)))
  (fun _ _ _ _ p q => ext_families R fun f c t => by
    refine (coinduce_apply ..).trans (.trans ?_ (congrArg₂ (· + ·) (coinduce_apply R (value_mem p) f t) (coinduce_apply R (value_mem q) f t)).symm)
    exact .trans (congrArg _ (Subtype.ext (by simp [mul_add]))) (f.2.1 ..))
  (fun _ _ => ext_families R fun f c t => (coinduce_apply ..).trans (congrArg _ (Subtype.ext (by simp))))
  fun _ _ _ _ _ _ _ _ => ext_families R fun f c t => (coinduce_apply ..).trans (.trans (congrArg _ (Subtype.ext (by simp [mul_assoc]))) ((coinduce_apply ..).trans (coinduce_apply ..)).symm)

theorem dd {M : GrMod (F.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (𝔸 : Axes (F.deg H) d) (v) : Products.Whole.diff M 𝔸.cen 𝔸.h a (Products.Whole.diff M 𝔸.cen 𝔸.h a v) = 0 := funext fun T => Products.Whole.of_injective <| by
  have := congrFun (Products.Whole.d_of (z := 𝔸.cen) (M := M) 𝔸.mem (Products.Whole.diff M 𝔸.cen 𝔸.h a v)) T
  rw [← Products.Whole.d_of (z := 𝔸.cen) 𝔸.mem, RamanujanBound.Koszul.d_d] at this; simpa only [Pi.zero_apply, map_zero] using this.symm

set_option backward.isDefEq.respectTransparency true in
open Products.Rough Robustness.Hodge in
theorem flaw_eq_sum_homol {M : GrMod (F.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (𝔸 : Axes (F.deg H) d) [∀ k : ℕ, Finite' K (M.obj (a + k • 𝔸.h))] :
    .ofReal (submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : Products.GradedSubmodules M) a) = ∑ p ∈ range (d + 2), Robustness.Hodge.homol 𝔸 M p (a + p • 𝔸.h) := by
  have top : chains (k := d + 1) 𝔸.h (⊤ : Products.GradedSubmodules M) 0 a = ⊤ := chains_zero.trans (pi_top _)
  have cyc (p : ℤ) := Robustness.Hodge.cycles_eq (𝔸 := 𝔸) (M := M) (p := p) (b := a + p • 𝔸.h) (c := a + (p + 1) • 𝔸.h) rfl (by module)
  have bd (p : ℤ) := Robustness.Hodge.bounds_eq (𝔸 := 𝔸) (M := M) (b := a + p • 𝔸.h) (a := a + (p - 1) • 𝔸.h) (sub_add_cancel p 1) (by module)
  rw [Products.Rough.submoduleKoszulLength, top, homol_eq (U := ⊤) (dd 𝔸) fun _ _ => trivial, top_inf_eq, Rk.ofReal_real, sum_range]
  simp only [← natCast_zsmul]
  simp only [Robustness.Hodge.homol, Transport.Frame.gauge_eq]
  refine .trans (.trans ?_ (Rk.comap_eq (f := .pi fun p : Fin (d + 2) => weight 𝔸 M a p) (fun w => (exists_weights (Nat.cast_injective.comp Fin.val_injective) w).imp fun _ => funext)
    (.pi .univ fun p => cycles 𝔸 M p _) (.pi .univ fun p => bounds 𝔸 M p _))) (Rk.pi ..)
  congr 1 <;> ext v <;> simp only [Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, true_imp_iff, cyc, bd, LinearMap.pi_apply, LinearMap.mem_ker, ← weight_diff rfl]
  · refine ⟨fun h p => by rw [h, map_zero], fun h => weight_ext (Fin.cases (funext fun T => ?_) fun p => (h p.castSucc).trans (map_zero _).symm)⟩
    rw [weight_apply, Products.Whole.diff_apply, sum_eq_zero fun i m => by simp [card_eq_zero.1 (Nat.cast_injective T.2)] at m]; rfl
  · refine ⟨fun ⟨w, _, e⟩ p => ⟨_, e ▸ (weight_diff (sub_add_cancel ..) w).symm⟩, fun h => ?_⟩
    choose w e using h
    obtain ⟨u, k⟩ := exists_weights (p := fun p : Fin (d + 2) => p - 1) (fun _ _ h => by simp only at h; omega) w
    exact ⟨u, trivial, weight_ext fun p => by rw [weight_diff (sub_add_cancel _ 1), k, e]⟩

theorem fault_eq_sum (𝔸 : Axes (F.deg H) d) (g : ample H a) (c : IsConvex 𝔸.h.1) :
    .ofReal (fault R (F.value <| 𝔸.x ·) 𝔸.h a) = ∑ p ∈ range (d + 2), Robustness.Hodge.homol 𝔸 (coinduced R) p (a + p • 𝔸.h) := by
  let val a : (coinduced R).obj a →ₗ[Kᵐᵒᵖ] Fin (n a) → K := ⟨⟨fun f => f.1 a ⟨1, R.one a⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have app {a} (g : ample H a) b s (f : families R a) : f.1 b s = R.act a b s *ᵥ val a f := ((f.2.2 a b ⟨1, R.one a⟩ s s.2 g).trans (by simp)).symm
  have inj {a} (g : ample H a) : Function.Injective (val a) := fun _ _ e => Subtype.ext (funext₂ fun _ _ => by rw [app g, app g, e])
  have _ k := Finite'.of_injective _ (inj (ample_ray g c k))
  refine .trans (congrArg _ (Eq.symm ?_)) (flaw_eq_sum_homol 𝔸)
  refine eq_of_abs_sub_nonpos ((fault_rel R (η := 0) 𝔸 g c (val · |>.graph) (fun {a b s v w} p _ m (e : w = _) => ?_) fun k _ => ?_).trans_eq (mul_zero _))
  · rw [GrMod.mk'_act (of_mem ..), e, ← app p b ⟨s, m⟩]
    exact ((coinduce_apply ..).trans (congrArg _ (Subtype.ext ((one_mul _).trans (value_of m))))).symm
  replace g := ample_ray g c k
  generalize a + k • 𝔸.h = a at g
  rw [slack, dm, dm, ex, ex, ex, ex, Rk.real_eq_zero, Rk.real_eq_zero, Rk.real_eq_zero, Rk.real_eq_zero]
  · simp
  · exact fun v m => (mem_relationPreimage_iff.1 m).elim fun _ h => inj g (h.2.symm.trans h.1)
  · exact fun v _ => mem_relationPreimage_iff.2 ⟨val a v, trivial, rfl⟩
  · exact fun v m => (mem_fwd.1 m).elim fun _ h => h.2.trans (congrArg (val a) h.1)
  rintro _ ⟨v, rfl⟩
  exact mem_fwd.2 ⟨⟨fun b s => R.act a b s *ᵥ v, fun _ s t => by simp [R.add s.2 t.2, add_mulVec], fun _ _ s _ m g => by simp [R.mul g s.2 m]⟩, trivial, rfl⟩

theorem fault_change (𝔸 𝔸' : Axes (F.deg H) d) [Transport.Same (F.axes H) 𝔸'] (e : 𝔸'.h = 𝔸.h) (g : ample H a) (c : IsConvex 𝔸.h.1) (pos : 0 ≤ η)
    (l : ∀ k ≤ Hodge.steps d, fault R (F.value <| 𝔸.x ·) 𝔸.h (a + k • 𝔸.h) ≤ η) : fault R (F.value <| 𝔸'.x ·) 𝔸.h a ≤ Hodge.flawCostConstant d (d + 1) * η := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← e, fault_eq_sum R 𝔸' g (e ▸ c), ENNReal.ofReal_mul' pos, ENNReal.ofReal_natCast, Hodge.flawCostConstant_def]
  refine (sum_le_card_nsmul _ _ ((d + 2) ^ (d + 1) * (Hodge.axesCostRecursionConstant d (d + 1) (d + 2) * ENNReal.ofReal η) : ENNReal) fun p n => ?_).trans_eq (by simp [mul_assoc])
  have n : p + 1 ≤ d + 2 := mem_range.1 n
  grw [← Hodge.axesCostRecursionConstant_mono d (d + 1) n]
  refine Hodge.homol_le (𝔸 := 𝔸) (fun k q j x y => ?_) fun k _ j _ => (Gauge.eq_zero _ (iSup₂_le fun w m => by
    rintro _ ⟨v, z, rfl⟩
    exact Hodge.times_mem_of_span z (Transport.mem_span (𝔸' := 𝔸') (A := F.rich H) (e ▸ c) (by rw [e, sub_self]; exact zero_mem _) m))).trans_le zero_le
  obtain q₁ | q₁ := lt_or_ge q (d + 2); swap
  · have : IsEmpty (Hodge.Idx d q) := ⟨fun T => by have := T.1.card_le_univ; have := T.2; simp only [Fintype.card_fin] at *; omega⟩
    exact (Gauge.eq_zero _ (Subsingleton.elim ..).le).trans_le zero_le
  grw [e, add_assoc a, ← add_smul, ← l (k + j) (by grw [x, n, Hodge.steps]; omega), fault_eq_sum R 𝔸 (ample_ray g c _) c]
  exact single_le_sum (f := fun p : ℕ => Hodge.homol 𝔸 (coinduced R) p (a + (k + j) • 𝔸.h + p • 𝔸.h)) (fun _ _ => zero_le) (mem_range.2 q₁)

end FormsAsCovers.Summit.Robustness.Values
