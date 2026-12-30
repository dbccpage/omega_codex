import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.BlockMatrices

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Near.Second

open CategoryTheory QuaternionForms Grand RamanujanBound Matrix Finset Model
open GaussianFoundations.Laurent (OpField Lies)
open Products (Shifted)

section

variable {K L α U : Type} [OpField K] [OpField L] [Fintype α] [DecidableEq α] {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module Kᵐᵒᵖ (V i)] [AddCommGroup U] [Module Kᵐᵒᵖ U]
  (F : ∀ i, Frame K (V i))

theorem blockCopy_one (Θ : K →+* L) (v j) : blockCopy F Θ 1 v j = (F j).copy (F j) Θ .id *ᵥ v j := (blockOf_apply ..).trans <| by
  rw [Fintype.sum_eq_single j fun i n => by simp [Module.End.one_eq_id, LinearMap.proj_comp_single_ne _ _ _ _ n.symm]]
  simp [Module.End.one_eq_id, LinearMap.proj_comp_single_same]

theorem Frame.mat_left (B : Frame K U) (u i p) : (Frame.pi F).mat B u i p = (F p.1).mat B (u ∘ₗ .single _ V p.1) i p.2 := by
  classical
  refine (congrFun (mulVec_single_one ((Frame.pi F).mat B u) p) i).symm.trans (.trans ?_ (congrFun (mulVec_single_one ((F p.1).mat B (u ∘ₗ .single _ V p.1)) p.2) i))
  rw [mat_apply, mat_apply]
  refine congrArg (fun v => B.ι (u v) i) (funext fun j => ?_)
  obtain ⟨k, p⟩ := p
  obtain rfl | n := eq_or_ne j k
  · exact .trans (congrArg (F j).back (funext fun _ => by simp [Pi.single_apply])) (Pi.single_eq_same ..).symm
  · exact .trans (congrArg (F j).back (funext fun _ => by simp [n])) ((map_zero _).trans (Pi.single_eq_of_ne n _).symm)

theorem split_single {G B S G' B' S' : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [AddCommGroup G']
    [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜'] {r r' : ℕ} {𝔸 : Axes 𝒜 r} {𝔸' : Axes 𝒜' r'} (f : AxesMap 𝔸' 𝔸)
    {M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} (m a k i x v) : split f M m (fun _ : Fin 1 => a) (Pi.single k (Pi.single i (M.act _ _ x v))) 0 =
      (cover f M m).act a a x (split f M m (fun _ : Fin 1 => a) (Pi.single k (Pi.single i v)) 0) := funext fun l => by
  have {b c} (e : b = c) (v) : eqToHom (congrArg M.obj e) (M.act b b x v) = M.act c c x (eqToHom (congrArg M.obj e) v) := by subst e; rfl
  refine .trans (congrArg (eqToHom (congrArg M.obj (deg_eq (f := f) a l))) ?_) (this (deg_eq (f := f) a l) _)
  obtain rfl | n := eq_or_ne l k
  exacts [by simp [Subsingleton.elim i 0], by simp [n]]

end

theorem sum_coef {A V σ : Type} [Ring A] [AddCommGroup V] [Fintype σ] [LinearOrder σ] (x : σ → Subring.center A) (χ : Finset σ → A →+ V) (T) :
    ∑ U, χ U (Koszul.coef x T U).1 = ∑ i ∈ T, Koszul.sign i T • χ (T.erase i) (x i) := by
  simp only [Koszul.coef, AddSubmonoidClass.coe_finsetSum, map_sum]
  refine sum_comm.trans (sum_congr rfl fun i _ => (Fintype.sum_eq_single (T.erase i) fun T n => by simp [n.symm]).trans ?_)
  rw [ite_eq_left rfl, AddSubgroupClass.coe_zsmul, map_zsmul]

section

variable {G B S R α : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R] [Fintype α] [DecidableEq α]
  (M : GrMod 𝒜 (ModuleCat.{0} R)) (a : α → G)

abbrev scalars (x : α → α → Subring.center B) (j i) : Shifted M (a j - a i) := .central M _ (x j i)

theorem sum_one (v : ∀ i, M.obj (a i)) (j) : v j = ∑ i, M.act (a i) (a j) ((1 : Matrix α α (Subring.center B)) j i).1 (v i) := by
  rw [Fintype.sum_eq_single j fun _ n => by simp [n.symm]]; simp

theorem matrix_one : matrix (scalars M a (1 : Matrix α α _)) = 𝟙 _ :=
  GrMod.hom_ext fun g => ModuleCat.hom_ext (LinearMap.ext fun v => funext fun j => (LinearMap.sum_apply ..).trans (sum_one M (g + a ·) v j).symm)

theorem matrix_koszul {r} (𝔸 : Axes 𝒜 r) (a g) : ⇑((matrix (scalars M a (Koszul.coef 𝔸.cen))).app g) = koszul 𝔸 M (g + a ·) :=
  funext₂ fun v U => (LinearMap.sum_apply ..).trans (block_apply M (g + a ·) (g + a ·) (fun U V => (Koszul.coef 𝔸.cen U V).1) v U).symm

end

variable {G B S G' B' S' K L : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] [OpField L]
  [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜'] {r r' m : ℕ} {𝔸 : Axes 𝒜 r} {𝔸' : Axes 𝒜' r'}
  {f : AxesMap 𝔸' 𝔸} {M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {A : ∀ a, Frame K (M.obj a)} {C : Set G} {Θ : K →+* L} {ρ : Hall.Angles.RankFn (𝔸.Mod Kᵐᵒᵖ)}

variable (𝔸 A Θ) in
theorem blockCopy_koszul (a : Finset (Fin (r + 1)) → G) (c U) : blockCopy (A <| a ·) Θ (koszul 𝔸 M a) c U =
    ∑ i ∈ U, Koszul.sign i U • (A (a (U.erase i))).copy (A (a U)) Θ (M.act _ _ (𝔸.x i)).hom *ᵥ c (U.erase i) := by
  rw [blockCopy_eq _ _ (fun U V => (M.act _ _ (Koszul.coef 𝔸.cen U V).1).hom) fun _ _ => block_apply .., blockOf_apply]
  exact sum_coef 𝔸.cen (fun V => .mk' (fun x => (A (a V)).copy (A (a U)) Θ (M.act _ _ x).hom *ᵥ c V) (by simp [add_mulVec])) U

namespace Kernels

variable (Z : Kernels f m A C Θ (rankOf ρ)) (F : ∀ a, Frame K ((cover f M m).obj a))

theorem fix {a p v} (h : v ∈ Mx.img (Z.single F a p)) : (F a).copy (F a) Θ .id *ᵥ v = v := by
  obtain ⟨ξ, rfl⟩ := Mx.mem_img.1 h; rw [mulVec_mulVec, single, ← Matrix.mul_assoc, Frame.copy_mul]; rfl

theorem lies_single (h : ∀ {a b} {u : M.obj a →ₗ[Kᵐᵒᵖ] (cover f M m).obj b}, (∀ x v, u (M.act a a x v) = (cover f M m).act b b x (u v)) →
    ∀ i j, Lies (.range GaussianFoundations.TestsBoundedBy.odd) ((A a).copy (F b) Θ u i j)) (a p i j) : Lies (.range GaussianFoundations.TestsBoundedBy.odd) (Z.single F a p i j) :=
  (GaussianFoundations.Laurent.lying L _).sum_mem fun k _ => mul_mem (Set.mem_of_eq_of_mem (congrArg Θ ((Frame.mat_left _ (F a) _ i k).trans (Frame.mat_left _ (F a) _ i k.2)))
    (h (split_single f m a k.1 k.2.1) i k.2.2)) (Z.lies ..)

theorem exact [∀ a, IsLat K (M.obj a)] (large : ∀ a, ∃ n : ℕ, n • 𝔸.h + a ∈ C) (ray : ∀ n : ℕ, n • 𝔸.h ∈ C) (bounded : ∀ E : 𝔸.Mod Kᵐᵒᵖ, ∀ᶠ j : ℤ in .cofinite, ρ.dim (E⟦j⟧) = 0)
    {g a} (e : a = (g + #· • 𝔸.h)) (p : ∀ U, a U ∈ C) (good : ∀ b ∈ C, 𝔸.Good (twists M a) b) (fin) (zero : ∀ j ≠ (0 : ℤ), ρ.dim ((⟨(𝔸.of _).obj (twists M a), fin⟩ : 𝔸.Mod Kᵐᵒᵖ)⟦j⟧) = 0)
    (h : ∀ b ∈ C, IsExactAt 𝔸 M (b + g)) (k : IsExactAt 𝔸 (cover f M m) g) {v} (mem : ∀ U, v U ∈ Mx.img (Z.single F _ (p U))) (z : blockCopy (F <| a ·) Θ (koszul 𝔸 (cover f M m) a) v = 0) :
    ∃ w : ∀ _, _, (∀ U, w U ∈ Mx.img (Z.single F _ (p U))) ∧ blockCopy (F <| a ·) Θ (koszul 𝔸 (cover f M m) a) w = v := by
  have _ (U : Finset (Fin (r + 1))) : IsLat K ((cover f M m).obj (a U)) := inferInstanceAs (IsLat _ (∀ _, _))
  have diff := blockCopy_eq (F <| a ·) Θ (w := koszul 𝔸 (cover f M m) a) (fun U V => (Slant.of (f := f) (scalars M a (Koszul.coef 𝔸.cen) U V)).cover m _ _) fun _ _ => block_apply ..
  have one := blockCopy_eq (F <| a ·) Θ (w := 1) (fun U V => (Slant.of (f := f) (scalars M a (1 : Matrix (Finset _) (Finset _) _) U V)).cover m _ _) (sum_one (cover f M m) a)
  have deg (b) : (b + a ·) = (b + g + #· • 𝔸.h) := by simp only [e, add_assoc]
  have half := rankOf_half ρ large ray good fin bounded zero (d := matrix (scalars M a (Koszul.coef 𝔸.cen)))
    (fun b => by rw [matrix_koszul]; exact (deg b).symm.subst (motive := fun a => ∀ v, koszul 𝔸 M a (koszul 𝔸 M a v) = 0) koszul_koszul)
    fun b q => by rw [matrix_koszul]; exact (deg b).symm.subst (motive := fun a => Function.Exact (koszul 𝔸 M a) (koszul 𝔸 M a)) (h b q)
  rw [← matrix_one, ← Z.rank_any F p p _ fin fin, ← Z.rank_any F p p _ fin fin, ← diff, ← one] at half
  refine (exact_blockCopy (F <| a ·) Θ (δ := koszul 𝔸 (cover f M m) a) (by subst e; exact k) (Submodule.fg_pi fun _ => Mx.fg_img _)
    (fun v k => ⟨v, funext fun U => (blockCopy_one ..).trans (Z.fix F (k U trivial))⟩) (fun v k => Submodule.mem_comap.2 fun U _ => ?_) half (fun U _ => mem U) z).imp
    fun w => .imp_left (· · trivial)
  rw [diff, blockOf_apply]
  exact Submodule.sum_mem _ fun V _ => Z.keeps F (p V) (p U) _ (k V trivial)

end Kernels

end FormsAsCovers.Summit.Near.Second
