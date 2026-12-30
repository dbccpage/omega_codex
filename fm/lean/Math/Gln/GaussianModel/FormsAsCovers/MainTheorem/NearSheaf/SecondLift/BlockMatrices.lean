import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.SingleRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.HalfRank

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Near.Second

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand RamanujanBound Matrix Finset
open Products (Shifted)

variable {K L α β α' β' U U' W W' : Type} [OpField K] [OpField L] [Fintype α] [Fintype β] [Fintype α'] [Fintype β'] [AddCommGroup U] [Module Kᵐᵒᵖ U] [AddCommGroup U']
  [Module Kᵐᵒᵖ U'] [AddCommGroup W] [Module Kᵐᵒᵖ W] [AddCommGroup W'] [Module Kᵐᵒᵖ W']

theorem Rk_congr {f : U →ₗ[Kᵐᵒᵖ] W} {g : U' →ₗ[Kᵐᵒᵖ] W'} {A B} (s : U →ₗ[Kᵐᵒᵖ] U') (onto : Function.Surjective s) (e : ∀ v, f v ∈ A ↔ g (s v) ∈ B) : Rk f.range A = Rk g.range B := by
  rw [← LinearMap.range_comp_of_range_eq_top g (LinearMap.range_eq_top.2 onto), Rk.range_left, Rk.range_left]; exact congrArg _ (Submodule.ext e)

theorem Rk_reindex {ι : α → Type} {κ : β → Type} [∀ i, Fintype (ι i)] (x : ∀ j i, Matrix (κ j) (ι i) L) (Z) (p : α' ≃ α) (q : β' ≃ β) :
    Rk (blockOf x).range (.pi .univ Z) = Rk (blockOf fun j i => x (q j) (p i)).range (.pi .univ (Z <| q ·)) :=
  Rk_congr (LinearEquiv.piCongrLeft Lᵐᵒᵖ (ι · → L) p).symm.toLinearMap (LinearEquiv.surjective _) fun v => by
    simp only [Submodule.mem_pi, Set.mem_univ, true_imp_iff, blockOf_apply]
    exact q.surjective.forall.trans (forall_congr' fun j => by rw [← p.sum_comp]; rfl)

theorem exact_of_half [IsLat K U] {D : Module.End Kᵐᵒᵖ U} {A Z : Submodule Kᵐᵒᵖ U} (fg : Z.FG) (le : Z ≤ A) (onto : A.map D = D.range) (into : D.range ≤ A) (sq : ∀ v, D (D v) = 0)
    (keeps : Z ≤ Z.comap D) (half : 2 * Rk.real D.range Z = Rk.real A Z) {v} (m : D v ∈ Z) : ∃ w ∈ Z, D w = D v := by
  have l : D.range ⊔ Z ≤ A ⊓ Z.comap D := sup_le (le_inf into (by rintro _ ⟨v, rfl⟩; simp [sq])) (le_inf le keeps)
  have a := Rk.add_of_le (inf_le_left (a := A) (b := Z.comap D)) (le_inf le keeps)
  rw [← Rk.add_of_le l le_sup_right, Rk.sup_self, Rk.self_inf, ← Rk.map_left, onto] at a
  have fin (A B : Submodule Kᵐᵒᵖ U) : Rk A B ≠ ⊤ := Rk.ne_top _ _
  simp only [Gauge.real, ← a, ENNReal.toReal_add, ne_eq, ENNReal.add_eq_top, fin, or_self, not_false_eq_true] at half
  obtain ⟨u, k, e⟩ := onto.ge ⟨v, rfl⟩
  obtain ⟨_, ⟨x, rfl⟩, w, n, rfl⟩ := Submodule.mem_sup.1 (saturated_iff_fg.2 ((Submodule.fg_range D).sup fg)
    (((ENNReal.toReal_eq_zero_iff _).1 (by linarith)).resolve_right (fin (A ⊓ Z.comap D) _)) ⟨k, show D u ∈ Z by rwa [e]⟩)
  exact ⟨w, n, by rw [← e, map_add, sq, zero_add]⟩

section

variable {V : α → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module Kᵐᵒᵖ (V i)] [DecidableEq α] (F : ∀ i, Frame K (V i)) (Θ : K →+* L)

def blockCopy : Module.End Kᵐᵒᵖ (∀ i, V i) →ₙ+* Module.End Lᵐᵒᵖ (∀ i, (F i).α → L) where
  toFun u := blockOf fun j i => (F i).copy (F j) Θ (.proj j ∘ₗ u ∘ₗ .single _ V i)
  map_zero' := LinearMap.ext fun _ => funext fun _ => by simp [blockOf_apply]
  map_add' _ _ := LinearMap.ext fun _ => funext fun _ => by simp [blockOf_apply, LinearMap.comp_add, LinearMap.add_comp, add_mulVec, sum_add_distrib]
  map_mul' u w := LinearMap.ext fun v => funext fun j => by
    simp only [Module.End.mul_apply, blockOf_apply, mulVec_sum, mulVec_mulVec, Frame.copy_mul]
    refine .trans (sum_congr rfl fun i _ => ?_) sum_comm
    rw [← sum_mulVec, ← map_sum]
    congr 2; exact LinearMap.ext fun x => by
      change u (w (Pi.single i x)) j = _
      rw [← univ_sum_single (w (Pi.single i x)), map_sum, Finset.sum_apply, LinearMap.sum_apply]; rfl

theorem blockCopy_eq {w} (u : ∀ j i, V i →ₗ[Kᵐᵒᵖ] V j) (e : ∀ v j, (w : Module.End Kᵐᵒᵖ (∀ i, V i)) v j = ∑ i, u j i (v i)) :
    blockCopy F Θ w = blockOf fun j i => (F i).copy (F j) Θ (u j i) :=
  congrArg blockOf (funext₂ fun j i => congrArg _ (LinearMap.ext fun v => (e ..).trans ((Fintype.sum_eq_single i (by simp +contextual)).trans (by simp))))

theorem exact_blockCopy [∀ i, IsLat K (V i)] {δ : Module.End Kᵐᵒᵖ (∀ i, V i)} (h : Function.Exact δ δ) {Z} (fg : Submodule.FG Z) (le : Z ≤ (blockCopy F Θ 1).range)
    (keeps : Z ≤ Z.comap (blockCopy F Θ δ)) (half : 2 * Rk.real (blockCopy F Θ δ).range Z = Rk.real (blockCopy F Θ 1).range Z) {v} (m : v ∈ Z) (z : blockCopy F Θ δ v = 0) :
    ∃ w ∈ Z, blockCopy F Θ δ w = v := by
  generalize blockCopy F Θ = Φ at *
  have mul (a b v) : Φ a (Φ b v) = Φ (a * b) v := by rw [map_mul]; rfl
  obtain ⟨q, e⟩ := Grand.Lift.exists_quasi δ
  have sum : δ * q + q * δ = 1 + δ * q * q * δ := LinearMap.ext fun v => by
    obtain ⟨w, k⟩ := (h (v - q (δ v))).1 (by rw [map_sub, e, sub_self])
    have := e w
    rwa [k, map_sub, map_sub, sub_eq_sub_iff_add_eq_add] at this
  have : Φ δ (Φ q v) = v := .trans (by simpa only [map_add, LinearMap.add_apply, ← mul, z, map_zero, add_zero] using congr(Φ $sum v)) (by obtain ⟨v, rfl⟩ := le m; rw [mul, one_mul])
  rw [← this] at m ⊢
  exact exact_of_half fg le (by rw [← LinearMap.range_comp, ← Module.End.mul_eq_comp, ← map_mul, mul_one]) (fun _ ⟨v, e⟩ => ⟨Φ δ v, by rw [mul, one_mul, e]⟩)
    (fun v => by rw [mul, show δ * δ = 0 from h.linearMap_comp_eq_zero, map_zero]; rfl) keeps half m

end

variable {G B S G' B' S' : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜'] {r r' m : ℕ} {𝔸 : Axes 𝒜 r} {𝔸' : Axes 𝒜' r'}
  {f : AxesMap 𝔸' 𝔸} {M : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} {a : α → G} {b : β → G} {A : ∀ a, Frame K (M.obj a)} {C : Set G} {Θ : K →+* L} {ρ : Hall.Angles.RankFn (𝔸.Mod Kᵐᵒᵖ)}

theorem Kernels.rank_any (Z : Kernels f m A C Θ (rankOf ρ)) (F : ∀ a, Frame K ((cover f M m).obj a)) (p : ∀ i, a i ∈ C) (q : ∀ j, b j ∈ C) (u : ∀ j i, Shifted M (b j - a i))
    (x : isFin _ ((𝔸.of _).obj (twists M a))) (y : isFin _ ((𝔸.of _).obj (twists M b))) :
    Rk.real (blockOf fun j i => (F (a i)).copy (F (b j)) Θ ((Slant.of (f := f) (u j i)).cover m _ _)).range (.pi .univ fun j => Mx.img (Z.single F (b j) (q j))) = rankOf ρ (matrix u) := by
  let e (α : Type) [Fintype α] := (Fintype.equivFin α).symm
  let i {α : Type} [Fintype α] (a : α → G) (g) := (LinearEquiv.piCongrLeft Kᵐᵒᵖ (fun i => M.obj (g + a i)) (e α)).symm.toModuleIso
  let j {α : Type} [Fintype α] (a : α → G) : twists M a ⟶ twists M fun i => a (e α i) := ⟨fun g => (i a g).hom, fun _ _ _ => rfl⟩
  rw [Gauge.real, Rk_reindex _ _ (e α) (e β), rankOf_eq ρ _ x y]
  refine (Z.rank_eq F (p <| e α ·) (q <| e β ·) fun j i => u (e β j) (e α i)).trans (rankOf_congr ρ (C := .univ) (by simp) (j a) (j b)
    (fun g _ => (i a g).isIso_hom) (fun g _ => (i b g).isIso_hom) (GrMod.hom_ext fun g => ModuleCat.hom_ext (LinearMap.ext fun v => funext fun k => ?_)) x y)
  exact (LinearMap.sum_apply ..).trans (((e α).sum_comp _).symm.trans (LinearMap.sum_apply univ (fun i => (u (e β k) (e α i)).app _ _ ∘ₗ .proj (φ := fun i => M.obj (g + a (e α i))) i) (v <| e α ·)).symm)

end FormsAsCovers.Summit.Near.Second
