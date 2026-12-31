import Gln.GaussianModel.RationalPoints.Height.NearlyExactPoints
import Gln.GaussianModel.RationalPoints.Elliptic.LineBundles.Defs
import Gln.GaussianModel.RationalPoints.Elliptic.Pencils.ExactnessCriterion
import Gln.GaussianModel.RationalPoints.Elliptic.Pencils.Germs
import Gln.GaussianModel.RationalPoints.Scalars.Sheaf
import Gln.GaussianModel.Foundations.Sheaves.Main

noncomputable section
namespace GaussianFoundations.Points
open Lin.Sub Filter
variable {k : Type} [Field k] [Ground k] {ι κ σ X I : Type} [Finite ι] [Finite κ] [Fintype σ] [DecidableEq σ] [Variety k X] {B : I → Lin}
  [∀ i, World (B i)] [∀ i, Module k (B i).M] [∀ i, Scalars k (B i)]

structure EventualPoint (l : Filter I) (W : ∀ i, (B i).Sub Unit) (S : ∀ i {ι : Type} [Finite ι], (X → Submodule k (ι → k)) → (B i).Sub ι) : Prop where
  bdl (i) {ι : Type} [Finite ι] {E : X → Submodule k (ι → k)} : Subbundle E → Bdl (S i E)
  top (i) {ι : Type} [Finite ι] : S i (fun _ => ⊤) = (W i).pow ι
  bot (i) {ι : Type} [Finite ι] : S i (ι := ι) (fun _ => ⊥) = ⊥
  inter (i) {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) {E G : X → Submodule k (ι → k)} {F} : Subbundle E → Subbundle F → Subbundle G →
    (∀ p v, v ∈ G p ↔ v ∈ E p ∧ act f v ∈ F p) → S i G = S i E ⊓ (S i F).scalarComap f
  image {ι κ : Type} [Finite ι] [Finite κ] (f : Matrix κ ι k) {E : X → Submodule k (ι → k)} {F} : Subbundle E → Subbundle F →
    (∀ p, (E p).map (actₗ k f) = F p) → ∀ᶠ i in l, S i F = (S i E).scalarMap₂ f

namespace Pencils
open Sheaf
variable {l : Filter I} {W : ∀ i, (B i).Sub Unit} {S : ∀ i {ι : Type} [Finite ι], (X → Submodule k (ι → k)) → (B i).Sub ι} (h : EventualPoint l W S)
  {K E : X → Submodule k (ι → k)} {F : X → Submodule k (κ → k)} {f : Matrix κ ι k}
include h

open Classical in
def germs : PrePoint X (_ ⧸ negligible k (fun i => (Core.lin (B i)).M) l) where
  base := (germ l fun i => (sheaf (W i)).toSubmodule k).comap (.pi fun _ => .id)
  pull E := if Subbundle E then germ l fun i => (sheaf (S i E)).toSubmodule k else ⊥
  junk b := by simp [b]
  mem_top {ι} _ x := by
    obtain ⟨x, rfl⟩ := column_surjective x
    have b i : Bdl (W i) := by simpa [h.top] using h.bdl i (ι := Unit) (.const ⊤)
    refine Iff.trans ?_ (forall_congr' fun a => (mem_germ (x := fun i _ => x i a)).symm)
    simp [mem_germ, h.top, sheaf_pow (b _)]
  bot := SetLike.ext <| column_surjective.forall.2 fun x => by simpa [mem_germ, h.bot] using (column_eq (k := k) (x := x) (y := 0)).symm
  maps f E F a b m x := by
    obtain ⟨x, rfl⟩ := column_surjective x
    simp only [a, b, ite_true, act_column, mem_germ]
    refine fun m' => m'.mono fun i m' => ?_
    rw [h.inter i f a b a (by simpa), sheaf_inf (h.bdl i a) (Bdl.kcomap (h.bdl i b)), sheaf_kcomap f (h.bdl i b)] at m'; exact m'.2
  inter f E G F a b c e x := by
    obtain ⟨x, rfl⟩ := column_surjective x
    simp only [a, b, c, ite_true, act_column, mem_germ]
    refine fun m m' => (m.and m').mono fun i m => ?_
    rw [h.inter i f a b c e, sheaf_inf (h.bdl i a) (Bdl.kcomap (h.bdl i b)), sheaf_kcomap f (h.bdl i b)]; exact m

theorem onto_iff (a : Subbundle E) (b : Subbundle F) (e : ∀ p, (E p).map (actₗ k f) = F p) :
    germs h F ≤ (germs h E).map (actₗ _ f) ↔ ∀ᶠ i in l, loss f (S i E) = 0 := by
  simp only [germs, a, b, ite_true, map_germ, germ_le]
  refine eventually_congr ((h.image f a b e).mono fun i e => ?_)
  have a := h.bdl i a
  have q := height_kexact f (sheaf (S i E))
  rw [← sheaf_scalarKer, ← sheaf_inf a (by in_class), height_sheaf a, height_sheaf (by in_class)] at q
  have s := sheaf_sat_eq_iff (F := (sheaf (S i E)).scalarMap₂ f)
  rw [Hom.map_scalarMap, sat_sheaf a, le_antisymm_iff, and_iff_left (scalarMap_sheaf_le f a)] at s
  have n := loss_nonneg f a
  rw [e]; unfold loss at n ⊢; exact s.trans ⟨fun _ => by linarith, fun _ => by linarith⟩

theorem loss_eq (a : Subbundle E) (b : Subbundle F) (e : ∀ p, (E p).map (actₗ k f) = F p) (z : ∀ p v, v ∈ K p ↔ v ∈ E p ∧ act f v = 0) :
    ∀ᶠ i in l, loss f (S i E) = ht (S i E) - ht (S i K) - ht (S i F) := (h.image f a b e).mono fun i q => by
  rw [q, h.inter i f (G := K) a (.const ⊥) ((a.ker b f e).congr fun p => (SetLike.ext (z p)).symm) z, h.bot, loss]

theorem height_directSum (a : Subbundle E) (b : Subbundle F) (i) : ht (S i fun p => submoduleDirectSum (E p) (F p)) = ht (S i E) + ht (S i F) := by
  have le {ι : Type} [Finite ι] {E : X → Submodule k (ι → k)} (a : Subbundle E) {x} (m : x ∈ S i E) : ∀ j, (fun _ => x j) ∈ W i := by
    rw [h.inter i (scalarMatrixOf k fun x => x) (.const ⊤) a a (by simp), h.top] at m; exact mem_pow.1 m.1
  rw [← ht_prod (h.bdl i a) (h.bdl i b), h.inter i (Mat.snd.toK k) (a.subbundle_directSum (.const ⊤)) b (a.subbundle_directSum b) (by simp),
    h.inter i (Mat.fst.toK k) (.const ⊤) a (a.subbundle_directSum (.const ⊤)) (by simp), h.top]
  congr 1; ext; simpa using fun m m' => ⟨le a m', le b m⟩

end Pencils

open Pencils in
theorem EventualPoint.loss_eq_zero {l : Filter I} {W : ∀ i, (B i).Sub Unit} {S : ∀ i {ι : Type} [Finite ι], ((σ → M k) → Submodule k (ι → k)) → (B i).Sub ι}
    (h : EventualPoint l W S) (p : I → (σ → ℤ) → ℝ) (affine : ∀ i d j, p i (d + Pi.single j 1) + p i (d - Pi.single j 1) = 2 * p i d)
    (base : ∀ᶠ i in l, ht (W i) = -p i 0)
    (bound : ∀ (A : QuotientVectorBundle (σ → M k)) d, A.cls = Vect.L k (Herm.diag d) → ∀ᶠ i in l, ht (S i A.bot) - ht (S i A.top) ≤ p i d)
    (f : Matrix κ ι k) {E : (σ → M k) → Submodule k (ι → k)} {F} (a : Subbundle E) (b : Subbundle F) (e : ∀ p, (E p).map (actₗ k f) = F p) :
    ∀ᶠ i in l, loss f (S i E) = 0 := by
  refine mem_iff_ultrafilter.2 fun U u => ?_
  have h : EventualPoint U W S := { h with image := fun f _ _ a b e => u (h.image f a b e) }
  have base : ∀ᶠ i in U, ht (S i (ι := Unit) fun _ => ⊤) = -p i 0 := by simpa [h.top] using base.filter_mono u
  let c : Count (Germ (U : Filter I) ℝ) (germs h) :=
    { χ E := ↑fun i => ht (S i E)
      bot := by intros; simp [h.bot]; rfl
      dsum a b := congrArg _ (funext (height_directSum h a b))
      le f _ _ _ a b e z := Germ.coe_le.2 ((loss_eq h a b e z).mono fun i q => by have := loss_nonneg f (h.bdl i a); dsimp; linarith)
      onto m f a b e z := (onto_iff h a b e).2 (by
        filter_upwards [loss_eq h a b e z, Germ.coe_le.1 m] with i q m; linarith [loss_nonneg f (h.bdl i a)])
      unit {A} e := Germ.coe_le.2 (by filter_upwards [base, u (bound A 0 (by simpa))] with i q (m : _ ≤ _); linarith) }
  obtain ⟨P, q⟩ := Count.Bound.exists_point (c := c) (Γ := σ → ℤ)
    { L d := Vect.L k (Herm.diag d)
      z := .mk' (fun d j => d j) fun _ _ => rfl
      L_zero := by simp
      L_add := by simp [Vect.L_add]
      of_forms h n := by rw [map_neg]; exact Vect.of_forms h n
      ample x := let ⟨n, m, y, e⟩ := x.exists_into_diag; ⟨n, uniform _ m, y, by convert e; exact .trans (congrArg _ (funext fun _ => (nsmul_one m).symm)) (map_nsmul Herm.diag m 1)⟩
      p d := ↑(p · d)
      affine d j := congrArg Germ.ofFun (funext fun i => by
        have e (j : σ) : (fun l => (Finsupp.single j (1 : ℕ) l : ℤ)) = Pi.single j 1 := by ext; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
        have := affine i d j
        rwa [← e j] at this)
      base := Germ.coe_eq.2 base
      le e := Germ.coe_le.2 (u (bound _ _ e)) }
  exact (onto_iff h a b e).1 (q ▸ (P.image_eq f a b e).le)

end GaussianFoundations.Points
