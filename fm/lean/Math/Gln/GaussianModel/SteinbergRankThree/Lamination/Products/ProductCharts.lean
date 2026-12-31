import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.OperatorProduct
import Gln.GaussianModel.SteinbergRankThree.Labels.TameFamilies.Bipolar
import Gln.GaussianModel.SteinbergRankThree.Adic.OrdinaryOperatorLaws

noncomputable section

namespace Maass.Chart

open GaussianFoundations Set

variable {σ : Scale} {ι : Type} [Fintype ι] {U U' : σ → Type} {V : ι → σ → Type} {i : σ} {x y : σ.BasisConfiguration i}

def Joins (R : Chart U) (u v : U i) (x y : σ.BasisConfiguration i) : Prop := ∃ c, EqOn x (R.emb i u c) R.sites ∧ EqOn y (R.emb i v c) R.sites

structure Renames (R : Chart U) (R' : Chart U') (e : ∀ i, U i ≃ U' i) : Prop where
  sites : R.sites = R'.sites
  joins (i u v x y) : R.Joins u v x y ↔ R'.Joins (e i u) (e i v) x y

theorem joins_tens {R : Chart U} {R' : Chart U'} {d} {u v : U i × U' i} : (R.tens R' d).Joins u v x y ↔ R.Joins u.1 v.1 x y ∧ R'.Joins u.2 v.2 x y := by
  have k (x u c) : EqOn x ((R.tens R' d).emb i u c) (R.tens R' d).sites ↔ EqOn x (R.emb i u.1 c.1) R.sites ∧ EqOn x (R'.emb i u.2 c.2) R'.sites := by
    have := Finset.disjoint_left.1 d
    simp only [tens, EqOn, Finset.piecewise]; grind
  simp only [Joins, k]
  exact ⟨fun ⟨c, h, k⟩ => ⟨⟨_, h.1, k.1⟩, _, h.2, k.2⟩, fun ⟨⟨c, h⟩, e, k⟩ => ⟨(c, e), ⟨h.1, k.1⟩, h.2, k.2⟩⟩

theorem joins_move {R : Chart U} {g} {u v : U i} : (R.move g).Joins u v x y ↔ R.Joins u v (fun s => x (g s)) fun s => y (g s) := by
  simp only [Joins, move, EqOn, Finset.coe_image, forall_mem_image, Equiv.symm_apply_apply]

variable (R : ∀ a, Chart (V a)) (d : Pairwise fun a b => Disjoint (R a).sites (R b).sites)

open Classical in
def glue (x : ι → σ.BasisConfiguration i) : σ.BasisConfiguration i := fun s => if h : ∃ a, s ∈ (R a).sites then x h.choose s else ⟨0, σ.base_pos i⟩

include d in
theorem glue_eq (x : ι → σ.BasisConfiguration i) {a s} (m : s ∈ (R a).sites) : glue R x s = x a s := by
  have h : ∃ a, s ∈ (R a).sites := ⟨a, m⟩
  rw [glue, dite_eq_left h, d.eq (Finset.not_disjoint_iff.2 ⟨s, h.choose_spec, m⟩)]

@[simps sites] def pi : Chart fun i => ∀ a, V a i where
  sites := Finset.univ.biUnion fun a => (R a).sites
  Copy i := ∀ a, (R a).Copy i
  emb i u c := glue R fun a => (R a).emb i (u a) (c a)
  inj {i u v c e} h := by
    simp only [funext_iff, ← forall_and]
    exact fun a => (R a).inj fun s m => by simpa only [glue_eq R d _ m] using @h s (by simpa using ⟨a, m⟩)

theorem joins_pi {u v : ∀ a, V a i} : (pi R d).Joins u v x y ↔ ∀ a, (R a).Joins (u a) (v a) x y := by
  have k (x u c) : EqOn x ((pi R d).emb i u c) (pi R d).sites ↔ ∀ a, EqOn x ((R a).emb i (u a) (c a)) (R a).sites := by
    simp only [pi, EqOn, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and, forall_exists_index]
    exact forall_comm.trans (forall₃_congr fun a s m => by rw [glue_eq R d _ m])
  simp only [Joins, k, Classical.skolem, forall_and]; rfl

variable [DecidableEq ι] (a : ι)

abbrev others := pi (fun b : {b // b ≠ a} => R b) (d.comp_of_injective Subtype.val_injective)

theorem disjoint_others : Disjoint (R a).sites (others R d a).sites := (Finset.disjoint_biUnion_right ..).2 fun b _ => d b.2.symm

theorem renames_pi : (pi R d).Renames ((R a).tens _ (disjoint_others R d a)) fun _ => .piSplitAt a _ where
  sites := by ext; simp; grind
  joins i u v x y := by simp only [joins_tens, joins_pi, Equiv.piSplitAt_apply, Subtype.forall]; grind

end Maass.Chart

namespace SteinbergRankThree

open GaussianFoundations Maass RankTwoForms Half Filter Matrix Function
open scoped Kronecker

variable [Datum] {ι : Type} [Fintype ι] [DecidableEq ι]

section

variable {V : ι → Type} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]

def piMat : (∀ a, Matrix (V a) (V a) Cl) →* Matrix (∀ a, V a) (∀ a, V a) Cl where
  toFun m := .of fun u v => ∏ a, m a (u a) (v a)
  map_one' := by ext; simp [one_apply, Finset.prod_boole, funext_iff]
  map_mul' m n := by ext; simp [mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem piMat_apply (m) (u v : ∀ a, V a) : piMat m u v = ∏ a, m a (u a) (v a) := rfl

theorem piMat_mulVec (m) (v : ∀ a, V a → Cl) : (piMat m *ᵥ fun u => ∏ a, v a (u a)) = fun u => ∏ a, (m a *ᵥ v a) (u a) := by
  ext; simp [mulVec, dotProduct, piMat_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem piMat_mulSingle (a) (m : Matrix (V a) (V a) Cl) : piMat (Pi.mulSingle a m) = (m ⊗ₖ 1).submatrix (Equiv.piSplitAt a V) (Equiv.piSplitAt a V) := by
  ext u v
  rw [piMat_apply, Fintype.prod_eq_mul_prod_subtype_ne _ a, ← map_one (piMat (V := fun b : {b // b ≠ a} => V b))]
  exact congrArg₂ _ (by simp) (Finset.prod_congr rfl fun b _ => by simp [b.2]; rfl)

theorem piMat_mulSingle_mulVec (a) (m : Matrix (V a) (V a) Cl) (v u) : (piMat (Pi.mulSingle a m) *ᵥ v) u = (m *ᵥ fun w => v (update u a w)) (u a) := by
  rw [piMat_mulSingle, submatrix_mulVec_equiv]
  simp only [Function.comp_apply, mulVec, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single (Equiv.piSplitAt a V u).2 (fun _ _ n => by simp only [kroneckerMap_apply, one_apply_ne' n]; simp) (by simp)]
  refine congrArg₂ _ (by simp) (congrArg v ((Equiv.symm_apply_eq _).2 (Prod.ext (by simp) (funext fun b => by simp [b.2]))))

end

variable {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {U U' : σ → Type} {α : Type} {s : α → Bop K}

theorem ordOp_renames {R : Chart U} {R' : Chart U'} {e} (h : R.Renames R' e) (q) : (ordOp K R fun i => (q i : Matrix _ _ Cl).submatrix (e i) (e i)) = ordOp K R' q :=
  Bop.ext (ordMap_of_links e (fun i u v x y => and_congr (by rw [h.sites]) (h.joins i u v x y)) q)

theorem Spanned.rename [∀ i, Fintype (U i)] [∀ i, Fintype (U' i)] {R : Chart U} {R' : Chart U'} {e} (h : R.Renames R' e) {Λ : ∀ i, Set (α → U' i → Cl)} :
    Spanned R (fun i => (fun v a => v a ∘ e i) '' Λ i) s ↔ Spanned R' Λ s := by
  refine forall_congr' fun A => ?_
  rw [← (Equiv.piCongrRight fun _ : α => Equiv.piCongrRight fun i => (Matrix.reindex (α := Cl) (e i) (e i)).symm).forall_congr_right]
  refine forall_congr' fun q => imp_congr (forall₂_congr fun a _ => ⟨fun o => ?_, fun o => o.submatrix _ _⟩) (imp_congr ?_ ?_)
  · simpa using o.submatrix (fun i => (e i).symm) fun i => (e i).symm
  · have k (i) (v : U' i → Cl) : ‖v ∘ e i‖ ≤ 1 ↔ ‖v‖ ≤ 1 := by simp [pi_norm_le_iff_of_nonneg, (e i).surjective.forall]
    refine eventually_congr (.of_forall fun i => Set.forall_mem_image.trans (forall₂_congr fun v _ => ?_))
    rw [← k]; congr! 2; ext; simp [submatrix_mulVec_equiv, comp_def]
  · simp only [← ordOp_renames h]; rfl

theorem chart_one_pi {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → σ → Type} [∀ a i, DecidableEq (V a i)] {R : ∀ a, Chart (V a)} (d)
    (o : ∀ a, ordOp K (R a) (fun _ => 1) = 1) : ordOp K (.pi R d) (fun _ => 1) = 1 := by
  obtain _ | ⟨⟨a⟩⟩ := isEmpty_or_nonempty ι
  · have h : (Chart.pi R d).Renames (.unit σ) fun _ => .ofUnique _ _ := ⟨by simp, fun _ _ _ _ _ => by
      rw [Chart.joins_pi]; exact iff_of_true isEmptyElim ⟨(), by simp⟩⟩
    simpa only [submatrix_one_equiv, ordOp_unit] using ordOp_renames (K := K) h fun _ => 1
  · have h := ordOp_renames (K := K) (Chart.renames_pi R d a) fun _ => 1
    simp only [submatrix_one_equiv] at h
    exact h.trans (ordOp_eq_one.2 (chart_one_tens (ordOp_eq_one.1 (o a)) (ordOp_eq_one.1 (chart_one_pi (ι := {b // b ≠ a}) _ fun b => o b)) _))
termination_by Fintype.card ι
decreasing_by exact Bop.card_ne_lt a

theorem Spanned.factor {V : ι → σ → Type} [∀ a i, Fintype (V a i)] [∀ a i, DecidableEq (V a i)] {R : ∀ a, Chart (V a)} {d Λ} (h : Spanned (.pi R d) Λ s)
    (o : ∀ a, ordOp K (R a) (fun _ => 1) = 1) (a) {Λ'} (l : ∀ᶠ i in σ.𝒰, ∀ v ∈ Λ i, ∀ u, (fun n w => v n (update u a w)) ∈ (Λ' i : Set _)) :
    Spanned (R a) Λ' s := fun A q p t => by
  refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun n m => ?_)) (h A (fun n i => piMat (Pi.mulSingle a (q n i))) (fun n m => ?_) ?_)
  · simp only [piMat_mulSingle]
    rw [ordOp_renames (Chart.renames_pi R d a) fun i => q n i ⊗ₖ 1, ordOp_kronecker_one (ordOp_eq_one.1 (chart_one_pi _ fun b => o _)) _ (p n m)]
  · simp only [piMat_mulSingle]; exact ((p n m).kronecker .one).submatrix _ _
  · filter_upwards [l, t] with i l t v m
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun u => ?_
    simpa [piMat_mulSingle_mulVec] using (norm_le_pi_norm _ (u a)).trans (t _ (l v m u))

theorem Spanned.pi {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → σ → Type} [∀ a i, Fintype (V a i)] {R : ∀ a, Chart (V a)} (d) {S : ι → Set Site}
    (k : Pairwise fun a b => Disjoint (S a) (S b)) (l : ∀ a, ↑(R a).sites ⊆ S a) {s : ι → α → Bop K} (o : ∀ a n, (s a n).On (S a))
    {Λ : ∀ a i, Set (α → V a i → Cl)} (c : ∀ a n, ∃ 𝕜 : Coef, ∀ i, ∀ v ∈ Λ a i, ∀ u, v n u ∈ 𝕜) (h : ∀ a, Spanned (R a) (Λ a) (s a)) :
    Spanned (.pi R d) (fun i => {w | ∃ v : ∀ a, α → V a i → Cl, (∀ a, v a ∈ Λ a i) ∧ w = fun n u => ∏ a, v a n (u a)}) fun n => .prod .univ (s · n) := by
  obtain _ | ⟨⟨a⟩⟩ := isEmpty_or_nonempty ι
  · classical
    simp only [Finset.univ_eq_empty, Bop.prod_empty]
    rw [← chart_one_pi d isEmptyElim]
    exact .of_ordinary (y := fun _ _ => 1) (fun _ => .one) (.of_forall fun i w => ⟨isEmptyElim, isEmptyElim, by ext _ u; rw [Subsingleton.elim u w, one_apply_eq]; rfl⟩)
  have H := Spanned.pi (ι := {b // b ≠ a}) (d.comp_of_injective Subtype.val_injective) (k.comp_of_injective Subtype.val_injective) (l ·) (o ·) (c ·) (h ·)
  have n : S a ⊆ (↑(Chart.others R d a).sites)ᶜ := Disjoint.subset_compl_right (by simpa using fun b n => (k (Ne.symm n)).mono_right (l b))
  have H := Spanned.mul (h a) H (Chart.disjoint_others R d a) (fun x => (o a x).mono n) fun n => by
      choose 𝕜 c using (c · n)
      refine ⟨Finset.univ.sup 𝕜, .of_forall ?_⟩
      rintro i _ ⟨v, m, rfl⟩ u
      exact prod_mem fun b _ => Finset.le_sup (f := 𝕜) (Finset.mem_univ b.1) (c b i _ (m b) _)
  simp only [Bop.prod_split k (o · _) a]
  refine ((Spanned.rename (Chart.renames_pi R d a)).2 (H.comp (Λ' := fun i => (fun (v : α × α → _) n => v (n, n)) '' _) (fun n => (n, n))
    (.of_forall fun i v => Set.mem_image_of_mem _))).mono (.of_forall ?_)
  rintro i _ ⟨_, ⟨_, ⟨v, m, _, ⟨w, n, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨x, e⟩ := (Equiv.piSplitAt a fun a => α → V a i → Cl).surjective (v, w)
  cases e
  exact ⟨x, fun b => by obtain rfl | e := eq_or_ne b a; exacts [m, n ⟨b, e⟩], by ext; exact (Fintype.prod_eq_mul_prod_subtype_ne (fun a => x a _ _) a).symm⟩
termination_by Fintype.card ι
decreasing_by exact Bop.card_ne_lt a

end SteinbergRankThree
