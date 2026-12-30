import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.ProductCharts
import Gln.GaussianModel.SteinbergRankThree.Lamination.Defs

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Matrix Function Set
open scoped Kronecker Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V W Y : σ → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (W i)]
  [∀ i, Fintype (Y i)] {κ α : Type} {R : Chart V} {S T : Set Site} {M M' : ∀ i, Set (κ → Matrix (V i) (V i) Cl)} {c c' : κ → Bop K}

namespace Mixes

theorem mono (h : Mixes R S M c) (l : S ⊆ T) (m : ∀ i, M i ⊆ M' i) : Mixes R T M' c := fun _ _ _ R' d _ z _ _ k s =>
  (h R' d z (k.mono_left l) s).mono (.of_forall fun i => image2_subset_right (m i))

theorem comp (h : Mixes R S M c) (e : α → κ) : Mixes R S (fun i => (· ∘ e) '' M i) fun a => c (e a) := fun _ _ _ R' d _ z _ _ k s => by
  simp only [image2_image_left]; exact h R' d (e ∘ z) k s

theorem one [∀ i, DecidableEq (V i)] (m : ∀ i, 1 ∈ M i) : Mixes R S M fun _ => (1 : Bop K) := fun _ _ _ R' d _ z _ _ k s => by
  simp only [one_mul]; exact s.mono (.of_forall fun i v h => ⟨1, m i, v, h, by simp⟩)

theorem mul (h : Mixes R S M c) (k : Mixes R S M' c') : Mixes R S (fun i => M i * M' i) fun z => c z * c' z := fun _ _ _ R' d _ z _ _ e s => by
  simp only [mul_assoc]
  refine (h R' d z e (k R' d z e s)).mono (.of_forall ?_)
  rintro i _ ⟨m, a, _, ⟨n, b, v, c, rfl⟩, rfl⟩
  exact ⟨_, mul_mem_mul a b, v, c, by simp [← mul_kronecker_mul]⟩

theorem mul_const (h : Mixes R S M c) {x : Bop K} (o : x.On T) (d : Disjoint T R.sites) (n : ‖x‖ ≤ 1) : Mixes R (S ∪ T) M fun z => c z * x :=
  fun _ _ _ R' e _ z _ _ k s => by
    rw [disjoint_union_left] at k
    simp only [mul_assoc]
    exact h R' e z k.1 (s.mul_left n (o.mono (Disjoint.subset_compl_right (by simp [d, k.2]))))

theorem ord_mul (h : Mixes R S M c) {q : κ → ∀ i, Matrix (V i) (V i) Cl} (o : ∀ z, Ordinary (q z)) :
    Mixes R S (fun i => (fun m z => q z i * m z) '' M i) fun z => ordOp K R (q z) * c z := fun _ _ _ R' d _ z _ _ k s A p a t => by
  classical
  refine le_of_eq_of_le (congrArg _ (Finset.sum_congr rfl fun n m => ?_))
    (h R' d z k s A (fun n i => p n i * q (z n) i ⊗ₖ 1) (fun n m => (a n m).mul ((o _).kronecker .one)) (t.mono ?_))
  · have e : ordOp K (R.tens R' d) (fun _ => 1) * ordOp K R (q (z n)) = ordOp K (R.tens R' d) fun i => q (z n) i ⊗ₖ 1 := by
      simp only [← one_kronecker_one]
      rw [ordOp_kronecker R R' d, ordOp_kronecker R R' d (o _), mul_assoc, ← commute_ordOp R R' d, ← mul_assoc, ordOp_one_mul]
    rw [ordOp_mul _ (a n m) ((o _).kronecker .one), ← e]; simp [← mul_assoc]
  · rintro i t _ ⟨m, b, v, c, rfl⟩
    simpa [mul_assoc, ← mul_kronecker_mul] using t _ ⟨_, ⟨m, b, rfl⟩, v, c, rfl⟩

theorem perm (h : Mixes R S M c) (g : Equiv.Perm Site) : Mixes (R.move g) (g '' S) M fun z => g • c z := fun _ _ _ R' d α z Λ s k l => by
  have d' : Disjoint R.sites (R'.move g⁻¹).sites := by simpa [Finset.image_image] using (Finset.disjoint_image g.symm.injective).2 d
  have e : ((R.move g).tens R' d).Renames ((R.tens _ d').move g) fun _ => .refl _ :=
    ⟨by simp [Finset.image_union, Finset.image_image], fun i u v x y => by simp [Chart.joins_tens, Chart.joins_move]⟩
  have e (Λ) (s : _ → Bop K) := Spanned.rename e (α := α) (Λ := Λ) (s := s)
  simp only [Equiv.coe_refl, comp_id, image_id'] at e
  have := h _ d' z (Λ := Λ) (s := (g⁻¹ • s ·)) (by simpa using (disjoint_image_iff g.symm.injective).2 k) fun A q o t => by
    rw [← Bop.norm_perm g]; simpa only [Finset.smul_sum, smul_mul', smul_inv_smul, perm_ordOp] using (e ..).1 l A q o t
  simpa only [e, smul_mul', smul_inv_smul] using this.perm g

theorem extend [∀ i, DecidableEq (W i)] (h : Mixes R S M c) {R₂ : Chart W} {Q : Chart Y} {d e} (r : Q.Renames (R.tens R₂ d) e) (k : Disjoint S R₂.sites) :
    Mixes Q S (fun i => (fun m z => (m z ⊗ₖ 1).submatrix (e i) (e i)) '' M i) c := fun U _ _ R' d' _ z Λ s k' l => by
  have d₂ := Finset.disjoint_union_left.1 (r.sites ▸ d')
  have d₃ : Disjoint R.sites (R₂.tens R' d₂.2).sites := Finset.disjoint_union_right.2 ⟨d, d₂.1⟩
  let f (i) := ((e i).prodCongr (.refl (U i))).trans (.prodAssoc ..)
  have r' : (Q.tens R' d').Renames (R.tens _ d₃) f := ⟨by simp [r.sites], fun i u v x y => by simp [f, Chart.joins_tens, r.joins, and_assoc]⟩
  have l := (Spanned.rename r' (Λ := fun i => (fun v a => v a ∘ (f i).symm) '' Λ i)).1 (by simpa [image_image, comp_def] using l)
  refine ((Spanned.rename r').2 (h _ d₃ z (by simp [k, k']) l)).mono (.of_forall ?_)
  rintro i _ ⟨_, ⟨m, a, _, ⟨v, b, rfl⟩, rfl⟩, rfl⟩
  refine ⟨_, ⟨m, a, rfl⟩, v, b, funext fun n => ?_⟩
  simp only [← submatrix_mulVec_equiv, ← one_kronecker_one]
  congr; ext; exact mul_assoc ..

theorem apply (h : Mixes R S M c) (z : α → κ) {Λ s} (l : Spanned R Λ s) :
    Spanned R (fun i => image2 (fun m v a => m (z a) *ᵥ v a) (M i) (Λ i)) fun a => c (z a) * s a := by
  have r : (R.tens (.unit σ) (by simp)).Renames R fun _ => .prodPUnit _ :=
    ⟨by simp, fun i u v x y => Chart.joins_tens.trans (and_iff_left ⟨(), by simp⟩)⟩
  refine (Spanned.rename r).1 ((h _ _ z (by simp) ((Spanned.rename r).2 l)).mono (.of_forall ?_))
  rintro i _ ⟨m, a, _, ⟨v, b, rfl⟩, rfl⟩
  exact ⟨_, ⟨m, a, v, b, rfl⟩, by ext; simp [mulVec, dotProduct, Fintype.sum_prod_type]⟩

theorem pi {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → σ → Type} [∀ a i, Fintype (V a i)] [∀ a i, DecidableEq (V a i)] {R : ∀ a, Chart (V a)} (d)
    {S : ι → Set Site} (k : Pairwise fun a b => Disjoint (S a) (R b).sites) {M} {c : ι → κ → Bop K} (h : ∀ a, Mixes (R a) (S a) (M a) (c a)) :
    Mixes (.pi R d) (⋃ a, S a) (fun i => {n | ∃ m : ∀ a, κ → _, (∀ a, m a ∈ (M : ∀ a i, Set (κ → Matrix (V a i) (V a i) Cl)) a i) ∧
      n = fun z => piMat (m · z)}) fun z => .prod .univ (c · z) := by
  have H (F : List ι) (n : F.Nodup) : Mixes (.pi R d) (⋃ a, S a)
      (fun i => {n | ∃ m : ∀ a, κ → _, (∀ a ∈ F, m a ∈ M a i) ∧ (∀ a ∉ F, m a = 1) ∧ n = fun z => piMat (m · z)}) fun z => (F.map (c · z)).prod := by
    induction F with
    | nil => exact one fun i => ⟨1, by simp, by simp, funext fun _ => (map_one _).symm⟩
    | cons a F ih =>
      rw [List.nodup_cons] at n
      refine ((((h a).extend (Chart.renames_pi R d a) (by simpa using fun b n => k (Ne.symm n))).mono (subset_iUnion S a) fun _ => le_rfl).mul
        (ih n.2)).mono le_rfl ?_
      rintro i _ ⟨_, ⟨p, b, rfl⟩, _, ⟨m, x, y, rfl⟩, rfl⟩
      refine ⟨update m a p, (forall_update_iff _ fun b q => b ∈ a :: F → q ∈ M b i).2 (by grind), fun b h => ?_, funext fun z => ?_⟩
      · rw [update_of_ne (by grind)]; grind
      · dsimp only [Pi.mul_apply]
        rw [← piMat_mulSingle (V := (V · i)), ← map_mul]
        refine congrArg piMat (funext fun b => ?_); obtain rfl | e := eq_or_ne b a <;> simp [*]
  exact (H _ (Finset.nodup_toList _)).mono le_rfl fun i _ ⟨m, a, _, e⟩ => ⟨m, by simpa using a, e⟩

end Mixes

theorem Label.lies {P Γ H : Type} [Leaf P] [TopologicalSpace H] [MeasureTheory.MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] (L : Label K P Γ H)
    (γ : Γ) {κ : Type} (R) {Λ : σ → Set (κ → P → Cl)} {s}
    (h : ∀ᶠ i in σ.𝒰, ∀ v ∈ Λ i, (∀ k, ∃ 𝕜, IsFn 𝕜 (v k)) ∧ ∀ f ∈ Integral ⊥ (region P R), (fun k => f * v k) ∈ Λ i) (l : L.Lies Λ s) :
    L.Lies (fun i => (fun v k z => v k (γ⁻¹ • z)) '' Λ i) fun k z => L.move γ (γ⁻¹ • z) * s k (γ⁻¹ • z) := by
  refine Spanned.comp ((L.tame γ R).apply Prod.snd l) (Prod.map id (γ⁻¹ • ·)) (h.mono ?_)
  rintro i h _ ⟨m, ⟨f, o, e⟩, _, ⟨v, n, rfl⟩, rfl⟩
  refine ⟨_, ⟨_, (h v n).2 f o, rfl⟩, funext fun p => ?_⟩
  obtain ⟨𝕜, k⟩ := (h v n).1 p.1
  simpa using (e 𝕜 _ k (γ⁻¹ • p.2)).symm

end SteinbergRankThree.Lam
