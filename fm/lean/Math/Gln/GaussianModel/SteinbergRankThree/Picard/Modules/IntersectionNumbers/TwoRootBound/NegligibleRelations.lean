import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.Defs
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RootModule.ChainRank
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.TightSubspaces

namespace SteinbergRankThree.Picard.Modules.Lower

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω]

section

variable {V : Hodge.Variety Ω} {𝓕 : Family V} {κ ω : ℕ → ℝ} {N A B K : ℕ → Ω.Sub Unit} {Λ : ℝ}

theorem tempered_quot (t : 𝓕.Tempered κ N A) (b : ∀ n, V.field (B n)) (l : A ≤ B) : 𝓕.Tempered κ N B := by
  simpa using t.image (f := fun _ => .ofMat 1) (fun _ => show V.const.toClass.HasMap _ by simp) b fun n => by simpa using inf_le_right.trans (l n)

theorem eventually_le_excess_of_lt_dimOf (h : 𝓕.Filled κ ω N A) (t : 𝓕.Tempered κ N A) (p : ∀ n, 0 < ω n) (b : ∀ n, V.field (B n)) (l : A ≤ B) (k : ∀ n, V.const (K n))
    (z : 𝓕.Little κ fun n => exc (K n) (B n)) {c} (lt : c < 𝓕.dimOf κ N B) : ∀ᶠ n in 𝓕.𝒰, c * (ω n * κ n) ≤ exc (N n) (K n) := by
  have i := t.inside.inf k
  have d := t.dimOf_image_add_le (f := fun _ => .ofMat 1) .one (tempered_quot t b l) ⟨by simp, by simp, by simpa⟩ t.inside i
    fun ε e => (z ε e).mono fun n => (excess_mono₃ (by simp) le_rfl).trans
  simp at d
  filter_upwards [h.little_dim_sub_excess t (.of_forall p) i _ (sub_pos.2 lt)] with n h
  simp only [Pi.inf_apply, Hulls.excess_self_inf₃, Pi.mul_apply] at h
  nlinarith [mul_pos (p n) (t.pos n)]

end

variable {G : HaarGroup} {P : Type} [MulAction G P] {T T' R R' : Frame Ω G P} {N N' A Z Z' J : Ω.Sub Unit} {Q Q' : Set Site} {β ψ φ γ : Profile G} {x : P}

variable (f : Four T T' (R.sites ∪ Q) (R'.sites ∪ Q')) (d : Disjoint R.sites Q) (n : On Q N) (n' : On Q' N') (z : On (R.sites ∪ Q) Z) (z' : On (R'.sites ∪ Q') Z')
include f d n n' z z'

theorem number_eq (d' : Disjoint R'.sites Q') (l : Z ≤ N) (l' : Z' ≤ R'.space ⊓ N') :
    exc (R.space ⊓ N ⊓ (T.space ⊓ T'.space ⊓ (R'.space ⊓ N'))) (T.D T' ψ ⊔ (R'.D T' β ⊔ Z') ⊔ (R.D T β ⊓ N ⊔ Z ⊓ T.space) ⊓ (T'.space ⊓ (R'.space ⊓ N'))) =
      exc (T.space ⊓ T'.space ⊓ (R.space ⊓ N ⊓ (R'.space ⊓ N'))) (T.D T' ψ ⊔ (R.D T β ⊔ Z ⊔ (R'.D T' β ⊔ Z'))) := by
  obtain ⟨_, _, _, _, -, -⟩ := f
  obtain ⟨l₁, l₂⟩ := le_inf_iff.1 l'
  have := T.on_space; have := T'.on_space; have := R'.on_space; have := T.on_D T' ψ; have := R.on_D T β; have := R'.on_D T' β
  rw [← inf_assoc (_ ⊔ _), ← inf_assoc ((_ ⊔ _) ⊓ _),
    exc_sup_inf_of_indep Z' (T.D T' ψ ⊔ R'.D T' β) (by order) (by ac_rfl) l₂ (by sites) (by sites),
    exc_sup_inf_of_indep _ _ (by order) (sup_comm ..) (by simpa) (by sites) (by sites),
    exc_sup_inf_of_indep _ _ (by order) (sup_assoc ..).symm (by simp) (by sites) (by sites), ← sup_assoc _ (_ ⊓ N),
    exc_sup_inf_of_indep (T.D T' ψ ⊔ R.D T β ⊓ N) _ (by order) (sup_right_comm ..) (by simp [inf_le_of_left_le]) (by sites) (by sites), sup_right_comm _ _ Z,
    exc_sup_inf_of_indep _ _ (by order) (sup_comm ..) l (by sites) (by sites)]
  congr 1 <;> ac_rfl

theorem share_le (a : On Q A) (i : InGraphs β γ φ) (l : φ ≤ β) (j : T.K x β ⊔ T.D T' ψ ⊔ (R'.D T' β ⊔ Z') ≤ J) :
    exc (T.D T' ψ ⊔ (R'.D T' β ⊔ Z') ⊔ (R.D T β ⊓ N ⊔ Z ⊓ T.space) ⊓ (T'.space ⊓ (R'.space ⊓ N'))) (R.K x γ ⊔ A ⊔ J) ≤
      (exc R.space (R.K x γ) * (T.unit * (β.area - φ.area)) * exc N A + exc Z (R.K x γ ⊔ A) * rk T.space) * (exc (R'.space ⊓ N') Z' * rk T'.space) := by
  obtain ⟨_, _, _, _, -, -⟩ := f
  have := T.on_space; have := T'.on_space; have := R'.on_space; have := R.on_D T β; have := R.on_K x γ; have := T.on_K x β
  have h : exc (R.D T β) (R.K x γ ⊔ T.K x β) ≤ exc R.space (R.K x γ) * (T.unit * (β.area - φ.area)) := by
    grw [R.D_le_box T x i, Frame.box, excess_sup_le₂, excess_eq_zero₂.2 (inf_le_left.trans le_sup_left), zero_add,
      excess_inf_sup_of_on_compl₂ R.on_space (R.on_K ..) (by sites [T.on_K x φ]) (by sites)]
    exact mul_le_mul_of_nonneg_left (T.exc_le x l) (exc_nonneg ..)
  simp only [sup_le_iff] at j
  grw [excess_sup_le₂, excess_eq_zero₂.2 (le_sup_of_le_right (by simp [j])), zero_add]
  refine (excess_mono₃ (d := R.K x γ ⊔ T.K x β ⊔ A ⊔ Z') le_rfl (by order)).trans ?_
  rw [excess_inf_sup_of_on_compl₂ (S := T.sites ∪ (R.sites ∪ Q)) (by sites) (by sites) (by sites) (by sites), inf_comm T'.space, excess_inf_eq_mul_rk₂ (by sites) z' (by sites),
    ← excess_inf_eq_mul_rk₂ z (by sites) (by sites)]
  refine mul_le_mul_of_nonneg_right ((excess_sup_le₂ ..).trans (add_le_add ?_ (excess_mono₃ le_rfl (by order)))) (mul_nonneg (exc_nonneg ..) T'.rk_pos.le)
  rw [excess_inf_sup_of_on_compl₂ (S := R.sites ∪ T.sites) (by sites) (by sites) (by sites) (by sites)]
  exact mul_le_mul_of_nonneg_right h (exc_nonneg ..)

end SteinbergRankThree.Picard.Modules.Lower
