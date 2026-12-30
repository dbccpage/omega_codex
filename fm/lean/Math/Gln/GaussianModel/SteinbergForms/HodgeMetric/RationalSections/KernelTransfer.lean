import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.ConstantLattices
import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.RationalBasis

noncomputable section

namespace SteinbergForms.Cover.Rational
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Lin.Sub Filling
open SteinbergRankThree (Bop)

variable {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Finite ι] {X M U₁ U₂ : K.Mod ι} {R : K.Sub ι} {ν δ ε t : ℝ}

theorem gens_trans (X M N : K.Mod ι) (A : K.Sub ι) (w : X ⊔ M ≲ ball 0 := by within) : gens X (N ⊔ sub A) ≤ gens X (M ⊔ sub A) + gens M (N ⊔ sub A) := by
  grw [gens_triangle X (M ⊔ sub A) (N ⊔ sub A), ← gens_sup (M ⊔ sub A), sup_assoc, sup_of_le_right (le_sup_right : sub A ≤ N ⊔ sub A), gens_sup]

theorem gens_twist_sub (t) (X M : K.Mod ι) (A : K.Sub ι) : gens (twist t X) (twist t M ⊔ sub A) = gens X (M ⊔ sub A) := by
  rw [← gens_twist t X, Hom.map_sup, twist_sub]

theorem excess_le_generators (X M : K.Mod ι) (w : X ≲ ball 0 := by within) : exc (span X) (span M) ≤ gens X M := by
  grw [← one_mul (exc ..), ← Pure.len_sup_sub one_pos X _ w, sup_comm, len_sup_twist_le _ _ zero_le_one, one_mul]; exact gens_anti _ (le_sub_span M)

def HasFewGenerators (w : Weight P) (R : K.Sub ι) (Z : P → K.Sub ι) (ν δ : ℝ) : Prop :=
  ∀ U, U ≲ lat R → ∃ U' ≤ U, rk (span U') ≤ ν ∧ (w fun y => gens U (U' ⊔ sub (Z y))) ≤ δ

variable [SteinbergRankThree.Datum]

theorem exists_bop_val_eq {f : K.Map Unit Unit} (h : f.act (ball 0) ≲ ball 0) : ∃ p : Bop K, Bop.val p = f := by
  obtain ⟨a, rfl⟩ := FilledFibreForms.exists_toMap h; exact ⟨a () (), by ext; simp [Bop.toMap_apply]⟩

theorem exists_lattice {M : K.Mod Unit} (h : M ≲ ball 0) : ∃ p : Bop K, p.lattice = M := by
  obtain ⟨f, rfl⟩ := FilledFibreForms.exists_act_ball h; obtain ⟨p, rfl⟩ := exists_bop_val_eq h; exact ⟨p, rfl⟩

variable {Y : Fibre n K} {v v' : Y.Vertex} {Z Z' : Y.Pt → K.Sub ι}

theorem HasFewGenerators.transfer (h : HasFewGenerators v.mean R Z ν δ) (h' : HasFewGenerators v'.mean R Z' ν δ) (u₁ : U₁ ≲ lat R) (u₂ : U₂ ≲ lat R) (thin : 3 * ν ≤ 1) (p : 0 ≤ ε) (onto : ∀ y, ν ≤ exc R (Z y))
    (kill : ∀ b : K.Map Unit ι, b.range ≤ R → ∃ e, 1 - v.rank e ≤ ν + δ ∧ (v.mean fun y => exc (b.image (Bop.val (e y)).range) (Z y)) ≤ δ ∧
      (v'.mean fun y => exc (b.image (Bop.val (e y)).range) (Z' y)) ≤ δ ∧
        ∀ π p q : Bop K, onList v' ((fun _ => π) * e) p q t ≤ onList v ((fun _ => π) * e) p q 0 + ε * π.rank) :
    (v'.mean fun y => gens (twist t U₁) (U₂ ⊔ sub (Z' y))) ≤ (v.mean fun y => gens U₁ (U₂ ⊔ sub (Z y))) + (6 * δ + ε * (3 * ν)) := by
  obtain ⟨V₁, l₁, r₁, g₁⟩ := h' U₁ u₁
  obtain ⟨V₂, l₂, r₂, g₂⟩ := h U₂ u₂
  obtain ⟨V₃, l₃, r₃, g₃⟩ := h (lat R) .rfl
  have w₁ : V₁ ≲ ball 0 := by within
  have w₂ : V₂ ≲ ball 0 := by within
  obtain ⟨S, s₁, s₂, s₃, le, small⟩ : ∃ S, span V₁ ≤ S ∧ span V₂ ≤ S ∧ span V₃ ≤ S ∧ S ≤ R ∧ rk S ≤ 3 * ν :=
    ⟨span V₁ ⊔ span V₂ ⊔ span V₃, by order, by order, by order, by simpa using (show V₁ ⊔ V₂ ⊔ V₃ ≲ lat R by within).span_le, by grw [rk_sup_le, rk_sup_le]; linarith⟩
  rw [span_le_iff] at s₁ s₂
  obtain ⟨b, -, basis⟩ := (split_top K).exists_basis (ι := Unit) (X := S) trivial (by simp; linarith)
  have range : b.range = S := by simpa using congr(span $basis)
  obtain ⟨π, -, fix, proj⟩ := exists_proj_act (ball 0) S
  obtain ⟨a, int, rfl⟩ := SteinbergRankThree.exists_comp_of_act_le (a := π) (b := b) (by rw [proj, basis, inf_comm, lat])
  have back {V} (l : V ≤ sub S) : b.act (a.act V) = V := by
    rw [← act_comp, act_congr (b := 1) ((span_le_iff.2 l).trans fun x m => by simpa [sub_eq_zero] using fix x m), act_one]
  obtain ⟨e, rank, k, k', list⟩ := kill b (range.trans_le le)
  obtain ⟨π, eπ⟩ := exists_bop_val_eq (f := a.comp b) (by rw [act_comp, basis]; exact ((act_mono a (lat_le_ball S)).trans int).within)
  obtain ⟨p₁, e₁⟩ := exists_lattice ((w₁.act a).trans_le int)
  obtain ⟨p₂, e₂⟩ := exists_lattice ((w₂.act a).trans_le int)
  have inS (X) : b.image X ≤ S := range ▸ b.image_mono le_top
  have same (v : Y.Vertex) (t) : onList v ((fun _ => π) * e) p₁ p₂ t = v.mean fun y => gens (twist t V₁) (V₂ ⊔ sub (b.image (Bop.val (e y)).range)) := v.mean.congr fun y => by
    rw [Pi.mul_apply, Bop.range_mul, eπ, Lin.Map.image_comp, ← act_sub a, e₁, e₂, ← act_twist, ← act_sup]
    refine (gens_act_le a _ le_rfl).antisymm ?_
    nth_rw 1 [← back (twist_le_sub.2 s₁)]
    exact gens_act_le b _ (back (sup_le s₂ (sub_le_sub_iff_le.2 (inS _)))).le
  replace list := list π p₁ p₂
  grw [same, same, twist_zero, show π.rank ≤ 3 * ν by grw [Bop.rank, eπ, Lin.Map.range, Lin.Map.image_comp, a.rk_image_le, inS, small]] at list
  have A := v'.mean.mono (f := fun y => gens (twist t U₁) (U₂ ⊔ sub (Z' y))) (g := fun y => gens U₁ (V₁ ⊔ sub (Z' y)) +
    (gens (twist t V₁) (V₂ ⊔ sub (b.image (Bop.val (e y)).range)) + exc (b.image (Bop.val (e y)).range) (Z' y))) fun y => by
      grw [gens_trans _ (twist t V₁), gens_twist_sub, ← Pure.gens_sup_sub (twist t V₁) V₂]
      exact add_le_add le_rfl (gens_anti _ (sup_le_sup_right l₂ _))
  have B := v.mean.mono (f := fun y => gens V₁ (V₂ ⊔ sub (b.image (Bop.val (e y)).range))) (g := fun y => gens U₁ (U₂ ⊔ sub (Z y)) + gens U₂ (V₂ ⊔ sub (Z y)) +
    gens (lat R) (V₃ ⊔ sub (Z y)) + exc (b.image (Bop.val (e y)).range) (Z y) + (1 - ν) - (e y).rank) fun y => by
      have a₁ := gens_sup_sub_le (X := V₁) (M := V₂) (R := S) (by within) (b.image (Bop.val (e y)).range) (Z y)
      have a₂ : gens V₁ (V₂ ⊔ sub (Z y)) ≤ _ := (gens_mono l₁ le_rfl).trans (gens_trans U₁ U₂ V₂ (Z y))
      have a₃ : exc R (S ⊔ Z y) ≤ _ := (excess_mono₃ (span_lat R).ge (by grw [Hom.map_sup, s₃, span_sub])).trans (excess_le_generators (lat R) (V₃ ⊔ sub (Z y)))
      have a₄ : exc S (b.image (Bop.val (e y)).range) ≤ 1 - (e y).rank := range ▸ (b.excess_image_le₄ ..).trans (by simp [excess_of_ge₂, Bop.rank])
      have a₅ := (onto y).trans (excess_triangle₄ R (S ⊔ Z y) (Z y))
      rw [excess_eq_rank_sub_rank_inf₂, inf_right_comm, inf_eq_right.2 (inS _)] at a₁
      rw [excess_of_ge₂ (inS _)] at a₄
      rw [excess_of_ge₂ le_sup_right] at a₅
      rw [excess_eq_rank_sub_rank_inf₂]; linarith [rk_sup_add_inf S (Z y)]
  simp only [Weight.map_add, Weight.map_sub, Weight.const, Weight.IsMean.mass_eq] at A B
  unfold Frames.List.rank at rank; linarith

end SteinbergForms.Cover.Rational
