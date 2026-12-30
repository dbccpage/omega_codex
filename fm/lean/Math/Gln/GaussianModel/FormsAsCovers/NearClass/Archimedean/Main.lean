import Gln.GaussianModel.FormsAsCovers.NearClass.Archimedean.NormBound

namespace FormsAsCovers.Near.Arch

open Tests Space Sheaves Filter Topology Finset Infinity Infinity.Norm Setup
open MvPolynomial (X rename)

noncomputable section

variable {P Λ : Type} [PseudoMetricSpace Λ] {Y : Space P} {k : ℕ} {z W D e m ξ η : P → ℝ} {α β : Fin k → P → ℝ} {g : P → Λ} {Θ : Poly P}

variable (Y z W D e m g) in
structure Translates where
  φ : ℕ → P ≃ P
  (c r : ℕ → ℝ)
  w : ℕ → Weight Λ
  symmetry (i) : IsSymmetry Y z W (φ i)
  fixed (i) : D ∘ φ i = D
  one_le (i) : 1 ≤ r i
  abs_le (i x) : |w i x| ≤ 1
  band (i p) : 0 < e p → w i (g p) ≠ 0 → W p ≤ e p + m p
  div (i) : weigh g (w i) (D ⊓ e) ∈ Y.Div
  rapid (q : ℕ) : Summable fun i => |c i| * r i ^ q

def Translates.patches (π : Translates Y z W D e m g) (Θ : Poly P) : Patches P :=
  ⟨π.c, π.r, fun i p => π.w i (g (π.φ i p)), fun i => e ∘ π.φ i, fun i => (e ⊓ m) ∘ π.φ i, fun i => rename (· ∘ π.φ i) Θ⟩

theorem Translates.weigh_eq (π : Translates Y z W D e m g) (Θ i) : weigh g (π.w i) (D ⊓ e) ∘ π.φ i = (π.patches Θ).w i * (D ⊓ (π.patches Θ).e i) :=
  congr((π.patches Θ).w i * ($(π.fixed i) ⊓ (π.patches Θ).e i))

theorem Translates.cycle (π : Translates Y z W D e m g) (Θ i) : (π.patches Θ).cycle D i = rename (· ∘ π.φ i) (patchClass Θ D e g (π.w i)) := by
  rw [patchClass, map_mul, MvPolynomial.rename_X, π.weigh_eq Θ]; rfl

theorem le_large {L K a s : ℝ} (_ : 0 ≤ L) (_ : 0 ≤ K) (_ : 0 ≤ a) (_ : 0 ≤ s) : letI x := (1 + L + K * (2 * L + 4)) * (1 + a) * s
    L * s ≤ x ∧ s ≤ x ∧ K * (2 * s) ≤ x ∧ K * (s * L * (1 + a + 1) + 4 * s) ≤ x := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← sub_nonneg] <;> ring_nf <;> positivity

set_option maxHeartbeats 800000 in
theorem exists_near (tube : IsTube Y z W D e m g ξ η α β) (thom : IsThom Y k z ξ η Θ) (h : IsBand Y z W) (C : ℕ) (K : ℝ) :
    ∃ H ∈ Y.Convex, ∀ F : Setup Y, F.z = z → F.C = C → ∀ {n d : ℕ} {κ : Type} [Fintype κ] {A : Norm.Atlas n F.toFibre} {τ} {u : κ → P → ℝ}
      (π : Translates Y z W D e m g), τ ∈ Y.Div → W ≤ τ → D ∈ F.Tame → (∀ k, u k ∈ F.Tame) →
      (∀ i, π.r i • F.H - H ∘ π.φ i ∈ Y.Convex ∧ F.Dom (π.r i) (weigh g (π.w i) (D ⊓ e) ∘ π.φ i)) →
      Expansion A d τ W D u (π.patches Θ) → ∃ B ζ, IsNear F τ W D u (π.patches Θ) K B ζ := by
  obtain ⟨B, pB, H, cH, patch⟩ := tube.deepNorm_moved thom h C K
  obtain ⟨γ, eq⟩ := thom.exists_eq tube.edge.left.div tube.edge.right.div
  obtain ⟨N, v, -, γ, rfl⟩ := γ.exists_fin_rename
  choose J dJ using fun j => exists_dominates (v j).2
  have cJ (s : Finset _) := Y.Convex.sum_mem (t := s) fun j _ => (dJ j).convex
  refine ⟨H + ∑ j, J j, add_mem cH (cJ _), ?_⟩
  rintro F rfl rfl n d κ _ A τ u π dτ depth tame base dom E
  obtain ⟨R, pR, q, bounded⟩ := exists_bounded (F := F) γ
  have := local_to_sheaf_const_pos F; have := F.one_le
  have big i : π.r i ≤ (R + 1) * π.r i ^ (q + 1) := by have := π.one_le i; grw [← show 0 ≤ R from pR]; simpa using le_self_pow₀ this (by simp)
  have t : Tidy F τ W D u (π.patches Θ) fun i => (R + 1) * π.r i ^ (q + 1) := by
    refine ⟨h.dW, depth, tube.nonneg, tube.le, tame, base, fun i _ => π.abs_le i _,
      fun i => ⟨fun p => (le_min_iff.1 (tube.edge.nonneg (π.φ i p))).1, fun p => min_le_left ..⟩, π.one_le, big, fun i => π.weigh_eq Θ i ▸ (dom i).2, fun i => ?_,
      ((π.rapid (q + 2)).mul_left (R + 1)).congr fun i => by simp only [Translates.patches]; ring⟩
    have one := π.one_le i
    simp only [Translates.patches, ← eq, MvPolynomial.rename_rename]
    refine (bounded _ _ one fun j => ?_).mono (by gcongr <;> simp)
    have x := (dJ j).mono (H' := H + ∑ j, J j) (by rw [add_sub_assoc, ← sum_erase_eq_sub (mem_univ j)]; exact add_mem cH (cJ _))
    exact Dominates.mono ⟨((π.symmetry i).convex _).2 x.1, ((π.symmetry i).convex _).2 x.2⟩ (dom i).1
  refine E.exists_near t h dτ (b := fun i => B * (π.r i * F.R) ^ (1 + (k - 1)) * ((1 + fee F + |K| * (2 * fee F + 4)) * ((R + 1) * π.r i ^ (q + 1))))
    (fun i => by have := π.one_le i; positivity)
    (((π.rapid (1 + (k - 1) + (q + 1))).mul_left (B * F.R ^ (1 + (k - 1)) * (1 + fee F + |K| * (2 * fee F + 4)) * (R + 1))).congr fun i => by
      simp only [Translates.patches]; ring) fun i => ?_
  have one := π.one_le i
  filter_upwards [E.deepNorm (K := K) t h dτ ((π.symmetry i).div tube.edge.div), price_eventually_theory_constants_eq F, F.fits, Arch.eventually_dom (dom i).2 (by positivity),
    F.rich (eventually_nef (add_mem (dom i).1 (((π.symmetry i).convex _).2 (cJ univ)))),
    F.rich (patch _ W _ (π.symmetry i) h.concave (π.abs_le i) (π.band i) (π.div i) _ (one_le_mul_of_one_le_of_one_le one F.one_le))]
    with T deep price fits dom nef patch s long
  obtain ⟨edge, cycle⟩ := deep s long
  have ps := long.pos; have pK := long.rules.pos
  rw [(π.symmetry i).band, π.fixed] at patch
  rw [π.cycle] at cycle ⊢
  rw [mul_assoc _ _ s, abs_of_pos pK]
  obtain ⟨a, pa, ea⟩ := exists_nonneg_add_of_le (one.trans (big i))
  rw [← ea] at cycle ⊢
  have up : fee F * s ≤ _ ∧ _ := le_large (local_to_sheaf_const_pos F).le pK.le pa ps.le
  refine patch long.rules ?_ dom _ (ps.trans_le up.2.1) (long.fibre.mono up.2.1)
    (DeepNorm.mono (.of_forall fun _ c χ x M _ => ((isTest_of_dom thick_top x ps long.point).le trivial).trans_eq (by rw [price.1]; ring)) up.1)
    (edge.mono up.2.2.1) (cycle.mono up.2.2.2)
  convert add_mem nef (T.Nef.smul_mem (zero_le_one.trans one) fits.nef) using 1
  ext; simp; ring

end
end FormsAsCovers.Near.Arch
