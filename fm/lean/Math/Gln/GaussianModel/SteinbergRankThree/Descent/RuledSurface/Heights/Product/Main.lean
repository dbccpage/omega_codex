import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Product.SingleSlopeSubbundle

noncomputable section
namespace SteinbergRankThree.Descent.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology RankTwoForms.Slopes
variable {L : Lin} [Tensor L] [Complete L] [Degrees L] {k : SubField L} [Plenty k] {ι κ : Type} [Finite ι] [Finite κ] {Y Y' : L.Sub ι} {Z Z' : L.Sub κ}
  {a b c : ℝ} {R : Set Site}

namespace Padded
variable (H : Padded k)
include H

theorem ge_tens_of_bounded (h : IsSubbundlePair Y' Y) (h' : IsSubbundlePair Z' Z) (o' : On R Y') (o : On R Y) (p' : On Rᶜ Z') (p : On Rᶜ Z) (g : SlopesGe 0 Y' Y a)
    (g₀ : SlopesGe 0 ⊥ Z' b) (g' : SlopesGe 0 Z' Z c) : SlopesGe 0 (Y'.tens Z ⊔ Y.tens Z') (Y.tens Z) (a + c) := slopesGe_zero.2 fun X x lo hi => by
  have := H.invariant
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨δ, d, d₁⟩ := exists_small (small (ε := ε) (5 * · * (ht (Y.tens Z) + (rk (Y.tens Z) - rk X))))
  obtain ⟨w, w0, w₁, w₂, w₃⟩ := ((eventually_ge_atTop 1).and <| (eventually_ge_atTop (c - b)).and <| (eventually_ge_atTop c).and (eventually_ge_atTop (a + c))).exists
  obtain ⟨T, cT, tX, tY', tY, tZ', tZ⟩ := Site.exists_large ((eventually_on X).and <| (eventually_on Y').and <| (eventually_on Y).and <|
    (eventually_on Z').and (eventually_on Z))
  obtain ⟨K, bK, oK, gK, hK⟩ : ∃ K : L.Sub Unit, Bdl K ∧ On Tᶜ K ∧ SlopesGe 0 ⊥ K (-(w + 2 * δ)) ∧ w - 3 * δ ≤ ht K := by
    obtain ⟨K, b, g, h⟩ := H.exists_knife (one_pos.trans_le w0) d
    obtain ⟨σ, o⟩ := exists_on_compl cT K
    exact ⟨_, (subbundle_perm_iff σ).2 b, o, by simpa only [Lax.map_bot] using (alike_perm σ (subquotient_bot_of_bdl b)).ge g, by rwa [ht_perm σ b]⟩
  have rK : 1 - 5 * δ ≤ rk K := by
    have := slopesGe_zero.1 gK ⊥ (Class.bot _) le_rfl bot_le
    rw [rk_bot, ht_bot] at this
    nlinarith only [this, hK, w0, d, rk_le_one K]
  have v0 : 0 < w + 2 * δ := by linarith
  have bZ := Bdl.sup h'.1 (Bdl.inf h'.2 (Bdl.pow bK))
  have sub : Z' ⊔ Z ⊓ K.pow κ ≤ Z := sup_le h'.le inf_le_left
  have main := ht_sup_le_of_ge (subquotient_tensor h bZ) (H.ge_sub h bZ (On.inter o' tY') (On.inter o tY)
    (Set.compl_inter .. ▸ Class.sup _ (On.inl p') (Class.inf _ (On.inl p) (Class.pow _ (On.inr oK)))) g
    (H.ge_cut h' bK tZ' tZ oK g₀ g' gK v0 (by linarith)) (by linarith)) x (le_trans (le_sup_of_le_left (by gcongr)) lo)
  rw [tens_sup (On.indep_compl o p') ((On.indep_compl o p).inf_right (On.indep_compl tY (Class.pow _ oK))), ← sup_assoc,
    sup_of_le_left (le_sup_right.trans lo), show Y.tens (Z ⊓ K.pow κ) = Y.tens Z ⊓ K.pow _ by ext; simp [forall_and, and_assoc]] at main
  have bN := Bdl.tens h.2 h'.2; have tN := Class.tens _ tY tZ
  generalize Y.tens Z = N at *
  have s := ht_sup_add_inf (Bdl.sup x (Bdl.inf bN (Bdl.pow bK))) (Bdl.pow bK)
  rw [sup_assoc, sup_of_le_right (inf_le_right (a := N)), ht_pow bK,
    show (X ⊔ N ⊓ K.pow _) ⊓ K.pow _ = N ⊓ K.pow _ from (inf_le_inf_right _ (sup_le hi inf_le_left)).antisymm (le_inf le_sup_right inf_le_right)] at s
  rw [rk_sup_inf_pow (On.indep_compl tN oK) (On.indep_compl tX oK) hi] at main
  have := ht_nonneg bN; have := sub_nonneg.2 (rk_mono hi)
  have : 0 ≤ w + 2 * δ - (a + c) := by linarith
  linear_combination main + s + H.le_ht_sup x bK (On.indep_compl tX oK) gK v0 + H.le_ht_inf bN bK (On.indep_compl tN oK) gK v0 + d₁ +
    ht N * rK + (rk N - rk X) * (hK + (w + 2 * δ - (a + c)) * rk_le_one K)

theorem ge_tens (h : IsSubbundlePair Y' Y) (h' : IsSubbundlePair Z' Z) (o' : On R Y') (o : On R Y) (p' : On Rᶜ Z') (p : On Rᶜ Z) (g : SlopesGe 0 Y' Y a)
    (g' : SlopesGe 0 Z' Z c) : SlopesGe 0 (Y'.tens Z ⊔ Y.tens Z') (Y.tens Z) (a + c) := slopesGe_of_approx (c := rk Y) (Bdl.tens h.2 h'.2) fun ε e => by
  have := H.invariant
  obtain ⟨M', M, b, s, l', l, q', q, r, g₀, g'⟩ := exists_bounded h' g' p' p e
  refine ⟨_, _, ⟨Bdl.sup (Bdl.tens h.1 s.2) (Bdl.tens h.2 s.1), Bdl.tens h.2 s.2, sup_le (subquotient_tensor h s.2).le (by gcongr; exact s.le)⟩, by gcongr, by gcongr, ?_,
    add_sub_assoc a c ε ▸ H.ge_tens_of_bounded h s o' o q' q g g₀ g'⟩
  rw [Tensor.rk_tens o p, Tensor.rk_tens o q]
  linear_combination mul_le_mul_of_nonneg_left r (rk_nonneg Y)

theorem product (R : Set Site) : HarderNarasimhanLattice.Product (hn 0) (hn 0) (hn 0) (fun X : L.Sub ι => Bdl X ∧ On R X) (fun Y : L.Sub κ => Bdl Y ∧ On Rᶜ Y) fun X Y => X.tens Y := by
  have := H.invariant
  have side {ι} [Finite ι] {R} {X' X : L.Sub ι} (h : HarderNarasimhanLattice.Pair (fun X => Bdl X ∧ On R X) X' X) : IsSubbundlePair X' X ∧ ∀ t, Bdl (step X' X t) ∧ On R (step X' X t) :=
    have q : IsSubbundlePair X' X := ⟨h.1.1, h.2.1, h.le⟩
    ⟨q, fun t => ⟨bundle_step q t, on_step q h.1.2 h.2.2 t⟩⟩
  refine Maass.Slopes.Lower.product ⟨side, side, tens_inf_tens, fun x y => ⟨Bdl.tens x.1 y.1, Tensor.rk_tens x.2 y.2⟩,
    fun h h' => H.ge_tens (side h).1 (side h').1 h.1.2 h.2.2 h'.1.2 h'.2.2⟩ ⟨by simp, by simp, bot_le⟩ ⟨by simp, by simp, bot_le⟩ (deg_bot _) (deg_bot _) (deg_bot _) ?_
  simp [show (⊤ : L.Sub ι).tens (⊤ : L.Sub κ) = ⊤ by ext; simp]

@[reducible] def world : World L :=
  haveI := H.invariant
  { exists_packing ι _ _ := (Plenty.rich.packings ι).imp fun _ h => ⟨h.1, H.neutral h.2⟩
    deg_tens {ι κ _ _} D E R _ _ o o' x y := by
      rw [show (fun p : ι × κ => D p.1 + E p.2) = 0 from funext fun _ => H.div _, show D = 0 from funext fun _ => H.div _,
        show E = 0 from funext fun _ => H.div _]
      exact ((H.product (ι := ι) (κ := κ) R).apply ⟨x, o⟩ ⟨y, o'⟩).2.2
    slopes_tens {ι κ _ _} D E R _ _ _ _ o' o p' p x' x y' y l l' := by
      rw [show (fun p : ι × κ => D p.1 + E p.2) = 0 from funext fun _ => H.div _, show D = 0 from funext fun _ => H.div _,
        show E = 0 from funext fun _ => H.div _]
      have P := H.product (ι := ι) (κ := κ) R
      exact ⟨P.degree ⟨⟨x', o'⟩, ⟨x, o⟩, l⟩ ⟨⟨y', p'⟩, ⟨y, p⟩, l'⟩, fun a b => P.le a b ⟨⟨x', o'⟩, ⟨x, o⟩, l⟩ ⟨⟨y', p'⟩, ⟨y, p⟩, l'⟩⟩ }

end Padded
end SteinbergRankThree.Descent.Heights
