import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.EmbeddedPatches
import Gln.GaussianModel.FormsAsCovers.NearClass.Archimedean.Main

namespace FormsAsCovers.Near.Copy
open Tests Space Sheaves Filter Topology Finset Infinity Infinity.Norm Setup Arch
open MvPolynomial (X rename)

variable {P Q Λ : Type} [PseudoMetricSpace Λ] {Y : Space P} {Z : Space Q} {k : ℕ} {z W D : P → ℝ} {z' W' D' e m ξ η : Q → ℝ}
  {α β : Fin k → Q → ℝ} {g : Q → Λ} {Θ : Poly Q} {T : Sheaves P} {t : ℝ}

theorem deepNorm_of_le {y : P → ℝ} {S ζ a} (n : 0 ≤ y) (le : ∀ p, z p ≤ t * y p) (h : DeepNorm T z W S ζ a) : DeepNorm T y W S ζ a := by
  obtain ⟨l, h⟩ := Eventually.exists h
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (l * t)] with j big c χ test M on
  refine h test ⟨on.1, on.2.mono fun p _ => sub_le_sub_left ?_ _⟩
  have : 0 ≤ y p := n p
  show l * z p ≤ j * y p
  grw [le, ← big, mul_assoc]

theorem deepNorm_smul (n : 0 ≤ z) (p : 0 < t) : DeepNorm T (t • z) = DeepNorm T z := by
  ext; exact ⟨deepNorm_of_le n fun _ => le_rfl, deepNorm_of_le (t := t⁻¹) (smul_nonneg p.le n) (by simp [p.ne'])⟩

theorem liesOn_smul (p : 0 < t) : T.LiesOn (t • z) = T.LiesOn z := Copy.liesOn_move (φ := .refl P) (pos := p)

theorem within_mono {y u : P → ℝ} {S c} (n : 0 ≤ z) (le : z ≤ y) (h : Near.Within z W S c u) : Near.Within y W S |c| u :=
  Eventually.mono h fun l h p m lt => (h p m (lt.trans_le' (mul_le_mul_of_nonneg_left (le p) l.cast_nonneg))).trans
    (mul_le_mul (le_abs_self c) (le p) (n p) (abs_nonneg c))

theorem isTube_mono {y} (n : 0 ≤ z') (le : z' ≤ y) (h : IsTube Z z' W' D' e m g ξ η α β) : IsTube Z y W' D' e m g ξ η α β := by
  have convex {S u} (h : NearConvex Z z' W' S u) : NearConvex Z y W' S u :=
    h.imp fun _ => .imp_right fun h ε p => abs_of_pos p ▸ within_mono n le (h ε p)
  have frame {G ξ} {a : Fin k → _} (h : IsNearFrame Z z' W' G ξ a) : IsNearFrame Z y W' G ξ a :=
    ⟨h.1, h.2, h.3, h.4, fun i => let ⟨v, _, a, b, c⟩ := h.flat i; ⟨v, _, within_mono n le a, convex b, convex c⟩⟩
  have weighs {u} (h : NearWeighs Z z' W' e g u) : NearWeighs Z y W' e g u := h.imp fun _ => .imp_right fun h w l => convex (h w l)
  obtain ⟨c, twice⟩ := h.edge.twice
  have up p : c * z' p ≤ |c| * y p := mul_le_mul (le_abs_self c) (le p) (n p) (abs_nonneg c)
  exact ⟨h.1, h.2, h.3, ⟨h.edge.1, h.edge.2, h.edge.3, frame h.edge.left, frame h.edge.right, |c|, fun p j a b d =>
    (twice p j a ((up p).trans_lt b) d).imp fun _ => .imp_right fun _ => by linarith [up p]⟩, h.compact, weighs h.weighs, weighs h.weighs_inf⟩

variable (Y Z z W D z' W' D' e m g) in
structure Copies where
  φ : ℕ → P ↪ Q
  (c r : ℕ → ℝ)
  w : ℕ → Weight Λ
  copy (i) : IsCopy Y Z (φ i)
  fibre (i) : ∃ t > 0, t ≤ r i ∧ z' ∘ φ i = t • z
  same (i) : W' ∘ φ i = W
  fixed (i) : D' ∘ φ i = D
  one_le (i) : 1 ≤ r i
  abs_le (i x) : |w i x| ≤ 1
  band (i q) : 0 < e q → w i (g q) ≠ 0 → W' q ≤ e q + m q
  div (i) : weigh g (w i) (D' ⊓ e) ∈ Z.Div
  rapid (q : ℕ) : Summable fun i => |c i| * r i ^ q

namespace Copies
variable (π : Copies Y Z z W D z' W' D' e m g) (Θ)

noncomputable def patches : Patches P :=
  ⟨π.c, π.r, fun i p => π.w i (g (π.φ i p)), fun i => e ∘ π.φ i, fun i => (e ⊓ m) ∘ π.φ i, fun i => rename (· ∘ π.φ i) Θ⟩

theorem weigh_eq (i) : weigh g (π.w i) (D' ⊓ e) ∘ π.φ i = (π.patches Θ).w i * (D ⊓ (π.patches Θ).e i) :=
  congr((π.patches Θ).w i * ($(π.fixed i) ⊓ (π.patches Θ).e i))

theorem cycle (i) : (π.patches Θ).cycle D i = rename (· ∘ π.φ i) (patchClass Θ D' e g (π.w i)) := by
  rw [patchClass, map_mul, MvPolynomial.rename_X, π.weigh_eq Θ]; rfl

end Copies

set_option maxHeartbeats 800000 in
theorem exists_near (tube : IsTube Z z' W' D' e m g ξ η α β) (thom : IsThom Z k z' ξ η Θ) (h : IsBand Z z' W') (C : ℕ) (K : ℝ) :
    ∃ H ∈ Z.Convex, ∀ F : Setup Y, F.z = z → F.C = C → IsBand Y z W → ∀ {n d : ℕ} {κ : Type} [Fintype κ] {A : Norm.Atlas n F.toFibre} {τ} {u : κ → P → ℝ}
      (π : Copies Y Z z W D z' W' D' e m g), τ ∈ Y.Div → W ≤ τ → D ∈ F.Tame → (∀ k, u k ∈ F.Tame) →
      (∀ i, π.r i • F.H - H ∘ π.φ i ∈ Y.Convex ∧ F.Dom (π.r i) (weigh g (π.w i) (D' ⊓ e) ∘ π.φ i)) →
      Expansion A d τ W D u (π.patches Θ) → ∃ B ζ, IsNear F τ W D u (π.patches Θ) K B ζ := by
  obtain ⟨B, pB, H, cH, patch⟩ := deepNorm_moved (Y := Y) tube thom h C K
  obtain ⟨γ, eq⟩ := thom.exists_eq tube.edge.left.div tube.edge.right.div
  obtain ⟨N, v, -, γ, rfl⟩ := γ.exists_fin_rename
  choose J dJ using fun j => exists_dominates (v j).2
  have cJ (s : Finset _) := Z.Convex.sum_mem (t := s) fun j _ => (dJ j).convex
  refine ⟨H + ∑ j, J j, add_mem cH (cJ _), ?_⟩
  rintro F rfl rfl h n d κ _ A τ u π dτ depth tame base dom E
  obtain ⟨R, pR, q, bounded⟩ := exists_bounded (F := F) γ
  have := local_to_sheaf_const_pos F; have := F.one_le
  have big i : π.r i ≤ (R + 1) * π.r i ^ (q + 1) := by have := π.one_le i; grw [← show 0 ≤ R from pR]; simpa using le_self_pow₀ this (by simp)
  have t : Tidy F τ W D u (π.patches Θ) fun i => (R + 1) * π.r i ^ (q + 1) := by
    refine ⟨h.dW, depth, le_of_le_of_eq (fun _ => tube.nonneg _) (π.fixed 0), (π.fixed 0).ge.trans (le_of_le_of_eq (fun _ => tube.le _) (congrArg (· ⊔ 0) (π.same 0))), tame, base, fun i _ => π.abs_le i _,
      fun i => ⟨fun p => (le_min_iff.1 (tube.edge.nonneg (π.φ i p))).1, fun p => min_le_left ..⟩, π.one_le, big, fun i => π.weigh_eq Θ i ▸ (dom i).2, fun i => ?_,
      ((π.rapid (q + 2)).mul_left (R + 1)).congr fun i => by simp only [Copies.patches]; ring⟩
    have one := π.one_le i
    simp only [Copies.patches, ← eq, MvPolynomial.rename_rename]
    refine (bounded _ _ one fun j => ?_).mono (by gcongr <;> simp)
    have x := (dJ j).mono (H' := H + ∑ j, J j) (by rw [add_sub_assoc, ← sum_erase_eq_sub (mem_univ j)]; exact add_mem cH (cJ _))
    exact Dominates.mono ⟨π.copy i _ x.1, π.copy i _ x.2⟩ (dom i).1
  refine E.exists_near t h dτ (b := fun i => B * (π.r i * F.R) ^ (1 + (k - 1)) * (π.r i * ((1 + fee F + |K| * (2 * fee F + 4)) * ((R + 1) * π.r i ^ (q + 1)))))
    (fun i => by have := π.one_le i; positivity)
    (((π.rapid (1 + (k - 1) + (q + 2))).mul_left (B * F.R ^ (1 + (k - 1)) * (1 + fee F + |K| * (2 * fee F + 4)) * (R + 1))).congr fun i => by
      simp only [Copies.patches]; ring) fun i => ?_
  have one := π.one_le i
  obtain ⟨b, pb, lb, eb⟩ := π.fibre i
  filter_upwards [E.deepNorm (K := K) t h dτ ((π.copy i).div tube.edge.div), price_eventually_theory_constants_eq F, F.fits, Arch.eventually_dom (dom i).2 (by positivity),
    F.rich (eventually_nef (add_mem (dom i).1 (π.copy i _ (cJ univ)))),
    F.rich (patch _ _ (π.copy i) (π.abs_le i) (π.band i) (π.div i) _ (one_le_mul_of_one_le_of_one_le one F.one_le))]
    with T deep price fits dom nef patch s long
  obtain ⟨edge, cycle⟩ := deep s long
  have ps := long.pos; have pK := long.rules.pos
  rw [π.same, π.fixed, eb, deepNorm_smul F.nonneg pb, liesOn_smul pb] at patch
  rw [π.cycle] at cycle ⊢
  rw [mul_assoc _ _ s, mul_assoc _ _ s, abs_of_pos pK]
  obtain ⟨a, pa, ea⟩ := exists_nonneg_add_of_le (one.trans (big i))
  rw [← ea] at cycle ⊢
  have up : fee F * s ≤ _ ∧ _ := le_large (local_to_sheaf_const_pos F).le pK.le pa ps.le
  have more := le_mul_of_one_le_left (ps.le.trans up.2.1) one
  refine patch long.rules ?_ dom _ (ps.trans_le (up.2.1.trans more))
    ((long.fibre.mono up.2.1).smul ((abs_of_pos pb).trans_le lb))
    (DeepNorm.mono (.of_forall fun _ c χ x M _ => ((isTest_of_dom thick_top x ps long.point).le trivial).trans_eq (by rw [price.1]; ring)) (up.1.trans more))
    (edge.mono (up.2.2.1.trans more)) (cycle.mono (up.2.2.2.trans more))
  convert add_mem nef (T.Nef.smul_mem (zero_le_one.trans one) fits.nef) using 1
  ext; simp; ring

end FormsAsCovers.Near.Copy
