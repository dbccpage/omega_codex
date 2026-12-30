import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.UnitsOnBand.IntersectionValue
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules GaussianFoundations.Laurent Lin.Sub Filter Topology MeasureTheory
open Grand.Volume (Exact)
variable {L L' Ω : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] [Tensor Ω] [Complete Ω] {Y Z : GaussianFoundations.Flow} {e : GaussianFoundations.Curve L Y} {c : GaussianFoundations.Curve L' Z}
  [RegularDivisors L] [MovingDivisors e] [Graphs e] [PurePlaces e] [GraphHeights e] [GraphBoxes e] [RegularDivisors L'] [MovingDivisors c] [Graphs c] [PurePlaces c]
  [GraphHeights c] [GraphBoxes c] [Products Ω] (D : Doubled Ω c) [Exact D.k] {ξ φ : Y → ℝ} {θ δ : Z → ℝ} {i n : ℕ} {X K P Q : Ω.Sub Unit} {ε η : ℝ}
local notation "𝔸" => funs c

namespace Doubled

def lost (K X P : Ω.Sub Unit) (σ : Z) : ℝ := exc P (D.val σ (K ⊓ (P ⊔ X)) ⊔ X)

theorem val_le (m : D.plane.B P) (σ) : D.val σ (K ⊓ P) ≤ P := ((D.val σ).mono inf_le_right).trans_eq ((D.extends_val σ).fast m)

theorem lost_eq (x : D.plane.B X) (p : D.plane.B P) (σ) : D.lost K X P σ = exc (P ⊔ X) K - exc X (D.val σ (K ⊓ (P ⊔ X))) := by
  rw [lost, exc, sup_left_comm, sup_of_le_right (D.val_le (Class.sup _ p x) σ), excess_eq_rank_sub_rank_inf₂, exc, Spec.rk_eq, inf_comm _ K, sup_comm X]; ring

theorem lost_mono (x : D.plane.B X) (p : D.plane.B P) (q : D.plane.B Q) (l : P ≤ Q) (σ) : D.lost K X P σ ≤ D.lost K X Q σ := by
  rw [D.lost_eq x p, D.lost_eq x q]; exact sub_le_sub (excess_mono₃ (by gcongr) le_rfl) (excess_mono₃ le_rfl ((D.val σ).mono (by gcongr)))

@[fun_prop] theorem continuous_lost : Continuous (D.lost K X P) := by have := D.continuous_val (K ⊓ (P ⊔ X)); unfold lost; fun_prop
end Doubled

namespace BandWithDisjointSites
variable (b : BandWithDisjointSites c)

theorem exc_le_integral₂ (x : D.plane.B X) (m : D.plane.B P) (p : IsProfile δ) (l : δ ≤ b.ψ) :
    b.k * exc (TestsBoundedBy.move b.j P) (b.val D K ⊔ TestsBoundedBy.move b.j X ⊔ TestsBoundedBy.move b.j P ⊓ D.leg false (b.ideal δ)) ≤ ∫ σ, δ σ * D.lost K X P σ := by
  have := b.le_layer D ((K ⊓ (P ⊔ X)).prod X) (.fst + .snd) IsOpenProfile.zero.profile p p.1 l
  have fix (σ) : D.val σ X = X := (D.extends_val σ).fast x; have move {X : Ω.Sub Unit} : D.plane.B X → b.val D X = TestsBoundedBy.move b.j X := (b.extends_val D).fast
  simp only [part, ideal_zero, Lax.map_top, pow_top, inf_top_eq, Lax.map_prod, ← Lin.Sub.sup_eq_map, sub_zero, pow_unit, fix, move x] at this
  have le : b.val D (K ⊓ (P ⊔ X)) ⊔ TestsBoundedBy.move b.j X ≤ TestsBoundedBy.move b.j (P ⊔ X) :=
    sup_le (((b.val D).mono inf_le_right).trans_eq (move (Class.sup _ m x))) ((TestsBoundedBy.move _).mono le_sup_right)
  have flat (X : Ω.Sub Unit) := (rk_meet_pow (b.indep D X δ)).trans (mul_comm ..); have co := D.continuous_val (K ⊓ (P ⊔ X))
  simp only [pow_unit] at flat
  have split := sup_inf_of_flat (flat P) (flat X) (by simpa only [Hom.map_inf] using flat (P ⊓ X)) (by simpa only [Hom.map_sup] using flat (P ⊔ X))
  have eq (σ) : D.lost K X P σ = rk (P ⊔ X) - rk (D.val σ (K ⊓ (P ⊔ X)) ⊔ X) := by rw [Doubled.lost, exc, sup_left_comm, sup_of_le_right (D.val_le (Class.sup _ m x) σ)]
  simp only [eq, mul_sub]
  rw [integral_sub (p.2.mul_const _) (integrable_profile p (by fun_prop)), integral_mul_const, ← mass]
  have r := flat (P ⊔ X); have sub := (b.val D).mono (inf_le_left (a := K) (b := P ⊔ X)); have rank := b.rk_ideal D p l
  have r' := (TestsBoundedBy.move b.j).rk_eq (P ⊔ X)
  rw [r'] at r; rw [Hom.map_sup] at le r r'
  generalize b.val D (K ⊓ (P ⊔ X)) = W, TestsBoundedBy.move b.j X = X', TestsBoundedBy.move b.j P = P', D.leg false (b.ideal δ) = I at this le split r r' sub rank ⊢
  have a := rk_sup_add_inf (W ⊔ X') I; have a' := rk_sup_add_inf (W ⊔ X') ((P' ⊔ X') ⊓ I)
  rw [← inf_assoc, inf_of_le_left le] at a'; rw [exc] at this
  grw [excess_mono₃ (le_sup_left (b := X')) (show W ⊔ X' ⊔ (P' ⊔ X') ⊓ I ≤ b.val D K ⊔ X' ⊔ P' ⊓ I by rw [split]; clear * - sub; order), excess_of_ge₂ (sup_le le inf_le_left)]
  linear_combination this + (b.k : ℝ) * (a - a' - r + r') - rk (P ⊔ X) * rank

theorem step {A A' P : (𝔸).lin.Sub Unit} (x : D.plane.B X) (p : IsProfile δ) (q : IsProfile θ) (l : δ ≤ b.ψ) (l' : θ ≤ b.ψ) {χ}
    (top : exc (TestsBoundedBy.move b.j P) (b.jet A ⊔ b.ideal θ) ≤ ε) (into : exc (TestsBoundedBy.move b.j P ⊓ b.ideal δ) (b.jet A ⊔ b.ideal χ) ≤ ε)
    (onto : (1 - rk A) * (b.k - mass θ - η) ≤ b.k * exc (TestsBoundedBy.move b.j P) (b.jet A)) : letI J := D.leg false (b.jet (A ⊔ A')) ⊔ TestsBoundedBy.move b.j X
    b.k * (rk (J ⊔ D.leg false (b.ideal θ)) - rk (J ⊔ D.leg false (b.ideal χ))) ≤ (∫ σ, δ σ * D.lost (D.leg true (A ⊔ A')) X (D.leg false P) σ) + 2 * b.k * ε + (1 - rk A) * η := by
  have a := b.exc_le_integral₂ D (K := D.leg true (A ⊔ A')) x (D.plane.fast_mem P) p l
  have gen : b.k * exc (b.ideal θ) (TestsBoundedBy.move b.j P ⊔ b.jet A) ≤ b.k * ε + (1 - rk A) * η := by
    rw [exc] at top onto ⊢; rw [sup_comm, sup_assoc]
    linear_combination (b.k : ℝ) * (top + rk_sup_add_inf (b.jet A) (b.ideal θ) - b.rk_jet_inf A q l') + onto + (1 - rk A) * b.rk_ideal' q l'
  rw [← (D.leg false).excess_hom_eq] at gen into; rw [show b.val D (D.leg true _) = D.leg false (b.jet _) from (b.extends_val D).slow _] at a
  generalize (∫ σ, δ σ * D.lost (D.leg true (A ⊔ A')) X (D.leg false P) σ) = t at a ⊢
  simp only [Hom.map_sup, Hom.map_inf, map_move] at gen into a ⊢
  clear * - gen into a
  generalize D.leg false (b.jet A) = U, D.leg false (b.jet A') = V, TestsBoundedBy.move b.j (D.leg false P) = Q, TestsBoundedBy.move b.j X = X, D.leg false (b.ideal θ) = I,
    D.leg false (b.ideal χ) = J, D.leg false (b.ideal δ) = K at *
  have : exc (U ⊔ V ⊔ X ⊔ I) (U ⊔ V ⊔ X ⊔ J) ≤ exc I (Q ⊔ U) + exc Q (U ⊔ V ⊔ X ⊔ Q ⊓ K) + ε := by
    have cut {E F H G : Ω.Sub Unit} (l : F ≤ H ⊔ G) : exc E G ≤ exc E F + exc H G := by grw [excess_triangle₄ E F G, excess_mono₃ l le_rfl, excess_sup_le₂, excess_self₃, add_zero]
    grw [excess_sup_le₂, excess_eq_zero₂.2 le_sup_left, cut (E := I) (F := Q ⊔ U) (H := Q) (G := U ⊔ V ⊔ X ⊔ J) (by order),
      cut (E := Q) (F := U ⊔ V ⊔ X ⊔ Q ⊓ K) (H := Q ⊓ K) (G := U ⊔ V ⊔ X ⊔ J) (by order), (excess_mono₃ le_rfl (by order : U ⊔ J ≤ U ⊔ V ⊔ X ⊔ J)).trans into]
    linarith
  rw [exc] at this
  linear_combination gen + a + (b.k : ℝ) * (this + rk_mono (le_sup_left (a := U ⊔ V ⊔ X ⊔ I) (b := U ⊔ V ⊔ X ⊔ J)))

theorem corank_le {A A' T : (𝔸).lin.Sub Unit} {S} (a : On S A) (t : On S T) (a' : On Sᶜ A') (x : On Sᶜ X) (const : scalars c T) (bot : A ⊓ T = ⊥) (r : rk T = 1 - rk A)
    (q : IsProfile θ) (l : θ ≤ b.ψ) : (1 - rk A) * (1 - rk (D.leg false (b.jet A') ⊔ TestsBoundedBy.move b.j X ⊔ D.leg false (b.ideal θ))) ≤
      1 - rk (D.leg false (b.jet (A ⊔ A')) ⊔ TestsBoundedBy.move b.j X ⊔ D.leg false (b.ideal θ)) := by
  have o : On (b.j '' S) (D.leg false (b.jet T)) := (congrArg (On _ ·) ((b.place D).const const)).mp (on_move b.j ((D.leg true).on t))
  have rank {U : Ω.Sub Unit} (u : On (b.j '' S)ᶜ U) : rk (U ⊓ D.leg false (b.jet T)) = (1 - rk A) * rk U := by simpa [r] using rk_meet_pow (On.indep_compl o u).symm
  have o₁ : On (b.j '' S)ᶜ (D.leg false (b.jet A')) := (b.place D).on_slow a'; have o₂ := On.mono (on_move b.j x) (Set.image_compl_subset b.j.injective)
  have o₃ := On.mono ((D.leg false).on (b.on_ideal θ)) (Set.subset_compl_comm.1 ((Set.image_subset_range _ S).trans b.off))
  have all := rank (Class.sup _ (Class.sup _ o₁ o₂) o₃)
  rw [Hom.map_sup, Hom.map_sup, sup_assoc _ (D.leg false (b.jet A')), sup_assoc (D.leg false (b.jet A))]
  set W := D.leg false (b.jet A') ⊔ TestsBoundedBy.move b.j X ⊔ D.leg false (b.ideal θ)
  have split {U} (u : On (b.j '' S)ᶜ U) (le : U ≤ W) (h : rk (U ⊓ D.leg false (b.jet A)) = rk A * rk U) : U ≤ D.leg false (b.jet A) ⊔ W ⊓ D.leg false (b.jet T) := by
    have := rk_sup_add_inf (U ⊓ D.leg false (b.jet A)) (U ⊓ D.leg false (b.jet T))
    rw [← inf_inf_distrib_left, ← Hom.map_inf, ← Hom.map_inf, bot, Lax.map_bot, Lax.map_bot, inf_bot_eq, rk_bot] at this
    exact (eq_of_le_of_rk_le (sup_le inf_le_left inf_le_left) (by linarith [rank u])).ge.trans (sup_le_sup (inf_le_right (a := U)) (inf_le_inf_right _ le))
  have : W ≤ _ := sup_le (sup_le (split o₁ (le_sup_of_le_left le_sup_left) (by simpa only [← Hom.map_inf, Emb.rk_eq, pow_unit] using rk_meet_pow (On.indep_compl a a').symm))
    (split o₂ (le_sup_of_le_left le_sup_right) (by simpa using rk_meet_pow (On.indep_compl (on_move b.j x) ((b.place D).on_slow (X := A) (by rwa [compl_compl]))))))
    (split o₃ le_sup_right (by rw [← Hom.map_inf, Emb.rk_eq, Emb.rk_eq, inf_comm, b.rk_jet_inf A q l]))
  linarith [rk_mono (sup_le le_sup_left this), rk_sup_le (D.leg false (b.jet A)) (W ⊓ D.leg false (b.jet T)), ((D.leg false).rk_eq _).trans (b.jet.rk_eq A)]
end BandWithDisjointSites

namespace CurveEmbeddingData
variable {k : FactorDiagonalFamily e} (g : CurveEmbeddingData k c) (b : BandWithDisjointSites c)

theorem row_anti (p : IsProfile ξ) (q : IsProfile φ) (l : ξ ≤ φ) : D.leg false (g.row n φ) ≤ D.leg false (g.row n ξ) :=
  (g.leg D false).mono (g.mem_K n q) (g.mem_K n p) ((k.F n).K_anti p q l)

theorem lost_le (p : IsProfile ξ) (wide : mass ξ + mass (k.α i) ≤ n) (x : D.plane.B X) (q : D.plane.B Q) (l' : D.leg true (g.row n (k.α i)) ≤ K) (σ) :
    (n + 1) * (D.lost K X (D.leg false (g.row n ξ)) σ + rk (D.leg false (g.row n (ξ + Y.shift (g.q σ) (k.α i))) ⊔ (Q ⊔ X))) ≤
      (n + 1) * (rk (D.leg false (g.row n ξ) ⊔ (Q ⊔ X)) + exc Q K) + 1 / (i + 1) * mass (k.α i) := by
  have a := (k.diagonal i).thin.1.shift (g.q σ)
  have lead := g.leading D p wide σ; have le := g.row_anti D (n := n) p (p.add a) (le_add_of_nonneg_right a.1); have m : D.plane.B (D.leg false (g.row n ξ)) := D.plane.fast_mem _
  generalize D.leg false (g.row n ξ) = P, D.leg false (g.row n (ξ + _)) = P' at *
  have sub := (excess_mono₃ ((D.extends_val σ).fast (Class.inf _ q (Class.sup _ m x))).ge (le_sup_left (b := X))).trans (((D.val σ).excess_spec_le _ _).trans (excess_inf_right_le Q K (P ⊔ X)))
  change exc (Q ⊓ (P ⊔ X)) _ ≤ _ at sub
  have h := excess_triangle₄ P (P' ⊔ (X ⊔ Q ⊓ (P ⊔ X))) (D.val σ (K ⊓ (P ⊔ X)) ⊔ X)
  grw [excess_sup_le₂, excess_sup_le₂ X, excess_eq_zero₂.2 (le_sup_right (b := X)), sub,
    excess_mono₃ (le_refl P') (le_sup_of_le_left (b := X) ((D.val σ).mono (inf_le_inf l' (le_sup_left (a := P) (b := X)))))] at h
  rw [← sup_inf_assoc_of_le _ le_sup_right, ← sup_inf_assoc_of_le _ (le_sup_of_le_left le), excess_eq_rank_sub_rank_inf₂ P (_ ⊓ _), inf_left_comm, inf_sup_self, inf_comm (P' ⊔ _), ← excess_eq_rank_sub_rank_inf₂,
    exc.eq_1 P (P' ⊔ _), ← sup_assoc, sup_of_le_left le, sup_comm X] at h
  rw [Doubled.lost]; linear_combination lead + (n + 1 : ℝ) * h

theorem eventually_climb (h : Nice φ) (heavy : 0 < mass φ) (N : ℕ) (top : g.scale • ((N + 1 : ℝ) • φ) ∘ g.q ≤ b.ψ) (pos : 0 < ε) (x : D.plane.B X) (A) :
    ∀ᶠ i in atTop, ∀ᶠ n in atTop, ∀ Q, D.plane.B Q → exc Q (D.leg true (g.row n (k.α i) ⊔ A)) ≤ ε * (1 - rk (g.row n (k.α i))) → ∃ ξ, IsProfile ξ ∧ ξ ≤ (N : ℝ) • φ ∧
      letI J := D.leg false (b.jet (g.row n (k.α i) ⊔ A)) ⊔ TestsBoundedBy.move b.j X
      b.k * (rk (J ⊔ D.leg false (b.ideal (g.scale • φ ∘ g.q))) - rk (J ⊔ D.leg false (b.ideal (g.scale • ((N + 1 : ℝ) • φ) ∘ g.q)))) ≤
        (1 - rk (g.row n (k.α i))) * (g.scale * ((n + 1) * (1 - rk (D.leg false (g.row n ξ) ⊔ (Q ⊔ X)))) + N * (g.scale * (1 + 2 * mass φ) + 2 * b.k + 1) * ε) := by
  have m := g.scale_mem (g.bddAbove D); have s := m.1; have zero := (IsOpenProfile.zero (Z := Y)).profile
  induction N with
  | zero => exact .of_forall fun i => .of_forall fun n Q _ _ => ⟨0, zero, by simp, by
      have := g.corank_pos n i; have := sub_nonneg.2 (rk_le_card (D.leg false (g.row n 0) ⊔ (Q ⊔ X)))
      simp only [Nat.card_unique, Nat.cast_one, Nat.cast_zero, zero_add, one_smul, sub_self, mul_zero] at this ⊢; positivity⟩
  | succ N ih =>
    have y := h.smul N.cast_add_one_pos.le; have p := ((h.lift g.q).smul s.le).1; have q := ((y.lift g.q).smul s.le).1
    have eq : g.scale • (((N + 1 : ℕ) + 1 : ℝ) • φ) ∘ g.q = g.scale • ((N + 1 : ℝ) • φ) ∘ g.q + g.scale • φ ∘ g.q := by ext; simp; ring
    rw [eq] at top ⊢
    have l := (le_add_of_nonneg_right p.1).trans top
    filter_upwards [ih l, g.eventually_into b m y pos, g.eventually_onto b (g.bddAbove D) y (by rw [mass_smul]; positivity) pos, k.eventually_round g.q h pos,
      FactorDiagonalFamily.eventually_le pos] with i ih into onto round small
    filter_upwards [ih, into, onto, tendsto_natCast_atTop_atTop.eventually_ge_atTop (mass ((N + 1 : ℝ) • φ) + mass (k.α i))] with n ih into onto wide Q mem sub
    obtain ⟨ξ, u, le, ih⟩ := ih Q mem sub
    have r := g.corank_pos n i; have a := (k.diagonal i).thin.1; have unit := g.corank_eq (n := n) a (by linarith [mass_nonneg y.1])
    have below {χ} (l : χ ≤ φ) : ξ + χ ≤ (N + 1 : ℝ) • φ := by rw [add_smul, one_smul]; exact add_le_add le l
    obtain ⟨χ, v, le', gain⟩ := round (fun σ => D.lost (D.leg true (g.row n (k.α i) ⊔ A)) X (D.leg false (g.row n ((N + 1 : ℝ) • φ))) σ / (1 - rk (g.row n (k.α i)))) 1
      (fun χ => 2 * ε * mass χ - (n + 1) * rk (D.leg false (g.row n (ξ + χ)) ⊔ (Q ⊔ X))) (by fun_prop)
      (fun σ => ⟨div_nonneg (exc_nonneg ..) r.le, div_le_one_of_le₀ ((D.lost_eq x (D.plane.fast_mem _) σ).trans_le ((sub_le_self _ (exc_nonneg ..)).trans
        ((excess_mono₃ le_top ((D.leg true).mono le_sup_left)).trans (by simp [exc])))) r.le⟩) fun χ σ v le => by
        rw [← unit, mul_assoc (n + 1 : ℝ), mul_div_cancel₀ _ r.ne', mass_add v (a.shift _), mass_shift, ← add_assoc]
        linear_combination g.lost_le D (i := i) (n := n) (u.add v) (by linarith [mass_mono (u.add v) y.1 (below le)]) x mem
          ((D.leg true).mono (le_sup_left (b := A))) σ + (n + 1 : ℝ) * sub + ε * unit +
          mul_le_mul_of_nonneg_right small (mass_nonneg a) + (n + 1 : ℝ) * D.lost_mono (K := D.leg true (g.row n (k.α i) ⊔ A)) (P := D.leg false _) (Q := D.leg false _) x
            (D.plane.fast_mem _) (D.plane.fast_mem _) (g.row_anti D (n := n) (u.add v) y.1 (below le)) σ
    have step := b.step D (A' := A) (η := ε) x p q ((le_add_of_nonneg_left q.1).trans top) l (by simpa using into IsOpenProfile.zero.profile q q.1 l (by simp))
      (into p (q.add p) (le_add_of_nonneg_left q.1) top (by simp)) (by rwa [mass_smul, show mass (_ ∘ g.q) = _ from integral_lift g.q y.2])
    refine ⟨_, u.add v, mod_cast below le', ?_⟩
    simp only [← mul_div_assoc, integral_div, add_zero, mass_zero] at gain; rw [← le_sub_iff_add_le', div_le_iff₀ r] at gain
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, mul_assoc g.scale, integral_const_mul] at step; push_cast
    linear_combination ih + step + g.scale * gain + 2 * g.scale * ε * (1 - rk (g.row n (k.α i))) * mass_mono v h.1 le'

end CurveEmbeddingData
end FormsAsCovers.Summit.Prime
