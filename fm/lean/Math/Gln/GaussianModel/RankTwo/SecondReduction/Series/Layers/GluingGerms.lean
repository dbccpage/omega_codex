import Gln.GaussianModel.RankTwo.SecondReduction.Series.Units.LocalValuedField
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Taylor.Calculus
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Layers.Tiles
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Layers.Patches

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology MeasureTheory ValuedField Square Planes Set
open RankTwoForms.Integers.Cells (cell profile_cell)
open Real (exp)

theorem slab_boxAt_eq_cell (u ℓ) : depthTwoCell (boxAt u ℓ) = cell u ℓ 2 := by ext; simp [depthTwoCell, cell, strip, indicator]

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} {W : AllFields τ L}
  {ι κ : Type} [Finite ι] [Finite κ] {e ε : ℝ} {A B : Set Posn}

variable (Q) in
structure NoncrossingSpecialisation where
  Ω : Lin
  [ranked : Ranked Ω]
  x : Spec L Ω
  leWidthMulExcess (F : Q.Factor) {A B} : IsPatch A → IsPatch B → Disjoint A B → 3 ≤ F.width → mass (depthTwoCell B) ≤ F.width * exc (x (F.K (depthTwoCell A))) (x (F.K (depthTwoCell B)))

attribute [instance] NoncrossingSpecialisation.ranked

section
variable (F : Q.Factor) (a : IsPatch A) (b : IsPatch B) (d : Disjoint A B) (m : 3 ≤ F.width)
include a b d

theorem K_slab_union : F.K (depthTwoCell (A ∪ B)) = F.K (depthTwoCell A) ⊓ F.K (depthTwoCell B) := by rw [← F.K_add a.profile b.profile (depthTwoCell_inf_of_disjoint d), slab_union_of_disjoint d]

include m

theorem width_mul_excess_depthTwoCell : F.width * exc (F.K (depthTwoCell A)) (F.K (depthTwoCell B)) = mass (depthTwoCell B) := by
  rw [excess_eq_rank_sub_rank_inf₂, ← K_slab_union F a b d, mul_sub, F.rk_K a.profile (a.mass_le_three.trans m), F.rk_K (a.union b).profile ((a.union b).mass_le_three.trans m),
    slab_union_of_disjoint d, mass_add a.profile b.profile]; ring

theorem NoncrossingSpecialisation.inf_le (x : NoncrossingSpecialisation Q) : x.x (F.K (depthTwoCell (A ∪ B))) = x.x (F.K (depthTwoCell A)) ⊓ x.x (F.K (depthTwoCell B)) := by
  have := x.leWidthMulExcess F a b d m
  rw [← width_mul_excess_depthTwoCell F a b d m, mul_le_mul_iff_right₀ F.width_pos, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, x.x.rk_eq] at this
  rw [K_slab_union F a b d]; exact eq_of_le_of_rk_le (Lax.inf_le ..) (by rw [x.x.rk_eq]; linarith)

end

namespace NoncrossingSpecialisation

variable (Q) in
@[reducible] def generic : NoncrossingSpecialisation Q := ⟨L, ⟨⟨fun X => X, rfl, rfl, id⟩, fun _ => rfl⟩, fun F _ _ a b d m => (width_mul_excess_depthTwoCell F a b d m).ge⟩

@[reducible] def place {Φ : HugePrime Q W} {p} (x : Cells.Local Φ p) {θ : ℝ} (t : 0 < θ) : NoncrossingSpecialisation Q := by
  refine ⟨_, (x.red θ).toSpec, fun F A B a b d m => ?_⟩
  have q : 0 < θ / Φ.unit * Q.unit (p, x.v) := mul_pos (div_pos t Φ.unit_pos) x.unit_pos
  have h := Crossings.length F x.unit_pos .zero a.profile b.profile
    ⟨4, forall_mem_range.2 (b.depthTwoCell_le_indicator.trans (indicator_le_self' (by simp)))⟩ (depthTwoCell_inf_of_disjoint d)
    (by grw [zero_add, ← slab_union_of_disjoint d, (a.union b).mass_le_three, m]) le_rfl q.le
  simp only [a.cross_eq_zero b d] at h
  rw [x.excess_red_eq_reductionRankModulo t, reductionRankModulo, ← mul_div_assoc, le_div_iff₀' q]; simpa using h

end NoncrossingSpecialisation

namespace HugePrime
variable (Φ : HugePrime Q W) (F : Q.Factor) (P : Set (NoncrossingSpecialisation Q)) (Y : Φ.K.Mod (ι ⊕ κ))

structure Piece (ε : ℝ) (A : Set Posn) (e : ℝ) (Z : L.Sub (ι ⊕ κ)) : Prop where
  into : ∀ᶠ α in shortThinStrips, ∀ u ∈ A, Φ.outside F tileProfile α Z Y u ≤ ε
  corankLe₂ : F.width * exc ⊤ Z ≤ Nat.card κ * mass (depthTwoCell A) + e
  injective : ∀ x ∈ P, F.width * exc (x.x Z ⊓ Lin.Sub.ker .fst) ((x.x (F.K (depthTwoCell A))).pow _) ≤ e

variable {Φ F P Y} {Z Z' : L.Sub (ι ⊕ κ)} {d : ℝ}

theorem rk_pow_inf_ker {Ω : Lin} [Ranked Ω] (X : Ω.Sub Unit) : rk (Lin.Sub.ker .fst ⊓ X.pow (ι ⊕ κ)) = Nat.card κ * rk X := by
  rw [show Lin.Sub.ker .fst ⊓ X.pow (ι ⊕ κ) = .prod ⊥ (X.pow κ) by ext; simp +contextual [funext_iff]]; simp

namespace Piece

theorem append (h : Φ.Piece F P Y ε A d Z) {d'} (k : Φ.Piece F P Y ε B d' Z') (a : IsPatch A) (b : IsPatch B) (s : Disjoint A B)
    (m : 3 ≤ F.width) (o : d + d' ≤ e) : Φ.Piece F P Y ε (A ∪ B) e (Z ⊓ Z') := by
  have := F.width_pos
  refine ⟨?_, by grw [excess_inf_le₂, mul_add, h.corankLe₂, k.corankLe₂, slab_union_of_disjoint s, mass_add a.profile b.profile]; linarith, fun x i => ?_⟩
  · filter_upwards [h.into, k.into, eventually_isProfileOfMassLeWidth F] with α h k p u i
    exact i.elim (fun j => (Φ.outside_mono p inf_le_left le_rfl).trans (h u j)) fun j => (Φ.outside_mono p inf_le_right le_rfl).trans (k u j)
  · grw [x.inf_le F a b s m, Lin.Sub.pow_inf, Lax.inf_le, inf_inf_distrib_right, excess_inf_inf, mul_add, h.injective x i, k.injective x i, o]

theorem of_sup {δ} (h : ∀ᶠ α in shortThinStrips, ∀ u ∈ A, Φ.outside F tileProfile α Z Y u ≤ δ) (o : δ < ε) (a : IsPatch A) (z : closure A =ᵐ[volume] A) (o' : d < e)
    (cork : F.width * exc ⊤ (Z ⊔ (F.K (depthTwoCell A)).pow _) ≤ Nat.card κ * mass (depthTwoCell A) + d)
    (inj : ∀ x ∈ P, F.width * exc (x.x (Z ⊔ (F.K (depthTwoCell A)).pow _) ⊓ Lin.Sub.ker .fst) ((x.x (F.K (depthTwoCell A))).pow _) ≤ d) :
    ∃ Z, Φ.Piece F P Y ε A e Z := by
  have w := F.width_pos
  obtain ⟨t, p, s⟩ := exists_pos_mul_lt (sub_pos.2 o') (Nat.card (ι ⊕ κ))
  obtain ⟨ψ, q, c, lo, hi⟩ := a.exists_continuous z (lt_add_of_pos_right _ p)
  grw [← (sub_lt_iff_lt_add'.2 hi).le, ← sup_eq_right.2 lo, ← F.width_mul_exc_kernel_le a.profile q] at s
  refine ⟨Z ⊔ (F.K ψ).pow _, ?_, ?_, fun x m => by grw [F.K_anti a.profile q lo, inj x m, o']⟩
  · filter_upwards [h, Φ.outside_K F (ι := ι ⊕ κ) q c (sub_pos.2 o), eventually_isProfileOfMassLeWidth F] with α h k r u m
    have : tileProfile u ≤ ψ u := by
      grw [bump_le_one, ← lo u, depthTwoCell, indicator_of_mem m, ← exp_le_two (le_of_abs_le (a.2 m))]; simp [← Real.exp_add]
    linarith [Φ.outside_sup_le r (ψ := tileProfile) (Z := Z) (Z' := (F.K ψ).pow _) (R := Y) (u := u), h u m,
      (Φ.outside_mono r le_rfl (sup_le_sup (bot_le (a := Y)) (ball_le_ball (Φ.depth_mono this)))).trans (k u)]
  · grw [excess_triangle₄ _ (Z ⊔ (F.K (depthTwoCell A)).pow _), mul_add, cork, excess_sup_sup, excess_self₃, excess_pow]; linarith

theorem trivial (p : 0 < ε) (a : IsPatch A) (c : IsClosed A) (o : Nat.card (ι ⊕ κ) * mass (depthTwoCell A) < e) : ∃ Z, Φ.Piece F P Y ε A e Z := by
  have k : F.width * exc ⊤ ((F.K (depthTwoCell A)).pow (ι ⊕ κ)) ≤ Nat.card (ι ⊕ κ) * mass (depthTwoCell A) := by
    grw [← F.width_mul_corank_kernel_le a.profile, excess_of_ge₂ le_top, rk_top, rk_pow]; linarith
  have := F.width_pos; have := a.profile.mass_nonneg
  refine of_sup (Z := ⊥) (Eventually.mono ((into_baseSubspace ⊥).imp (R' := fun _ => Y) le_rfl fun _ => sup_le_sup_right (by simp) _) fun _ h u _ => h u) p a
    (.of_eq c.closure_eq) o ?_ fun x _ => ?_
  · grw [bot_sup_eq, k]; exact le_add_of_nonneg_left (by positivity)
  · grw [← k, ← x.x.excess_spec_le, Lax.map_top, Lax.map_pow]; gcongr; exact le_top

theorem onto (h : Φ.Piece F P Y ε A e Z) (p : IsPatch A) (m : 3 ≤ F.width) {x} (i : x ∈ P) : F.width * (Nat.card ι - rk ((x.x Z).map .fst)) ≤ 2 * e := by
  have a := h.corankLe₂; have b := h.injective x i; have := F.width_pos
  rw [excess_of_ge₂ le_top, ← x.x.rk_eq Z, ← rk_exact .fst (x.x Z), rk_top, Nat.card_sum, Nat.cast_add] at a
  grw [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_le_right (a := x.x Z) (b := _ ⊓ _), rk_pow_inf_ker, x.x.rk_eq, mul_sub, mul_left_comm, F.rk_K p.profile (p.mass_le_three.trans m)] at b
  linarith

end Piece

theorem glue {l : Filter Q.Factor} (wide : Tendsto Factor.width l atTop) (p : 0 < ε)
    (h : ∀ a, ∀ᶠ ℓ in 𝓝[>] 0, ∀ᶠ F in l, ∃ Z, (∀ᶠ α in shortThinStrips, ∀ u ∈ boxAt a ℓ, Φ.outside F tileProfile α Z Y u ≤ ε) ∧
      |F.width * exc ⊤ (Z ⊔ (F.K (cell a ℓ 2)).pow _) - Nat.card κ * mass (cell a ℓ 2)| ≤ ε * mass (cell a ℓ 2) ∧
      ∀ x ∈ P, F.width * (Nat.card ι - rk ((x.x (Z ⊔ (F.K (cell a ℓ 2)).pow _)).map .fst)) ≤ ε * mass (cell a ℓ 2)) :
    ∀ᶠ F in l, ∃ Z, Φ.Into F tileProfile (2 * ε) (fun _ => Y) Z ∧ ∀ x ∈ P, F.width * (Nat.card ι - rk ((x.x Z).map .fst)) ≤ 16 * ε := by
  have q : 0 < 2 * ε := by positivity
  have c : IsCompact (Metric.closedBall 0 4⁻¹ ×ˢ univ : Set Posn) := (isCompact_closedBall ..).prod isCompact_univ
  have none : IsPatch ∅ := ⟨.empty, nofun⟩
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt p (Nat.card (ι ⊕ κ) * 4)
  simp only [← slab_boxAt_eq_cell] at h
  refine (exists_of_boxes (P := fun A => IsOpen A ∧ IsPatch A ∧ ∀ e > 2 * ε * mass (depthTwoCell A), ∀ᶠ F in l, ∃ Z, Φ.Piece F P Y (2 * ε) A e Z) c
    ⟨isOpen_empty, none, fun e o => .of_forall fun F => Piece.trivial q none isClosed_empty (by simpa [depthTwoCell, mass] using o)⟩ (fun u m => ?_) pos).elim
      fun A ⟨⟨o, a, k⟩, v⟩ => ?_
  swap
  · have b : IsPatch (_ \ A) := ⟨c.measurableSet.diff a.1, fun m => (mem_closedBall_zero_iff.1 m.1.1).trans (by norm_num)⟩
    filter_upwards [k (7 * ε) (by nlinarith [a.mass_le_three]), wide.eventually_ge_atTop 3] with F ⟨Z, k⟩ m
    obtain ⟨Z', k'⟩ := Piece.trivial (F := F) (P := P) (Y := Y) (e := ε) q b (c.isClosed.sdiff o) (by grw [b.mass_le, v.le]; linarith)
    replace k := k.append k' a b disjoint_sdiff_right m le_rfl
    refine ⟨_, k.into.mono fun α h u => ?_, fun x i => (k.onto (a.union b) m i).trans (by linarith)⟩
    exact (le_total |u.1| 4⁻¹).elim (fun i => h u (by simp [i])) fun i => (Φ.outside_of_zero (bump_eq_zero₂ i).le).trans_le q.le
  filter_upwards [h u, tendsto_sideOf (Ioo_mem_nhdsGT (show (0 : ℝ) < 12⁻¹ by simp))] with ℓ h s A n ⟨o, a, k⟩
  have b : IsPatch (boxAt u ℓ) := ⟨by simp, fun i => by
    have ⟨_, _⟩ := abs_le.1 (mem_closedBall_zero_iff.1 m.1)
    exact abs_le.2 ⟨by linarith [i.1.1], by linarith [i.1.2, s.2]⟩⟩
  refine ⟨o.union isOpen_boxAt, a.union b, fun d o => ?_⟩
  rw [slab_union_of_disjoint n, mass_add a.profile b.profile, mul_add] at o
  obtain ⟨c, o, o'⟩ := exists_between (lt_sub_iff_add_lt.2 o)
  filter_upwards [h, k c o, wide.eventually_ge_atTop 3] with F ⟨Z, into, cork, onto⟩ ⟨Z', k⟩ w
  have := mul_nonneg p.le b.profile.mass_nonneg
  have ⟨lo, hi⟩ := abs_le.1 cork
  refine (Piece.of_sup (P := P) into (lt_two_mul_self p) b closure_boxAt_ae_eq (lt_sub_comm.1 o') (by linarith) fun x i => ?_).elim
    fun _ h => ⟨_, k.append h a b n w (by linarith)⟩
  rw [excess_of_ge₂ le_top, ← x.x.rk_eq (Z ⊔ _), ← rk_exact .fst (x.x _), rk_top, Nat.card_sum, Nat.cast_add] at lo
  rw [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right (b := _ ⊓ _) |>.2 (inf_le_right.trans (by rw [← Lax.map_pow]; gcongr; exact le_sup_right)), rk_pow_inf_ker, x.x.rk_eq,
    mul_sub, mul_left_comm, F.rk_K b.profile (b.mass_le_three.trans w)]
  linarith [onto x i]

end HugePrime
end RankTwoForms.Integers
