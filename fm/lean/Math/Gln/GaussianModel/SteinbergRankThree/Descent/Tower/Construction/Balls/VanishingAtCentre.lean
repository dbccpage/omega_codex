import Gln.GaussianModel.RankTwo.Multipliers.Balls.Centre
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.Defs

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf SubsystemClass

variable {K K' L M : Ground} {N A : (Fun K.k).Sub Unit} {X Y : Sys (Fun K.k)}

namespace Origin₃
variable (O : Origin₃ K) (z : Centre K L) (B : Ball) (n : ℕ)

@[simp] theorem whole_hamming₄ : (O.ham z B n).whole = (Fun.map z.emb).sysMap (O.prod B.members) ^ n := by simp [ham]
theorem fixed_hamming : L.S.FixedSub (O.ham z B n) := (z.fixed_vanishing (O.fixed_prod _)).hamming ..
theorem isIdeal : L.S.Ideal (O.ideal z B n) := (O.fixed_hamming z B n).ideal
theorem hamming_le_ideal : O.ham z B n ≤ O.ideal z B n := (O.fixed_hamming z B n).le_complete
@[simp] theorem div_ideal : L.S.div (O.ideal z B n) = L.S.div (O.ham z B n) := (O.fixed_hamming z B n).div_complete
@[simp] theorem whole_ideal : (O.ideal z B n).whole = (Fun.map z.emb).sysMap (O.prod B.members) ^ n := by rw [← whole_eq_of_le (O.hamming_le_ideal z B n), whole_hamming₄]
theorem hamming_push (f : L.Hom M) : O.ham (z.push f) B n = f.subsystemClassMap (O.ham z B n) := by simp [ham, z.vanishing_push]

theorem hamming_restrict (z : Centre K' L) (f : K.Hom K') : O.ham (z.restrict f) B n = (O.map f).ham z B n := by
  rw [ham, ham, prod_map, z.vanishing_restrict f (O.fixed_prod _).isOver]

variable {O B} in
theorem Proper.mono {B'} (h : O.Proper B) (l : B ≤ B') : O.Proper B' := by
  obtain ⟨t, e⟩ := Multiset.le_iff_exists_add.1 l.1
  have x (s) := (O.fixed_prod s).isOver
  have y (s) := K.centre.over_vanishing (x s)
  unfold Proper at h ⊢
  rw [e, prod_add, Centre.vanishing_mul _ (x _) (x _), (y _).share_add (y _)]
  linarith [l.2, mul_nonneg (sub_nonneg.2 (y B.members).share_le_one) (K.centre.vanishing (O.prod t)).share_nonneg]

theorem eventually_proper : ∀ᶠ B in atTop, O.Proper B := by
  obtain ⟨m, p⟩ := O.exists_share_pos K.centre
  exact eventually_atTop.2 ⟨⟨{m}, _, div_pos p (by norm_num : (0 : ℝ) < 5)⟩, fun _ => Proper.mono (by unfold Proper; linarith)⟩

variable {O B}

theorem Proper.lt (h : O.Proper B) : 4 * B.radius < (z.vanishing (O.prod B.members)).share := lt_of_lt_of_eq h (Centre.share_vanishing _ z (O.fixed_prod _).isOver)

@[simp] theorem proper_map (f : K.Hom K') : (O.map f).Proper B ↔ O.Proper B := by
  have x := (O.fixed_prod B.members).isOver
  rw [Proper, Proper, prod_map, ← Centre.vanishing_restrict _ f x, Centre.share_vanishing _ K.centre x]

end Origin₃
end RankTwoForms
