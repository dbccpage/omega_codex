import Gln.GaussianModel.RankTwo.Multipliers.Balls.Divisor.HammingLimit
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Local.LocalProportions
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.BallMass.HammingFlagAtPoint

namespace SteinbergRankThree.Descent.Tower.Mass
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology
open RankTwoForms (Fun Surf SubsystemClass subsystemClassMk)
open RankTwoForms.Surf RankTwoForms.SubsystemClass RankTwoForms.SubsystemClass.Blocks

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {I X Y : SubsystemClass (Fun k)} {θ θ' r : ℝ}

theorem localShare_nonpos {U : Set Site} {Z N B Z' N' A' R : (Fun k).Sub Unit} (x : S.FixedSub (subsystemClassMk Z N B)) (i : S.Ideal (subsystemClassMk Z' N' A'))
    (o : On U Z ∧ On U N ∧ On U B ∧ On Uᶜ Z' ∧ On Uᶜ N' ∧ On Uᶜ A') (c : S.V.const R) (l : R ≤ B ⊔ A') (h : Z ⊓ N' ≤ N ⊓ Z' ⊔ R) :
    S.localShare (subsystemClassMk Z' N' A') (subsystemClassMk Z N B) ≼ 0 := by
  obtain ⟨z, n, b, z', n', a'⟩ := o
  have j := x.whole.ideal.mul i
  have e := div_mul_full i x.whole
  have w := x.add i.1
  rw [mul_comm] at e
  rw [whole_subsystemClassMk, full_sys, RankTwoForms.subsystemClassMk_mul n n b z' n' a'] at j e
  rw [localShare, RankTwoForms.SubsystemClass.add_comm]
  rw [RankTwoForms.subsystemClassMk_add z n b z' n' a'] at w ⊢
  have ⟨kj, lj, kn, _⟩ := over_subsystemClassMk.1 j.isOver
  have zero {C} (h : C ≤ R) : exc C (B ⊔ A') = 0 := excess_eq_zero₂.2 (h.trans l)
  have u := div_le_div_sup j (j.1.of_le (S.V.const.inf c kn) inf_le_right) (by rw [zero (inf_le_right.trans inf_le_left), zero inf_le_left])
  rw [zero inf_le_left, zero_div, zero_smul, add_zero, e] at u
  refine (u.trans (div_anti w (j.1.of_le (Class.sup _ kj (S.V.const.inf c kn)) (sup_le lj inf_le_right)) (RankTwoForms.subsystemClassMk_le (sup_le ?_ le_sup_left)))).congr (by module)
  rw [← sup_inf_assoc_of_le _ lj]
  exact le_inf h (inf_le_inf_right _ (over_subsystemClassMk.1 x.1).2.1)

theorem fixed_pow (x : S.FixedSub X) (m : ℕ) : S.FixedSub (X ^ m) := ⟨x.1.pow m, by simpa using x.2.pow m⟩

theorem localShare_pow (i : S.Ideal I) (x : S.FixedSub X) (h : S.localShare I X ≼ 0) : ∀ m : ℕ, S.localShare (I ^ m) (X ^ m) ≼ 0
  | 0 => (localShare_le_div (i.pow 0) (fixed_pow x 0)).trans (by rw [pow_zero, ← full_one, div_full])
  | m + 1 => (localShare_mul_mul (i.pow m) i (fixed_pow x m) x).trans (by simpa using (localShare_pow i x h m).add h)

variable (S) in
def Within (θ : ℝ) (X I : SubsystemClass (Fun k)) : Prop :=
  ∃ Z N A B, subsystemClassMk Z N A = X ∧ S.FixedSub (subsystemClassMk Z N B) ∧ A ≤ B ∧ θ * exc N A ≤ exc N B ∧ S.localShare I (subsystemClassMk Z N B) ≼ 0

variable [IsRich k] (i : S.Ideal I)
include i

theorem within_of_share (x : S.FixedSub X) (h : X.share = 0) : Within S 1 X I := by
  obtain ⟨Z, N, A, rfl⟩ := X.exists_rep
  exact ⟨Z, N, A, A, rfl, x, le_rfl, by simp, by simpa only [h, zero_smul] using localShare_le_smul i x⟩

theorem Within.add (h : Within S θ X I) (h' : Within S θ' Y I) (p : 0 ≤ θ') : Within S (θ * θ') (X + Y) I := by
  obtain ⟨Z, N, A, B, rfl, x, l, r, h⟩ := h
  obtain ⟨Z', N', A', B', rfl, y, l', r', h'⟩ := h'
  obtain ⟨T, t, z, n, a, b⟩ := Site.exists_large ((eventually_on Z).and ((eventually_on N).and ((eventually_on A).and (eventually_on B))))
  obtain ⟨T', t', z', n', a', b'⟩ := Site.exists_large ((eventually_on Z').and ((eventually_on N').and ((eventually_on A').and (eventually_on B'))))
  obtain ⟨g, d⟩ := Site.exists_disjoint t' t
  have o {C : (Fun k).Sub Unit} (c : On T' C) := On.compl (On.image c g) d
  have e := RankTwoForms.subsystemClassMk_add z n b (o z') (o n') (o b')
  rw [RankTwoForms.subsystemClassMk_perm] at e
  refine ⟨_, _, _, B ⊔ perm g B', (RankTwoForms.subsystemClassMk_add z n a (o z') (o n') (o a')).symm.trans (by simp), e ▸ x.add y, sup_le_sup l (by simpa), ?_, .ofNef fun ξ f => ?_⟩
  · rw [excess_inf_sup_of_on_compl₂ n a (o n') (o a'), excess_inf_sup_of_on_compl₂ n b (o n') (o b'), mul_mul_mul_comm]
    simpa using mul_le_mul r r' (mul_nonneg p (exc_nonneg ..)) (exc_nonneg ..)
  · have u := (h.add h').dot f
    rw [dot_add_right, i.isExact f x, i.isExact f y, ← add_mul, add_zero] at u
    rw [← e, i.isExact f (x.add y)]
    exact (mul_le_mul_of_nonneg_right (le_of_add_le_of_nonneg_left (RankTwoForms.Spot.share_add_le _ x.1 y.1) (RankTwoForms.Spot.share_nonneg ..))
      (by simpa using (RankTwoForms.Surf.div_nonneg i.1).dot f)).trans u

variable (h : Within S θ X I) (x : S.FixedSub X) (p : 0 ≤ θ)
include h x p

theorem Within.le_div {m s t : ℕ} (l : m + s ≤ t + 1) (n : ℕ) :
    (((X.hamming n t).share - binTail (1 - θ) n s) * m) • S.div I ≼ S.div (X.hamming n t) := by
  have key : S.localShare (I ^ m) (X.hamming n t) ≼ binTail (1 - θ) n s • S.div (I ^ m) := .ofNef fun ξ f => by
    obtain ⟨Z, N, A, B, rfl, y, le, r, h⟩ := h
    have zero := (localShare_pow i y h m).dot f
    rw [(i.pow m).isExact f (fixed_pow y m), dot_zero_right] at zero
    rw [(i.pow m).isExact f (x.hamming n t), dot_smul_right]
    obtain e | e := (dot_zero_right ξ ▸ (RankTwoForms.Surf.div_nonneg (i.pow m).1).dot f).eq_or_lt
    · simp [← e]
    gcongr
    refine (share_hamming_le x.1 y.1 ((nonpos_of_mul_nonpos_left zero e).antisymm (RankTwoForms.Spot.share_nonneg ..)) l n).trans
      (binTail_mono (share_nonneg _) ?_ (by linarith) ..)
    rw [share_subsys, div_le_iff₀ (over_subsystemClassMk.1 x.1).2.2.2.2]
    simp only [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_of_le_right le] at r ⊢
    linarith
  obtain ⟨C, N, A, e⟩ := (X.hamming n t).exists_rep
  exact (((cls_quot_le (i.pow m) (x.hamming n t) e.symm).add key).add
    ((nef_cls (sys N (A ⊔ C))).smul (sub_nonneg.2 (x.hamming n t).1.share_le_one)).nonneg).congr (by rw [RankTwoForms.Surf.div_pow i]; module)

theorem Within.le_divisor (o : θ ≤ 1) (l : 1 - θ < r / 2) (room : r < X.share) : (r / 2) • S.div I ≼ S.cls X.whole - limit S X r := by
  have z : 0 < r := by linarith
  have rare := tendsto_binTail_zero (sub_nonneg.2 o) (by linarith) (k := fun n => ⌈r / 2 * n⌉₊) l (.of_forall fun _ => Nat.le_ceil _)
  have t := (((tendsto_share_term x.1 z.le room).sub rare).mul (tendsto_floor (half_pos z).le)).smul_const (S.div I)
  rw [sub_zero, one_mul] at t
  refine RankTwoForms.SubsystemClass.Blocks.le_of_tendsto t (tendsto_div x z.le room) (.of_forall fun n => ?_)
  refine ((h.le_div i x p (m := ⌊r / 2 * n⌋₊) (s := ⌈r / 2 * n⌉₊) (t := ⌈r * n⌉₊) ?_ n).smul (inv_nonneg.2 n.cast_nonneg)).congr (by module)
  have : 0 ≤ r / 2 * n := by positivity
  rify
  linarith [Nat.floor_le this, Nat.ceil_lt_add_one this, Nat.le_ceil (r * n)]

end SteinbergRankThree.Descent.Tower.Mass
