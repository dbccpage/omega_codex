import Gln.GaussianModel.RankTwo.Lift.TwistedBlock.RuzsaApplications
import Gln.GaussianModel.RankTwo.Lift.TwistedBlock.UnitDivisibleLattices
import Gln.GaussianModel.RankTwo.Lift.Basic.GeneralMatrixBound

noncomputable section

namespace RankTwoForms.Lift.Kit

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝒦 : Kit K P} {B F N Q : Amb K P} {U T : Set Site} {W Z Γ : K.Mod Unit}
  {Θ ε a n s : ℝ} {i : Bool}

theorem dim_le_sq_mul (𝒦 : Kit K P) (N : Amb K P) (θ X) (n : 𝒦.Frame N := by amb) (h : θ ∈ Set.Icc 0 𝒦.H := by degs) (x : X ≤ N.source := by amb) :
    𝒦.dim N θ X ≤ 𝒦.H ^ 2 * N.share 𝒦.w θ X + 𝒦.η := by
  have := N.share_nonneg 𝒦.w θ X
  grw [𝒦.dim_le_share N θ X, show N.vol ≤ 𝒦.H ^ 2 by linarith [n.vol_le]]

namespace Block

variable (b : 𝒦.Block Θ ε a B U W) (G : IsGeneral (𝒦.admissibleTestSubmodules B (U ∪ T)) U T W Γ) (m : Q.IsMatrix B n) (eq : .const (U ∪ T) Γ = Q)
  (hn : a ∈ Set.Icc n (2 * n)) (hs : s ∈ Set.Icc 0 (ε ^ 3)) (late : 𝒦.Late N) (g : N.gen ∈ Set.Icc 3 4) (d : Disjoint N.sites Q.sites)
  (deg : N.deg i ≤ 1 + ε ^ 3) (deg' : N.deg (!i) ≤ Θ + ε ^ 3) (size : N.size ≤ a / 2)

include b G m eq hn hs late g d deg deg' size

theorem no_solutions (z : Z ≤ (N * Q).source) :
    𝒦.dim (N * Q) s Z ≤ 101 * (Θ * ε ^ 4) + 𝒦.H ^ 2 * ((N * Q).share (𝒦.page !i) s Z + (N * B).share 𝒦.w s Z) := by
  obtain ⟨_, _, _, _, _, _, _⟩ := b.facts
  have room := b.room
  obtain ⟨q, -, _, _, rank⟩ := id m
  have e : Q.source = Γ := by rw [← eq]; rfl
  have : U ∪ T ⊆ Q.sites := by rw [← eq]; rfl
  rw [q.rank, e] at rank
  clear eq
  obtain ⟨S, _, _⟩ := exists_lies Z
  obtain ⟨D, E, sep, _⟩ := 𝒦.exists_separator' _ (Q.sites ∪ N.sites ∪ S) b.depth_mem
  have := sep.plain
  have := sep.le
  have := sep.lies i
  have := sep.lies !i
  have := sep.size
  have := sep.gen
  have n0 := m.pos
  have : 𝒦.Frame (N * D) := by amb
  have z' : Z ≤ (N * B).source := z.trans (by amb)
  have sum := sep.dim_le (N * Q) s Z
  have off := 𝒦.dim_le_sq_mul (N * Q * D) s (Z * E !i)
  have van (i) : D.share (𝒦.page !i) s (E i) ≤ 𝒦.η := (Amb.share_mono _ hs.2 (le_refl (E i))).trans (sep.share i)
  grw [← 𝒦.share_page_add_share_page_not !i, (N * Q).share_mul_le_left (𝒦.page !i) D s Z (E !i), (N * Q).share_mul_le_right (𝒦.page !!i) D s Z (E !i), van !i] at off
  have x : N.source * E i ≤ (N * D).source := by amb
  have hall := 𝒦.dim_hall (e := 50 * a * (Θ * ε ^ 4)) G (N * D) s (N.source * E i) rank.ge fun Y y o =>
    (mul_le_mul_of_nonneg_right hn.1 (𝒦.dim_nonneg (N * D) s Y)).trans <|
      b.enlarges (i := i) hs (by amb) (by degs) (by sites) (by degs [sep.deg i]) (by degs [sep.deg !i]) (by degs) (y.trans x) (by sites)
        (by grw [(N * D).share_le_share _ s y, N.share_source_mul _ D s (E i), van i])
  have on := 𝒦.solutions_le m (N * D) s (N.source * E i) (Z * E i) (by rw [mul_right_comm]; exact mul_le_mul_of_apart z le_rfl)
  rw [mul_right_comm N D Q, e] at on
  have eqs := 𝒦.dim_le_sq_mul (N * B * D) s (Z * E i)
  grw [(N * B).share_mul_le_left _ D s Z (E i), mul_right_comm N B] at eqs
  have Θε := mul_le_mul_of_nonneg_right b.two_le (pow_pos b.ε_pos 4).le
  have : 𝒦.dim (N * D) s (N.source * E i) - 100 * (Θ * ε ^ 4) - 𝒦.η ≤ 𝒦.dim (N * D * B) s (N.source * E i * Γ) / n := by
    rw [le_div_iff₀ n0]
    linarith only [hall, le_mul_of_one_le_right 𝒦.η_pos.le (show 1 ≤ n by linarith only [room, hn.2]),
      mul_le_mul_of_nonneg_right hn.2 (show 0 ≤ Θ * ε ^ 4 by linarith only [Θε, pow_pos b.ε_pos 4])]
  cases i <;> simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false] at sum off ⊢ <;>
    linarith only [sum, off, on, eqs, this, Θε, b.tiny 0, b.tiny 2, b.less 0 10 0 4]

theorem dim_solutions_le_deg_mul_share (f : 𝒦.Plain F) (g' : F.gen = 0) (rod : F.deg (!i) = 0) (size' : F.size ≤ a) (d' : Disjoint (N * Q).sites F.sites)
    (z : Z ≤ (N * Q * F).source) (off : (N * Q * F).share (𝒦.page !i) s Z ≤ 𝒦.η) :
    𝒦.dim (N * Q * F) s Z ≤ F.deg i * N.deg (!i) * (N * Q * F).share 𝒦.w s Z + 102 * (Θ * ε ^ 4) + 𝒦.H ^ 2 * (N * B * F).share 𝒦.w s Z := by
  have room := b.room
  obtain ⟨q, v, sub, le, rank⟩ := id m
  have o : 𝒦.Over (N * Q) (N * B) :=
    ⟨N, B, Q, late.valid, v, q, d, sub, le, by rw [rank, mul_div_cancel_right₀ _ v.rank_pos.ne']; degs, rfl, rfl⟩
  have fr : 𝒦.Frame (N * Q) := by amb
  have hs' : s ∈ Set.Icc 0 𝒦.H := by degs
  obtain ⟨u, hu, lies, r, gen, cut⟩ := 𝒦.cut (S := ∅) fr.late f (by degs) rod d' (by amb) hs' z (by simp)
  obtain ⟨S, _, c, l⟩ := Lies.exists_countable lies
  have vf := Data.Plain.valid f
  have q' : (Amb.const S u : Amb K P).IsConst := Amb.isConst_const c l (hu.trans vf.integral) (r ▸ vf.rank_pos)
  have df : F.deficit 𝒦.w s u ≤ 𝒦.η := by rw [F.deficit_eq]; linarith only [gen]
  obtain ⟨Y, y, hY, pages, sol⟩ := o.exists_quotient F (.const S u) s Z r (df.trans (𝒦.η_le 9))
  have none := b.no_solutions (N := N * .const S u) (i := i) (Z := Y) G m eq hn hs (by amb) (by degs) (by sites) (by degs) (by degs) (by degs)
    (by rwa [mul_right_comm])
  simp only [mul_right_comm N (.const S u)] at none
  grw [pages, sol, off] at none
  have low := 𝒦.dim_le_mul (N * Q) F s (N * Q).source u
  have := F.deficit_nonneg 𝒦.w s u
  grw [show (N * Q).vol ≤ 𝒦.H ^ 2 by linarith only [fr.vol_le], df] at low
  rw [𝒦.dim_sup_eq (N * Q * F) s Z ((N * Q).source * u), Amb.mul_deg, q.deg] at cut
  rw [Amb.const_source] at hY
  linarith only [hY, cut, low, none, 𝒦.le_dim fr hs', mul_le_mul_of_nonneg_right b.two_le (pow_pos b.ε_pos 4).le, b.tiny 0, b.tiny 2, b.tiny 11,
    b.less 0 10 0 4]

end Block

end RankTwoForms.Lift.Kit
