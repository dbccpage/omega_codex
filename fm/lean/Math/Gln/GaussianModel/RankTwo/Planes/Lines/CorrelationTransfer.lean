import Gln.GaussianModel.RankTwo.Planes.Lines.AlphabetExcess

noncomputable section
namespace RankTwoForms.Planes.Lines
open GaussianFoundations Maass Lattices Letters Sheets Finset Filter Lin.Sub
open Codes (Sums)
open scoped BigOperators MatrixGroups
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {d : ℕ} {A K δ h : ℝ} {r : Leg} {V : L.Div} {M : ℕ}

theorem eventually_ample (W : AllFields τ L) (l : (1 : ℝ) ≤ r) (k : 0 < h) (big : 6 * r ≤ h * M * h) (B : G) (C) :
    ∀ᶠ ζ : ℕ in atTop, ∃ (V : Fin M → L.Div) (Δ : ℝ), Pairwise (fun j k => V j ⊓ V k = 0) ∧ Problem.Bound ⟨B, r, 1, ζ⟩ (h * (#(univ : Finset (Fin M)) * Δ)) ∧ C ≤ h * Δ ∧
      ∀ j, Modulus W (V j) ∧ ddeg (V j) = Δ ∧ Problem.Bound ⟨B, r, 1, j.1⟩ (h * Δ) ∧
        ∀ d lip, Tied W (V j) h lip d ⟨B, r, 1, ζ⟩ ⟨B, r, 1, j.1⟩ 1 := by
  rw [← Leg.coe_one] at l
  obtain ⟨C', gen⟩ := exists_generic' (fun j : Fin M => j.1) 1 (by simp) (fun i j n => by simpa [Fin.val_inj] using n.symm) ⌊(r : ℝ) / (1 : Leg)⌋₊
  have t : Tendsto (fun ζ : ℕ => h * Real.log ζ / 2) atTop atTop :=
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop k).atTop_div_const two_pos
  choose b bound using fun j : Fin M => Problem.exists_bound ⟨B, r, 1, j.1⟩
  have large := (t.const_mul_atTop k).eventually_ge_atTop
  filter_upwards [gen, eventually_bound B l, t.eventually_gt_atTop 0, t.eventually_ge_atTop (h * C'), large C, eventually_all.2 fun j => large (b j)]
    with ζ ⟨D, d, H⟩ z p half c low
  let V j := (h * (1 : Leg)) • depthDiv W (D j)
  have deg j : h * Real.log ζ / 2 ≤ ddeg (V j) := by simp [V]; nlinarith [(H j).1]
  have m j : Modulus W (V j) := (modulus_depthDiv (H j).2.nonneg (by rw [degree_depthDiv]; nlinarith [(H j).1])).smul (by positivity)
  have o j := (m j).smul (div_pos p (m j).pos)
  have le j : (h * Real.log ζ / 2 / ddeg (V j)) • V j ≤ V j := smul_le_of_le_one_left (m j).nonneg ((div_le_one (m j).pos).2 (deg j))
  exact ⟨_, _, fun j i ne => ((inf_le_inf (le j) (le i)).trans (smul_inf_smul (by positivity) (depthDiv_inf (H j).2.nonneg (H i).2.nonneg (d ne))).le).antisymm
    (le_inf (o j).nonneg (o i).nonneg), z.mono (by rw [card_fin]; nlinarith [Real.log_natCast_nonneg ζ]), c,
    fun j => ⟨o j, by simp [(m j).pos.ne'], (bound j).mono (low j), fun _ _ => .integers (by simpa only [Pi.one_apply, one_mul] using (H j).2) l k.le (le j)⟩⟩

theorem rk_inf_sub_le (p : PosDiv V) (X Y E : L.Sub Unit) : rk (X ⊓ E) - rk (Y ⊓ E) ≤ distAt V X Y + (dist Y E - distAt V Y E) := by
  have a := rk_inf_eq_dist (red V X) (red V Y)
  have b := rk_mono (inf_le_right (a := red V X) (b := red V Y))
  simp only [Spec.rk_eq, ← distAt_eq p] at a b
  rw [rk_inf_eq_dist, rk_inf_eq_dist]
  linarith [distAt_le_dist p X E, distAt_le_dist p Y E, distAt_triangle p Y X E, distAt_comm p X Y]

section
variable {T : Type} [Fintype T] (F F' E : Stage d → T → L.Sub Unit)

def loss (V : L.Div) : ℝ := 𝔼 k, 𝔼 t, (dist (F k t) (E k t) - distAt V (F k t) (E k t))

theorem abs_meet_sub_le (p : PosDiv V) : |𝔼 k, meet (F k) (E k) - 𝔼 k, meet (F' k) (E k)| ≤ 𝔼 k, 𝔼 t, distAt V (F k t) (F' k t) + loss F E V + loss F' E V := by
  simp only [meet, loss, ← expect_add_distrib, ← expect_sub_distrib]
  refine (abs_expect_le ..).trans (expect_le_expect fun k _ => (abs_expect_le ..).trans (expect_le_expect fun t _ => abs_sub_le_iff.2 ⟨?_, ?_⟩))
  · linarith [rk_inf_sub_le p (F k t) (F' k t) (E k t), distAt_le_dist p (F k t) (E k t)]
  · linarith [rk_inf_sub_le p (F' k t) (F k t) (E k t), distAt_le_dist p (F' k t) (E k t), distAt_comm p (F k t) (F' k t)]
end

variable {X : Script W d A} {ρ : Reader W X.T X.S X.J} {E : Stage d → X.T → L.Sub Unit}

variable (ρ) in
theorem sums_loss (b : ∀ k t, Bdl (E k t)) {P : Problem} {l} (z : Tame P l) (e : 𝔼 k, 𝔼 t, ht (E k t) ≤ l) (g : Stage d → Stage d) :
    Sums W (loss (fun k => ρ.cell (X.word P (g k))) E) (2 * (A + 1) * l) := by
  intro _ S V m d
  have : 𝔼 k, 𝔼 t, ht (ρ.cell (X.word P (g k)) t) ≤ A * l :=
    expect_le univ_nonempty fun k _ => (ρ.ht_cell _).trans ((div_le_iff₀' (by positivity)).2 (X.size _ z).1)
  simp only [loss, mul_expect, ← expect_sum_comm]
  refine (expect_le_expect fun k _ => expect_le_expect fun t _ => sum_distAt_liouville (fun j i => (m j i).nonneg) d (ρ.bdl _ t) (b k t)).trans ?_
  simp only [expect_add_distrib, ← mul_expect]; linarith

theorem expect_le_of_sums {J : Type} {S : Finset J} {V : J → L.Div} {e Δ} (H : Sums W e (K * (h * (#S * Δ)))) (o : S.Nonempty)
    (m : ∀ j, Modulus W (V j) ∧ ddeg (V j) = Δ) (d : Pairwise fun j k => V j ⊓ V k = 0) : 𝔼 j ∈ S, e (V j) ≤ K * h := by
  have := H S V (fun j _ => (m j).1) (d.set_pairwise _)
  simp only [m, ← mul_sum] at this
  rw [expect_eq_sum_div_card, div_le_iff₀ (by positivity)]
  exact le_of_mul_le_mul_left (by linarith) ((m o.choose).1.pos.trans_eq (m _).2)

namespace Excess
variable (Y : Excess X ρ K) {B : G} [NeZero M] (k : 0 < h) (o : (1 : ℝ) ≤ r) (big : 6 * r ≤ h * M * h) (l : Regular Y.toRules h r B)
include k o big l

theorem unstable_le : 𝔼 k, 𝔼 j : Fin M, X.unstable.count ⟨B, r, 1, j⟩ k ≤ (2 * K + 1) * h := by
  obtain ⟨ζ, l, V, Δ, d, s, -, H⟩ := (l.and (eventually_ample W o k big B 0)).exists
  have a := expect_le_of_sums (e := (Y.defect · ⟨B, r, 1, ζ⟩)) (K := K) (h := h) (S := univ) (Y.uniform.sums s.size) univ_nonempty (fun j => ⟨(H j).1, (H j).2.1⟩) d
  rw [expect_comm]
  refine (expect_le_expect (g := fun j => Y.defect (V j) ⟨B, r, 1, ζ⟩ + (K + 1) * h) fun j _ => ?_).trans ?_
  · linarith [Y.unstable (H j).1 ((H j).2.2.2 _ _)]
  rw [expect_add_distrib, Fintype.expect_const]; linarith

theorem transfer (p : 0 < δ) (e : 2 * (K + 1) * h ≤ δ ^ 2) (b : ∀ k t, Bdl (E k t)) (g) : ∀ᶠ ζ : ℕ in atTop,
    |𝔼 k, meet (ρ.cell (X.word ⟨B, r, 1, ζ⟩ (k * g))) (E k) - 𝔼 k, 𝔼 j : Fin M, meet (ρ.cell (X.word ⟨B, r, 1, j⟩ (k * g))) (E k)| ≤
      δ + (K / δ + 4 * (A + 1)) * h := by
  filter_upwards [l, eventually_ample W o k big B (𝔼 k, 𝔼 t, ht (E k t))] with ζ l ⟨V, Δ, d, s, low, H⟩
  have m j := And.intro (H j).1 (H j).2.1
  rw [expect_comm, ← Fintype.expect_const (ι := Fin M) (𝔼 k, meet _ (E k)), ← expect_sub_distrib]
  refine ((abs_expect_le ..).trans (expect_le_expect (g := fun j => δ + Y.defect (V j) ⟨B, r, 1, ζ⟩ / δ +
    loss (fun k => ρ.cell (X.word ⟨B, r, 1, ζ⟩ (k * g))) E (V j) + 2 * (A + 1) * h) fun j _ => (abs_meet_sub_le _ _ E (m j).1.toPosDiv).trans ?_)).trans ?_
  · obtain ⟨v, -, z, c⟩ := H j
    gcongr ?_ + _ + ?_
    · have := Y.dist_le p e l v (c _ _)
      rw [← expect_shift g] at this
      simpa [mul_assoc] using this
    · simpa using expect_le_of_sums (S := {j}) (h := h) (sums_loss ρ b (by simpa using z.tame) (by simpa using low) (· * g)) (by simp) m d
  simp only [expect_add_distrib, Fintype.expect_const, ← expect_div]
  grw [expect_le_of_sums (e := (Y.defect · ⟨B, r, 1, ζ⟩)) (K := K) (h := h) (S := univ) (Y.uniform.sums s.size) univ_nonempty m d, expect_le_of_sums (sums_loss ρ b s.tame
    (low.trans ((le_mul_of_one_le_left (H 0).2.2.1.pos.le (Nat.one_le_cast.2 univ_nonempty.card_pos)).trans_eq (mul_left_comm ..))) (· * g)) univ_nonempty m d]
  exact le_of_eq (by ring)

end Excess
end RankTwoForms.Planes.Lines
