import Gln.GaussianModel.RankTwo.Planes.Lines.RegularLines
import Gln.GaussianModel.RankTwo.Planes.Lines.Basic
import Gln.GaussianModel.RankTwo.Planes.Sheets.WordsAtStages
import Gln.GaussianModel.MaassForms.RichFields.MixtureHeight

noncomputable section
namespace RankTwoForms.Planes.Lines
open GaussianFoundations Maass Lattices Letters Sheets Finset Filter
open Codes (Sums)
open scoped BigOperators
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {d : ℕ} {A A' lip : ℝ}

theorem sums_expect {I : Type} [Fintype I] [Nonempty I] {e : I → L.Div → ℝ} {M} (H : ∀ i, Sums W (e i) M) : Sums W (fun V => 𝔼 i, e i V) M := by
  intro _ S V m d
  simp only [mul_expect, ← expect_sum_comm]; exact expect_le univ_nonempty fun i _ => H i S V m d

theorem expect_shift (u : Stage d) (f : Stage d → ℝ) : 𝔼 k, f (k * u) = 𝔼 k, f k := Fintype.expect_equiv (.mulRight u) _ _ fun _ => rfl

theorem mean_linked (g : ProblemGauge W d A lip) {V h P Q u} (m : Modulus W V) (c : Tied W V h lip d P Q u) :
    |𝔼 k, g.count P k + 𝔼 k, g.defect P k V - (𝔼 k, g.count Q k + 𝔼 k, g.defect Q k V)| ≤ A * h := by
  rw [← expect_add_distrib, ← expect_add_distrib, ← expect_shift u fun k => g.count P k + g.defect P k V, ← expect_sub_distrib]
  exact (abs_expect_le ..).trans (expect_le univ_nonempty fun k _ => g.linked k m c)

theorem exists_mean (g : ProblemGauge W d A lip) (o : 1 ≤ lip) : ∃ (Y : Rules W) (a : ℝ),
    (∀ P, Y.ex P = 𝔼 k, g.count P k - a) ∧ ∀ {V}, Modulus W V → ∀ P, Y.defect V P = 𝔼 k, g.defect P k V := by
  obtain ⟨Q, r, q, -⟩ := Maass.exists_neutral_partition (L := L) (p := fun _ : Bool => 1 / 2) (by simp) (by simp) Set.countable_empty
  obtain ⟨S, c, on⟩ := Q.exists_on
  have le := le_mul_of_one_le_right ((abs_nonneg _).trans (g.abs_le ⟨1, 1, 1, 0⟩ 1)) o
  let Y : Codes.Count W := {
    val _ := Q true, count P := 𝔼 k, g.count P k, defect V P := 𝔼 k, g.defect P k V, C := A * lip, sites := S, countable := c
    on _ := on _, rk_val _ := r _, bdl _ := (q _).1
    abs_le P := (abs_expect_le ..).trans (expect_le univ_nonempty fun k _ => (g.abs_le P k).trans le)
    defect_mem P m := ⟨expect_nonneg fun k _ => (g.defect_mem P k m).1, expect_le univ_nonempty fun k _ => (g.defect_mem P k m).2.trans le⟩
    ht_le z := (q _).2.trans_le (mul_nonneg (((abs_nonneg _).trans (g.abs_le ⟨1, 1, 1, 0⟩ 1)).trans le) z.pos.le)
    sums z _ S V m d := (sums_expect (fun k => g.sums k z) S V m d).trans (mul_le_mul_of_nonneg_right le z.pos.le)
    congruent m c := let ⟨_, c, _⟩ := Joined.congruent o c; (mean_linked g m c).trans (mul_assoc ..).ge
    flat {_ B e _ _ α} m l := by simpa [sub_eq_zero] using mean_linked g m (Iso.flat (B := B) (e := e) (α := α) (α' := 0) l).joined.choose_spec.1
    dist_le {V h P P'} m c := by
      have p P : 0 ≤ 𝔼 k, g.defect P k V := expect_nonneg fun k _ => (g.defect_mem P k m).1
      rw [distAt_eq m.1, dist_self]; linarith [p P, p P', mul_nonneg (((abs_nonneg _).trans (g.abs_le P 1)).trans le) c.nonneg] }
  exact ⟨Y.rules, _, fun _ => rfl, fun m _ => Y.rules_defect m⟩

def addGauge (f : ProblemGauge W d A lip) (g : ProblemGauge W d A' lip) : ProblemGauge W d (A + A') lip where
  count P k := f.count P k + g.count P k
  defect P k V := f.defect P k V + g.defect P k V
  abs_le P k := (abs_add_le ..).trans (add_le_add (f.abs_le P k) (g.abs_le P k))
  defect_mem P k _ m := by have := f.defect_mem P k m; have := g.defect_mem P k m; grind
  sums k z _ S V m d := by simp only [mul_add, sum_add_distrib]; linarith [f.sums k z S V m d, g.sums k z S V m d]
  linked k m c := by have := f.linked k m c; have := g.linked k m c; grind

variable (X : Script W d A) (ρ : Reader W X.T X.S X.J)

def wordGauge : ProblemGauge W d (100 * (A + 1)) X.lip where
  count P k := ρ.count (X.word P k)
  defect P k := ρ.defect (X.word P k)
  abs_le P k := (ρ.bounded (X.bounded P k)).1
  defect_mem P k _ m := ⟨ρ.defect_nonneg _ m, (ρ.bounded (X.bounded P k)).2 _ m⟩
  sums k z _ S V m d := (ρ.sums (X.size k z) S V m d).trans (by linarith [z.pos])
  linked k m c := (ρ.close m (X.close k m c)).1.trans (by linarith [c.nonneg (zero_le_one.trans X.one_le)])

structure Excess (K : ℝ) extends Rules W where
  uniform : Uniform toRules K
  unstable {V h P Q u} : Modulus W V → Tied W V h X.lip d P Q u → 𝔼 k, X.unstable.count Q k ≤ ex P + defect V P + K * h
  sq_le {V h P Q u} : Modulus W V → Tied W V h X.lip d P Q u →
    𝔼 k, (𝔼 t, distAt V (ρ.cell (X.word P (k * u)) t) (ρ.cell (X.word Q k) t)) ^ 2 ≤ 2 * (ex P + defect V P + K * h)

theorem nonempty_excess (X : Script W d A) (ρ) : Nonempty (Excess X ρ ((A + 100 * (A + 1)) * sizeConst)) := by
  obtain ⟨U, a, u, -⟩ := exists_mean X.unstable X.one_le
  obtain ⟨Z, b, z, -⟩ := exists_mean (wordGauge X ρ) X.one_le
  obtain ⟨Y, c, y, df⟩ := exists_mean (addGauge X.unstable (wordGauge X ρ)) X.one_le
  have A0 := (abs_nonneg _).trans (X.unstable.abs_le ⟨1, 1, 1, 0⟩ 1)
  have sums {P : Problem} {l} : P.Size l → Sums W (Y.defect · P) ((A + 100 * (A + 1)) * sizeConst * l) := fun ⟨Q, n, z, o⟩ _ S V m d =>
    (sum_congr rfl fun j i => by dsimp only; rw [Y.defect_eq (m j i) n, df (m j i)]).trans_le
      ((sums_expect (fun k => (addGauge X.unstable (wordGauge X ρ)).sums k (z.tame o)) S V m d).trans (mul_assoc ..).ge)
  simp only [addGauge, expect_add_distrib] at y df
  have least : c ≤ b := le_of_forall_pos_le_add fun ε e => by
    obtain ⟨r, p, q⟩ := ((U.coordinate.far 1 (half_pos e)).and (Z.coordinate.far 1 (half_pos e))).exists
    obtain ⟨ζ, p, q⟩ := (p.and q).exists
    have := U.ex_nonneg ⟨1, 1, 1, 0⟩; have k := Y.ex_nonneg ⟨1 * upper (ζ : Adele), r * 1, 1, 0⟩
    simp only [Rules.coordinate_toRules, u, z, y, X.unstable_one, expect_const_zero] at p q this k; linarith [p 1, q 1]
  have key {V h P Q v} (m : Modulus W V) (k : Tied W V h X.lip d P Q v) :
      let M := Y.ex P + Y.defect V P + (A + 100 * (A + 1)) * sizeConst * h
      Y.ex Q ≤ M ∧ 𝔼 k, X.unstable.count Q k ≤ M ∧ 100 * (A * h) + 𝔼 k, (wordGauge X ρ).defect P k V + 𝔼 k, (wordGauge X ρ).defect Q k V ≤ 2 * M := by
    have o := k.nonneg (zero_le_one.trans X.one_le)
    have n {A} (g : ProblemGauge W d A X.lip) P : 0 ≤ 𝔼 k, g.defect P k V := expect_nonneg fun k _ => (g.defect_mem P k m).1
    have s P : 0 ≤ 𝔼 k, X.unstable.count P k := expect_nonneg fun k _ => X.unstable_nonneg P k
    simp only [y, df m]
    refine ⟨?_, ?_, ?_⟩ <;> linarith [neg_le_of_abs_le (mean_linked X.unstable m k), neg_le_of_abs_le (mean_linked (wordGauge X ρ) m k), s P, s Q,
      z P ▸ Z.ex_nonneg P, z Q ▸ Z.ex_nonneg Q, n X.unstable P, n X.unstable Q, n (wordGauge X ρ) Q, mul_nonneg A0 o,
      mul_le_mul_of_nonneg_left two_le_sizeConst (show 0 ≤ (A + 100 * (A + 1)) * h by positivity)]
  refine ⟨Y, ⟨by have := sizeConst_pos; positivity, sums, fun m c => (key m (Joined.exact X.one_le c).choose_spec.1).1⟩, fun m c => (key m c).2.1, fun {V h P Q u} m c => ?_⟩
  have := expect_le_expect (s := univ) fun k _ => (ρ.close m (X.close k m c)).2
  rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const, expect_shift u fun k => ρ.defect (X.word P k) V] at this
  exact this.trans (key m c).2.2

variable {X ρ} in
theorem Excess.dist_le {K δ h} (Y : Excess X ρ K) (p : 0 < δ) (e : 2 * (K + 1) * h ≤ δ ^ 2) {V P Q u} (l : Y.ex P ≤ h) (m : Modulus W V)
    (c : Tied W V h X.lip d P Q u) : 𝔼 k, 𝔼 t, distAt V (ρ.cell (X.word P (k * u)) t) (ρ.cell (X.word Q k) t) ≤ δ + Y.defect V P / δ := by
  refine le_of_mul_le_mul_left ?_ (mul_pos two_pos p)
  grw [mul_expect, expect_le_expect fun _ _ => two_mul_le_add_sq .., expect_add_distrib, Fintype.expect_const, Y.sq_le m c]
  linarith [div_mul_cancel₀ (Y.defect V P) p.ne']

end RankTwoForms.Planes.Lines
