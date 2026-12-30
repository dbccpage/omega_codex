import Gln.GaussianModel.MaassForms.Variety.Classes
import Gln.GaussianModel.MaassForms.Variety.Hull.Main
import Gln.GaussianModel.MaassForms.Variety.Degree.Main

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X Y X' Y' Z R : ∀ n, Sys (Ω n)} {ε δ ε' δ' : ℝ}

theorem rational_iff_moves' (o : 𝓕.Over X) {a : ι → ℝ} : (𝓕.Rational X ∧ ∀ i, 𝓕.deg X i ≤ a i) ↔ ∀ i, ∀ ε > 0, ∀ᶠ n in 𝓕.𝒰, ∃ B, Bdl B ∧
    dist B (((𝓕.term n).height i).emb ((X n).source ⊓ (X n).kernel)) ≤ ε * (X n).rank ∧ ht B ≤ (a i + ε) * 𝓕.unit n * (X n).rank := by
  have := rational_iff_moves (𝓕 := 𝓕) (a := a) (N := fun n => (X n).source) (A := fun n => (X n).kernel)
  simp only [Sys.sys_source] at this
  exact this o

theorem rational_slow_diagonal {X : ℕ → ∀ n, Sys (Ω n)} {u : ℕ → I → ℕ} {a : ι → ℝ}
    (h : ∀ ε > 0, ∀ᶠ m in atTop, (𝓕.scale (u m)).Rational (X m) ∧ ∀ i, (𝓕.scale (u m)).deg (X m) i ≤ a i + ε) :
    ∀ᶠ k in 𝓕.slow, (𝓕.scale fun n => u (k n) n).Rational (fun n => X (k n) n) ∧ ∀ i, (𝓕.scale fun n => u (k n) n).deg (fun n => X (k n) n) i ≤ a i := by
  have o := slow_of_eventually (l := (𝓕.𝒰 : Filter I)) ((h 1 one_pos).mono fun m h => h.1.over)
  have e (i) (j : ℕ) := slow_of_eventually (l := (𝓕.𝒰 : Filter I)) ((h (1 / (j + 1)) (by positivity)).mono fun m h =>
    (rational_iff_moves' h.1.over).1 h i (1 / (j + 1)) (by positivity))
  filter_upwards [o, eventually_all.2 fun i => eventually_countable_forall.2 (e i)] with k o e
  refine (rational_iff_moves' (𝓕 := 𝓕.scale _) o).2 fun i ε p => ?_
  obtain ⟨j, lt⟩ := exists_nat_one_div_lt (half_pos p)
  filter_upwards [e i j] with n ⟨B, b, d, h⟩
  have r := (X (k n) n).rank_nonneg
  refine ⟨B, b, d.trans (by gcongr; linarith), h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (unit_pos ..).le) r)⟩

namespace Order
variable (𝓕)

def Within (ε δ : ℝ) (X Y : ∀ n, Sys (Ω n)) : Prop :=
  ∃ Z, 𝓕.Rational Z ∧ (∀ i, 𝓕.deg Z i ≤ δ) ∧ ∀ᶠ n in 𝓕.𝒰, Sys.Covers (𝓕.const n) ε (Y n * Z n) (X n)

def IsCoveredByLineBundle (X Y : ∀ n, Sys (Ω n)) : Prop := ∀ ε > 0, ∀ᶠ m : ℕ in atTop, Within 𝓕 ε (ε * m) (X ^ m) (Y ^ m)

variable {𝓕}

theorem Within.mono (h : Within 𝓕 ε δ X Y) (e : ε ≤ ε') (d : δ ≤ δ') : Within 𝓕 ε' δ' X Y :=
  h.imp fun _ h => ⟨h.1, fun i => (h.2.1 i).trans d, h.2.2.mono fun _ h M m Λ l => (h M m Λ l).trans (by gcongr)⟩

theorem Within.of_covers (h : ∀ᶠ n in 𝓕.𝒰, Sys.Covers (𝓕.const n) ε (Y n) (X n)) (d : 0 ≤ δ) : Within 𝓕 ε δ X Y := ⟨1, .one, by simp [d], by simpa⟩

theorem Within.mul_self (z : 𝓕.Rational Z) (d : ∀ i, 𝓕.deg Z i ≤ δ) : Within 𝓕 0 δ (Y * Z) Y := ⟨Z, z, d, .of_forall fun _ _ _ _ _ => by simp⟩

theorem Within.trans (h : Within 𝓕 ε δ X Y) (h' : Within 𝓕 ε' δ' Y R) : Within 𝓕 (ε + ε') (δ + δ') X R := by
  obtain ⟨Z, z, d, c⟩ := h
  obtain ⟨Z', z', d', c'⟩ := h'
  refine ⟨Z' * Z, z'.mul z, fun i => by linarith [deg_mul z' z i, d i, d' i], ?_⟩
  filter_upwards [c, c', z.over] with n c c' o M m Λ l
  have a := c M m Λ l
  have b := c' _ (o.top.mul m) Λ l
  simp only [Pi.mul_apply, mul_assoc] at a b ⊢
  linarith

theorem Within.mul_right (h : Within 𝓕 ε δ X Y) (r : 𝓕.Over R) : Within 𝓕 ε δ (X * R) (Y * R) := h.imp fun Z h => ⟨h.1, h.2.1, by
  filter_upwards [h.2.2, r] with n c o M m Λ l
  simpa only [Pi.mul_apply, mul_assoc, mul_left_comm (R n)] using c _ (o.top.mul m) Λ l⟩

theorem IsCoveredByLineBundle.trans (h : IsCoveredByLineBundle 𝓕 X Y) (h' : IsCoveredByLineBundle 𝓕 Y R) : IsCoveredByLineBundle 𝓕 X R := fun ε e => by
  filter_upwards [h _ (half_pos e), h' _ (half_pos e)] with m a b using (a.trans b).mono (by linarith) (by linarith)

theorem IsCoveredByLineBundle.mul_right (h : IsCoveredByLineBundle 𝓕 X Y) (r : 𝓕.Over R) : IsCoveredByLineBundle 𝓕 (X * R) (Y * R) := fun ε e =>
  (h ε e).mono fun m h => by simpa only [mul_pow] using h.mul_right (r.pow m)

theorem IsCoveredByLineBundle.mul_left (h : IsCoveredByLineBundle 𝓕 X Y) (r : 𝓕.Over R) : IsCoveredByLineBundle 𝓕 (R * X) (R * Y) := by simpa only [mul_comm R] using h.mul_right r

theorem IsCoveredByLineBundle.le_mul (x : 𝓕.Over X) (y : 𝓕.Over Y) : IsCoveredByLineBundle 𝓕 X (X * Y) := fun ε e =>
  .of_forall fun m => .of_covers (mul_pow X Y m ▸ covers_mul (x.pow m) (y.pow m) ε e) (by positivity)

theorem IsCoveredByLineBundle.refl (x : 𝓕.Over X) : IsCoveredByLineBundle 𝓕 X X := by simpa using IsCoveredByLineBundle.le_mul x .one

theorem IsCoveredByLineBundle.iterate (h : IsCoveredByLineBundle 𝓕 (X * R) (Y * R)) (x : 𝓕.Over X) (y : 𝓕.Over Y) (r : 𝓕.Over R) (m : ℕ) : IsCoveredByLineBundle 𝓕 (X ^ m * R) (Y ^ m * R) := by
  induction m with
  | zero => simpa using IsCoveredByLineBundle.refl r
  | succ m e =>
    have a := e.mul_left x
    rw [mul_left_comm X (Y ^ m)] at a
    simpa only [pow_succ' X, pow_succ Y, mul_assoc] using a.trans (h.mul_left (y.pow m))

theorem eventually_deg_le (𝓕 : Varieties Ω ι) (X) (e : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ i, 𝓕.deg X i ≤ ε * m :=
  eventually_all.2 fun _ => (tendsto_natCast_atTop_atTop.const_mul_atTop e).eventually_ge_atTop _

theorem IsCoveredByLineBundle.closed (x : 𝓕.Rational X) (y : 𝓕.Over Y) (h : ∀ ε > 0, ∃ (a : ℕ) (Z R : _), 0 < a ∧ 𝓕.Rational Z ∧ 𝓕.Rational R ∧
    (∀ i, 𝓕.deg Z i ≤ ε * a) ∧ IsCoveredByLineBundle 𝓕 (X ^ a * R) (Y ^ a * Z * R)) : IsCoveredByLineBundle 𝓕 X Y := fun ε e => by
  obtain ⟨a, Z, a0, z, d, h⟩ : ∃ (a : ℕ) (Z : _), 0 < a ∧ 𝓕.Rational Z ∧ (∀ i, 𝓕.deg Z i ≤ ε / 2 * a) ∧ IsCoveredByLineBundle 𝓕 (X ^ a) (Y ^ a * Z) := by
    obtain ⟨a, Z, R, a0, z, r, d, h⟩ := h (ε / 4) (by positivity)
    obtain ⟨b, l, b0⟩ := ((eventually_deg_le 𝓕 R (ε := ε / 4 * a) (by positivity)).and (eventually_gt_atTop 0)).exists
    refine ⟨a * b, Z ^ b * R, by positivity, (z.pow b).mul r, fun i => ?_, ?_⟩
    · rw [deg_mul (z.pow b) r, deg_pow z]; push_cast; nlinarith [l i, d i, b.cast_nonneg (α := ℝ)]
    · simpa only [pow_mul, mul_pow, mul_assoc] using (IsCoveredByLineBundle.le_mul ((x.over.pow a).pow b) r.over).trans (h.iterate (x.over.pow a) ((y.pow a).mul z.over) r.over b)
  filter_upwards [(Nat.tendsto_div_const_atTop a0.ne').eventually (h (ε / 4) (by positivity)), eventually_deg_le 𝓕 (X ^ a) (ε := ε / 4) (by positivity)] with m w l
  have w := w.mul_right (x.over.pow (m % a))
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add, Nat.div_add_mod, mul_assoc] at w
  have s : (a : ℝ) * (m / a : ℕ) ≤ m := mod_cast Nat.mul_div_le m a
  have t : ((m / a : ℕ) : ℝ) ≤ m := mod_cast Nat.div_le_self m a
  have u : ((m % a : ℕ) : ℝ) ≤ a := mod_cast (Nat.mod_lt m a0).le
  have c : Within 𝓕 (ε / 2) 0 (Y ^ (a * (m / a))) (Y ^ m) := .of_covers
    (by simpa only [← pow_add, Nat.div_add_mod] using covers_mul (y.pow (a * (m / a))) (y.pow (m % a)) _ (half_pos e)) le_rfl
  refine ((w.trans (.mul_self (δ := 3 * ε / 4 * m) ((z.pow _).mul (x.pow _)) fun i => ?_)).trans c).mono (by linarith) (by nlinarith)
  have := l i
  rw [deg_pow x] at this
  rw [deg_mul (z.pow _) (x.pow _), deg_pow z, deg_pow x]
  nlinarith [d i, deg_nonneg (𝓕 := 𝓕) X i, (m / a).cast_nonneg (α := ℝ)]

theorem IsCoveredByLineBundle.slow (h : IsCoveredByLineBundle 𝓕 X Y) : ∀ᶠ k in 𝓕.slow, ∃ Z, (𝓕.scale k).Even Z 0 ∧ 𝓕.Covers ((fun n => Y n ^ k n) * Z) fun n => X n ^ k n := by
  obtain ⟨Z, z⟩ := exists_diagonal_pos (l := (atTop : Filter ℕ)) (A := fun _ => ∀ n, Sys (Ω n)) h fun {ε δ m Z} _ l h =>
    ⟨h.1, fun i => (h.2.1 i).trans (by gcongr), h.2.2.mono fun _ h M m Λ l => (h M m Λ l).trans (by gcongr)⟩
  have r := rational_slow_diagonal (𝓕 := 𝓕) (X := Z) (u := fun m _ => m) (a := 0) fun ε e => by
    filter_upwards [z ε e, eventually_ge_atTop 1] with m ⟨r, d, _⟩ m1
    have m1 : (1 : ℝ) ≤ m := mod_cast m1
    refine (rational_iff_moves' (𝓕 := 𝓕.scale _) r.over).2 fun i η p => ?_
    filter_upwards [(rational_iff_moves' r.over).1 ⟨r, d⟩ i η p] with n ⟨B, b, s, t⟩
    refine ⟨B, b, s, t.trans (mul_le_mul_of_nonneg_right ?_ (Sys.rank_nonneg _))⟩
    simp only [scale_unit, max_eq_left m1, Pi.zero_apply]
    nlinarith [mul_pos p (𝓕.unit_pos n)]
  filter_upwards [r, slow_forall_pos (fun ε e => slow_of_eventually ((z ε e).mono fun _ h => h.2.2))
    fun ε δ k _ l h => h.mono fun _ h M m Λ l => (h M m Λ l).trans (by gcongr)] with k r c
  exact ⟨_, r.1.even_zero fun i => (r.2 i).antisymm (deg_nonneg ..), c⟩

end Order
end Maass.Varieties
