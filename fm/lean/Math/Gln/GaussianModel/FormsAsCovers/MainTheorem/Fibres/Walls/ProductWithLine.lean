import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Walls.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Line.Main

namespace FormsAsCovers.Summit.Model
open Grand.Limit Line
open Near.Line (pt)

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Z : P × ℝ → ℝ} {m b : P → ℝ} {M ε : ℝ}

theorem exists_extremes (c : IsConvex Z) (pos : 0 < ε) : ∃ A, IsConvex A ∧ ∀ x, letI e := max (lo Z * x.2) (hi Z * x.2)
    Z x ≤ e + Z (x.1, 0) + 3 * ε * majorant x ∧ A x.1 + e ≤ Z x + Z (x.1, 0) + 3 * ε * majorant x := by
  obtain ⟨ι, _, _, A, s, cv, net⟩ := exists_net c ε pos
  obtain ⟨⟨i, a⟩, j, b⟩ := And.intro (Finite.exists_min s) (Finite.exists_max s)
  simp only [majorant_eq] at net ⊢
  have mid k p : A k p ≤ Z (p, 0) + ε * majorant p := by simpa using net.le k (p, 0)
  have up x : Z x ≤ max (s i * x.2) (s j * x.2) + ε * |x.2| + (Z (x.1, 0) + 2 * ε * majorant x.1) := (net.ge x).elim fun k l => by
    have : s k * x.2 ≤ max (s i * x.2) (s j * x.2) := le_max_iff.2 ((le_total x.2 0).imp (mul_le_mul_of_nonpos_right (a k)) (mul_le_mul_of_nonneg_right (b k)))
    linarith [mid k x.1]
  have low x : max (s i * x.2) (s j * x.2) ≤ Z x + ε * |x.2| + (Z (x.1, 0) + 2 * ε * majorant x.1 - (A i x.1 + A j x.1)) :=
    max_le (by linarith [net.le i x, mid j x.1]) (by linarith [net.le j x, mid i x.1])
  have ends : HasEnds (fun x : P × ℝ => max (s i * x.2) (s j * x.2)) (s i) (s j) := .of_le .zero (a j) (by simp)
  obtain ⟨p⟩ := Divisors.nonempty P
  have u := (hasEnds c).compare ends (p := p) (δ := ε) (c := Z (p, 0) + 2 * ε * majorant p) fun υ => up (p, υ)
  have v := ends.compare (hasEnds c) (p := p) (δ := ε) (c := Z (p, 0) + 2 * ε * majorant p - (A i p + A j p)) fun υ => low (p, υ)
  refine ⟨_, (cv i).add (cv j), fun x => ?_⟩
  have near : |max (s i * x.2) (s j * x.2) - max (lo Z * x.2) (hi Z * x.2)| ≤ ε * |x.2| := by
    grw [abs_max_sub_max_le_max, ← sub_mul, ← sub_mul, abs_mul, abs_mul]
    apply max_le <;> gcongr <;> exact abs_le.2 ⟨by linarith, by linarith⟩
  constructor <;> linarith [abs_le.1 near, up x, low x, mul_pos pos (majorant_pos x.1), mul_nonneg pos.le (abs_nonneg x.2)]

theorem Pseudo.exists_wall (h : X.Pseudo (b - m)) (c : IsConvex Z) (pos : 0 ≤ Z) (le : ∀ x, Z x ≤ m x.1 + M * |x.2|) :
    ∃ t ∈ Set.Icc 0 (2 * M), X.line.IsWall (b ∘ Prod.fst) (t • pt) Z := by
  obtain ⟨p⟩ := Divisors.nonempty P
  have ends := (hasEnds c).compare (v := 0) (a' := 0) (δ := M) (c := m p) (p := p) (.of_le .zero le_rfl (by simp)) fun υ => by simpa [add_comm] using le (p, υ)
  have eq (x : P × ℝ) : max (lo Z * x.2) (hi Z * x.2) = (hi Z - lo Z) * pt x + lo Z * x.2 := by
    rw [pt, mul_max_of_nonneg _ _ (sub_nonneg.2 (hasEnds c).le), max_add, max_comm]; ring_nf
  have mid p : Z (p, 0) ≤ m p := by simpa using le (p, 0)
  have key {w : P × ℝ → ℝ} (k : X.line.Pseudo (w + m ∘ Prod.fst)) : X.line.Pseudo (w + b ∘ Prod.fst) := (k.add (h.pull X.toLine)).mono fun _ => by dsimp; linarith
  refine ⟨hi Z - lo Z, ⟨sub_nonneg.2 (hasEnds c).le, by linarith⟩, c, pos, key (.of_limit fun ε z => ?_), key (.of_limit fun ε z => ?_)⟩ <;>
    obtain ⟨A, a, l⟩ := exists_extremes c (div_pos z three_pos)
  · exact ⟨_, isConvex_snd (-lo Z), fun x => by simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp]; linarith [l x, eq x, mid x.1]⟩
  · exact ⟨_, (isConvex_fst a).add (isConvex_snd (lo Z)), fun x => by
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp]; linarith [l x, eq x, mid x.1]⟩

end FormsAsCovers.Summit.Model
