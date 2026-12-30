import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.StarOfFlags
import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.RandomRounding
import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.NearlyOrthogonalFlags

namespace Maass.HardSubspace₂.Copies
open GaussianFoundations GaussianFoundations.Flag Lin.Sub
variable {L : Lin} [Ranked L] {ι κ α I : Type} [Fintype ι] [Nonempty ι] [Finite κ] [Finite α] [Nonempty α] [Fintype I]

namespace Mesh
variable (m : Mesh (L.Sub α)) {a : GaussianFoundations.Flag (L.Sub (ι × α))} {l : ℝ}
omit [Nonempty ι]

theorem grade_le {b} (h : a ≤ .shift b l) : m.grade a ≤ (m.grade b).shift l := by
  simpa [le_def] using m.grade_le_comap (f := 1) (l := l) (a := a) (b := b) fun t x m => by simpa using le_def.1 h t m

@[simp] theorem grade_centre : m.grade (m.M.map (repeats ι)) = 0 := by simpa [Nat.card_pos.ne'] using m.norm_grade (m.M.map (repeats ι))

theorem grade_widen (e : ι × ι ≃ κ) : m.grade (widen e a) = ((m.grade a).map (repeats ι)).map (relabel e) := by
  ext; simp [m.grade_copies a e (mem_widen e a)]

end Mesh

theorem IsStar.nearly [Complete L] {P : Class L} {T : Letters ι} {c l ε : ℝ} {k : ℕ} {M : GaussianFoundations.Flag (L.Sub α)} {a : I → _}
    (h : IsStar P T c l ((k : ℝ)⁻¹ ^ 2) M a) (pl : 0 ≤ l) (pk : 0 < k)
    (small : (Nat.card I * (l ^ 2 + 3) * (k : ℝ)⁻¹ / 2 + (k : ℝ)⁻¹) * Nat.card ι ≤ ε) (small' : 2 * ((k : ℝ)⁻¹ * Nat.card ι) ^ 2 ≤ ε) :
    ∃ m : Mesh (L.Sub α), (∀ t, P (m.M t)) ∧ Nearly T c (l + 2) ε fun s => m.grade (a s) := by
  obtain ⟨u, v, b⟩ := h.bounded
  obtain ⟨m, e, ⟨φ, sc, eM⟩, hi, lo, cost⟩ := exists_mesh b (repeats ι) a pk
  have one : m.η ≤ 1 := e ▸ k.cast_inv_le_one
  rw [← e] at h small small'
  have good s : d2 (a s) (m.M.map (repeats ι)) ^ 2 ≤ depth (a s) + Nat.card I * (l ^ 2 + 3) * m.η * m.η * (Nat.card ι * Nat.card α) := by
    have p := Finset.single_le_sum (fun s _ => sub_nonneg.2 (depth_le (a s) m.M)) (Finset.mem_univ s)
    have q := cost.trans (Finset.sum_le_sum (g := fun s => depth (a s) + (l ^ 2 + 3) * m.η ^ 2 * (Nat.card ι * Nat.card α)) fun s _ => by
      have := pow_le_pow_left₀ (d2_nonneg ..) (d2_le_of_near pl (h.near s)) 2
      simp only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at this
      simp only [rk_top, Nat.card_prod, Nat.cast_mul] at this ⊢; linear_combination h.centre s + m.η ^ 2 * this)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul] at q
    rw [Finset.sum_sub_distrib] at p; linarith
  have p : (0 : ℝ) < Nat.card α := mod_cast Nat.card_pos
  have size s := (depth_le (a s) m.M).trans_eq (m.norm_grade _).symm
  refine ⟨m, eM ▸ In.comp h.mem_centre (isLat_class P) sc, fun s => ?_, fun s q j t x i => by simpa using m.grade_le_comap (h.obeys s q j) t i,
    fun s => (m.abs_mean (good s)).trans small, fun s => le_of_mul_le_mul_left ?_ p, fun s Y => (m.semistable (good s) Y).trans small, fun {s t} n => ?_⟩
  · have x := m.grade_le (l := m.η + l) (b := m.M.map (repeats ι)) ((h.near s).1.trans (le_def.2 fun t => by
      simpa [sub_sub, add_comm] using (repeats ι).mono (le_def.1 lo (t - l))))
    have y := m.grade_le (l := m.η + l) (a := m.M.map (repeats ι)) (b := a s) (le_def.2 fun t => ((repeats ι).mono (le_def.1 hi t)).trans (by
      simpa [sub_sub] using le_def.1 (h.near s).2 (t - m.η)))
    simp only [m.grade_centre, le_def, shift_apply, GaussianFoundations.Flag.zero_apply] at x y
    exact ⟨top_unique (le_trans (by simp) ((y 0).trans (by gcongr; linarith))), bot_unique ((x _).trans (by rw [ite_eq_right (by linarith)]))⟩
  · rw [← Nat.card_eq_fintype_card]; linarith [h.far s, size s]
  · have := (m.d2_grade _ _).trans (h.right n)
    rw [show m.grade (widen (.refl _) (a s)) = (m.grade (a s)).map (repeats ι) by ext; simp [m.grade_widen],
      show m.grade (widen (.prodComm ..) (a t)) = (m.grade (a t)).map (repeatsLast ι) by ext; exact .trans (by simp [m.grade_widen]) mem_left.symm,
      d2_sq, scales_repeats.norm_sq, Map.Scales.norm_sq (f := repeatsLast ι) ⟨Nat.cast_pos.2 Nat.card_pos, rk_left⟩] at this
    exact (neg_le_neg small').trans (le_of_mul_le_mul_left (by linear_combination (this + (Nat.card ι : ℝ) * (size s + size t)) / 2) p)

end Maass.HardSubspace₂.Copies
