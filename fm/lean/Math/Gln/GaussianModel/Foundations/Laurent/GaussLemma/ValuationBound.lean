import Gln.GaussianModel.Foundations.Laurent.GaussLemma.Cells
import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.HaarInequality
import Gln.GaussianModel.Foundations.Laurent.Limits.UltrapowerDescent
import Gln.GaussianModel.Foundations.Laurent.TwoVariables.Poles
import Gln.GaussianModel.Foundations.Laurent.Series.TightLimits

noncomputable section
namespace GaussianFoundations.Laurent.Gauss
open Set Function Filter Ser
variable {F F' G ι : Type} [OpField F] [OpField F'] [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] [Countable ι]
  {Y : Cover (Ser F) G} {Γ : Subgroup G} {B : Set G} {a b : Frame} {D : ℝ} {X : ι → Ser F} {X' : ι → Ser F'}

theorem exists_notMem_val {X X' : Ser F} {N : ℝ} (h : X * X' ∉ Val N) : ∃ r, X ∉ Val r ∧ X' ∉ Val (N + 1 - r) := by
  by_cases s : X ∈ series F
  · obtain ⟨n, -, k⟩ := exists_order s (by rintro rfl; simp at h)
    exact ⟨n + 1, by simp [k], fun v => h (Val.mul_le ((k n).2 le_rfl) v)⟩
  · obtain ⟨n, k⟩ := not_forall.1 (mt (eq_zero_of_val (X := X')) (by rintro rfl; simp at h))
    exact ⟨N + 1 - n, mt Val.series s, by simpa⟩

theorem exists_compressed (P : Y.Poles D) (φ : F →ₒ F') (U : Ultrafilter ι) (m : Meets Γ B) (s : (a, X) ⫫ (b, X')) {r N : ι → ℝ}
    (x : ∀ i, X i ∉ Val (r i)) (h : ∀ i, map φ (Y a b B * X i) * X' i ∈ Val (N i)) :
    ∃ (p : Frame) (B' : Set G) (Z : ι → Ser F), Meets Γ B' ∧ (p, Z) ⫫ (b, X') ∧ Tight U Z ∧ limit U Z ≠ 0 ∧
      ∀ i, map φ (Y b p B') * X' i * map φ (Z i) ∈ Val (N i - r i - 2 * D) := by
  obtain ⟨f, B', m', c⟩ := m.exists_cells
  obtain ⟨u, ua, l⟩ := s.symm.exists_frame
  have off {α : Type} [MulAction Sym α] {z : α} (k : u ⫫ z) : b ⫫ z ∧ X' ⫫ z := prod_apart.1 ⟨_, l, Frame.apart_iff.1 k⟩
  obtain ⟨p, k⟩ := Frame.exists_fresh (u, a, X)
  simp only [apart_prod] at k ua
  obtain ⟨⟨pu, pa, pX⟩, ua, uX⟩ := And.intro k ua
  choose n l using fun i => exists_mul_rk (x i)
  choose A C one sA sC vA vX vC using fun i => exists_compress_rk ((uX.prod pX).symm.apply i) (l i)
  simp only [apart_prod] at sA sC
  let Z (γ i) := ∑ j, A i j * Y p a (f ⁻¹' {γ}) * (X i * C i j)
  have t (γ) : Tight U (Z γ) := .of_val (a := -D) fun i => sum_mem fun j _ => Val.mul_right (Val.mul_left (vA i j) (P.val ..)) (vX i j)
  have sum (i) : ∑ γ ∈ f.range, Z γ i = 1 := by
    rw [Finset.sum_comm, ← one i]; simp only [← Finset.sum_mul, ← Finset.mul_sum, sum_cells]; simp [mul_assoc]
  obtain ⟨γ, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := f.range) (f := fun γ => limit U (Z γ)) (by simp [← limit_sum fun γ _ => t γ, sum])
  refine ⟨p, (B' γ (f 1))⁻¹, Z γ, (m' ..).inv, (prod_apart.2 (off (apart_prod.2 ⟨pu.symm, Frame.apart_pi.2 fun i => ?_⟩))).symm, t γ, z, fun i => ?_⟩
  · refine (Apart.sum fun j _ => ?_).symm
    have := (sA i j).1; have := (sC i j).1; have := uX.symm.apply i
    apart
  rw [← Y.inv_apply, Label.inv_def, Label.map_apply _ (m' ..).inv.measurable, inv_preimage, inv_inv, map_sum, Finset.mul_sum]
  refine sum_mem fun j _ => ?_
  have bp := (off pu.symm).1
  have e := insert_one Y m.measurable (m' γ (f 1)).measurable (f.measurableSet_fiber γ) (off ua).1.symm (p := p) (by apart)
    (by rintro x rfl y k; exact c x y 1 (by simpa))
  have eA : Y p b (B' γ (f 1)) ⫫ A i j := by have := (sA i j).2; have := (off (sA i j).1.symm).1; apart
  have comm {W : Ser F} (k : W ⫫ u) : X' i * map φ W = map φ W * X' i := ((off ((Ser.map φ).apart k).symm).2.apply i).commute
  have := (sA i j).1; have := (sC i j).1; have := uX.symm.apply i
  have k : map φ (Y p b (B' γ (f 1))) * X' i * map φ (A i j * Y p a (f ⁻¹' {γ}) * (X i * C i j)) =
      map φ (A i j * (Y p b (B' γ (f 1)) * Y p a (f ⁻¹' {γ}))) * (map φ (Y a b B * X i) * X' i * map φ (C i j)) := by
    rw [mul_assoc _ (X' i), mul_assoc _ (X' i), comm (by apart), comm (by apart)]
    simp only [← mul_assoc, ← map_mul]
    rw [eA.commute.eq, mul_assoc (A i j), mul_assoc (A i j) _ (Y a b B), ← e]
  rw [k]
  exact Val.mul_le (Val.map (Val.mul_left (vA i j) (Val.mul (P.val ..) (P.val ..)))) (Val.mul (h i) (Val.map (vC i j)))
    (by linarith [Int.ceil_lt_add_one (r i)])

theorem exists_bound (P : Y.Poles D) (φ : F →ₒ F') (g : Y.HasGroup Γ) (m : Meets Γ B) (s : (a, X) ⫫ (b, X')) :
    ∃ c, ∀ i N, map φ (Y a b B * X i) * X' i ∈ Val N → map φ (X i) * X' i ∈ Val (N - c) := by
  by_contra! h
  choose i N v h using fun n : ℕ => h n
  choose r x x' using fun n => exists_notMem_val (h n)
  let U := hyperfilter ℕ
  have s : (a, fun n => X (i n)) ⫫ (b, fun n => X' (i n)) :=
    .of (.symm (.of s.symm (by simp +contextual [funext_iff]))) (by simp +contextual [funext_iff])
  obtain ⟨p, B, Z, m, s, t, z, v⟩ := exists_compressed P φ U m s (r := r) (by simpa using x) v
  obtain ⟨q, B, Z', m, s, t', z', v⟩ := exists_compressed (P.map φ) (.id _) U m (a := b) (b := p) (X' := fun n => map φ (Z n))
    (.symm (s.of (by simp +contextual [funext_iff, ← map_smul]))) x' (by simpa using v)
  refine ((Cover.hasGroup_ultra (U := U)).2 g).mul_ne_zero (map (UltraPower.map U φ)) (a := p) (b := q) ?_ m.isOpen m.out z z' ?_
  · exact .of (x := (p, fun n => map φ (Z n))) (.symm (s.of (by simp +contextual [funext_iff]))) (by simp +contextual [funext_iff, OpHom.smul_eq_iff])
  have k : limit U (fun n => map φ (Y p q B * Z n) * Z' n) = 0 := eq_zero_of_val fun k => Val.limit <| by
    filter_upwards [Nat.hyperfilter_le_atTop (tendsto_natCast_atTop_atTop.eventually_ge_atTop (k + 1 + 4 * D))] with n l
    simpa using Val.mono (v n) (b := k) (by linarith [show k + 1 + 4 * D ≤ n from l])
  have e := (Tight.const (Y p q B)).mul t
  rw [limit_mul (e.hom _) t', limit_map e, limit_mul (.const _) t] at k
  simpa using k

end GaussianFoundations.Laurent.Gauss
