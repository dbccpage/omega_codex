import Gln.GaussianModel.FormsAsCovers.NearClass.Matrices.SmallErrors
import Gln.GaussianModel.FormsAsCovers.HallTheorem.GeneralOperators

namespace FormsAsCovers.Near.Cells
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Maass FormsAsCovers.Hall
open Grand.Variety (Consts Serves emb)

variable {Z U : Set Site} {r ε : ℝ}

private theorem hall_op {L : Lin} [Tensor L] [Complete L] [Products L] (s : Z.Countable) (t : U.Countable) (d : Disjoint Z U) (b : Op L) (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (pos : 0 < ε) : ∃ y z : Op L, Lies Uᶜ y ∧ Lies Zᶜ z ∧ ‖y‖ = r ∧ r * (1 - ‖z‖) + ‖b * z‖ ≤ ‖b * y‖ + ε := by
  have proj {S : Set Site} (c : S.Countable) {X : L.Sub Unit} (o : On Sᶜ X) : ∃ q : Op L, q.range = X ∧ Lies Sᶜ q := by
    obtain ⟨q, -, -, -, r, l, o⟩ := RamanujanBound.Pigeon.exists_between (e := 1) c (one_mul _) (.of_fixed smul_one) o (by simp) le_rfl (by simpa using rk_le_one X)
    exact ⟨q, (eq_of_le_of_rk_le l r.le).symm, o⟩
  obtain ⟨Q, G, P, -, r, off, hall, near⟩ := HallLemma.general (L := L) (k := ⊤) (N := ⊤) (J := fun _ : Unit => b.ker) Products.out.rich s t trivial (On Z).top
    r0 (by simpa using r1) (half_pos pos) fun _ => Nullstellensatz.Constants.le_baseConstantPart trivial
  obtain ⟨y, e, o⟩ := proj t (On.mono hall.on_sites (d.union_left off.symm).subset_compl_right)
  obtain ⟨-, J, j, l⟩ := near ()
  have := hall.near (X := ⊤) (On _).top j b.ker
  obtain ⟨z, f, o'⟩ := proj s (hallSub_off (N := ⊤) (r := rk G) (J := b.ker) (On Zᶜ).top)
  have pow (X : L.Sub Unit) : X.pow Unit = X := by ext; simp [Unique.forall_iff]
  rw [hallRank, ← f, r, pow, pow, inf_top_eq, top_inf_eq, ← e, ← norm_mul_eq_excess_range_ker, ← norm_mul_eq_excess_range_ker] at this
  simp only [rk_top, Nat.card_unique, Nat.cast_one, Op.rk_range] at this
  exact ⟨y, z, o, o', by rw [← r, ← e]; rfl, by linarith⟩

theorem hall {R : Type} [OpField R] (s : Z.Countable) (t : U.Countable) (d : Disjoint Z U) (b : R) (r0 : 0 ≤ r) (pos : 0 < ε) :
    ∃ y z : R, Lies Uᶜ y ∧ Lies Zᶜ z ∧ ‖y‖ ≤ r ∧ r * (1 - ‖z‖) + ‖b * z‖ ≤ ‖b * y‖ + ε := by
  obtain r1 | r1 := le_total 1 r
  · exact ⟨1, 1, on_one, on_one, by simpa, by simpa using pos.le⟩
  obtain ⟨y, z, o, o', n, l⟩ := hall_op s t d (toOp R b) r0 r1 pos
  have e x : ‖b * ofOp R x‖ = ‖toOp R b * x‖ := by
    have := (ofOp R).rank_map (toOp R b * x)
    simp only [map_mul] at this
    simp [← this]
  exact ⟨ofOp R y, ofOp R z, (ofOp R).lies_iff.2 o, (ofOp R).lies_iff.2 o', (((ofOp R).rank_map y).trans n).le, by rw [e, e, (ofOp R).rank_map]; exact l⟩

variable {K F : Type} [OpField K] [OpField F] [Consts K F] [Serves K F]

theorem exists_general (x : F) (p : K) (l : ‖x‖ ≤ ‖p‖) (pos : 0 < ε) : ∃ c : K, ‖x‖ ≤ ‖x * emb K F (c * p)‖ + ε := by
  by_contra! h
  suffices ∀ n : ℕ, ∃ c : K, n * (ε ^ 2 / 2) ≤ ‖x * emb K F (c * p)‖ by
    obtain ⟨n, big⟩ := exists_lt_nsmul (show 0 < ε ^ 2 / 2 by positivity) 1
    obtain ⟨c, k⟩ := this n
    exact (k.trans (rank_le_one _)).not_gt (by simpa using big)
  intro n
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
  obtain ⟨c, k⟩ := ih
  specialize h c
  obtain ⟨a, ea⟩ : ∃ a, x * emb K F (c * p) = a := ⟨_, rfl⟩
  rw [ea] at h k
  obtain ⟨y, e⟩ := OpField.regular a
  obtain ⟨g, ap⟩ := exists_apart_copy (emb K F p * (1 - y * a)) ((1 - a * y) * x)
  obtain ⟨θ, u, -, sw⟩ := Serves.out (K := K) g ∅ (fun _ => emb K F p * (1 - y * a)) Set.countable_empty (by simp)
  replace sw : emb K F θ * _ = _ * emb K F θ := sw 0
  obtain ⟨b, eb⟩ : ∃ b, x * emb K F (θ * p) = b := ⟨_, rfl⟩
  have gain : ε * ε ≤ ‖(1 - a * y) * b * (1 - y * a)‖ := by
    rw [← eb, ← mul_assoc, mul_assoc, map_mul, mul_assoc (emb K F θ), sw, ← mul_assoc, rank_mul_unit (u.map _), ap.symm.rank_mul, Laurent.rank_smul, one_sub_mul,
      mul_one_sub]
    gcongr
    · linarith [norm_sub_norm_le x (a * y * x), rank_mul_le_left (a * y) x, rank_mul_le_left a y]
    · linarith [norm_sub_norm_le (emb K F p) (emb K F p * (y * a)), rank_mul_le_right (emb K F p) (y * a), rank_mul_le_right y a, (emb K F).rank_map p]
  obtain ⟨E, mul, -, half⟩ := exists_matrix_units K Bool
  obtain ⟨f, off⟩ := exists_apart_copy (E true false) (x, a, y, b)
  have sq : emb K F (f • E true false) * emb K F (f • E true false) = 0 := by rw [← map_mul, ← smul_mul', mul]; simp
  have nt : ‖emb K F (f • E true false)‖ = 2⁻¹ := by simp [half]
  simp only [apart_prod] at off
  generalize f • E true false = t at off sq nt
  obtain ⟨tx, ta, ty, tb⟩ := off
  refine ⟨c + t * θ, ?_⟩
  rw [add_mul, map_add, mul_add, ea, mul_assoc, map_mul, ← ((emb K F).apart tx).commute.left_comm, eb]
  have e' z : a * (y * (a * z)) = a * z := by simp only [← mul_assoc, e]
  have e'' : a * (y * a) = a := by simpa using e' 1
  have sq' z : emb K F t * (emb K F t * z) = 0 := by rw [← mul_assoc, sq, zero_mul]
  have gauss : (1 - emb K F t * ((1 - a * y) * b * y)) * (a + emb K F t * b) * (1 - emb K F t * (y * b)) = a + emb K F t * ((1 - a * y) * b * (1 - y * a)) := by
    simp only [mul_sub, sub_mul, mul_add, add_mul, mul_assoc, one_mul, mul_one, ((emb K F).apart ta).commute.symm.left_comm,
      ((emb K F).apart ty).commute.symm.left_comm, ((emb K F).apart tb).commute.symm.left_comm, sq', mul_zero]; abel
  refine le_trans ?_ (gauss ▸ rank_mul_le_mid ..)
  rw [rank_add_of_blocks (e := a * y) (f := y * a) e (by
    rw [(show a * y ⫫ emb K F t by apart).commute.left_comm]; simp [mul_sub, sub_mul, mul_assoc, e']) e'' (by simp [mul_sub, sub_mul, mul_assoc, e'']),
    Apart.rank_mul (by apart), nt]
  push_cast; linarith

end FormsAsCovers.Near.Cells
