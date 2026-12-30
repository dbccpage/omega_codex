import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.FineSheafQuotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.PolytopeMonomials
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Flanders

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound Tests.Filtration Finset Transport
open Grand.Limit (Divisors IsConvex)
open Transport.Frame (rowsOf irreg)
open Language.Thick (coh)
open Products.Lat (Divides conv)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [NeZero d] [Fintype ι] {κ : Type} [Fintype κ] {k e a : Deg H}

variable (X) in
theorem exists_system : ∃ (J : Type) (_ : Fintype J), ∀ (Y : X.Over) {v}, IsConvex v → ∃ z : J → _, Divides Y z v ((d + 1 : ℝ)⁻¹ • v) := by
  have key (N : ℕ) : ∃ (J : Type) (_ : Fintype J), ∀ (Y : X.Over) {v}, IsConvex v → ∃ z : J → _, Divides Y z (N • v) ((d + 1) • v) := by
    induction N with
    | zero => exact ⟨Unit, inferInstance, fun Y v _ => ⟨_, (zero_smul ℕ v).symm ▸ Products.Lat.divides_one (Y := Y) _⟩⟩
    | succ N ih =>
      obtain ⟨J, _, ih⟩ := ih
      exact ⟨J × Fin (d + 1), inferInstance, fun Y v c => ⟨_, succ_nsmul v N ▸ (ih Y c).choose_spec.mul ((Products.Lat.exists_divides (Y := Y) c).choose_spec.mono (conv c (by module))) c⟩⟩
  refine (key ((d + 1) ^ 2)).imp fun _ => .imp fun _ h Y v c => (h Y (Divisors.smul_mem (c := ((d + 1) ^ 2)⁻¹) (by positivity) c)).imp fun _ h => ?_
  convert h using 1 <;> match_scalars <;> field_simp

theorem divides_add {z : κ → _} {v δ} (h : Divides Y z v δ) {x : Subring.center Y.Ring} (m : x.1 ∈ Y.all.sec v) (n : κ → ℕ) : Divides Y (Option.elim · x fun j => n j • x + z j) v δ := by
  refine ⟨Option.rec m fun j => add_mem (nsmul_mem m (n j)) (h.mem j), fun D c s l => ?_⟩
  obtain ⟨b, i, rfl⟩ := h.out c s l
  refine ⟨(Option.elim · (-∑ j, n j • b j) b), Option.rec (neg_mem (sum_mem fun j _ => nsmul_mem (i j) _)) i, ?_⟩
  simp [Fintype.sum_option, add_mul, sum_add_distrib, mul_sum, mul_smul_comm, smul_mul_assoc, -nsmul_eq_mul]

theorem exists_multiple (Q : ι → Y.Cx H) {x : Y.all.Alg H} {η} (pos : 0 < η) (z)
    (h : ∀ i, ∀ n ∈ range (d + 1), isoError ((coh 0 (Q i)).act (n • k) (n • k + e) x) + (irreg (Q i) (n • k) + irreg (Q i) (n • k + e)) ≤ η) :
    ∃ m : ℕ, ∑ i, loss k e (m • x + z) (Q i) ≤ (Fintype.card ι * (d + 1) + 2) * η := by
  let u s (p : ι × range (d + 1)) := (coh 0 (Q p.1)).act (p.2.1 • k) (p.2.1 • k + e) s
  let f : Y.all.Alg H →+ _ := .mk' (fun s => LinearMap.piMap fun p : ι × range (d + 1) => ((rowsOf (Q p.1)).act (p.2.1 • k) (p.2.1 • k + e) s).hom) fun _ _ => by simp only [map_add]; rfl
  have ker s : Rk (f s).ker ⊥ = .ofReal (∑ p, len (kernel (u s p))) := (gauge_piMap (R := Y.Cᵐᵒᵖ) _).1.trans
    ((sum_congr rfl fun p _ => (gauge_points (u s p)).1).trans (ENNReal.ofReal_sum_of_nonneg fun _ _ => RamanujanBound.len_nonneg _).symm)
  refine (Free.exists_pencil (by have := ker 0; rw [map_zero, LinearMap.ker_zero] at this; exact this.trans_ne ENNReal.ofReal_ne_top) (f x) (f z) (ENNReal.ofReal_pos.2 pos).ne').imp fun m le => ?_
  have z0 : 0 ≤ ∑ p, len (kernel (u x p)) := sum_nonneg fun _ _ => RamanujanBound.len_nonneg _
  grw [← map_nsmul, ← map_add, inf_le_left, ker, ker, ← ENNReal.ofReal_add z0 pos.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at le
  generalize m • x + z = y at le ⊢
  have each (p : ι × range (d + 1)) : lossAt (p.2.1 • k) (p.2.1 • k + e) y (Q p.1) ≤ η + 2 * (len (kernel (u y p)) - len (kernel (u x p))) := by
    linarith only [Frame.lossAt_le_irreg (Q p.1) (p.2.1 • k) (p.2.1 • k + e) y, h p.1 _ p.2.2, isoError_eq (u y p), isoError_eq (u x p), len_kernel (u y p), len_kernel (u x p)]
  simp only [loss_eq_sum, ← (range _).sum_coe_sort, ← Fintype.sum_prod_type']
  grw [each, sum_add_distrib, ← mul_sum, sum_sub_distrib, le]
  simp [add_mul]

theorem lossAt_prod {y : κ → Subring.center (Y.all.Alg H)} {Q : Y.Cx H} {x K b : ℝ} (dom : Dom (Y.all.rich H) k e) (h : ∀ i, (y i).1 ∈ Y.all.deg H e ∧ loss k e (y i).1 Q ≤ x) (j : κ → ℕ)
    (row : Dom (Y.all.rich H) (b • k) a) (le : b + (∑ i, j i : ℕ) ≤ K) : lossAt a (a + (∑ i, j i) • e) (∏ i, y i ^ j i).1 Q ≤ (∑ i, j i : ℕ) * (cost d K * x) := by
  let Good (m : ℕ) (z : Subring.center (Y.all.Alg H)) := z.1 ∈ Y.all.deg H (m • e) ∧
    ∀ {a} {b : ℝ}, Dom (Y.all.rich H) (b • k) a → b + m ≤ K → lossAt a (a + m • e) z.1 Q ≤ m * (cost d K * x)
  have one : Good 0 1 := ⟨by simpa using SetLike.one_mem_graded (Y.all.deg H), fun _ _ => by
    rw [zero_smul, add_zero, Nat.cast_zero, zero_mul]; exact ((hasSum_lossAt ..).unique (hasSum_zero.congr_fun fun j => by simp [isoError_eq])).le⟩
  have mul {m n u v} (p : Good m u) (q : Good n v) : Good (m + n) (u * v) := ⟨add_smul m n e ▸ SetLike.mul_mem_graded p.1 q.1, fun {a b} i l => by
    push_cast at l ⊢
    grw [lossAt_mul (b := a + n • e) (by rw [add_sub_cancel_left]; exact q.1), q.2 i (by linarith [m.cast_nonneg (α := ℝ)]), show a + (m + n) • e = a + n • e + m • e by module,
      p.2 (show Dom (Y.all.rich H) ((b + n) • k) (a + n • e) from (i.add (dom.smul n.cast_nonneg)).congr) (by linarith)]
    linarith only⟩
  have base i : Good 1 (y i) := ⟨by rw [one_smul]; exact (h i).1, fun r l => by
    have := cost_twist_constant_pos d K
    grw [one_smul, cost_lossAt_le_const_mul_loss dom.nef (r.of_le (y := K) dom.nef (by push_cast at l; linarith)), (h i).2]; simp⟩
  suffices Good (∑ i, j i) (∏ i, y i ^ j i) from this.2 row le
  induction (univ : Finset κ) using cons_induction with
  | empty => exact one
  | cons i _ _ ih =>
    rw [sum_cons, prod_cons]; refine mul ?_ ih
    induction j i with
    | zero => rwa [pow_zero]
    | succ n h => rw [pow_succ]; exact mul h (base i)

end FormsAsCovers.Summit.Robustness.Exact
