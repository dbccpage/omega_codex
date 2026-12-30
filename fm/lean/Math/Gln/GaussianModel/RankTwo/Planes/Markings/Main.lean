import Gln.GaussianModel.RankTwo.Planes.Markings.Defs
import Gln.GaussianModel.RankTwo.Planes.Markings.IndependentResidues
import Gln.GaussianModel.RankTwo.Planes.Markings.RandomAffineFunction
import Gln.GaussianModel.Foundations.Motives.Readings.RegisterFlags

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Readings.Values Marks Filter Topology Finset
open GaussianFoundations.Theta.Marks (dist_digit exists_carries)
open Maass.Legs.Patterns (tail)
open ZMod (toAddCircle)
variable {L : Lin} [World L]

namespace Marks
variable (R : SitedCharts L 2 ℕ) {κ : Type} [Fintype κ] {T c : ℕ} {n : Ideal FldInt} {q : (ℕ → Fin 2) → ZMod (2 ^ T)} {g : (ℕ → Fin 2) → κ → ZMod (2 ^ T)}
local notation "𝐦" => Fintype.card κ

def Close (c : ℕ) (a b : ZMod (2 ^ T)) : Prop := dist (toAddCircle a) (toAddCircle b) ≤ c / (2 ^ T : ℕ)

@[simp] theorem Close.refl (a : ZMod (2 ^ T)) : Close c a a := by simp [Close]; positivity

theorem reads_pair (h : Samples fun x => (q x, g x)) : Reads (fun x => (q x, g x)) ((𝐦 + 1) * T) := h.reads (by simp [Nat.card_fun]; ring)

theorem mark_eq (t : ℝ) : mark R t q g = R.flag (fun x => (q x, g x)) (t / √(𝐦 + 1) * √((𝐦 + 1) * T : ℕ)) := by
  rw [mark]; congr 1; simp; field_simp

theorem mark_spec (p : 0 < T) (h : Samples fun x => (q x, g x)) (t) :
    Neutral (mark R t q g) ∧ On (R.site '' .univ) (mark R t q g) ∧ rk (mark R t q g) = tail (t / √(𝐦 + 1)) :=
  have r := reads_pair h
  ⟨R.neutral_flag r _, R.on_of (R.of_flag r (dependsOn_univ _)) _, by
    rw [mark_eq, rk_flag R r (by positivity), mul_div_cancel_right₀ _ (by positivity)]⟩

theorem eventually_mark (E : R.Entropic) (κ : Type) [Fintype κ] (c t) {δ : ℝ} (p : 0 < δ) : ∀ᶠ T in atTop, ∀ {q q'} {g g' : _ → κ → ZMod (2 ^ T)},
    Samples (fun x => (q x, g x)) → Samples (fun x => (q' x, g' x)) → (∀ x, Close c (q x) (q' x)) → (∀ x i, Close c (g x i) (g' x i)) →
      dist (mark R t q g) (mark R t q' g') ≤ δ := by
  classical
  let m := Fintype.card κ
  filter_upwards [(tendsto_id.const_mul_atTop' m.succ_pos).eventually (eventually_near R E ((2 * c + 1) * (2 * c + 1) ^ m) (t / √(m + 1)) p)]
    with T h q q' g g' S S' k k'
  obtain ⟨A, card, m⟩ := exists_carries (2 ^ T) c
  replace m {a b} (h : Close c a b) := m (a - b) (by rwa [map_sub, ← dist_eq_norm])
  rw [mark_eq, mark_eq]
  exact h (A ×ˢ Fintype.piFinset fun _ => A) (reads_pair S) (reads_pair S') (by simp; gcongr)
    fun x => mem_product.2 ⟨m (k x), Fintype.mem_piFinset.2 fun i => m (k' x i)⟩

namespace Affine.Fits
variable {A : Affine T n} {w : κ → Letters.Place n}

theorem close (h : A.Fits w g) {g'} (h' : A.Fits w g') (x i) : Close 4 (g x i) (g' x i) :=
  (dist_triangle_left ..).trans ((add_le_add (h.near x i) (h'.near x i)).trans_eq (by ring))

theorem moved (h : A.Fits w g) (u) (a : κ → ℤ) : Samples fun x => (A.q u x + ∑ i, a i • g x i, g x) :=
  (h.samples u).comp (.equiv (.prodCongrLeft fun z : κ → _ => .addRight (∑ i, a i • z i)))

theorem close_moved (h : A.Fits w g) {B : ℕ} {a : κ → ℤ} (b : ∀ i, |a i| ≤ B) {u u'} (e : (u + ∑ i, a i • w i).2 = u'.2)
    (d : dist (u + ∑ i, a i • w i).1 u'.1 ≤ A.ϱ) (x) : Close (2 * 𝐦 * B + 2) (A.q u x + ∑ i, a i • g x i) (A.q u' x) := by
  have k i : dist (a i • A.ψ x (w i)) (a i • toAddCircle (g x i)) ≤ B * (2 / (2 ^ T : ℕ)) := by
    grw [dist_eq_norm, ← smul_sub, norm_zsmul_le, ← dist_eq_norm, h.near]; gcongr; rw [Int.norm_eq_abs]; exact_mod_cast b i
  rw [Close, Affine.q, Affine.q, add_assoc, map_add, map_add _ (A.φ x), dist_add_left]
  grw [dist_triangle4 _ (A.ψ x (u + ∑ i, a i • w i)) (A.ψ x u'), A.near e d, dist_digit, dist_comm]
  simp only [map_add, map_sum, map_zsmul]
  grw [dist_add_add_le, dist_sum_sum_le_of_le _ fun i _ => k i, dist_digit]; simp; ring_nf; rfl

end Affine.Fits

theorem abs_coords_le {a : Fin 2 → FldInt} {r : ℝ} (h : ∀ i, ‖toArch (a i)‖ ≤ r) (j) : |coords a j| ≤ ⌈Adele.cellSize * r⌉₊ := by
  have := (Adele.abs_repr_le (a j.1) j.2).trans (mul_le_mul_of_nonneg_left ((norm_toAdele _).trans_le (h _)) Adele.cellSize_pos.le)
  rw [toAdele_fst, archBasis_repr] at this
  exact_mod_cast this.trans (Nat.le_ceil _)

end Marks

theorem hasMarks [HasReadings L] : HasMarks L := fun ε pε => by
  classical
  obtain ⟨R, ent⟩ := HasReadings.sited (L := L) 2 ℕ
  let M : ℝ := Fintype.card Axis + 1
  have one : 1 ≤ M := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have card : Fintype.card Axis = M - 1 := (add_sub_cancel_right ..).symm
  obtain ⟨d, hd⟩ : ∃ d, M * d = 1 / 100 := ⟨_, mul_div_cancel₀ _ (by positivity)⟩
  have pd : d ∈ Set.Ioc 0 (1 / 100) := by constructor <;> nlinarith
  obtain ⟨s, ps, small⟩ := Marks.exists_scale (div_pos pε four_pos) (one_pos.trans_le one) (pow_pos pd.1 2)
  set p := tail (M * s / √M)
  let β := (1 - d) * s
  let t := (M - 1 / 50) * s
  have gap : t < M * β := by simp only [t, β]; linear_combination ps / 100 + s * hd
  have pp := (Real.exp_pos _).trans_le small
  refine ⟨p, pos_of_mul_pos_right pp (by positivity), tail (t / √M), fun δ pδ r => ?_⟩
  let B := ⌈Adele.cellSize * r⌉₊
  let c := 2 * Fintype.card Axis * B + 2
  let box := Fintype.piFinset fun _ : Axis => Icc (-B : ℤ) B
  obtain ⟨δ', pδ', few⟩ := exists_pos_mul_lt pδ (2 * #box)
  have ev := eventually_mark R ent
  obtain ⟨T, pT, ⟨nearY, nearE, nearE'⟩, ⟨boxY, boxE⟩, own, other⟩ := ((eventually_gt_atTop 0).and <|
    ((ev (Fin 0) 2 β pδ).and <| (ev Axis c (M * s) pδ).and (ev Axis c t pδ)).and <|
    ((ev (Fin 0) c β pδ').and (ev Axis c t pδ')).and <| (ev Axis 4 t pp).and (ev Unit 4 (3 / 2 * s) pp)).exists
  refine (exists_fits T).imp fun D h η pη n _ K compact det => ?_
  obtain ⟨A, zero, two, three⟩ := h η pη n K compact det
  choose! g two using two
  refine ⟨R.site '' .univ, fun u => mark R β (A.q u) fun _ => ![], fun Z k u => mark R (M * s) (A.q u) (g Z k),
    fun Z k u => mark R t (A.q u) (g Z k), A.ϱ, A.pos, Set.countable_univ.image _, fun u => (mark_spec R pT (zero.samples u) _).imp_right And.left,
    fun u u' e d => nearY (zero.samples u) (zero.samples u') (by simpa [e, d] using zero.close_moved (B := 0) (a := 0) (u := u) (u' := u')) (by simp),
    fun Z i k => ?_⟩
  have f := two Z i k
  have spec u := mark_spec R pT (f.samples u)
  have close {a} b {u u'} := sum_basis Z k a ▸ f.close_moved (abs_coords_le (a := a) (r := r) b) (u := u) (u' := u')
  have same t u (a : Axis → ℤ) : mark R t (fun x => A.q u x + ∑ i, a i • g Z k x i) (g Z k) = mark R t (A.q u) (g Z k) :=
    congrArg (· (t * √T)) (R.flag_congr fun x y => by simp +contextual)
  refine ⟨fun u => ⟨(spec u _).1, (spec u _).2.1, (spec u _).2.2, (step_two R pT ps card hd pd (f.samples u)).trans (by linarith)⟩, (spec · _),
    fun u u' a b e d => by simpa only [same] using nearE (f.moved u _) (f.samples u') (close b e d) (by simp),
    fun u u' a b e d => by simpa only [same] using nearE' (f.moved u _) (f.samples u') (close b e d) (by simp), fun u X ι _ F o b => ?_, fun Z' i' k' far u => ?_⟩
  · refine (rk_le_rk_add_excess ..).trans ((add_le_add (step_one R pT gap (f.samples u) coords X F o) ((exc_sol_le_sum F ..).trans
      (sum_le_card_nsmul _ _ (δ' + δ') fun a m => ?_))).trans ?_)
    · have c := close (b a m) (u := u) rfl (by simp [A.pos.le])
      grw [Pi.sup_apply, excess_sup_sup, excess_le_dist₂, excess_le_dist₂, ← same _ u (coords a), dist_comm (mark R t ..), boxE (f.moved u _) (f.samples _) c (by simp),
        dist_comm, boxY _ (zero.samples _) c (by simp)]
      exact ((f.moved u _).comp .fst).comp (.equiv (Equiv.prodUnique _ (Fin 0 → _)).symm)
    grw [nsmul_eq_mul, card_le_card_of_injOn (s := X) (t := box) coords
      (fun a m => Fintype.mem_piFinset.2 fun i => mem_Icc.2 (abs_le.1 (abs_coords_le (b a m) i))) coords_bijective.1.injOn]
    rw [add_right_comm, (spec u _).2.2]; gcongr ?_ * _ + ?_ + ?_
    exacts [le_add_of_nonneg_right (by linarith), by linarith,
      (Fintype.sum_equiv (.curry ..) _ _ fun e => by simp only [sol, Prod.forall, coords]; congr!).le]
  obtain ⟨j, g', f'⟩ := three Z i Z' i' k k' far
  have x := f'.comp (Option.some_injective _)
  have y := f'.comp (Function.injective_of_subsingleton fun _ : Unit => none)
  have z := (two Z' i' k').comp (Function.injective_of_subsingleton fun _ : Unit => j)
  replace own := (excess_le_dist₂ ..).trans (own (f.samples u) (x.samples u) (by simp) (f.close x))
  replace other := (excess_le_dist₂ ..).trans (other (z.samples u) (y.samples u) (by simp) (z.close y))
  exact (rk_le_rk_add_excess ..).trans <| (add_le_add (step_four R pT ps card hd pd (f'.samples u)) <| (excess_inf_inf ..).trans <| add_le_add own <|
    (excess_triangle₄ ..).trans (add_le_add (step_three R pT ps card hd pd ((two Z' i' k').samples u) j) other)).trans (by linarith)

end RankTwoForms.Planes
