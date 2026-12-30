import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Operators
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.BlockMatrices
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length
import Gln.GaussianModel.MaassForms.RichFields.Hall

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (Ample)
open Maass.Reduction.ValuationRanks.Valuations (diag)
open Maass.Reduction.ValuationRanks.Valuations (diag_apply)
open SteinbergRankThree.Bop (toMap)

section
variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K]

def Off.subring {P : Type} (S : Set Site) : Subring (P → Bop K) where
  carrier := {a | Off S a}
  zero_mem' := .zero
  one_mem' := .one
  neg_mem' := .neg
  add_mem' := .add
  mul_mem' := .mul

def Forms.ringOff (Y : Forms n K) (S : Set Site) : Subring (Y.Pt → Bop K) := Y.ring ⊓ Off.subring S
def Forms.constOff (Y : Forms n K) {S : Set Site} (c : Bop K) (o : c.On Sᶜ) : Y.ringOff S := ⟨fun _ => c, ⟨0, Y.const_mem c⟩, fun _ => o⟩

end

namespace FilledFibreForms
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {ι κ μ m : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Finite m] {S : Set Site} {t : ℝ}

variable (K ι) in
structure Packing (S : Set Site) where
  (u w : ι → Bop K)
  q : Bop K
  norm_u (i) : ‖u i‖ ≤ 1
  norm_w (i) : ‖w i‖ ≤ 1
  on_u (i) : (u i).On Sᶜ
  on_w (i) : (w i).On Sᶜ
  w_u (i) : w i * u i = q
  w_u_ne {i j} : i ≠ j → w i * u j = 0
  sum : ∑ i, u i * w i = 1
  rank_q : Nat.card ι * q.rank = 1

theorem nonempty_packing [Nonempty ι] (cS : S.Countable) : Nonempty (Packing K ι S) := by
  classical
  have pos : (1 : ℝ) ≤ Nat.card ι := Nat.one_le_cast.2 Nat.card_pos
  obtain ⟨Q, -, -, r, -⟩ := exists_hall_matrix Unit (IsRich.out (k := K)) Set.countable_empty (r := (Nat.card ι : ℝ)⁻¹) (by positivity)
    (by simpa using inv_le_one_of_one_le₀ pos) one_pos
  have r : Nat.card ι * rk Q = 1 := r ▸ mul_inv_cancel₀ (by positivity)
  obtain ⟨q, nq, qq, rfl⟩ := Bop.exists_proj Q
  obtain ⟨R, iso, -, e⟩ := exists_integral_iso (E := (⊤ : K.Sub Unit)) (A := (Bop.val q).range.pow ι) (by rw [rk_pow, r]; simp)
  let a := Lin.Map.ofGraph R iso.source iso.slack
  have e : a.act (ball 0) = lat ((Bop.val q).range.pow ι) := by simpa [a, act_eq_relImage] using e
  have range : a.range = (Bop.val q).range.pow ι := by simpa [-lat_pow] using congr(span $e)
  have inj : Function.Injective a := a.injective_iff.2 (by have := a.rk_ker_add_range; rw [range, rk_pow, r] at this; simpa using this)
  obtain ⟨c, int, ac⟩ := SteinbergRankThree.exists_comp_of_act_le (a := diag ι (Bop.val q)) (b := a) <| e ▸ le_lat_iff.2
    ⟨by simp +contextual [SetLike.le_def, diag_apply], by simpa using diag_le_ball (Bop.norm_le_one_iff.1 nq) (le_refl (ball 0 : K.Mod ι))⟩
  have ca (x) : c (a x) = x := inj <| congr($ac (a x)).trans <| funext fun i => by
    obtain ⟨y, -, h⟩ := Lin.Map.mem_image.1 (mem_pow.1 (range.le (Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩)) i)
    simpa [diag_apply, h] using congr(Bop.val $qq y ())
  have hu (i : ι) : SteinbergRankThree.Divisible 0 (c.comp (.ofMat (.ofEntries fun j _ => if j = i then 1 else 0) : K.Map Unit ι)) := by
    grw [SteinbergRankThree.Divisible, act_comp, act_ofMat, map_ball_le, int]
  have hw (i : ι) : SteinbergRankThree.Divisible 0 ((Lin.Map.ofMat (.pull fun _ => i)).comp a) := by
    rw [SteinbergRankThree.Divisible, act_comp, act_ofMat, e]; exact map_le_ball _ inf_le_right
  let u (i) := Bop.mk _ ⟨_, hu i⟩
  let w (i) := Bop.mk _ ⟨_, hw i⟩
  have ac (x) : a (c x) = _ := congr($ac x)
  obtain ⟨g, -, o⟩ := Bop.exists_perm_off cS (fun _ : Unit => (0 : Bop K)) (by simp) (Sum.elim u w)
  refine ⟨(g • u ·), (g • w ·), g • q, fun i => (Bop.norm_perm ..).trans_le (Bop.norm_le_one_iff.2 (hu i)),
    fun i => (Bop.norm_perm ..).trans_le (Bop.norm_le_one_iff.2 (hw i)), fun i => o (.inl i), fun i => o (.inr i), fun i => ?_, fun h => ?_, ?_, by rwa [Bop.rank_perm]⟩
  · rw [← smul_mul']; congr 1; ext; simp [u, w, ac, diag_apply]
  · rw [← smul_mul', smul_eq_zero_iff_eq]; ext; simp [u, w, ac, diag_apply, h]
  · simp only [← smul_mul', ← Finset.smul_sum]
    convert smul_one g; ext x : 2
    simpa [u, w, ← _root_.map_sum c, Finset.sum_fn] using ca x

namespace Packing
variable (P : Packing K ι S)
theorem q_w (i) : P.q * P.w i = P.w i := by
  conv_rhs => rw [← mul_one (P.w i), ← P.sum, Finset.mul_sum, Fintype.sum_eq_single i fun j h => by simp [← mul_assoc, P.w_u_ne h.symm], ← mul_assoc, P.w_u]
theorem u_q (i) : P.u i * P.q = P.u i := by
  conv_rhs => rw [← one_mul (P.u i), ← P.sum, Finset.sum_mul, Fintype.sum_eq_single i fun j h => by simp [mul_assoc, P.w_u_ne h], mul_assoc, P.w_u]
variable [h : Nonempty ι]
theorem q_q : P.q * P.q = P.q := by simpa [mul_assoc, P.w_u] using congr($(P.q_w h.some) * P.u h.some)
theorem on_q : P.q.On Sᶜ := P.w_u h.some ▸ (P.on_w _).mul (P.on_u _)
theorem norm_q : ‖P.q‖ ≤ 1 := by simpa [P.w_u] using norm_mul_le_of_le (P.norm_w h.some) (P.norm_u h.some)
end Packing

theorem diag_le_self {a : Bop K} {M : K.Mod m} (o : a.On Sᶜ) (l : ‖a‖ ≤ 1) (h : Lies S M) : (diag m (Bop.val a)).act M ≤ M := by
  exact (o.act_diag_le (t := 0) (by simpa using h) (by simpa using l)).trans (twist_zero M).le

theorem len_diag_proj {q : Bop K} {M : K.Mod m} (o : q.On Sᶜ) (l : ‖q‖ ≤ 1) (e : q * q = q) (h : Lies S M) (w : M ≲ ball 0) :
    len ((diag m (Bop.val q)).act M) (ball t) = q.rank * len M (ball t) := by
  have r : On Sᶜ (Bop.val q).range := Class.HasMap.image o (Class.top _)
  have : (diag m (Bop.val q)).act M = M ⊓ (sub (Bop.val q).range).pow m := by
    refine le_antisymm (le_inf (diag_le_self o l h) ?_) fun x p => (mem_act _).2 ⟨x, p.1, funext fun i => ?_⟩
    · simp +contextual [SetLike.le_def, mem_act, diag_apply]
    · obtain ⟨y, h⟩ : ∃ y, sub.onMap (Bop.val q) y = fun _ => x i := by simpa using mem_pow.1 p.2 i
      simpa [diag_apply, h] using congr(sub.onMap (Bop.val $e) y ())
  rw [this, Bop.rank, ← freeRk_lat, ← len_smul_right .., lat_smul, lat_smul, len_inf_of_le inf_le_right]

theorem left_toMap_apply (f : Matrix μ ι (Bop K)) (x i) :
    (fun k => sub.onMap ((toMap f).left m) x (i, k)) = ∑ j, sub.onMap (diag m (Bop.val (f i j))) fun k => x (j, k) := by
  ext; simp [Bop.onMap_toMap_apply, diag_apply]

theorem left_toMap_le {f : Matrix μ ι (Bop K)} {M : K.Mod m} (h : ∀ i j, (diag m (Bop.val (f i j))).act M ≤ M) :
    ((toMap f).left m).act (M.right ι) ≤ M.right μ := act_le_iff.2 fun x p => (mem_preact _).2 <| mem_right.2 fun i =>
  left_toMap_apply f x i ▸ sum_mem fun j _ => h i j ((mem_act _).2 ⟨_, mem_right.1 p j, rfl⟩)

def columns (V : K.Sub m) (f : Matrix μ ι (Bop K)) : K.Mod (μ × m) := ((toMap f).left m).act ((lat V).right ι)

variable {V : K.Sub m}
theorem columns_mul (f : Matrix μ ι (Bop K)) (g : Matrix ι κ (Bop K)) : columns V (f * g) = ((toMap f).left m).act (columns V g) := by
  rw [columns, columns, ← act_comp, Bop.toMap_mul]; congr 1; ext; simp
theorem columns_within (f : Matrix μ ι (Bop K)) : columns V f ≲ ball t := by
  refine (act_mono _ (show _ ≤ (ball 0 : K.Mod ι).left m by rw [← lat_right, ball_left]; exact inf_le_right)).trans_within ?_
  rw [act_left]; within [Bop.act_toMap_within f]
theorem columns_unit (f : Matrix Unit Unit (Bop K)) : columns V f = ((diag m (Bop.val (f () ()))).act (lat V)).right Unit := by
  rw [← act_right, columns]; congr 1; ext; simp [diag_apply]
theorem rk_columns_top (f : Matrix μ ι (Bop K)) : rk (span (columns (⊤ : K.Sub Unit) f)) = rk (toMap f).range := by
  rw [columns, lat_top, ball_right, ← ball_left, act_left]; simp

theorem len_columns_le (v : On S V) {ν : Type} [Fintype ν] (f : Matrix μ ι (Bop K)) {g : Matrix ν μ (Bop K)} {h : Matrix ι κ (Bop K)}
    (a : ∀ i j, ‖g i j‖ ≤ 1) (b : ∀ i j, (h i j).On Sᶜ ∧ ‖h i j‖ ≤ 1) : len (columns V (g * (f * h))) (ball t) ≤ len (columns V f) (ball t) := by
  have w := columns_within (V := V) (t := t) (g * (f * h))
  rw [columns_mul] at w ⊢
  rw [len_act_eq _ _ _ w, columns_mul]
  refine len_mono (act_mono _ (left_toMap_le fun i j => diag_le_self (b i j).1 (b i j).2 (lies_lat.2 v))) (act_le_iff.1 ?_) (columns_within f)
  simpa only [ball_right] using left_toMap_le (f := g) (M := (ball t : K.Mod m)) fun i j => by simpa using diag_le_ball (Bop.norm_le_one_iff.1 (a i j)) (le_refl (ball t : K.Mod m))

variable (K ι μ) in
theorem exists_pack (c : S.Countable) : ∃ (r : ℝ) (u : μ → Bop K) (w : ι → Bop K), (∀ i, (u i).On Sᶜ) ∧ (∀ i, (w i).On Sᶜ) ∧
    ∀ {m : Type} [Finite m] {V : K.Sub m} {f : Matrix μ ι (Bop K)}, On S V → (∀ i j, (f i j).On S) →
      let M := (diag m (Bop.val (∑ i, u i * ∑ j, f i j * w j))).act (lat V)
      (∀ t, len (columns V f) (ball t) = r * len M (ball t)) ∧ rk (span (columns V f)) = r * rk (span M) := by
  obtain ⟨P⟩ := nonempty_packing (K := K) (ι := Option (μ ⊕ ι)) c
  let x (i : μ) : Option (μ ⊕ ι) := some (.inl i)
  let y (i : ι) : Option (μ ⊕ ι) := some (.inr i)
  refine ⟨Nat.card (Option (μ ⊕ ι)), (P.u <| x ·), (P.w <| y ·), fun _ => P.on_u _, fun _ => P.on_w _, fun {m} _ V f v o => ?_⟩
  intro M
  have comm (i j) : f i j * P.q = P.q * f i j := (o i j).commute P.on_q disjoint_compl_right
  have key (t) : len (columns V f) (ball t) = Nat.card (Option (μ ⊕ ι)) * len M (ball t) := by
    let p : Matrix Unit Unit (Bop K) := .of fun _ _ => ∑ i, P.u (x i) * ∑ j, f i j * P.w (y j)
    have a : len (columns V (f.map (P.q * ·))) (ball t) = P.q.rank * len (columns V f) (ball t) := by
      rw [← len_diag_proj P.on_q P.norm_q P.q_q _ (columns_within f), columns, columns, ← act_comp]
      · congr 2; ext x i
        simpa [diag_apply, Bop.toMap_apply, Finset.sum_fn] using congr($(map_sum (Bop.val P.q) (fun j => Bop.val (f i.1 j) fun _ => x (j, i.2)) .univ) ()).symm
      · exact Lies.act (by sites) <| Class.HasMap.left <| .comp (.ofMat _) (.comp (.matrix o) (.ofMat _))
    have b : len (columns V p) (ball t) = len (columns V (f.map (P.q * ·))) (ball t) := by
      apply le_antisymm
      · convert len_columns_le (t := t) v (f.map (P.q * ·)) (g := .of fun (_ : Unit) i => P.u (x i)) (h := .of fun j (_ : Unit) => P.w (y j))
          (fun _ _ => P.norm_u _) fun _ _ => ⟨P.on_w _, P.norm_w _⟩
        ext : 1; simp [p, Matrix.mul_apply, ← comm, mul_assoc, P.q_w]
      · convert len_columns_le (t := t) v p (g := .of fun i (_ : Unit) => P.w (x i)) (h := .of fun (_ : Unit) j => P.u (y j))
          (fun _ _ => P.norm_w _) fun _ _ => ⟨P.on_u _, P.norm_u _⟩
        ext i j : 1
        simp only [p, Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Fintype.sum_eq_single i fun k h => by simp [← mul_assoc, P.w_u_ne (show x i ≠ x k by simp [x, h.symm])],
          Fintype.sum_eq_single j fun k h => by simp [P.w_u_ne (show y k ≠ y j by simp [y, h])], ← mul_assoc, P.w_u, P.w_u, comm, ← mul_assoc, P.q_q]
    have e : columns V p = M.right Unit := columns_unit p
    rw [a, e, ← ball_right (κ := Unit), len_right M _ (diag_within _), Nat.card_unique (α := Unit), Nat.cast_one, one_mul] at b
    rw [b, ← mul_assoc, P.rank_q, one_mul]
  exact ⟨key, tendsto_nhds_unique (tendsto_len_div_atTop _ (columns_within f)) <|
    ((tendsto_len_div_atTop M (diag_within _)).const_mul _).congr fun t => by rw [key, mul_div_assoc]⟩
end FilledFibreForms

end SteinbergForms.Filling
