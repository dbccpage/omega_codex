import Gln.GaussianModel.RankTwo.Lattices.Adele
import Gln.GaussianModel.RankTwo.Planes.Matrices.Rank

noncomputable section
namespace RankTwoForms.Planes.Bounded
open GaussianFoundations Maass Filter Real NumberField
open GaussianFoundations.Motives (Qbar)
open Adele (cellSize cellSize_pos)
variable {τ : Scale} {Q : Width τ} {L : Lin} [World L] {W : AllFields τ L} (F : Frame W Q) {ι ι' ι'' : τ → Type}
  {d : τ → FldInt} {C : ℝ} {x y : τ → Qbar} {a a' : ∀ i, Matrix (ι' i) (ι i) FldInt}

theorem house_le (x : Fld) : house x ≤ ‖toArch x‖ :=
  (canonicalEmbedding.norm_le_iff ..).2 fun σ => (norm_toArch_apply x (.mk σ)).ge.trans (norm_le_pi_norm ..)

theorem exists_round (x : Arch) : ∃ q : FldInt, ‖x - toArch q‖ ≤ cellSize := ⟨_, (norm_fst_le _).trans (Adele.norm_sub_floor (x, 0))⟩

abbrev cast (a : ∀ i, Matrix (ι' i) (ι i) FldInt) (i : τ) : Matrix (ι' i) (ι i) Qbar := (a i).map intEmb

def Small (a : ∀ i, Matrix (ι' i) (ι i) FldInt) : Prop := ∃ C > 0, ∀ᶠ i in τ.𝒰, ∀ u v, ‖toArch (a i u v)‖ ≤ exp (C * τ.N i)

structure Moderate (d : τ → FldInt) : Prop where
  one_le (i) (v : InfinitePlace Fld) : 1 ≤ v (d i)
  le : ∃ C > 0, ∀ᶠ i in τ.𝒰, ‖toArch (d i)‖ ≤ exp (C * τ.N i)

variable (W) in
theorem size_int (h : ∀ᶠ i in τ.𝒰, ‖toArch (d i)‖ ≤ exp (C * τ.N i)) : W.Size (C • W.infty) fun i => intEmb (d i) :=
  .of_house datum.emb (y := fun i => d i) fun c l => h.mono fun i h => ⟨(d i).2, by grw [house_le, h, l.le]⟩

variable (W) in
theorem size_cast (h : ∀ᶠ i in τ.𝒰, ∀ u v, ‖toArch (a i u v)‖ ≤ exp (C * τ.N i)) : Entries (W.Size (C • W.infty)) (cast a) :=
  .of_fun (fun _ => intEmb) (fun i k => ‖toArch k‖ ≤ exp (C * τ.N i)) (h.mono fun _ h u v => ⟨_, h u v, rfl⟩) fun _ => size_int W

theorem exists_const_le (c : ℝ) : ∃ C > 0, ∀ i : τ, c ≤ exp (C * τ.N i) := ⟨max c 1, by positivity, fun i => by
  grw [← add_one_le_exp, ← (Nat.one_le_cast (α := ℝ)).2 (τ.N_pos i), ← le_max_left]; simp⟩

namespace Small

variable (W) in
include W in
theorem adm (h : Small a) : Entries Adm (cast a) := (size_cast W h.choose_spec.2).adm

theorem of_le (h : Small a) (c : ℝ) (l : ∀ᶠ i in τ.𝒰, ∀ u v, ‖toArch (a' i u v)‖ ≤ c * ‖toArch (a i u v)‖) : Small a' := by
  obtain ⟨⟨C, _, h⟩, D, _, k⟩ := And.intro h (exists_const_le (τ := τ) c)
  exact ⟨D + C, by positivity, by filter_upwards [h, l] with i h l u v; grw [l, k i, h, add_mul, exp_add]⟩

theorem add : Small a → Small a' → Small (a + a') := fun ⟨C, c, h⟩ ⟨D, d, k⟩ => ⟨C + D + 1, by positivity, by
  filter_upwards [h, k] with i h k u v
  have n : (1 : ℝ) ≤ τ.N i := mod_cast τ.N_pos i
  calc _ ≤ exp ((C + D) * τ.N i) + exp ((C + D) * τ.N i) := by
        simp only [Pi.add_apply, Matrix.add_apply, map_add]; grw [norm_add_le, h, k]; gcongr <;> linarith
    _ ≤ _ := by rw [add_one_mul, exp_add, ← mul_two]; gcongr; linarith [add_one_le_exp (τ.N i)]⟩

theorem mul [∀ i, Fintype (ι' i)] {b : ∀ i, Matrix (ι'' i) (ι' i) FldInt} (p : τ.Poly fun i => Fintype.card (ι' i)) :
    Small b → Small a → Small fun i => b i * a i := fun ⟨C, c, h⟩ ⟨D, d, k⟩ => ⟨1 + (C + D), by positivity, by
  filter_upwards [h, k, p.le_exp one_pos] with i h k p u v
  simp only [Matrix.mul_apply, add_mul, exp_add, map_sum, map_mul]
  grw [norm_sum_le, ← p, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun w _ => by grw [norm_mul_le, h, k]⟩

theorem smul (h : Small a) (c : FldInt) : Small fun i => c • a i := h.of_le ‖toArch c‖ (.of_forall fun _ _ _ => by simpa using norm_mul_le _ _)

theorem one [∀ i, DecidableEq (ι i)] : Small fun i => (1 : Matrix (ι i) (ι i) FldInt) :=
  ⟨1, one_pos, .of_forall fun i u v => by simp only [Matrix.one_apply]; split <;> simp [exp_nonneg]⟩

end Small

namespace Moderate
variable (h : Moderate d)
include h

theorem ne_zero (i) : (d i : Fld) ≠ 0 := fun e => by have := h.one_le i (Classical.arbitrary _); norm_num [e] at this

variable (W) in
include W in
theorem adm : Adm fun i => intEmb (d i) := (size_int W h.le.choose_spec.2).adm

theorem small (c : ℝ) (l : ∀ i u v, ‖toArch (a i u v)‖ ≤ c * ‖toArch (d i)‖) : Small a :=
  .of_le (a := fun i _ _ => d i) (h.le.imp fun _ h => ⟨h.1, h.2.mono fun _ h _ _ => h⟩) c (.of_forall l)

theorem scalar_small [∀ i, DecidableEq (ι i)] : Small fun i => d i • (1 : Matrix (ι i) (ι i) FldInt) :=
  h.small 1 fun i u v => by by_cases e : u = v <;> simp [e]

theorem exists_small (a : ∀ i, Matrix (ι' i) (ι i) FldInt) : ∃ a', Small a' ∧ ∀ i u v, d i ∣ a i u v - a' i u v := by
  choose q l using fun i u v => exists_round (toArch (a i u v / d i))
  refine ⟨fun i u v => a i u v - d i * q i u v, h.small cellSize fun i u v => ?_, by simp⟩
  grw [← l i u v, ← norm_mul_le, ← map_sub, ← map_mul, sub_mul, div_mul_cancel₀ _ (h.ne_zero i)]; simp [mul_comm]

theorem small_div (s : Small a) (e : ∀ᶠ i in τ.𝒰, a i = d i • a' i) : Small a' := s.of_le 1 <| e.mono fun i e u w => by
  rw [one_mul, ArchOf.norm_le_iff]
  intro v
  grw [← ArchOf.norm_apply_le _ v, norm_toArch_apply, norm_toArch_apply, e]
  simpa using le_mul_of_one_le_left (apply_nonneg v _) (h.one_le i v)

end Moderate

theorem cast_smul (d : τ → FldInt) : (cast fun i => d i • a i) = fun i => intEmb (d i) • cast a i := by ext; simp
theorem cast_one [∀ i, DecidableEq (ι i)] : (cast fun i => (1 : Matrix (ι i) (ι i) FldInt)) = fun _ => 1 := by ext1; simp [cast]
theorem cast_mul [∀ i, Fintype (ι' i)] {b : ∀ i, Matrix (ι'' i) (ι' i) FldInt} : (cast fun i => b i * a i) = fun i => cast b i * cast a i :=
  funext fun _ => Matrix.map_mul

abbrev sc (x : τ → Qbar) : L.Map Unit Unit := F.op (.block Q) (.block Q) fun i => x i • 1

theorem sc_sc (h : Adm x) (h' : Adm y) (v) : sc F x (sc F y v) = sc F (fun i => x i * y i) v := by
  rw [F.op_op _ _ _ (.scalar h) (.scalar h')]; simp [smul_smul, mul_comm]

theorem sc_eq (d : τ → FldInt) : (sc F fun i => intEmb (d i)) = F.op (.block Q) (.block Q) (cast fun i => d i • 1) := by rw [cast_smul, cast_one]

def const : Qbar →+* L.Map Unit Unit where
  toFun c := sc F fun _ => c
  map_one' := by simpa [sc, Acts.op_block] using F.act_one
  map_zero' := by simp [sc]
  map_mul' a b := DFunLike.ext _ _ fun v => by rw [Lin.Map.mul_apply, sc_sc F (.const a) (.const b)]
  map_add' a b := by rw [← F.op_add _ _ (.scalar (Adm.const a)) (.scalar (Adm.const b))]; simp only [sc, add_smul]

theorem const_apply (c) : const F c = sc F fun _ => c := rfl
theorem on_const (c) : (On ∅).HasMap (const F c) := by rw [const_apply, sc, Acts.op_block]; exact F.on_scalar (.const c)
theorem neutral_const (c) : Neutral.HasMap (const F c) := const_apply F c ▸ F.neutral_op _ _ (.scalar (AllFields.SizeOn.const c))

def form {K : Lin} {μ : Type} [Fintype μ] (c : μ → K.Map Unit Unit) : K.Map μ Unit := ∑ m, (c m).comp (.ofMat (.pull fun _ => m))

variable {K : Lin} {μ : Type} [Fintype μ] {c : μ → K.Map Unit Unit}

theorem form_apply (x) : form c x = ∑ m, c m fun _ => x m := by simp [form]
theorem hasMap_form {P : Class K} (h : ∀ m, P.HasMap (c m)) : P.HasMap (form c) := .sum fun m _ => (h m).comp (.ofMat _)

end RankTwoForms.Planes.Bounded
