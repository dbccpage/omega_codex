import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.MatrixAsOperator
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.GaussVertex

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Lin.Sub
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Divisor (Ample)
open Maass.Reduction.ValuationRanks.Valuations (diag)
open Maass.Reduction.ValuationRanks.Valuations (diag_apply diag_mem)
open SteinbergRankThree.Bop (toMap)

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {S : Set Site}

namespace FilledFibreForms
omit [SteinbergRankThree.Datum] in
theorem excess_preimage₄ {ι κ : Type} [Finite ι] [Finite κ] (f : K.Map ι κ) (X : K.Sub ι) (Z) : exc X (f.preimage Z) = exc (f.image X) Z := by
  have a := f.rk_exact (X ⊓ f.preimage Z)
  rw [inf_assoc, inf_eq_right.2 (f.preimage_mono bot_le), f.image_inf_preimage] at a
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [f.rk_exact X]

theorem exists_toMap {f : K.Map κ ι} (w : f.act (ball 0) ≲ ball 0) : ∃ a, toMap a = f := by
  classical
  obtain ⟨t, l⟩ := within_ball_iff.1 w
  refine ⟨.of fun i k => .mk ((Lin.Map.ofMat (.pull fun _ => i)).comp (f.comp (.ofMat (.ofEntries fun j _ => if j = k then 1 else 0)))) ⟨t, ?_⟩, ?_⟩
  · grw [SteinbergRankThree.Divisible, act_comp, act_comp, act_ofMat, act_ofMat, map_ball_le, l, map_ball_le]
  · ext x i
    simpa [Bop.toMap_apply, Finset.sum_fn] using congr($(map_sum f (fun k j => if j = k then x k else 0) .univ) i).symm

theorem on_toMap {a : Matrix μ ι (Bop K)} (o : ∀ i j, (a i j).On S) : (On S).HasMap (toMap a) := .comp (.ofMat _) (.comp (.matrix o) (.ofMat _))

namespace Packing
variable (P : Packing K ι S) {Z : K.Sub ι}

def map : K.Map Unit ι := toMap (.of fun i _ => P.w i)
@[simp] theorem map_apply (x) : P.map x = fun i => Bop.val (P.w i) x () := by ext; simp [map, Bop.toMap_apply]

theorem injective : Function.Injective P.map := (injective_iff_map_eq_zero _).2 fun x z => by
  have z (i) : Bop.val (P.w i) x = 0 := funext fun _ => by simpa using congr($z i)
  simpa [z] using congr(Bop.val $P.sum x).symm

theorem rk_preimage [Nonempty ι] (o : On S Z) : Nat.card ι * rk (P.map.preimage Z) = rk Z := by
  have i := P.injective
  have r : P.map.range = (Bop.val P.q).range.pow ι := by
    refine eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (mem_pow.2 fun j => Lin.Map.mem_image.2 ?_)) ?_
    · exact ⟨Bop.val (P.w j) x, trivial, by simpa using congr(Bop.val $(P.q_w j) x)⟩
    · rw [rk_pow, P.map.rk_image_eq _ i, ← Bop.rank, P.rank_q]; simp
  have q : On Sᶜ (Bop.val P.q).range := Class.HasMap.image P.on_q (Class.top _)
  rw [← P.map.rk_image_eq _ i, P.map.image_preimage, r, inf_comm, rk_inf_pow (by sites), ← Bop.rank, mul_left_comm, P.rank_q, mul_one]

def spread (c : Bop K) : Matrix ι ι (Bop K) := .of fun i l => P.u l * (P.w i * c)

theorem card_mul_quotRank_le_spread (o : On S Z) (c : Bop K) : Nat.card ι * exc (Bop.val c).range (P.map.preimage Z) ≤ exc (toMap (P.spread c)).range Z := by
  have e (X) : Nat.card ι * exc X Z = exc (X.right ι) (Z.right ι) := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← right_inf]; simp [mul_sub]
  rw [excess_preimage₄, e]
  refine (excess_mono₃ (fun z m => ?_) ?_).trans ((Lin.Map.tuple fun l => diag ι (Bop.val (P.w l))).excess_image_le₄ ..)
  · rw [← Lin.Map.image_comp] at m ⊢
    choose x _ e using fun l => Lin.Map.mem_image.1 (mem_right.1 m l)
    refine Lin.Map.mem_image.2 ⟨(x · ()), trivial, funext fun ⟨l, i⟩ => ?_⟩
    have s := congr($(map_sum (Bop.val (P.w l)) (fun k => Bop.val (P.spread c i k) (x k)) .univ) ())
    simp only [← Lin.Map.mul_apply, ← map_mul] at s
    rw [Fintype.sum_eq_single (f := fun k => Bop.val (P.w l * P.spread c i k) (x k)) l fun k h => by simp [spread, ← mul_assoc, P.w_u_ne h.symm, -map_mul],
      show P.w l * P.spread c i l = P.w i * c by simp [spread, ← mul_assoc, P.w_u, P.q_w]] at s
    simpa [diag_apply, Bop.toMap_apply, Finset.sum_fn] using s.trans (by simpa using congr($(e l) i))
  · refine Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (mem_right.2 fun l => ?_)
    simpa using diag_mem (On.indep o (P.on_w l) disjoint_compl_right) m

theorem le_rk_spread (c : Bop K) : Nat.card ι * c.rank ≤ rk (toMap (P.spread c)).range := by
  simpa [P.map.injective_iff.1 P.injective, Bop.rank] using P.card_mul_quotRank_le_spread (Class.bot _) c

theorem spread_le (o : On S Z) {c : Bop K} (l : (Bop.val c).range ≤ P.map.preimage Z) : (toMap (P.spread c)).range ≤ Z :=
  Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 <| by
    convert sum_mem (t := .univ) fun k _ => diag_mem (On.indep o (P.on_u k) disjoint_compl_right)
      (Lin.Map.mem_preimage.1 (l (Lin.Map.mem_image.2 ⟨fun _ => x k, trivial, rfl⟩)))
    ext; simp [Bop.toMap_apply, spread, diag_apply]
end Packing
end FilledFibreForms
open FilledFibreForms

def Forms.IsMatrix (Y : Forms n K) (D : Divisor n) (f : Y.Pt → K.Map κ ι) : Prop :=
  ∃ a : Matrix ι κ (Y.Pt → Bop K), (∀ i k, a i k ∈ Y.forms D) ∧ ∀ y, toMap (a.map (· y)) = f y

namespace Forms.IsMatrix
variable {Y : Forms n K} {D E F : Divisor n} {f g : Y.Pt → K.Map κ ι}

theorem congr (h : Y.IsMatrix D f) (e : ∀ y, f y = g y) : Y.IsMatrix D g := funext e ▸ h
theorem mono (h : Y.IsMatrix D f) (l : D ≤ E) : Y.IsMatrix E f := h.imp fun _ h => ⟨fun i k => Y.forms_mono l (h.1 i k), h.2⟩
theorem of_mem {a} (h : a ∈ Y.forms D) : Y.IsMatrix D fun y => Bop.val (a y) := ⟨.of fun _ _ => a, fun _ _ => h, by simp⟩
theorem const {f : K.Map κ ι} (w : f.act (ball 0) ≲ ball 0) : Y.IsMatrix 0 fun _ => f :=
  let ⟨a, e⟩ := exists_toMap w; ⟨a.map fun c _ => c, fun _ _ => Y.const_mem _, fun _ => e⟩
theorem ofMat (f : Mat κ ι) : Y.IsMatrix 0 fun _ => .ofMat f := const (by rw [act_ofMat]; within)
theorem add : Y.IsMatrix D f → Y.IsMatrix D g → Y.IsMatrix D fun y => f y + g y := fun ⟨a, h, e⟩ ⟨b, k, r⟩ =>
  ⟨a + b, fun i j => add_mem (h i j) (k i j), fun y => (Bop.toMap_add (a.map (· y)) (b.map (· y))).trans congr($(e y) + $(r y))⟩
theorem comp {g : Y.Pt → K.Map μ κ} (h : Y.IsMatrix D f) (k : Y.IsMatrix E g) (s : D + E = F := by first | rfl | abel1) : Y.IsMatrix F fun y => (f y).comp (g y) := by
  obtain ⟨⟨a, h, e⟩, b, k, r⟩ := And.intro h k
  refine ⟨a * b, fun i j => sum_mem fun l _ => Y.mul_mem' (h i l) (k l j) s, fun y => ?_⟩
  simp only [← e, ← r, ← Bop.toMap_mul]; congr 1; ext : 1; simp [Matrix.mul_apply]
theorem copair {g : Y.Pt → K.Map μ ι} (h : Y.IsMatrix D f) (k : Y.IsMatrix D g) : Y.IsMatrix D fun y => (f y).copair (g y) :=
  ((h.comp (ofMat .fst) (add_zero D)).add (k.comp (ofMat .snd))).congr fun _ => by ext; simp
theorem pair {g : Y.Pt → K.Map κ μ} (h : Y.IsMatrix D f) (k : Y.IsMatrix D g) : Y.IsMatrix D fun y => (f y).pair (g y) :=
  (((ofMat .inl).comp h (zero_add D)).add ((ofMat .inr).comp k)).congr fun _ => by ext _ (_ | _) <;> simp
end Forms.IsMatrix

theorem Forms.exists_rank_eq (Y : Forms n K) {a : Matrix μ ι (Y.Pt → Bop K)} (f : ∀ m i, a m i ∈ Y.ring) :
    ∃ r : ℝ, ∃ b ∈ Y.ring, ∀ y, rk (toMap (a.map (· y))).range = r * (b y).rank := by
  obtain ⟨S, c, o⟩ := Y.exists_sites fun p : μ × ι => f p.1 p.2
  obtain ⟨r, u, w, -, -, h⟩ := exists_pack K ι μ c
  refine ⟨r, ∑ i, (fun _ => u i) * ∑ j, a i j * fun _ => w j,
    sum_mem fun i _ => Y.ring.mul_mem ⟨0, Y.const_mem _⟩ (sum_mem fun j _ => Y.ring.mul_mem (f i j) ⟨0, Y.const_mem _⟩), fun y => ?_⟩
  rw [← rk_columns_top, (h (f := a.map (· y)) (Class.top _) fun i j => o (i, j) y).2]; simp [Bop.rank]

namespace Frames.Vertex
variable {Y : Frames n K} (v w : Y.Vertex)

theorem tendsto_length {D a} (h : a ∈ Y.forms D) (s) : Tendsto (fun t => v.length s t a / t) atTop (𝓝 (v.rank a)) := by
  obtain ⟨g, o⟩ := Y.exists_off Y.countable h
  convert tendsto_len_div_atTop ((v.value (g • a)).lattice ⊓ ball s) using 2
  · rw [← lenIn, v.lenIn_value _ _ (Y.perm_mem g h) o, v.length_perm]
  · rw [← v.rank_perm g, List.rank, ← v.rank_value (Y.perm_mem g h) o]; simp [Bop.rank]

theorem mean_rk_eq {a : Matrix μ ι (Y.Pt → Bop K)} (f : ∀ m i, a m i ∈ Y.ring) :
    v.mean (fun y => rk (toMap (a.map (· y))).range) = w.mean fun y => rk (toMap (a.map (· y))).range := by
  obtain ⟨r, b, ⟨D, h⟩, e⟩ := Y.exists_rank_eq f
  simp only [e, Weight.const_mul]; exact congrArg _ (v.rank_eq w h)
end Frames.Vertex

namespace Fibre.Toric
variable {Y : Fibre n K} {G : Type} [Group G] (T : Y.Toric G)

theorem rank_move {D a} (h : a ∈ Y.forms D) (g) : Y.gauss.rank (a ∘ T.move g) = Y.gauss.rank a := by
  rw [Y.gauss.rank_eq (T.vertex (g.2 * 1) 0) (T.move_mem g h), Y.gauss.rank_eq (T.vertex 1 0) h]
  exact tendsto_nhds_unique (Frames.Vertex.tendsto_length _ (T.move_mem g h) 0) (by simpa only [T.length_move _ _ _ _ _ h] using Frames.Vertex.tendsto_length _ h 0)

theorem mean_rk_move {a : Matrix μ ι (Y.Pt → Bop K)} (f : ∀ m i, a m i ∈ Y.ring) (g) :
    Y.gauss.mean (fun y => rk (toMap (a.map (· (T.move g y)))).range) = Y.gauss.mean fun y => rk (toMap (a.map (· y))).range := by
  obtain ⟨r, b, ⟨D, h⟩, e⟩ := Y.exists_rank_eq f
  simp only [e, Weight.const_mul]; exact congrArg _ (T.rank_move h g)
end Fibre.Toric

end SteinbergForms.Filling
