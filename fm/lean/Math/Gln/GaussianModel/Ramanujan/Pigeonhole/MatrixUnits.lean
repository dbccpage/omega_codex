import Gln.GaussianModel.Ramanujan.Pigeonhole.GateMaps
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.OperatorField
import Gln.GaussianModel.Foundations.Laurent.OperatorsAndLabels.RankComparison

noncomputable section
namespace RamanujanBound.Pigeon
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Finset

section
variable {R : Type} [OpField R] {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem norm_sum_orthogonal {e : ι → R} (h : OrthogonalIdempotents e) (s : Finset ι) : ‖∑ i ∈ s, e i‖ = ∑ i ∈ s, ‖e i‖ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s n ih =>
    rw [sum_cons, sum_cons, ← ih, rank_add (h.idem a) h.isIdempotentElem_sum (h.mul_sum_of_notMem n)]
    exact (sum_mul ..).trans (sum_eq_zero fun i m => h.ortho (by grind))

variable (R ι) in
structure MatrixUnits (V : Set Site) where
  E : ι → ι → R
  T : Set Site
  countable : T.Countable
  disjoint : Disjoint V T
  lies (i j) : Lies T (E i j)
  mul (i j k l) : E i j * E k l = if j = k then E i l else 0
  sum : ∑ i, E i i = 1
  norm (i j) : ‖E i j‖ = (Fintype.card ι : ℝ)⁻¹

variable (R ι) in
theorem MatrixUnits.nonempty [Nonempty ι] {V : Set Site} (c : V.Countable) : Nonempty (MatrixUnits R ι V) := by
  obtain ⟨E, m, s, n⟩ := exists_matrix_units R ι
  obtain ⟨T, cT, l⟩ := exists_lies E
  obtain ⟨g, d⟩ := Site.exists_disjoint cT c
  exact ⟨fun i j => g • E i j, _, cT.image g, d, fun i j => ((l.apply i).apply j).image g, by simp [← smul_mul', m], by simp [← smul_sum, s], by simp [n]⟩

end

variable {L : Lin} {x y : Op L} {X Y : L.Sub Unit}

def pre (x : Op L) : L.Sub Unit → L.Sub Unit := opPre (fun _ => x) fun _ => ()
def img (x : Op L) : L.Sub Unit → L.Sub Unit := (lawful_ops (fun _ => x) fun _ => ()).img

@[simp] theorem mem_pre {v} : v ∈ pre x X ↔ (fun _ => x (v ())) ∈ X := mem_opPre
theorem mem_img {v} : v ∈ img x X ↔ ∃ w ∈ X, (fun _ => x (w ())) = v := Lawful.mem_img _

theorem img_le_iff : img x X ≤ Y ↔ X ≤ pre x Y := by simp [SetLike.le_def, mem_img]

theorem img_mem {P : Class L} (h : P x.graph) (m : P X) : P (img x X) := by
  convert P.relImage h m; ext; simp [mem_img, unit_fun_eq]

theorem range_mul : (x * y).range = img x y.range := by ext; simp [mem_img, unit_fun_eq, exists_unit_fun]

variable [Tensor L]

theorem excess_img_operator : exc (img x X) Y = exc X (pre x Y) := Lawful.excess_img_eq_excess_pre ..

theorem norm_mul_eq : ‖x * y‖ = exc y.range x.ker := by
  rw [← Op.rk_range, ← excess_bot₂, range_mul, excess_img_operator]; congr 1; ext; simp [unit_fun_eq]

namespace MatrixUnits
variable [Complete L] [Products L] {ι : Type} [Fintype ι] [DecidableEq ι] {V : Set Site} (M : MatrixUnits (Op L) ι V) (o : ι)

def pack : L.Sub ι → L.Sub Unit := opPre (M.E o) fun _ => ()

@[simp] theorem mem_pack {D v} : v ∈ M.pack o D ↔ (fun i => M.E o i (v ())) ∈ D := mem_opPre

theorem apply_apply (i j k l a) : M.E i j (M.E k l a) = if j = k then M.E i l a else 0 := by rw [← Op.mul_apply, M.mul]; split <;> rfl

theorem sum_apply (v : Unit → L.M) : ∑ i, (fun _ => M.E i o (M.E o i (v ()))) = v := by ext; simp [apply_apply, ← Op.sum_apply, M.sum]

theorem comm (h : Lies V x) (i j a) : M.E i j (x a) = x (M.E i j a) := DFunLike.congr_fun (h.apart (M.lies i j) M.disjoint).commute.symm a

theorem apply_mem {κ : Type} [Finite κ] {D : L.Sub κ} (h : On M.Tᶜ D) (i j) {v} (m : v ∈ D) : (fun k => M.E i j (v k)) ∈ D :=
  Op.apply_mem (On.indep_compl (Op.lies_iff.1 (M.lies i j)) h).symm m

theorem pack_pow (h : On M.Tᶜ X) : M.pack o (X.pow ι) = X := by
  ext v; rw [mem_pack, Lin.Sub.mem_pow]
  exact ⟨fun m => M.sum_apply o v ▸ sum_mem fun i _ => M.apply_mem h i o (m i), fun m i => M.apply_mem h o i m⟩

theorem rk_pack (D) : rk (M.pack o D) = rk (D ⊓ (M.E o o).range.pow ι) := by
  have := M.pack_pow o (On _).bot
  rw [show Lin.Sub.pow ι (⊥ : L.Sub Unit) = ⊥ by ext; simp [funext_iff]] at this
  rw [← (lawful_ops (M.E o) fun _ => ()).rk_img, ← opPre, ← pack, this, inf_bot_eq, rk_bot, zero_add]
  congr 1; ext v; simp only [Lawful.mem_img, mem_pack, Lin.Sub.mem_inf, Lin.Sub.mem_pow, Op.mem_range_idem (show M.E o o * M.E o o = M.E o o by simp [M.mul])]
  refine ⟨by rintro ⟨w, m, rfl⟩; simpa [apply_apply], fun ⟨m, e⟩ => ⟨fun _ => ∑ i, M.E i o (v i), by simpa [apply_apply, e]⟩⟩

theorem excess_pack_and_rank_pack {D D'} (h : On M.Tᶜ D) (h' : On M.Tᶜ D') : exc (M.pack o D) (M.pack o D') = exc D D' / Fintype.card ι ∧
    rk (M.pack o D) = rk D / Fintype.card ι := by
  have r {D} (h : On M.Tᶜ D) : rk (M.pack o D) = rk D / Fintype.card ι := by
    rw [rk_pack, rk_inf_pow (On.indep_compl (X := (M.E o o).range) ((On _).map (Op.lies_iff.1 (M.lies o o))) h).symm, Op.rk_range, M.norm]; rfl
  exact ⟨by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, sub_div, ← r h, ← r ((On _).inf h h'), pack, opPre_inf], r h⟩

theorem exc_pack_pow_eq_card_mul (l : X ≤ (M.E o o).range) (h : On M.Tᶜ Y) : exc (M.pack o (X.pow ι)) Y = Fintype.card ι * exc X Y := by
  have r {X} (l : X ≤ (M.E o o).range) : rk (M.pack o (X.pow ι)) = Fintype.card ι * rk X := by
    rw [rk_pack, inf_eq_left.2 fun v m => Lin.Sub.mem_pow.2 fun i => l (Lin.Sub.mem_pow.1 m i)]; simp
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, mul_sub, ← r l, ← r (inf_le_of_left_le l)]
  conv_lhs => rw [← M.pack_pow o h]
  congr 2; ext; simp [forall_and]

end MatrixUnits
end RamanujanBound.Pigeon
