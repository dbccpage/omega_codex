import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.LatticeLengthComparison
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Packing

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Topology Local Local.Lengths
open SteinbergRankThree.Bop (IsProj)
open Lin.Sub (inter mem_inter inter_le le_inter_iff)
variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {α : Type} [Finite α] {S F : Set Site} {θ t : ℝ} {M N : K.Mod Unit} {a π : Bop K}

omit [Datum] in
theorem act_add_le_of {a b : Bop K} (h : a.val.act M ≤ N) (k : b.val.act M ≤ N) : (a + b).val.act M ≤ N := by
  rw [map_add]; exact (act_add_le ..).trans (sup_le h k)

omit [Datum] in
theorem preact_mul (a b : Bop K) (M) : (a * b).val.submodulePreimage M = b.val.submodulePreimage (a.val.submodulePreimage M) := by ext; simp [mem_preact]

omit [Datum] in
theorem preact_inf (a : Bop K) (M N) : a.val.submodulePreimage (M ⊓ N) = a.val.submodulePreimage M ⊓ a.val.submodulePreimage N := Lin.Map.preimage_inf ..

omit [Datum] in
theorem len_image (a : Bop K) (M N) (w : a.val.act M ≲ N := by within) : len (a.val.act M) N = len M (a.val.submodulePreimage N) := by
  have k : sub a.val.ker ≤ a.val.submodulePreimage N := (preact_sub a.val ⊥).ge.trans (preact_mono _ (by simp))
  rw [← sup_eq_left.2 k, ← len_act_act a.val M _ (((Within.of_le (act_le_iff.1 le_rfl)).trans (w.submodulePreimage_mono a.val)).trans (.of_le le_sup_left))]
  exact len_congr_right (le_antisymm (le_inf inf_le_left (by rw [← act_inf_preact]; exact act_mono _ inf_le_right)) (inf_le_inf_left _ (act_le_iff.2 le_rfl)))

omit [Datum] in
theorem on_range (h : a.On S) : On S a.val.range := a.span_lattice ▸ Lies.span h.lattice

theorem preact_mark (p : IsProj π) (c : Commute π a) (θ) : a.val.submodulePreimage (sub π.val.range ⊔ ball θ) = (a * (1 - π)).val.submodulePreimage (ball θ) := by
  rw [← ((Commute.one_left a).sub_left c).eq, preact_mul]
  congr 1
  refine le_antisymm (sup_le ?_ (act_le_iff.1 (by simpa using Divisible.act_le (Bop.deep_iff.1 p.compl.deep) θ))) ?_
  · rw [← act_le_iff, act_sub, ← Bop.range_mul]; simp [sub_mul, p.idem]
  · simpa using act_add_le_of (a := π) (b := 1 - π) (M := (1 - π).val.submodulePreimage (ball θ)) (N := sub π.val.range ⊔ ball θ)
      (le_sup_of_le_left ((act_mono _ (le_top.trans sub.map_top.ge)).trans (act_sub ..).le)) (le_sup_of_le_right (act_le_iff.2 le_rfl))

omit [Datum] in
theorem cost_latticeLength_add_le_twist {L : K.Mod Unit} (h : ball 0 ≤ L) (m : M ≤ ball 0) (n : N ≤ ball 0) (p : 0 ≤ θ) (q : 0 ≤ t) :
    cost L θ (M ⊔ N) + cost L t M ≤ cost L (t + θ) (M ⊔ twist t N) := by
  simp only [cost]
  rw [len_eq_of_le_right (M ⊔ twist t N) (Y := twist t L) (Z := twist (t + θ) L) (by gcongr; linarith), add_comm, ← len_twist t (M ⊔ N) (twist θ L), twist_twist]
  refine add_le_add (len_mono_left le_sup_left _) (len_mono_left (le_inf ?_ ((twist t).mono ((sup_le m n).trans h))) _)
  rw [Hom.map_sup]; gcongr; exact twist_le M q

variable (K α) in
structure Marks (F : Set Site) where
  proj : α → Bop K
  isProj (j) : IsProj (proj j)
  S : Set Site
  countable : S.Countable
  disjoint : Disjoint F S
  on_proj (j) : (proj j).On (F ∪ S)ᶜ
  U : Bop K
  isUnit : IsProj U
  rank : U.rank = 2⁻¹
  on_unit : U.On S
  copies : Bop.Copies 2 U 1
  on_copies : copies.On S

namespace Marks
variable (m : Marks K α F) {s : Option α → Bop K}

abbrev mark (j : α) : K.Sub Unit := (m.proj j).val.range
omit [Finite α] in
theorem on_mark (j) : On m.Sᶜ (m.mark j) := on_range ((m.on_proj j).mono (by simp))
abbrev v := m.copies.v
abbrev w := m.copies.w

def factor : Option α → Bop K
  | none => m.w 0 + m.w 1
  | some j => (1 - m.proj j) * m.w 0

def new : Bop K := m.v 1 * m.w 1

omit [Finite α] in
theorem factor_spec (j) : ‖m.factor j‖ ≤ 1 ∧ (m.factor j).On Fᶜ := by
  have o (i) := (m.on_copies i).2.mono m.disjoint.subset_compl_left
  rw [← Bop.deep_zero_iff]
  cases j
  exacts [⟨(m.copies.deep_w 0).add (m.copies.deep_w 1), (o 0).add (o 1)⟩,
    ⟨(m.isProj _).compl.deep.mul (m.copies.deep_w 0), .mul (.sub .one ((m.on_proj _).mono (by simp))) (o 0)⟩]

omit [Finite α] in
theorem lattice_one_sub_eq : (1 - m.new).lattice = (m.v 0).lattice := by
  rw [show 1 - m.new = m.v 0 * m.w 0 from sub_eq_of_eq_add (by simpa [new] using m.copies.sum.symm)]
  refine le_antisymm (Bop.lattice_mul_le _ (by simpa using m.copies.deep_w 0)) (Bop.lattice_le_iff.2 ⟨m.v 0, by simpa using m.copies.deep_v 0, ?_⟩)
  simp [mul_assoc, m.copies.w_mul_v, m.copies.v_mul]

variable (s) in
def jets (θ : ℝ) : K.Mod Unit := ball 0 ⊓ opSol (fun j => s (some j)) m.mark θ ⊔ (s none).val.submodulePreimage (ball θ)

variable (s) in
abbrev length (Z : K.Sub Unit) (θ : ℝ) : ℝ := opLength s (·.elim Z m.mark) θ

omit [Datum] in
theorem opSol_option (Y : α → K.Sub Unit) (Z θ) : opSol s (·.elim Z Y) θ = opSol (fun j => s (some j)) Y θ ⊓ (s none).val.submodulePreimage (sub Z ⊔ ball θ) := by
  ext; simp [opSol, Option.forall, and_comm]

variable (h : ∀ j, ‖s j‖ ≤ 1) (o : ∀ j, (s j).On F)
include o

theorem lies_jets (θ) : Lies m.Sᶜ (opSol (fun j => s (some j)) m.mark θ) ∧ Lies m.Sᶜ ((s none).val.submodulePreimage (ball θ)) ∧ Lies m.Sᶜ (m.jets s θ) := by
  replace o (j) := (o j).mono m.disjoint.subset_compl_right
  have a : Lies m.Sᶜ (opSol (fun j => s (some j)) m.mark θ) := Class.inter _ fun j => Lies.lies_submodulePreimage (Z := sub (m.mark j) ⊔ ball θ) (by
    have : On m.Sᶜ (m.mark j) := m.on_mark j; sites) (o _)
  have b : Lies m.Sᶜ ((s none).val.submodulePreimage (ball θ)) := Lies.lies_submodulePreimage (by sites) (o _)
  exact ⟨a, b, by rw [jets]; sites⟩

theorem sol_eq (θ) : twist θ (sol (fun j => s j * m.factor j) 0) =
    (m.w 0).val.submodulePreimage (opSol (fun j => s (some j)) m.mark θ) ⊓ (m.w 0 + m.w 1).val.submodulePreimage ((s none).val.submodulePreimage (ball θ)) := by
  have this (j : α) := preact_mark (m.isProj j) ((m.on_proj j).commute (o (some j)) (by sites)) θ
  simp only [twist_sol, opSol, mark, this]
  ext; simp [sol, Option.forall, factor, mem_preact, and_comm]

include h

theorem cost_latticeLength_compl_eq_half (θ) : cost (sol (fun j => s j * m.factor j) 0) θ (1 - m.new).lattice = m.length s ⊥ θ / 2 := by
  have e : (m.v 0).val.submodulePreimage (twist θ (sol (fun j => s j * m.factor j) 0)) = m.U.val.submodulePreimage (opSol s (·.elim ⊥ m.mark) θ) := by
    rw [m.sol_eq o, opSol_option, preact_inf, preact_inf, ← preact_mul, ← preact_mul (_ + _)]
    simp [add_mul, m.copies.w_mul_v]
  have := opLength_idem (Y := (·.elim ⊥ m.mark)) (θ := θ) h (by simpa using m.isUnit.deep) m.isUnit.idem m.on_unit (fun j => (o j).mono m.disjoint.subset_compl_right)
    (Option.forall.2 ⟨Class.bot _, fun j => m.on_mark j⟩)
  rw [opLength, opSol_mul, ← e, m.rank] at this
  have w := within_sol (fun j => s j * m.factor j) 0 .rfl
  rw [div_eq_inv_mul, ← this, m.lattice_one_sub_eq]; exact len_image (m.v 0) (ball 0) (twist θ _) ((m.v 0).lattice_within.trans (by within))

theorem cost_latticeLength_sup_eq_half_add_len_jets (l : N ≤ m.U.lattice) (θ) :
    cost (sol (fun j => s j * m.factor j) 0) θ ((1 - m.new).lattice ⊔ (m.v 1).val.act N) = m.length s ⊥ θ / 2 + len N (m.jets s θ) := by
  have n := l.trans (Bop.deep_iff.1 m.isUnit.deep)
  have x := (m.v 1).act_within (M := N); have y := (m.v 0).lattice_within; have w := within_sol (fun j => s j * m.factor j) 0 .rfl
  rw [← m.cost_latticeLength_compl_eq_half h o, cost, cost, m.lattice_one_sub_eq, sup_comm, len_sup_eq _ _ _, add_comm, len_image _ _ _, m.sol_eq o, add_right_inj]
  obtain ⟨a, b, -⟩ := m.lies_jets o θ
  rw [jets]
  generalize opSol _ m.mark θ = A at a; generalize (s none).val.submodulePreimage (ball θ) = B at b
  let φ : Bop K →+* _ := ((sub (K := K)).onEnd Unit).comp Bop.val
  have e (i j x) : φ (m.w i) (φ (m.v j) x) = if i = j then φ m.U x else 0 := by
    change (φ _ * φ _) x = _; rw [← map_mul, m.copies.w_mul_v]; split <;> simp
  have u {M : K.Mod Unit} (o : Lies m.Sᶜ M) {x} (k : x ∈ M) : φ m.U x ∈ M := m.on_unit.act_le o (by simpa using m.isUnit.deep) ((mem_act _).2 ⟨x, k, rfl⟩)
  have pre {a : Bop K} {M x} : x ∈ a.val.submodulePreimage M ↔ φ a x ∈ M := mem_preact _
  refine len_congr_right (Lin.Sub.ext fun x => ?_)
  simp only [Lin.Sub.mem_inf, and_congr_right_iff, pre, Lin.Sub.mem_sup, Bop.lattice, mem_act, exists_exists_and_eq_and]
  intro k
  have f : φ m.U x = x := by
    obtain ⟨x, -, rfl⟩ := (mem_act _).1 (l k)
    change (φ _ * φ _) x = φ _ x; rw [← map_mul, m.isUnit.idem]
  constructor
  · rintro ⟨y, i, z, ⟨p, q⟩, (r : φ _ y + z = _)⟩
    obtain rfl := eq_sub_of_add_eq' r
    exact ⟨φ m.U y, ⟨u (by sites) i, by simpa [e] using p⟩, _, q, by simp [e, f]⟩
  · rintro ⟨y, ⟨i, p⟩, z, q, rfl⟩
    exact ⟨y, i, φ (m.v 1) (y + z) - φ (m.v 0) y, ⟨by simpa [e] using u a p, by simpa [e] using u b q⟩, add_sub_cancel ..⟩

omit o in
theorem within_jets (θ) {M : K.Mod Unit} (w : M ≲ ball 0 := by within) : M ≲ m.jets s θ :=
  (w.trans (ball_within_ball 0 θ)).trans (.of_le (le_sup_of_le_right (Bop.ball_le_preact (h none) θ)))

theorem length_eq (p : IsProj π) (k : π.On Fᶜ) (θ) : m.length s π.val.range θ =
    m.length s ⊤ θ + len (ball 0 ⊓ opSol (fun j => s (some j)) m.mark θ) ((s none * (1 - π)).val.submodulePreimage (ball θ)) := by
  have w := within_opSol h (·.elim π.val.range m.mark) θ (M := ball 0)
  simp only [opLength, opSol_option, preact_mark p (k.commute (o none) disjoint_compl_left)] at w ⊢
  rw [len_inf_eq _ _ _ w]; simp [Lin.Map.submodulePreimage]

theorem len_jets (p : IsProj π) (k : π.On Fᶜ) (θ) : len π.lattice (m.jets s θ) + m.length s ⊥ θ = m.length s π.val.range θ + π.rank * (s none).len θ := by
  have z := m.length_eq h o (π := 0) ⟨.zero, mul_zero _⟩ .zero θ
  have c := k.commute (o none) disjoint_compl_left
  have b := Bop.ball_le_preact (h none) θ; have l := Bop.deep_iff.1 p.deep
  rw [show (0 : Bop K).val.range = ⊥ by simp, sub_zero, mul_one] at z
  rw [z, m.length_eq h o p k, ← p.len_mul k (o none) disjoint_compl_left, c.eq, Bop.len_mul, jets, add_left_comm, add_assoc, add_right_inj]
  generalize opSol _ m.mark θ = A
  rw [← len_sup_eq _ _ _, sup_comm, len_sup_eq _ _ _, add_left_inj]
  refine len_congr_right (le_antisymm (inf_le_inf_left _ (sup_le ?_ ?_)) (le_inf inf_le_left ?_))
  · rw [← act_le_iff, ← Bop.lattice_mul]; simp [mul_assoc, sub_mul, p.idem]
  · rw [← preact_mark p c]; exact preact_mono _ le_sup_right
  · simpa only [add_sub_cancel, map_one, act_one] using act_add_le_of (a := π) (b := 1 - π) (M := ball 0 ⊓ A ⊓ (s none * (1 - π)).val.submodulePreimage (ball θ))
      (N := π.lattice ⊔ (s none).val.submodulePreimage (ball θ)) (le_sup_of_le_left (act_mono _ (inf_le_left.trans inf_le_left)))
      (le_sup_of_le_right (act_le_iff.2 (inf_le_right.trans (preact_mul ..).le)))

theorem exists_proj (p : IsProj π) (k : π.On (F ∪ m.S)ᶜ) : ∃ Z : Bop K, IsProj Z ∧ m.new * Z = Z ∧ Z.On Fᶜ ∧ Z.rank = π.rank / 2 ∧
    ∀ θ, cost (sol (fun j => s j * m.factor j) 0) θ ((1 - m.new).lattice ⊔ Z.lattice) = (m.length s π.val.range θ + π.rank * (s none).len θ) / 2 := by
  have d : Disjoint m.S (F ∪ m.S)ᶜ := by sites
  have c : m.new.On m.S := (m.on_copies 1).1.mul (m.on_copies 1).2
  have i : IsProj m.new := m.copies.orth.proj 1
  have e : (m.new * π).lattice = (m.v 1).val.act (m.U * π).lattice := by
    rw [← Bop.lattice_mul, ← mul_assoc, m.copies.v_mul, c.lattice_mul k d, (m.on_copies 1).1.lattice_mul k d]
    congr 1
    refine le_antisymm (Bop.lattice_mul_le _ (by simpa using m.copies.deep_w 1)) (Bop.lattice_le_iff.2 ⟨m.v 1, by simpa using m.copies.deep_v 1, ?_⟩)
    simp [new, mul_assoc, m.copies.w_mul_v, m.copies.v_mul]
  refine ⟨m.new * π, i.mul p (c.commute k d), by rw [← mul_assoc, i.idem], (c.mono m.disjoint.subset_compl_left).mul (k.mono (by simp)), ?_, fun θ => ?_⟩
  · rw [c.rank_mul k d, div_eq_inv_mul, ← m.rank]
    congr 1
    refine le_antisymm (by grw [new, Bop.rank_mul_le_left, v, ← m.copies.v_mul, Bop.rank_mul_le_right]) ?_
    grw [show m.U = m.w 1 * (m.new * m.v 1) by simp [new, mul_assoc, m.copies.w_mul_v, m.copies.v_mul], Bop.rank_mul_le_right, Bop.rank_mul_le_left]
  have u := on_range m.on_unit; have j := (m.lies_jets o θ).2.2
  have := Hall.len_inf_pow (Q := m.U.val.range) π.lattice (m.jets s θ) (m.within_jets h θ π.lattice_within)
  rw [e, m.cost_latticeLength_sup_eq_half_add_len_jets h o (Bop.lattice_mul_le _ (by simpa using p.deep)), m.on_unit.lattice_mul k d, m.isUnit.lattice, mul_eq_smul, lat_smul, this, ← Bop.rank, m.rank]
  linarith [m.len_jets h o p (k.mono (by simp)) θ]

theorem len_le_jets (p : IsProj π) (k : π.On Fᶜ) (a : Bop K) (θ) :
    (s none * (1 - π) * a).len θ ≤ len a.lattice (m.jets s θ) + (m.length s π.val.range θ - m.length s ⊤ θ) := by
  have b : (s none).val.submodulePreimage (ball θ) ≤ (s none * (1 - π)).val.submodulePreimage (ball θ) := by
    rw [← preact_mark p (k.commute (o none) disjoint_compl_left)]; exact preact_mono _ le_sup_right
  have := Bop.ball_le_preact (h none) θ
  rw [m.length_eq h o p k, add_sub_cancel_left, Bop.len_mul, ← len_sup_of_le (Y := ball 0 ⊓ _) b]
  exact len_triangle _ _ _ (m.within_jets h θ a.lattice_within) (by rw [jets]; within)

end Marks
end SteinbergForms.Filling.Chow
