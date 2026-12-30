import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.IntegralBasis

noncomputable section

namespace SteinbergRankThree.Lam.Label.Source.Coord

open GaussianFoundations Maass RankTwoForms ValuedField Half Filter MeasureTheory MulOpposite
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ]
  [MulAction Γ P] [MulAction Γ H] [IsLamination P Γ H] {L : Label K P Γ H} {j j' : Cocycle σ P Γ} {T : L.Source j} {T' : L.Source j'}
  {ρ ρ' : σ → H → P → ℝ≥0} {S : Set Site} (C : T.Coord ρ S) (C' : T'.Coord ρ' S) {s : L.Fun} {x y : Bop K}

def vec : L.Fun := op C.b • T.sec

theorem vec_mem : C.vec ∈ L.sections j := Submodule.smul_mem _ _ T.sec_mem

theorem le_vec : L.Le C.vec ρ := C.le_b

@[simp] theorem b_mul_e : C.b * C.e = C.b := by simpa using (C.inj (x := C.e) (y := 1)).2 (by simp [C.idem])

@[simp] theorem code_vec : T.code C.vec = C.b := by
  rw [vec, map_smul, op_smul_eq_mul, ← proj]
  refine Bop.val_injective (Lin.Map.ext fun x => ?_)
  obtain ⟨y, -, e⟩ := Lin.Map.mem_image.1 ((C.range_b.trans_le (T.sub_le _)) (Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩))
  change Bop.val T.proj (Bop.val C.b x) = _
  rw [← e]; exact congrArg (Bop.val · y) (T.proj_mul_code T.sec_mem)

theorem smul_vec_inj : op x • C.vec = op y • C.vec ↔ C.e * x = C.e * y := by
  rw [← C.inj, ← T.code_injOn.eq_iff (Submodule.smul_mem _ _ C.vec_mem) (Submodule.smul_mem _ _ C.vec_mem)]; simp

@[simp] theorem e_mul_smul (x) : op (C.e * x) • C.vec = op x • C.vec := by rw [smul_vec_inj, ← mul_assoc, C.idem]

@[irreducible] def read (s : L.Fun) : Bop K := C.e * Classical.epsilon fun x => op x • C.vec = s

@[simp] theorem read_smul_vec (x) : C.read (op x • C.vec) = C.e * x := by
  rw [read, ← smul_vec_inj]; exact Classical.epsilon_spec (p := fun y : Bop K => op y • C.vec = _) ⟨x, rfl⟩

@[simp] theorem read_vec : C.read C.vec = C.e := by simpa using C.read_smul_vec 1

@[simp] theorem read_zero : C.read 0 = 0 := by simpa using C.read_smul_vec 0

@[simp] theorem e_mul_read (s) : C.e * C.read s = C.read s := by rw [read, ← mul_assoc, C.idem]

variable (m : s ∈ L.sections j) (l : L.Le s ρ)
include m l

theorem exists_eq_smul : ∃ x : Bop K, ‖x‖ ≤ 1 ∧ op x • C.vec = s :=
  (Bop.lattice_le_iff.1 (C.spans m l)).imp fun x h => ⟨h.1, by rw [vec, smul_smul, ← op_mul, ← h.2, T.code_smul_sec m]⟩

theorem read_smul : op (C.read s) • C.vec = s := by
  obtain ⟨x, -, rfl⟩ := C.exists_eq_smul m l; rw [read_smul_vec, e_mul_smul]

theorem b_mul_read : C.b * C.read s = T.code s := by simpa using congrArg T.code (C.read_smul m l)

theorem norm_read : ‖C.read s‖ ≤ 1 := by
  obtain ⟨x, h, rfl⟩ := C.exists_eq_smul m l; grw [read_smul_vec, norm_mul_le, h, C.norm_e, one_mul]

theorem read_mul (x) : C.read s * x = C.read (op x • s) := by
  obtain ⟨x, -, rfl⟩ := C.exists_eq_smul m l; rw [smul_smul, ← op_mul, read_smul_vec, read_smul_vec, mul_assoc]

theorem read_add {t} (m' : t ∈ L.sections j) (l' : L.Le t ρ) : C.read (s + t) = C.read s + C.read t := by
  obtain ⟨⟨x, -, rfl⟩, y, -, rfl⟩ := And.intro (C.exists_eq_smul m l) (C.exists_eq_smul m' l')
  simp only [← add_smul, ← op_add, read_smul_vec, mul_add]

theorem on_read (c : S.Countable) (o : (T.code s).On S) : (C.read s).On S := (GaussianFoundations.on_iff c).2 fun g f => by
  have := (C.inj (x := g • C.read s) (y := C.read s)).1 (by rw [C.b_mul_read m l, ← C.on_b.fixed f, ← smul_mul', C.b_mul_read m l, o.fixed f])
  rw [e_mul_read, ← C.on_e.fixed f, ← smul_mul', e_mul_read] at this
  rw [Hom.map_graph, ← Bop.val_perm, this]

end SteinbergRankThree.Lam.Label.Source.Coord
