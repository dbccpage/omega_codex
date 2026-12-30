import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.CurveFactor
import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.ProductTriangulation

noncomputable section

namespace SteinbergRankThree.Bundles

open Half Lam Set MeasureTheory

variable [Datum]

namespace Design

variable {P Γ H V : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H] [MulAction Γ V]
  {M : Mesh P Γ V} {p : Polarisation P Γ} {K : H → V → V → V → ℝ} (D : Design M p K)

abbrev scaled (s : ℝ) (l : ∀ g v, |s| * ∑ a ∈ M.star v, ∑ b ∈ M.star v, |K g v a b| ≤ D.big) : Design M p fun g u a b => s * K g u a b :=
  { D with
    isKernel := ⟨fun g => by
      obtain ⟨f, e, h, k, eq⟩ := D.isKernel.cochains g
      exact ⟨fun u a b => s * f u a b, e, ⟨fun u a b => by rw [h.swap, mul_neg], fun a b c d => by rw [← mul_sub, h.cocycle a b c d, mul_sub],
        fun u v => Mesh.affine_mul (h.affine u v) _⟩, k, by simp [eq, mul_assoc]⟩, by simp [D.isKernel.smul],
      fun u a b => continuous_const.mul (D.isKernel.continuous u a b)⟩
    le_big := by simpa only [abs_mul, Finset.mul_sum] using l }

abbrev signed (s : ℤˣ) : Design M p fun g u a b => s * K g u a b := D.scaled s (by simpa [abs_unit_intCast] using D.le_big)

include D in
theorem exists_spare [IsLamination P Γ H] [LeafAction P Γ] : ∃ D : Design M p K,
    D.ample - p.line H ∈ powers H p ∧ ∀ g v, 2 * ∑ a ∈ M.star v, ∑ b ∈ M.star v, |K g v a b| ≤ D.big :=
  ⟨{ D with
    ample := p.line H + D.ample
    ample_mem := add_mem (line_mem_powers p) D.ample_mem
    nef c := by rw [add_assoc]; exact (nef_line p).add (D.nef c)
    big := 2 * D.big
    big_pos := mul_pos two_pos D.big_pos
    le_big g v := by linarith [D.le_big g v, D.big_pos] }, by simpa using D.ample_mem, by simpa using D.le_big⟩

end Design

structure RealForm where
  φ : Addrˣ → GL (Fin 3) ℚ_[ℓ] → ℝ
  left (δ h s) : φ (unitAddr δ * h) (unitMat δ * s) = φ h s
  harmonic (h) : IsHarmonic (φ h)
  continuous (s) : Continuous fun g : Gt => φ g s

@[simps] def _root_.SteinbergRankThree.SteinbergForm.part (F : SteinbergForm) (l : ℂ →L[ℝ] ℝ) : RealForm :=
  ⟨fun h s => l (F.φ h s), by simp only [F.left, implies_true], fun h => (F.harmonic h).map l.toAddMonoidHom,
    fun s => l.continuous.comp ((F.continuous_left s).comp continuous_subtype_val)⟩

namespace RealForm

variable (f : RealForm)

def area (g : G) : Vertex → Vertex → Vertex → ℝ := Vertex.cochain (f.φ g)

@[simp] theorem area_smul (γ : Γ) (g u v w) : f.area (γ • g) (γ • u) (γ • v) (γ • w) = f.area g u v w := by
  simp only [area, smul_vertex, Vertex.cochain_smul (f.harmonic _), Γ.smul_G, Subgroup.coe_mul, Γ.val_toG, f.left]

theorem continuous_area (u v w) : Continuous (f.area · u v w) := by
  by_cases h : Vertex.IsChamber u v w
  · obtain ⟨s, ε, e⟩ := h.exists_cochain_eq (V := ℝ)
    simp only [area, e]; exact ((f.continuous s).comp G.isOpenEmbedding_toGt.continuous).const_smul ε
  · simpa only [area, Vertex.cochain_of_not _ h] using continuous_const

def kernel (g : Tr Unit (Fin 2)) (u v w : ProductVertex Unit (Fin 2)) : ℝ := f.area (g.x ()) (u.x ()) (v.x ()) (w.x ()) * ProductVertex.area 0 1 u v w

variable [TatePeriod]

theorem isKernel : (stairs Unit (Fin 2)).IsKernel f.kernel :=
  ⟨fun _ => ⟨_, _, (covers_x _ ()).isCochain (isCochain_cochain (f.harmonic _)), isCochain_area 0 1, fun _ _ _ => rfl⟩, by simp [kernel, ProductVertex.area],
    fun _ _ _ => ((f.continuous_area ..).comp (Tr.continuous_x ())).mul continuous_const⟩

def design : Design (stairs Unit (Fin 2)) (polar Unit (Fin 2)) f.kernel := (f.isKernel.nonempty_design (polar _ _)).some.exists_spare.choose

theorem ample_sub_mem : f.design.ample - (polar Unit (Fin 2)).line _ ∈ powers _ (polar Unit (Fin 2)) :=
  (f.isKernel.nonempty_design (polar _ _)).some.exists_spare.choose_spec.1

abbrev scaled (r : ℝ) (h : |r| ≤ 2) := f.design.scaled r fun g v => by
  grw [h]; exact (f.isKernel.nonempty_design (polar _ _)).some.exists_spare.choose_spec.2 g v

end RealForm

variable [TatePeriod] (I : Type) [Fintype I]

@[reducible] def power : Fibred (Pt I (I × Fin 2)) (ProductGroup I (I × Fin 2)) (Tr I (I × Fin 2)) (Pt Unit (Fin 2)) (ProductGroup Unit (Fin 2)) (Tr Unit (Fin 2)) I :=
  ⟨polar _ _, polar _ _, fun i => .pull (fun _ => i) (i, ·), fun _ => Map.tame_pull .., 3, three_pos⟩

abbrev weights : Curves.Weights := (power I).weights

variable {I} in
def RealForm.factor (f : RealForm) (s : ℤˣ) (i : I) : Curves.Factor (weights I) (f.design.signed s).coefficients :=
  (f.design.signed s).factor (F := power I) i depth_stairs

variable {I} in
def RealForm.factorAt (f : RealForm) (r : ℝ) (h : |r| ≤ 2) (i : I) : Curves.Factor (weights I) (f.scaled r h).coefficients :=
  (f.scaled r h).factor (F := power I) i depth_stairs

variable {I} in
theorem RealForm.factor_eq (f : RealForm) (s : ℤˣ) (i : I) : f.factor s i = f.factorAt s (by simp [abs_unit_intCast]) i := rfl

end SteinbergRankThree.Bundles
