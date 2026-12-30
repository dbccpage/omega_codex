import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.Triangulation

noncomputable section

namespace SteinbergRankThree.Bundles

open Half Lam Set Filter MeasureTheory Function

variable [Datum] {P Γ H : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H]
  {V : Type} [MulAction Γ V]

variable (Γ H V) in
structure Tiling where
  n : ℕ
  Z : Fin n → Set H
  v : Fin n → V
  measurable (j) : MeasurableSet (Z j)
  bounded : ∃ C, IsCompact C ∧ ∀ j, Z j ⊆ C
  col : H → V → Fin n
  col_eq {g w j} : col g w = j ↔ ∃ γ : Γ, γ • g ∈ Z j ∧ γ • w = v j
  step (w) : IsStep (col · w)

namespace Tiling

variable (T : Tiling Γ H V) (M : Mesh P Γ V) {j : Fin T.n} {g : H} {z : P}

section
omit [Datum]

@[simp] theorem col_smul (γ : Γ) (g w) : T.col (γ • g) (γ • w) = T.col g w :=
  let ⟨δ, h⟩ := (T.col_eq (g := g) (w := w)).1 rfl; T.col_eq.2 ⟨δ * γ⁻¹, by simpa [mul_smul]⟩

theorem col_v (m : g ∈ T.Z j) : T.col g (T.v j) = j := T.col_eq.2 ⟨1, by simpa⟩

end

def hat (j : Fin T.n) (g : H) : P → ℝ := M.interp fun w => if T.col g w = j then 1 else 0

theorem isVertical (j) : IsVertical Γ (T.hat M j) := by
  unfold hat; simpa using M.isVertical (n := fun g w => if T.col g w = j then 1 else 0) (by simp) fun w => (T.step w).map (if · = j then 1 else 0)

theorem hat_nonneg (j g z) : 0 ≤ T.hat M j g z := M.interp_nonneg (fun _ => by positivity) z

theorem hat_pos : 0 < T.hat M j g z ↔ ∃ w, T.col g w = j ∧ 0 < M.hat w z := by rw [hat, M.interp_pos fun _ => by positivity]; simp [apply_ite]

theorem sum_hat (a : Fin T.n → ℝ) (g z) : ∑ j, a j * T.hat M j g z = M.interp (fun w => a (T.col g w)) z := by
  simp only [hat, Mesh.interp, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]; rw [Finset.sum_comm]; simp

@[simp] theorem sum_hat_one (g z) : ∑ j, T.hat M j g z = M.depth := by simpa using T.sum_hat M 1 g z

def IsColouring : Prop := ∀ g v, InjOn (T.col g) (M.star v)

end Tiling

namespace Mesh

variable (M : Mesh P Γ V) [IsLamination P Γ H]
include M

theorem exists_tiling {p : V → Set H → Prop} (h : ∀ v, ∀ᶠ Z in fine H, p v Z) : ∃ T : Tiling Γ H V, ∀ j, p (T.v j) (T.Z j) := by
  lamination_instances P Γ H
  obtain ⟨C, R, c, cover⟩ := exists_bounded P Γ H
  have : ∀ᶠ Y in fine H, ∀ Z ⊆ Y, ∀ v ∈ M.verts R, p v Z := fun C c => (((M.verts R).eventually_all.2 fun v _ => h v) C c).imp fun _ k =>
    ⟨k.1, fun _ s e Z l => k.2 Z (l.trans s) fun A m g a b => l.trans (e A m g (l a) b)⟩
  obtain ⟨k, Y, -, rfl, h⟩ := exists_fine_partition this c subset_rfl c.measurableSet
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Fin k × M.verts R)
  let S (g : H) (w : V) := {j | ∃ γ : Γ, γ • g ∈ Y (e.symm j).1 ∧ γ • w = (e.symm j).2}
  have this g w : ∃ j, IsLeast (S g w) j := by
    obtain ⟨z, p⟩ := M.exists_pos w
    obtain ⟨γ, a, b⟩ := cover g z
    obtain ⟨i, a⟩ := mem_iUnion.1 a
    exact exists_min_image (S g w) id (toFinite _) ⟨e (i, ⟨γ • w, M.mem_verts.2 ⟨_, b, by simpa⟩⟩), γ, by simpa⟩
  choose col l using this
  have inv (γ : Γ) g w : col (γ • g) (γ • w) = col g w := (l ..).unique <| by
    convert l g w using 1; exact Set.ext fun j => .symm ((mul_right_surjective γ).exists.trans (by simp [S, mul_smul]))
  have m w j : MeasurableSet {g | col g w = j} := by
    have m j : Measurable (j ∈ S · w) := .exists fun γ => ((h _).1.mem.comp (measurable_const_smul γ)).and measurable_const
    simp only [← (l _ w).isLeast_iff_eq]; exact measurableSet_setOfPred.2 ((m j).and (.forall fun i => (m i).imp measurable_const))
  refine ⟨⟨n, fun j => Y (e.symm j).1 ∩ {g | col g (e.symm j).2 = j}, fun j => (e.symm j).2, fun j => (h _).1.inter (m ..),
    ⟨_, c, fun _ => inter_subset_left.trans (subset_iUnion ..)⟩, col, fun {g w j} => ⟨?_, fun ⟨γ, a, b⟩ => by rw [← inv γ, b, a.2]⟩,
    fun w => .of_finite (fun _ _ => toFinite _) (m w)⟩, fun j => (h _).2.2 _ inter_subset_left _ (e.symm j).2.2⟩
  rintro rfl; obtain ⟨γ, a, b⟩ := (l g w).1; exact ⟨γ, ⟨a, by simp [← b, inv]⟩, b⟩

variable (H)

theorem fine_apart (v w : V) : ∀ᶠ Z in fine H, ∀ γ : Γ, ∀ g ∈ Z, γ • g ∈ Z → γ • v = w → γ = 1 := by
  obtain ⟨z, p⟩ := M.exists_pos v
  obtain ⟨R, r⟩ := exists_region z
  obtain ⟨S, s⟩ := M.bounded w
  exact (fine_alone P Γ H (R ⊔ S)).mono fun _ h γ g a b e => h γ g a b z (region_mono le_sup_left r) (region_mono le_sup_right (s _ (by simpa [← e])))

variable {H}

theorem exists_colouring {p : V → Set H → Prop} (h : ∀ v, ∀ᶠ Z in fine H, p v Z) : ∃ T : Tiling Γ H V, T.IsColouring M ∧ ∀ j, p (T.v j) (T.Z j) := by
  obtain ⟨T, h⟩ := M.exists_tiling fun v => (h v).and ((M.star v).eventually_all.2 fun u _ => (M.star u).eventually_all.2 fun w _ => M.fine_apart H w v)
  refine ⟨T, fun g u v a w b e => ?_, fun j => (h j).1⟩
  obtain ⟨γ, m, x⟩ := T.col_eq.1 e
  obtain ⟨δ, n, y⟩ := (T.col_eq (g := g) (w := w)).1 rfl
  obtain rfl := mul_inv_eq_one.1 ((h _).2 (γ • u) (by simpa [← x, M.adj_comm] using a) (γ • w) (by simpa using b) (δ * γ⁻¹) _ m (by simpa [mul_smul]) (by simpa [mul_smul]))
  exact MulAction.injective δ (x.trans y.symm)

end Mesh

end SteinbergRankThree.Bundles
