import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.Building
import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.ProductMaps

noncomputable section

namespace SteinbergRankThree.Bundles

open Half Lam Set MeasureTheory

variable [Datum] {A B A' B' : Type}

@[reducible] def VertexOf : A ⊕ B → Type
  | .inl _ => Vertex
  | .inr _ => ℤ

@[reducible] instance : ∀ c : A ⊕ B, MulAction (GroupOf c) (VertexOf c)
  | .inl _ => (inferInstance : MulAction Γ Vertex) | .inr _ => (inferInstance : MulAction Period ℤ)

variable (A B) in
abbrev ProductVertex : Type := ∀ c : A ⊕ B, VertexOf c

namespace ProductVertex

def x (v : ProductVertex A B) (a : A) : Vertex := v (.inl a)
def y (v : ProductVertex A B) (b : B) : ℤ := v (.inr b)
def mk (x : A → Vertex) (y : B → ℤ) : ProductVertex A B | .inl a => x a | .inr b => y b

@[simp] theorem x_mk (x y) : (mk x y : ProductVertex A B).x = x := rfl
@[simp] theorem y_mk (x y) : (mk x y : ProductVertex A B).y = y := rfl
@[simp] theorem x_smul (γ : ProductGroup A B) (v : ProductVertex A B) (a) : x (γ • v) a = γ.x a • v.x a := rfl
@[simp] theorem y_smul (γ : ProductGroup A B) (v : ProductVertex A B) (b) : y (γ • v) b = (γ.y b).int + v.y b := rfl

theorem ext {v w : ProductVertex A B} (x : ∀ a, v.x a = w.x a) (y : ∀ b, v.y b = w.y b) : v = w := funext fun | .inl a => x a | .inr b => y b

abbrev pull (a : A' → A) (b : B' → B) (v : ProductVertex A B) : ProductVertex A' B' := mk (fun i => v.x (a i)) fun i => v.y (b i)

def area (i j : B) (u v w : ProductVertex A B) : ℝ := (v.y i - u.y i) * (w.y j - u.y j) - (v.y j - u.y j) * (w.y i - u.y i)

end ProductVertex

variable [TatePeriod] [Fintype A] [Fintype B] [Fintype A'] [Fintype B']

def pickingOf (k : ZMod 3) : ∀ c : A ⊕ B, Picking (LeafOf c) (GroupOf c) (VertexOf c) | .inl _ => Vertex.picking k | .inr _ => Torus.picking

variable (A B) in
@[irreducible] def stairs : Mesh (Pt A B) (ProductGroup A B) (ProductVertex A B) := .total fun k => (Picking.pi (pickingOf k)).mesh

@[simp] theorem depth_stairs : (stairs A B).depth = 3 := by simp [stairs]

theorem interp_stairs (f) (z : Pt A B) :
    (stairs A B).interp f z = ∑ k, ∫ t in Ico 0 1, f (.mk (fun a => (Vertex.picking k).pick (z.x a) t) fun b => Torus.picking.pick (z.y b) t) := by
  simp only [stairs, Mesh.interp_total, Picking.interp_mesh]; congr! 4; exact ProductVertex.ext (fun _ => rfl) fun _ => rfl

theorem covers_pull (a : A' → A) (b : B' → B) : (stairs A B).Covers (stairs A' B') 1 (Map.pull a b).leaf (ProductVertex.pull a b) :=
  ⟨Map.isFn _, one_pos, by simp [interp_stairs, ProductVertex.pull]⟩

variable (B) in
theorem covers_x (a : A) : (stairs A B).Covers building 3 (·.x a) (·.x a) :=
  ⟨Pt.isFn_x a, three_pos, by simp [interp_stairs, ← Picking.interp_mesh, Vertex.picking]⟩

variable (A) in
theorem covers_y (b : B) : (stairs A B).Covers Torus.picking.mesh 3 (·.y b) (·.y b) := ⟨Pt.isFn_y b, three_pos, by simp [interp_stairs, Picking.interp_mesh]⟩

theorem interp_stairs_smul (γ : GL (Fin 3) ℚ_[ℓ]) (f x y) :
    (stairs A B).interp f (.mk (γ • x ·) y) = (stairs A B).interp (fun v => f (.mk (γ • v.x ·) v.y)) (.mk x y) := by
  simp only [interp_stairs]
  exact Fintype.sum_equiv (.addRight (γ.1.det.valuation : ZMod 3)) _ _ fun k => setIntegral_congr_fun measurableSet_Ico fun t m => by simp [Vertex.pick_smul γ k _ m]

theorem interp_y (b) (z : Pt A B) : (stairs A B).interp (·.y b) z = 3 * Torus.val (z.y b) := by simpa [Torus.interp_id] using (covers_y A b).interp (↑) z

theorem y_mem_units (b) : (·.y b) ∈ (stairs A B).units :=
  (covers_y A b).units (n := id) (by change _ ∈ unitLogs _; exact funext Torus.interp_id ▸ Torus.val_mem_unitLogs)

theorem isCochain_area (i j : B) : (stairs A B).IsCochain (ProductVertex.area i j) :=
  have h b (c : ℝ) {S} : (fun v : ProductVertex A B => v.y b - c) ∈ (stairs A B).affine S := sub_mem (Mesh.mem_affine (y_mem_units b)) (Mesh.affine_const c)
  ⟨by intros; unfold ProductVertex.area; ring, by intros; unfold ProductVertex.area; ring, fun _ _ => sub_mem (Mesh.affine_mul (h ..) _) (Mesh.affine_mul (h ..) _)⟩

variable (A) in
def square (b c : B) : ProductLine A B := ((Map.mul A b c).line - (Map.y A b).line - (Map.y A c).line) (Torus.polarisation.line Odometer)

theorem factor_square (b c : B) (γ z) : (square A b c).factor γ z =
    ((Torus.tatePeriodUnit ^ ((γ.y b).int * (γ.y c).int) / (z.y b ^ (γ.y c).int * z.y c ^ (γ.y b).int)) ^ 2 : Clˣ) := by
  simp only [square, AddMonoidHom.sub_apply, Line.factor_sub, Map.line_apply_factor, Polarisation.line_factor, Torus.polarisation, ← Units.val_div_eq_div_val]
  refine congrArg _ (Additive.ofMul.injective ?_)
  simp [-zpow_neg]; module

variable (A) in
@[simps] def poincare (b c : B) : ProductLine A B where
  __ := 3 • square A b c
  log _ := (stairs A B).interp fun v => 2 * (v.y b * v.y c)
  keeps γ _ z := by
    obtain ⟨z, rfl⟩ := MulAction.surjective γ z
    have : (fun v : ProductVertex A B => 2 * (ProductVertex.y (γ • v) b * ProductVertex.y (γ • v) c : ℝ)) = (fun v => 2 * (v.y b * v.y c : ℝ)) + (2 * (γ.y b).int : ℝ) • (fun v => (v.y c : ℝ)) +
      (2 * (γ.y c).int : ℝ) • (fun v => (v.y b : ℝ)) + fun _ => (2 * (γ.y b).int * (γ.y c).int : ℝ) := by ext; simp; ring
    have e (y : Clˣ) : lg y = -Torus.val y := (neg_neg _).symm
    rw [inv_smul_smul, Mesh.interp_smul, this, Line.factor_nsmul, logNorm_pow₆, factor_square, e]
    simp only [map_add, map_smul]; simp [interp_y, div_eq_mul_inv]; ring
  step _ := .const _
  trop _ := by simpa using (stairs A B).isTrop_interp fun v => 2 * (v.y b * v.y c)

variable (A) in
@[simps] def Map.div (b c : B) : Map (Pt A B) (ProductGroup A B) (Tr A B) Clˣ Period Odometer where
  hom := (y A b).hom / (y A c).hom
  leaf z := z.y b / z.y c
  base g := g.y b - g.y c
  isFn := by
    have h b := Torus.isFn_iff.1 (Pt.isFn_y (A := A) (B := B) (𝕜 := ⊥) b)
    exact Torus.isFn_iff.2 ⟨by simpa [div_eq_mul_inv] using (h b).1.mul (h c).2, by simpa [div_eq_mul_inv] using (h c).1.mul (h b).2⟩
  continuous := by fun_prop
  measurable := by fun_prop
  leaf_smul := by simp [Torus.smul_def, zpow_add, div_eq_mul_inv, mul_mul_mul_comm, -mul_inv_rev, mul_inv]
  base_smul _ _ := by simp [Odometer.smul_def, div_eq_mul_inv]; ring

theorem tame_poincare (b c : B) : (poincare A b c).Tame (polar A B) := by
  have n := nef_line (H := Odometer) Torus.polarisation
  obtain ⟨ν, k, a, e⟩ := (((Map.tame_y A b).add (Map.tame_y A c)).nsmul 2).1
  have : ((Map.mul A b c).line (Torus.polarisation.line _)).Tame (polar A B) := by
    refine ⟨⟨_, k, ((Map.div A b c).nef n).add a, fun γ z => ?_⟩, _, 0, (Map.mul A b c).nef n, by simp⟩
    rw [← e, Line.factor_add, ← mul_assoc]
    simp only [two_nsmul, Line.factor_add, Map.line_apply_factor, Polarisation.line_factor, Torus.polarisation, ← Units.val_mul]
    refine congrArg (Units.val · * _) (Additive.ofMul.injective ?_)
    simp [-zpow_neg, div_eq_mul_inv]; module
  exact (((this.sub (Map.tame_y A b)).sub (Map.tame_y A c)).nsmul 3).congr fun _ _ => rfl

end SteinbergRankThree.Bundles
