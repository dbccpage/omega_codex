import Gln.GaussianModel.SteinbergRankThree.Frobenius.Defs
import Gln.GaussianModel.SteinbergRankThree.Frobenius.LatticeCalculus
import Gln.GaussianModel.SteinbergRankThree.Frobenius.ProjectivePlane.Main
import Gln.GaussianModel.SteinbergRankThree.Frobenius.LightCone
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.VarietyTheory

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Hodge Frobenius Matrix
open scoped MatrixGroups
noncomputable section

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} {X Y : Sys 𝓕.Fn}

namespace Functions

theorem move_mul (φ ψ) (X) : 𝓕.move (φ * ψ) X = 𝓕.move ψ (𝓕.move φ X) := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep; simp [Action.mul_apply]

@[simp] theorem move_one (X) : 𝓕.move 1 X = X := by obtain ⟨N, A, rfl⟩ := X.exists_rep; simp [Action.one_apply]

variable (W) in
def _root_.SteinbergRankThree.Frobenius.ofG : G →* W.pairs :=
  ((MonoidHom.inr Z Addrˣ).comp G.subtype).codRestrict _ fun g => W.mem_pairs.2 ⟨1, one_mem _, by simpa using (mem_G.1 g.2).symm⟩

@[simp] theorem _root_.SteinbergRankThree.Frobenius.val_ofG (g) : (ofG W g).1 = (1, g.1) := rfl

end Functions

namespace Frobenius
variable (𝒞 : 𝓕.Classes) (x : Prime W)

namespace Prime

def unif : Unif x.p := ⟨x.ϖ, x.norm_ϖ⟩

theorem zpow_injective : Function.Injective fun j : ℤ => x.ϖ ^ j := fun i j h => by
  have p : (1 : ℝ) < x.p := mod_cast x.prime.out.one_lt
  have := congrArg (fun u : ℚ_[x.p]ˣ => ‖u.1‖) h
  simp only [Units.val_zpow_eq_zpow_val, norm_zpow, x.norm_ϖ, _root_.inv_zpow, _root_.inv_inj] at this
  exact zpow_right_injective₀ (by linarith) p.ne' this

def order (g : x.unif.group) : ℤ := g.2.choose

theorem zpow_order (g : x.unif.group) : x.ϖ ^ x.order g = g.1.det := g.2.choose_spec

theorem order_eq {g : x.unif.group} {j : ℤ} (h : g.1.det = x.ϖ ^ j) : x.order g = j := x.zpow_injective ((x.zpow_order g).trans h)

theorem det_firstGL (u : ℚ_[x.p]ˣ) : (firstGL u).det = u := by ext; simp [firstGL, Fin.prod_univ_three]

theorem pair_mem (g : x.unif.group) : (x.θ ^ x.order g, x.s.gl g) ∈ W.pairs := by
  have d : ((firstGL x.ϖ ^ x.order g)⁻¹ * g.1).det = 1 := by simp [det_firstGL, zpow_order]
  convert mul_mem (zpow_mem x.mem (x.order g)) (ofG W (x.s.sl ⟨_, congrArg Units.val d⟩)).2 using 1
  refine Prod.ext (by simp) ?_
  show _ = x.s.gl (firstGL x.ϖ) ^ x.order g * x.s.gl _
  rw [← map_zpow, ← map_mul]
  exact congrArg x.s.gl ((mul_inv_cancel_left (firstGL x.ϖ ^ x.order g) _).symm.trans (congrArg _ (Units.ext rfl)))

def pair : x.unif.group →* W.pairs := .mk' (fun g => ⟨_, x.pair_mem g⟩) fun g h => Subtype.ext <| by
  simp [x.order_eq (g := g * h) (j := x.order g + x.order h) (by simp [_root_.zpow_add, zpow_order]), _root_.zpow_add]

theorem val_pair (g) : (x.pair g).1 = (x.θ ^ x.order g, x.s.gl g) := rfl

theorem val_pair_of_mem {g} (h : g ∈ x.unif.K) : (x.pair g).1 = (1, x.s.gl g) := by
  rw [val_pair, x.order_eq (j := 0) (by simpa using Unif.det_of_mem h), zpow_zero]

theorem pair_S : x.pair x.unif.S = x.S⁻¹ := Subtype.ext <| by
  rw [val_pair, x.order_eq (j := -1) (by simp [Unif.S, det_firstGL, unif])]; simp [S, Unif.S, unif]

theorem scale_eq (g) : x.unif.scale g = ((x.p : ℝ) ^ x.order g)⁻¹ := by
  show ‖g.1.det.1‖ = _
  rw [← zpow_order, Units.val_zpow_eq_zpow_val, norm_zpow, x.norm_ϖ, _root_.inv_zpow]

theorem exp_zpow (j : ℤ) : Z.exp (x.θ ^ j) = (x.p : ℝ) ^ j := by
  rw [← x.exp_θ]
  exact map_zpow' (⟨⟨Z.exp, by simp⟩, by simp⟩ : Z →* ℝ) (by simp) _ _

def toG {g} (h : g ∈ x.unif.K) : G := x.s.sl ⟨g.1, congrArg Units.val (Unif.det_of_mem h)⟩

theorem val_toG {g} (h : g ∈ x.unif.K) : (x.toG h).1 = x.s.gl g := congrArg x.s.gl (Units.ext rfl)

theorem pair_of_mem {g} (h : g ∈ x.unif.K) : x.pair g = ofG W (x.toG h) := Subtype.ext (by rw [x.val_pair_of_mem h, val_ofG, val_toG])

theorem eventually_level {n : ℕ} (n0 : n ≠ 0) : ∀ᶠ g : x.unif.group in 𝓝 1, x.s.gl g ∈ level n := by
  have a : ∀ᶠ g : x.unif.group in 𝓝 1, (x.s.gl g).1 - 1 ∈ Addr.lattice n := by
    simp only [Split.val_gl, add_sub_cancel_left, x.integral n, eventually_all]
    intro i j
    have c : Continuous fun g : x.unif.group => ‖(g.1.1 - 1 : Matrix _ _ _) i j‖ := (Continuous.matrix_elem (by fun_prop) i j).norm
    exact (c.tendsto 1).eventually_le_const (by simpa)
  filter_upwards [a, (continuous_inv.tendsto' 1 1 inv_one).eventually a] with g a b
  exact ⟨a, by simpa using b⟩

end Prime

def LocalActionSystems (_ : Prime W) : Type := 𝒞.good

instance : CommMonoid (LocalActionSystems 𝒞 x) := inferInstanceAs (CommMonoid 𝒞.good)

instance : MulDistribMulAction x.unif.group (LocalActionSystems 𝒞 x) where
  smul g X := ⟨𝓕.move (x.pair g)⁻¹ X.1, Functions.Classes.Good.move X.2 _⟩
  one_smul X := Subtype.ext (show 𝓕.move _ X.1 = _ by simp)
  mul_smul g h X := Subtype.ext (show 𝓕.move _ X.1 = 𝓕.move _ (𝓕.move _ X.1) by rw [map_mul, _root_.mul_inv_rev, 𝓕.move_mul])
  smul_one _ := Subtype.ext (map_one _)
  smul_mul _ X Y := Subtype.ext (map_mul _ X.1 Y.1)

variable {𝒞 x}

theorem LocalActionSystems.val_smul (g : x.unif.group) (X : LocalActionSystems 𝒞 x) : (g • X).1 = 𝓕.move (x.pair g)⁻¹ X.1 := rfl

theorem LocalActionSystems.good (X : LocalActionSystems 𝒞 x) : 𝒞.Good X.1 := X.2

theorem exists_move_eq (h : 𝒞.Good X) : ∃ n ≠ 0, ∀ g ∈ G.level n, 𝓕.move (ofG W g) X = X := by
  obtain ⟨n, n0, l⟩ := h.level
  obtain ⟨N, -, e⟩ : 𝓕.const.range X.source := 𝒞.const_eq ▸ h.finite.over.source
  refine ⟨n, n0, fun g m => ?_⟩
  show sys _ _ = _
  rw [l g m _ rfl, ← e, 𝓕.act_const, val_ofG, Action.one_apply, e]; simp

theorem inForwardCone_cls (X) : InForwardCone (𝒞.V.cls X) := by
  obtain ⟨Y, t, p, e⟩ := 𝒞.V.axis_eq
  exact inForwardCone_iff_axis.2 ⟨Variety.cls_dot_nonneg .., by rw [e, smul_dot]; exact mul_nonneg p.le (Variety.cls_dot_nonneg ..)⟩

theorem InForwardCone.act {a} (h : InForwardCone a) (φ) : InForwardCone (𝒞.act φ a) := by
  rw [inForwardCone_iff 𝒞.timelike] at h ⊢
  have p : 0 < Z.exp φ.1.1 := Real.exp_pos _
  refine ⟨𝒞.dot_act φ a a ▸ mul_nonneg (sq_nonneg _) h.1, nonneg_of_mul_nonneg_right ?_ p⟩
  rw [← smul_dot, ← 𝒞.act_H, 𝒞.dot_act]; exact mul_nonneg (sq_nonneg _) h.2

variable (𝒞 x)

def graded : Graded x.unif (LocalActionSystems 𝒞 x) (C := Cone 𝒞.V.Cl) 𝒞.H where
  isOpen X := Subgroup.isOpen_of_mem_nhds _ (g := 1) <| by
    obtain ⟨n, n0, l⟩ := exists_move_eq X.good
    filter_upwards [x.eventually_level n0, Unif.isOpen_K.mem_nhds (one_mem _)] with g a k
    refine Subtype.ext ?_
    rw [LocalActionSystems.val_smul, x.pair_of_mem k, ← map_inv]
    exact l _ (inv_mem (show (x.toG k).1 ∈ level n by rwa [x.val_toG]))
  cls X := 𝒞.V.cls X.1
  cls_mul X Y := Variety.cls_mul X.good.finite Y.good.finite
  nonneg X := Cone.nonneg_iff.2 (inForwardCone_cls (𝒞 := 𝒞) X.1)
  act g := 𝒞.act (x.pair g)⁻¹
  mono g (a b : 𝒞.V.Cl) l := show InForwardCone (𝒞.act _ b - 𝒞.act _ a) from map_sub (𝒞.act _) b a ▸ InForwardCone.act (𝒞 := 𝒞) l (x.pair g)⁻¹
  cls_smul _ X := (𝒞.act_cls _ X.good.finite).symm
  act_H g := (𝒞.act_H _).trans (congrArg (fun t : ℝ => t • 𝒞.H) (by rw [x.scale_eq, ← x.exp_zpow]; simp [x.val_pair]))
  interior := (eventually_timelike 𝒞.timelike).mono fun _ t => (Cone.nonneg_iff (E := 𝒞.V.Cl)).2 (inForwardCone_of_timelike t)
  normal := Cone.normal _
  nef := by
    refine closure_mono ?_ 𝒞.nef
    rintro _ ⟨X, l, t, p, rfl⟩
    exact ⟨⟨X, l⟩, t, p, rfl⟩

end Frobenius
end
end SteinbergRankThree
