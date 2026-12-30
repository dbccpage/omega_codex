import Gln.GaussianModel.RationalPoints.Construction.QuadraticForms.ProbeModules

noncomputable section
namespace GaussianFoundations.Points.Construction
open MeasureTheory Zeros Zeros.Spectrum Probe
open scoped RealInnerProductSpace
variable {Z : Flow} {S : Spectrum Z} {E F G I : Type*} [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E]
  [AddCommGroup F] [Module ℝ F] [ShiftRightModule S F] [AddCommGroup G] [Module ℝ G] [ShiftRightModule S G]
  {M : I → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℝ (M i)] [∀ i, ShiftRightModule S (M i)]

variable (E) in
def forms : Submodule ℝ (E → ℝ) where
  carrier := {f | (∃ q : QuadraticForm ℝ E, ⇑q = f) ∧ ∀ (z : Z) x, f (shift z x) = Z.exp z * f x}
  zero_mem' := ⟨⟨0, rfl⟩, by simp⟩
  add_mem' := by rintro _ _ ⟨⟨p, rfl⟩, h⟩ ⟨⟨q, rfl⟩, k⟩; exact ⟨⟨p + q, rfl⟩, by simp [h, k, mul_add]⟩
  smul_mem' := by rintro c _ ⟨⟨p, rfl⟩, h⟩; exact ⟨⟨c • p, rfl⟩, by simp [h, mul_left_comm]⟩

variable (E) in
structure Form where
  toFun : E → ℝ
  mem' : toFun ∈ forms E

namespace Form

instance : FunLike (Form E) E ℝ := ⟨toFun, fun ⟨_, _⟩ ⟨_, _⟩ h => by congr⟩
instance instZero : Zero (Form E) := ⟨0, zero_mem _⟩
instance instAdd : Add (Form E) := ⟨fun g h => ⟨⇑g + h, add_mem g.2 h.2⟩⟩
instance instSub : Sub (Form E) := ⟨fun g h => ⟨⇑g - h, sub_mem g.2 h.2⟩⟩
instance instNeg : Neg (Form E) := ⟨fun g => ⟨-⇑g, neg_mem g.2⟩⟩
instance : SMul ℝ (Form E) := ⟨fun c g => ⟨c • ⇑g, Submodule.smul_mem _ c g.2⟩⟩
instance instSMulNat : SMul ℕ (Form E) := ⟨fun c g => ⟨c • ⇑g, nsmul_mem g.2 c⟩⟩
instance instSMulInt : SMul ℤ (Form E) := ⟨fun c g => ⟨c • ⇑g, zsmul_mem g.2 c⟩⟩
instance instAddCommGroup : AddCommGroup (Form E) := DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
instance : Module ℝ (Form E) := Function.Injective.module ℝ ⟨⟨DFunLike.coe, rfl⟩, fun _ _ => rfl⟩ DFunLike.coe_injective fun _ _ => rfl

variable (g h : Form E) (x v : E) (z : Z) (c : ℝ) (a : S.N)

@[ext] theorem ext {g h : Form E} (e : ∀ x, g x = h x) : g = h := DFunLike.ext _ _ e
theorem mem : ⇑g ∈ forms E := g.2
@[simp] theorem coe_mk (f : E → ℝ) (m) : ⇑(mk f m) = f := rfl

def eval : Form E →ₗ[ℝ] ℝ := ⟨⟨(· x), fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem eval_apply : eval x g = g x := rfl
@[simp] theorem zero_apply : (0 : Form E) x = 0 := rfl
@[simp] theorem add_apply : (g + h) x = g x + h x := rfl
@[simp] theorem sub_apply : (g - h) x = g x - h x := rfl
@[simp] theorem neg_apply : (-g) x = -g x := rfl
@[simp] theorem smul_apply : (c • g) x = c * g x := rfl
@[simp] theorem sum_apply (s : Finset I) (g : I → Form E) : (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := map_sum (eval x) g s

def toQuadratic : QuadraticForm ℝ E := g.2.1.choose.copy g g.2.1.choose_spec.symm

@[simp] theorem coe_toQuadratic : ⇑g.toQuadratic = g := rfl
@[simp] theorem apply_zero : g 0 = 0 := g.toQuadratic.map_zero
@[simp] theorem apply_neg : g (-x) = g x := g.toQuadratic.map_neg x
@[simp] theorem apply_smul : g (c • x) = c ^ 2 * g x := (g.toQuadratic.map_smul c x).trans (by simp [sq])
@[simp] theorem apply_shift : g (shift z x) = Z.exp z * g x := g.2.2 z x
@[simp] theorem apply_rot : g (rot z x) = g x := by simp [rot_eq, (Z.exp_pos z).le, (Z.exp_pos z).ne']

def bil : Form E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ := QuadraticMap.associated (R := ℝ) ∘ₗ ⟨⟨toQuadratic, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem bil_eq : g.bil x v = (g (x + v) - g x - g v) / 2 := by
  have : 2 • g.bil x v = g (x + v) - g x - g v := LinearMap.congr_fun₂ (QuadraticMap.two_nsmul_associated ℝ g.toQuadratic) x v
  rw [← this]; simp
@[simp] theorem bil_self : g.bil x x = g x := QuadraticMap.associated_eq_self_apply ℝ g.toQuadratic x
theorem bil_comm : g.bil x v = g.bil v x := by rw [bil_eq, bil_eq, add_comm]; ring
theorem apply_add : g (x + v) = g x + 2 * g.bil x v + g v := by rw [bil_eq]; ring
theorem apply_sub : g (x - v) = g x - 2 * g.bil x v + g v := by simp [sub_eq_add_neg, apply_add]
theorem parallelogram : g (x + v) + g (x - v) = 2 * g x + 2 * g v := by rw [apply_add, apply_sub]; ring
theorem apply_sum (s : Finset I) (x : I → E) : g (∑ i ∈ s, x i) = ∑ i ∈ s, ∑ j ∈ s, g.bil (x i) (x j) := by
  rw [← bil_self, LinearMap.map_sum₂]; simp only [map_sum]
@[simp] theorem bil_rot : g.bil (rot z x) (rot z v) = g.bil x v := by simp only [bil_eq, ← map_add, apply_rot]
@[simp] theorem bil_shift : g.bil (shift z x) (shift z v) = Z.exp z * g.bil x v := by simp only [bil_eq, ← map_add, apply_shift]; ring

theorem bil_sq_le (p : ∀ x, 0 ≤ g x) : g.bil x v ^ 2 ≤ g x * g v := by
  have := discrim_le_zero (a := g x) (b := 2 * g.bil x v) (c := g v) fun t => (p (t • x + v)).trans_eq (by simp [apply_add]; ring)
  rw [discrim] at this; linarith

instance [FiniteDimensional ℝ E] : FiniteDimensional ℝ (Form E) := .of_injective (V₂ := E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (bil (E := E)) fun g h e => ext fun x => by rw [← bil_self, e, bil_self]

@[fun_prop] theorem continuous [FiniteDimensional ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] : Continuous g := by
  have := isModuleTopologyOfFiniteDimensional (𝕜 := ℝ) (E := E)
  simpa [Function.comp_def] using (IsModuleTopology.continuous_bilinear_of_finite_left g.bil).comp (continuous_id.prodMk continuous_id)

def ofBil (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (h : ∀ (z : Z) x, B (rot z x) (rot z x) = B x x) : Form E :=
  ⟨fun x => B x x, ⟨LinearMap.BilinMap.toQuadraticMap B, rfl⟩, fun z x => by simp [shift_eq, h, ← mul_assoc, (Z.exp_pos z).le]⟩

@[simp] theorem ofBil_apply (B h) : ofBil B h x = B x x := rfl

def comap (f : ShiftEquivariantMap F E) : Form E →ₗ[ℝ] Form F where
  toFun g := ⟨fun x => g (f x), ⟨g.toQuadratic.comp f.1, rfl⟩, by simp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem comap_apply (f : ShiftEquivariantMap F E) (x) : comap f g x = g (f x) := rfl
@[simp] theorem comap_id : comap .id g = g := rfl
theorem comap_comap (f : ShiftEquivariantMap F E) (k : ShiftEquivariantMap G F) : comap k (comap f g) = comap (f.comp k) g := rfl
@[simp] theorem bil_comap (f : ShiftEquivariantMap F E) (x v) : (comap f g).bil x v = g.bil (f x) (f v) := by simp [bil_eq]

def prod (k : Form F) : Form (E × F) := comap .fst g + comap .snd k
def pi [Fintype I] (g : ∀ i, Form (M i)) : Form (∀ i, M i) := ∑ i, comap (.proj i) (g i)

variable (S) in
def normSq : Form S.N := ofBil (innerₗ S.N) fun z x => (N.rot z).inner_map_map x x

@[simp] theorem prod_apply (k : Form F) (x) : g.prod k x = g x.1 + k x.2 := rfl
@[simp] theorem pi_apply [Fintype I] (g : ∀ i, Form (M i)) (x) : pi g x = ∑ i, g i (x i) := by simp [pi]
@[simp] theorem normSq_apply : normSq S a = ‖a‖ ^ 2 := real_inner_self_eq_norm_sq a
@[simp] theorem bil_prod (k : Form F) (x v) : (g.prod k).bil x v = g.bil x.1 v.1 + k.bil x.2 v.2 := by simp [prod]
@[simp] theorem bil_pi [Fintype I] (g : ∀ i, Form (M i)) (x v) : (pi g).bil x v = ∑ i, (g i).bil (x i) (v i) := by simp [pi]
@[simp] theorem bil_normSq (b : S.N) : (normSq S).bil a b = ⟪a, b⟫ := by simp only [bil_eq, normSq_apply, norm_add_sq_real]; ring

def PosDef : Prop := ∀ x ≠ 0, 0 < g x

theorem PosDef.nonneg {g : Form E} (p : g.PosDef) (x) : 0 ≤ g x := by
  obtain rfl | n := eq_or_ne x 0
  exacts [by simp, (p x n).le]

theorem posDef_normSq : (normSq S).PosDef := fun x n => by rw [normSq_apply]; positivity

theorem PosDef.comap {g : Form E} (p : g.PosDef) {f : ShiftEquivariantMap F E} (i : Function.Injective f) : (comap f g).PosDef := fun _ n => p _ ((map_ne_zero_iff f i).2 n)

theorem PosDef.pi [Fintype I] {g : ∀ i, Form (M i)} (p : ∀ i, (g i).PosDef) : (pi g).PosDef := fun x n => by
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  rw [pi_apply]; exact Finset.sum_pos' (fun i _ => (p i).nonneg _) ⟨i, by simp, p i _ n⟩

theorem PosDef.prod {g : Form E} {k : Form F} (p : g.PosDef) (q : k.PosDef) : (g.prod k).PosDef := fun x n => by
  obtain n | n := not_and_or.1 (mt Prod.ext_iff.2 n)
  exacts [add_pos_of_pos_of_nonneg (p _ n) (q.nonneg _), add_pos_of_nonneg_of_pos (p.nonneg _) (q _ n)]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def coef : (E →ₗ[ℝ] ℝ) →ₗ[ℝ] E →ₗ[ℝ] S.N := by
  refine LinearMap.mk₂ ℝ (fun ℓ x => (exists_class ℓ x).choose) ?_ ?_ ?_ ?_ <;> intros <;> refine ext_inner_right ℝ fun a => ?_ <;>
    simp only [inner_add_left, real_inner_smul_left, (exists_class (E := E) _ _).choose_spec] <;> simp

theorem inner_coef (ℓ : E →ₗ[ℝ] ℝ) : ⟪coef ℓ x, a⟫ = ℓ (mul x a) := (exists_class ℓ x).choose_spec a

def kappa : Form E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] S.N where
  toFun g := (coef ∘ₗ g.bil).flip
  map_add' _ _ := LinearMap.ext₂ (by simp)
  map_smul' _ _ := LinearMap.ext₂ (by simp)

theorem inner_kappa : ⟪g.kappa x v, a⟫ = g.bil (mul x a) v := (inner_coef x a (g.bil v)).trans (bil_comm ..)

theorem kappa_mul_left : g.kappa (mul x a) v = star a * g.kappa x v :=
  ext_inner_right ℝ fun b => by rw [N.inner_mul_left, star_star, inner_kappa, inner_kappa, mul_mul]

theorem bil_mul : g.bil (mul x a) v = g.bil x (mul v (star a)) := by
  obtain ⟨u, c, e⟩ := exists_unit E
  have key : ∀ b ∈ u.ideal, g.bil (mul x b) v = g.bil x (mul v (star b)) := fun b m => by
    rw [N.ideal_eq_span] at m
    induction m using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨z, rfl⟩ := m
      have := rot_mul z⁻¹ v u
      rw [inv_inv, c.star_eq, e] at this
      rw [← this, mul_rot, e, ← g.bil_rot x _ z, rot_rot]; simp
    | zero => simp
    | add _ _ _ _ p q => simp [p, q]
    | smul _ _ _ p => simp [p]
  simpa only [star_mul, c.star_eq, ← mul_mul, e] using key (u * a) ⟨a, rfl⟩

@[simp] theorem star_kappa : star (g.kappa x v) = g.kappa v x :=
  ext_inner_right ℝ fun b => by rw [← N.inner_star, star_star, inner_kappa, inner_kappa, bil_mul, star_star, bil_comm]

theorem kappa_mul_right : g.kappa x (mul v a) = g.kappa x v * a := by rw [← star_kappa, kappa_mul_left]; simp
theorem norm_kappa_comm : ‖g.kappa x v‖ = ‖g.kappa v x‖ := by rw [← star_kappa, norm_star]

@[simp] theorem τ_kappa : N.τ (g.kappa x v) = g.bil x v := by
  obtain ⟨u, -, e⟩ := exists_unit E
  rw [← e x, kappa_mul_left, ← N.inner_eq, real_inner_comm, inner_kappa]

@[simp] theorem kappa_rot_right : g.kappa x (rot z v) = N.rot z (g.kappa x v) := by
  obtain ⟨u, -, e⟩ := exists_unit E
  rw [← e v, ← mul_rot, kappa_mul_right, kappa_mul_right, N.mul_rot]

@[simp] theorem kappa_shift_right : g.kappa x (shift z v) = N.shift z (g.kappa x v) := by simp [shift_eq, N.shift_apply]
theorem kappa_shift_left : g.kappa (shift z x) v = star (N.shift z (g.kappa v x)) := by rw [← star_kappa, kappa_shift_right]
theorem eval_kappa : (g.kappa x v).eval z = g.bil (shift z x) v := by rw [N.eval, star_kappa, ← kappa_shift_right, τ_kappa, bil_comm]

def kappaMap : ShiftEquivariantMap E S.N := ⟨g.kappa x, fun z v => g.kappa_shift_right x v z⟩

def kappaSq : Form E := comap (g.kappaMap x) (normSq S)

def ch : Form E := g x • g - g.kappaSq x

@[simp] theorem kappaMap_apply : g.kappaMap x v = g.kappa x v := rfl
@[simp] theorem kappaSq_apply : g.kappaSq x v = ‖g.kappa x v‖ ^ 2 := by simp [kappaSq]
theorem chernForm_apply : g.ch x v = g x * g v - ‖g.kappa x v‖ ^ 2 := by simp [ch]
theorem auxForm_comm : g.ch x v = g.ch v x := by rw [chernForm_apply, chernForm_apply, norm_kappa_comm, mul_comm]

@[simp] theorem kappa_comap (f : ShiftEquivariantMap F E) (x v) : (comap f g).kappa x v = g.kappa (f x) (f v) := ext_inner_right ℝ (by simp [inner_kappa])

@[simp] theorem kappa_comap_normSq (f : ShiftEquivariantMap E S.N) : (comap f (normSq S)).kappa x v = star (f x) * f v := ext_inner_right ℝ fun a => by
  rw [inner_kappa, N.inner_mul_left, real_inner_comm]; simp

@[simp] theorem kappa_prod (k : Form F) (x v) : (g.prod k).kappa x v = g.kappa x.1 v.1 + k.kappa x.2 v.2 := by simp [prod]
@[simp] theorem kappa_pi [Fintype I] [∀ i, FiniteDimensional ℝ (M i)] (g : ∀ i, Form (M i)) (x v) : (pi g).kappa x v = ∑ i, (g i).kappa (x i) (v i) := by simp [pi]

variable (E) in
theorem exists_posDef : ∃ n : Form E, n.PosDef := by
  let b := Module.finBasis ℝ E
  have r (ℓ) (z : Z) (x : E) : star (coef ℓ (rot z x)) = N.rot z (star (coef ℓ x)) := ext_inner_right ℝ fun a => by
    rw [← N.inner_star, star_star, inner_coef, rot_mul, ← inner_coef, ← N.inner_star, ← (N.rot z).inner_map_map]; simp [N.rot_rot]
  let f (i) : ShiftEquivariantMap E S.N := ⟨⟨⟨fun x => star (coef (b.coord i) x), by simp⟩, by simp⟩, by simp [shift_eq, r]⟩
  refine ⟨_, (PosDef.pi fun _ => posDef_normSq).comap (f := .pi f) ((injective_iff_map_eq_zero _).2 fun x h => b.forall_coord_eq_zero_iff.1 fun i => ?_)⟩
  obtain ⟨u, -, e⟩ := exists_unit E
  have : star (coef (b.coord i) x) = 0 := congrFun h i
  rw [← e x, ← inner_coef, star_eq_zero.1 this, inner_zero_left]

theorem integral {φ : Z → ℝ} (t : S.FinTest φ) : (Integrable fun z => φ z * g (shift z x + v)) ∧
    ∫ z, φ z * g (shift z x + v) = Rules.comass φ * g x + 2 * ⟪g.kappa x v, S.classOf φ⟫ + Rules.mass φ * g v := by
  obtain ⟨i, e⟩ := integral_shift t (g.bil.flip v) x
  have p := t.test.integrable_exp.mul_const (g x)
  have q := t.test.integrable.mul_const (g v)
  have r := p.fun_add (i.const_mul 2)
  have this (z) : φ z * g (shift z x + v) = Z.exp z * φ z * g x + 2 * (φ z * g.bil.flip v (shift z x)) + φ z * g v := by simp [apply_add]; ring
  simp only [this]
  refine ⟨r.add q, ?_⟩
  rw [integral_add r q, integral_add p (i.const_mul 2), integral_const_mul, e, integral_mul_const, integral_mul_const, inner_kappa]; rfl

end Form

theorem isClosed_forms : IsClosed (forms E : Set (E → ℝ)) := isClosed_of_closure_subset fun f m => by
  have key (p q : (E → ℝ) → ℝ) (h : ∀ g : Form E, p g = q g) (a : Continuous p) (b : Continuous q) : p f = q f :=
    closure_minimal (fun f m => h ⟨f, m⟩) (isClosed_eq a b) m
  refine ⟨⟨.ofPolar f (fun c x => ?_) (fun x y v => ?_) fun c x v => ?_, rfl⟩, fun z x => ?_⟩
  · refine key (· (c • x)) (c * c * · x) (by simp [sq]) ?_ ?_ <;> fun_prop
  · refine key (fun f => f (x + y + v) - f (x + y) - f v) (fun f => f (x + v) - f x - f v + (f (y + v) - f y - f v)) (fun g => g.toQuadratic.polar_add_left x y v) ?_ ?_ <;> fun_prop
  · refine key (fun f => f (c • x + v) - f (c • x) - f v) (fun f => c * (f (x + v) - f x - f v)) (fun g => g.toQuadratic.polar_smul_left c x v) ?_ ?_ <;> fun_prop
  · refine key (· (shift z x)) (Z.exp z * · x) (by simp) ?_ ?_ <;> fun_prop

variable [FiniteDimensional ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]

@[fun_prop] theorem Probe.continuous_rot : Continuous fun p : Z × E => rot p.1 p.2 := by
  obtain ⟨u, -, e⟩ := exists_unit E
  let b := Module.finBasis ℝ E
  have a (x : E) (ℓ : E →ₗ[ℝ] ℝ) : Continuous fun z : Z => ℓ (rot z x) :=
    ((continuous_const (y := Form.coef ℓ x)).inner (𝕜 := ℝ) (N.continuous_rot.comp (.prodMk_left u))).congr fun z => by simp [Form.inner_coef, mul_rot, e]
  have c (x : E) : Continuous fun z : Z => rot z x :=
    (continuous_finsetSum .univ fun i _ => (a x (b.coord i)).fun_smul (continuous_const (y := b i))).congr fun z => b.sum_repr _
  refine (continuous_finsetSum .univ fun i _ => (b.coord i).continuous_of_finiteDimensional.snd'.fun_smul (c (b i)).fst').congr fun p => ?_
  simp only [← map_smul, ← map_sum, b.coord_apply, b.sum_repr]

@[fun_prop] theorem Probe.continuous_shift : Continuous fun p : Z × E => shift p.1 p.2 := Z.continuous_exp.sqrt.fst'.smul Probe.continuous_rot

end GaussianFoundations.Points.Construction
