import Gln.GaussianModel.Varieties.Heart.Translation.Defs
import Gln.GaussianModel.Varieties.Heart.Sheaf.Free
import Gln.GaussianModel.Varieties.Heart.Toric.RankComparison
import Gln.GaussianModel.Varieties.Heart.StabilityCondition.LeadingTerms

noncomputable section
namespace GaussianVarieties.Heart
open RamanujanBound RamanujanBound.Variety GaussianCohomology Jets Submodule MulOpposite Matrix GaussianFoundations.Laurent
open scoped TensorProduct

namespace Probe
variable {Λ Λ' G G' R V V' W N ι κ : Type} [Ring Λ] [Ring Λ'] [AddCommGroup G] [AddCommGroup G'] [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
  [AddCommGroup W] [Module R W] [Fintype N] [DecidableEq N] [Fintype ι] {F : G → AddSubgroup Λ} {F' : G' → AddSubgroup Λ'} (x : Probe F R V) (y : Probe F R V')

def along (φ : Λ' →+* Matrix N N Λ) (tw : G' → N → G) (h : ∀ {a b f}, f ∈ F' (b - a) → ∀ i j, φ f i j ∈ F (tw b j - tw a i)) : Probe F' R (N → V) where
  act := ⟨⟨⟨fun f => x.mat (ι := N) (μ := N) (φ f.unop), by simp; rfl⟩, fun _ _ => LinearMap.ext (by simp [mat_mul])⟩, by simp, by simp⟩
  deg a := .pi .univ fun i => x.deg (tw a i)
  mem m k j _ := show x.mat (φ _) _ j ∈ x.deg _ by rw [mat_apply]; exact sum_mem fun i _ => x.mem (h m i j) (k i trivial)

structure Hom (g : V →ₗ[R] V') : Prop where
  comm (f : Λ) (v : V) : g (x.act (op f) v) = y.act (op f) (g v)
  mem {a : G} {v : V} : v ∈ x.deg a → g v ∈ y.deg a

structure Iso (g : V →ₗ[R] V') : Prop extends x.Hom y g where
  inj : Function.Injective g
  onto (a : G) : y.deg a ≤ (x.deg a).map g

variable {x y} {z : Probe F R W} {g : V →ₗ[R] V'} {f : V' →ₗ[R] W}

theorem Hom.comp (h : x.Hom y g) (k : y.Hom z f) : x.Hom z (f ∘ₗ g) := ⟨by simp [h.comm, k.comm], (k.mem <| h.mem ·)⟩

theorem Iso.comp (h : x.Iso y g) (k : y.Iso z f) : x.Iso z (f ∘ₗ g) := ⟨h.1.comp k.1, k.inj.comp h.inj, fun a => by grw [k.onto, h.onto, map_comp]⟩

theorem Hom.mat (h : x.Hom y g) (m : Matrix ι κ Λ) (v) : g.compLeft κ (x.mat m v) = y.mat m (g.compLeft ι v) := x.mat_comm (fun _ _ => h.comm _) v

end Probe

variable {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {R N V V' ι κ : Type} [OpField R] [Algebra Qbar R] [Fintype N] [DecidableEq N] [Fintype ι]
  [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V'] {ht : N → ℕ} {τ θ : X.A →ₐ[Qbar] Matrix N N X.A} {a b : X.G}

omit e in
theorem exists_lifted (τ : X.A →ₐ[Qbar] Matrix N N X.A) : ∃ φ : Forms X R →+* Matrix N N (Forms X R), ∀ c a i j, φ (c ⊗ₜ a) i j = c ⊗ₜ τ a i j :=
  ⟨(Algebra.TensorProduct.lift (S := Qbar) ((scalarAlgHom N Qbar).comp Algebra.TensorProduct.includeLeft) (Algebra.TensorProduct.includeRight.mapMatrix.comp τ)
    fun _ _ => Matrix.ext (by simp)).toRingHom, fun _ _ _ _ => (diagonal_mul ..).trans (by simp)⟩

variable (R τ) in
def lifted := (exists_lifted (R := R) τ).choose

@[simp] theorem lifted_tmul : ∀ c a i j, lifted R τ (c ⊗ₜ a) i j = c ⊗ₜ τ a i j := (exists_lifted τ).choose_spec

theorem Moves.lifted_mem (h : Moves ht τ) {f} (m : f ∈ forms X R (b - a)) (i j) : lifted R τ f i j ∈ forms X R (b + ht j • e.step - (a + ht i • e.step)) :=
  baseChange_induction m (fun c _ m => by rw [lifted_tmul]; convert forms_tmul c (h.mem m i j) using 2; module) (by simp +contextual [add_mem])

theorem Moves.lifted_diag (h : Moves ht τ) (f) {i j} (l : ht j ≤ ht i) : lifted R τ f i j = if i = j then f else 0 :=
  f.inductionOn (by simp [h.diag _ l, TensorProduct.tmul_ite]) (by simp +contextual [ite_add_ite])

namespace Probe
variable (x : Probe (formed X R) R V) {y : Probe (formed X R) R V'} (h : Moves ht τ)

def move : Probe (formed X R) R (N → V) := x.along (lifted R τ) (· + ht · • e.step) h.lifted_mem

theorem move_act (f) : (x.move h).act (op f) = x.mat (lifted R τ f) := rfl

theorem move_deg : (x.move h).deg a = .pi .univ fun i => x.deg (a + ht i • e.step) := rfl

theorem tri_move (m : Matrix ι κ _) : Tri ht (LinearMap.proj · |>.compLeft ι) (LinearMap.proj · |>.compLeft κ) ((x.move h).mat m) (x.mat m) := fun w i z => funext fun q => by
  simp only [LinearMap.compLeft_apply, Function.comp_apply, LinearMap.proj_apply, mat_apply, Finset.sum_apply, move_act]
  refine Finset.sum_congr rfl fun p _ => (Fintype.sum_eq_single i fun j n => ?_).trans (by simp [h.lifted_diag _ le_rfl])
  obtain l | l := lt_or_ge (ht j) (ht i)
  exacts [(congrArg _ (congrFun (z j l) p)).trans (map_zero _), by simp [h.lifted_diag _ l, n]]

variable {x} {g : V →ₗ[R] V'}

theorem Hom.move (k : x.Hom y g) : (x.move h).Hom (y.move h) (g.compLeft N) := ⟨fun _ => k.mat _, fun m i t => k.mem (m i t)⟩

theorem Iso.move (k : x.Iso y g) : (x.move h).Iso (y.move h) (g.compLeft N) :=
  ⟨k.1.move h, k.inj.comp_left, fun _ _ m => by choose v m w using fun i => k.onto _ (m i trivial); exact ⟨v, fun i _ => m i, funext w⟩⟩

variable (X R) in
def self : Probe (formed X R) R (Forms X R) := ⟨⟨⟨⟨(.mulRight R ·.unop), by simp; rfl⟩, fun _ _ => LinearMap.mulRight_mul ..⟩, by simp, fun _ _ => LinearMap.ext fun _ => mul_add ..⟩,
  forms X R, fun p q => forms_mul q p⟩

@[simp] theorem self_act (f v) : (self X R).act (op f) v = v * f := rfl
@[simp] theorem self_deg : (self X R).deg = forms X R := rfl
theorem self_mat (m : Matrix ι κ _) (v) : (self X R).mat m v = v ᵥ* m := funext (mat_apply _ m v)

end Probe

variable (X) in
structure Layers where
  N : Idx
  ht : N → ℕ
  τ : X.A →ₐ[Qbar] Matrix N N X.A
  moves : Moves ht τ

namespace Layers
variable (L : Layers X)

variable (X) in
abbrev one : Layers X := ⟨⟨Unit⟩, 0, (Algebra.ofId X.A _).restrictScalars Qbar, by simp +contextual [algebraMap_matrix_apply], fun _ _ _ _ => rfl⟩

abbrev comp (h : Moves ht τ) : Layers X := ⟨⟨L.N × N⟩, fun i => L.ht i.1 + ht i.2, (compAlgEquiv _ _ _ _).toAlgHom.comp (τ.mapMatrix.comp L.τ),
  fun m i j => by convert h.mem (L.moves.mem m i.1 j.1) i.2 j.2 using 2; exacts [by module, rfl], by
    rintro a ⟨i, p⟩ ⟨j, q⟩ (l : L.ht j + ht q ≤ L.ht i + ht p)
    change τ (L.τ a i j) p q = _
    obtain k | k := le_or_gt (ht q) (ht p)
    · rw [h.diag _ k]; obtain rfl | n := eq_or_ne p q
      exacts [by simp [L.moves.diag a (Nat.le_of_add_le_add_right l)], by simp [n]]
    · simp [L.moves.diag a (show L.ht j ≤ L.ht i by omega), show i ≠ j by grind]⟩

variable (R) in
abbrev inner := (Probe.self X R).move L.moves

theorem lifted_comp (h : Moves ht τ) (f i j) : lifted R (L.comp h).τ f i j = lifted R τ (lifted R L.τ f i.1 j.1) i.2 j.2 :=
  f.inductionOn (by simp) (by simp +contextual)

end Layers

variable (R τ) in
def translationEnd : Module.End R (N → Forms X R) := ∑ i, .pi fun j => (entryLinearMap Qbar _ i j ∘ₗ τ.toLinearMap).baseChange R ∘ₗ .proj i

omit e in
theorem translationEnd_apply (v j) : translationEnd R τ v j = ∑ i, lifted R τ (v i) i j := by
  rw [translationEnd, LinearMap.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => show LinearMap.baseChange R _ (v i) = _ from (v i).inductionOn (by simp) (by simp +contextual)

omit e in
theorem translationEnd_inv (h : ∀ v, shear τ (shear θ v) = v) (v) : translationEnd R τ (translationEnd R θ v) = v := by
  have pure (τ) (c : R) (v : N → X.A) : translationEnd R τ (c ⊗ₜ v ·) = (c ⊗ₜ shear τ v ·) := funext (by simp [translationEnd_apply, shear, TensorProduct.tmul_sum])
  refine LinearMap.congr_fun (LinearMap.pi_ext' (f := translationEnd R τ ∘ₗ translationEnd R θ) (g := .id) fun i => TensorProduct.AlgebraTensorModule.ext fun c a => ?_) v
  simp [show Pi.single i (c ⊗ₜ[Qbar] a) = (c ⊗ₜ (Pi.single i a : N → X.A) ·) by ext; simp [Pi.single_apply, TensorProduct.tmul_ite], pure, h]

omit e in
theorem translationEnd_mul (v f) : translationEnd R τ (v · * f) = translationEnd R τ v ᵥ* lifted R τ f := funext fun _ => by
  simpa [translationEnd_apply, mul_apply, vecMul, dotProduct, Finset.sum_mul] using Finset.sum_comm

theorem Moves.translationEnd_mem (h : Moves ht τ) {v} (m : v ∈ ((Probe.self X R).move h).deg a) : translationEnd R τ v ∈ ((Probe.self X R).move h).deg a := fun j _ => by
  rw [translationEnd_apply]; exact sum_mem fun i _ => by simpa using h.lifted_mem (a := -(ht i • e.step)) (b := a) (by simpa using m i trivial) i j

structure Kernel (X : Variety Qbar) (ε : R →ₐ[Qbar] R) where
  (ι κ : Idx)
  b : X.G
  d : Matrix ι κ (Forms X R)
  even (i j) : ∃ f, changeCoefficients (even ε) _ f = d i j

namespace Kernel
variable {ε : R →ₐ[Qbar] R} (K : Kernel X ε) (L : Layers X)

theorem commute_changeCoefficients (f g : Forms X R) : Commute (changeCoefficients (Heart.even ε) _ f) (changeCoefficients (odd ε) _ g) :=
  f.inductionOn (fun _ _ => g.inductionOn (fun _ _ => .tmul (commute_odd ..).symm (.all ..)) (by simp +contextual)) (by simp +contextual)

theorem lifted_changeCoefficients (φ : R →ₐ[Qbar] R) (f i j) : lifted R τ (changeCoefficients φ _ f) i j = changeCoefficients φ _ (lifted R τ f i j) := f.inductionOn (by simp) (by simp +contextual)

def _root_.GaussianVarieties.Heart.Outer (ε : R →ₐ[Qbar] R) (f : Forms X R) : Prop := ∀ g, Commute (changeCoefficients (Heart.even ε) _ g) f

theorem mul_mem {f} (c : Outer ε f) (m : f ∈ forms X R (b - a)) {v} (k : v ∈ (Probe.self X R).ker K.d (K.b + a)) : op f • v ∈ (Probe.self X R).ker K.d (K.b + b) := by
  refine ⟨fun i t => forms_mul (k.1 i t) m, funext fun q => ?_⟩
  choose d w using K.even
  simpa [Probe.mat_apply, Finset.sum_mul, ← w, (c _).right_comm] using congr($(k.2) q * f)

theorem mul_mem' {f} (c : Outer ε f) (m : f ∈ forms X R (b - a)) {v} (k : v ∈ (L.inner R).ker K.d (K.b + a)) : op f • v ∈ (L.inner R).ker K.d (K.b + b) := by
  refine ⟨fun i t j _ => forms_mul (k.1 i t j t) m, funext₂ fun q j => ?_⟩
  choose d w using K.even
  simpa [Probe.mat_apply, Probe.move_act, Finset.sum_mul, ← w, lifted_changeCoefficients, (c _).right_comm] using congr($(k.2) q j * f)

variable (ε V) in
def outer [Module (Forms X R)ᵐᵒᵖ V] [SMulCommClass R (Forms X R)ᵐᵒᵖ V] : (Forms X R)ᵐᵒᵖ →+* Module.End R V :=
  haveI := SMulCommClass.symm R (Forms X R)ᵐᵒᵖ V
  (Module.toModuleEnd R V).comp (Algebra.TensorProduct.map (odd ε) (.id Qbar X.A)).toRingHom.op

def plain : Probe (formed X R) R (K.ι → Forms X R) := ⟨outer _ ε, fun a => (Probe.self X R).ker K.d (K.b + a),
  fun m => K.mul_mem (commute_changeCoefficients · _) ((rise_baseChange ..).le (mem_rise m))⟩

def probe : Probe (formed X R) R (K.ι → L.N → Forms X R) := ⟨outer _ ε, fun a => (L.inner R).ker K.d (K.b + a),
  fun m => K.mul_mem' L (commute_changeCoefficients · _) ((rise_baseChange ..).le (mem_rise m))⟩

@[simp] theorem plain_act (f v p) : K.plain.act (op f) v p = v p * changeCoefficients (odd ε) _ f := rfl
@[simp] theorem testObject_act (f v p i) : (K.probe L).act (op f) v p i = v p i * changeCoefficients (odd ε) _ f := rfl

theorem iso_one : K.plain.Iso (K.probe (.one X)) ((LinearMap.pi fun _ => .id).compLeft _) := by
  have tri w := (Probe.self X R).tri_move (Layers.one X).moves K.d w () nofun
  refine ⟨⟨fun _ _ => rfl, fun {_ v} m => ⟨fun p t _ _ => by simpa using m.1 p t, funext₂ fun q _ => congrFun ((tri fun p _ => v p).trans m.2) q⟩⟩, fun _ _ w => congr(($w · ())),
    fun _ v m => ⟨(v · ()), ⟨fun p t => by simpa using m.1 p t () t, (tri v).symm.trans congr(($(m.2) · ()))⟩, rfl⟩⟩

variable (R τ) in
def _root_.GaussianVarieties.Heart.Layers.shear : (N → L.N → Forms X R) →ₗ[R] L.N × N → Forms X R := .pi fun i => .proj i.2 ∘ₗ translationEnd R τ ∘ₗ (LinearMap.proj i.1).compLeft N

theorem _root_.GaussianVarieties.Heart.Layers.shear_act (h : Moves ht τ) (f v) :
    L.shear R τ ((L.inner R).act (op f) <| v ·) = ((L.comp h).inner R).act (op f) (L.shear R τ v) := funext fun i => by
  simp only [Layers.shear, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, translationEnd_apply, LinearMap.compLeft_apply, Function.comp_apply, Probe.move_act,
    Probe.mat_apply, Probe.self_act, map_sum, Matrix.sum_apply, map_mul, mul_apply, Fintype.sum_prod_type, L.lifted_comp h, Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

theorem iso_shear (h : Moves ht τ) (k : Moves ht θ) (inv : ∀ v, shear τ (shear θ v) = v ∧ shear θ (shear τ v) = v) :
    ((K.probe L).move k).Iso (K.probe (L.comp h)) ((L.shear R τ).compLeft K.ι ∘ₗ (flipRows R _ N K.ι).toLinearMap) := by
  have p := translationEnd_inv (R := R) (inv · |>.1); have q := translationEnd_inv (R := R) (inv · |>.2)
  have inj : Function.Injective (L.shear R τ) := fun u v w => funext₂ fun j i =>
    congrFun (Function.LeftInverse.injective q (a₁ := (u · i)) (a₂ := (v · i)) (funext fun j => congrFun w (i, j))) j
  have mat (v : N → K.ι → _) (b) : ((L.comp h).inner R).mat K.d (fun a => L.shear R τ (v · a)) b = L.shear R τ fun j => (L.inner R).mat K.d (v j) b := by
    simp only [Probe.mat_apply, ← L.shear_act h, ← map_sum, Finset.sum_fn]
  refine ⟨⟨fun f v => funext₂ fun a i => ?_, fun {g v} m => ⟨fun a t i _ => ?_, funext fun b => (mat v b).trans ?_⟩⟩, inj.comp_left.comp (flipRows ..).injective, fun g v m => ?_⟩
  · refine congrFun ((congrArg (translationEnd R τ) ?_).trans (p (translationEnd R τ (v · a i.1) · * changeCoefficients (odd ε) _ f))) i.2
    rw [translationEnd_mul, q]; ext; simp [Probe.move_act, Probe.mat_apply, vecMul, dotProduct, lifted_changeCoefficients]
  · simpa only [add_smul, add_assoc] using! h.translationEnd_mem (a := K.b + g + L.ht i.1 • e.step) (v := (v · a i.1)) (fun j _ => by
      simpa only [← add_assoc, add_right_comm _ (ht j • _)] using! (m j t).1 a t i.1 t) i.2 t
  · exact (congrArg _ (funext fun j => congrFun (m j trivial).2 b)).trans (map_zero (L.shear R τ))
  let w (j a i) := translationEnd R θ (v a ⟨i, ·⟩) j
  have back : (fun a => L.shear R τ (w · a)) = v := funext₂ fun _ i => congrFun (p _) i.2
  refine ⟨w, fun j t => ⟨fun a _ i _ => ?_, funext fun b => congrFun ((map_eq_zero_iff _ inj).1 ((mat w b).symm.trans (back.symm ▸ congrFun m.2 b))) j⟩, back⟩
  simpa only [← add_assoc, add_right_comm _ (ht j • _)] using! k.translationEnd_mem (a := K.b + g + L.ht i • e.step) (v := (v a ⟨i, ·⟩))
    (fun j _ => by simpa only [add_smul, add_assoc] using! m.1 a t (i, j) t) j t

end Kernel
end GaussianVarieties.Heart
