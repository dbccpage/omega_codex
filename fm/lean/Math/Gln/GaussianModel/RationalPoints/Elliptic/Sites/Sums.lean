import Gln.GaussianModel.RationalPoints.Elliptic.Sites.Product
import Gln.GaussianModel.RationalPoints.Elliptic.GroupLaw.Defs

noncomputable section
namespace GaussianFoundations.Points
open Lin.Sub Variety
variable {k : Type} [Field k] [Ground k] {ι κ μ σ τ A X Y : Type} [Finite ι] [Finite κ] [Finite μ] [Variety k X] [Variety k Y]
  {L : Lin} [Module k L.M] [Linear k L] {E : M k → Submodule k (ι → k)} {K : Class L} [K.HasScalars k]

namespace Point
variable (P : Point k L)

theorem pull_image (f : Matrix κ ι k) {F} (h : Subbundle E) (h' : Subbundle F) (e : ∀ p, (E p).map (actₗ k f) = F p) : P F = (P E).scalarMap₂ f :=
  SetLike.coe_injective (P.image f (isBundle_iff.2 h) (isBundle_iff.2 h') fun p => congrArg SetLike.coe (e p)).symm

omit [Linear k L] in
theorem pull_directSum {F : M k → Submodule k (κ → k)} (h : Subbundle E) (h' : Subbundle F) : P (fun p => submoduleDirectSum (E p) (F p)) = (P E).prod (P F) :=
  P.prod (isBundle_iff.2 h) (isBundle_iff.2 h') fun _ _ => .rfl

@[simp] theorem pull_top : P (fun _ => (⊤ : Submodule k (ι → k))) = ⊤ := by
  classical
  have := Fintype.ofFinite ι
  refine top_unique fun x _ => Finset.univ_sum_single x ▸ sum_mem fun i _ => ?_
  rw [P.pull_image (scalarMatrixOf k fun x j => x (.inl j) + if j = i then x (.inr ()) else 0) (.subbundle_directSum (.const ⊤) (.const ⊤)) (.const ⊤)
    fun _ => top_unique fun v _ => ⟨Sum.elim v 0, ⟨trivial, trivial⟩, by simp⟩, P.pull_directSum (.const _) (.const _), P.top]
  exact ⟨Sum.elim 0 fun _ => x i, by simp, by simp [funext_iff, Pi.single_apply]⟩

theorem pull_inter (f : Matrix κ ι k) {F G} (h : Subbundle E) (h' : Subbundle F) (b : Subbundle G) (e : ∀ p v, v ∈ G p ↔ v ∈ E p ∧ act f v ∈ F p) :
    P G = P E ⊓ (P F).scalarComap f := by
  let g : Matrix (ι ⊕ κ) ι k := .fromRows ((1 : Mat ι ι).toK k) f
  have i : Function.Injective (actₗ k g) := fun v w e => funext fun i => by simpa [g] using congrFun e (.inl i)
  have c := b.map g (fun _ => rfl) fun p q => by simp only [← (Submodule.equivMapOfInjective _ i _).finrank_eq, b.rank_eq p q]
  have m := P.kernel (.fromCols f (-(1 : Mat κ κ).toK k)) (isBundle_iff.2 (h.subbundle_directSum h')) (isBundle_iff.2 c) fun p v =>
    ⟨by rintro ⟨v, m, rfl⟩; simpa [g, e] using m, fun m => ⟨fun i => v (.inl i), by simp_all [add_neg_eq_zero], by ext (i | i) <;> simp_all [g, add_neg_eq_zero]⟩⟩
  rw [P.pull_image (Mat.fst.toK k) c b fun p => by ext; simp [g]]
  ext x
  simp only [mem_scalarMap, m, P.pull_directSum h h']
  exact ⟨by rintro ⟨y, m, rfl⟩; simp [add_neg_eq_zero] at m; simp [m], fun m => ⟨Sum.elim x (act f x), by simpa using m⟩⟩

def toL : LPoint (M k) L := ⟨⊤, P.pull, fun h => P.junk (by simpa), by simp, fun f _ _ _ => P.pull_inter f, fun f _ _ => P.pull_image f⟩

@[simp] theorem toL_apply : P.toL E = P E := rfl
instance : P.toL.Full := ⟨rfl⟩

theorem toL_injective : Function.Injective (toL (k := k) (L := L)) := fun P Q h => by
  have e : @P.pull = @Q.pull := congrArg (fun R : LPoint (M k) L => @R.pull) h
  cases P; cases Q; congr

variable {P} {Q : Point k L}

@[ext] theorem ext (h : P line = Q line) : P = Q := toL_injective (LPoint.ext_line rfl fun _ => h)

omit [K.HasScalars k] in
theorem toL_in (h : K (P line)) : P.toL.In K := ⟨K.top, fun _ => h⟩

theorem mem (h : K (P line)) (E : M k → Submodule k (ι → k)) : K (P E) := (toL_in h).mem E
theorem eq_eval (P : Point k L) (E : M k → Submodule k (ι → k)) : P E = (formula E).eval ⊤ fun _ => P line := P.toL.eq_eval E

end Point

namespace LPoint
variable (R : LPoint X L) {φ ψ : X → M k}

def toPoint (P : LPoint (M k) L) [P.Full] : Point k L where
  pull := P.pull
  junk h := P.junk (by simpa using h)
  top := by simp
  prod h h' e := by rw [← P.apply_submoduleDirectSum_eq_prod (isBundle_iff.1 h) (isBundle_iff.1 h')]; congr; ext p v; exact e p v
  image f _ _ h h' e := by rw [P.image f (isBundle_iff.1 h) (isBundle_iff.1 h') fun p => SetLike.coe_injective (e p)]; rfl
  kernel f _ _ h h' e x := by simp [P.ker_eq f (isBundle_iff.1 h) (isBundle_iff.1 h') e]

@[simp] theorem toPoint_apply (P : LPoint (M k) L) [P.Full] : P.toPoint E = P E := rfl
@[simp] theorem toL_toPoint (P : LPoint (M k) L) [P.Full] : P.toPoint.toL = P := ext fun _ _ _ _ => rfl

open Classical in
def point (φ : X → M k) : Point k L := if h : R.Full ∧ Morphism φ then have := h.1; (R.map φ h.2).toPoint else (const L 0).toPoint

variable [R.Full]

theorem toL_point (m : Morphism φ) : (R.point φ).toL = R.map φ := by simp [point, m, ‹R.Full›]

theorem point_apply (h : Subbundle E) (m : Morphism φ := by fun_prop) : R.point φ E = R fun p => E (φ p) := by
  rw [← Point.toL_apply, R.toL_point m, map_apply _ _ h]

theorem point_line (m : Morphism φ := by fun_prop) : R.point φ line = R fun p => line (φ p) := R.point_apply .line

theorem point_map {ψ : X → Y} (n : Morphism ψ) {φ : Y → M k} (m : Morphism φ := by fun_prop) : (R.map ψ).point φ = R.point fun p => φ (ψ p) :=
  Point.ext (by rw [point_line _, point_line _, map_apply _ _ (m.pull .line)])

variable {R} in
omit [R.Full] in
theorem In.point (h : R.In K) (φ) (E : M k → Submodule k (ι → k)) : K (R.point φ E) := by
  unfold LPoint.point; split_ifs with m
  exacts [(h.map m.2).mem E, (const_in 0).mem E]

end LPoint

namespace Point
variable (P Q : Point k L)

def ofLine (k : Type) [Field k] [Ground k] [Module k L.M] [Linear k L] (A : L.Sub (Fin 4)) : Point k L := (LPoint.ofLines (M k) ⊤ fun _ => A).toPoint

@[simp] theorem ofLine_line : ofLine k (P line) = P := toL_injective (by rw [ofLine, LPoint.toL_toPoint]; exact LPoint.ofLines_eq rfl fun _ => rfl)
@[simp] theorem point_id : P.toL.point (fun p => p) = P := ext (P.toL.point_line)

section
variable [Finite σ] (P : σ → Point k L)

def pi : LPoint (σ → M k) L := .ofLines _ ⊤ fun j => P j line

instance : (pi P).Full := by unfold pi; infer_instance

def Joint : Prop := ∀ j, (pi P).point (· j) = P j

end

def comb [Fintype σ] (a : σ → GaussianInt) (P : σ → Point k L) : Point k L := (pi P).point (M.row a)

instance [SMul A (M k)] : SMul A (Point k L) := ⟨fun a P => P.toL.point (a • ·)⟩

instance instZero : Zero (Point k L) := ⟨(LPoint.const L 0).toPoint⟩
instance instNeg : Neg (Point k L) := ⟨fun P => P.toL.point (- ·)⟩

instance instAdd : Add (Point k L) := ⟨fun P Q => (P.toL.prod Q.toL).point fun p => p.1 + p.2⟩

instance instSub : Sub (Point k L) := ⟨fun P Q => P + -Q⟩

theorem smul_def [SMul A (M k)] (a : A) : a • P = P.toL.point (a • ·) := rfl
theorem neg_def : -P = P.toL.point (- ·) := rfl
theorem add_def : P + Q = (P.toL.prod Q.toL).point fun p => p.1 + p.2 := rfl
theorem sub_def : P - Q = P + -Q := rfl

end Point

namespace LPoint
variable (R : LPoint X L) [R.Full] {φ ψ : X → M k}

theorem point_point (m : Morphism φ) {χ : M k → M k} (n : Morphism χ := by fun_prop) : (R.point φ).toL.point χ = R.point fun p => χ (φ p) := by
  rw [R.toL_point m, point_map _ _]

theorem smul_point (a : GaussianInt) (m : Morphism φ := by fun_prop) : a • R.point φ = R.point fun p => a • φ p := R.point_point m
theorem nsmul_point (a : ℕ) (m : Morphism φ := by fun_prop) : a • R.point φ = R.point fun p => a • φ p := R.point_point m
theorem zsmul_point (a : ℤ) (m : Morphism φ := by fun_prop) : a • R.point φ = R.point fun p => a • φ p := R.point_point m
theorem neg_point (m : Morphism φ := by fun_prop) : -R.point φ = R.point fun p => -φ p := R.point_point m

theorem prod_point (m : Morphism φ) (n : Morphism ψ) : (R.point φ).toL.prod (R.point ψ).toL = R.map fun p => (φ p, ψ p) := by
  refine ofLines_eq (by simp) ?_
  rintro (j | j) <;> rw [map_lines] <;> simp [R.point_line m, R.point_line n]

theorem add_point (m : Morphism φ := by fun_prop) (n : Morphism ψ := by fun_prop) : R.point φ + R.point ψ = R.point fun p => φ p + ψ p := by
  rw [Point.add_def, R.prod_point m n, point_map _ _]

theorem sub_point (m : Morphism φ := by fun_prop) (n : Morphism ψ := by fun_prop) : R.point φ - R.point ψ = R.point fun p => φ p - ψ p := by
  rw [Point.sub_def, neg_point _, add_point _]; simp [sub_eq_add_neg]

theorem map_eq_const (q : Y) : R.map (fun _ => q) = const L q := ext_line (by simp) fun j => by
  rw [map_lines, const_lines, R.image (.of fun i (_ : Unit) => coord (proj q j) i) (.const ⊤) (.const _) fun _ => ?_]
  · simp
  ext v
  simp only [line, Submodule.mem_span_singleton]
  exact ⟨fun ⟨w, _, e⟩ => ⟨w (), by simp [← e, act_eq, funext_iff, mul_comm]⟩, fun ⟨w, e⟩ => ⟨fun _ => w, trivial, by simp [← e, act_eq, funext_iff, mul_comm]⟩⟩

@[simp] theorem point_zero : R.point (fun _ => 0) = 0 := Point.toL_injective ((R.toL_point (.const 0)).trans ((R.map_eq_const 0).trans (toL_toPoint _).symm))

theorem pi_point [Finite σ] {φ : σ → X → M k} (m : ∀ j, Morphism (φ j)) : Point.pi (fun j => R.point (φ j)) = R.map (fun p j => φ j p) (.pi m) :=
  ofLines_eq (by simp) fun j => by rw [map_lines, R.point_line (m j)]; rfl

theorem joint_point [Finite σ] {φ : σ → X → M k} (m : ∀ j, Morphism (φ j)) : Point.Joint fun j => R.point (φ j) := fun j => by
  rw [R.pi_point m, point_map _ _]

theorem comb_point [Fintype σ] {φ : σ → X → M k} (a) (m : ∀ j, Morphism (φ j)) :
    Point.comb a (fun j => R.point (φ j)) = R.point fun p => M.row a (φ · p) := by rw [Point.comb, R.pi_point m, point_map _ _]

end LPoint

namespace Point
variable (P Q : Point k L)

theorem smul_apply (a : GaussianInt) (h : Subbundle E) : (a • P) E = P fun p => E (a • p) := P.toL.point_apply h
theorem nsmul_apply (a : ℕ) (h : Subbundle E) : (a • P) E = P fun p => E (a • p) := P.toL.point_apply h
theorem zsmul_apply (a : ℤ) (h : Subbundle E) : (a • P) E = P fun p => E (a • p) := P.toL.point_apply h
theorem neg_apply (h : Subbundle E) : (-P) E = P fun p => E (-p) := P.toL.point_apply h

instance : MulAction GaussianInt (Point k L) where
  one_smul P := by simp [smul_def]
  mul_smul a b P := by rw [smul_def P b, LPoint.smul_point _ _]; simp [smul_def, mul_smul]

theorem natCast_smul (a : ℕ) : (a : GaussianInt) • P = a • P := by simp [smul_def, Nat.cast_smul_eq_nsmul]
theorem intCast_smul (a : ℤ) : (a : GaussianInt) • P = a • P := by simp [smul_def, Int.cast_smul_eq_zsmul]
protected theorem neg_one_smul : (-1 : GaussianInt) • P = -P := by simp [smul_def, neg_def]
@[simp] protected theorem zero_smul : (0 : GaussianInt) • P = 0 := by simp [smul_def]

instance : MulAction ℕ (Point k L) where
  one_smul P := by simp [← natCast_smul]
  mul_smul a b P := by simp [← natCast_smul, mul_smul]

instance : MulAction ℤ (Point k L) where
  one_smul P := by simp [← intCast_smul]
  mul_smul a b P := by simp [← intCast_smul, mul_smul]

instance : InvolutiveNeg (Point k L) where
  neg_neg P := by simp [← Point.neg_one_smul, smul_smul]

variable {P} in
theorem smul_mem [SMul A (M k)] (a : A) (h : K (P line)) : K ((a • P) E) := (toL_in h).point _ E

variable {P} in
theorem neg_mem (h : K (P line)) : K ((-P) E) := (toL_in h).point _ E

namespace Joint
section
variable [Finite σ] {P : σ → Point k L} (h : Joint P)
include h

theorem pi_apply (j) (b : Subbundle E) : pi P (fun p => E (p j)) = P j E := by rw [← h j, LPoint.point_apply _ b]
theorem lines : (pi P).lines = fun j => P j line := funext fun j => h.pi_apply j .line
theorem pi_eq_eval (E : (σ → M k) → Submodule k (ι → k)) : pi P E = (formula E).eval ⊤ fun j => P j line := by
  rw [LPoint.eq_eval, h.lines, LPoint.base_eq_top]; rfl

omit [K.HasScalars k] in
theorem pi_in (m : ∀ j, K (P j line)) : (pi P).In K := ⟨by simp, h.lines ▸ m⟩

protected theorem «exists» : ∃ (R : LPoint (σ → M k) L) (_ : R.Full), P = fun j => R.point (· j) := ⟨pi P, inferInstance, (funext h).symm⟩

theorem comp [Finite τ] (e : τ → σ) : Joint fun l => P (e l) := by obtain ⟨R, _, rfl⟩ := h.exists; exact R.joint_point (by fun_prop)

theorem pi_comp [Finite τ] (e : τ → σ) : pi (fun l => P (e l)) = (pi P).map fun p l => p (e l) := by
  rw [← (pi P).pi_point (φ := fun l p => p (e l)) (by fun_prop)]; simp only [h _]

end

theorem comb_single [Fintype σ] [DecidableEq σ] {P : σ → Point k L} (h : Joint P) (j a) : comb (Pi.single j a) P = a • P j := by
  rw [← h j, LPoint.smul_point _ _, comb]; congr; ext; simp

end Joint

section
variable [Fintype σ] (P : σ → Point k L) (a b : σ → GaussianInt)

theorem comb_apply (h : Subbundle E) : comb a P E = pi P fun p => E (M.row a p) := LPoint.point_apply _ h
theorem comb_add : comb (a + b) P = comb a P + comb b P := by unfold comb; rw [LPoint.add_point _]; congr; ext; simp
theorem comb_sub : comb (a - b) P = comb a P - comb b P := by unfold comb; rw [LPoint.sub_point _]; congr; ext; simp
theorem comb_neg : comb (-a) P = -comb a P := by unfold comb; rw [LPoint.neg_point _]; congr; ext; simp
theorem comb_smul (c : GaussianInt) : comb (c • a) P = c • comb a P := by unfold comb; rw [LPoint.smul_point _ _]; congr; ext; simp
theorem comb_nsmul (c : ℕ) : comb (c • a) P = c • comb a P := by rw [← natCast_smul, ← comb_smul, Nat.cast_smul_eq_nsmul]
@[simp] theorem comb_zero : comb 0 P = 0 := by simpa using comb_smul P 0 0

theorem pi_comb [Finite τ] (B : Matrix τ σ GaussianInt) : pi (fun l => comb (B l) P) = (pi P).map (M.rows B) := LPoint.pi_point _ (by fun_prop)
theorem joint_comb [Finite τ] (B : τ → σ → GaussianInt) : Joint fun l => comb (B l) P := LPoint.joint_point _ (by fun_prop)

theorem comb_comb [Fintype τ] (c) (B : Matrix τ σ GaussianInt) : comb c (fun l => comb (B l) P) = comb (B.vecMul c) P := by
  rw [comb, pi_comb, LPoint.point_map _ _]; simp only [M.row_rows]; rfl

end
end Point
end GaussianFoundations.Points
