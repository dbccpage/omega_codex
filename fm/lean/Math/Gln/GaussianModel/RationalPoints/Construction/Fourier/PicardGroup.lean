import Gln.GaussianModel.RationalPoints.Construction.Fourier.LineBundle
import Gln.GaussianModel.RationalPoints.Construction.Family.LinearSystem.Basic
import Gln.GaussianModel.RationalPoints.Elliptic.GroupLaw.Defs
import Gln.GaussianModel.RationalPoints.Elliptic.LineBundles.HermitianMatrices

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Variety LineBundle Herm
variable {k : Type} [Field k] {ι κ μ σ τ X Y Z : Type} {β : Type*} [Variety k X] [Variety k Y] [Variety k Z] {c f : X → k} {ξ η : LineBundle X}

theorem LineBundle.inv_mem (h : c ∈ ξ.sec) (n : ∀ p, c p ≠ 0) : (fun p => (c p)⁻¹) ∈ ξ⁻¹.sec := fun p => (h p).inv (n p)

theorem LineBundle.sec_mul_eq (h : c ∈ η.sec) (n : ∀ p, c p ≠ 0) (ξ) : (η * ξ).sec = scaled c ξ.sec :=
  le_antisymm (fun f m => mem_scaled.2 ⟨_, mem_cast (mul_mem (inv_mem h n) m) (inv_mul_cancel_left ..), funext fun p => mul_inv_cancel_left₀ (n p) _⟩)
    (Submodule.map_le_iff_le_comap.2 fun _ => mul_mem h)

variable (X) in
def LineBundle.trivial : Subgroup (LineBundle X) where
  carrier := {ξ | ∃ c ∈ ξ.sec, ∀ p, c p ≠ 0}
  one_mem' := ⟨_, const_mem 1, by simp⟩
  mul_mem' := fun ⟨_, a, n⟩ ⟨_, b, m⟩ => ⟨_, mul_mem a b, fun p => mul_ne_zero (n p) (m p)⟩
  inv_mem' := fun ⟨_, a, n⟩ => ⟨_, inv_mem a n, by simpa⟩

variable (X) in
def Pic : Type := Additive (LineBundle X ⧸ LineBundle.trivial X)

instance : AddCommGroup (Pic X) := inferInstanceAs (AddCommGroup (Additive _))

namespace LineBundle

def cls (ξ : LineBundle X) : Pic X := Additive.ofMul (QuotientGroup.mk ξ)

@[simp] theorem cls_one : (1 : LineBundle X).cls = 0 := rfl
@[simp] theorem cls_mul : (ξ * η).cls = ξ.cls + η.cls := rfl
@[simp] theorem cls_inv : ξ⁻¹.cls = -ξ.cls := rfl
@[simp] theorem cls_div : (ξ / η).cls = ξ.cls - η.cls := rfl
@[simp] theorem cls_pow (n : ℕ) : (ξ ^ n).cls = n • ξ.cls := rfl
@[simp] theorem cls_zpow (n : ℤ) : (ξ ^ n).cls = n • ξ.cls := rfl
@[simp] theorem cls_prod (s : Finset β) (ξ : β → LineBundle X) : (∏ b ∈ s, ξ b).cls = ∑ b ∈ s, (ξ b).cls := by induction s using Finset.cons_induction <;> simp [*]
theorem cls_surjective : (cls (X := X)).Surjective := QuotientGroup.mk_surjective
theorem cls_eq_zero : ξ.cls = 0 ↔ ∃ c ∈ ξ.sec, ∀ p, c p ≠ 0 := QuotientGroup.eq_one_iff (N := trivial X) ξ
theorem cls_eq_iff : ξ.cls = η.cls ↔ ∃ c ∈ (ξ / η).sec, ∀ p, c p ≠ 0 := by rw [← cls_eq_zero, cls_div, sub_eq_zero]

theorem exists_scaled (h : ξ.cls = η.cls) : ∃ c : X → k, (∀ p, c p ≠ 0) ∧ ξ.sec = scaled c η.sec :=
  let ⟨c, a, n⟩ := cls_eq_iff.1 h; ⟨c, n, by simpa using sec_mul_eq a n η⟩

theorem Generated.of_cls (h : η.Generated) (e : ξ.cls = η.cls) : ξ.Generated :=
  let ⟨c, a, n⟩ := cls_eq_iff.1 e; by simpa using Generated.mul (fun p => ⟨c, a, n p⟩) h

end LineBundle

def Pic.out (x : Pic X) : LineBundle X := (cls_surjective x).choose

@[simp] theorem Pic.cls_out (x : Pic X) : x.out.cls = x := (cls_surjective x).choose_spec

variable [Ground k] [Finite ι] [Finite κ] [Finite μ] [Fintype σ] [Fintype τ] {u : X → ι → k} {v : X → κ → k}

def Pic.pull (φ : Y → X) (m : Morphism φ := by fun_prop) : Pic X →+ Pic Y :=
  (QuotientGroup.map (LineBundle.trivial X) (LineBundle.trivial Y) (LineBundle.pull φ m) fun _ ⟨_, a, n⟩ => ⟨_, comp_mem a φ, fun _ => n _⟩).toAdditive

namespace LineBundle

@[simp] theorem cls_pull {φ : Y → X} (m : Morphism φ) : (pull φ m ξ).cls = Pic.pull φ m ξ.cls := rfl

theorem act_mem (h : ∀ i, (u · i) ∈ ξ.sec) (A : Matrix σ ι k) (a) : (fun p => act A (u p) a) ∈ ξ.sec :=
  have := Fintype.ofFinite ι
  mem_cast (ξ.sec.sum_mem (t := .univ) fun i _ => ξ.sec.smul_mem (A a i) (h i)) rfl (by simp [act, finsum_eq_sum_of_fintype])

theorem cls_eq_of_span {u v : X → ι → k} (h : ∀ i, (u · i) ∈ ξ.sec) (h' : ∀ i, (v · i) ∈ η.sec) (e : ∀ p, u p ≠ 0 ∧ k ∙ u p = k ∙ v p) : ξ.cls = η.cls := by
  choose c s using fun p => Submodule.span_singleton_eq_span_singleton.1 (e p).2
  refine (cls_eq_iff.2 ⟨fun p => (c p : k), fun p => ?_, by simp⟩).symm
  obtain ⟨i, n⟩ := Function.ne_iff.1 (e p).1
  exact .of_mul (mem_cast (h' i) (by simp) (fun q => (congrFun (s q) i).symm) p) (h i p) n

def ofMap (φ : X → M k) : LineBundle X := of fun p => pen (φ p)

variable {φ ψ χ : X → M k}

theorem isFrame_pencil (m : Morphism φ) : IsFrame fun p => pen (φ p) := ⟨by simp, m.pull .pencil⟩
theorem pencil_comp_mem (φ : X → M k) (a) (m : Morphism φ := by fun_prop) : (fun p => pen (φ p) a) ∈ (ofMap φ).sec := (isFrame_pencil m).mem a
theorem generated_ofMap (m : Morphism φ) : (ofMap φ).Generated := (isFrame_pencil m).generated
theorem pull_ofMap {ψ : Y → X} (m : Morphism ψ) (h : Morphism φ) : pull ψ m (ofMap φ) = ofMap fun p => φ (ψ p) := pull_of (isFrame_pencil h) m

variable (X) in
def diagonal (d : Idx X →₀ ℕ) : LineBundle X := d.prod fun j n => ofMap (proj · j) ^ n

@[simp] theorem diagonal_zero : diagonal X 0 = 1 := rfl
@[simp] theorem diagonal_single (j n) : diagonal X (.single j n) = ofMap (proj · j) ^ n := by simp [diagonal]
theorem diagonal_add (d e) : diagonal X (d + e) = diagonal X d * diagonal X e := Finsupp.prod_add_index' (by simp) (by simp [pow_add])

theorem _root_.GaussianFoundations.Points.IsForm.mem_sec {d} (h : IsForm d f) : f ∈ (diagonal X d).sec := by
  induction h with
  | const c => exact const_mem c
  | zero => exact zero_mem _
  | pen j a => simpa using pencil_comp_mem _ a (.proj j)
  | add _ _ a b => exact add_mem a b
  | mul _ _ a b => rw [diagonal_add]; exact mul_mem a b
  | y j =>
    intro p
    obtain ⟨a, e⟩ := exists_pencil_eq_one (proj p j)
    have s := pow_mem (pencil_comp_mem _ a (.proj j)) 2 p
    have n : pen (proj p j) a ^ 2 ≠ 0 := by simp [e]
    rw [diagonal_single]
    exact (s.smul (div_mem_stalk (.y j) (((IsForm.pen j a).pow 2).cast (by simp)) n)).congr ((s.near n).mono fun q z => div_mul_cancel₀ _ z)

theorem generated_diagonal (d) : (diagonal X d).Generated := fun p => let ⟨f, h, e⟩ := IsForm.exists_eq_one d p; ⟨f, h.mem_sec, by simp [e]⟩

theorem chart_mem {φ : X → σ → M k} (m : ∀ l, Morphism (φ · l)) (c) : (fun p => chart c (φ p)) ∈ (∏ l, ofMap (φ · l)).sec :=
  mem_cast (prod_mem fun l _ => pencil_comp_mem _ (c l) (m l)) rfl fun p => (chart_eq c (φ p)).symm

theorem ofMap_cube (a : Morphism φ) (b : Morphism ψ) (c : Morphism χ) :
    (ofMap fun p => φ p + ψ p).cls + (ofMap fun p => φ p + χ p).cls + (ofMap fun p => ψ p + χ p).cls =
      (ofMap φ).cls + (ofMap ψ).cls + (ofMap χ).cls + (ofMap fun p => φ p + ψ p + χ p).cls := by
  obtain ⟨f, g, e⟩ := cube k
  simpa [Fin.sum_univ_succ, add_assoc] using cls_eq_of_span (act_mem (chart_mem (by intro l; fin_cases l <;> simp <;> fun_prop)) f)
    (act_mem (chart_mem (by intro l; fin_cases l <;> simp <;> fun_prop)) g) fun p => e (φ p) (ψ p) (χ p)

theorem ofMap_turn (m : Morphism φ) : (ofMap fun p => M.turn (φ p)).cls = (ofMap φ).cls :=
  cls_eq_of_span (v := fun p => ![pen (φ p) 0, -pen (φ p) 1]) (pencil_comp_mem _ ·) (Fin.forall_fin_two.2 ⟨pencil_comp_mem φ 0, neg_mem (pencil_comp_mem φ 1)⟩) fun p => ⟨pencil_ne_zero _, M.pencil_turn (φ p)⟩

theorem ofMap_add_turn (m : Morphism φ) : (ofMap fun p => φ p + M.turn (φ p)).cls = (ofMap φ).cls + (ofMap φ).cls := by
  have i := Ground.i_sq (k := k)
  have two := Ground.two_ne (k := k)
  let u (p : M k) : Fin 2 → k := ![2 * Ground.i * (pen p 0 * pen p 1), pen p 1 * pen p 1 - pen p 0 * pen p 0]
  have e (p : M k) : ∃ c : k, c ≠ 0 ∧ u p = c • pen (p + M.turn p) := by
    cases p using M.cases with | zero => exact ⟨1, by simp [u]⟩ | mk x y h => ?_
    obtain rfl | n := eq_or_ne x 0
    · obtain rfl : y = 0 := by simpa using h
      rw [show M.turn (M.mk 0 0 h) = -M.mk 0 0 h by simp, add_neg_cancel]
      exact ⟨-1, by simp [u]⟩
    obtain ⟨l, e⟩ : ∃ l, 2 * x * l = (1 - Ground.i) * y := ⟨_, mul_div_cancel₀ _ (mul_ne_zero two n)⟩
    rw [M.turn_mk, M.mk_add_mk _ _ l (by grind) (mul_left_cancel₀ (mul_ne_zero two n) (by grind))]
    refine ⟨2 * Ground.i * x, by grind, ?_⟩
    suffices x * x - 1 = 2 * Ground.i * x * l ^ 2 by simpa [u]
    exact mul_left_cancel₀ (mul_ne_zero two n) (by grind)
  have f (a b) := mul_mem (pencil_comp_mem φ a) (pencil_comp_mem φ b)
  exact cls_eq_of_span (η := ofMap φ * ofMap φ) (v := fun p => u (φ p)) (pencil_comp_mem _ ·) (Fin.forall_fin_two.2 ⟨Submodule.smul_mem _ (2 * Ground.i) (f 0 1), sub_mem (f 1 1) (f 0 0)⟩)
    fun p => let ⟨c, n, e⟩ := e (φ p); ⟨pencil_ne_zero _, by rw [e, Submodule.span_singleton_smul_eq n.isUnit]⟩

end LineBundle

namespace Pic
variable {φ : Y → X} {x : Pic X}

@[simp] theorem pull_id : pull (fun p : X => p) .id x = x := by rw [← x.cls_out, ← cls_pull, LineBundle.pull_id]

@[simp] theorem pull_pull {ψ : Z → Y} (m : Morphism φ) (m' : Morphism ψ) : pull ψ m' (pull φ m x) = pull (fun p => φ (ψ p)) (m.comp m') x := by
  rw [← x.cls_out]; simp only [← cls_pull, LineBundle.pull_pull]

theorem pull_congr {ψ : Y → X} (m : Morphism φ) (m' : Morphism ψ) (e : ∀ p, φ p = ψ p) : pull φ m x = pull ψ m' x := by simp only [funext e]

@[simp] theorem pull_const (q : X) : pull (fun _ : Y => q) (.const q) x = 0 := by
  obtain ⟨c, a, n⟩ := x.out.exists_at q
  rw [← x.cls_out, ← cls_pull]; exact cls_eq_zero.2 ⟨fun _ => c q, fun _ => a.pull (φ := fun _ => q) _, fun _ => n q⟩

variable (k σ) in
theorem exists_L : ∃ f : Herm σ →+ Pic (σ → M k), ∀ a, f (square a) = (ofMap (M.row a)).cls := by
  have e (a b : σ → GaussianInt) : M.row (k := k) (a + b) = fun p => M.row a p + M.row b p := by ext; simp
  have i (a : σ → GaussianInt) : M.row (k := k) ((⟨0, 1⟩ : GaussianInt) • a) = fun p => M.turn (M.row a p) := by ext; simp [M.i_smul]
  refine exists_lift _ (fun a b c => ?_) (fun a => ?_) fun a => ?_ <;> simp only [e, i]
  exacts [ofMap_cube (.row a) (.row b) (.row c), ofMap_turn (.row a), ofMap_add_turn (.row a)]

variable (k) in
def L : Herm σ →+ Pic (σ → M k) := (exists_L k σ).choose

theorem L_square (a : σ → GaussianInt) : L k (square a) = (ofMap (M.row a)).cls := (exists_L k σ).choose_spec a

theorem pull_square {φ : X → σ → M k} (m : Morphism φ) (a) : pull φ m (L k (square a)) = (ofMap fun p => M.row a (φ p)).cls := by
  rw [L_square, ← cls_pull, pull_ofMap m (.row a)]

theorem pull_L {φ : (σ → M k) → τ → M k} (m : Morphism φ) (A : τ → σ → GaussianInt) (e : ∀ p b, φ p b = M.row (A b) p) (N) :
    pull φ m (L k N) = L k (Herm.pull A N) :=
  DFunLike.congr_fun (hom_ext (f := (pull φ m).comp (L k)) (g := (L k).comp (Herm.pull A)) fun a => by
    simp only [AddMonoidHom.comp_apply, pull_square, pull_sq]; rw [L_square]; congr 2; ext p
    simp only [M.sum_row, M.smul_row, ← e]; rfl) N

theorem generated_L {N : Herm σ} (h : Effective N) : (L k N).out.Generated := by
  induction h with
  | zero => exact Generated.one.of_cls (by simp)
  | add_sq a _ i => exact (i.mul (generated_ofMap (.row a))).of_cls (by simp [L_square])

end Pic
end GaussianFoundations.Points.Construction
