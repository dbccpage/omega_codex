import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Bogomolov.LineBundleSplitting
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.LineSections
noncomputable section
namespace SteinbergRankThree.Isogeny.Sheaf.Bogomolov
open GaussianFoundations Lin.Sub Filter Matrix
open Code (eval rate slide square)
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] [Complete K] {ν ι : Type} [Fintype ν] [Fintype ι] {τ : Bool → ℍ} {f : Bool} {t w : ν → ℤ} {Z : Cls ν}
  {D : ℕ} {V : ι → Twist τ ν} {n : ℤ} {U A : Subsheaf K ν ι} {X : Finset (ℂ × Subsheaf K ν ι)}

variable (V U f t n) in
def count : ℝ := (exists_dim_sections V U f t n (differentiable_const 0)).choose

variable (V U f t n) in
theorem dim_eq_count : ∀ᶠ x in generic (Point ν), dim (sections V U f t x n 0) = count f t V n U :=
  (exists_dim_sections V U f t n (differentiable_const 0)).choose_spec

namespace Frame
variable (Φ : Frame f t D V n w) (l : Code.Form ν) (S : Subsheaf K ν Φ.κ)

def ev (x : Point ν) : Matrix ι Φ.κ ℂ := Φ.E x (eval f l ((times D).toFun x))

def up (A : Subsheaf K ν ι) : Subsheaf K ν ι :=
  pull _ (Affine.differentiable _) (times_onto Φ.ne_zero) (pull _ (Affine.differentiable _) (slide_onto (f := f) (Φ.odd l.1)) A)

def cond (A : Subsheaf K ν ι) : Subsheaf K ν Φ.κ := preimage (Φ.ev l) (Φ.up l A)

def cut (X : Finset (ℂ × Subsheaf K ν ι)) : Subsheaf K ν Φ.κ := X.inf fun p => Φ.cond (0, p.1) p.2

def space (x : Point ν) : FunctionSpace K ℂ ι := spanned (Φ.E x) (S.at x)

theorem entire : Entire (Φ.ev l) := (Φ.isMap l).entire

include Φ in
theorem generic_base {p : Point ν → Prop} (h : ∀ᶠ x in generic _, p x) : ∀ᶠ x in generic _, p ((times D).toFun x) :=
  (tendsto_generic (Affine.differentiable _) (times_onto Φ.ne_zero)).eventually h

include Φ in
theorem generic_point {p : Point ν → Prop} (h : ∀ᶠ x in generic _, p x) :
    ∀ᶠ x in generic _, p ((times D).toFun x + ray f t (eval f l ((times D).toFun x))) := by
  simpa only [Code.slide_apply] using Φ.generic_base ((tendsto_generic (Affine.differentiable _) (slide_onto (f := f) (Φ.odd l.1))).eventually h)

theorem takes_up {a} (h : Takes A a) : Takes (Φ.up l A) fun x => a ((times D).toFun x + ray f t (eval f l ((times D).toFun x))) := by
  simp only [← Code.slide_apply]; exact (h.pull _ _).pull _ _

theorem eq_zero {x} {v : Φ.κ → K.M} (h : ∀ y, matAct (Φ.E x y) v = 0) : v = 0 := by
  ext k
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun e => congrFun (Φ.injective x (e <| v ·) fun y => funext fun i => ?_) k
  simpa [mulVec, dotProduct] using congrArg e (congrFun (h y) i)

theorem isSpace (x) : IsSpace (Φ.space S x) := isSpace_spanned ..

theorem dim_space : ∀ᶠ x in generic _, dim (Φ.space S x) = rk S := (rk_at S).mono fun _ h => (dim_spanned fun _ _ => Φ.eq_zero).trans h

theorem mem_mapC_iff {x y u} : u ∈ mapC (Φ.E x y) (S.at x) ↔ ∃ φ ∈ Φ.space S x, φ y = u := by simp [space, mem_spanned]

theorem mem_space_cond (A : Subsheaf K ν ι) : ∀ᶠ x in generic _, ∀ φ, φ ∈ Φ.space (S ⊓ Φ.cond l A) x ↔
    φ ∈ Φ.space S x ∧ φ (eval f l ((times D).toFun x)) ∈ A.at ((times D).toFun x + ray f t (eval f l ((times D).toFun x))) := by
  filter_upwards [(takes_at S).inf ((Φ.takes_up l (takes_at A)).preimage (Φ.entire l))] with x h φ
  simp only [space, cond, h, mem_spanned, mem_inf, mem_comapC, ev]; aesop

theorem mem_space_cut (X : Finset (ℂ × Subsheaf K ν ι)) : ∀ᶠ x in generic _, ∀ φ, φ ∈ Φ.space (Φ.cut X) x ↔
    φ ∈ allSections K (τ f) (fun i => (V i).deg f t + n) (fun i => (V i).par f t ((times D).toFun x) + eval f (w, 0) ((times D).toFun x)) ∧
      ∀ p ∈ X, φ p.1 ∈ p.2.at ((times D).toFun x + ray f t p.1) := by
  classical
  induction X using Finset.induction with
  | empty =>
    filter_upwards [at_top (K := K) (ι := Φ.κ)] with x h φ
    simp only [space, cut, Finset.inf_empty, h, Finset.notMem_empty, false_imp_iff, implies_true, and_true]
    refine ⟨?_, fun m => Submodule.span_le.2 ?_ m⟩
    · rintro ⟨v, -, rfl⟩
      rw [show (fun y => matAct (Φ.E x y) v) = ∑ k, fun y i => Φ.E x y i k • v k by ext; simp]
      exact sum_mem fun k _ => Submodule.subset_span ⟨_, v k, fun i => Φ.mem x i k, rfl⟩
    · rintro _ ⟨g, v, m, rfl⟩
      obtain ⟨r, e⟩ := Φ.onto x m
      exact ⟨fun k => r k • v, mem_top, by ext; simp [← e, Finset.sum_smul, mul_smul]⟩
  | insert p X _ h =>
    filter_upwards [h, Φ.mem_space_cond (0, p.1) (Φ.cut X) p.2] with x h k φ
    rw [cut, Finset.inf_insert, inf_comm, ← cut, k, h, Finset.forall_mem_insert, Code.eval_const]; tauto

theorem dim_le (h : ∀ p ∈ X, U ≤ p.2) :
    ∀ᶠ x in generic _, dim (sections V U f t ((times D).toFun x) n (eval f (w, 0) ((times D).toFun x))) ≤ rk (Φ.cut X ⊓ Φ.cond l U) := by
  filter_upwards [Φ.dim_space (Φ.cut X ⊓ Φ.cond l U), Φ.mem_space_cond l (Φ.cut X) U, Φ.mem_space_cut X, Φ.generic_point l (sections_le_through V U),
    X.eventually_all.2 fun p m => Φ.generic_point (0, p.1) ((sections_le_through V U).and (le_iff_at.1 (h p m)))] with x a b c e g
  refine a ▸ isSpace_sections.dim_mono (Φ.isSpace ..) fun φ m => ?_
  simp only [Code.eval_const] at g
  exact (b φ).2 ⟨(c φ).2 ⟨lineSections.le_all m, fun p k => (g p k).2 ((g p k).1 _ _ _ _ _ _ rfl m)⟩, e _ _ _ _ _ _ rfl m⟩

theorem exists_rk_le (U : Subsheaf K ν ι) {ε : ℝ} (p : 0 < ε) : ∃ Y : Finset ℂ,
    ∀ᶠ x in generic _, rk (Φ.cut (Y ×ˢ {U})) ≤ dim (sections V U f t ((times D).toFun x) n (eval f (w, 0) ((times D).toFun x))) + ε := by
  classical
  obtain ⟨k, g⟩ := dim_through_le V U f t n p
  obtain ⟨y, g⟩ := (generic_curry ((tendsto_generic (φ := Prod.swap) (differentiable_snd.prodMk differentiable_fst) Prod.swap_surjective).eventually g)).exists
  refine ⟨Finset.univ.image y, ?_⟩
  filter_upwards [Φ.dim_space (Φ.cut (Finset.univ.image y ×ˢ {U})), Φ.mem_space_cut (Finset.univ.image y ×ˢ {U}), Φ.generic_base g,
    Φ.generic_base (sections_top (K := K) V)] with x a b c top
  refine a ▸ ((Φ.isSpace ..).dim_mono (isSpace_sections.inf_through _ _) fun φ m => ?_).trans (c _)
  simpa [top] using ⟨((b φ).1 m).1, fun j => ((b φ).1 m).2 (y j, U) (by simp)⟩

theorem algebraic_up (h : Algebraic V A) : Algebraic (fun i => (Code.twist f t n (w, 0) l (V i)).comp (times D)) (Φ.up l A) :=
  ((h.pull _ _ _).twist _).pull _ _ _

theorem against_down (h : Algebraic (fun i => (V i).comp (slide f t l)) A) (z : Z.Nonneg) :
    against Z (cls (fun i => (Code.twist f t n (w, 0) l (V i)).comp (times D)) (pull _ (Affine.differentiable _) (times_onto Φ.ne_zero) A)) =
      D ^ 2 * (against Z (cls (fun i => (V i).comp (slide f t l)) A) + rk A * (n * (real l.1 ⬝ᵥ Z f *ᵥ real l.1) + 2 * (real l.1 ⬝ᵥ Z f *ᵥ real w))) := by
  unfold Code.twist
  rw [(h.twist _).cls_pull, h.cls_twist]
  change against Z (back _ _) = _
  simp only [back_times, map_smul, map_add, Twist.cls_sub, Twist.cls_add, Twist.cls_zsmul, map_sub, map_zsmul, against_square, Prod.fst_add, real_add,
    mulVec_add, dotProduct_add, add_dotProduct, swap (symm z f) (real w) (real l.1)]
  simp [-mul_eq_mul_left_iff]; ring

theorem against_up (h : Algebraic V A) (z : Z.Nonneg) (b : ℂ) :
    against Z (cls (fun i => (Code.twist f t n (w, 0) (0, b) (V i)).comp (times D)) (Φ.up (0, b) A)) = D ^ 2 * against Z (cls V A) := by
  rw [up, Φ.against_down _ (h.pull _ _ _) z, h.cls_pull]
  erw [against_slide z (isSymm_cls f)]; simp [dotProduct, real]

theorem algebraic_cond (h : Algebraic V A) : Algebraic Φ.W (Φ.cond l A) := (Φ.algebraic_up l h).preimage (Φ.isMap l)

theorem algebraic_cut (h : ∀ p ∈ X, Algebraic V p.2) : Algebraic Φ.W (Φ.cut X) :=
  Finset.inf_induction algebraic_top (fun _ a _ b => a.inf b) fun p m => Φ.algebraic_cond _ (h p m)

theorem exists_down (h : ∀ p ∈ X, Algebraic V p.2) : ∃ I, Algebraic (fun i => (V i).comp (slide f t l)) I ∧
    pull _ (Affine.differentiable _) (times_onto Φ.ne_zero) I = image (Φ.ev l) (Φ.cut X) := by
  classical
  let y (j : Option X) : Code.Form ν := j.elim l fun p => (0, p.1.1)
  obtain ⟨C, c, hc⟩ := exists_code (K := K) V f t Φ.pos (w, 0) y
  let π (j : Option X) : Matrix ι (Option X × ι) ℂ := fun i q => if q = (j, i) then 1 else 0
  have act (j) (v : _ → K.M) : matAct (π j) v = fun i => v (j, i) := by ext; rw [matAct_apply]; simp [π]
  have m (j) : IsMap (fun q : Option X × ι => Code.twist f t n (w, 0) (y q.1) (V q.2)) (fun i => Code.twist f t n (w, 0) (y j) (V i)) fun _ => π j := by
    intro i q
    obtain rfl | ne := eq_or_ne q (j, i)
    · simpa using Twist.Has.const _
    · simpa [π, ne] using Twist.Has.zero
  let B := inter fun p : X => preimage (fun _ => π (some p)) (pull _ (Affine.differentiable _) (slide_onto (f := f) (l := (0, p.1.1)) (Φ.odd _)) p.1.2)
  have hB : Algebraic (fun q : Option X × ι => Code.twist f t n (w, 0) (y q.1) (V q.2)) B := by
    convert Finset.inf_induction (s := .univ) algebraic_top (fun _ a _ b => Algebraic.inf a b) fun (p : X) _ =>
      (((h p p.2).pull _ (Affine.differentiable _) (slide_onto (f := f) (l := (0, p.1.1)) (Φ.odd _))).twist _).preimage (m (some p))
    exact eq_of_forall_le_iff fun _ => by simp [B]
  refine ⟨image (fun _ => π none) (C ⊓ B), ?_, ?_⟩
  · have a : Algebraic (fun i => Code.twist f t n (w, 0) l (V i)) (image (fun _ => π none) (C ⊓ B)) := (c.inf hB).image (m none)
    convert a.twist (-((n - 1) • square τ f l + square τ f (l + (w, 0)) - square τ f (w, 0))) using 2
    exact (add_neg_cancel_right ..).symm
  · have k := Takes.inter fun p : X =>
      ((takes_at p.1.2).pull (Affine.differentiable _) (slide_onto (f := f) (l := (0, p.1.1)) (Φ.odd _))).preimage (m (some p)).entire
    refine (((Takes.inf (U := C) hc k).image (m none).entire).pull (Affine.differentiable _) (times_onto Φ.ne_zero)).ext
      ((takes_at (Φ.cut X)).image (Φ.entire l)) ?_
    filter_upwards [Φ.mem_space_cut X, Φ.generic_base (sections_top (K := K) V)] with x k top
    ext u
    rw [ev, mem_mapC_iff]
    simp only [k, Code.slide_apply, Code.eval_const, mem_mapC, mem_inf, isSpace_sections.mem_values, mem_inter, mem_comapC, act, y]
    rw [top]
    refine ⟨?_, fun ⟨φ, a, e⟩ => ⟨_, ⟨⟨φ, a.1, rfl⟩, fun p => by simpa [Code.eval_const] using a.2 p p.2⟩, e⟩⟩
    rintro ⟨_, ⟨⟨φ, a, rfl⟩, b⟩, rfl⟩; exact ⟨φ, ⟨a, fun p m => by simpa [Code.eval_const] using b ⟨p, m⟩⟩, rfl⟩

theorem exists_up (h : ∀ p ∈ X, Algebraic V p.2) (b : ℂ) : ∃ I, Algebraic V I ∧ Φ.up (0, b) I = image (Φ.ev (0, b)) (Φ.cut X) := by
  obtain ⟨I, a, e⟩ := Φ.exists_down (0, b) h
  have s := slide_onto (f := f) (l := (0, -b)) (Φ.odd _)
  refine ⟨pull _ (Affine.differentiable _) s I, ?_, e ▸ (Φ.takes_up _ ((takes_at I).pull _ _)).eq ((takes_at I).pull _ _) fun x => ?_⟩
  · simpa only [Algebraic, DegreeGe, sections, Twist.deg_comp, Twist.par_comp, Code.slide_mulVec, Code.rate_const, zero_smul, add_zero,
      Code.slide_apply, Code.eval_const, ray_neg, neg_add_cancel_right] using a.pull _ (Affine.differentiable _) s
  · simp [Code.eval_const, ray_neg]
