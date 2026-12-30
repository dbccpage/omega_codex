import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Codes
noncomputable section
namespace SteinbergRankThree.Isogeny.Sheaf.Code
open GaussianFoundations Lin.Sub Filter Matrix
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] {ν ν' ι α : Type} [Fintype ν] [Fintype ν'] [Fintype ι] [Fintype α] {τ : Bool → ℍ}
  {V : ι → Twist τ ν} {U : Subsheaf K ν ι}

variable (V U) in
def Pulls (φ : Affine ν' ν) : Prop :=
  ∃ U' : Subsheaf K ν' ι, Algebraic (fun i => (V i).comp φ) U' ∧ ∀ᶠ x in generic (Point ν'), U'.at x = U.at (φ x)

@[fun_prop] theorem ray_differentiable (f) (s : ν → ℤ) : Differentiable ℂ (ray f s) := differentiable_pi.2 fun e => by
  obtain rfl | n := eq_or_ne e f <;> simp [ray, *]; fun_prop

theorem eventually_pulls (h : Algebraic V U) (φ : ℂ → Affine ν' ν) (d : Differentiable ℂ fun z : ℂ × Point ν' => φ z.1 z.2)
    (s : (fun z : ℂ × Point ν' => φ z.1 z.2).Surjective) : ∀ᶠ a in generic ℂ, Pulls V U (φ a) := by
  choose δ hδ using h
  filter_upwards [Tame.curry (Tame.comp (tame_at U) d s), generic_curry ((tendsto_generic d s).eventually ((rk_at U).and
    (eventually_all.2 fun f => eventually_countable_forall.2 (hδ f))))] with a t h
  have r : rk (germ fun x => U.at (φ a x)) = rk U := by
    obtain ⟨x, h₁, h₂, h₃⟩ := (h.and ((at_germ t).and (rk_at (germ fun x => U.at (φ a x))))).exists
    rw [← h₃, h₂, h₁.1]
  refine ⟨_, fun f s => ⟨δ f ((φ a).R f *ᵥ s), ?_⟩, at_germ t⟩
  filter_upwards [h, generic_along (ray_differentiable f s) (at_germ t)] with x h e n c
  have k y : φ a (x + ray f s y) = φ a x + ray f ((φ a).R f *ᵥ s) y := by
    ext e i
    obtain rfl | n := eq_or_ne e f
    · simp [Affine.toFun, ray, mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]; ring
    · simp [Affine.toFun, ray, n]
  rw [r]
  refine (h.2 f _ n c).trans_eq (congrArg dim ?_)
  simp only [sections, lineSections, Code.deg_comp, Code.par_comp]
  exact congrArg sSup (Set.ext fun B => and_congr_right' (and_congr_right' (eventually_congr (e.mono fun y e => by rw [e, k]))))

theorem slide_onto (f) (s w : ν → ℤ) (b : ℂ) : (fun z : ℂ × Point ν => z.2 + ray f s (eval f (w, z.1) z.2 + b)).Surjective :=
  fun x => ⟨(-b - eval f (w, 0) x, x), by simp [eval, ray]; rfl⟩

theorem eventually_slide {p : Point ν → Prop} (h : ∀ᶠ x in generic (Point ν), p x) (f s w b) :
    ∀ᶠ a in generic ℂ, ∀ᶠ x in generic (Point ν), p (x + ray f s (eval f (w, a) x + b)) :=
  generic_curry ((tendsto_generic (by simp only [eval]; fun_prop) (slide_onto f s w b)).eventually h)

theorem pulls_slide (h : Algebraic V U) (f s w) : ∀ᶠ a in generic ℂ, Pulls V U (slide f s (w, a)) :=
  eventually_pulls h _ (by simp only [slide_apply, eval]; fun_prop) (by simpa using slide_onto f s w 0)

theorem exists_value [Complete K] {f s n} (p : ∀ i, 0 < (V i).deg f s + n) (c : Form ν) (y : α → Form ν) (U : α → Subsheaf K ν ι)
    (h : ∀ j, Pulls V (U j) (slide f s (y j))) : ∃ S : Subsheaf K ν ι, Algebraic V S ∧ ∀ᶠ x in generic (Point ν), S.at x =
      value (sections V (⊤ : Subsheaf K ν ι) f s x n (eval f c x) ⊓ ⨅ j, through (eval f (y j) x) ((U j).at (x + ray f s (eval f (y j) x)))) 0 := by
  classical
  choose X a e using h
  let y' (j : Option α) := j.elim (0, 0) y
  let X' (j : Option α) := j.elim ⊤ X
  obtain ⟨C, hC, eC⟩ := exists_code (K := K) V f s p c y'
  have b := hC.inf (Algebraic.pi (V := fun j i => twist f s n c (y' j) (V i)) (U := X') fun j => by
    cases j; exacts [algebraic_top, (a _).twist _])
  let A : Matrix ι (Option α × ι) ℂ := .of fun i q => if q = (none, i) then 1 else 0
  have m : IsMap (fun q : Option α × ι => twist f s n c (y' q.1) (V q.2)) V fun _ => A := fun i q => by
    obtain rfl | ne := eq_or_ne q (none, i)
    · simpa only [A, of_apply, ite_true, y', Option.elim_none] using has_one (n := n) f s c (V i)
    · simp [A, ne, Twist.Has, Automorphic]
  have k (F : Finset (Option α)) : ∀ᶠ x in generic (Point ν), Lin.Sub.at (F.inf fun j => (X' j).comap (.pull (j, ·))) x =
      F.inf fun j => ((X' j).at x).comap (.pull (j, ·)) := by
    induction F using Finset.cons_induction with
    | empty => exact at_top
    | cons j F _ ih =>
      simp only [Finset.inf_cons]
      filter_upwards [ih, at_inf ((X' j).comap (.pull (j, ·))) (F.inf fun j => (X' j).comap (.pull (j, ·))), at_comap (X' j) (.pull (j, ·))] with x a b c
      rw [b, a, c]
  refine ⟨_, b.image m, ?_⟩
  filter_upwards [at_image (C ⊓ Lin.Sub.pi X') fun i q => (m i q).1, at_inf C (Lin.Sub.pi X'), eC, k .univ, eventually_all.2 e,
    at_top (K := K) (ι := ι)] with x h₁ h₂ h₃ h₄ h₅ h₆
  replace h₄ : (Lin.Sub.pi X').at x = Lin.Sub.pi fun j => (X' j).at x := by unfold Lin.Sub.pi inter; convert h₄
  have k (v : Option α × ι → K.M) : matAct A v = fun i => v (none, i) := by ext; simp [A]
  ext w
  rw [h₁, h₂, h₃, h₄, (isSpace_sections.inf_through ..).mem_value]
  simp [isSpace_sections.mem_values, Option.forall, X', h₅, h₆, k, y', eval_const, and_assoc, -Prod.mk_zero_zero]
