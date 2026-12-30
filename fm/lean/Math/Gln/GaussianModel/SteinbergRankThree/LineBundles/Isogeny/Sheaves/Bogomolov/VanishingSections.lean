import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Bogomolov.FiniteConditions
namespace SteinbergRankThree.Isogeny.Sheaf.Bogomolov
open GaussianFoundations Lin.Sub Filter Matrix
open Code (eval rate slide square)
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] [Complete K] {ν ι κ α : Type} [Fintype ν] [Fintype ι] [Fintype κ] [Fintype α] {τ : Bool → ℍ} {f : Bool}
  {t v w : ν → ℤ} {D : ℕ} {V : ι → Twist τ ν} {n : ℤ} {X : Finset (ℂ × Subsheaf K ν ι)}

private theorem exists_values {W : κ → Twist τ ν} {B : α → ι → Twist τ ν} {E : Point ν → ℂ → Matrix ι κ ℂ} {a : α → ℂ} {S : Subsheaf K ν κ}
    (h : Algebraic W S) (ap : Apart (τ f) a) (m : ∀ j, IsMap W (B j) (E · (a j)))
    (mem : ∀ x i, ∃ d < (Fintype.card α : ℤ), ∃ c, ∀ k, (E x · i k) ∈ Sec (τ f) d c) (inj : ∀ x r, (∀ y, E x y *ᵥ r = 0) → r = 0) :
    ∃ C, cls B.uncurry C = cls W S ∧ rk C = rk S ∧ Takes C fun x => values (spanned (E x) (S.at x)) a := by
  let A x : Matrix (α × ι) κ ℂ := fun q => E x (a q.1) q.2
  have m : IsMap W B.uncurry A := fun q => m q.1 q.2
  have i (x r) (z : A x *ᵥ r = 0) : r = 0 := inj x r fun y => funext fun i => by
    obtain ⟨d, l, c, mem⟩ := mem x i
    simpa [mulVec, dotProduct, mul_comm] using congrFun (Sec.eq_zero_of_lt_card (sum_mem (t := .univ) fun k _ => Submodule.smul_mem _ (r k) (mem k)) ap l
      fun j => by simpa [A, mulVec, dotProduct, mul_comm] using congrFun z (j, i)) y
  have k := (takes_at S).image m.entire
  refine ⟨_, h.cls_image m fun x => (injective_iff_map_eq_zero (A x).mulVecLin).2 (i x), ?_, k.mono fun x e => e.trans ?_⟩
  · obtain ⟨x, p, q⟩ := (k.rk.and (rk_at S)).exists
    refine p ▸ q ▸ rk_mapC_eq fun u _ z => funext fun k => ?_
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun e => congrFun (i x (e <| u ·) (funext fun q => ?_)) k
    simpa [mulVec, dotProduct] using congrArg e (congrFun z q)
  · ext u
    simp only [mem_mapC, (isSpace_spanned _ _).mem_values, mem_spanned, exists_exists_and_eq_and]; rfl

private theorem has_congr {T T' : Twist τ ν} {g} (h : T.Has g) (d : ∀ e s, T'.deg e s = T.deg e s) (p : ∀ e s x, T'.par e s x = T.par e s x) : T'.Has g := by
  simpa only [Twist.Has, d, p] using h

theorem Frame.kernel (Φ : Frame f t D V n w) (Ψ : Frame f t D V (n + 1) (w + v)) (nz : v ≠ 0) (h : ∀ p ∈ X, Algebraic V p.2) (Z : Cls ν) :
    rk (Ψ.cut X ⊓ Ψ.cond (-v, 0) ⊥) = rk (Φ.cut X) ∧ against Z (cls Ψ.W (Ψ.cut X ⊓ Ψ.cond (-v, 0) ⊥)) =
      against Z (cls Φ.W (Φ.cut X)) - D ^ 2 * (rk (Φ.cut X) * (real v ⬝ᵥ Z f *ᵥ real v)) := by
  classical
  obtain ⟨m, hm⟩ := (eventually_all.2 fun i => tendsto_natCast_atTop_atTop.eventually_gt_atTop ((V i).deg f t + (n + 1))).exists
  obtain ⟨a, ap, -⟩ := exists_apart (τ f) (Fin m) Set.countable_empty
  let g x y := Isogeny.sigma (τ f) (y + eval f (v, 0) ((times D).toFun x))
  have add : ((w + v, 0) : Code.Form ν) = (w, 0) + (v, 0) := by simp
  have neg (x) : eval f (-v, 0) x = -eval f (v, 0) x := by simp [eval]
  obtain ⟨z, hz⟩ := exists_notMem_of_countable (countable_periods (τ f))
  obtain ⟨C, c, r, k⟩ := exists_values (E := Ψ.E) ((Ψ.algebraic_cut h).inf (Ψ.algebraic_cond (-v, 0) algebraic_bot)) ap
    (B := fun j i => (Code.twist f t (n + 1) (w + v, 0) (0, a j) (V i)).comp (times D))
    (fun j => by simpa only [Code.eval_const] using Ψ.isMap (0, a j)) (fun x i => ⟨_, by simpa using hm i, _, Ψ.mem x i⟩) Ψ.injective
  obtain ⟨C', c', r', k'⟩ := exists_values (E := fun x y => g x y • Φ.E x y) ((Φ.algebraic_cut h).twist (-(square τ f (v, 0)).comp (times D))) ap
    (B := fun j i => (Code.twist f t (n + 1) (w + v, 0) (0, a j) (V i)).comp (times D))
    (fun j i k => by
      have s : (square τ f ((v, 0) + (0, a j))).Has fun x => Isogeny.sigma (τ f) (a j + eval f (v, 0) x) := by
        simpa [eval, add_comm, square, Twist.linear] using Twist.Has.sigma τ f v (a j)
      have := (s.comp (times D)).mul (Φ.isMap (0, a j) i k)
      simp only [Code.eval_const] at this
      refine has_congr this (fun e s => ?_) fun e s x => ?_ <;>
        simp [-Prod.mk_add_mk, add, Code.twist, Code.deg_square, Code.par_square, Code.rate_add, Code.eval_add] <;> ring)
    (fun x i => ⟨_, by have := hm i; rw [Fintype.card_fin]; omega, _, fun k => Sec.mul (sigma_add_mem ..) (Φ.mem x i k)⟩)
    fun x r e => Φ.injective x r fun y => funext fun i => congrFun (entire_cancel (f := g x) (g := fun y => (Φ.E x y *ᵥ r) i) (g' := 0)
      (sigma_add_mem ..).1 (fun e => sigma_ne_zero hz (by simpa [g] using congrFun e (z - eval f (v, 0) ((times D).toFun x))))
      (continuous_finsetSum _ fun k _ => (Φ.mem x i k).1.continuous.mul_const _) continuous_const
      fun y n => by simpa [smul_mulVec, n] using congrFun (e y) i) y
  suffices C = C' by
    subst this
    rw [← c, c', ← r, r', (Φ.algebraic_cut h).cls_twist]
    simp only [map_add, map_smul, Twist.cls_neg, map_neg, cls_comp, back_times, against_square, smul_eq_mul, true_and]; ring
  have ne (b : ℂ) : ∀ᶠ x in generic _, g x b ≠ 0 := Φ.generic_base (p := fun x => Isogeny.sigma (τ f) (b + eval f (v, 0) x) ≠ 0) <|
    generic_ne_zero (by fun_prop) fun e => sigma_ne_zero hz <| by
      obtain ⟨i, n : v i ≠ 0⟩ := Function.ne_iff.1 nz
      simpa [eval, Pi.single_apply, mul_div_cancel₀, n] using congrFun e fun _ => Pi.single i ((z - b) / v i)
  refine k.ext k' ?_
  filter_upwards [Ψ.mem_space_cond (-v, 0) (Ψ.cut X) ⊥, Ψ.mem_space_cut X, Φ.mem_space_cut X, Φ.generic_point (-v, 0) (at_bot (K := K) (ι := ι)),
    X.eventually_all.2 fun p _ => ne p.1] with x h₁ h₂ h₃ bot ne
  congr 1; ext φ
  refine (h₁ φ).trans <| .trans (b := ∃ ψ ∈ Φ.space (Φ.cut X) x, (fun y => g x y • ψ y) = φ) ?_ (by simp [space, mem_spanned, matAct_smul])
  rw [bot]
  simp only [h₂, h₃, mem_bot, neg, add, Code.eval_add, ← add_assoc]
  constructor
  · rintro ⟨⟨m, k⟩, z⟩
    obtain ⟨ψ, e, rfl⟩ := allSections.exists_div (α := Unit) (y := fun _ => -eval f (v, 0) ((times D).toFun x)) m Subsingleton.pairwise fun _ => z
    exact ⟨ψ, ⟨by simpa using e, fun p m => (smul_mem_iff _ (ne p m)).1 (by simpa [g] using k p m)⟩, by simp [g]⟩
  · rintro ⟨ψ, ⟨m, k⟩, rfl⟩
    exact ⟨⟨allSections.mul_mem (sigma_add_mem ..) m, fun p m => SMulMemClass.smul_mem _ (k p m)⟩, by simp [g]⟩
