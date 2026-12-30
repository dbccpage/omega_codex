import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.NearlyRegularModule

noncomputable section

namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound Slicing Preadditive poly
open Finset hiding sum_comp

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {r : ℕ} {C : Type*} [Category* C] [Abelian C] [Linear ℚ C] {M η : ℝ} {V W : C}

namespace poly

def lin (δ : V ⟶ ⨁ fun _ : Fin r => W) (a : ℕ) : ((free r).obj V).obj a ⟶ ((free r).obj W).obj (1 + a) :=
  ∑ i, ((free r).map (δ ≫ biproduct.π _ i)).app a ≫ ((free r).obj W).act _ _ (.X i)

variable (r W) in
def coeffs : ((free r).obj W).obj 1 ⟶ ⨁ fun _ : Fin r => W :=
  biproduct.lift fun i => biproduct.π (fun _ : monomials r 1 => W) ⟨.single i 1, by simp [mem_monomials]⟩

@[reassoc] theorem gen_coeffs (i : Fin r) : gen W 1 (.X i) ≫ coeffs r W = biproduct.ι (fun _ => W) i := by
  ext j; by_cases h : i = j <;> simp [coeffs, gen, MvPolynomial.coeff_X, Finsupp.single_left_inj, h]

@[reassoc] theorem coeffs_gen : coeffs r W ≫ biproduct.desc (fun i => gen W 1 (.X i)) = 𝟙 _ := biproduct.hom_ext' _ _ fun m => by
  obtain ⟨i, p⟩ := Sector.Line.exists_ne (mem_monomials.1 m.2)
  obtain ⟨n, d, e⟩ := Sector.Line.exists_pred (mem_monomials.1 m.2) p
  rw [← Sector.Line.gen_monomial, e, (Finsupp.degree_eq_zero_iff n).1 d, zero_add (Finsupp.single i 1)]
  exact (gen_coeffs_assoc i _).trans (by simp [MvPolynomial.X])

variable (P : (poly r).Mod C)

def firstRelations : (syzygy.obj P).obj 0 ⟶ ((free r).obj (P.obj 0)).obj 1 := (kernel.ι (counit P)).app 1

def linear : (syzygy.obj P).obj 0 ⟶ ⨁ fun _ : Fin r => P.obj 0 := firstRelations P ≫ coeffs r _

theorem desc_counit : biproduct.desc (fun i => gen _ 1 (.X i)) ≫ (counit P).app 1 = biproduct.desc (net P 0) := by
  ext i; simp [gen_counit P (MvPolynomial.isHomogeneous_X ℚ i)]

theorem linear_desc : linear P ≫ biproduct.desc (net P 0) = 0 := by
  rw [← desc_counit, linear, Category.assoc, coeffs_gen_assoc]; exact congr($(kernel.condition (counit P)).app 1)

theorem exists_linear : ∃ f, f ≫ linear P = kernel.ι (biproduct.desc (net P 0)) := by
  obtain ⟨f, e⟩ : {f // f ≫ firstRelations P = _} := KernelFork.IsLimit.lift' (isLimitOfHasKernelOfPreservesLimit (Degrees.Mod.eval _ C 1) (counit P))
    (kernel.ι (biproduct.desc (net P 0)) ≫ biproduct.desc fun i => gen _ 1 (.X i)) (by simp [desc_counit])
  exact ⟨f, by
    rw [linear, reassoc_of% e, show biproduct.desc (fun i => gen _ 1 (.X i)) ≫ coeffs r (P.obj 0) = 𝟙 _ from
      biproduct.hom_ext' _ _ (by simp [gen_coeffs]), Category.comp_id]⟩

theorem lin_linear (a) : lin (linear P) a = (counit (syzygy.obj P)).app a ≫ (kernel.ι (counit P)).app (1 + a) := gen_ext fun p m => by
  refine .trans ?_ ((gen_counit_assoc _ m _).trans ((kernel.ι (counit P)).comm (a := 1) (Forms.mem_hom m))).symm
  show _ = firstRelations P ≫ _
  rw [← coeffs_gen_assoc (((free r).obj _).act 1 _ p), biproduct.desc_eq]
  simp only [lin, linear, comp_sum, sum_comp, Category.assoc, gen_map_assoc, gen_op m, gen_op (MvPolynomial.isHomogeneous_X ℚ _),
    LinearMap.mulLeft_apply, mul_comm p]

end poly

def Pure (h : ℤ → ℝ) (x : ℝ) (k : ℕ) (η : ℝ) : Prop := ∀ j, |h j - if j = 0 then x else 0| ≤ if j ∈ Icc (-k : ℤ) 0 then η else 0

namespace Sector.Line

variable [SemiLength C] {S : Sector D r} (L : S.Line C M)

structure Theory {B : Type} [Fintype B] (deg : B → ℕ) (h : ∀ {X Y : D}, (X ⟶ Y) → ℕ → ℤ → ℝ) : Prop where
  nonneg {X Y : D} (f : X ⟶ Y) (a : ℕ) (j : ℤ) : 0 ≤ h f a j
  comp {X Y Z : D} (f : X ⟶ Y) (g : Y ⟶ Z) (a : ℕ) (j : ℤ) : h (f ≫ g) a j ≤ h f a j ∧ h (f ≫ g) a j ≤ h g a j
  cone {X Y Z : D} {f : X ⟶ Y} {g : Y ⟶ Z} : IsTri f g → ∀ a j, h (𝟙 Z) a j + h f a j + h f a (j + 1) = h (𝟙 Y) a j + h (𝟙 X) a (j + 1)
  twist {X Y : D} (f : X ⟶ Y) (a : ℕ) : h (S.τ.map f) a = h f (a + 1)
  congr {X Y : D} : (X ≅ Y) → h (𝟙 X) = h (𝟙 Y)
  line (W : C) (a : ℕ) (j : ℤ) : h (𝟙 (L.O.obj W)) a j = if j = 0 then ∑ b, len (((free r).obj W).obj (a + deg b)) else 0
  rank {V W : C} (δ : V ⟶ _) (a : ℕ) : ∑ b, rank (lin δ (a + deg b)) ≤ h (L.O.map δ ≫ L.times W) a 0

theorem exists_pure {E : Type} {B : E → Type} [∀ e, Fintype (B e)] {deg : ∀ e, B e → ℕ} {h : E → ∀ {X Y : D}, (X ⟶ Y) → ℕ → ℤ → ℝ}
    (T : ∀ e, L.Theory (deg e) (h e)) {w : ℕ} (k : ℕ)
    (P : (poly r).Mod C) (small : ∀ i ≤ k, ∀ b < w, miss (syzygy.obj^[i] P) b ≤ η)
    (last : ∀ b < w, len ((syzygy.obj^[k] P).obj b) + len (((free r).obj ((syzygy.obj^[k] P).obj 0)).obj b) ≤ η) :
    ∃ (K X : D) (j : K ⟶ _) (φ : L.O.obj (P.obj 0) ⟶ X), IsTri j φ ∧ S.σ.below (1 / 50) K ∧
      (k ≠ 0 → L.O.map (linear P) ≫ L.times _ ≫ S.τ.map φ = 0) ∧
      (∀ Z (ψ : _ ⟶ Z), S.σ.above (-2) Z → L.O.map (linear P) ≫ L.times _ ≫ S.τ.map ψ = 0 → j ≫ ψ = 0) ∧
      ∀ e a, (∀ b, a + k + deg e b < w) → Pure (h e (𝟙 X) (a + k)) (∑ b, len (P.obj (a + k + deg e b))) k ((2 * k + 1) * (Fintype.card (B e) * η)) := by
  have sum {e} {f : B e → ℝ} (l : ∀ b, f b ≤ η) : ∑ b, f b ≤ Fintype.card (B e) * η := (sum_le_sum fun b _ => l b).trans (by simp)
  induction k generalizing P with
  | zero =>
    obtain ⟨K, j, c⟩ := IsTri.cocone (𝟙 (L.O.obj (P.obj 0)))
    have z := c.isIso_right.1 inferInstance
    refine ⟨K, _, j, _, c, .zero z, nofun, fun _ _ _ _ => z.eq_of_src .., fun e a l j => ?_⟩
    obtain rfl | ne := eq_or_ne j 0
    · simp only [(T e).line, ite_true, ← sum_sub_distrib]
      exact (abs_sum_le_sum_abs ..).trans ((sum fun b => (abs_sub ..).trans (by
        simp only [abs_of_nonneg (len_nonneg _)]; exact (add_comm ..).trans_le (last _ (l b)))).trans (by simp))
    · simp [(T e).line, ne]
  | succ k ih =>
    obtain ⟨K', X', j', φ', c', b', -, desc, pure⟩ := ih (syzygy.obj P) (fun i l => small (i + 1) (by omega)) last
    obtain ⟨d, eq⟩ := c'.desc (L.O.map (linear P) ≫ L.times _) <| desc _ _ (S.above (L.between _).1) <| by
      obtain ⟨_, n, ψ, n', -⟩ := L.long_free 2 (L.O.map ((counit P).app 0))
      obtain rfl := n.unique (ψ' := L.O.map (coeffs r _) ≫ L.times _) (fun i => by
        have : poly.net ((free r).obj _) 0 i ≫ coeffs r _ = (counit P).app 0 ≫ biproduct.ι (fun _ => P.obj 0) i := biproduct.hom_ext' _ _ fun m => by
          rw [← gen_monomial, (Finsupp.degree_eq_zero_iff _).1 (mem_monomials.1 m.2), ← MvPolynomial.one_def]
          simp [poly.net, gen_op_assoc (poly r).one_mem, gen_counit_assoc P (poly r).one_mem, gen_coeffs]
        rw [← L.O.map_comp_assoc, this]; simp) (spans_free _ _) (L.between _).1
      have := next_iff.1 (n'.of_square (m := poly.net (syzygy.obj P) 0) (u := firstRelations P) fun i => (kernel.ι (counit P)).comm (mem_X 1 i))
      rw [← L.O.map_comp_assoc (firstRelations P)] at this
      exact (_ ≫= this.symm).trans (by rw [← L.O.map_comp_assoc, linear_desc, L.O.map_zero]; exact zero_comp)
    obtain ⟨K, o, -, b, -⟩ := S.exists_untwist (c'.isExt.below₃ b' (L.between _).2) d
    obtain ⟨j, ej⟩ := S.τ.map_surjective (o.hom ≫ d)
    obtain ⟨X, φ, c⟩ := IsTri.cone j
    have zero {Z} (ψ : _ ⟶ Z) : j ≫ ψ = 0 ↔ d ≫ S.τ.map ψ = 0 := by simp [← S.τ.map_eq_zero_iff (f := j ≫ ψ), ej]
    refine ⟨K, X, j, φ, c, b.mono, fun _ => by simp [← reassoc_of% eq, (zero φ).1 c.zero],
      fun Z ψ z e => (zero ψ).2 (c'.cancel_right ((b'.shift (θ := -3) 1).perp (S.turns.above z)) (by simp [reassoc_of% eq, e])), fun e a l i => ?_⟩
    have l' b : a + k + deg e b < w := by have := l b; omega
    replace pure := pure e a l'
    rw [← (T e).congr o, ← S.τ.map_id, (T e).twist] at pure
    have src := ((T e).comp (𝟙 _) j (a + k + 1) 0).1
    have tgt i := ((T e).comp j (𝟙 _) (a + k + 1) i).2
    have cone := (T e).cone c (a + k + 1) i
    have pos := (T e).nonneg j (a + k + 1)
    have rank := ((T e).rank (linear P) (a + k)).trans (by simpa [ej, eq] using ((T e).comp (φ' ≫ o.inv) (S.τ.map j) (a + k) 0).2)
    have m₁ := sum fun b => small 0 (by omega) _ (l b)
    have m₂ := sum fun b => small 1 (by omega) _ (l' b)
    have p₁ := sum_nonneg (s := univ) fun b _ => miss_nonneg P (a + (k + 1) + deg e b)
    have r₁ b : RamanujanBound.rank (lin (linear P) b) = len ((syzygy.obj P).obj b) - miss (syzygy.obj P) b := by
      rw [lin_linear, miss, sub_sub_cancel]; exact rank_comp_mono (Y := (kernel (counit P)).obj (1 + b)) _ ((kernel.ι (counit P)).app (1 + b))
    have r₂ b : len (((free r).obj (P.obj 0)).obj (a + k + 1 + b)) = len ((syzygy.obj P).obj (a + k + b)) + len (P.obj (a + k + 1 + b)) -
        miss P (a + k + 1 + b) := by
      rw [show a + k + 1 + b = 1 + (a + k + b) by omega, miss, show len ((syzygy.obj P).obj _) = _ from Degrees.Mod.len_kernel (counit P) _]; ring
    rw [← ej, (T e).twist] at rank
    simp only [Category.id_comp, Category.comp_id, (T e).line, r₁, r₂, sum_add_distrib, sum_sub_distrib, ← add_assoc, Function.iterate_zero,
      Function.iterate_one, id] at src tgt cone rank m₁ m₂ p₁ ⊢
    have q₀ := pure 0; have q₁ := pure (i + 1); have t₀ := tgt i; have t₁ := tgt (i + 1); have n₀ := pos i; have n₁ := pos (i + 1)
    simp only [abs_le, mem_Icc] at q₀ q₁ ⊢; push_cast
    clear * - src cone rank m₁ m₂ p₁ q₀ q₁ t₀ t₁ n₀ n₁
    grind

end Sector.Line
end SteinbergForms.Lifting
