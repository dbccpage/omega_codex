import Gln.GaussianModel.QuaternionForms.Threefold.Algebra.Frobenius

noncomputable section
namespace QuaternionForms.Walls.Circles

variable {S : Type*} [Mul S] [Star S] (t : S → ℝ)

structure IsCircles : Prop where
  comm (a b) : t (a * b) = t (b * a)
  three (a b c) : t (a * b * c) = t (a * (b * c))
  four (a b c d) : t (a * b * c * d) = t (a * (b * c) * d)
  star_one (a) : t (star a) = t a
  star_three (a b c) : t (star (a * b) * c) = t (star b * star a * c)
  binor_identity (a b) : t (a * b) + t (a * star b) = 2 * t a * t b
  nonzero : ∃ a, t a ≠ 0

structure IsClass {D : Type*} [Ring D] [Algebra ℝ D] [StarRing D] [Traced D] (ι : S → D) : Prop where
  mul (a b) : ι (a * b) = ι a * ι b
  star (a) : ι (star a) = star (ι a)
  trace (a) : τ (ι a) = t a
  span (x) : x ∈ Submodule.span ℝ (Set.range ι)
  ext {x y : D} : (∀ a, τ (x * ι a) = τ (y * ι a)) → x = y

variable {t}

theorem IsCircles.words (h : IsCircles t) : ∃ T : List S → ℝ, T [] = 1 ∧ (∀ a, T [a] = t a) ∧ (∀ u w, T (u ++ w) = T (w ++ u)) ∧
    ∀ a b w, T (a :: b :: w) = T (a * b :: w) := by
  let T : List S → ℝ | [] => 1 | a :: w => t (w.foldl (· * ·) a)
  have key (w : List S) (a b c : S) : t (w.foldl (· * ·) (a * b) * c) = t (a * w.foldl (· * ·) b * c) := by
    induction w using List.reverseRecOn generalizing c with
    | nil => rfl
    | append_singleton w d e => simp only [List.foldl_append, List.foldl]; rw [h.three, e, ← h.three, h.four]
  have rot (a w) : T (a :: w) = T (w ++ [a]) := by
    rcases w with _ | ⟨b, w⟩
    · rfl
    induction w using List.reverseRecOn with
    | nil => exact h.comm a b
    | append_singleton w c => simp only [T, List.cons_append, List.foldl_append, List.foldl]; rw [key, h.three, h.comm]
  refine ⟨T, rfl, fun _ => rfl, fun u => ?_, fun _ _ _ => rfl⟩
  induction u with
  | nil => simp
  | cons a u e => intro w; rw [List.cons_append, rot, List.append_assoc, e]; simp

theorem IsCircles.exists_algebra.{u} {S : Type u} [Mul S] [Star S] {t : S → ℝ} (h : IsCircles t) :
    ∃ (D : Type u) (_ : Ring D) (_ : Algebra ℝ D) (_ : StarRing D) (_ : Traced D) (ι : S → D), IsClass t ι := by
  obtain ⟨D, _, _, f, ι, one, mul, tr, span, ext⟩ : ∃ (D : Type u) (_ : Ring D) (_ : Algebra ℝ D) (f : D →ₗ[ℝ] ℝ) (ι : S → D), f 1 = 1 ∧
      (∀ a b, ι (a * b) = ι a * ι b) ∧ (∀ a, f (ι a) = t a) ∧ (∀ x, x ∈ Submodule.span ℝ (insert 1 (Set.range ι))) ∧
      ∀ x y, f x = f y → (∀ a, f (x * ι a) = f (y * ι a)) → x = y := by
    obtain ⟨T, T0, T1, Tc, Tm⟩ := h.words
    let A := MonoidAlgebra ℝ (FreeMonoid S)
    let o := MonoidAlgebra.of ℝ (FreeMonoid S)
    obtain ⟨f, fo⟩ : ∃ f : A →ₗ[ℝ] ℝ, ∀ w, f (o w) = T w.toList :=
      ⟨(MonoidAlgebra.basis (FreeMonoid S) ℝ).constr ℝ T, (MonoidAlgebra.basis (FreeMonoid S) ℝ).constr_basis ℝ T⟩
    have test (x y : A) (e : ∀ w, f (x * o w) = f (y * o w)) (z) : f (x * z) = f (y * z) := by
      induction z using MonoidAlgebra.induction_on
      · exact e _
      all_goals simp only [mul_add, mul_smul_comm, map_add, map_smul, *]
    have comm (x y : A) : f (x * y) = f (y * x) := by
      induction x using MonoidAlgebra.induction_on
      induction y using MonoidAlgebra.induction_on
      · rw [← map_mul, ← map_mul, fo, fo]; exact Tc _ _
      all_goals simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, map_add, map_smul, *]
    let r : RingCon A :=
      { r x y := ∀ z, f (x * z) = f (y * z)
        iseqv := ⟨fun _ _ => rfl, fun e z => (e z).symm, fun e k z => (e z).trans (k z)⟩
        add' e k z := by simp only [add_mul, map_add, e z, k z]
        mul' {a b c d} e k z := by rw [mul_assoc, e, comm, mul_assoc, k, ← mul_assoc, comm, mul_assoc] }
    let p := r.mkₐ ℝ
    let g : r.Quotient →ₗ[ℝ] ℝ := ⟨⟨Quotient.lift f fun x y e => by simpa using e 1, by rintro ⟨x⟩ ⟨y⟩; exact f.map_add x y⟩,
      by rintro c ⟨x⟩; exact f.map_smul c x⟩
    have mul (a b) : p (o (.of (a * b))) = p (o (.of a)) * p (o (.of b)) := by
      refine Quotient.sound (test _ _ fun w => ?_)
      simp only [← map_mul, fo]
      exact (Tm a b w).symm
    have word (w) : p (o w) ∈ insert 1 (Set.range fun a => p (o (.of a))) := by
      induction w using FreeMonoid.inductionOn' with
      | one => simp
      | _ a w e =>
        rcases e with e | ⟨b, e⟩
        · exact .inr ⟨a, by simp only [map_mul, e, mul_one]⟩
        · exact .inr ⟨a * b, by simp only [map_mul, ← e, mul]⟩
    refine ⟨r.Quotient, inferInstance, inferInstance, g, fun a => p (o (.of a)), (fo 1).trans T0, mul, fun a => (fo _).trans (T1 a), ?_, ?_⟩
    · rintro ⟨x⟩
      show p x ∈ _
      induction x using MonoidAlgebra.induction_on
      · exact Submodule.subset_span (word _)
      · rw [map_add]; apply add_mem <;> assumption
      · rw [map_smul]; exact Submodule.smul_mem _ _ ‹_›
    · rintro ⟨x⟩ ⟨y⟩ e k
      refine Quotient.sound (test _ _ fun w => ?_)
      show g (p x * p (o w)) = g (p y * p (o w))
      rcases word w with s | ⟨a, s⟩
      · rw [s, mul_one, mul_one]; exact e
      · exact s ▸ k a
  let s : D →ₗ[ℝ] D := (2 • f).smulRight 1 - .id
  have se (x) : s x = (2 * f x) • 1 - x := by simp [s]
  have si (a) : ι (star a) = s (ι a) := by
    refine ext _ _ (by simp [se, tr, one, h.star_one]; ring) fun b => ?_
    simp [se, sub_mul, ← mul, tr, h.comm _ b]
    linarith [h.binor_identity b a]
  have top : Submodule.span ℝ (Set.range ι) = ⊤ := by
    obtain ⟨a, n⟩ := h.nonzero
    rwa [← Submodule.span_insert_eq_span (x := 1), Submodule.eq_top_iff']
    refine (Submodule.smul_mem_iff _ (mul_ne_zero two_ne_zero n)).1 ?_
    convert add_mem (Submodule.subset_span (R := ℝ) (Set.mem_range_self (f := ι) a)) (Submodule.subset_span ⟨star a, rfl⟩) using 1
    simp [si, se, tr]
  have sm : (LinearMap.mul ℝ D).compr₂ s = (LinearMap.mul ℝ D).flip.compl₁₂ s s := by
    refine LinearMap.ext_on_range top fun a => LinearMap.ext_on_range top fun b => ?_
    show s (ι a * ι b) = s (ι b) * s (ι a)
    simp only [← mul, ← si]
    have e (c) : f (ι (star (a * b)) * ι c) = f (ι (star b * star a) * ι c) := by simp only [← mul, tr, h.star_three]
    refine ext _ _ ?_ e
    simpa using LinearMap.congr_fun (LinearMap.ext_on_range (f := f ∘ₗ .mulLeft ℝ _) (g := f ∘ₗ .mulLeft ℝ _) top e) 1
  let _ : StarRing D :=
    { star := s
      star_involutive x := by simp only [se, map_sub, map_smul, one]; module
      star_mul := LinearMap.congr_fun₂ sm
      star_add := s.map_add }
  refine ⟨D, _, _, _, ⟨f, one, se⟩, ι, @IsClass.mk _ _ _ _ _ _ _ _ ⟨f, one, se⟩ _ mul si tr (by simp [top]) fun {x y} e => ext _ _ ?_ e⟩
  simpa using LinearMap.congr_fun (LinearMap.ext_on_range (f := f ∘ₗ .mulLeft ℝ x) (g := f ∘ₗ .mulLeft ℝ y) top e) 1

end QuaternionForms.Walls.Circles
