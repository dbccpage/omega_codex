import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.Barycentre
import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.FloorMultiplication
import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.BarycentreNorm
import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.Reading

noncomputable section

open Function Set Real CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Boxes

open scoped Pointwise

namespace FontaineMazurTheory.Fine.Scale

variable {I : Type*} {S : Scale I}

theorem isExtension_of_triangular {A₁ A₂ R₁ R₂ D : I → Type} [∀ i, AddCommGroup (A₁ i)] [∀ i, AddCommGroup (A₂ i)]
    [∀ i, AddCommGroup (R₂ i)] [∀ i, AddCommGroup (D i)] {j : ∀ i, A₁ i →+ A₂ i} {q : ∀ i, A₂ i →+ A₁ i}
    {box : ∀ i, D i → A₂ i} {lines : ∀ i, D i → A₁ i} {g₁ : ∀ i, R₁ i → A₁ i} {g₂ : ∀ i, R₂ i → A₂ i}
    {lift up : ∀ i, R₁ i → R₂ i} {low high : ∀ i, R₂ i → R₁ i} (u : ∀ i, R₁ i → D i)
    (digits : S.Close (fun _ z => z) fun i z => lift i (low i z) + up i (high i z))
    (hbox : S.IsAlmostHom box) (hg : S.IsAlmostHom g₂) (inj : ∀ i, Injective (j i)) (zero : ∀ i a, q i (j i a) = 0)
    (reduce : ∀ i b, q i (box i b) = lines i b) (inj_lines : ∀ i, Injective (lines i)) (inj_u : ∀ i, Injective (u i))
    (lines_u : ∀ i a, lines i (u i a) = g₁ i a) (on_box : S.Close (fun i a => g₂ i (lift i a)) fun i a => box i (u i a))
    (off_box : S.Within (fun i a => g₂ i (up i a) - j i (g₁ i a)) fun i => range (box i)) :
    S.IsExtension j q (fun _ => {0}) (fun i => almostInter (range (g₂ i)) (range (box i))) (fun i => range (g₁ i)) ∧
    S.IsExtension j q (fun i => range (g₁ i)) (fun i => range (g₂ i) + range (box i)) fun i => range (lines i) := by
  have approx := hbox.isApprox_range
  have mem {Ω : I → Type} (b : ∀ i, Ω i → D i) : S.Within (fun i x => box i (b i x)) fun i => range (box i) :=
    within_range.2 ⟨b, .rfl⟩
  have transversal {Ω : I → Type} {f : ∀ i, Ω i → A₁ i} (w : S.Within (fun i x => j i (f i x)) fun i => range (box i)) :
      S.HasSmallRange f := by
    obtain ⟨b, c⟩ := within_range.1 w
    refine (c.fewValues_of_close (c.few.of_factors fun i x y e => congrArg (box i) (inj_lines i ?_))).of_factors fun i _ _ e => inj i e
    simpa [zero, reduce] using congrArg (q i) e
  have split := ((hg.close digits).trans (hg.map_add _ _)).trans ((on_box.comp low).add .rfl)
  have modulo {Ω : I → Type} {f : ∀ i, Ω i → A₂ i} {z : ∀ i, Ω i → R₂ i} (c : S.Close f fun i x => g₂ i (z i x)) :
      S.Within (fun i x => f i x - j i (g₁ i (high i (z i x)))) fun i => range (box i) :=
    ((c.trans (split.comp z)).sub .rfl).within
      ((approx.add (mem _) (off_box.comp _)).of_eq fun _ _ => add_sub_assoc' ..)
  refine ⟨⟨fun Ω f => ?_, fun Ω f => ?_⟩, fun Ω f => ?_, fun Ω f => ?_⟩
  · rw [within_zero, hg.isApprox_range.within_inter approx]
    exact ⟨fun h => ⟨hg.isApprox_range.of_hasSmallRange (h.map fun i => j i), approx.of_hasSmallRange (h.map fun i => j i)⟩,
      fun h => transversal h.2⟩
  · simp only [hg.isApprox_range.within_inter approx, within_range (j := g₁), within_range (j := g₂)]
    refine ⟨fun ⟨a, c⟩ => ⟨_, ⟨⟨_, on_box.symm.comp a⟩, mem _⟩, by simpa only [reduce, lines_u] using c⟩,
      fun ⟨w, ⟨⟨z, c⟩, hw⟩, d⟩ => ⟨fun i x => low i (z i x), d.trans ?_⟩⟩
    have few : S.HasSmallRange fun i x => g₂ i (up i (high i (z i x))) :=
      (transversal ((approx.sub hw (modulo c)).of_eq fun _ _ => sub_sub_cancel ..)).of_factors fun i x y e => by
        simp only [← lines_u] at e
        rw [inj_u i (inj_lines i e)]
    simpa only [add_zero, reduce, lines_u] using
      (isAlmostHom q).close ((c.trans (split.comp z)).trans (Close.rfl.add few.close_zero))
  · simp only [within_sum, within_range (j := g₁), within_range (j := g₂)]
    exact ⟨fun ⟨a, c⟩ => ⟨_, ⟨fun i x => up i (a i x), .rfl⟩, (((isAlmostHom j).close c).sub .rfl).within
      ((approx.neg (off_box.comp a)).of_eq fun _ _ => neg_sub ..)⟩, fun ⟨w, ⟨z, c⟩, hw⟩ =>
      ⟨fun i x => high i (z i x), ⟨transversal ((approx.add hw (modulo c)).of_eq (by simp))⟩⟩⟩
  · simp only [within_sum, within_range (j := lines)]
    refine ⟨fun ⟨b, c⟩ => ⟨fun i x => box i (b i x), ⟨_, hg.isApprox_range.zero, by simpa using mem b⟩,
      by simpa only [reduce] using c⟩, fun ⟨w, ⟨a, ha, hw⟩, d⟩ => ?_⟩
    obtain ⟨z, c⟩ := within_range.1 ha
    obtain ⟨b, e⟩ := within_range.1 (approx.add hw (modulo c))
    exact ⟨b, d.trans (by simpa [zero, reduce] using (isAlmostHom q).close e)⟩

theorem within_mul_shift_sub {B : Base} (c : I → B.Space) (k : I → ℕ) :
    S.Within (fun i a => B.mul (c i) (2 * k i) (2 * k i) (B.shift (k i) _ a) - B.shift _ _ (B.mul (c i) (k i) (k i) a))
      fun i => range (B.mul 1 (k i) (2 * k i)) := by
  refine (((slight_fract fun i (a : B.Digits (k i)) => c i * B.toReal a).of_eq fun i _ =>
    (B.mul_radix_pow_div_self (n := k i) _).symm).within_mul _).of_eq fun i a => ?_
  rw [eq_sub_iff_add_eq, B.mul_shift_of_le _ (by omega), B.mul_eq, B.mul_eq, Base.ofReal.eq_1 B (k i), B.shift_ofInt,
    ← B.ofReal_add_emb, show 2 * k i - k i = k i by omega, map_mul, map_pow, B.emb_ϖ]
  congr 1
  ring

end FontaineMazurTheory.Fine.Scale

namespace FontaineMazurTheory.Fine.Scale.Marked

variable {I : Type*} {S : Scale I} {M : I → Model} (m : S.Marked M) {B : Base} {V : Type} [AddCommGroup V]
  [Module B.Adic V] [Module.Free B.Adic V] [Module.Finite B.Adic V] {k : I → ℕ}
  {ψ ψ' : ∀ i p, (M i).Place p → V} {c : I → ℕ → B.Space}

variable {m} in
theorem IsLower.exists_meet_sum {A : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)] [BoundedPrimes A]
    [S.Moderate A] {Z Z' : ∀ i, (M i).Point (A i)} {K K'} (h : m.IsLower Z K) (h' : m.IsLower Z' K') :
    ∃ Y Y', m.IsLower Y (fun i p v => almostInter (K i p v) (K' i p v)) ∧ m.IsLower Y' (fun i p v => K i p v + K' i p v) ∧
      S.Small fun i => ‖Z i‖ ^ 2 + ‖Z' i‖ ^ 2 - (‖Y i‖ ^ 2 + ‖Y' i‖ ^ 2) :=
  let ⟨Y, k⟩ := m.exists_isLower (fun i p v => almostInter (K i p v) (K' i p v)) fun c => (h.approx c).inter (h'.approx c)
  let ⟨Y', k'⟩ := m.exists_isLower (fun i p v => K i p v + K' i p v) fun c => (h.approx c).sum (h'.approx c)
  ⟨Y, Y', k, k', h.norm_sq_add_le h' k k' isAlmostHom_id fun c => (h.approx c).isMeetSum (h'.approx c)⟩

theorem norm_sq_halve (bounded : S.Bounded fun i => k i)
    (primitive : ∀ i p v, ∃ l : V →ₗ[B.Adic] B.Adic, l (ψ i p v) = 1)
    (primitive' : ∀ i p v, ∃ l : V →ₗ[B.Adic] B.Adic, l (ψ' i p v) = 1)
    (mild : ∀ x : m.Choice, S.Mild fun i => c i (x.p i)) {Z₂ Z₁ Y Y' N N'}
    (h₂ : m.IsLower Z₂ fun i p v => range fun a =>
      (B.along (2 * k i) (ψ i p v) a, B.along (2 * k i) (ψ' i p v) (B.mul (c i p) (2 * k i) (2 * k i) a)))
    (h₁ : m.IsLower Z₁ fun i p v => range fun a =>
      (B.along (k i) (ψ i p v) a, B.along (k i) (ψ' i p v) (B.mul (c i p) (k i) (k i) a)))
    (hY : m.IsLower Y fun i p v => range fun a => B.along (2 * k i) (ψ i p v) (B.mul 1 (k i) (2 * k i) a))
    (hY' : m.IsLower Y' fun i p v => range fun a => B.along (2 * k i) (ψ' i p v) (B.mul 1 (k i) (2 * k i) a))
    (hN : m.IsLower N fun i p v => range (B.along (k i) (ψ i p v)))
    (hN' : m.IsLower N' fun i p v => range (B.along (k i) (ψ' i p v))) :
    S.Small fun i => ‖Z₂ i‖ ^ 2 + ‖Y i‖ ^ 2 + ‖Y' i‖ ^ 2 - (2 * ‖Z₁ i‖ ^ 2 + ‖N i‖ ^ 2 + ‖N' i‖ ^ 2) := by
  have := bounded.moderate_level B V
  have := Bounded.moderate_level (S := S) (n := fun i => 2 * k i) B (by simpa using bounded.const_mul 2) V
  have le i : k i ≤ 2 * k i := by omega
  let j i := (B.shift (M := V) (k i) (2 * k i)).prodMap (B.shift (M := V) (k i) (2 * k i))
  let q i := (B.shift (M := V) (2 * k i) (k i)).prodMap (B.shift (M := V) (2 * k i) (k i))
  have inj i : Injective (j i) := (B.shift_injective (le i)).prodMap (B.shift_injective (le i))
  have exact i x : q i x = 0 ↔ ∃ a, j i a = x := by
    simp [q, j, Prod.ext_iff, B.shift_eq_zero_iff (two_mul (k i)).symm]
  have split i := exists_isSplitting (inj i) (q := q i) ((B.shift_surjective (le i)).prodMap (B.shift_surjective (le i))) (exact i)
  have along {ψ : V} (n) : (∃ l : V →ₗ[B.Adic] B.Adic, l ψ = 1) → Injective (B.along n ψ) := fun ⟨l, h⟩ =>
    LeftInverse.injective (g := B.atLevel n l) fun a => by simp [h]
  have boxes := hY.sum hY'
  have lines := hN.sum hN'
  simp only [prod_range_range_eq] at boxes lines
  have ext (x : m.Choice) := by
    have a := isAlmostHom (S := S) fun i => B.along (2 * k i) (ψ i _ (x.v i))
    have a' := isAlmostHom (S := S) fun i => B.along (2 * k i) (ψ' i _ (x.v i))
    have lift := isAlmostHom_mul (S := S) (B := B) (fun _ => 1) k fun i => 2 * k i
    refine isExtension_of_triangular (j := j) (q := q) (lift := fun i => B.mul 1 (k i) (2 * k i))
      (up := fun i => B.shift (k i) (2 * k i))
      (lines := fun i b => (B.along (k i) (ψ i _ (x.v i)) b.1, B.along (k i) (ψ' i _ (x.v i)) b.2))
      (fun i a => (a, B.mul (c i (x.p i)) (k i) (k i) a))
      (close_low_add_high (fun _ z => z) fun i => (two_mul (k i)).symm) ((a.comp lift).prodMap (a'.comp lift))
      (a.prod (a'.comp (isAlmostHom_mul (fun i => c i (x.p i)) _ _))) inj (fun i a => (exact i _).2 ⟨a, rfl⟩)
      (fun i b => by simp [q, B.shift_mul_of_le _ (le i)])
      (fun i => (along _ (primitive ..)).prodMap (along _ (primitive' ..))) (fun _ _ _ => congrArg Prod.fst)
      (fun _ _ => rfl) (Close.rfl.prod (a'.close ?_)) ?_
    · refine ((mild x).close_mul_mul (fun _ z => z) (mild_const 1) le).trans ?_
      simpa using ((mild_const 1).close_mul_mul (k := k) (m := k) (n := fun i => 2 * k i) (fun _ z => z) (mild x)).symm
    · obtain ⟨b, close⟩ := within_range.1 (within_mul_shift_sub (S := S) (fun i => c i (x.p i)) k)
      refine within_range.2 ⟨fun i z => (0, b i z), ?_⟩
      simpa [j] using (hasSmallRange_const fun i => B.along (2 * k i) (ψ i _ (x.v i)) (B.mul 1 (k i) _ 0)).close_zero.symm.prod (a'.close close)
  obtain ⟨meet, sum, hmeet, hsum, three⟩ := h₂.exists_meet_sum boxes
  refine ((three.add (hmeet.norm_sq_le_add m.isLower_zero h₁ split fun x => (ext x).1)).add
    (hsum.norm_sq_le_add h₁ lines split fun x => (ext x).2)).mono fun i => ?_
  simp only [Points.norm_sum_sq, EuclideanCone.norm_zero]
  linarith

end FontaineMazurTheory.Fine.Scale.Marked
