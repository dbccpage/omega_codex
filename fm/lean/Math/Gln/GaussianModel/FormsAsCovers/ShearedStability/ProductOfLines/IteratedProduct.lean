import Gln.GaussianModel.FormsAsCovers.ShearedStability.ProductOfLines.FibreProduct

noncomputable section

namespace FormsAsCovers.Shear
open CategoryTheory Limits Finset Real RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing FormsAsCovers.Shear.Lines
open scoped UpperHalfPlane

section
variable {V : Type*} [Category V] [Preadditive V] [HasZeroObject V] [HasShift V ℤ] [∀ n : ℤ, (shiftFunctor V n).Additive] [Pretriangulated V]
  [IsTriangulated V] [HasCoproducts.{0} V] [HasProductsOfShape ℕ V] (S : Stable V)

theorem Stable.isComplete : IsComplete S.σ := by
  have e : S.σ.mass = fun E => S.mass E.obj := funext fun E => (S.mass_eq E.2).symm
  rw [IsComplete, e]
  exact Converges.complete (e ▸ S.σ.isNorm) fun a b => ⟨_, S.converges a b, fun E p q => ⟨⟨E.2, p⟩, E.2, q⟩⟩

theorem Stable.converges_of_turns {σ : Stability S.P.FullSubcategory} {η C : ℝ} (t : S.σ.Turns σ.toSlicing id η) (c : Comparable S.σ σ C) (a b : ℝ) :
    Converges S.P (Cond.mass ⟨_, σ⟩) fun X => Cond.above ⟨_, σ⟩ a X ∧ Cond.below ⟨_, σ⟩ b X :=
  (S.restrict ⟨_, σ⟩ (η := η) (C := C) (fun _ h _ => h) (fun _ _ b => ⟨b.fst, t.symm.below b.snd⟩) (fun _ _ b => ⟨b.fst, t.symm.above b.snd⟩)
    fun X p => by rw [Cond.mass_eq ⟨_, σ⟩ p, S.mass_eq p]; exact ⟨c.ge _, c.le _⟩).converges a b

end

abbrev IsProduct.value {V : Type*} [Category V] [Preadditive V] [HasZeroObject V] [HasShift V ℤ] [∀ n : ℤ, (shiftFunctor V n).Additive]
    [Pretriangulated V] {M : Type*} [Category M] [Preadditive M] [HasZeroObject M] [HasShift M ℤ] [∀ n : ℤ, (shiftFunctor M n).Additive]
    [Pretriangulated M] {k : Constants} {T : Cond M} {S : Cond V} {row : ℤ → M → V} (h : IsProduct k T S row) (n : ℤ)
    (E : T.P.FullSubcategory) : S.P.FullSubcategory := ⟨row n E.obj, (h.mem _).1 E.2 n⟩

theorem Lines.exists_speed (r : ℕ) [NeZero r] (z : ℍ) : ∃ C, ∀ {R : Type} [Ring R] [BigLength R]
    {M : Type 1} [Category.{1} M] [Preadditive M] [HasZeroObject M] [HasShift M ℤ] [∀ n : ℤ, (shiftFunctor M n).Additive] [Pretriangulated M]
    [IsTriangulated M] {U : M → (lines r).Large R} {row : ℤ → M → Val R},
    (∀ n {A B E}, IsExt A B E → IsExt (row n A) (row n B) (row n E)) → (∀ S, ∃ T, Induced T (stable r S z).toCond U) →
    ∀ (p : ∀ {S T}, Induced T (stable r S z).toCond U → IsProduct (constants r z) T S.toCond row) {S T} (i : Induced T (stable r S z).toCond U),
    IsIterated (constants r z) C (p i).value S.σ T.σ := by
  generalize constants r z = k
  obtain ⟨η, η₀, near⟩ := exists_turns r z one_half_pos
  have b₁ : 1 < π := by linarith [two_le_pi]
  have b₀ := Stability.rigidBound_pos zero_le_one b₁
  let K := ∑ n ∈ k.rows, ‖k.coeff n‖ * |k.lower n|
  have K₀ : 0 ≤ K := by positivity
  obtain ⟨C, l⟩ := exists_gt (max (max 4 (2 * K)) (max (2 / η) (K / Stability.rigidBound 1)))
  simp only [max_lt_iff, div_lt_iff₀ η₀, div_lt_iff₀ b₀] at l
  obtain ⟨⟨l₁, l₂⟩, l₃, l₄⟩ := l
  refine ⟨C, ?_⟩
  rintro R _ _ M _ _ _ _ _ _ _ U row exact ex p ⟨⟨P, σ⟩, c⟩ ⟨Q, τ⟩ i
  let rel (σ : Stability P.FullSubcategory) (τ : Stability Q.FullSubcategory) := ∃ c, Induced ⟨Q, τ⟩ (stable r ⟨⟨P, σ⟩, c⟩ z).toCond U
  have Z {σ τ} (h : rel σ τ) (E) : τ.Z E = k.prod (p i).value σ.Z E := (Cond.Z_eq ⟨Q, τ⟩ E.2).symm.trans <|
    ((p h.snd).Z E.2).trans (sum_congr rfl fun n _ => congrArg _ (Cond.Z_eq ⟨P, σ⟩ _))
  have mass {σ τ} (h : rel σ τ) (n E) : σ.mass ((p i).value n E) ≤ k.lower n * τ.mass E :=
    (Cond.mass_eq ⟨P, σ⟩ _).ge.trans (((p h.snd).le_mass n E.2).trans_eq (congrArg _ (Cond.mass_eq ⟨Q, τ⟩ E.2)))
  refine ⟨rel, ⟨l₁.le, fun n _ _ _ t => (isExt_map_iff P.ι).1 (exact n (t.map Q.ι)), @fun σ _ h => Stable.isComplete ⟨⟨P, σ⟩, h.fst⟩, Z, mass, ?_⟩, c, i⟩
  intro σ τ σ' d h d₀ small t comp close
  have c' := Stable.converges_of_turns ⟨⟨P, σ⟩, h.fst⟩ t comp
  obtain ⟨⟨Q', τ'⟩, i'⟩ := ex ⟨⟨P, σ'⟩, c'⟩
  obtain rfl : Q = Q' := funext fun X => propext (((p i).mem X).trans ((p i').mem X).symm)
  have h' : rel σ' τ' := ⟨c', i'⟩
  let S : Stable (Val R) := ⟨⟨P, σ⟩, h.fst⟩
  let S' : Stable (Val R) := ⟨⟨P, σ'⟩, c'⟩
  have m (E : Whole r S) : along S' univ ((along S univ).ι.obj E) := E.2
  have : ((along S' univ).lift _ m).IsEquivalence := { essSurj := ⟨fun E => ⟨⟨E.obj, E.2⟩, ⟨.refl _⟩⟩⟩ }
  have d₁ : 2 * d ≤ η := by nlinarith
  replace t := t.mono d₁
  have u := near (isFamily_comap S' ((along S' univ).lift _ m)) fun E a => ⟨fun b => ⟨b.fst, t.below b.snd⟩, fun b => ⟨b.fst, t.symm.below b.snd⟩, by
    change ‖S.Z (rowAt a E.obj) - S'.Z (rowAt a E.obj)‖ ≤ _
    rw [S.Z_eq (E.2.1 a), S'.Z_eq (E.2.1 a), S.mass_eq (E.2.1 a), norm_sub_rev]
    exact (close _).trans (mul_le_mul_of_nonneg_right (by linarith) (by simp))⟩
  have rough : τ.Turns τ'.toSlicing id 1 :=
    ⟨fun θ E b => have b := h.snd.below ⟨E.2, b⟩; (i'.of_below ⟨b.fst, u.below b.snd⟩).snd.mono,
      raises_id_iff.1 fun θ E b => have b := i'.below ⟨E.2, b⟩; (h.snd.of_below ⟨b.fst, u.symm.below (E := ⟨_, b.fst⟩) b.snd⟩).snd.mono⟩
  refine ⟨τ', h', (Stability.rigid (δ := K * d) rough (fun E => ?_) b₁ (by positivity) ?_).mono (by nlinarith)⟩
  · rw [Z h, Z h', Constants.prod, Constants.prod, ← sum_sub_distrib, sum_mul, sum_mul]
    refine norm_sum_le_of_le _ fun n _ => ?_
    grw [← mul_sub, norm_mul, norm_sub_rev, close, mass h, mul_le_mul_of_nonneg_right (le_abs_self (k.lower n)) (τ.mass_nonneg E)]
    linarith
  · nlinarith

theorem exists_iterated (r g : ℕ) [NeZero r] : ∃ (k : Constants) (C : ℝ), ∀ {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B]
    [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] (𝔸 : Axes 𝒜 r), (∀ n ≥ g, 𝔸.Good (Grand.selfMod 𝒜) (n • 𝔸.h)) →
    ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (S : Stable (Val R)),
    ∃ (T : Stable (𝔸.Large R)) (h : IsProduct k T.toCond S.toCond fun n => (row 𝔸 R (n • 𝔸.h)).obj), IsIterated k C h.value S.σ T.σ := by
  obtain ⟨z, h⟩ := Lines.exists_point r g
  obtain ⟨C, speed⟩ := exists_speed r z
  refine ⟨constants r z, C, fun 𝔸 good R _ _ _ S => (h 𝔸 good R S).imp fun T i => ⟨_, speed (fun n _ _ _ t => t.map (row 𝔸 R (n • 𝔸.h)))
    (fun S => ⟨_, (h 𝔸 good R S).choose_spec⟩) (fun i => (isProduct i).of_iso fun _ => rowPush 𝔸.toSpace rfl) i⟩⟩

end FormsAsCovers.Shear
