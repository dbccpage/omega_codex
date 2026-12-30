import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.GenericLineSections
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.RiemannRoch
noncomputable section
namespace SteinbergRankThree.Isogeny.Sheaf.Bound
open GaussianFoundations Lin.Sub Filter
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] {ν ι α β : Type} [Fintype ν] [Fintype ι] [Fintype α] [Fintype β] {τ : Bool → ℍ}
  {V : ι → Twist τ ν} {A B : Subsheaf K ν ι} {f : Bool} {s : ν → ℤ} {x z : Point ν} {n n' : ℤ} {c c' : ℂ} {φ : ℂ → ι → K.M} {g : ℂ → ℂ}
  {y : α → ℂ} {y' : β → ℂ} {P : FunctionSpace K ℂ ι}

@[simps] def times (g : ℂ → ℂ) : (ℂ → ι → K.M) →ₗ[ℂ] ℂ → ι → K.M where
  toFun φ y := g y • φ y
  map_add' _ _ := by ext; simp
  map_smul' r _ := by ext; simp [smul_comm r]

theorem isLocal_times (g) : IsLocal (times (K := K) (ι := ι) g) := fun q k => ⟨.single (q, k) (g q), by simp⟩

variable (V A B f s x n c y) in
def sectionsInSubAtPoints : FunctionSpace K ℂ ι := sections V B f s x n c ⊓ ⨅ j, through (y j) (A.at (x + ray f s (y j)))

theorem mem_held_iff : φ ∈ sectionsInSubAtPoints V A B f s x n c y ↔ φ ∈ sections V B f s x n c ∧ ∀ j, φ (y j) ∈ A.at (x + ray f s (y j)) := by simp [sectionsInSubAtPoints]

variable (V A z) in
structure Good : Prop where
  rank : rk (A.at z) = rk A
  mem : ∀ f s x y n c, x + ray f s y = z → sections V A f s x n c ≤ through y (A.at z)
  le_dim : ∀ f s (n : ℤ) c, n * rk A + degree V A f s ≤ dim (sections V A f s z n c)

theorem Good.mem_at {t} (h : Good V A (x + ray f s t)) (m : φ ∈ sections V A f s x n c) : φ t ∈ A.at (x + ray f s t) := h.mem _ _ _ _ _ _ rfl m

variable [Complete K]

theorem good (a : Algebraic V A) : ∀ᶠ z in generic (Point ν), Good V A z := by
  filter_upwards [rk_at A, sections_le_through V A, a.le_dim] with z using .mk

variable (V) in
theorem sections_le (l : A ≤ B) : ∀ᶠ x in generic (Point ν), ∀ f s n c, sections V A f s x n c ≤ sections V B f s x n c := by
  simpa [inf_eq_left.2 l] using sections_inf V A B

theorem isSpace_held_sections : IsSpace (sectionsInSubAtPoints V A B f s x n c y) := isSpace_sections.inf_through ..

theorem exists_div (ap : Apart (τ f) y) (h : φ ∈ sections V B f s x n c) (z : ∀ j, φ (y j) = 0) (t : Finset α) :
    ∃ ψ ∈ sections V B f s x (n - t.card) (c + ∑ j ∈ t, y j), φ = fun u => (∏ j ∈ t, Isogeny.sigma (τ f) (u - y j)) • ψ u := by
  induction t using Finset.cons_induction with
  | empty => simpa using h
  | cons a t m ih =>
    obtain ⟨ψ, k, rfl⟩ := ih
    obtain ⟨χ, k, rfl⟩ := exists_div_of_mem k ((smul_eq_zero.1 (z a)).resolve_left
      (Finset.prod_ne_zero_iff.2 fun j hj => sigma_ne_zero (ap (by rintro rfl; exact m hj))))
    refine ⟨χ, ?_, by simp only [Finset.prod_cons, smul_smul, mul_comm]⟩
    rwa [Finset.card_cons, Finset.sum_cons, Nat.cast_succ, ← sub_sub, add_comm (y a), ← add_assoc]

theorem dim_le_div (h : IsSpace P) (ap : Apart (τ f) y) (ap' : ∀ j k, y' k - y j ∉ periods (τ f)) (hy : ∀ j, Good V A (x + ray f s (y j)))
    (l : P ≤ sectionsInSubAtPoints V A B f s x n c y) (l' : P ≤ sectionsInSubAtPoints V A B f s x n c y') :
    dim P ≤ dim (sectionsInSubAtPoints V A B f s x (n - Fintype.card α) (c + ∑ j, y j) y') + Fintype.card α * rk A := by
  rw [← h.dim_through y fun _ => ⊥]
  refine add_le_add ?_ ((excess_le_rk₂ ..).trans ((rk_mono (b := pi fun j => A.at (x + ray f s (y j))) ?_).trans (by simp [(hy _).rank])))
  · have t := isLocal_times (K := K) (ι := ι) fun u => ∏ j, Isogeny.sigma (τ f) (u - y j)
    rw [← isSpace_held_sections.dim_map t]
    refine le_add_of_nonneg_of_le (Real.iSup_nonneg fun _ => rk_nonneg _) ((h.inf_through ..).dim_mono (isSpace_held_sections.map t) fun φ m => ?_)
    obtain ⟨ψ, k, rfl⟩ := exists_div ap (l m.1).1 (by simpa using m.2) .univ
    refine ⟨ψ, mem_held_iff.2 ⟨k, fun k => ?_⟩, rfl⟩
    rw [← inv_smul_smul₀ (Finset.prod_ne_zero_iff (s := .univ).2 fun j _ => sigma_ne_zero (ap' j k)) (ψ _)]
    exact SMulMemClass.smul_mem _ ((mem_held_iff.1 (l' m.1)).2 k)
  · intro w m
    obtain ⟨φ, k, rfl⟩ := h.mem_values.1 m
    exact mem_pi.2 fun j => (mem_held_iff.1 (l k)).2 j

theorem dim_le_mul {Q : FunctionSpace K ℂ ι} (h : IsSpace P) (l : P ≤ sections V B f s x n c) (k : g ∈ Sec (τ f) n' c') (z : g ≠ 0) (q : IsSpace Q)
    (l₁ : P.map (times g) ≤ Q) (l₂ : sections V A f s x (n + n') (c + c') ≤ Q) :
    dim P + dim (sections V A f s x (n + n') (c + c')) ≤ dim Q + dim (sections V A f s x n c) := by
  set H := sections V A f s x (n + n') (c + c')
  have t := isLocal_times (K := K) (ι := ι) g
  have a : IsSpace H := isSpace_sections
  have b := h.inf_comap t a
  have e₁ := b.dim_map t
  rw [← Submodule.map_inf_eq_map_inf_comap, inf_assoc, inf_eq_right.2 (LinearMap.ker_le_comap _)] at e₁
  have e₂ : P ⊓ H.comap (times g) ≤ sections V A f s x n c := by
    refine (le_sections_iff b).2 ⟨inf_le_left.trans ((le_sections_iff h).1 l).1, ?_⟩
    filter_upwards [((le_sections_iff a).1 le_rfl).2, generic_ne_zero k.1 z] with u m z φ hφ
    rw [mem_through, ← inv_smul_smul₀ z (φ u)]
    exact SMulMemClass.smul_mem _ (mem_through.1 (m hφ.2))
  linarith [h.dim_map t, b.dim_mono isSpace_sections e₂, (h.map t).dim_sup_add_inf a, ((h.map t).sup a).dim_mono q (sup_le l₁ l₂)]

theorem dim_le_more (l : ∀ n c, sections V A f s x n c ≤ sections V B f s x n c) (hx : Good V A x) (hy : ∀ j, Good V A (x + ray f s (y j)))
    (hy' : ∀ j, Good V A (x + ray f s (y' j))) (e : n + Fintype.card β < n') (c c') :
    dim (sectionsInSubAtPoints V A B f s x n c y) + (n' * rk A + degree V A f s) ≤
      dim (sectionsInSubAtPoints V A B f s x n' c' y ⊓ ⨅ j, through (y' j) (A.at (x + ray f s (y' j)))) + dim (sections V A f s x n c) := by
  obtain ⟨m, rfl⟩ : ∃ m, n' = n + m := ⟨n' - n, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b, c' = c + b := ⟨c' - c, by ring⟩
  obtain ⟨g, k, z, hg⟩ : ∃ g ∈ Sec (τ f) m b, g ≠ 0 ∧ ∀ j, g (y' j) = 0 := by
    have := finrank_sec (τ := τ f) (d := m) (c := b) (by omega)
    obtain ⟨g, k, z⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := secEval (τ f) m b y') (by simp; omega))
    exact ⟨g, g.2, by simpa using z, congrFun k⟩
  grw [hx.le_dim f s _ (c + b)]
  refine dim_le_mul isSpace_held_sections inf_le_left k z (isSpace_held_sections.inf_through ..) ?_ fun φ h => ?_
  · rintro _ ⟨φ, h, rfl⟩
    exact ⟨mem_held_iff.2 ⟨mul_mem_sections k h.1, fun j => SMulMemClass.smul_mem _ ((mem_held_iff.1 h).2 j)⟩, by simp [times, hg]⟩
  · exact ⟨mem_held_iff.2 ⟨l _ _ h, fun j => (hy j).mem_at h⟩, by simpa using fun j => (hy' j).mem_at h⟩

theorem dim_le_move (l : ∀ n c, sections V A f s x n c ≤ sections V B f s x n c) (hx : Good V A x) (hy : ∀ j, Good V A (x + ray f s (y j)))
    (hy' : ∀ j, Good V A (x + ray f s (y' j))) (ap : Apart (τ f) y) (ap' : ∀ j k, y' k - y j ∉ periods (τ f))
    (e : n - Fintype.card α < n' - Fintype.card β) (c c') :
    dim (sectionsInSubAtPoints V A B f s x n c y) + (n' * rk A + degree V A f s) ≤ dim (sectionsInSubAtPoints V A B f s x n' c' y') + dim (sections V A f s x n c) := by
  have a := dim_le_more (n := n) (n' := n' + Fintype.card α) l hx hy hy' (by omega) c (c' - ∑ j, y j)
  grw [dim_le_div (isSpace_held_sections.inf_through y' _) ap ap' hy inf_le_left (inf_le_inf_right _ inf_le_left)] at a
  simp only [add_sub_cancel_right, sub_add_cancel, Int.cast_add, Int.cast_natCast] at a
  linarith

theorem dim_le_of_generates (b : Algebraic V B) (a : Algebraic V A) (l : A ≤ B) (f s) {ε : ℝ} (p : 0 < ε) : ∀ᶠ x in generic (Point ν),
    ∀ n c (y : α → ℂ), Apart (τ f) y → (∀ j, Good V A (x + ray f s (y j))) →
      (∀ᶠ t in generic ℂ, B.at (x + ray f s t) ≤ value (sectionsInSubAtPoints V A B f s x n c y) t ⊔ A.at (x + ray f s t)) →
      dim (sectionsInSubAtPoints V A B f s x n c y) ≤
        dim (sections V A f s x n c) + (degree V B f s - degree V A f s) + (n - Fintype.card α + 1) * (rk B - rk A) + ε := by
  classical
  obtain ⟨n₀, h₀⟩ := b.dim_le f s p
  filter_upwards [h₀, good a, sections_le V l, generic_along (v := ray f s) (differentiable_pi.2 fun e => by
    obtain rfl | n := eq_or_ne e f <;> simp [ray, *]; fun_prop) ((good a).and (rk_at B))] with x h₀ hx l h n c y ap hy gen
  obtain ⟨N, hN⟩ := exists_nat_ge (n₀ - n + Fintype.card α)
  obtain ⟨t, apt, ht⟩ := exists_apart (τ f) (Fin N) (generic_line.1 (h.and gen))
  replace ht j := not_not.1 (ht j)
  have e₁ := dim_le_more (n := n) (n' := n + (N + 1)) (l f s) hx hy (fun j => (ht j).1.1) (by simp) c (c + 0)
  set Q := sectionsInSubAtPoints V A B f s x (n + (N + 1)) (c + 0) y
  have q : IsSpace Q := isSpace_held_sections
  have e₂ := dim_le_div (y' := Empty.elim) q ap (by simp) hy le_rfl fun φ m => mem_held_iff.2 ⟨m.1, by simp⟩
  grw [isSpace_held_sections.dim_mono isSpace_sections (S := sectionsInSubAtPoints _ _ _ _ _ _ _ _ Empty.elim) inf_le_left, h₀ _ (by omega)] at e₂
  have e₃ := q.dim_through t fun j => A.at (x + ray f s (t j))
  have e₄ : (pi fun j => B.at (x + ray f s (t j))) ≤ values Q t ⊔ pi fun j => A.at (x + ray f s (t j)) := by
    intro w m
    choose u hu v hv e using fun j => mem_sup.1 ((ht j).2 (mem_pi.1 m j))
    choose φ hφ e' using fun j => isSpace_held_sections.mem_value.1 (hu j)
    choose g hg δ using fun j => Sec.exists_eval (d := N + 1) apt (by simp) 0 (Pi.single j 1)
    refine mem_sup.2 ⟨_, q.mem_values.2 ⟨∑ j, times (g j) (φ j), sum_mem fun j _ => mem_held_iff.2 ⟨mul_mem_sections (hg j) (hφ j).1,
      fun k => SMulMemClass.smul_mem _ ((mem_held_iff.1 (hφ j)).2 k)⟩, rfl⟩, v.uncurry, mem_pi.2 hv, ?_⟩
    ext ⟨j, i⟩
    simpa [δ, Pi.single_apply, e', ite_apply] using congrFun (e j) i
  replace e₄ := rk_mono e₄
  simp only [exc, rk_pi, (ht _).1.1.rank, (ht _).1.2, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at e₃ e₄
  push_cast at e₁ e₂
  linarith
