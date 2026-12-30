import Gln.Results.AllFields.Constituents.Defs

set_option autoImplicit false

open NumberField AlgebraicGeometry CategoryTheory

namespace MainClauses.ArithmeticGeometry.FiniteType

open Mixed (OperatorSpace IsSeparatedOfFiniteType)

theorem character_eq {G : Type} [Group G] {ℓ r : ℕ} [Fact ℓ.Prime] {A : OperatorSpace G ℚ_[ℓ]} {ρ : G →* GL (Fin r) (PadicAlgCl ℓ)} (h : A.HasMatrix ρ) (g : G) :
    algebraMap ℚ_[ℓ] _ (character A g) = (ρ g).val.trace := by
  obtain ⟨b, hb⟩ := h
  rw [hb, character, LinearMap.trace_eq_matrix_trace _ b, Matrix.trace, map_sum]
  rfl

theorem sum_list {α : Type 1} {E : Type} [Field E] {c : ℕ} (ψ : α → E) (z : α → Fin c → ℤ) (x : Fin c → E) (l : List α) (h : ∀ t ∈ l, ψ t = ∑ a, (z t a : E) * x a) :
    (l.map ψ).sum = ∑ a, (((l.map (z · a)).sum : ℤ) : E) * x a := by
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, Finset.sum_add_distrib]
    rw [h t List.mem_cons_self, ih fun s m => h s (List.mem_cons_of_mem _ m)]

theorem Characters.exists_mem {G E : Type} {α : Type 1} [Group G] [Field E] (H : Characters G E) {c r : ℕ} {n : Fin c → ℕ} {τ : ∀ a, G →* GL (Fin (n a)) E} (dis : AreDistinct τ)
    {ψ : α → G → E} {ν : α → Fin c → ℕ} {l : List α} (h : ∀ t ∈ l, ∀ g, ψ t g = ∑ a, (ν t a : E) * (τ a g).val.trace) {ρ : G →* GL (Fin r) E}
    (le : IsCharacter fun g => (l.map (ψ · g)).sum - (ρ g).val.trace) :
    ∃ μ : Fin c → ℕ, (∀ a, μ a ≠ 0 → ∃ t ∈ l, ν t a ≠ 0) ∧ ∀ g, (ρ g).val.trace = ∑ a, (μ a : E) * (τ a g).val.trace := by
  have e (g) : (l.map (ψ · g)).sum = ∑ a, (((l.map (ν · a)).sum : ℕ) : E) * (τ a g).val.trace := by
    rw [sum_list _ (fun t a => ν t a) (fun a => (τ a g).val.trace) l fun t m => by simpa using h t m g]
    simp [Function.comp_def]
  simp only [e] at le
  obtain ⟨μ, hμ, eq⟩ := H.le τ _ ρ dis le
  refine ⟨μ, fun a ne => by_contra fun no => ne (Nat.le_zero.1 ((hμ a).trans (List.sum_eq_zero fun y m => ?_).le)), eq⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 m
  exact by_contra fun p => no ⟨t, ht, p⟩

theorem constituents (hC : St_Characters) (hB : St_BoundOver) (hP : St_Parts) (F : Type) [Field F] [NumberField F]
    (hM : ∀ (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (U : X.Opens), IsSeparatedOfFiniteType f → ∀ (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ),
      ∃ (r : ℕ) (ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)), (cohomology f U ℓ i).HasMatrix ρ) :
    ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → Constituents ε rec F := by
  intro a ε rec hL X f U sep
  obtain ⟨ψ, hψ, bound⟩ := hB F
  refine ⟨(bound X f U sep).1, fun d hd => ?_⟩
  obtain ⟨L, L', C, fits, low, bd⟩ := (bound X f U sep).2 d hd
  obtain ⟨c, n, Z, ν, mot, range, parts⟩ := hP a ε rec hL F (((List.range (2 * d + 1)).flatMap fun i => L i ++ L' i) ++ C.map Prod.fst)
  have lt {i t} (m : t ∈ L i) : i < 2 * d + 1 := by
    obtain ⟨_, _, _, _, -⟩ := fits i t m
    omega
  have mem {i t} (hi : i < 2 * d + 1) (m : t ∈ L i ∨ t ∈ L' i) := List.mem_append_left (C.map Prod.fst)
    (List.mem_flatMap (f := fun i => L i ++ L' i).2 ⟨i, List.mem_range.2 hi, List.mem_append.2 m⟩)
  refine ⟨c, n, Z, fun a => (C.map fun t => t.2 * (ν t.1 a : ℤ)).sum, mot, fun ℓ _ ι => ?_⟩
  obtain ⟨τ, dis, bel, tr⟩ := parts ℓ ι
  have H := hC Gal(AlgebraicClosure F/F) (PadicAlgCl ℓ)
  replace tr (t) (m) (g) : ψ ℓ t g = ∑ a, (ν t a : PadicAlgCl ℓ) * (τ a g).val.trace :=
    have ⟨r, ρ, h, e⟩ := tr t m
    (hψ ℓ t r ρ h g).trans (e g)
  choose r ρ hρ using hM X f U sep ℓ
  obtain ⟨le, euler⟩ := bd ℓ
  simp only [character_eq (hρ _)] at le euler
  choose μ occ eq using fun i => H.exists_mem dis (fun t m => tr t (mem (lt m) (.inl m))) (le i).1
  refine ⟨τ, μ, fun a => ⟨(dis a).1, bel a, (dis a).2⟩, fun i s σ hσ => (H.trace τ _ σ).2 fun g => ?_, fun i a ne => ?_, fun a => ?_⟩
  · rw [← character_eq hσ, character_eq (hρ i), eq]
  · obtain ⟨t, m, ht⟩ := occ i a ne
    obtain ⟨μ', occ', eq'⟩ := H.exists_mem dis (fun s m' => tr s (mem (lt m) (.inr m'))) (le i).2
    have same := congrFun (H.independent τ (fun a => μ i a - μ' a) dis fun g => by
      simp only [Int.cast_sub, Int.cast_natCast, sub_mul, Finset.sum_sub_distrib, ← eq, ← eq', sub_self]) a
    simp only [Pi.zero_apply] at same
    obtain ⟨s, m', hs⟩ := occ' a (by omega)
    obtain ⟨w, hodge⟩ := range t (mem (lt m) (.inl m)) a ht
    have w' := (range s (mem (lt m) (.inr m')) a hs).1
    obtain ⟨_, _, _, _, proper⟩ := fits i t m
    refine ⟨fun u p hp => ?_, by omega, by omega, fun h => ?_, fun h h' => ?_⟩
    · have := hodge u p hp
      omega
    · have := proper h
      omega
    · have := low i s m' ⟨h, h'⟩
      omega
  · refine sub_eq_zero.1 (congrFun (H.independent τ
      (fun a => ∑ i ∈ Finset.range (2 * d + 1), (-1) ^ i * (μ i a : ℤ) - (C.map fun t => t.2 * (ν t.1 a : ℤ)).sum) dis fun g => ?_) a)
    have e := sum_list (fun t : Piece F × ℤ => (t.2 : PadicAlgCl ℓ) * ψ ℓ t.1 g) (fun t a => t.2 * ν t.1 a) (fun a => (τ a g).val.trace) C fun t m => by
      simp only [tr t.1 (List.mem_append_right _ (List.mem_map_of_mem m)), Finset.mul_sum, Int.cast_mul, Int.cast_natCast, mul_assoc]
    simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    rw [← e, ← euler g, sub_eq_zero]
    simp only [eq, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

end MainClauses.ArithmeticGeometry.FiniteType
