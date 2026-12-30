import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.BrauerNesbitt

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix

noncomputable section
namespace MainClauses.ArithmeticGeometry.AllSums.Blocks
open MainClauses.ArithmeticGeometry.Param (Iso)

variable {G ι κ ι' κ' I J : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Fintype ι'] [Fintype κ'] [DecidableEq ι'] [DecidableEq κ']
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] {F : G → Matrix ι ι ℂ} {F' : G → Matrix κ κ ℂ}

theorem iso_equiv (e : κ ≃ ι) (h : ∀ g a b, F' g a b = F g (e a) (e b)) : Iso F F' := by
  obtain rfl : F' = fun g => (F g).submatrix e e := funext fun g => Matrix.ext (h g)
  refine ⟨(1 : Matrix ι ι ℂ).submatrix (Equiv.refl ι) e, (1 : Matrix ι ι ℂ).submatrix e (Equiv.refl ι),
    by rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_one_equiv], by rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_one_equiv], fun g => ?_⟩
  refine (submatrix_mul_equiv (F g) 1 (Equiv.refl ι) (Equiv.refl ι) e).trans (.trans ?_ (submatrix_mul_equiv 1 (F g) (Equiv.refl ι) e e).symm)
  rw [Matrix.mul_one, Matrix.one_mul]

theorem iso_congr {F'' : G → Matrix κ κ ℂ} (h : Iso F F') (e : ∀ g, F' g = F'' g) : Iso F F'' := funext e ▸ h

theorem iso_symm (h : Iso F F') : Iso F' F :=
  let ⟨X, Y, a, b, c⟩ := h
  ⟨Y, X, b, a, fun g => by rw [← Matrix.one_mul (F' g * Y), ← b, Matrix.mul_assoc, ← Matrix.mul_assoc X, ← c, Matrix.mul_assoc, a, Matrix.mul_one]⟩

theorem iso_smul (c : G → ℂ) (h : Iso F F') : Iso (fun g => c g • F g) fun g => c g • F' g :=
  let ⟨X, Y, a, b, e⟩ := h
  ⟨X, Y, a, b, fun g => by rw [Matrix.smul_mul, Matrix.mul_smul, e]⟩

theorem iso_sum {Q : G → Matrix ι' ι' ℂ} {Q' : G → Matrix κ' κ' ℂ} (h : Iso F F') (h' : Iso Q Q') :
    Iso (fun g => fromBlocks (F g) 0 0 (Q g)) fun g => fromBlocks (F' g) 0 0 (Q' g) :=
  let ⟨X, Y, a, b, e⟩ := h
  let ⟨X', Y', a', b', e'⟩ := h'
  ⟨fromBlocks X 0 0 X', fromBlocks Y 0 0 Y', by simp [fromBlocks_multiply, a, a'], by simp [fromBlocks_multiply, b, b'], fun g => by simp [fromBlocks_multiply, e, e']⟩

variable {R S : I → Type} [∀ l, Fintype (R l)] [∀ l, DecidableEq (R l)] [∀ l, Fintype (S l)] [∀ l, DecidableEq (S l)]

theorem iso_blocks {P : ∀ l, G → Matrix (R l) (R l) ℂ} {Q : ∀ l, G → Matrix (S l) (S l) ℂ} (h : ∀ l, Iso (P l) (Q l)) :
    Iso (fun g => blockDiagonal' fun l => P l g) fun g => blockDiagonal' fun l => Q l g := by
  choose X Y a b e using h
  refine ⟨blockDiagonal' X, blockDiagonal' Y, ?_, ?_, fun g => ?_⟩
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext a)
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext b)
  · rw [← blockDiagonal'_mul, ← blockDiagonal'_mul]
    exact congrArg _ (funext fun l => e l g)

theorem iso_base (E : J ≃ I) (P : ∀ l, G → Matrix (R l) (R l) ℂ) : Iso (fun g => blockDiagonal' fun l => P l g) fun g => blockDiagonal' fun t => P (E t) g := by
  refine iso_equiv (Equiv.sigmaCongrLeft E) ?_
  rintro g ⟨t, a⟩ ⟨t', b⟩
  show _ = blockDiagonal' (fun l => P l g) ⟨E t, a⟩ ⟨E t', b⟩
  by_cases c : t = t'
  · subst c
    rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq]
  · rw [blockDiagonal'_apply_ne _ _ _ c, blockDiagonal'_apply_ne _ _ _ (E.injective.ne c)]

theorem iso_split (P : ∀ l, G → Matrix (R l) (R l) ℂ) (Q : ∀ l, G → Matrix (S l) (S l) ℂ) :
    Iso (fun g => blockDiagonal' fun l => fromBlocks (P l g) 0 0 (Q l g)) fun g => fromBlocks (blockDiagonal' fun l => P l g) 0 0 (blockDiagonal' fun l => Q l g) := by
  let e : (Σ l, R l) ⊕ (Σ l, S l) ≃ Σ l, R l ⊕ S l :=
    ⟨Sum.elim (fun p => ⟨p.1, .inl p.2⟩) fun p => ⟨p.1, .inr p.2⟩, fun p => p.2.map (Sigma.mk p.1) (Sigma.mk p.1), by rintro (_ | _) <;> rfl, by rintro ⟨_, _ | _⟩ <;> rfl⟩
  refine iso_equiv e ?_
  rintro g (⟨l, a⟩ | ⟨l, a⟩) (⟨l', b⟩ | ⟨l', b⟩) <;> by_cases c : l = l'
  all_goals first
    | (subst c; simp [e])
    | simp [e, blockDiagonal'_apply_ne _ _ _ c]

variable (E : J ≃ Σ l, R l) (c : I → G → ℂ)

theorem iso_flatten {T : ∀ l, R l → Type} [∀ l m, Fintype (T l m)] [∀ l m, DecidableEq (T l m)] (M : ∀ l m, G → Matrix (T l m) (T l m) ℂ) :
    Iso (fun g => blockDiagonal' fun l => c l g • blockDiagonal' fun m => M l m g) fun g => blockDiagonal' fun t => c (E t).1 g • M (E t).1 (E t).2 g := by
  refine .trans (iso_equiv (Equiv.sigmaAssoc T) ?_) (iso_base E fun (p : Σ l, R l) g => c p.1 g • M p.1 p.2 g)
  rintro g ⟨⟨l, m⟩, a⟩ ⟨⟨l', m'⟩, b⟩
  show _ = blockDiagonal' (fun l => c l g • blockDiagonal' fun m => M l m g) ⟨l, m, a⟩ ⟨l', m', b⟩
  by_cases h : l = l'
  · subst h
    rw [blockDiagonal'_apply_eq (fun l => c l g • blockDiagonal' fun m => M l m g), Matrix.smul_apply]
    by_cases h' : m = m'
    · subst h'
      rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq, Matrix.smul_apply]
    · rw [blockDiagonal'_apply_ne _ _ _ h', smul_zero, blockDiagonal'_apply_ne _ _ _ fun e => h' (eq_of_heq (Sigma.mk.inj e).2)]
  · rw [blockDiagonal'_apply_ne _ _ _ h, blockDiagonal'_apply_ne _ _ _ fun e => h (Sigma.mk.inj e).1]

theorem iso_diagonal (v : ∀ l, R l → G → ℂ) :
    Iso (fun g => blockDiagonal' fun l => c l g • diagonal fun m => v l m g) fun g => diagonal fun t => c (E t).1 g * v (E t).1 (E t).2 g := by
  refine iso_equiv E fun g t t' => ?_
  simp only [← diagonal_smul, blockDiagonal'_diagonal, diagonal_apply, E.injective.eq_iff, Pi.smul_apply, smul_eq_mul]

theorem iso_equal (M : ∀ l, R l → G → Matrix ι ι ℂ) :
    Iso (fun g => blockDiagonal' fun l => c l g • blockDiagonal fun m => M l m g) fun g => blockDiagonal fun t => c (E t).1 g • M (E t).1 (E t).2 g := by
  let e : ι × (Σ l, R l) ≃ Σ l, ι × R l := ⟨fun p => ⟨p.2.1, p.1, p.2.2⟩, fun p => (p.2.1, ⟨p.1, p.2.2⟩), fun _ => rfl, fun _ => rfl⟩
  refine .trans (τ := fun g => blockDiagonal fun p : Σ l, R l => c p.1 g • M p.1 p.2 g) (iso_equiv e ?_) (iso_equiv ((Equiv.refl ι).prodCongr E) ?_)
  · rintro g ⟨a, l, m⟩ ⟨b, l', m'⟩
    show _ = blockDiagonal' (fun l => c l g • blockDiagonal fun m => M l m g) ⟨l, a, m⟩ ⟨l', b, m'⟩
    by_cases h : l = l'
    · subst h
      simp [blockDiagonal_apply]
    · rw [blockDiagonal'_apply_ne _ _ _ h, blockDiagonal_apply_ne _ _ _ fun e => h (Sigma.mk.inj e).1]
  · rintro g ⟨a, t⟩ ⟨b, t'⟩
    simp [blockDiagonal_apply]

omit [DecidableEq I] [DecidableEq J] [∀ l, DecidableEq (R l)] in
theorem sum_sigma {α : Type} (v : ∀ l, R l → α) : ∑ l, Finset.univ.val.map (v l) = Finset.univ.val.map fun t => v (E t).1 (E t).2 := by
  have key {K : Type} [Fintype K] (h : K → α) : Finset.univ.val.map h = ∑ j, {h j} :=
    (Multiset.sum_map_singleton _).symm.trans (congrArg Multiset.sum (Multiset.map_map ..))
  simp only [key]
  exact (Fintype.sum_sigma fun p : Σ l, R l => ({v p.1 p.2} : Multiset α)).symm.trans (E.sum_comp fun p => ({v p.1 p.2} : Multiset α)).symm

omit [DecidableEq I] in
theorem bind_sum {α β : Type} (A : I → Multiset α) (φ : α → Multiset β) : (∑ l, A l).bind φ = ∑ l, (A l).bind φ :=
  map_sum (⟨⟨fun A => A.bind φ, Multiset.zero_bind φ⟩, fun A B => Multiset.add_bind A B φ⟩ : Multiset α →+ Multiset β) A _

end MainClauses.ArithmeticGeometry.AllSums.Blocks
