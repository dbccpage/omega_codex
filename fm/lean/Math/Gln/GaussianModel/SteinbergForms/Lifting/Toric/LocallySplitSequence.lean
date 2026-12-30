import Gln.GaussianModel.SteinbergForms.Lifting.Koszul.HomologyLength
import Mathlib.CategoryTheory.Abelian.Refinements

noncomputable section
namespace SteinbergForms.Lifting.Toric
open CategoryTheory Limits RamanujanBound Finset Degrees Koszul

variable {B J : Type} [Ring B] [Algebra ℚ B] {A : Degrees B J} {C : Type*} [Category* C] [Abelian C] [Length C] {r : ℕ} {M : A.Mod C} {y : Fin r → B}

structure Line (M : A.Mod C) (y : Fin r → B) (a : ℤ → J) : Prop where
  mem (i) : ∀ l ∈ Icc (-1) 1, y i ∈ A.hom (a l) (a (l + 1))
  comm (i k) : Commute (y i) (y k)
  onto {T} {f : _ ⟶ T} : (∀ i, M.act (a (-1)) (a 0) (y i) ≫ f = 0) → f = 0
  inj {T} {f : T ⟶ _} : (∀ i, f ≫ M.act (a 0) (a 1) (y i) = 0) → f = 0
  glue {T} (f : Fin r → (T ⟶ _)) : (∀ i k, f i ≫ M.act (a 1) (a 2) (y k) = f k ≫ M.act _ _ (y i)) →
    ∃ (U : C) (π : U ⟶ T) (_ : Epi π) (t : U ⟶ _), ∀ i, t ≫ M.act (a 0) (a 1) (y i) = π ≫ f i

theorem Line.of {a : ℤ → J} (p : 0 < r) (c : ∀ o : ℤ, |o| ≤ r → A.IsChain (fun j => a (o + j)) y)
    (h : ∀ o : ℤ, |o| ≤ r → M.homology (fun j => a (o + j)) y = 0) : Line M y a where
  mem i l m := by simpa using (c l (by grind)).mem (j := 0) i p
  comm := (c 0 (by simp)).comm
  onto {T} := by
    have := M.rank_le_sum' (c (-r) (by simp)) (X := T)
    rw [h _ (by simp), neg_add_cancel, show -r + ((r - 1 : ℕ) : ℤ) = -1 by omega] at this
    exact fun {f} z => rank_eq_zero_iff.1 ((rank_nonneg _).antisymm' (by simpa [z] using this f))
  inj {T f} z := by
    have : _ ≤ ∑ i, rank (f ≫ M.act (a 0) (a 1) (y i)) + _ := M.rank_le_sum (c 0 (by simp)) f
    rw [h _ (by simp)] at this; exact rank_eq_zero_iff.1 ((rank_nonneg _).antisymm' (by simpa [z] using this))
  glue {T} f z := by
    let x i := M.act (a 0) (a 1) (y i); let x' i := M.act (a 1) (a 2) (y i)
    have g : len (⨁ fun _ : Face r 1 => M.obj (a 1)) - rank (up x' 1) - rank (up x 0) ≤ 0 := (M.gap_le (c 0 (by simp)) p).trans (h 0 (by simp)).le
    have e : (ShortComplex.mk (up x 0) (up x' 1) (M.diff_diff (c 0 (by simp)) 0)).Exact := exact_of_len_le (by dsimp only; linarith)
    obtain ⟨U, π, _, t, w⟩ := e.exact_up_to_refinements (biproduct.ι (fun _ : Face r 0 => T) ⟨∅, rfl⟩ ≫ up f 0)
      (by rw [Category.assoc]; exact (congrArg _ (up_up z 0)).trans comp_zero)
    refine ⟨U, π, ‹_›, t ≫ biproduct.π _ ⟨∅, rfl⟩, fun i => ?_⟩
    have := w =≫ down (fun k => if k = i then 𝟙 _ else 0) 0
    simp only [Category.assoc] at this; rw [up_down_zero, up_down_zero] at this
    simpa [comp_ite] using this.symm =≫ biproduct.π _ ⟨∅, rfl⟩

theorem Line.len_eq {a b : ℤ → J} (p : Line M y a) (q : Line M y b) {u} (m : ∀ l ∈ Icc (-1) 1, u ∈ A.hom (a l) (b l))
    (h : ∀ i, ∃ c, ∀ l ∈ Icc (-1) 1, c ∈ A.hom (b l) (a (l + 1)) ∧ M.act (a l) (a (l + 1)) (y i) = M.act _ _ (c * u) ∧
      M.act (b l) (b (l + 1)) (y i) = M.act _ _ (u * c)) : len (M.obj (a 0)) = len (M.obj (b 0)) := by
  choose c mem l r using h
  have : Mono (M.act (a 0) (b 0) u) := Preadditive.mono_of_cancel_zero _ fun f z => p.inj fun i => by
    have : M.act (a 0) (a 1) _ = _ := (l i 0 (by simp)).trans (M.act_mul (mem i 0 (by simp)) (m 0 (by simp)))
    rw [this, reassoc_of% z, zero_comp]
  have : Epi (M.act (a 0) (b 0) u) := Preadditive.epi_of_cancel_zero _ fun f z => q.onto fun i => by
    have : M.act (b (-1)) (b 0) _ = M.act _ (a 0) _ ≫ M.act _ _ u := (r i (-1) (by simp)).trans (M.act_mul (m 0 (by simp)) (mem i (-1) (by simp)))
    simp [this, z]
  exact (rank_of_mono (M.act (a 0) (b 0) u)).symm.trans (rank_of_epi _)

theorem Line.square {a c : ℤ → J} {b : Bool → ℤ → J} (la : Line M y a) (lb : ∀ p, Line M y (b p)) (lc : Line M y c)
    (m : ∀ p, ∀ l ∈ Icc (-1) 1, 1 ∈ A.hom (a l) (b p l) ∧ 1 ∈ A.hom (b p l) (c l))
    (h : ∀ i, ∃ p, ∀ l ∈ Icc (-1) 1, y i ∈ A.hom (b p l) (a (l + 1)) ∧ y i ∈ A.hom (c l) (b (!p) (l + 1))) :
    len (M.obj (a 0)) + len (M.obj (c 0)) = len (M.obj (b true 0)) + len (M.obj (b false 0)) := by
  choose s u v using h; choose ab bc using m
  have left {α β γ s} (h : 1 ∈ A.hom α β) (k : s ∈ A.hom β γ) : M.act α β 1 ≫ M.act β γ s = M.act α γ s := by rw [← M.act_mul k h, mul_one]
  have right {α β γ s} (h : s ∈ A.hom α β) (k : 1 ∈ A.hom β γ) : M.act α β s ≫ M.act β γ 1 = M.act α γ s := by rw [← M.act_mul k h, one_mul]
  have o : (0 : ℤ) ∈ Icc (-1) 1 := by simp
  have u₀ i : y i ∈ A.hom (b (s i) 0) (a 1) := u i 0 o
  have v₀ i : y i ∈ A.hom (c 0) (b (!s i) 1) := v i 0 o
  let f := biproduct.lift fun p => M.act (a 0) (b p 0) 1
  let g := biproduct.desc fun p => (cond p 1 (-1) : ℤ) • M.act (b p 0) (c 0) 1
  have : Mono f := Preadditive.mono_of_cancel_zero _ fun t z => la.inj fun i => by
    simpa [f, left (ab _ 0 o) (u₀ i)] using z =≫ (biproduct.π _ (s i) ≫ M.act _ (a 1) (y i))
  have : Epi g := Preadditive.epi_of_cancel_zero _ fun t z => lc.onto fun i => by
    have k p : M.act (b p 0) (c 0) 1 ≫ t = 0 := by have := biproduct.ι _ p ≫= z; cases p <;> simpa [g] using this
    rw [← right (β := b _ 0) (v i (-1) (by simp)) (bc _ 0 o), Category.assoc, k, comp_zero]
  suffices (ShortComplex.mk f g (by simp [f, g, biproduct.lift_desc, left (ab _ 0 o) (bc _ 0 o)])).Exact by
    simpa [rank_of_mono f, rank_of_epi g] using (len_of_exact this).symm
  refine (ShortComplex.exact_iff_exact_up_to_refinements _).2 fun T x z => ?_
  obtain ⟨x, rfl⟩ : ∃ x' : ∀ p, T ⟶ M.obj (b p 0), x = biproduct.lift x' := ⟨(x ≫ biproduct.π _ ·), by ext; simp⟩
  have same {γ t} (h : t ∈ A.hom (c 0) γ) p q : x p ≫ M.act _ γ t = x q ≫ M.act _ γ t := by
    have : x true ≫ M.act _ (c 0) 1 = x false ≫ M.act _ _ 1 := by simpa [g, biproduct.lift_desc, add_neg_eq_zero] using z
    rw [← left (bc p 0 o) h, ← left (bc q 0 o) h]; cases p <;> cases q <;> simp [reassoc_of% this]
  obtain ⟨U, π, _, t, w⟩ := la.glue (fun i => x (s i) ≫ M.act _ (a 1) (y i)) fun i k => by
    have m i : y i ∈ A.hom (a 1) (a 2) := la.mem i 1 (by simp)
    simp only [Category.assoc, ← M.act_mul (m _) (u₀ _)]; rw [la.comm i k]
    by_cases e : s k = s i; · rw [e]
    exact same (A.mul_mem (u k 1 (by simp)) (Bool.eq_not.2 e ▸ v₀ i)) ..
  refine ⟨U, π, ‹_›, t, biproduct.hom_ext _ _ fun p => sub_eq_zero.1 ((lb p).inj fun i => ?_)⟩
  have : M.act (a 0) (b p 0) 1 ≫ M.act _ (b p 1) (y i) = M.act _ (a 1) (y i) ≫ M.act _ _ 1 :=
    (left (ab p 0 o) ((lb p).mem i 0 o)).trans (right (la.mem i 0 o) (ab p 1 (by simp))).symm
  simp only [f, Category.assoc, biproduct.lift_π, Preadditive.sub_comp, this, reassoc_of% w i, right (u₀ i) (ab p 1 (by simp)), sub_eq_zero]
  by_cases e : p = s i; · rw [e]
  exact π ≫= same (Bool.eq_not.2 e ▸ v₀ i) ..

end SteinbergForms.Lifting.Toric
