import Gln.GaussianModel.RationalPoints.Elliptic.LineBundles.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction
open Module Herm Submodule
variable {k : Type} [Field k] [Ground k] {σ X : Type} [Fintype σ] [Variety k X] {A B C : QuotientVectorBundle X}

def Injects (A B : QuotientVectorBundle X) : Prop := ∃ (ι : Type) (_ : Finite ι) (E : X → Submodule k (ι → k)) (f : Matrix A.ι ι k) (g : Matrix B.ι ι k), Subbundle E ∧
  (∀ p, (E p).map (actₗ k f) = A.top p) ∧ ∀ p, ∀ v ∈ E p, act g v ∈ B.top p ∧ (act f v ∈ A.bot p ↔ act g v ∈ B.bot p)

namespace Injects

theorem trans (h : Injects A B) (h' : Injects B C) : Injects A C := by
  obtain ⟨ι, _, E, f, g, b, o, i⟩ := h
  obtain ⟨κ, _, E', f', g', b', o', i'⟩ := h'
  have onto {p w} (m : w ∈ B.top p) : ∃ v ∈ E' p, act f' v = w := (o' p).ge m
  refine ⟨ι ⊕ κ, inferInstance, _, scalarMatrixOf k fun z => act f fun i => z (.inl i), scalarMatrixOf k fun z => act g' fun i => z (.inr i),
    (b.subbundle_directSum b').ker B.top_bundle (scalarMatrixOf k fun z a => act f' (fun i => z (.inr i)) a - act g (fun i => z (.inl i)) a) fun p => ?_, fun p => ?_, fun p v m => ?_⟩
  · ext w; simp only [mem_map, actₗ_apply, act_scalarMatrix_of_formula]
    exact ⟨fun ⟨z, m, e⟩ => e ▸ sub_mem (x := act f' _) ((o' p).le ⟨_, m.2, rfl⟩) (i p _ m.1).1,
      fun m => let ⟨v, m, e⟩ := onto m; ⟨Sum.elim 0 v, ⟨zero_mem (E p), m⟩, by simpa⟩⟩
  · rw [← o]; ext w; simp only [mem_map, actₗ_apply, act_scalarMatrix_of_formula]
    exact ⟨fun ⟨z, m, e⟩ => ⟨_, m.1.1, e⟩, fun ⟨u, n, r⟩ => let ⟨v, m, e⟩ := onto (i p u n).1; ⟨Sum.elim u v, ⟨⟨n, m⟩, by simp [e, funext_iff]⟩, r⟩⟩
  · have e : act f' (fun i => v (.inr i)) = act g fun i => v (.inl i) := by simpa [funext_iff, sub_eq_zero] using m.2
    obtain ⟨m, n⟩ := mem_submoduleDirectSum.1 m.1
    simp only [act_scalarMatrix_of_formula]; rw [(i p _ m).2, ← e]; exact i' p _ n

theorem of_eq (h : A.cls = B.cls) : Injects A B := by
  classical
  suffices Injects A B ∧ Injects B A from this.1
  have r (A : QuotientVectorBundle X) : Injects A A := ⟨_, inferInstance, _, 1, 1, A.top_bundle, fun _ => by ext; simp, by simp⟩
  replace h := Quot.eqvGen_exact h
  induction h with
  | refl A => exact ⟨r A, r A⟩
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact ⟨h.1.trans h'.1, h'.2.trans h.2⟩
  | rel A B h =>
    obtain ⟨f, c⟩ := h
    exact ⟨⟨_, inferInstance, _, 1, f, A.top_bundle, fun _ => by ext; simp, fun p v m => ⟨(c.top p).le ⟨v, m, rfl⟩, by simp [c.bot_eq, m]⟩⟩,
      _, inferInstance, _, f, 1, A.top_bundle, c.top, fun p v m => by simp [c.bot_eq, m]⟩

theorem of_exact {z} (h : Vect.Exact A.cls B.cls z) : Injects A B := by
  classical
  generalize a : A.cls = x, b : B.cls = y at h
  obtain ⟨h₀, h₁, h₂, l, l'⟩ := h
  exact ((of_eq a).trans ⟨_, inferInstance, _, 1, 1, h₁, fun _ => by ext; simp, fun p v m => by simpa using l' p m⟩).trans (of_eq b.symm)

end Injects

variable (k) in
theorem rowBundle (a : σ → GaussianInt) : Subbundle fun p : σ → M k => pencil (M.row a p) := Subbundle.pencil.comp _

theorem cls_sub_row (a : σ → GaussianInt) : (QuotientVectorBundle.sub (rowBundle k a)).cls = Vect.L k (-square a) := by rw [← Vect.of_eq, Vect.of_pencil]

omit [Ground k] in
private theorem map_det (q : M k) : let f := actₗ k (scalarMatrixOf k fun (z : Fin 2 × Fin 2 → _) (_ : Unit) => z (0, 1) - z (1, 0))
    (tensor (pencil q) ⊤).map f ⊔ ⊥ = ⊤ ∧ (tensor ⊥ ⊤ ⊔ tensor (pencil q) (pencil q)).map f ≤ ⊥ := by
  refine ⟨top_unique (le_sup_of_le_left fun w _ => ?_), ?_⟩
  · obtain ⟨i, e⟩ := exists_pencil_eq_one q
    refine ⟨fun j => (![![0, w ()], ![-w (), 0]] i j.2) * pen q j.1,
      mem_tensor.2 ⟨fun j => mem_span_singleton.2 ⟨![![0, w ()], ![-w (), 0]] i j, rfl⟩, fun _ => trivial⟩, ?_⟩
    fin_cases i <;> simp_all
  · rw [QuotientVectorBundle.bot_tensor, bot_sup_eq]; rintro _ ⟨z, m, rfl⟩
    simp only [SetLike.mem_coe, mem_tensor, pencil, mem_span_singleton] at m
    cases q <;> simp [funext_iff, pen] at m ⊢ <;> grind

theorem cls_quot_row (a : σ → GaussianInt) : (QuotientVectorBundle.quot (rowBundle k a)).cls = Vect.L k (square a) := by
  suffices (QuotientVectorBundle.sub (rowBundle k a)).cls * (QuotientVectorBundle.quot (rowBundle k a)).cls = 1 by
    simpa [cls_sub_row, ← mul_assoc, ← Vect.L_add] using congr(Vect.L k (square a) * $this)
  have one : finrank k (pencil (M.row a (0 : σ → M k))) = 1 := finrank_span_singleton (pencil_ne_zero _)
  have r : finrank k (⊤ : Submodule k (Fin 2 → k)) = finrank k (pencil (M.row a (0 : σ → M k))) + _ := (QuotientVectorBundle.quot (rowBundle k a)).finrank_eq 0
  rw [Vect.cls_mul, Vect.one_def]
  refine QuotientVectorBundle.cls_eq_of_onto _ (fun p => (map_det (M.row a p)).1) (fun p => (map_det (M.row a p)).2) ?_
  rw [QuotientVectorBundle.rank_mul, QuotientVectorBundle.rank_sub _ 0, QuotientVectorBundle.rank_sub _ 0]; rw [one] at r ⊢; simp at r ⊢; omega

variable (k) in
abbrev opposite (a b : σ → GaussianInt) : QuotientVectorBundle (σ → M k) where
  top p := tensor (pencil (M.row a p)) ⊤ ⊔ tensor ⊤ (pencil (M.row b p))
  bot p := tensor (⊤ : Submodule k (Fin 2 → k)) (pencil (M.row b p))
  top_bundle := (QuotientVectorBundle.quot (rowBundle k a)).mul_bundle (.quot (rowBundle k b))
  bot_bundle := .tensor (.const ⊤) (rowBundle k b)
  le _ := le_sup_right

theorem cls_opposite (a b : σ → GaussianInt) : (opposite k a b).cls = Vect.L k (-square a + square b) := by
  rw [Vect.L_add, ← cls_sub_row, ← cls_quot_row, Vect.cls_mul]
  have o (A : Submodule k (Fin 2 × Fin 2 → k)) : A.map (actₗ k (1 : Matrix _ _ k)) = A := by ext; simp
  have e p : ((QuotientVectorBundle.sub (rowBundle k a)).mul (.quot (rowBundle k b))).bot p = tensor (pencil (M.row a p)) ⊤ ⊓ tensor ⊤ (pencil (M.row b p)) := by
    ext; simp [QuotientVectorBundle.bot_tensor]
  refine (QuotientVectorBundle.cls_eq_of_onto (A := .mul ..) 1 (fun _ => by rw [o]) (fun _ => by rw [o, e]; exact inf_le_right) ?_).symm
  have h := (opposite k a b).finrank_eq 0
  have h' := ((QuotientVectorBundle.sub (rowBundle k a)).mul (.quot (rowBundle k b))).finrank_eq 0
  have := finrank_sup_add_finrank_inf_eq (tensor (pencil (M.row a (0 : σ → M k))) ⊤) (tensor ⊤ (pencil (M.row b 0)))
  rw [e] at h'; dsimp only at h h'; omega

variable (k) in
theorem exists_injects (a b : σ → GaussianInt) (n : ℕ) : ∃ B : QuotientVectorBundle (σ → M k), (∀ p, B.top p = ⊤) ∧
    B.cls = 4 * Vect.L k (square ((2 - n ^ 2 : ℤ) • a + (2 + n ^ 2 : ℤ) • b)) ∧ Injects (opposite k ((2 * n) • a) ((2 * n) • b)) B := by
  set c := (2 - n ^ 2 : ℤ) • a + (2 + n ^ 2 : ℤ) • b
  let Q := QuotientVectorBundle.quot (rowBundle k c)
  have e : ((Q.add Q).add (Q.add Q)).cls = 4 * Vect.L k (square c) := by simp only [← Vect.cls_add, Q, cls_quot_row]; ring
  let N := square c - 4 • square (a + b)
  refine ⟨_, fun _ => by ext; simp [Q], e, .trans (B := (2 * Vect.L k N).out) (.of_exact (z := Vect.L k (N + n ^ 4 • square (b - a))) ?_)
    (.of_exact (z := Vect.L k (square c + 4 • square (a + b)) * 2) ?_)⟩
  · rw [cls_opposite, Vect.cls_out]; convert Vect.exact_pencil (k := k) N (b - a) (n ^ 4) using 2
    refine Herm.ext' fun j l => ?_; simp [N, c]; ring
  · rw [e, Vect.cls_out]; convert (Vect.exact_pencil (k := k) (square c) (a + b) 4).mul 2 using 1 <;> ring

end GaussianFoundations.Points.Construction
