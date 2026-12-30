import Gln.GaussianModel.Varieties.Descent.Ultrapower.GenericKernel
import Gln.GaussianModel.Varieties.Relation.GenericSurjectivity

namespace GaussianVarieties.Return
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Marked Omega Germs TensorProduct
open RamanujanBound (IsHard)
open Fintype (card)

variable {S : Blocks} {F F' R J K α : Type} [OpField F] [Algebra Qbar F] [OpField F'] [Algebra Qbar F'] [OpField R] [Algebra Qbar R] [Fintype K] [Fintype α]
  {γ : Germs F R} {γ' : Germs F' R} {W W₁ : Problem S F α}

variable (γ) in
theorem exists_hom {V V' : Ultrafilter ℕ} {p} (t : Tendsto p V' V) : ∃ φ : (γ.ultra V).Hom (γ.ultra V'), ∀ x, φ.emb (UltraPower.mk V x) = UltraPower.mk V' (x <| p ·) := by
  refine ⟨⟨⟨UltraPower.reindex p t, fun _ => UltraPower.reindex_mk _⟩, fun k => Nat.pair (p k.unpair.1) k.unpair.2, tendsto_iff_eventually.2 fun _ h => ?_, by simp [ultra],
    (isFieldProd_ultraPower V).surjective.forall.2 fun x => ?_⟩, UltraPower.reindex_mk⟩
  · exact eventually_iterated.2 (by simpa using t.eventually (eventually_iterated.1 h))
  · refine (congrArg _ (UltraPower.reindex_mk _)).trans ((γ.ultra_emb V' (x <| p ·) _ fun _ => γ.mk_lift _).trans
      (.symm ((congrArg _ (γ.ultra_emb V x _ fun _ => γ.mk_lift _)).trans ((UltraPower.reindex_mk _).trans (congrArg (UltraPower.mk _) ?_)))))
    ext; simp

variable (φ : γ.Hom γ')

theorem regular_map {a} (r : γ.RegularFrom a W) : γ'.RegularFrom a (W.map φ.emb) := ⟨r.1.image _, by simpa using r.2⟩

theorem model_map {V V' : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] [∀ i, AddCommGroup (V' i)] [∀ i, Module R (V' i)] {w w' c f}
    {x : ∀ i, Marked R R J (V i)} {y : ∀ i, Marked R R J (V' i)} [∀ i, FinDim R (x i).top] [∀ i, FinDim R (y i).top] (m : γ.IsModel w x c f)
    (near : ∀ ε > 0, ∀ᶠ i in γ'.filter, ∀ Q : Conds J R Unit, |(y i).dim Q / w' i - (x (φ.index i)).dim Q / w (φ.index i)| ≤ ε) : γ'.IsModel w' y c (φ.emb <| f ·) := by
  refine ⟨m.1, fun s ε p => isNear_iff.2 (eventually_forall_of_seq fun v => ?_)⟩
  have t := Marked.tendsto_pair γ'.filter s v fun i => γ.stage f (φ.index i)
  simp only [show ∀ x, UltraPower.mk _ _ = _ from φ.mk_lift] at t
  filter_upwards [φ.tendsto.eventually (isNear_iff.1 (m.2 s (ε / 3) (by simpa))), near (ε / 3) (by simpa),
    ((t.sub (γ'.tendsto_pair s v (φ.emb <| f ·))).const_mul c).abs.eventually_le_const (u := ε / 3) (by simpa)] with i a b c
  replace a := a (v i); replace b := b (.ofTuple s (v i) fun _ => 1)
  rw [rdim_solve_eq_dim] at a ⊢; grind

variable [DecidableEq α] {steps : List (ℕ × ℝ)}

theorem like_smoothed (c : W.Countable) (θ : R →ₐ[Qbar] R) (all : ∀ s ∈ steps, S.room ≤ s.1) :
    γ'.Like θ S.room (steps.length + 1) (γ'.smoothed (W.map φ.emb) θ steps) fun i => γ.smoothed W θ steps (φ.index i) := by
  induction steps with
  | cons s steps ih =>
    obtain ⟨a, b⟩ := ih (by grind)
    simp only [smoothed, List.foldr_cons, ← φ.n_eq] at a b ⊢
    exact ⟨a.Ω (all s (by simp)) s.2, b.Ω (all s (by simp)) s.2⟩
  | nil =>
    have key (a ε) (p : 0 < ε) : ∀ᶠ i in γ'.filter, letI A := solutions (γ'.n i) θ (γ'.chosenLift (W.map φ.emb) i); letI B := solutions (γ.n (φ.index i)) θ (γ.chosenLift W (φ.index i))
        error A B (Matrix.map 1 θ) (γ'.round a i) ≤ ε * S.volume (γ'.n i) ^ 1 ∧ error B A (Matrix.map 1 θ) (γ'.round a i) ≤ ε * S.volume (γ'.n i) ^ 1 := by
      obtain ⟨s, x, y⟩ := ((Lifts.errors (γ := γ) (m := fun w : W => w.1.1) (c := (·.1.2)) (P := γ.chosenLift W) (by simpa using lifts_honest_of_countable c) (fun _ _ => γ.mk_lift _) θ a (div_pos p three_pos)).and
        (Lifts.errors (γ := γ') (m := fun w : W => w.1.1) (c := (φ.emb <| ·.1.2 ·)) (P := γ'.chosenLift (W.map φ.emb))
          ((congrArg (γ'.Lifts · (γ'.chosenLift (W.map φ.emb))) (Set.image_eq_range (Prod.map id (φ.emb ∘ ·)) W)).mp (lifts_honest_of_countable (c.image _))) (fun _ _ => φ.mk_lift _) θ a (div_pos p three_pos))).exists
      filter_upwards [φ.tendsto.eventually x, y] with i x y
      unfold Germs.round un at x y ⊢
      rw [← φ.n_eq] at x ⊢
      rw [Matrix.map_one _ (map_zero θ) (map_one θ), ← Matrix.one_mul 1]
      exact ⟨(error_mul _ _).trans ((add_le_add (mul_le_mul_of_nonneg_left y.1 zero_le_two) x.2).trans_eq (by ring)),
        (error_mul _ _).trans ((add_le_add (mul_le_mul_of_nonneg_left x.1 zero_le_two) y.2).trans_eq (by ring))⟩
    exact ⟨⟨fun _ => (1 : Matrix α α R), fun a _ ε p => (key a ε p).mono fun _ => And.left⟩, fun _ => (1 : Matrix α α R), fun a _ ε p => (key a ε p).mono fun _ => And.right⟩

def Same (N : ℕ) (W : Problem S F α) (N' : ℕ) (W' : Problem S F' α) : Prop := ∀ t : ℤ, S.room ≤ t → ∀ ε > 0, ∀ᶠ i in γ'.filter, ∀ {κ : Type} [Fintype κ],
  ∀ A ≤ rows S R κ (S.degree (γ'.n i) t), (∀ c, ∀ v ∈ A, (v · * spare c ⊗ₜ 1) ∈ A) → |N' * γ'.inside W' i A - N * γ.inside W (φ.index i) A| ≤ card κ * (ε * S.volume (γ'.n i))

theorem same_smoothed [IsHard (lin R)] {N N' W'} (h : γ.IsSmoothed S.room W steps N W₁) (k : γ'.IsSmoothed S.room (W.map φ.emb) steps N' W') (c : W.Countable)
    (all : ∀ s ∈ steps, S.room ≤ s.1) : Same φ N W₁ N' W' := fun t high ε pos => by
  filter_upwards [φ.tendsto.eventually ((h.built.like _).inside high (half_pos pos)), ((k.built.like _).trans (like_smoothed φ c _ all)).inside high (half_pos pos)] with i x y κ _ A le st
  rw [← φ.n_eq] at x
  replace x := abs_le.1 (x A le st); replace y := abs_le.1 (y A le st)
  refine abs_le.2 ⟨?_, ?_⟩ <;> refine le_of_mul_le_mul_left ?_ (pow_pos (γ'.volume_pos S i) steps.length)
  · linear_combination x.2 + y.1
  · linear_combination x.1 + y.2

variable {c : ℝ} {f : Option S.Spot → F} {B : Heart.Bundle R S.width}

variable (γ B) in
abbrev IsSource := γ.IsModel (γ.scale S) fun i => boxed (γ.n i) (γ.lifted (∅ : Problem S F (Fin 2)) i) B 0

variable (γ) in
theorem eventually_source [IsHard (lin F)] [γ.HasSections] (l : 2 * S.room ≤ B.tw 1) : ∀ᶠ c in atTop, ∃ f, IsSource (S := S) γ B c f :=
  (((lifts_honest_of_countable Set.countable_empty).tight.copy od).isRational_sheaf (by omega) (e := B.tw 0) (B.cx.maps 0).cast).eventually_isModel

theorem source_map (m : IsSource γ B c f) : IsSource γ' B c (φ.emb <| f ·) :=
  model_map φ m fun ε p => .of_forall fun i Q => (abs_eq_zero.2 (sub_eq_zero.2 (congrArg₂ (fun n P => (boxed n P B 0).dim Q / (card (turn S.width n).μ * S.volume n))
    (φ.n_eq i) ((γ'.lifted_empty i).trans (γ.lifted_empty _).symm)))).trans_le p.le

variable {W' : K → Problem S F' α} (h : γ.Setting fun _ : Unit => W) (h' : γ'.Setting W') (eq : h'.B = h.B)
include eq

theorem target_map {p k N N'} {η : ℝ} (pos : 0 < η) (same : Same φ N W N' (W' k)) (twist : h'.b = h.b) (a : ‖h.e p ()‖ = η * N) (b : ∀ x : K → ℝ, ∑ j, ‖h'.e p j‖ * x j = η * N' * x k)
    (m : γ.IsModel (γ.scale S) (h.target p) c f) : γ'.IsModel (γ'.scale S) (h'.target p) c (φ.emb <| f ·) := model_map φ m fun ε p => by
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt p (η * card (h.B.mid.cx.V 1))
  filter_upwards [same (h.B.mid.tw 1 + h.b) (by have := h.high; omega) δ p] with i same Q
  rw [h.dim_target, h'.dim_target, b, Fintype.sum_unique, a, eq, twist, scale, scale, ← φ.n_eq, ← sub_div, add_sub_add_left_eq_sub, mul_assoc, mul_assoc, ← mul_sub, abs_div, abs_mul,
    abs_of_pos pos, abs_of_pos (γ'.scale_pos S i), div_le_iff₀ (γ'.scale_pos S i)]
  grw [same _ ((graded_solved Q).le _) ((graded_solved Q).stable _), ← lt.le]
  simp [scale]; linarith

end GaussianVarieties.Return
