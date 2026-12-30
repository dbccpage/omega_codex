import Gln.Motives.AbelianVarieties.Shtukas.Count.Mean
import Gln.Motives.AbelianVarieties.Shtukas.Chart.Entropy
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Count
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Real Equiv
variable {X Z Γ Ω Ω' : Type} [AddCommGroup X]

structure Dither (q : Setoid X) (B : ℕ) (η : ℝ) (k : ℕ) (K : ℝ) where
  E : Type
  [finite : Finite E]
  [nonempty : Nonempty E]
  v : E → X
  rounding₂ : X → X
  turn : X → Fin B → Perm E
  reading : IsEquipartitionReading₂ q
  bad (x) (b : Fin B) : ({e | v (turn x b e) + b.1 • x ≠ v e + b.1 • rounding₂ x}.ncard : ℝ) ≤ η * Nat.card E
  count : (Set.range rounding₂).ncard ≤ exp K
  ncardClassesLe₂ (y) : (Quotient.mk q '' {z | ∃ a a' e e', q a a' ∧ z = y + (a - a') + (v e - v e')}).ncard ≤ k

attribute [instance] Dither.finite Dither.nonempty

@[simps] def slide (g : Z → X) : Perm (Z × X) where
  toFun x := (x.1, x.2 + g x.1)
  invFun x := (x.1, x.2 - g x.1)
  left_inv _ := by simp
  right_inv _ := by simp

def moved (S : System) (g : Perm Ω) (y : S.Flag Ω) : ℝ := dist (S.move g y) y

variable {N S : System} [Finite Ω] [Nonempty Ω] [Finite X] [Finite Z] [Nonempty Z] [Finite Γ] [Nonempty Γ]

theorem moved_le {f : Perm Ω} (g h : Perm Ω) (e : ∀ x, f x = h (g x)) (y : S.Flag Ω) :
    moved S f y ≤ moved S g y + moved S h y := by
  obtain rfl : f = g.trans h := Equiv.ext e
  rw [moved, ← S.move_move, moved, ← S.dist_move h (S.move g y)]
  exact dist_triangle ..

theorem moved_symm (g : Perm Ω) (y : S.Flag Ω) : moved S g.symm y = moved S g y := by
  rw [moved, moved, ← S.dist_move g.symm (S.move g y), S.move_symm_move, dist_comm]

theorem moved_move (e : Ω ≃ Ω') (g : Perm Ω) {g' : Perm Ω'} (h : ∀ x, g' (e x) = e (g x)) (y : S.Flag Ω) :
    moved S g' (S.move e y) = moved S g y := by
  rw [moved, S.move_move, show e.trans g' = g.trans e from Equiv.ext h, ← S.move_move, S.dist_move, moved]

theorem moved_add_whole_le₂ (g : Perm Ω) (y : S.Flag Ω) (b : ℝ) : moved S g (y + S.whole Ω b) ≤ moved S g y := by
  rw [moved, S.move_add₃, S.move_whole]
  exact (dist_coneAdd_le₂ ..).trans (by simp [moved])

theorem moved_slide_comp (e : Γ ≃ Z) (g : Z → X) (y : S.Flag Γ) (w : S.Flag X) :
    moved S (slide g) (S.oplus (S.move e y) w) = moved S (slide (g ∘ e)) (S.oplus y w) := by
  rw [← moved_move (e.prodCongr (.refl X)) (slide (g ∘ e)) (g' := slide g) fun _ => rfl, S.move_oplus, S.move_refl]

theorem moved_slide_snd (hS : S.Exact) (g : Z → X) (y : S.Flag Γ) (z : S.Flag Z) (w : S.Flag X) :
    moved S (slide fun x : Γ × Z => g x.2) (S.oplus (S.oplus y z) w) = moved S (slide g) (S.oplus z w) := by
  rw [← moved_move (prodAssoc Γ Z X) _ (g' := (Equiv.refl Γ).prodCongr (slide g)) fun _ => rfl, S.oplus_assoc _ _ hS,
    moved, S.move_oplus, S.move_refl, S.dist_oplus_right _ _ _ hS, moved]

theorem moved_slide_fst (hS : S.Exact) (g : Z → X) (y : S.Flag Γ) (z : S.Flag Z) (w : S.Flag X) :
    moved S (slide fun x : Z × Γ => g x.1) (S.oplus (S.oplus z y) w) = moved S (slide g) (S.oplus z w) := by
  rw [← S.oplus_comm y z, moved_slide_comp]
  exact moved_slide_snd hS ..

variable {B k : ℕ} {η : ℝ}

theorem Dither.moved_le {q : Setoid X} {K : ℝ} (D : Dither q B η k K) {p : Setoid Z} (hp : IsEquipartitionReading₂ p) {g : Z → X}
    (h : ∀ z z', p z z' → ∃ e e', g z' - g z = D.v e - D.v e') :
    moved N (slide g) (N.oplus (N.read p) (N.read q)) ≤ 10000 * √(2 * log k) := by
  have r := hp.prod D.reading
  let f (x : Z × X) := (Quotient.mk p x.1, Quotient.mk q x.2)
  have e : p.prod q = Setoid.ker f := Setoid.ext fun _ _ => by simp only [Setoid.ker_def, f, Prod.mk.injEq, Quotient.eq]; rfl
  rw [moved, N.oplus_read hp D.reading, N.move_read _ r]
  rw [e] at r ⊢
  refine N.dist_read_le_sqrt_log_of_entropy_eq₂ (f := f ∘ (slide g).symm) (r.comap _) r (ent_comap (Setoid.ker f) _) fun x => ?_
  refine le_trans ((Set.ncard_le_ncard ?_).trans (Set.ncard_image_le (f := Prod.mk (Quotient.mk p x.1))))
    (D.ncardClassesLe₂ (x.2 - g x.1))
  rintro _ ⟨y, m, rfl⟩
  obtain ⟨a, b⟩ := Prod.ext_iff.1 m
  obtain ⟨u, u', c⟩ := h _ _ (Quotient.exact a)
  exact ⟨_, ⟨y.2 - g y.1, ⟨_, _, u, u', Quotient.exact b, by rw [← c]; abel⟩, rfl⟩, Prod.ext a.symm rfl⟩

theorem dist_move_read {r : Setoid Ω} (h : IsEquipartitionReading₂ r) {V : ℝ} (hV : ent r ≤ V) (h0 : 0 ≤ η) (g g' : Perm Ω)
    (rare : ({x | ¬ r (g x) (g' x)}.ncard : ℝ) ≤ η * Nat.card Ω) :
    dist (N.move g.symm (N.read r)) (N.move g'.symm (N.read r)) ≤ 10000 * √(2 * (η * V + 3 * √η)) := by
  have e (g : Perm Ω) : Setoid.ker (fun x => Quotient.mk r (g x)) = r.comap g := Setoid.ext fun _ _ => Quotient.eq
  have := N.dist_read_fano (e g ▸ h.comap g) (e g' ▸ h.comap g') id (m := Nat.card (Quotient r)) (δ := η)
    (fun _ => Set.ncard_le_card _) (by simpa [Quotient.eq] using rare)
  rw [e, e, ent_comap, ent_comap, add_sub_cancel_right, ← h.ent_eq] at this
  rw [N.move_read _ h, N.move_read _ h]
  exact this.trans (by gcongr)

variable {α : Type} [Fintype α] {μ : α → ℝ} {Ψ : Rule N S α} {q : α → Setoid X} {K : α → ℝ}

theorem IsMean.moved_le (h : IsMean μ Ψ) (D : ∀ a, Dither (q a) B η k (K a)) {p : α → Setoid Z}
    (hp : ∀ a, IsEquipartitionReading₂ (p a)) {g : Z → X} (hg : ∀ a z z', p a z z' → ∃ e e', g z' - g z = (D a).v e - (D a).v e') :
    moved S (slide g) (S.oplus (Ψ Z fun a => N.read (p a)) (Ψ X fun a => N.read (q a))) ≤ 10000 * √(2 * log k) := by
  rw [moved, ← h.oplus, ← h.move]
  exact h.dist_le fun a => (D a).moved_le (hp a) (hg a)

theorem IsMean.moved_translation (h : IsMean μ Ψ) (hS : S.Exact) (D : ∀ a, Dither (q a) B η k (K a))
    {p : α → Setoid Γ} (hp : ∀ a, IsEquipartitionReading₂ (p a)) {g : Γ → X}
    (hg : ∀ a z z', p a z z' → ∃ e e', g z' - g z = (D a).v e - (D a).v e') (W : Perm (Γ × Z)) (f : Z → X)
    (hW : ∀ x, g (W x).1 = g x.1 + f x.2) (f' : Ω → X) (u : ℝ) :
    moved S (slide fun x : Ω × Z => f' x.1 + f x.2)
        (S.oplus (S.oplus 0 (S.whole Z (-u))) (Ψ X fun a => (N.read (q a) + N.whole X (-1)))) ≤
      2 * moved S W (S.oplus (Ψ Γ fun a => N.read (p a)) (S.whole Z (1 - u))) + 30000 * √(2 * log k) := by
  have a := h.moved_le D hp hg
  have b := h.moved_le D (p := fun _ => ⊥) (fun _ => isReading_bot) (g := f') fun a z z' (e : z = z') =>
    ⟨Classical.arbitrary _, Classical.arbitrary _, by simp [e]⟩
  rw [N.read_bot, h.const_whole] at b
  rw [h.mean_add_whole₂ fun a => by simp [N.pair_read_whole _ (D a).reading]]
  generalize (Ψ Γ fun a => N.read (p a)) = Θ at a ⊢
  generalize (Ψ X fun a => N.read (q a)) = Θ' at a b ⊢
  rw [← moved_slide_fst hS _ (S.whole Z (1 - u))] at a b
  set Y := S.oplus (S.oplus Θ (S.whole Z (1 - u))) Θ'
  let A : Perm ((Γ × Z) × X) := W.prodCongr (.refl X)
  have c : moved S A Y = moved S W (S.oplus Θ (S.whole Z (1 - u))) := by
    rw [moved, S.move_oplus, S.move_refl, S.dist_oplus_left _ _ _ hS, moved]
  have c1 := Count.moved_le (f := A.trans (slide fun x : Γ × Z => g x.1)) A (slide fun x : Γ × Z => g x.1) (fun _ => rfl) Y
  have c2 := Count.moved_le (f := slide fun x => g (W x).1) (A.trans (slide fun x : Γ × Z => g x.1)) A.symm
    (fun _ => by simp [A]) Y
  have c3 := Count.moved_le (f := slide fun x : Γ × Z => f x.2) (slide fun x => g (W x).1)
    (slide fun x : Γ × Z => g x.1).symm (fun _ => by simp [hW]; abel) Y
  have c4 := Count.moved_le (f := slide fun x : Ω × Z => f' x.1 + f x.2) (slide fun x : Ω × Z => f' x.1)
    (slide fun x : Ω × Z => f x.2) (fun _ => by simp [add_assoc])
    (S.oplus (S.oplus (S.whole Ω 1) (S.whole Z (1 - u))) Θ')
  rw [moved_symm] at c2 c3
  rw [moved_slide_snd hS] at c3 c4
  have c5 := (moved_add_whole_le₂ _ _ (-1)).trans c4
  rw [← S.oplus_whole, ← S.oplus_whole, S.oplus_add_oplus₃ _ _ _ _ hS, S.oplus_add_oplus₃ _ _ _ _ hS, S.whole_add_whole₂, S.whole_add_whole₂,
    add_neg_cancel, S.whole_zero, show 1 - u + -1 = -u by ring] at c5
  linarith

end ShtukaTheory.Count
