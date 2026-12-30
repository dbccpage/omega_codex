import Gln.GaussianModel.SteinbergForms.Theta.Value

noncomputable section
namespace SteinbergForms.Theta
open GaussianFoundations Maass Lin.Sub

variable {K : Lin} [Tensor K] [Complete K] {J A α β : Type} [Finite α] [Finite β] {g : ℕ} {c r t t' w η m : ℝ}

namespace Config
variable {C : Config K J} {p : α → J} {q : β → J} {Y : α → K.Sub Unit} {Z : β → K.Sub Unit} {X : K.Sub Unit}

theorem Off.span_le_iff (o : C.Off Y) (x : On C.sitesᶜ X) (j) : (C.comap (Option.elim · j p)).span Y ≤ X ↔ (C.comap p).sol Y ≤ C.ker j ⊔ X :=
  (Off.span_le (c := C.comap _) o x).trans (sup_le_iff.trans (and_iff_left le_sup_left))

theorem span_le_mark (a : α) {j} (l : C.ker (p a) ≤ C.ker j) : (C.comap (Option.elim · j p)).span Y ≤ Y a := by
  obtain ⟨g, o⟩ := C.exists_off Y
  rw [← span_move _ _ g, move_comap, o.span_le_iff (o a)]; exact (sol_le _ Y a).trans (sup_le_sup_right ((perm g).mono l) _)

theorem le_of_implies (h : ∀ b, (C.comap (Option.elim · (q b) p)).span Y ≤ Z b) :
    (C.comap p).count Y ≤ (C.comap q).count Z ∧ ∀ j, (C.comap (Option.elim · j p)).span Y ≤ (C.comap (Option.elim · j q)).span Z := by
  obtain ⟨g, o⟩ := C.exists_off (Sum.elim Y Z)
  have y : (C.move g).Off Y := fun a => o (.inl a)
  have z : (C.move g).Off Z := fun a => o (.inr a)
  have l := (((C.move g).comap q).le_sol (Y := Z)).2 fun b => (y.span_le_iff (z b) _).1 ((span_move (C.comap _) ..).trans_le (h b))
  refine ⟨(count_eq_move (c := C.comap p) y).trans_le ((rk_mono l).trans (count_eq_move (c := C.comap q) z).ge), fun j => ?_⟩
  have s := ((C.move g).comap (Option.elim · j q)).on_span z
  rw [← span_move _ Y g, ← span_move _ Z g]; exact (y.span_le_iff s j).2 (l.trans ((z.span_le_iff s j).1 le_rfl))

def Determines (C : Config K α) : Prop := (C.count fun _ => ⊥) = 0

theorem Determines.excess_solutions_le_of_forall {C : Config K β} (d : C.Determines) (o : C.Off Z) (x : On C.sitesᶜ X) (h : ∀ b, exc (Z b) X ≤ r) : exc (C.sol Z) X ≤ r := by
  classical
  have := Fintype.ofFinite β
  have key (s : Finset β) : exc (C.sol Z) (s.inf C.ker ⊔ X) ≤ (1 - rk (s.inf C.ker)) * r := by
    induction s using Finset.induction with
    | empty => simp [excess_eq_rank_sub_rank_inf₂]
    | insert b s _ ih =>
      have n := (On _).finsetInf (s := s) fun b _ => C.on b
      rw [Finset.inf_insert]; generalize s.inf C.ker = N at n ih
      have e : C.ker b ⊓ N ⊔ X = (C.ker b ⊔ X) ⊓ (N ⊔ X) := by
        simpa only [sup_comm X] using sup_inf_indep (On.indep_compl (C.on b) x).symm (On.indep_compl n x).symm
      have u := (On _).sup (o b) x
      have l := excess_mono₃ (inf_le_inf_right (N ⊔ X) ((C.sol_le Z b).trans (sup_le_sup_left (le_sup_left (b := X)) _))) (le_refl (C.ker b ⊓ N ⊔ X))
      rw [excess_of_ge₂ (e.trans_le (inf_le_inf_right _ (sup_le_sup_left (le_sup_right (a := Z b)) _)))] at l
      have a := rk_sup_add_inf (C.ker b ⊔ (Z b ⊔ X)) (N ⊔ X)
      rw [sup_sup_sup_comm, sup_right_idem, (On.indep_compl ((On _).sup (C.on b) n) u).rk_sup, (On.indep_compl (C.on b) u).rk_sup, (On.indep_compl n x).rk_sup,
        eq_sub_of_add_eq (rk_sup_add_inf (C.ker b) N)] at a
      have k := mul_le_mul_of_nonneg_left (h b) (sub_nonneg.2 (rk_mono (inf_le_right (a := C.ker b) (b := N))))
      rw [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_of_le_right (sup_le_sup_right inf_le_right X), (On.indep_compl ((On _).inf (C.on b) n) x).rk_sup] at l
      rw [exc] at k; rw [excess_eq_rank_sub_rank_inf₂] at ih ⊢; linarith
  have z : Finset.univ.inf C.ker = ⊥ := .trans (by ext; simp) (rk_eq_zero.1 ((count_eq fun _ => (On _).bot).symm.trans d))
  simpa [z, rk_bot] using key .univ

theorem Determines.count_le {C : Config K β} (d : C.Determines) (h : ∀ b, rk (Z b) ≤ r) : C.count Z ≤ r := by
  obtain ⟨g, o⟩ := C.exists_off Z
  simpa [count_eq_move o] using excess_solutions_le_of_forall (r := r) ((count_move ..).trans d) o (On _).bot (by simpa)

theorem Determines.count_le_add [Fintype α] (d : (C.comap p).Determines) (d' : (C.comap q).Determines) (h : ∀ b, exc (Z b) X ≤ r) (mass : ∀ a, 1 - rk (C.ker (p a)) ≤ m) :
    (C.comap (Sum.elim p q)).count (Sum.elim Y Z) ≤ r + m * ∑ a, rk (X ⊓ Y a) := by
  obtain ⟨g, o⟩ := C.exists_off (Option.elim · X (Sum.elim Y Z))
  let D := C.move g
  have x : On D.sitesᶜ X := o none
  have y a : On D.sitesᶜ (Y a) := o (some (.inl a))
  have l : (D.comap (Sum.elim p q)).sol (Sum.elim Y Z) ⊓ X ≤ (D.comap p).sol fun a => X ⊓ Y a := (le_sol _).2 fun a =>
    (sup_inf_indep (On.indep_compl (D.on (p a)) x) (On.indep_compl (D.on _) (y a))).ge.trans'
      (le_inf (inf_le_right.trans le_sup_right) (inf_le_left.trans ((D.comap (Sum.elim p q)).sol_le (Sum.elim Y Z) (.inl a))))
  have a := (rk_mono l).trans ((count_eq_move (c := C.comap p) fun a => (On _).inf x (y a)).ge.trans (C.count_comap_le_add p p _ fun _ => ⊥))
  have b := (excess_mono₃ (((D.comap q).le_sol (Y := Z)).2 fun b => (D.comap (Sum.elim p q)).sol_le (Sum.elim Y Z) (.inr b)) le_rfl).trans
    (excess_solutions_le_of_forall (C := (C.comap q).move g) ((count_move ..).trans d') (fun b => o (some (.inr b))) x h)
  simp only [excess_self₃, excess_bot₂, zero_add, show (C.comap p).count (fun _ => ⊥) = 0 from d] at a
  replace a := a.trans (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (mass a) (rk_nonneg _))
  rw [excess_eq_rank_sub_rank_inf₂] at b; rw [count_eq_move (g := g) fun a => o (some a), Finset.mul_sum]; exact (sub_le_iff_le_add.1 b).trans (add_le_add le_rfl a)

end Config

structure Family.Fills (x : Family K A) (g : ℕ) (c : ℝ) : Prop where
  regular (p : Pattern K A) : p.Regular x g c
  rk_span_le {α : Type} [Finite α] {w w' δ η : ℝ} : 0 < w → 0 < η → η ≤ c * δ → w + 5 * δ ≤ w' → ∀ (a : A) (p : α → A × ℝ) Y,
    ((w' - w - 4 * δ) / w') ^ g * rk (((x w).comap (Option.elim · (a, η) p)).span Y) ≤ ((x w').comap fun k => ((p k).1, (p k).2 - 2 * η)).count Y

def Family.Pulls (x x' : Family K A) (m : A → A) (C : ℝ) : Prop := ∀ {α : Type} [Finite α] {w w' : ℝ}, 0 < w → C * w < w' → ∀ (p : Option α → A × ℝ) Y,
  ((x' w).comap fun k => (m (p k).1, (p k).2)).span Y ≤ ((x w').comap p).span Y

namespace Pattern
variable (p : Pattern K A) {x x₁ x₂ : Family K A} {s : β → A}

def probed (a : A) : Pattern K A := { p with probe := a }

def conds (t : ℝ) (k : Fin p.n) : A × ℝ := (p.site k, p.order k - t)

theorem step_le_span (h : x.Fills g c) (e : 0 < η) (l : 3 * η < c * t) (a) :
    (p.probed a).step x t ≤ ((x (p.degree + 2 * t)).comap (Option.elim · (a, η) (p.conds (2 * t)))).span p.mark ∧
    ((x (p.degree + 2 * t)).comap (Option.elim · (a, 3 * η) (p.conds (2 * t)))).span p.mark ≤ (p.probed a).step x (3 * t) :=
  have r := h.regular (p.probed a)
  have : 0 < t := pos_of_mul_pos_right (by linarith) r.pos.le
  ⟨(r.fills_step (t := 2 * t) e (by linarith)).le_span (r.mass_pos (by positivity) e (by linarith)), r.span_le_step (s := 2 * t) (by positivity) (by positivity) (by linarith)⟩

variable (h : x.Fills g c) (e : 0 < η) (l : 3 * η < c * t)
include h e l

theorem count_le_of_steps (d : ((x (p.degree + 2 * t)).comap fun b => (s b, 3 * η)).Determines) (k : ∀ b, rk ((p.probed (s b)).step x (3 * t)) ≤ r) :
    ((x (p.degree + 2 * t)).comap (p.conds (2 * t))).count p.mark ≤ r := (Config.le_of_implies fun b => (p.step_le_span h e l (s b)).2).1.trans (d.count_le k)

theorem rk_sup_le (h₁ : x₁.Fills g c) (h₂ : x₂.Fills g c) {m₁ m₂ : A → A} {C M : ℝ} (p₁ : x.Pulls x₁ m₁ C) (p₂ : x.Pulls x₂ m₂ C) (small : t ≤ w)
    (big : C * (p.degree + 2 * t) < w) (six : 6 ≤ M) (d : ((x (M * w)).comap fun b => (s b, η)).Determines)
    (k : ∀ b, rk ((p.probed (m₁ (s b))).step x₁ (3 * t) ⊔ (p.probed (m₂ (s b))).step x₂ (3 * t)) ≤ r) (a) :
    (1 - 5 / M) ^ g * rk ((p.probed (m₁ a)).step x₁ t ⊔ (p.probed (m₂ a)).step x₂ t) ≤ r := by
  have c0 := (h.regular p).pos
  have t0 : 0 < t := pos_of_mul_pos_right (by linarith) c0.le
  have w0 := t0.trans_le small
  have key {x' : Family K A} (h' : x'.Fills g c) {m} (q : x.Pulls x' m C) {Z : β → K.Sub Unit} (z : ∀ b, (p.probed (m (s b))).step x' (3 * t) ≤ Z b) :
      (p.probed (m a)).step x' t ≤ ((x w).comap (Option.elim · (a, η) fun b => (s b, 3 * η))).span Z := by
    refine (p.step_le_span h' e l _).1.trans (((Config.le_of_implies fun b => (p.step_le_span h' e l _).2.trans (z b)).2 _).trans ?_)
    refine le_of_eq_of_le ?_ (q (by linarith [p.degree_pos]) big (Option.elim · (a, η) fun b => (s b, 3 * η)) Z)
    congr 2; funext k; cases k <;> rfl
  refine le_trans ?_ ((h.rk_span_le (δ := w) (w' := M * w) w0 e (by nlinarith) (by nlinarith) a (fun b => (s b, 3 * η)) _).trans (by convert d.count_le k; ring))
  rw [show (M * w - w - 4 * w) / (M * w) = 1 - 5 / M by field]
  exact mul_le_mul_of_nonneg_left (rk_mono (sup_le (key h₁ p₁ fun _ => le_sup_left) (key h₂ p₂ fun _ => le_sup_right)))
    (pow_nonneg (sub_nonneg.2 (div_le_one_of_le₀ (by linarith) (by linarith))) _)

theorem rk_step_le (small : 2 * t ≤ p.degree) (d : ((x (7 * p.degree)).comap (p.conds (2 * t + 2 * η))).Determines)
    (d' : ((x (7 * p.degree)).comap fun b => (s b, η)).Determines) (mass : ∀ k, 1 - rk ((x (7 * p.degree)).ker (p.conds (2 * t + 2 * η) k)) ≤ m) {X : K.Sub Unit}
    (k : ∀ b, exc ((p.probed (s b)).step x (3 * t)) X ≤ r) (a) : (1 / 7) ^ g * rk ((p.probed a).step x t) ≤ r + m * ∑ k, rk (X ⊓ p.mark k) := by
  have c0 := (h.regular p).pos
  have t0 : 0 < t := pos_of_mul_pos_right (by linarith) c0.le
  have := p.degree_pos
  have i := (p.step_le_span h e l a).1.trans <| (Config.le_of_implies (q := Sum.elim (p.conds (2 * t)) fun b => (s b, 3 * η))
    (Z := Sum.elim p.mark fun b => (p.probed (s b)).step x (3 * t)) (Sum.forall.2 ⟨fun k => Config.span_le_mark k le_rfl, fun b => (p.step_le_span h e l _).2⟩)).2 _
  refine le_trans ?_ (le_trans (h.rk_span_le (w := p.degree + 2 * t) (δ := p.degree) (w' := 7 * p.degree) (by positivity) e (by nlinarith) (by linarith) a
    (Sum.elim (p.conds (2 * t)) fun b => (s b, 3 * η)) (Sum.elim p.mark fun b => (p.probed (s b)).step x (3 * t)))
    (le_of_eq_of_le (by congr 2; funext k; cases k <;> simp [conds] <;> ring) (d.count_le_add (Y := p.mark) d' k mass)))
  have : 1 / 7 ≤ (7 * p.degree - (p.degree + 2 * t) - 4 * p.degree) / (7 * p.degree) := by field_simp; linarith
  grw [← this, i]; exact rk_nonneg _

end SteinbergForms.Theta.Pattern
