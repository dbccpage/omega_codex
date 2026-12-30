import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.HarishChandraWeight
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.CapelliOperators

noncomputable section

namespace FormsAsCovers.Summit.Tempered

open Infinity Finset Newton
open Capelli hiding Q word
open Thom (Bdd Bdd₀)
open Tail (shiftW)
open scoped MatrixGroups ContDiff

variable {n N N' : ℕ} {κ ι : Type} {σ : ℝ} {μ : Bool → Fin n → ℂ} {u v : κ → Weights n} {D : Module.End ℂ (Weights n)} {w : Mat n → ℝ}

theorem bdd_envelope {w : κ → ℝ} (h : Bdd (invertibles n) w (u ·)) (m : D ∈ envelope n) : Bdd (invertibles n) w fun i => D (u i) := by
  induction m using Algebra.adjoin_induction generalizing u with
  | algebraMap c => exact (Bdd.const isOpen_det fun _ _ => contDiffAt_const (c := c)).smul h
  | add _ _ _ _ a b => exact (a h).add (b h)
  | mul _ _ _ _ a b => exact a (b h)
  | mem _ m =>
    obtain ⟨e, a, b, rfl⟩ := m
    have c (c : ℂ) := Bdd.const (ι := κ) (isOpen_det (n := n)) fun _ _ => contDiffAt_const (c := c)
    exact ((c _).smul ((h.along (.const isOpen_det (f := leftField a b) fun _ _ => by unfold leftField; fun_prop)).sub ((c _).smul
      (h.along (.const isOpen_det (f := (Complex.I • leftField a b ·)) fun _ _ => by unfold leftField; fun_prop))))).congr fun _ _ m => leftDer_apply m ..

theorem bdd_of_envelope {w : κ → ℝ} (h : ∀ D ∈ envelope n, ∀ K, IsCompact K → K ⊆ invertibles n → ∃ C ≥ 0, ∀ i, ∀ g ∈ K, ‖D (u i) g‖ ≤ C * |w i|) :
    Bdd (invertibles n) w (u ·) := fun k => by
  induction k generalizing u with
  | zero => exact ⟨isOpen_det, fun i _ => (u i).smooth, h 1 (one_mem _)⟩
  | succ k ih =>
    refine ⟨⟨isOpen_det, fun i _ => (u i).smooth, h 1 (one_mem _)⟩, fun v => ?_⟩
    have s (e a b) (g) (h : g ∈ invertibles n) : ContDiffAt ℝ ∞ (fun g : Mat n => tw e (∑ l, v a l * (Matrix.of g)⁻¹ l b)) g :=
      (contDiff_tw e).contDiffAt.comp g (.sum fun l _ => contDiffAt_const.mul (ContDiffAt.comp (g := invEntryCoef l b)
        (f := fun g : Mat n => ((g, 1, 0) : Point n)) g ((invEntryCoef l b).smooth _ ⟨fun z => one_ne_zero (congrFun z l), h⟩) (by fun_prop)))
    refine (Thom.BoundedUpToOrder.sum isOpen_det univ fun (a : Bool × Fin n × Fin n) _ => .bilin (.mul ℝ ℂ) (Bdd.const isOpen_det (s a.1 a.2.1 a.2.2) k)
      (ih (u := fun i => leftDer a.1 a.2.1 a.2.2 (u i)) fun D m => h _ (mul_mem m (leftDer_mem _ _ _)))).congr fun i g m => ?_
    simp only [fderiv_eq_wirtinger_add, wirtinger_left_eq_sum (v := v) m _ _ _ (Matrix.nonsing_inv_mul_cancel_right (.of g) (.of v) (Ne.isUnit m)).symm, Fintype.sum_prod_type, Fintype.sum_bool]
    exact add_comm ..

def Below (w : Mat n → ℝ) (u : κ → Weights n) : Prop := ∀ M, ∃ C ≥ 0, ∀ i, ∀ g ∈ boundedDeterminantSet n M, ‖u i g‖ ≤ C * w g

theorem shiftW_eq (γ : SL(n, ℂ)) (f : Weights n) : shiftW γ f = Capelli.translate 1 γ.toGL f :=
  Weights.ext fun g m => (Weights.of_apply m).trans (by rw [translate_apply, Units.val_one, one_mul]; rfl)

theorem bdd_iff_below [NeZero n] (m : IsModerate N w) :
    Bdd (invertibles n) (fun a : κ × SL(n, ℂ) => w (a.2 · ·)) (fun a => ⇑(shiftW a.2 (u a.1))) ↔ ∀ D ∈ envelope n, Below w fun i => D (u i) := by
  have comm {D} (m : D ∈ envelope n) (γ f) {g} (h : g ∈ invertibles n) : D (shiftW γ f) g = D f (times g (γ · ·)) := by
    rw [shiftW_eq, ← Module.End.mul_apply, ← (envelope_translate m _).eq, Module.End.mul_apply, ← shiftW_eq]; exact Weights.of_apply h
  refine ⟨fun h D mem M => ?_, fun h => bdd_of_envelope fun D mem K c sub => ?_⟩
  · obtain ⟨S, sub, c, split⟩ := exists_isCompact_forall_boundedDeterminantSet n M
    obtain ⟨⟨A, pA, a⟩, B, pB, b⟩ := And.intro ((bdd_envelope h mem).base.le S c sub) (m.compact c sub)
    refine ⟨A * B, by positivity, fun i g mg => ?_⟩
    obtain ⟨γ, ⟨h, mh, e⟩, h', mh', e'⟩ := split g mg
    replace a := a (i, γ) h mh
    grw [comm mem _ _ (sub mh), e, abs_of_nonneg (m.nonneg _), ← e', b h' mh' g mg.1] at a; linarith
  obtain ⟨M, inside⟩ := exists_subset_slab_of_isCompact c sub
  obtain ⟨⟨A, pA, a⟩, B, pB, b⟩ := And.intro (h D mem M) (m.compact c sub)
  refine ⟨A * B, by positivity, fun ⟨i, γ⟩ g mg => ?_⟩
  have det : (Matrix.of (times g (γ · ·))).det = (Matrix.of g).det := (Matrix.det_mul (.of g) γ.1).trans (by simp)
  grw [comm mem _ _ (sub mg), a i _ (by simpa only [boundedDeterminantSet, invertibles, Set.mem_ofPred, det] using inside mg), b g mg _ (γ.2.trans_ne one_ne_zero), ← le_abs_self, mul_assoc]

@[simp] theorem rights_nil : rights (n := n) [] = 1 := rfl

@[simp] theorem rights_cons (q L) : rights (n := n) (q :: L) = rightF q.1 q.2.1 q.2.2 * rights L := rfl

theorem rights_append (L L') : rights (n := n) (L ++ L') = rights L * rights L' := by simp [rights]

theorem commute_rights (h : ∀ e a b, Commute D (rightF e a b)) (L) : Commute D (rights L) := .list_prod_right _ _ (List.forall_mem_map.2 fun _ _ => h ..)

theorem isCoef_iff [NeZero n] (o : 0 ≤ σ) : IsCoef σ μ N u ↔
    (∀ i, HasCharacter μ (u i)) ∧ ∀ L : List _, L.length ≤ N → ∀ D ∈ envelope n, Below (harish σ) fun i => D (rights L (u i)) := by
  simp only [hasCharacter_iff, ← bdd_iff_below (harish_moderate o).choose_spec]; exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

variable (n) in
def rightAlg : Subalgebra ℂ (Module.End ℂ (Weights n)) := Algebra.adjoin ℂ {B | ∃ e a b, rightF e a b = B}

theorem rightF_mem (e) (a b : Fin n) : rightF e a b ∈ rightAlg n := Algebra.subset_adjoin ⟨e, a, b, rfl⟩

theorem commute_rightAlg {B} (h : ∀ e a b, Commute D (rightF e a b)) (m : B ∈ rightAlg n) : Commute D B :=
  Algebra.commute_of_mem_adjoin_of_forall_mem_commute m (by rintro _ ⟨e, a, b, rfl⟩; apply h)

theorem hasCharacter_of_commute {f} (h : HasCharacter μ f) (c : ∀ e c, Commute (capAt (leftFunDerivation e) c) D) : HasCharacter μ (D f) := fun e z =>
  (LinearMap.congr_fun (c e z).eq f).trans ((congrArg D (h e z)).trans (map_smul ..))

theorem hasCharacter_left {f} (h : HasCharacter μ f) (c : ∀ e a b, Commute D (rightF e a b)) : HasCharacter μ (D f) :=
  hasCharacter_of_commute h fun e z => capAt_rightF (n := n) e z ▸ (commute_rightAlg c (capAt_mem _ (rightF_mem e) z)).symm

theorem hasCharacter_right {f} (h : HasCharacter μ f) (m : D ∈ rightAlg n) : HasCharacter μ (D f) :=
  hasCharacter_of_commute h fun e z => commute_rightAlg (commute_rightF (capAt_envelope e z)) m

namespace IsCoef

theorem of_character (c : ∀ i, HasCharacter μ (u i)) (b : ∀ L : List _, L.length ≤ N →
    Bdd (invertibles n) (fun a : κ × SL(n, ℂ) => harish σ (a.2 · ·)) fun a => ⇑(shiftW a.2 (rights L (u a.1)))) : IsCoef σ μ N u := ⟨fun i => hasCharacter_iff.1 (c i), b⟩

theorem zero : IsCoef σ μ N fun _ : κ => 0 := ⟨fun _ _ _ => by simp, fun _ _ => (Bdd.zero isOpen_det).congr (by simp [shiftW_eq])⟩

variable (h : IsCoef σ μ N u)
include h

theorem character (i) : HasCharacter μ (u i) := hasCharacter_iff.2 (h.char i)

theorem mono (l : N' ≤ N) : IsCoef σ μ N' u := ⟨h.1, fun L k => h.2 L (k.trans l)⟩

theorem comp (j : ι → κ) : IsCoef σ μ N fun i => u (j i) := ⟨fun _ => h.1 _, fun L k => (h.2 L k).reindex (Prod.map j id)⟩

theorem add (k : IsCoef σ μ N v) : IsCoef σ μ N fun i => u i + v i :=
  ⟨fun i e c => by rw [smul_add, h.1, k.1, smul_add], fun L l => ((h.2 L l).add (k.2 L l)).congr (by simp [shiftW_eq])⟩

theorem smul {c : κ → ℂ} {B} (l : ∀ i, ‖c i‖ ≤ B) : IsCoef σ μ N fun i => c i • u i := by
  refine ⟨fun i e z => by rw [smul_comm, h.1, smul_comm], fun L k => (Bdd.smul (c := fun a _ => c a.1) ?_ (h.2 L k)).congr (by simp [shiftW_eq])⟩
  exact (Bdd.const (f := Prod.fst) (isOpen_univ.prod isOpen_det) fun _ _ => contDiffAt_fst).slice isOpen_det (isCompact_closedBall 0 B) (by simp)
    (t := fun a : κ × SL(n, ℂ) => c a.1) (by simpa using l ·.1)

theorem const_smul (c : ℂ) : IsCoef σ μ N fun i => c • u i := h.smul fun _ => le_rfl

theorem left (m : D ∈ envelope n) : IsCoef σ μ N fun i => D (u i) :=
  of_character (fun i => hasCharacter_left (h.character i) (commute_rightF m)) fun L l => (bdd_envelope (h.2 L l) m).congr fun a g _ => by
    simp only [shiftW_eq]; exact congr($(((envelope_translate m _).mul_left (commute_rights (commute_rightF m) L).symm).eq) (u a.1) g)

theorem words (L) (l : N' + L.length ≤ N) : IsCoef σ μ N' fun i => rights L (u i) :=
  of_character (fun i => hasCharacter_right (h.character i) (list_prod_mem (List.forall_mem_map.2 fun _ _ => rightF_mem _ _ _))) fun L' k => by
    simpa [rights_append] using h.2 (L' ++ L) (by simp; omega)

theorem right (e a b) (l : N' < N := by omega) : IsCoef σ μ N' fun i => rightF e a b (u i) := h.words [(e, a, b)] l

theorem translate {t : κ → GL (Fin n) ℂ} {S} (c : IsCompact S) (sub : S ⊆ invertibles n) (m : ∀ i, Matrix.of.symm (t i).1 ∈ S) :
    IsCoef σ μ N fun i => Capelli.translate (t i) 1 (u i) :=
  of_character (fun i => hasCharacter_left (h.character i) (translate_rightF _)) fun L l =>
    ((h.2 L l).move (Φ := fun z : Mat n × Mat n => times z.1 z.2) isOpen_det isOpen_det (fun _ _ => by unfold times; fun_prop)
      (fun z m => (Matrix.det_mul (.of z.1) (.of z.2)).trans_ne (mul_ne_zero m.1 m.2)) c sub (m ·.1)).congr fun a g _ => by
        rw [← Module.End.mul_apply, ← (commute_rights (translate_rightF _) L).eq]
        simp [shiftW_eq, translate_apply, of_times, mul_assoc]

theorem below [NeZero n] (o : 0 ≤ σ) : Below (harish σ) u := ((isCoef_iff o).1 h).2 [] (by simp) 1 (one_mem _)

end IsCoef

theorem IsCoef.sum (s : Finset ι) {u : ι → κ → Weights n} (h : ∀ a ∈ s, IsCoef σ μ N (u a)) : IsCoef σ μ N fun i => ∑ a ∈ s, u a i := by
  simpa only [Finset.sum_fn] using sum_induction u (IsCoef σ μ N) (fun _ _ => .add) .zero h

variable (σ μ) in
def finiteOrder : Subalgebra ℂ (Module.End ℂ (Weights n)) where
  carrier := {D | ∀ N, ∃ N', ∀ {κ : Type} {u : κ → Weights n}, IsCoef σ μ N' u → IsCoef σ μ N fun i => D (u i)}
  algebraMap_mem' c N := ⟨N, (·.const_smul c)⟩
  add_mem' a b N := let ⟨i, a⟩ := a N; let ⟨j, b⟩ := b N; ⟨i + j, fun h => (a (h.mono (by simp))).add (b (h.mono (by simp)))⟩
  mul_mem' a b N := let ⟨i, a⟩ := a N; let ⟨j, b⟩ := b i; ⟨j, fun h => a (b h)⟩

theorem envelope_le : envelope n ≤ finiteOrder σ μ := fun _ m N => ⟨N, (·.left m)⟩

theorem rightAlg_le : rightAlg n ≤ finiteOrder σ μ := Algebra.adjoin_le (by rintro _ ⟨e, a, b, rfl⟩ N; exact ⟨N + 1, (·.right e a b)⟩)

theorem translate_mem (t : GL (Fin n) ℂ) : Capelli.translate t 1 ∈ finiteOrder σ μ := fun N =>
  ⟨N, fun h => h.translate (t := fun _ => t) isCompact_singleton (Set.singleton_subset_iff.2 t.det_ne_zero) fun _ => rfl⟩

end FormsAsCovers.Summit.Tempered
