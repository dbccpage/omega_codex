import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.NewtonSeries.Convergence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.Basic
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Projector.Frames
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Resonant.HarishChandra.DerivativeDecomposition

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Series

open Infinity Newton
open Capelli (Weights HasCharacter HasParameters HasGLCommutators traceless capAt extend envelope special)
open Tail (commute_apply special_apply rightDer)
open Thom (W W_nice good)
open True.ResonantSeries (Scheme PartialSumsConverge IsStable)
open Leaf (isGL_rightD rightD_comm)
open scoped MatrixGroups

variable {n k N r : ℕ} {κ : Type} {σ u : ℝ}

theorem pair_mem {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B] (S : Subalgebra ℂ (A × B)) {L : Fin n → Fin n → A} {M} (g : HasGLCommutators (traceless L))
    (h : HasGLCommutators (traceless M)) (off : ∀ a b, a ≠ b → (L a b, M a b) ∈ S) (a b) : (traceless L a b, traceless M a b) ∈ S := by
  replace off {a b} (ne : a ≠ b) : (traceless L a b, traceless M a b) ∈ S := by simpa [traceless, Capelli.less_apply, ne] using off a b ne
  obtain ne | rfl := ne_or_eq a b
  · exact off ne
  have diff (b) : (traceless L a a - traceless L b b, traceless M a a - traceless M b b) ∈ S := by
    obtain rfl | ne := eq_or_ne a b
    · simp only [sub_self]; exact S.zero_mem
    simpa [g b a a b, h b a a b] using sub_mem (mul_mem (off ne.symm) (off ne)) (mul_mem (off ne) (off ne.symm))
  convert S.smul_mem (sum_mem (t := .univ) fun b _ => diff b) (n : ℂ)⁻¹ <;>
    simp [traceless, Capelli.less_apply, Prod.fst_sum, Prod.snd_sum, smul_sub, ← Nat.cast_smul_eq_nsmul ℂ, -nsmul_eq_mul, a.pos.ne']

def intertwinedPairs (k : ℕ) : Subalgebra ℂ (FormOperator (k + 2) × Module.End ℂ (Weights (k + 2))) where
  carrier := {p | ∀ f, p.1 (W f) = W (p.2 f)}
  mul_mem' {p _} a b f := (congrArg p.1 (b f)).trans (a _)
  add_mem' a b f := by simp [a f, b f]
  algebraMap_mem' c f := by simp

theorem rightD_rightF_mem_twins (e a b) : (rightD e a b, rightF e a b) ∈ intertwinedPairs k :=
  pair_mem (intertwinedPairs k) (isGL_rightD e) (isGL_rightF e) (fun _ _ ne f => (Tail.W_der e ne.symm f).symm) a b

theorem source_character {μ : Fin (k + 2) → ℂ} {e} {f : Weights (k + 2)} (h : HasParameters (rightF e) μ f) {B} (s : B ∈ special _) : HasParameters (rightD e) μ (B (W f)) := fun c => by
  have m := Capelli.capAt_mem (L := .of fun a b => (rightD e a b, rightF e a b)) (intertwinedPairs k) (rightD_rightF_mem_twins e) c f
  rw [← AlgHom.fst_apply ℂ, ← AlgHom.snd_apply ℂ, Capelli.capAt_map, Capelli.capAt_map] at m
  have k : Commute B _ := Capelli.capAt_mem (L := rightD e) (.centralizer ℂ {B}) (fun a b _ m => m ▸ (rightD_comm s e a b).symm) c B rfl
  rw [← B.map_smul, ← W.map_smul, ← h c]
  exact (commute_apply k.symm _).trans (congrArg B m)

variable {μ : Bool → Fin (k + 2) → ℂ} {F : κ → Weights (k + 2)}

theorem isSource (h : IsCoef σ μ N F) (o : 0 ≤ σ) {A} (a : A ∈ ops _) (g : A ∈ good (k + 2) 0) {L : Set ℂ} (l : IsCompact L) (z : ∀ b ∈ L, b ≠ 0) :
    IsSource σ μ N fun i : κ × L => extend i.2 (A (W (F i.1))) := by
  obtain ⟨⟨_, m⟩, -, C, c⟩ := And.intro (harish_moderate (n := k + 2) o) (W_nice.bdd (h.bdd [] (by simp)))
  have e (γ : SL(k + 2, ℂ)) (b V) : right γ (extend b (A V)) = extend b (A (right γ V)) := commute_apply ((Capelli.right_extend γ b).mul_right (right_ops γ a)) V
  have leaf (f) := True.ResonantSeries.Derived.leaf (f := f) ⟨A, a, g, rfl⟩
  have s (b : L) := mul_mem (Capelli.extend_special (z b b.2)) g.1.1
  have inside (i) : W (F i) ∈ within _ C := fun x m l => by
    rw [show F i = Tail.shiftW 1 (F i) from Weights.ext fun g h => by rw [Tail.shiftW, Weights.of_apply h]; exact congrArg _ (Matrix.mul_one (.of g)).symm]
    exact c (i, 1) x m (l.trans_le ((pi_norm_le_iff_of_nonneg (Thom.rho_nonneg x)).2 fun a =>
      (norm_mul_le_of_le (Newton.norm_le_len _ a.1) (Newton.norm_le_len (βC · x) a.2)).trans_eq (mul_comm _ _)))
  replace inside (i : κ × L) := extend_within (diffOps_within (ops_le a) _ (inside i.1)) (z _ i.2.2)
  refine ⟨fun i => Capelli.extend_slides (z _ i.2.2) (leaf _).1, fun _ => Capelli.extend_degree (leaf _).2, ⟨_, inside⟩,
    fun i e => source_character (h.char i.1 e) (s i.2), fun D len => ?_⟩
  have pass (b : L) (f) : (D.map fun q => rightD q.1 q.2.1 q.2.2).prod (extend b (A (W f))) = extend b (A (W (rights D f))) := by
    clear len
    induction D with
    | nil => rfl
    | cons q D ih =>
      simp only [rights, List.map_cons, List.prod_cons, Module.End.mul_apply, ih]
      exact (commute_apply (rightD_comm (s b) ..) _).trans (congrArg (fun V => extend b (A V)) (rightD_rightF_mem_twins q.1 q.2.1 q.2.2 _))
  have b := (W_nice.bdd (h.bdd D len)).1
  simp only [Tail.W_shift, pass] at b ⊢
  have all (i : κ × L) : extend i.2 (A (W (rights D (F i.1)))) ∈ within _ _ := pass i.2 (F i.1) ▸ diffOps_within (list_prod_mem (List.forall_mem_map.2 fun q _ =>
    sub_mem (Thom.R_diffOps _ _ _) (ite_mem.2 ⟨fun _ => Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun _ _ => Thom.R_diffOps _ _ _) _, fun _ => zero_mem _⟩))) _ (inside i)
  exact m.tame all ((Capelli.bdd_extend ((b.op (ops_le a)).reindex fun a : (_ × L) × _ => (a.1.1, a.2)) l z (·.1.2.2)).congr fun a x _ => by rw [e])

structure Works (σ : ℝ) (μ : Bool → Fin (k + 2) → ℂ) (N : ℕ) (u : ℝ) (r : ℕ) (π : Scheme (k + 2)) : Prop where
  special (j) : π.op j ∈ special _
  settles {κ : Type} {V : κ → Forms (k + 2)} : IsSource σ μ N V → PartialSumsConverge r u fun j i => π.op j (V i)

theorem exists_works (h : Projects σ μ) (m : σ ∈ Set.Ico 0 4⁻¹) : ∃ u < (2⁻¹ : ℝ), ∃ N, ∀ r, ∃ π, Works σ μ N u r π := by
  obtain ⟨Q, one, ε, p, N, h⟩ := h
  obtain ⟨δ, p, l⟩ := exists_between (lt_min p (sub_pos.2 m.2))
  rw [lt_min_iff] at l
  refine ⟨2⁻¹ - δ, by linarith, N, fun r => (exists_settles (t := 4 * σ) k r one (by linarith [m.1]) p (by linarith) l.1.le).imp fun π g =>
    ⟨g.1, fun v => g.2 (fun B b M => ?_) v.slides v.degree v.within.choose_spec (h v)⟩⟩
  obtain ⟨⟨C, a⟩, D, -, b⟩ := And.intro (v.tame [] (by simp) B b M) (harish_le_xi k m.1 (by linarith) M)
  refine ⟨|C| * D, fun i x hx s => (a i x hx s).trans ?_⟩
  obtain ⟨-, -, c, d, -⟩ := Polar.size_parts s
  exact (mul_le_mul (le_abs_self C) (b x.1 ⟨hx.2, c, d⟩) harish_nonneg (abs_nonneg _)).trans_eq (mul_assoc ..).symm

variable (σ μ N u) in
def HasDerivativeLossCost (q : ℕ) (F : κ → Weights (k + 2)) : Prop := ∀ r π, Works σ μ N u (r + q) π → ∀ A ∈ ops _, A ∈ good (k + 2) 0 → ∀ L : Set ℂ, IsCompact L → (∀ b ∈ L, b ≠ 0) →
  PartialSumsConverge r u fun j (i : κ × L) => π.op j (extend i.2 (A (W (F i.1))))

theorem HasDerivativeLossCost.mono {p q} (h : HasDerivativeLossCost N σ u μ p F) (l : p ≤ q) : HasDerivativeLossCost N σ u μ q F := fun r π w => h r π ⟨w.1, fun v => (w.2 v).mono (by omega)⟩

variable (σ μ N u κ) in
def served : Submodule ℂ (κ → Weights (k + 2)) where
  carrier := {F | ∀ D ∈ envelope _, ∃ q, HasDerivativeLossCost N σ u μ q fun i => D (F i)}
  zero_mem' _ _ := ⟨0, by rintro r π - A - - L - -; constructor <;> exact fun _ _ _ _ => ⟨0, by simp⟩⟩
  add_mem' a b D m := by
    obtain ⟨⟨p, a⟩, q, b⟩ := And.intro (a D m) (b D m)
    refine ⟨max p q, fun r π w A o g L l z => ?_⟩
    simpa only [Pi.add_apply, map_add] using (a.mono le_sup_left r π w A o g L l z).add (b.mono le_sup_right r π w A o g L l z)
  smul_mem' c _ a D m := (a D m).imp fun _ a r π w A o g L l z => by simpa only [Pi.smul_apply, map_smul] using (a r π w A o g L l z).smul c

theorem mem_served (h : IsCoef σ μ N F) (o : 0 ≤ σ) : F ∈ served N κ σ u μ := fun _ m => ⟨0, fun _ _ w _ a g _ l z => w.2 (isSource (h.left m) o a g l z)⟩

theorem HasDerivativeLossCost.right {q} (h : HasDerivativeLossCost N σ u μ q F) (e) {a b} (ne : a ≠ b) : HasDerivativeLossCost N σ u μ (1 + q) fun i => rightDer e a b (F i) := fun r π w A o g L l z => by
  have (j) (c : L) (f) : π.op j (extend c (A (W (rightDer e a b f)))) = (Capelli.weyl e).R a b (π.op j (extend c (A (W f)))) := by
    rw [Tail.W_der e ne, special_apply (Capelli.ops_le_special o) e ne, special_apply (Capelli.extend_special (z c c.2)) e ne, special_apply (w.1 j) e ne]
  simp only [this]
  exact (h (r + 1) π (by rwa [add_assoc]) A o g L l z).right e ne

theorem served_stable : IsStable (served N κ σ u μ) := by
  refine @True.ResonantSeries.isStable_of _ _ (served N κ σ u μ) (fun e F a b ne h D m => ?_) fun e F h D m => ?_
  · have c (f) : D (rightDer e a b f) = rightDer e a b (D f) := LinearMap.congr_fun (commute_envelope (fun e' i j => (isField_right e a b).commute (isField_left e' i j)
      fun _ g => by ext; exact mul_left_comm ..) m).symm.eq f
    simp only [c]
    exact ⟨_, (h D m).choose_spec.right e ne⟩
  have (f : Weights (k + 2)) : True.ResonantSeries.rightDerivAlong e True.ResonantSeries.one f = (∑ a, Capelli.leftDer e a a : Module.End ℂ _) f := Weights.ext fun g m => by
    rw [True.ResonantSeries.rightDeriv_apply_eq_wirt m, True.ResonantSeries.times_one, wirtinger_left_eq_sum m e f 1 (one_mul _).symm]; simp [Matrix.one_apply, apply_ite (tw e)]
  simpa only [this, Module.End.mul_apply] using h (D * ∑ a, Capelli.leftDer e a a) (mul_mem m (Subalgebra.sum_mem _ fun a _ => leftDer_mem e a a))

end FormsAsCovers.Summit.Tempered.Series
