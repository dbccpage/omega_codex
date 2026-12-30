import Gln.GaussianModel.Foundations.Theta.MarkedLine.DifferentialOperators
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.MarkedLine.Hermite

noncomputable section
open GaussianFoundations GaussianFoundations.Theta GaussianFoundations.Theta.Jet
namespace LanglandsGroupTheory.AnyScale.Jet
open Polynomial Finset
open scoped Nat Classical
variable {K : Type} [Field K] {k m D M : ℕ} {a b c z : K} {p : K[X]}

section
variable {A : Module.End K K[X]}

end

variable [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L} {f g : Pol 𝓜} {A B : Ops K}

def Triangular (a b : K) (A : Ops K) : Prop := ∀ n l p, (X - C a) ^ l ∣ p → (X - C b) ^ l ∣ A.val n p

theorem Triangular.trans (h : Triangular a b A) (h' : Triangular b c B) : Triangular a c (B * A) := fun n l p e => h' n l _ (h n l p e)
theorem triangular_times (Q : Polys K) : Triangular a a (times Q) := fun _ _ _ h => h.mul_left _

theorem triangular_aff (h : a + c * b = z) : Triangular z b (aff a c) := by
  rintro n l _ ⟨p, rfl⟩
  rw [aff_val, mul_comp, pow_comp]
  exact (pow_dvd_pow_of_dvd ⟨C c, by simp [← h]; ring⟩ _).mul_right _

theorem triangular_proj (j) : Triangular (0 : K) 0 (proj j) := fun n l p => by simp +contextual [X_pow_dvd_iff, proj_apply]

theorem smul_mult (h : ∀ n p, (X - C b) ^ (m * size n) ∣ A.val n p) (f : Pol 𝓜) : A • f ∈ mult (T b ^ m) :=
  (mult_iff_jet one_ne_zero).2 fun k e => by
    rw [← mul_smul]; refine smul_val_zero (fun n p q => X_pow_dvd_iff.1 ?_ _ (index_lt e q)) f
    simpa using triangular_aff (a := b) (c := 1) (b := 0) (by simp) n _ _ (h n p)

def diff (A : Ops K) (k : ℕ) : Ops K := ⟨fun n => diffOp (A.val n) (k * size n), fun h => by
  simp only [diffOp_apply]
  exact .sum (.blocks k) fun e l hl => .sum (.blocks k) fun e' j hj =>
    (((TamePoly.pow X (hl.comp e')).op A).mul (.pow _ hj)).part.mul ((((h.comp e).deriv hl).comp e').deriv hj)⟩

theorem diff_val (n) : (diff A k).val n = diffOp (A.val n) (k * size n) := rfl

theorem diff_below (h : f ∈ below D) : diff A k • f ∈ below (D + k) :=
  smul_below (fun n i e => by rw [diff_val]; exact natDegree_diffOp.trans_lt (by simp; linarith)) h

theorem diff_sub (h : Triangular 0 0 A) (k) (f : Pol 𝓜) : diff A k • f - A • f ∈ mult (T (0 : K) ^ k) := by
  rw [← sub_smul]; refine smul_mult (fun n p => ?_) f
  rw [C_0, sub_zero]; exact dvd_diffOp_sub (A := A.val n) (by simpa using h n)

theorem diff_mult (h : Triangular 0 0 A) (k) (e : f ∈ mult (T b ^ m)) : diff A k • f ∈ mult (T b ^ (m - k)) := by
  obtain ⟨g, rfl⟩ := mem_mult.1 e
  rw [← times_smul, ← mul_smul]; refine smul_mult (fun n p => ?_) g
  rw [Nat.sub_mul, Ops.mul_val, diff_val, times_val, T_pow_val]; exact dvd_diffOp (by simpa using h n) (dvd_mul_right ..)

def Reach (a : K) (f : Pol 𝓜) (b : K) (g : Pol 𝓜) : Prop := ∃ A : Ops K, Triangular a b A ∧ A • f = g

theorem Reach.refl (a : K) (f : Pol 𝓜) : Reach a f a f := ⟨1, fun _ _ _ h => h, one_smul ..⟩
theorem Reach.op (h : Reach a f b g) (e : Triangular b c A) : Reach a f c (A • g) :=
  h.elim fun _ h => ⟨_, h.1.trans e, by rw [mul_smul, h.2]⟩
theorem Reach.smul (h : Reach a f b g) (Q : Polys K) : Reach a f b (Q • g) := h.op (triangular_times Q)
theorem Reach.aff (h : Reach a f b g) (c : K) : Reach a f 0 (aff b c • g) := h.op (triangular_aff (by simp))
theorem Reach.back (h : Reach a f 0 g) (b c : K) : Reach a f b (back b c • g) := h.op (triangular_aff (by ring))

def sols (X : Line 𝓜) (m : ℕ) : Submodule (Polys K) (Pol 𝓜) := ⨅ b, obeys (X.mark b) b m

theorem mem_sols {X : Line 𝓜} : f ∈ sols X m ↔ ∀ b, f ∈ obeys (X.mark b) b m := Submodule.mem_iInf _

theorem exists_section {X : Line 𝓜} (ha : a ∈ X.unmarkedPoints₃) (hf : f ∈ sols X m) (hD : f ∈ below D) (h : Reach a f a g) (k : ℕ) :
    ∃ s ∈ sols X m, s ∈ below (D + k * #X.pts) ∧ s - g ∈ mult (T a ^ k) ∧ ∀ b ∈ X.pts.erase a, s ∈ mult (T b ^ k) := by
  obtain ⟨A, hA, rfl⟩ := h
  obtain ⟨ha, top⟩ := X.mem_unmarkedPoints₃.1 ha
  obtain ⟨U, -, hU⟩ := exists_inv (isCoprime_van (notMem_erase a X.pts) k) k
  let B := aff a 1 * (times U * (A * back a 1))
  have hB : Triangular 0 0 B := (((triangular_aff (by ring)).trans hA).trans (triangular_times U)).trans (triangular_aff (by simp))
  refine ⟨van (X.pts.erase a) k • back a 1 • diff B k • aff a 1 • f, mem_sols.2 fun b => ?_, ?_, solve hU ?_, fun b e => van_mult e ..⟩
  · by_cases e : b ∈ X.pts.erase a; swap
    · rw [show X.mark b = ⊤ by by_cases z : b = a; exacts [z ▸ top, X.mark_eq_top (by simpa [z] using e)]]; exact obeys_top
    simp only [← times_smul, ← mul_smul]
    refine smul_obeys (fun g h => ?_) (mem_sols.1 hf b)
    simp only [mul_smul, times_smul]
    have : back a 1 • diff B k • aff a 1 • g ∈ mult (T b ^ (m - k)) := aff_mult (z := b - a) (by ring) (diff_mult hB k (aff_mult (by ring) h))
    obtain ⟨s, z⟩ := mem_mult.1 this
    rw [← z, smul_smul, ← van_erase e, mul_right_comm, ← pow_add]
    exact mult_of_dvd ((pow_dvd_pow _ (by omega)).mul_right _) _
  · exact van_below.2 (below_mono (aff_below (diff_below (aff_below hD _ _)) _ _) (by rw [← card_erase_add_one ha, mul_add_one]; omega))
  · have : back a 1 • _ ∈ mult (T a ^ k) := aff_mult (by ring) (diff_sub hB k (aff a 1 • f))
    simpa only [B, smul_sub, mul_smul, back_aff one_ne_zero, times_smul] using this

end LanglandsGroupTheory.AnyScale.Jet
