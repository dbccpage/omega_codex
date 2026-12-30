import Gln.GaussianModel.TensorProducts.Polarisation.FormulaErrors
import Gln.GaussianModel.TensorProducts.Polarisation.FixedData
import Gln.GaussianModel.TensorProducts.LocalCalculus.Presentations

noncomputable section
namespace GaussianTensorProducts.Theory
open Grand.Limit Finset Polar

variable {I P ι : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R : ι → ℝ} {𝒯 : Theory R P} {B U ϑ : ι → P → ℝ} {S : ι → Set P}

variable (𝒯 B) in
structure IsBand : Prop where
  actual : 𝒯.Actual B
  vertical : 𝒯.Vertical B
  nonneg (i p) : 0 ≤ B i p

theorem IsBand.comp {κ : Type} (h : 𝒯.IsBand B) (e : κ → ι) : (𝒯.comp e).IsBand fun k => B (e k) := ⟨h.1.comp e, h.2.comp e, fun _ => h.3 _⟩

theorem IsBand.min (h : 𝒯.IsBand B) (a : 𝒯.Actual U) (z : ∀ i p, 0 ≤ U i p) : 𝒯.IsBand fun i p => min (U i p) (B i p) :=
  have o (i p) := le_min (z i p) (h.3 i p)
  have v := h.2.of_le fun i p _ => (abs_of_nonneg (o i p)).trans_le (min_le_right ..)
  ⟨a.min h.1 v, v, o⟩

theorem Slim.exists_isBand_near (h : 𝒯.Slim U) : ∃ B, 𝒯.IsBand B ∧ 𝒯.Near U B := let ⟨B, a, e, z⟩ := h.1.exists_nonneg h.3; ⟨B, ⟨a, h.2.near e.symm, z⟩, e⟩

theorem Formula.ever {φ} (h : 𝒯.Formula φ) (b : 𝒯.IsBand B) : ∃ Q, Bounded R Q ∧ 𝒯.Ever fun i r => IsFormula (B i) r.K (Q i) (φ i) := by
  induction h with
  | left => exact ⟨_, .const 1, .of_forall fun _ _ => .left⟩
  | right => exact ⟨_, .const 1, .of_forall fun _ _ => IsFormula.left.swap⟩
  | min_left a _ z => exact ⟨_, .const 3, (b.min a z).1.ever.mono fun i _ d => .cut d (z i) (b.3 i)⟩
  | min_right a _ z => exact ⟨_, .const 3, (b.min a z).1.ever.mono fun i _ d => (IsFormula.cut d (z i) (b.3 i)).swap⟩
  | add _ _ x y => obtain ⟨⟨_, p, x⟩, _, q, y⟩ := And.intro (x b) (y b); exact ⟨_, p.add q, (x.and y).mono fun _ _ h => h.1.add h.2⟩
  | const_mul _ c x => obtain ⟨_, p, x⟩ := x b; exact ⟨_, c.abs.mul p, x.mono fun _ _ h => h.smul _⟩
  | sum_finset c _ x =>
    obtain ⟨_, p, x⟩ := x (b.comp Sigma.fst)
    obtain ⟨M, p, -, l⟩ := p.exists_uniform Sigma.fst
    exact ⟨_, c.mul p, (x.terms c).mono fun i _ h => .sum fun a m => (h ⟨a, m⟩).le (le_of_abs_le (l ⟨i, a, m⟩))⟩

theorem Cert.ever {f} (h : 𝒯.Cert S ϑ f) (b : 𝒯.IsBand B) (m : ℕ) :
    ∃ Q, Bounded R Q ∧ 𝒯.Ever fun i r => Certified (𝒯.good i \ S i) (B i) r.K (ϑ i) (Q i) r.δ r.F m (f i) := by
  induction h with
  | smul _ c x => obtain ⟨_, p, x⟩ := x b; exact ⟨_, ((Bounded.const 1).max c.norm).mul p, x.mono fun _ _ h => h.smul _⟩
  | mul _ a x => obtain ⟨_, p, x⟩ := x b; exact ⟨_, p.add (.const 2), (x.and a.ever).mono fun _ _ h => h.1.mul h.2⟩
  | add _ _ x y => obtain ⟨⟨_, p, x⟩, _, q, y⟩ := And.intro (x b) (y b); exact ⟨_, p.add q, (x.and y).mono fun _ _ h => h.1.add h.2⟩
  | congr _ e x => exact (x b).imp fun _ => .imp_right (·.mono fun i _ h => h.congr (e i))
  | sum_finset c _ x =>
    obtain ⟨_, p, x⟩ := x (b.comp Sigma.fst)
    obtain ⟨M, p, -, l⟩ := p.exists_uniform Sigma.fst
    exact ⟨_, c.mul p, (x.terms c).mono fun i _ h => .sum fun a m => (h ⟨a, m⟩).le (le_of_abs_le (l ⟨i, a, m⟩))⟩
  | @term ι R Q δ 𝒯 S ϑ A e k l φ u f a z kills q d small =>
    obtain ⟨C, term⟩ := exists_term P k l m
    choose M bM f using fun j => (f j).ever b
    have bN := (Bounded.sum (s := univ) fun j _ => (bM j).abs).big
    have le (j i) : M j i ≤ big (∑ j, |M j i|) := (le_of_abs_le (single_le_sum (f := (|M · i|)) (by simp) (mem_univ j))).trans (le_big _)
    have one (i) := one_le_big (∑ j, |M j i|)
    obtain ⟨N, hN⟩ : ∃ N : ι → ℝ, ∀ i, big (∑ j, |M j i|) = N i := ⟨_, fun _ => rfl⟩
    simp only [hN] at bN le one
    have last : 𝒯.Ever fun i r => (∀ p, Q i * A i p = 0) ∧ e i = 1 ∨ ∃ Y, (fun p => Q i * A i p, Y) ∈ r.F ∧ Dominates r.K Y ∧ e i = cl Y := by
      obtain ⟨rfl, rfl⟩ | ⟨Y, y, rfl⟩ := kills
      exacts [.of_forall (by simp), ((y.mono (Below.refl.const_mul q)).ever.and y.1.ever).mono fun _ _ h => .inr ⟨_, h.1, h.2, rfl⟩]
    refine ⟨_, ((Bounded.const 1).max (bN.ofReal.pow (k + 1)).norm).mul (.const C),
      ((Ever.all f).and ((Ever.all fun j => (a j).ever.and (b.min (a j) (z j)).1.ever).and (last.and (.tolerance d)))).mono fun i r ⟨f, a, last, d⟩ => ?_⟩
    have pos := one_pos.trans_le (one i)
    have inv := abs_of_pos (inv_pos.2 pos)
    refine ((term (fun j => ((f j).smul (N i)⁻¹).le (by rw [inv]; exact inv_mul_le_one_of_le₀ (le j i) pos.le)) (fun j => ⟨z j i, a j⟩) last fun p m s x t y => ?_).smul _).congr
      fun W W' _ _ => ?_
    · have big : Q i * |A i p| + δ i * majorant p ≤ |Q i * A i p| + r.δ * majorant p := by
        have := majorant_pos p
        rw [abs_mul]; gcongr; exact le_abs_self _
      exact (small i p m.1 m.2 s x t y).imp (.imp fun j h => le_trans (by rw [abs_mul, inv]; exact mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (one i)))
        (h.trans big)) (.imp fun _ h => h.trans big)
    simp only [cl_mul, prod_smul, smul_mul_assoc, smul_smul]
    simp [pos.ne']

end GaussianTensorProducts.Theory
