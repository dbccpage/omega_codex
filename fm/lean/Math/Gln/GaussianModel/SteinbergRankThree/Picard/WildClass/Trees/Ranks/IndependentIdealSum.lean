import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Ranks.LinearGrowthAffine
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Weights
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.Splitting
import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.RegularModules.Main

noncomputable section

namespace SteinbergRankThree.Lam.Widths

open GaussianFoundations Maass RankTwoForms Half Finset Filter
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι κ : Type} [Fintype ι]
  (L : Label K (ι → Hs) (ι → Γ) (ι → G)) {ρ : σ → (ι → G) → (ι → Hs) → ℝ≥0} {r : κ → σ → (ι → G) → (ι → Hs) → ℝ≥0} {o w : ι → ℝ} {d : κ → ℕ}

def ideal (ρ : σ → (ι → G) → (ι → Hs) → ℝ≥0) (w : ι → ℝ) : L.Sub := L.T (.pi fun b => canonical (w b)) ((piWeight fun b => metric (w b)) * ρ)

def Independent (r : κ → σ → (ι → G) → (ι → Hs) → ℝ≥0) (d : κ → ℕ) : Prop := ∀ S E : Finset κ, (∀ c ∈ E, ∀ k ∈ S, k ≠ c ∧ d k ≤ d c) →
  ∀ᶠ w in atTop, ideal L (∏ k ∈ S, r k) w ⊓ ⨆ c ∈ E, ideal L (r c) w ≤ ⨆ c ∈ E, ideal L (r c * ∏ k ∈ S, r k) w

theorem ideal_mono {τ} (l : ρ ≤ τ) (w) : ideal L ρ w ≤ ideal L τ w :=
  inf_le_inf_left _ (Submodule.span_mono fun _ h => Cuts.Le.trans h (mul_le_mul_right l _))

variable [DecidableEq ι]

abbrev net (b : ι) : Net (ι → Hs) (ι → Γ) (ι → G) := .eval (fun _ => Hs) (fun _ => Γ) (fun _ => G) b (polarisation.net G)

def Regular (o : ι → ℝ) (M : (ι → ℝ) → L.Sub) : Prop :=
  ∀ w : ι → ℝ, (∀ b, o b < w b) → ∀ b, ((net b).scalars L.toCuts).Regular fun v => M (w + Pi.single b (2 * v))

theorem regular_ideal (h : Needs o ρ) : Regular L o (ideal L ρ) := fun w l b =>
  ((net b).regular L (h.isWide l) (h.keeps_mul w)).congr fun v p => by
    have e : ∀ᶠ i : σ in σ.𝒰, ∀ c, expo ((w + Pi.single b (2 * v) : ι → ℝ) c) i = expo (w c) i + if c = b then 2 * expo v i else 0 := by
      filter_upwards [scaledExponent_add (σ := σ) ((h.nonneg b).trans (l b).le) (add_nonneg p p), scaledExponent_add (σ := σ) p p] with i x y c
      by_cases n : c = b <;> simp [n, two_mul, x, y]
    refine L.T_eq_of_same (fun γ => e.mono fun i e => funext fun z => ?_) (e.mono fun i e g z => ?_)
    · change (∏ c, _ ^ _) * (_ ^ 6) ^ _ = ∏ c, _ ^ _
      simp only [e, mul_add, pow_add, prod_mul_distrib]; simp [-inv_pow, ← pow_mul, ← mul_assoc]
    · change (∏ c, _ ^ _) * _ * (canon (z b) ^ 2) ^ _ = (∏ c, _ ^ _) * _
      simp only [e, pow_add, prod_mul_distrib]; simp [pow_mul, mul_right_comm]

variable {L}

theorem Regular.polyOn {M} (h : Regular L o M) (f : ∀ w, dim (M w) ≠ ⊤) (l : ∀ b, o b < w b) (b) :
    ∃ n, PolyOn n (Set.Ici 0) fun v => realModuleDim₂ (M (w + Pi.single b v)) :=
  ⟨_, by simpa using ((h w l b).polyOn (.of_forall fun _ => f _)).affine (t := Set.Ici 0) 0 2⁻¹ (by simp)⟩

theorem Independent.regular (h : Independent L r d) (one : r ≤ 1) (n : ∀ S : Finset κ, Needs o (∏ k ∈ S, r k)) (S E : Finset κ)
    (l : ∀ c ∈ E, ∀ k ∈ S, k ≠ c ∧ d k ≤ d c) : Regular L o fun w => ⨆ c ∈ E, ideal L (r c * ∏ k ∈ S, r k) w := by
  classical
  induction E using Finset.induction_on_min_value d generalizing S with
  | empty => exact fun _ _ _ => by simpa using Scalars.Regular.bot
  | insert e E m k ih =>
    obtain ⟨x, l⟩ := (forall_mem_insert ..).1 l
    have l' (c) (i : c ∈ E) := (forall_mem_insert e S fun k => k ≠ c ∧ d k ≤ d c).2 ⟨⟨by grind, k c i⟩, l c i⟩
    have A := regular_ideal L (n (insert e S))
    have B := ih S l
    have C := ih _ l'
    replace h := h _ _ l'
    rw [prod_insert fun i => (x e i).1 rfl] at A C h
    have u (w) : ⨆ c ∈ E, ideal L (r c * (r e * ∏ k ∈ S, r k)) w ≤ ideal L (r e * ∏ k ∈ S, r k) w :=
      iSup₂_le fun c _ => ideal_mono L (mul_le_of_le_one_left' (one c)) w
    simp only [Finset.iSup_insert]
    refine fun w p b => (A w p b).sup (B w p b) ((C w p b).congr fun v q => le_antisymm
      (le_inf (u _) (iSup₂_mono fun c _ => ideal_mono L (mul_le_mul_right (mul_le_of_le_one_left' (one e)) _) _)) ?_)
    refine orthant_induction (o := o) (h.mono fun w => le_trans (inf_le_inf_left _ (iSup₂_mono fun c _ =>
      ideal_mono L (mul_le_of_le_one_right' (prod_le_one (s := S) fun k _ => one k)) w))) (fun w p b z => ?_)
        fun c => (p c).trans_le (le_add_single (by positivity) w b c)
    simpa using (C w p b).saturated (A w p b) ((A w p b).graded.inf (B w p b).graded) (u _) inf_le_left le_rfl
      ((tendsto_id.const_mul_atTop two_pos).eventually z).frequently

end SteinbergRankThree.Lam.Widths
