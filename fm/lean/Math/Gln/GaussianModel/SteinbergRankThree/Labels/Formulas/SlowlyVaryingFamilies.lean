import Gln.GaussianModel.SteinbergRankThree.Labels.Formulas.Quotient

noncomputable section

namespace SteinbergRankThree
open Maass Half Filter Matrix
open Fintype (card)
open scoped Kronecker

variable [Datum] {σ : Scale} {ι ι' : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] [∀ i, DecidableEq (ι i)] [∀ i, DecidableEq (ι' i)]
  {P Q S J J' : Type} [Leaf P] [Leaf Q] [Leaf S] {𝕜 : Coef} {φ : Q → P}

def IsProjection (φ : Q → P) : Prop := ∃ (𝕜 : Coef) (S : Type) (_ : Leaf S) (θ : Q → S) (χ : P × S → Q),
  IsFn 𝕜 φ ∧ IsFn 𝕜 θ ∧ IsFn 𝕜 χ ∧ (∀ z, χ (φ z, θ z) = z) ∧ card (Var P) + card (Var S) = card (Var Q)

namespace IsProjection

theorem isFn : IsProjection φ → ∃ 𝕜, IsFn 𝕜 φ
  | ⟨𝕜, _, _, _, _, h, _⟩ => ⟨𝕜, h⟩

theorem of_inverse {ψ : P → Q} (h : IsFn 𝕜 φ) (k : IsFn 𝕜 ψ) (l : ∀ z, ψ (φ z) = z) (e : card (Var P) = card (Var Q)) : IsProjection φ :=
  ⟨𝕜, Empty → Cl, inferInstance, fun _ _ => 0, (ψ ·.1), h, isFn_pi fun _ => isFn_zero, k.comp isFn_fst, l, by simp [e]⟩

theorem smul {Γ : Type} [Group Γ] [MulAction Γ P] (h : ∀ γ : Γ, IsFn 𝕜 fun z : P => γ • z) (γ : Γ) : IsProjection fun z : P => γ • z :=
  of_inverse (h γ) (h γ⁻¹) (by simp) rfl

theorem fst : IsProjection (Prod.fst : P × Q → P) := ⟨⊥, Q, inferInstance, Prod.snd, id, isFn_fst, isFn_snd, isFn_id, fun _ => rfl, by simp⟩

theorem snd : IsProjection (Prod.snd : P × Q → Q) :=
  ⟨⊥, P, inferInstance, Prod.fst, Prod.swap, isFn_snd, isFn_fst, isFn_snd.prodMk isFn_fst, fun _ => rfl, by simp [add_comm]⟩

theorem apply {α : Type} [Fintype α] {A : α → Type} [∀ a, Leaf (A a)] (a : α) : IsProjection fun z : ∀ a, A a => z a := by
  classical
  refine ⟨⊥, ∀ b : {b // b ≠ a}, A b, inferInstance, fun z b => z b, (Equiv.piSplitAt a A).symm, isFn_apply a, isFn_pi fun _ => isFn_apply _,
    isFn_pi fun b => ?_, (Equiv.piSplitAt a A).symm_apply_apply, by simpa using (Fintype.sum_eq_add_sum_subtype_ne (fun b => card (Var (A b))) a).symm⟩
  obtain rfl | n := eq_or_ne b a
  · simpa using isFn_fst
  · simpa [n] using (isFn_apply (𝕜 := ⊥) (A := fun b : {b // b ≠ a} => A b) ⟨b, n⟩).comp (isFn_snd (P := A a))

end IsProjection

theorem ordinary_onJets_defect {m T : P → ∀ i, Matrix (ι i) (ι i) Cl} {η z} (a : IsAnalytic m) (f : IsFnMat T) (h : Ordinary (onJets η z T)) :
    (IsFnMat fun y i => T y i * m y i - m z i * T y i) ∧ Ordinary (onJets η z fun y i => T y i * m y i - m z i * T y i) := by
  have b := a.value (Q := P) z
  refine ⟨(f.mul a.fnMat).sub (b.fnMat.mul f), ((h.mul (a.ordinary_onJets η z)).sub ((b.ordinary_onJets η z).mul h)).congr (.of_forall fun i => ?_)⟩
  simp only [onJets]; rw [actOn_jets_sub (f.mul a.fnMat) (b.fnMat.mul f), actOn_jets_mul f a.fnMat, actOn_jets_mul b.fnMat f]

namespace IsSlowFamily
variable {m : J → P → ∀ i, Matrix (ι i) (ι i) Cl} {m' : J' → P → ∀ i, Matrix (ι' i) (ι' i) Cl}

theorem const (n : ∀ᶠ i in σ.𝒰, Nonempty (ι i)) (a : J → ∀ i, Matrix (ι i) (ι i) Cl) : IsSlowFamily fun j (_ : P) => a j := by
  refine fun ρ ε p => eventually_nhdsWithin_of_forall fun η q z _ => ⟨fun _ _ => 1, IsAnalytic.one.1, IsAnalytic.one.ordinary_onJets .., ?_, fun j => ?_⟩
  · rw [ordRank_congr (a := onJets η z _) (b := fun _ => 1) (by simp [onJets, actOn_jets_const])]; simp [p.le]
  · simp only [one_mul, mul_one, sub_self]
    rw [ordRank_congr (a := onJets η z _) (b := fun _ => 0) (by simp [onJets, actOn_jets_const]), ordRank_zero (Jet.eventually_nonempty P q n)]
    exact p.le

theorem tens (h : IsSlowFamily m) (h' : IsSlowFamily m') (a : ∀ j, IsAnalytic (m j)) (a' : ∀ j, IsAnalytic (m' j))
    (n : ∀ᶠ i in σ.𝒰, Nonempty (ι i)) (n' : ∀ᶠ i in σ.𝒰, Nonempty (ι' i)) :
    IsSlowFamily (Sum.elim (fun j z i => m j z i ⊗ₖ 1) fun j z i => 1 ⊗ₖ m' j z i) := by
  intro ρ ε p
  filter_upwards [h ρ _ (half_pos p), h' ρ _ (half_pos p), self_mem_nhdsWithin] with η h h' q z r
  obtain ⟨⟨T, f, o, l, e⟩, T', f', o', l', e'⟩ := And.intro (h z r) (h' z r)
  obtain ⟨u, v, -⟩ := Jet.onJets_kronecker q n n' f f' o o'
  refine ⟨_, IsFnMat.kronecker f f', u, by linarith, ?_⟩
  rintro (j | j) <;> refine le_trans ?_ (half_le_self p.le)
  · obtain ⟨g, k⟩ := ordinary_onJets_defect (a j) f o
    refine le_trans (le_of_eq ?_) ((Jet.onJets_kronecker q n n' g f' k o').2.2.1.trans (e j))
    congr 2; ext; simp [← mul_kronecker_mul, sub_mul]
  · obtain ⟨g, k⟩ := ordinary_onJets_defect (a' j) f' o'
    refine le_trans (le_of_eq ?_) ((Jet.onJets_kronecker q n n' f g o k).2.2.2.trans (e' j))
    congr 2; ext; simp [← mul_kronecker_mul, mul_sub]

theorem comp (h : IsSlowFamily m) (a : ∀ j, IsAnalytic (m j)) (p : IsProjection φ) (n : ∀ᶠ i in σ.𝒰, Nonempty (ι i)) :
    IsSlowFamily fun j z => m j (φ z) := by
  obtain ⟨𝕜, S, _, θ, χ, hφ, hθ, hχ, inv, dim⟩ := p
  intro ρ ε p
  obtain ⟨ρ', k⟩ := exists_mapsTo_region hφ ρ
  have c : (0 : ℝ) < (card (Var Q)).factorial := by positivity
  filter_upwards [h ρ' _ (div_pos p c), self_mem_nhdsWithin] with η h q z r
  obtain ⟨T, f, o, l, e⟩ := h _ (k z r)
  obtain ⟨u, -, v⟩ := Jet.onJets_comp hφ hθ hχ inv dim q n f o
  rw [sub_le_comm, le_div_iff₀' c] at l
  refine ⟨_, IsFnMat.comp f hφ, u, sub_le_comm.1 (v.trans l), fun j => ?_⟩
  obtain ⟨g, k⟩ := ordinary_onJets_defect (a j) f o
  exact (Jet.onJets_comp hφ hθ hχ inv dim q n g k).2.1.trans ((le_div_iff₀' c).1 (e j))

end IsSlowFamily
end SteinbergRankThree
