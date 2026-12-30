import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Lamination.ForestModule
import Gln.GaussianModel.SteinbergForms.Cycles.Graphs.Depth

noncomputable section

namespace SteinbergForms.Scalar

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergForms.Lam Filter Topology Function Finset
open SteinbergRankThree (AdicField Bop)
open Graphs (back edges)

variable [SteinbergForms.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] (S : Variety K 𝔾 Lam.Point) (R : Minors.Roots K V) (g : V → 𝔾) (F : Forest 𝔾 V E) (s : E)

theorem exists_narrow (T : Lam.Framing K) {w : Width} (p : w.Pos) (l : w ≤ T.w) {Z : Set Site} (c : Z.Countable) :
    ∃ A : T.label.Source (Lam.canonical w), A.sites ∩ Z ⊆ T.source.sites := Graphs.exists_narrow T p l c

def ideal (ψ : Cell 𝔾) : R.pi.Sub := null R (edges (F.put s ψ)) (cells g (F.put s ψ))

def others : R.pi.Sub := null R (edges (F.sub (· ≠ s))) (cells g (F.sub (· ≠ s)))

variable {S}

theorem IsLam.exists_equations (h : IsLam S) {O : Set 𝔾} (o : O ∈ 𝓝 1) : ∃ X : Shape 𝔾, X.hi.supp ⊆ O ∧ ∀ l n : ℕ, ∀ ε > 0, ∀ᶠ m in atTop,
    ∀ᶠ W in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ (V E ι : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype ι]
      (R : Minors.Roots K V) g (F : Forest 𝔾 V E) (s a b) (thin : Finset E) (e : ι → V) (τ u u' : Width) (r : ℕ), Fintype.card V ≤ n → τ.Pos → r ∈ Icc 1 n →
      (∀ k, S.Small (F.cell k) ∧ F.tip k ≠ F.src s) → s ∉ thin → a ∈ thin → b ∈ thin → F.src a = F.src s → F.src b = F.tip s →
      (∀ k ∈ thin, (∀ k', F.src k' ≠ F.tip k) ∧ (F.cell k).supp ⊆ W ∧ (F.cell k).peak ≤ η • τ) → {F.tip a, F.tip b} ⊆ Set.range e →
      {u, u'} ⊆ Set.Icc ((S.bound * r / 2) • τ) ((n : ℝ) • τ) → ∃ q : Fin l → functions σ V, letI v : V → Width := Pi.single (F.tip a) u + Pi.single (F.tip b) u'
      letI J (j : ℕ) := ideal R g F s (τ • (j : ℝ) • X.γ m)
      (∀ c, q c ∈ within σ e ∧ HasWidth v (q c).1 ∧ ∀ w, ∀ x ∈ coxTopSubspace R w, letI y := R.pi.times (q c).1 x
        ((∀ z, (w z).Pos) → y = 0 → x = 0) ∧ (∀ j, x ∈ J j → y ∈ J (j + r)) ∧
          y ∈ Lam.Edge.ker ⟨.inl (F.tip a), F.tip b⟩ R.pi.toCuts (SetLike.coe (back g (F.tip a) (F.tip b) (τ • (r : ℝ) • X.α m)))) ∧
      ∀ j ≤ n, ∀ w : V → Width, (∀ z, w z ∈ Set.Icc (S.bound • (F.load z + (j + l * r + 1 : ℝ) • τ)) ((n : ℝ) • τ)) → ∀ k < (l : ℤ),
        cubeCohomologyDim (fun c => R.pi.times (q c).1) (fun t => coxTopSubspace R (w + #t • v) ⊓ J (j + #t * r)) (fun _ => others R g F s) k ≤
          .ofReal (ε * ((∏ z, Lam.cellUnit (R.label z).toCuts * 𝔾.vol τ) * ∏ k ∈ thin, (F.cell k).area / 𝔾.vol τ)) := Equations.exists_equations h o

end SteinbergForms.Scalar
