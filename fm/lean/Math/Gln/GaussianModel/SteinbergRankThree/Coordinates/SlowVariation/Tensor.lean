import Gln.GaussianModel.SteinbergRankThree.Coordinates.SlowVariation.JetMaps
import Gln.GaussianModel.SteinbergRankThree.Labels.Formulas.Main

noncomputable section

namespace SteinbergRankThree.Coordinates
open GaussianFoundations GaussianFoundations.Galois Half Maass Filter Topology Matrix
open scoped Kronecker

variable [Datum] {σ : Scale} {P J κ : Type} [Leaf P] [Fintype J] {η δ δ' : ℝ}

def Serves (q : Problem σ P) (η δ : ℝ) : Prop := ∀ y, ∃ T : P → ∀ i, Matrix (q.Basis i) (q.Basis i) Cl, IsFnMat T ∧ Ordinary (onJets η y T) ∧
  1 - δ ≤ ordRank (onJets η y T) ∧ ∀ j, ordRank (onJets η y fun x i => T x i * q.mat j x i - q.mat j y i * T x i) ≤ δ

theorem Serves.mono {q : Problem σ P} (h : Serves q η δ) (l : δ ≤ δ') : Serves q η δ' := fun y =>
  let ⟨T, f, o, r, e⟩ := h y; ⟨T, f, o, by linarith, fun j => (e j).trans l⟩

theorem System.rescale {S S' : System P J} {c : ℝ} (p : 0 < c) (d : S'.degree = c * S.degree) (t : ∀ j, S'.thick j = fun u => c * S.thick j u) :
    S'.total = c ^ 3 * S.total ∧ ∀ η, S'.loss (c * η) = S.loss η := by
  have : S'.total = c ^ 3 * S.total := by simp only [total, d, t, mass_const_mul _ p.le, mul_pow, ← Finset.mul_sum, mul_add]
  refine ⟨this, fun η => ?_⟩
  simp only [loss, this, d, t, ← mul_sub, mass_const_mul _ p.le, mul_pow, ← Finset.mul_sum, ← mul_add, mul_div_mul_left _ _ (pow_pos p 3).ne']

variable [DecidableEq J] (K : Lin) [Tensor K] [Complete K] [AdicAction σ K] {T : Set Site}

theorem System.exists_chart (S : System P J) (c : T.Countable) :
    ∃ R : Chart (S.Basis (σ := σ)), Disjoint T R.sites ∧ ordMap K R (fun _ => 1) = 1 :=
  exists_chart_one K (S.hasSize σ).poly ((S.hasSize σ).nonempty S.total_pos) c

theorem exists_problem (S : κ → System P J) (c : T.Countable) (s : Finset κ) : ∃ q : Problem σ P, Disjoint T q.chart.sites ∧
    ordMap K q.chart (fun _ => 1) = 1 ∧ (∀ η > 0, (∀ k, η < (S k).degree) → Serves q η (∑ k ∈ s, (S k).loss η)) ∧
    ∀ k ∈ s, ∃ R : Chart ((S k).Basis (σ := σ)), Disjoint T R.sites ∧ ordMap K R (fun _ => 1) = 1 ∧
      ∀ j, ∃ j', ∀ x, ordMap K q.chart (q.mat j' x) = ordMap K R ((S k).mat j x) := by
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨⟨fun _ => Unit, .unit σ, Empty, fun _ _ _ => 0, fun _ => .zero, .const (.of_forall fun _ => inferInstance) _⟩, by simp, ordMap_unit,
      fun η _ _ y => ⟨fun _ _ => 1, IsAnalytic.one.isFn, IsAnalytic.one.ordinary_onJets η y, ?_, nofun⟩, by simp⟩
    rw [ordRank_congr (b := fun _ => 1) (.of_forall fun i => ?_)]; exacts [by simp, by rw [onJets, actOn_jets_const, one_kronecker_one]]
  | cons k s _ h =>
    obtain ⟨q, d, one, v, h⟩ := h
    obtain ⟨R, e, one'⟩ := (S k).exists_chart K (c.union q.chart.sites.countable_toSet)
    rw [Set.disjoint_union_left, Finset.disjoint_coe] at e
    have n := nonempty_of_chart_one one
    have n' := nonempty_of_chart_one one'
    refine ⟨⟨fun i => q.Basis i × (S k).Basis i, q.chart.tens R e.2, q.Index ⊕ J, _, ?_, q.slow.tens (S k).isSlowFamily q.analytic (S k).isAnalytic n n'⟩,
      by simp [d, e.1], chart_one_tens one one' e.2, fun η p l y => ?_, Finset.forall_mem_cons .. |>.2 ⟨?_, fun k' m => ?_⟩⟩
    · rintro (j | j); exacts [(q.analytic j).kronecker .one, IsAnalytic.one.kronecker ((S k).isAnalytic j)]
    · obtain ⟨⟨U, f, o, r, b⟩, U', f', o', r', b'⟩ := And.intro (v η p l y) ((S k).exists_changeOfBasis (σ := σ) p (l k) y)
      obtain ⟨u, w, -⟩ := Jet.onJets_kronecker p n n' f f' o o'
      rw [Finset.sum_cons]
      refine ⟨_, IsFnMat.kronecker f f', u, by linarith, ?_⟩
      rintro (j | j)
      · obtain ⟨g, t⟩ := ordinary_onJets_defect (q.analytic j) f o
        refine le_trans (le_of_eq ?_) ((Jet.onJets_kronecker p n n' g f' t o').2.2.1.trans (by linarith [b j, ordRank_le_one (onJets η y U')]))
        congr 2; ext; simp [← mul_kronecker_mul, sub_mul]
      · obtain ⟨g, t⟩ := ordinary_onJets_defect ((S k).isAnalytic j) f' o'
        refine le_trans (le_of_eq ?_) ((Jet.onJets_kronecker p n n' f g o t).2.2.2.trans (by linarith [b' j, ordRank_le_one (onJets η y U)]))
        congr 2; ext; simp [← mul_kronecker_mul, mul_sub]
    · exact ⟨R, e.1, one', fun j => ⟨.inr j, fun x => ordMap_one_kronecker one e.2 (((S k).isAnalytic j).ordinary x)⟩⟩
    · obtain ⟨R', d, o, h⟩ := h k' m
      exact ⟨R', d, o, fun j => let ⟨j', h⟩ := h j; ⟨.inl j', fun x => (ordMap_kronecker_one one' e.2 ((q.analytic j').ordinary x)).trans (h x)⟩⟩

end SteinbergRankThree.Coordinates
