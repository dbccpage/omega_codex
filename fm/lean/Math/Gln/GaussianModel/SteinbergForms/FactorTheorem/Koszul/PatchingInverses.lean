import Gln.GaussianModel.SteinbergForms.FactorTheorem.Koszul.CommutingForms

namespace SteinbergForms.Factor

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts MeasureTheory Filter Topology Koszul
open SteinbergRankThree (AdicField)
open scoped NNReal

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] {μ ν : σ → H → P → ℝ≥0} {Z Z' S : Set H} {Y Y' : Set P}

namespace IsLocal

variable {L : Cuts K P H} {Φ Ψ : L.End}

theorem zero : IsLocal L μ 0 := ⟨continuous_const, by simp, by simp, fun _ _ => .zero⟩

theorem of_le (h : IsLocal L μ Φ) (l : ∀ᶠ i in σ.𝒰, ∀ g z, μ i g z ≤ ν i g z) : IsLocal L ν Φ :=
  { h with le w b := le_congr (h.le w b) (l.mono fun _ l g z => mul_le_mul_left (l g z) _) }

theorem patch (a : IsLocal L μ Φ) (b : IsLocal L μ Ψ) (z : MeasurableSet Z) (z' : MeasurableSet Z') : IsLocal L μ (L.only Z * Φ + L.only Z' * Ψ) :=
  have c {Z Z'} (z : MeasurableSet Z) (z' : MeasurableSet Z') : Commute (L.only Z) (L.only Z') := by
    rw [commute_iff_eq, ← only_inter z z', Set.inter_comm, only_inter z' z]
  have d (Z) {f} (h : IsMult f) : Commute (L.mul f) (L.only Z) := LinearMap.ext fun s => (only_mul Z h s).symm
  ⟨((continuous_only Z).comp a.1).add ((continuous_only Z').comp b.1), fun m => ((c m z).mul_right (a.2 m)).add_right ((c m z').mul_right (b.2 m)),
    fun m => ((d Z m).mul_right (a.3 m)).add_right ((d Z' m).mul_right (b.3 m)), fun w l => ((a.le w l).only z (by simp)).add ((b.le w l).only z' (by simp))⟩

end IsLocal

variable [Group Γ] [MulAction Γ P] [MulAction Γ H] {L : Label K P Γ H} {j : Cocycle σ P Γ} {n : ℕ} {X : Row L n j μ}

theorem Row.Onto.union (h : X.Onto Z Y) (k : X.Onto Z' Y) (z : MeasurableSet Z) (z' : MeasurableSet Z') (s : MeasurableSet S) (l : S ⊆ Z ∪ Z')
    (y : Y' ⊆ Y) : X.Onto S Y' := fun a => by
  classical
  obtain ⟨⟨C, t, c, p, e⟩, C', t', c', p', e'⟩ := And.intro (h a) (k a)
  obtain ⟨u, o, b, b'⟩ := directed_of₃ (· ≤ ·) 0 t t'
  have G {t} (l : t ≤ u) : ∀ᶠ i : σ in σ.𝒰, ∀ (g : H) (z : P), growth t i g z ≤ growth u i g z :=
    (scaledExponent_mono l).mono fun i e _ z => mul_le_mul' (size_mono l) (pow_le_pow_right₀ (by simp) e)
  have T {t} (l : t ≤ u) := (G l).mono fun i G g z => show (if z ∈ Y then size (-1) i else growth t i g z) ≤ if z ∈ Y' then size (-1) i else growth u i g z by
    split_ifs with a b c
    exacts [le_rfl, le_mul_of_le_of_one_le (size_mono (by linarith)) (one_le_pow₀ (by simp)), (a (y c)).elim, G g z]
  have F (b) := (X.form b).choose_spec
  refine ⟨_, u, (c.of_le (G b)).patch (c'.of_le (G b')) z z.compl, fun b n =>
    ⟨(((F b).commute_only z).mul_left (p b n).1).add_left (((F b).commute_only z.compl).mul_left (p' b n).1),
      (((X.proj b).commute_only z).mul_left (p b n).2).add_left (((X.proj b).commute_only z.compl).mul_left (p' b n).2)⟩, ?_⟩
  convert (e.of_le (T b)).patch (e'.of_le (T b')) s (s.diff z) using 1
  rw [← mul_assoc, ← mul_assoc, ← only_inter s z, ← only_inter (s.diff z) z', Set.inter_eq_left.2 (sdiff_le_iff.2 l : S \ Z ⊆ Z')]
  simp only [mul_sub, mul_add, ← ((F a).commute_only z).left_comm, ← ((F a).commute_only z.compl).left_comm]
  rw [← add_sub_add_comm, ← add_mul _ _ (X.e a), ← only_union (s.inter z) (s.diff z) disjoint_inf_sdiff, Set.inter_union_sdiff, Set.sdiff_eq,
    only_inter s z, only_inter s z.compl, mul_assoc, mul_assoc]

theorem Row.onto_of_compact (c : IsCompact Z) (h : ∀ g ∈ Z, ∃ U ∈ 𝓝 g, MeasurableSet U ∧ X.Onto U Y) (s : MeasurableSet S) (l : S ⊆ Z) (y : Y' ⊆ Y) :
    X.Onto S Y' :=
  let ⟨_, a, b, k⟩ := c.induction_on (p := fun Z => ∃ U, Z ⊆ U ∧ MeasurableSet U ∧ X.Onto U Y)
    ⟨∅, by simp, .empty, fun _ => ⟨0, 0, .zero, by simp [IsLocal.zero]⟩⟩ (fun _ _ l => .imp fun _ => .imp_left l.trans)
    (fun _ _ ⟨_, a, b, c⟩ ⟨_, d, e, f⟩ => ⟨_, Set.union_subset_union a d, b.union e, c.union f b e (b.union e) subset_rfl subset_rfl⟩)
    fun g m => (h g m).imp fun U h => ⟨nhdsWithin_le_nhds h.1, U, subset_rfl, h.2⟩
  k.union k b b s (by simpa using l.trans a) y

end SteinbergForms.Factor
