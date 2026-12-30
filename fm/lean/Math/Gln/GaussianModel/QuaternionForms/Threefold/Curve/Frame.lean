import Gln.GaussianModel.QuaternionForms.Threefold.Curve.Basic
import Gln.GaussianModel.QuaternionForms.Threefold.Curve.GramSchmidt

noncomputable section
namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff Quaternion RightActions
set_option linter.unusedSectionVars false
open Grad

variable {X κ : Type} [Fintype κ] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] [SigmaCompactSpace X]
  {H : Set (X → ℝ≥0∞)} [Boxed H] {U K : Set X} {Y : Cut H U} {φ ψ f g w : X → ℝ} {r : ℝ}

namespace Grad

theorem exists_subcover (c : H.Countable) {S : Set X} {B : S → Set X} (b : ∀ x, B x ∈ boxes H x.1) : ∃ T : Set S, T.Countable ∧ ∀ x ∈ S, ∃ y ∈ T, x ∈ B y := by
  have := c.to_subtype
  let P (x : X) (h : {h : H // Continuous h.1}) := h.1.1 x
  have l (x) : comap P (𝓝 (P x)) ≤ boxes H x := le_iInf₂ fun h m => le_iInf fun k =>
    (((continuous_apply (⟨⟨h, m⟩, k⟩ : {h : H // Continuous h.1})).tendsto (P x)).comp (tendsto_comap (f := P))).le_comap
  choose O o s using fun x => ((nhds_basis_opens _).comap P).mem_iff.1 (l _ (b x))
  obtain ⟨T, t, e⟩ := TopologicalSpace.isOpen_iUnion_countable O fun x => (o x).2
  refine ⟨T, t, fun x m => ?_⟩
  obtain ⟨y, t, m⟩ := mem_iUnion₂.1 (e.ge (mem_iUnion.2 ⟨_, (o ⟨x, m⟩).1⟩))
  exact ⟨y, t, s y m⟩

theorem isSigmaCompact_region (c : H.Countable) (o : IsRegion H U) : IsSigmaCompact U := by
  choose B b s k _ using fun x : U => exists_box (o x x.2)
  obtain ⟨T, t, e⟩ := exists_subcover c b
  convert isSigmaCompact_biUnion t fun x _ => (k x).isSigmaCompact
  exact Subset.antisymm (fun x m => (e x m).elim fun y h => mem_biUnion h.1 h.2) (iUnion₂_subset fun x _ => s x)

theorem Dens.swap {μ p} (d : Dens μ K (Y.Ω · f g) p) (s : K ⊆ U) (a : SmoothOn H f K) (b : SmoothOn H g K) :
    Dens μ K (Y.Ω · g f) fun x => star (p x) :=
  (d.clm starL).of_eq fun _ t u => (Y.star_Ω ⟨t, u.trans s⟩ (fun x m => a x (u m)) fun x m => b x (u m)).symm

theorem ae_nonneg {μ : Measure X} [IsFiniteMeasure μ] [μ.Regular] {f : κ → X → ℝ} {p : κ → κ → X → ℍ}
    (d : ∀ a b K, IsCompact K → K ⊆ U → SmoothOn H (f a) K → SmoothOn H (f b) K → Dens μ K (Y.Ω · (f a) (f b)) (p a b)) :
    ∀ᵐ x ∂μ, x ∈ U ∧ (∀ a, SmoothAt H (f a) x) → ∀ c : κ → ℍ, 0 ≤ (∑ a, ∑ b, star (c a) * p a b x * c b).re := by
  refine ae_of_compact (isRegion_family Y f).isOpen fun K s k => ?_
  obtain ⟨D, c, e⟩ := TopologicalSpace.exists_countable_dense (κ → ℍ)
  have h (c : κ → ℍ) := ((Dens.sum k fun a => .sum k fun b => (d a b K k (fun _ m => (s m).1) (fun _ m => (s m).2 a) fun _ m => (s m).2 b).clm
    (.mulLeftRight ℝ ℍ (star (c a)) (c b))).clm reL).nonneg fun φ t u n => Y.nonneg c ⟨t, fun _ m => (s (u m)).1⟩ n fun a _ m => (s (u m)).2 a
  filter_upwards [(ae_ball_iff c).2 fun c _ => h c] with x h
  exact e.induction h (isClosed_le continuous_const (Quaternion.continuous_re.comp (by fun_prop)))

def coord (h : H) (x : X) : ℝ := (h.1 x).toReal

structure Frame (Y : Cut H U) where
  μ : Measure X
  v : H → X → Vec
  [finite : IsFiniteMeasure μ]
  [regular : μ.Regular]
  measurable (h) : Measurable (v h)
  minimal : ∀ᵐ x ∂μ, ∃ h, (x ∈ U ∧ SmoothAt H (coord h) x) ∧ v h x ≠ 0
  dens {K : Set X} {h k : H} : IsCompact K → K ⊆ U → SmoothOn H (coord h) K → SmoothOn H (coord k) K →
    Dens μ K (Y.Ω · (coord h) (coord k)) fun x => herm (v h x) (v k x)

attribute [instance] Frame.finite Frame.regular

theorem nonempty_frame (Y : Cut H U) (c : H.Countable) : Nonempty (Frame Y) := by
  classical
  have := c.to_subtype
  have := Boxed.locallyCompact H
  have o (i j : H) := isRegion_pair Y (coord i) (coord j)
  obtain ⟨μ, p, _, _, h⟩ := IsMeasureOn.exists_common (fun i : H × H => Y.measure_Ω (coord i.1) (coord i.2))
    fun i => .inl ⟨(o _ _).isOpen, isSigmaCompact_region c (o _ _)⟩
  let q (x) (i j : H) := if x ∈ U ∧ SmoothAt H (coord i) x ∧ SmoothAt H (coord j) x then p (i, j) x else 0
  have d (i j K) (k : IsCompact K) (s : K ⊆ U) (a : SmoothOn H (coord i) K) (b : SmoothOn H (coord j) K) :
      Dens μ K (Y.Ω · (coord i) (coord j)) (q · i j) :=
    have s (x m) := And.intro (s m) (And.intro (a x m) (b x m))
    Dens.congr ⟨k, (h (i, j)).2.1 K s k, fun t u => (h (i, j)).2.2 _ t (u.trans s)⟩ <|
      ae_restrict_of_forall_mem k.measurableSet fun x m => (ite_eq_left (s x m)).symm
  have A (i j) : ∀ᵐ x ∂μ, x ∈ U ∧ SmoothAt H (coord i) x ∧ SmoothAt H (coord j) x → star (q x i j) = q x j i :=
    ae_of_compact (o i j).isOpen fun K s k => by
      choose s a b using s
      exact ((d i j K k s a b).swap s a b).unique (d j i K k s b a)
  have B (n) (t : Fin n → H) (s : Finset (Fin n)) := ae_nonneg fun a b : s => d (t a) (t b)
  have S : ∀ᵐ x ∂μ, Semidef (q x) := by
    simp only [← ae_all_iff] at A B
    filter_upwards [A, B] with x A B
    refine ⟨fun i j => (em _).elim (A i j) fun n => by simp only [q, n, and_comm (a := SmoothAt H (coord j) x), ite_false, star_zero], fun t c => ?_⟩
    by_cases m : x ∈ U
    swap; simp [q, m]
    refine (B _ t {a | SmoothAt H (coord (t a)) x} ⟨m, by simp⟩ (c ·)).trans_eq (congrArg _ ?_)
    exact Fintype.sum_of_injective _ Subtype.val_injective _ _ (by simp +contextual [q]) fun a =>
      Fintype.sum_of_injective _ Subtype.val_injective _ _ (by simp +contextual [q]) fun _ => rfl
  obtain ⟨v, m, e⟩ := exists_vectors (p := q) fun i j => .ite (o i j).isOpen.measurableSet (h _).1 stronglyMeasurable_const
  refine ⟨{
    μ := μ.restrict {x | ∃ h, v h x ≠ 0}, v, regular := .restrict_of_measure_ne_top (measure_ne_top _ _), measurable := m
    minimal := ?_, dens := fun k s a b => ?_ }⟩
  · refine (ae_restrict_iff' (Measurable.exists fun h => ((m h).eq_const 0).not).setOf).2 <| S.mono fun x S ⟨i, n⟩ => ⟨i, by_contra fun z => n ?_, n⟩
    simpa [q, z] using congrArg reL (e x S i i)
  · have := (d _ _ _ k s a b).congr (ae_restrict_of_ae (S.mono fun x S => (e x S _ _).symm))
    exact ⟨k, this.integrable.restrict, fun t u => (this.eq t u).trans (setIntegral_eq_integral_of_forall_compl_eq_zero fun x n => by
      simp [not_exists_not.1 n]).symm⟩

end Grad
end QuaternionForms.Walls
