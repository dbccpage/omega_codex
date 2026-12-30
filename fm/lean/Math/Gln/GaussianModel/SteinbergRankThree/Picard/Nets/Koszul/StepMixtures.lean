import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.FineSets
import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.ScalarSections

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Topology MeasureTheory Set

section Steps

variable {H : Type} [MeasurableSpace H] {Y W : Set H}

variable (H) in
def steps : Filter (SimpleFunc H H) := ⨅ Y : {Y : Set H // MeasurableSet Y}, 𝓟 {π | ∀ g, π g ∈ Y.1 ↔ g ∈ Y.1}

theorem steps_mem (m : MeasurableSet Y) : ∀ᶠ π : SimpleFunc H H in steps H, ∀ g, π g ∈ Y ↔ g ∈ Y := mem_iInf_of_mem ⟨Y, m⟩ (mem_principal_self _)

instance : (steps H).NeBot := by
  refine (hasBasis_iInf_principal_finite _).neBot_iff.2 fun {S} (f : Finite S) => ?_
  cases isEmpty_or_nonempty H
  · exact ⟨.ofIsEmpty, by simp⟩
  let a (g : H) (Y : S) := g ∈ Y.1.1
  have m : Measurable a := .of_eval fun Y => Y.1.2.mem
  exact ⟨.comp (.ofFinite a.invFun) a m, mem_iInter₂.2 fun Y k g => (congrFun (Function.invFun_eq (f := a) ⟨g, rfl⟩) ⟨Y, k⟩).to_iff⟩

variable [TopologicalSpace H] [OpensMeasurableSpace H]

theorem steps_fine {r : H → H → Prop} (h : ∀ᶠ Z in Bundles.fine H, ∀ g ∈ Z, ∀ g' ∈ Z, r g g') (c : IsCompact (closure W)) :
    ∀ᶠ π : SimpleFunc H H in steps H, ∀ g ∈ W, r g (π g) := by
  obtain ⟨S, m, h⟩ := h _ c
  filter_upwards [steps_mem (isClosed_closure (s := W)).measurableSet, S.eventually_all.2 fun Y k => steps_mem (m Y k)] with π a b g k
  refine h {g, π g} (by simp [insert_subset_iff, a, subset_closure k]) (fun Y k => ?_) _ (by simp) _ (by simp)
  simp [insert_subset_iff, b Y k]

end Steps

namespace Cuts

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H]
  {α β : Type*} {L : Cuts K P H} {Z : Set H} {π : SimpleFunc H α} {π' : SimpleFunc H β} {x : α → L.Fun} {x' : β → L.Fun} {s : L.Fun} {R : ℕ} {t : ℝ}

theorem isClosed_ball : IsClosed (L.ball R t : Set L.Fun) := Jets.Bdd.isClosed.preimage Jets.continuous_coe

theorem only_mem_ball (Z) (h : s ∈ L.ball R t) : L.only Z s ∈ L.ball R t := by
  simpa [← only_apply] using Jets.Bdd.mul_left (u := 0) h (L.off_cut Z) (by simpa using L.norm_cut _)

variable (L π x) in
def mix : L.Fun := ∑ a ∈ π.range, L.only (π ⁻¹' {a}) (x a)

theorem mix_add (x y : α → L.Fun) : L.mix π (fun a => x a + y a) = L.mix π x + L.mix π y := by simp [mix, Finset.sum_add_distrib]

theorem mix_sub (x y : α → L.Fun) : L.mix π (fun a => x a - y a) = L.mix π x - L.mix π y := by simp [mix]

@[simp] theorem mix_const (s) : L.mix π (fun _ => s) = L.only univ s := by
  rw [mix, ← LinearMap.sum_apply, ← only_biUnion (fun _ _ => π.measurableSet_fiber _) (pairwiseDisjoint_fiber ..)]
  congr 2; ext; simp

theorem map_mix {Φ : L.End} (h : ∀ Z, MeasurableSet Z → Commute (L.only Z) Φ) : Φ (L.mix π x) = L.mix π fun a => Φ (x a) :=
  (map_sum ..).trans (Finset.sum_congr rfl fun a _ => congr($((h _ (π.measurableSet_fiber a)).eq) _).symm)

theorem only_mix (m : MeasurableSet Z) {a} (h : ∀ g ∈ Z, π g = a) : L.only Z (L.mix π x) = L.only Z (x a) := by
  simp only [mix, map_sum, only_only m (π.measurableSet_fiber _)]
  rw [Finset.sum_eq_single a, inter_eq_left (t := π ⁻¹' {a}) |>.2 h]
  · intro b _ n; rw [show Z ∩ π ⁻¹' {b} = ∅ by grind]; simp
  · intro n; simp [(π.preimage_eq_empty_iff a).2 n]

theorem only_univ_mix : L.only univ (L.mix π x) = L.mix π x := by simp [mix, only_only .univ (π.measurableSet_fiber _)]

variable [OpensMeasurableSpace H]

theorem mix_mem {A : AddSubgroup L.Fun} (h : ∀ g ∈ L.window, L.only (π ⁻¹' {π g}) (x (π g)) ∈ A) : L.mix π x ∈ A := by
  refine sum_mem fun a _ => ?_
  by_cases k : ∃ g ∈ L.window, π g = a
  · obtain ⟨g, m, rfl⟩ := k; exact h g m
  · rw [only_congr (π.measurableSet_fiber a) .empty fun g m => iff_of_false (fun e => k ⟨g, m, e⟩) id]; simp

theorem mix_sub_mem {A : AddSubgroup L.Fun} (o : ∀ Z, ∀ s ∈ A, L.only Z s ∈ A) (h : ∀ g ∈ L.window, x (π g) - x' (π' g) ∈ A) :
    L.mix π x - L.mix π' x' ∈ A := by
  rw [← only_univ_mix, ← only_univ_mix (x := x'), ← map_sub, ← mix_const (π := π.pair π')]
  refine mix_mem fun g m => ?_
  have k := (π.pair π').measurableSet_fiber (π.pair π' g)
  rw [map_sub, only_mix k fun _ e => congrArg Prod.fst e, only_mix k fun _ e => congrArg Prod.snd e, ← map_sub]
  exact o _ _ (h g m)

theorem mix_congr (h : ∀ g ∈ L.window, x (π g) = x' (π' g)) : L.mix π x = L.mix π' x' :=
  sub_eq_zero.1 (mix_sub_mem (A := ⊥) (by simp) fun g m => sub_eq_zero.2 (h g m))

theorem mix_mix (x : α → α → L.Fun) : L.mix π (fun a => L.mix π (x a)) = L.mix π fun a => x a a :=
  Finset.sum_congr rfl fun a _ => only_mix (π.measurableSet_fiber a) fun _ => id

end Cuts

end SteinbergRankThree.Lam
