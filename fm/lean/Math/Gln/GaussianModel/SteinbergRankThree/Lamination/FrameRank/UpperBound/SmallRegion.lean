import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Main

noncomputable section

namespace SteinbergRankThree.Lam.Upper

open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory Function MulOpposite
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] [OpensMeasurableSpace H]
  {L : Cuts K P H} {s s' : L.Fun} {u v : ℝ} {𝕜 : Coef} {Z : Set H}

omit [TopologicalSpace H] [MeasureSpace H] [OpensMeasurableSpace H] in
theorem stair_of_mem {z : P} (m : z ∈ region P 0) (b) (i : σ) (g : H) : stair b i g z = size (b 0) i := by rw [stair, Nat.le_zero.1 (level_le.2 m)]

def Small (L : Cuts K P H) (u : ℝ) (s : L.Fun) : Prop := ∃ b : ℕ → ℝ, b 0 ≤ u ∧ L.Le s (stair b)

theorem Small.mono (h : Small L u s) (l : u ≤ v) : Small L v s := h.imp fun _ h => ⟨h.1.trans l, h.2⟩

theorem Small.zero : Small L u 0 := ⟨fun _ => u, le_rfl, .zero⟩

theorem Small.add : Small L u s → Small L u s' → Small L u (s + s') := fun ⟨b, l, h⟩ ⟨c, m, k⟩ =>
  ⟨b ⊔ c, sup_le l m, (h.trans fun _ _ _ => size_mono le_sup_left).add (k.trans fun _ _ _ => size_mono le_sup_right)⟩

theorem Small.only (h : Small L u s) (m : MeasurableSet Z) : Small L u (L.only Z s) := h.imp fun _ h => ⟨h.1, h.2.only m (by simp)⟩

theorem Small.dilate (h : Small L u s) (t) : Small L (t + u) (op (dilate K t) • s) :=
  let ⟨b, l, h⟩ := h; ⟨(t + b ·), by simpa, (Cuts.le_dilate.2 h).trans fun _ _ _ => (size_add ..).ge⟩

theorem eventually_small (e : L.only .univ s = s) : ∀ᶠ u in atTop, Small L u s :=
  let ⟨b, h⟩ := Cuts.exists_le e; (eventually_ge_atTop (b 0)).mono fun _ l => ⟨b, l, h⟩

theorem eq_zero_of_small {z : P} (m : z ∈ region P 0) (h : ∀ u, Small L u s) : s = 0 :=
  Jets.eq_zero_of_bdd m fun u => let ⟨_, l, h⟩ := h u; h.bdd (.of_forall fun _ _ _ _ m => (stair_of_mem m ..).trans_le (size_mono l))

theorem small_of_le {ρ} (h : L.Le s ρ) (w : IsWeight ρ) (l : ∀ᶠ i in σ.𝒰, ∀ g, ∀ z ∈ region P 0, ρ i g z ≤ size u i) : Small L u s := by
  obtain ⟨b, k⟩ := Cuts.exists_le h.only_univ
  refine ⟨update b 0 u, by simp, (h.inf k w (isMetric_stair b)).mono fun _ => l.mono fun i l g _ z _ => ?_⟩
  by_cases e : level z = 0
  · exact inf_le_left.trans (by simpa [stair, e] using l g z (level_le.1 e.le))
  · exact inf_le_right.trans (by simp [stair, e])

theorem small_of_cover {α : Type*} {A : Set α} (f : A.Finite) {Y : α → Set H} (y : ∀ a, MeasurableSet (Y a))
    (h : ∀ a ∈ A, Small L u (L.only (Y a) s)) (m : MeasurableSet Z) (c : ∀ g ∈ L.window, g ∈ Z → ∃ a ∈ A, g ∈ Y a) : Small L u (L.only Z s) := by
  induction A, f using Set.Finite.induction_on generalizing Z with
  | empty => rw [Cuts.only_congr m .empty (by simpa using c)]; simpa using .zero
  | @insert a A _ _ k =>
    rw [← Set.inter_union_sdiff Z (Y a), Cuts.only_union (m.inter (y a)) (m.diff (y a)) Set.disjoint_sdiff_inter.symm, Cuts.only_inter m (y a)]
    exact ((h a (.inl rfl)).only m).add (k (fun b i => h b (.inr i)) (m.diff (y a)) fun g w z => by simpa [z.2] using c g w z.1)

theorem shadow_stair {A b} (o : IsOper A) (k : ∀ᶠ i in σ.𝒰, ∀ f, IsFn 𝕜 f → IsFn 𝕜 (A i f)) (h : L.Le (L.app A s) (stair b)) (ρ) :
    ∀ᶠ x in L.shadow 𝕜 (fun _ : Unit => s) ρ, ∀ R, ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ‖A i (x.f i ()) z‖₊ ≤ stair b i (x.g i) z := by
  refine mem_of_superset (mem_inf_of_right (CountableGenerateSets.basic ⟨_, _, stair b, (Cuts.Models.var ()).app o,
    k.mono fun i k _ f h => k _ (h ()), (isMetric_stair b).1, h.out.choose_spec.stair, rfl⟩)) fun x h R => ?_
  obtain ⟨t, l⟩ := ((Set.finite_Iic R).image b).bddBelow
  exact (h R t).mono fun i h z m => (h z m).trans (sup_le le_rfl (size_mono (l ⟨_, level_le.2 m, rfl⟩)))

theorem small_app {α : Type} [Finite α] {A : α → σ → (P → Cl) → P → Cl} {B} {u : α → ℝ} (a : ∀ k, IsOper (A k)) (b : IsOper B)
    (a' : ∀ k, ∀ᶠ i in σ.𝒰, ∀ f, IsFn 𝕜 f → IsFn 𝕜 (A k i f)) (b' : ∀ᶠ i in σ.𝒰, ∀ f, IsFn 𝕜 f → IsFn 𝕜 (B i f)) (e : L.only .univ s = s)
    (h : ∀ k, Small L (u k) (L.app (A k) s))
    (l : ∀ᶠ i in σ.𝒰, ∀ f, IsFn 𝕜 f → (∀ k, ∀ z ∈ region P 0, ‖A k i f z‖₊ ≤ size (u k) i) → ∀ z ∈ region P 0, ‖B i f z‖₊ ≤ size v i) :
    Small L v (L.app B s) := by
  obtain ⟨c, p⟩ := Cuts.exists_le e
  obtain ⟨d, q⟩ := Cuts.exists_le (s := L.app B s) (by rw [Cuts.only_app _ b, e])
  refine ⟨update d 0 v, by simp, q.1, 𝕜, ((Cuts.Models.var ()).app b).leOver (𝕜 := 𝕜) (s := fun _ => s) (fun _ => (isMetric_stair c).1)
    (fun _ => p.out.choose_spec.stair) ?_⟩
  choose t m h using h
  filter_upwards [L.shadow_obeys .., shadow_stair b b' q _, eventually_all.2 fun k => shadow_stair (a k) (a' k) (h k) _] with x f q h R ε p
  filter_upwards [l, b', q R, eventually_all.2 fun k => h k 0] with i l b q h
  refine ⟨b _ (f.2.1 i ()), fun z r => le_mul_of_one_le_of_le (one_le_size.2 p.le) ?_⟩
  by_cases e : level z = 0
  · simpa [stair, e] using l _ (f.2.1 i ()) (fun k z r => (h k z r).trans ((stair_of_mem r ..).trans_le (size_mono (m k)))) z (level_le.1 e.le)
  · simpa [stair, e] using q z r

end SteinbergRankThree.Lam.Upper
