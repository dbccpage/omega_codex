import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.Polydisc
import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Lemmas
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Main

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Finset Filter Topology MeasureTheory Forests
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H ι I κ : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H]
  [Group Γ] [MulAction Γ P] [MulAction Γ H]

namespace Cuts

variable (L : Cuts K P H)

def Vanishes (θ : H → P → ℝ≥0) (t : ℝ) (s : L.Fun) : Prop := ∃ τ, IsWeight τ ∧ L.Le s fun i g z => τ i g z * θ g z ^ expo t i

def missing (θ : ι → H → P → ℝ≥0) (S : Finset ι) (β : ι → ℝ) : AddSubmonoid L.Fun :=
  .closure {s | ∃ S' ⊆ S, S'.Nonempty ∧ L.Vanishes (fun g z => S'.sup (θ · g z)) (∑ n ∈ S', β n) s}

variable [OpensMeasurableSpace H] {L} {s : L.Fun} {t u : ℝ} {θ θ' : H → P → ℝ≥0}

theorem Vanishes.mono (h : L.Vanishes θ t s) (l : θ ≤ θ') : L.Vanishes θ' t s :=
  h.imp fun _ h => ⟨h.1, h.2.trans fun _ g z => mul_le_mul_right (pow_le_pow_left' (l g z) _) _⟩

theorem Vanishes.anti (h : L.Vanishes θ t s) (o : ∀ g z, θ g z ≤ 1) (l : u ≤ t) : L.Vanishes θ u s :=
  h.imp fun _ h => ⟨h.1, h.2.mono fun _ => (scaledExponent_mono l).mono fun _ l g _ z _ => mul_le_mul_right (pow_le_pow_right_of_le_one' (o g z) l) _⟩

theorem Vanishes.mem {θ : ι → H → P → ℝ≥0} {S β n} (m : n ∈ S) (h : L.Vanishes (θ n) (β n) s) : s ∈ L.missing θ S β :=
  AddSubmonoid.subset_closure ⟨{n}, by simpa, by simp, by simpa⟩

end Cuts

variable (σ P Γ H ι I) in
structure Crossing where
  r : ι → H → P → ℝ≥0
  θ : ι → I → H → P → ℝ≥0
  meets : ι → ι → Prop
  isWeight (n) : IsWeight fun _ : σ => r n
  isWeight_θ (n δ) : IsWeight fun _ : σ => θ n δ
  invariant (n) (γ : Γ) (g z) : r n (γ • g) (γ • z) = r n g z
  le (n δ g z) : r n g z ≤ θ n δ g z
  le_one (n g z) : r n g z ≤ 1
  probe (R) {Z} : IsCompact Z → ∃ (R' : ℕ) (C : ℝ≥0) (F : Finset I), ∀ g ∈ Z, ∀ z ∈ region P R, ∃ (S : Finset ι) (δ : ι → F) (φ : _ → P),
    (S : Set ι).Pairwise meets ∧ IsAnalyticPolydiscMap φ ∧ (∀ t ∈ cube ι, φ t ∈ region P R' ∧ ∀ n ∈ S, θ n (δ n) g (φ t) ≤ ‖t n‖₊) ∧
      ∃ t ∈ cube ι, φ t = z ∧ (∀ n, ‖t n‖₊ ≤ C * r n g z) ∧ ∀ n ∉ S, t n = 1

namespace Crossing

variable (X : Crossing σ P Γ H ι I) (L : Label K P Γ H)

def Locally (c : κ → ι → ℝ) (s : L.Fun) : Prop :=
  ∀ (S : Finset ι) (δ : ι → I) β, (S : Set ι).Pairwise X.meets → (∀ n ∈ S, 0 < β n) → (∀ k, ∃ n ∈ S, β n ≤ c k n) →
    s ∈ L.missing (fun n => X.θ n (δ n)) S β

variable {X L} {j : Cocycle σ P Γ} {μ ρ : σ → H → P → ℝ≥0} {s : L.Fun} {c : κ → ι → ℝ} {a b : ι → ℝ}

theorem Locally.inf {κ' : Type} {c' : κ' → ι → ℝ} (h : X.Locally L c s) (k : X.Locally L c' s) : X.Locally L (fun p : κ × κ' => c p.1 ⊔ c' p.2) s := by
  intro S δ β m p l
  refine by_contra fun n => ?_
  have h := mt (h S δ β m p) n; have k := mt (k S δ β m p) n; push Not at h k
  obtain ⟨⟨a, h⟩, b, k⟩ := And.intro h k
  obtain ⟨n, m, l⟩ := l (a, b)
  exact l.not_gt (max_lt (h n m) (k n m))

theorem Locally.of_iSup {α : Sort*} {A : α → L.Sub} (m : s ∈ ⨆ k, A k) (h : ∀ k, ∀ s ∈ A k, X.Locally L c s) : X.Locally L c s :=
  fun S δ β a b c => Submodule.iSup_induction A (motive := (· ∈ L.missing _ S β)) m (fun k s m => h k s m S δ β a b c) (zero_mem _) fun _ _ => add_mem

variable [Fintype ι] (X)

def weight (a : ι → ℝ) (i : σ) (g : H) (z : P) : ℝ≥0 := ∏ n, X.r n g z ^ expo (a n) i

theorem isWeight_weight (a) : IsWeight (X.weight a) := .prod fun n _ => (X.isWeight n).power (.expo _)

theorem weight_le_one (a i g z) : X.weight a i g z ≤ 1 := prod_le_one fun n _ => pow_le_one' (X.le_one n g z) _

theorem weight_anti (l : a ≤ b) : ∀ᶠ i in σ.𝒰, ∀ g z, X.weight b i g z ≤ X.weight a i g z :=
  (eventually_all.2 fun n => scaledExponent_mono (l n)).mono fun _ h g z => prod_le_prod fun n _ => pow_le_pow_right_of_le_one' (X.le_one n g z) (h n)

variable [IsLamination P Γ H] {X}

theorem Locally.of_mem (w : IsWeight μ) (k) (m : s ∈ L.T j fun i g z => μ i g z * X.weight (c k) i g z) : X.Locally L c s := by
  lamination_instances P Γ H
  intro S δ β _ _ l
  obtain ⟨n, a, l⟩ := l k
  obtain ⟨-, t, h⟩ := (Label.mem_T (w.mul (X.isWeight_weight _))).1 m
  refine Cuts.Vanishes.mem a (.mono (.anti ⟨_, (IsMetric.size t).1.mul w, h.trans fun i g z => ?_⟩ (X.le_one n) l) (X.le n _))
  simp only [mul_assoc]; gcongr _ * (_ * ?_)
  exact (prod_le_prod_of_subset_of_le_one (subset_univ {n}) fun n _ _ => pow_le_one' (X.le_one n g z) _).trans (by simp)

theorem Locally.le [Finite κ] [Nonempty κ] (h : X.Locally L c s) (c₀ : ∀ k, 0 ≤ c k) (m : s ∈ L.sections j) (w : IsMetric μ) (k : j.Keeps μ) :
    ∃ C, ∀ ν, IsMetric ν → (1 : Cocycle σ P Γ).Keeps ν → (∀ k, ∀ᶠ i in σ.𝒰, ∀ g z, X.weight (c k) i g z ≤ ν i g z) →
      L.Le s fun i g z => size C i * (μ i g z * ν i g z) := by
  classical
  lamination_instances P Γ H
  have := Fintype.ofFinite κ
  obtain ⟨R, fund⟩ := IsLamination.cocompact (P := P) (Γ := Γ) L.isOpen_window L.nonempty
  obtain ⟨R', C, F, probe⟩ := X.probe R L.bounded
  obtain ⟨t₀, h₀⟩ := Label.exists_le_of_mem m w k
  obtain ⟨t₁, h₁⟩ := (((IsMetric.size t₀).mul w).eventually_le R' L.bounded).exists
  obtain ⟨t₂, h₂⟩ := (w.eventually_ge R L.bounded).exists
  obtain ⟨t₃, h₃⟩ := ((show IsWeight fun (i : σ) (_ : H) (_ : P) => univ.sup fun k => ∏ n, C ^ expo (c k n) i by ordinary).eventually_le R L.bounded).exists
  refine ⟨t₁ + t₃ - t₂, fun ν v k' l => ?_⟩
  have W := (IsMetric.size (t₁ + t₃ - t₂)).mul (w.mul v)
  obtain ⟨t₄, h₄⟩ := (W.eventually_ge R L.bounded).exists
  refine Label.le_of_fundamental m W ((k.mul_right k').mul_left (.const _)) (W.1.sup ((IsWeight.of_bounded (ω := fun z => if z ∈ region P R then 0 else 1)
    fun _ => ⟨1, fun z _ => by split_ifs <;> simp⟩).mul ((IsMetric.size t₀).mul w).1)) ?_ (R := R) .rfl fund (.of_forall fun i p m => by simp [m.2])
  let J := {x : Finset ι × (ι → F) × (ι → κ) // s ∈ L.missing (fun n => X.θ n (x.2.1 n)) x.1 fun n => c (x.2.2 n) n}
  choose u a e using fun x : J => AddSubmonoid.exists_list_of_mem_closure x.2
  choose U sub ne τ wτ le using fun y : Σ x, Fin (u x).length => a y.1 (u y.1)[y.2] (by simp)
  let v (y : Option (Σ x, Fin (u x).length)) := y.elim s fun y => (u y.1)[y.2]
  let B (y : Option (Σ x, Fin (u x).length)) := y.elim (fun i g z => size t₀ i * μ i g z) fun y i g z =>
    τ y i g z * ((U y).sup fun n => X.θ n (y.1.1.2.1 n) g z) ^ expo (∑ n ∈ U y, c (y.1.1.2.2 n) n) i
  refine (Cuts.Models.var none).le (s := v) (ρ := B) (Option.rec ((IsMetric.size t₀).mul w).1 fun y =>
    (wτ y).mul ((IsWeight.finsetSup fun n _ => X.isWeight_θ n _).power (.expo _))) (Option.rec h₀ le) ?_
  filter_upwards [eventually_all.2 fun x : J => ((Cuts.Models.var (L := L.toCuts) none).sub (.sum (F := univ) fun (y : Fin (u x).length) _ => .var (some (⟨x, y⟩ : Σ x, Fin (u x).length)))).null
    (s := v) (by simp [v, e]) B] with 𝕜 null
  filter_upwards [eventually_all.2 null, L.shadow_obeys 𝕜 v B] with ⟨g, f⟩ null ⟨win, fn, ob⟩ R₀ ε o
  filter_upwards [h₁, h₂, h₃, h₄, eventually_all.2 l, eventually_all.2 (null · R' t₄), ob none R₀, eventually_all.2 (ob · R'), 
    eventually_all.2 fun y => scaledExponent_sum (S := U y) fun n _ => c₀ (y.1.1.2.2 n) n,
    eventually_all.2 fun y => ((wτ y).eventually_le R' L.bounded).exists.choose_spec] with i h₁ h₂ h₃ h₄ l null ob₀ ob miss bτ z z₀
  refine le_mul_of_one_le_of_le (by simp [o.le]) ?_
  have win := subset_closure (win i); dsimp only at *
  by_cases zR : z ∈ region P R; swap
  · exact le_sup_of_le_right (by simpa [zR, B] using ob₀.2 z z₀)
  obtain ⟨S, δ, φ, meet, pr, lie, t, tc, rfl, tr, one⟩ := probe _ win z zR
  refine le_sup_of_le_left (((pr (fn i none)).le_of_lacks (size_pos t₄ i) (fun t m => ((ob none).2 _ (lie t m).1).trans (h₁ _ win _ (lie t m).1)) tc
    (W := size t₃ i * ν i (g i) (φ t)) fun α => ?_).trans (max_le (h₄ _ win _ zR) (by grw [← h₂ _ win _ zR]; simp [← mul_assoc, ← size_add])))
  by_cases! d : ∃ k, ∀ n ∈ S, expo (c k n) i ≤ α n
  · obtain ⟨k, d⟩ := d; right
    grw [← l k, ← Finset.sup_le_iff.1 (h₃ _ win _ zR) k (mem_univ k), weight, ← prod_mul_distrib]
    refine prod_le_prod fun n _ => ?_
    grw [← mul_pow, ← tr]
    by_cases m : n ∈ S; exacts [pow_le_pow_right_of_le_one' (tc n) (d n m), by simp [one n m]]
  left
  let S' := {n ∈ S | ∃ k, α n < expo (c k n) i}
  choose! b lt min using fun n (m : n ∈ S') => Set.exists_min_image {k | α n < expo (c k n) i} (c · n) (Set.toFinite _) (mem_filter.1 m).2
  let x : J := ⟨(S', δ, b), h _ _ _ (meet.mono (filter_subset _ S)) (fun n m => not_le.1 fun p => by simpa [exponent_eq_zero_of_nonpos p] using lt n m) fun k =>
    (d k).imp fun n h => have m : n ∈ S' := mem_filter.2 ⟨h.1, k, h.2⟩; ⟨m, min n m k h.2⟩⟩
  rw [← sub_add_cancel (fun t => f i none (φ t)) (∑ y, fun t => f i (some ⟨x, y⟩) (φ t))]
  refine add_mem (lacks_of_small fun t m => by simpa only [Pi.sub_apply, Finset.sum_apply] using null x _ (lie t m).1) (sum_mem fun y _ => ?_)
  refine (pr (fn i _)).mem_lacks (size_pos ..) (sum_lt_sum_of_nonempty (ne ⟨x, y⟩) fun n m => lt n (sub _ m)) fun t m =>
    ((ob _).2 _ (lie t m).1).trans (mul_le_mul' (bτ ⟨x, y⟩ _ win _ (lie t m).1) ?_)
  rw [miss]; exact pow_le_pow_left' (sup_mono_fun fun n k => (lie t m).2 n (mem_filter.1 (sub _ k)).1) _

end Crossing

end SteinbergRankThree.Lam
