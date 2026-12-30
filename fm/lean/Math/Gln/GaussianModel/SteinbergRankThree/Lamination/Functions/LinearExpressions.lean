import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.Bounds

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Topology MulOpposite Matrix
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P H κ κ' : Type} [Leaf P] {α : Type*} {𝕜 𝕜' : Coef}
  {R R' : ℕ} {t u : ℝ} {a b : Bop K} {z : P}
  [TopologicalSpace H] [MeasureTheory.MeasureSpace H]

namespace Cuts

open Jets

variable {L : Cuts K P H} {Z : Set H} {Φ Ψ : (κ → L.Fun) → L.Fun} {A B : σ → H → (κ → P → Cl) → P → Cl} {s : κ → L.Fun} {ρ : κ → σ → H → P → ℝ≥0}
  {τ : σ → H → P → ℝ≥0} {f : σ → P → Cl}

variable (L 𝕜 s ρ) in
theorem shadow_obeys : ∀ᶠ x in L.shadow 𝕜 s ρ,
    (∀ i, x.g i ∈ L.window) ∧ (∀ i k, IsFn 𝕜 (x.f i k)) ∧ ∀ k R, ∀ᶠ i in σ.𝒰, x.f i k ∈ Sec 𝕜 (region P R) (ρ k i (x.g i)) :=
  mem_inf_of_left (mem_principal_self _)

namespace Models

theorem congr (h : L.Models Φ A) (e : ∀ s, Φ s = Ψ s) (k : ∀ i g f, A i g f = B i g f) : L.Models Ψ B := funext e ▸ funext₃ k ▸ h
theorem mul (h : L.Models Φ A) (m : IsMult f) : L.Models (fun s => L.mul f (Φ s)) fun i g v => f i * A i g v := h.app m.isOper

theorem neg (h : L.Models Φ A) : L.Models (fun s => -Φ s) fun i g f => -A i g f :=
  (h.app (B := fun _ f => -f) IsOper.id.neg).congr (by simp [app_neg IsOper.id]) (by simp)

theorem sub (h : L.Models Φ A) (k : L.Models Ψ B) : L.Models (fun s => Φ s - Ψ s) fun i g f => A i g f - B i g f := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem sum {F : Finset α} {Φ : α → (κ → L.Fun) → L.Fun} {A : α → σ → H → (κ → P → Cl) → P → Cl} (h : ∀ n ∈ F, L.Models (Φ n) (A n)) :
    L.Models (fun s => ∑ n ∈ F, Φ n s) fun i g f => ∑ n ∈ F, A n i g f := by
  induction F using Finset.cons_induction with
  | empty => exact .zero
  | cons n F _ ih => rw [Finset.forall_mem_cons] at h; simpa only [Finset.sum_cons] using h.1.add (ih h.2)

theorem comp (h : L.Models Φ A) {Ψ : κ → (κ' → L.Fun) → L.Fun} {B : κ → σ → H → (κ' → P → Cl) → P → Cl} (k : ∀ k, L.Models (Ψ k) (B k)) :
    L.Models (fun s => Φ (Ψ · s)) fun i g f => A i g (B · i g f) := by
  induction h with
  | var n => exact k n
  | zero => exact .zero
  | add _ _ a b => exact a.add b
  | app _ o a => exact a.app o
  | only _ m a => exact a.only m

theorem map_only (h : L.Models Φ A) (m : MeasurableSet Z) (s) : L.only Z (Φ s) = Φ fun k => L.only Z (s k) := by
  induction h with
  | only _ n a => simp only [← a, only_only m n, only_only n m, Set.inter_comm]
  | _ => simp [only_app, *]

theorem in_label (h : L.Models Φ A) (e : ∀ k, L.only .univ (s k) = s k) : L.only .univ (Φ s) = Φ s := by simp only [h.map_only .univ, e]

private theorem isFn_large (h : L.Models Φ A) : ∀ᶠ 𝕜₀ in atTop, ∀ᶠ i in σ.𝒰, ∀ 𝕜 ≥ 𝕜₀, ∀ g f, (∀ k, IsFn 𝕜 (f k)) → IsFn 𝕜 (A i g f) := by
  induction h with
  | var n => simp +contextual
  | zero => exact .of_forall fun _ => .of_forall fun _ _ _ _ _ _ => isFn_zero
  | add _ _ a b => filter_upwards [a, b] with _ a b; filter_upwards [a, b] with i a b 𝕜 l g f h using (a 𝕜 l g f h).add (b 𝕜 l g f h)
  | app _ o a => filter_upwards [a, o.eventually_linear] with _ a b; filter_upwards [a, b] with i a b 𝕜 l g f h using (b 𝕜 l).isFn (a 𝕜 l g f h)
  | only _ m a => filter_upwards [a] with _ a; filter_upwards [a] with i a 𝕜 l g f h; split_ifs; exacts [a 𝕜 l g f h, isFn_zero]

theorem isFn (h : L.Models Φ A) : ∀ᶠ 𝕜 in atTop, ∀ᶠ i in σ.𝒰, ∀ g f, (∀ k, IsFn 𝕜 (f k)) → IsFn 𝕜 (A i g f) :=
  h.isFn_large.mono fun _ h => h.mono fun _ h => h _ le_rfl

theorem exists_linearMap (h : L.Models Φ A) :
    ∃ B : σ → H → (κ → P → Cl) →ₗ[Cl] P → Cl, ∀ᶠ i in σ.𝒰, ∀ 𝕜 g f, (∀ k, IsFn 𝕜 (f k)) → B i g f = A i g f := by
  classical
  induction h with
  | var n => exact ⟨fun _ _ => .proj n, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ a b =>
    obtain ⟨⟨B, a⟩, C, b⟩ := And.intro a b
    exact ⟨B + C, by filter_upwards [a, b] with i a b 𝕜 g f h; simp [a 𝕜 g f h, b 𝕜 g f h]⟩
  | app m o a =>
    obtain ⟨⟨B, a⟩, ⟨C, b⟩, _, c⟩ := And.intro a (And.intro o.exists_linearMap m.isFn_large.exists)
    refine ⟨fun i g => C i ∘ₗ B i g, ?_⟩
    filter_upwards [a, b, c] with i a b c 𝕜 g f h
    simpa [a 𝕜 g f h] using b _ _ (c _ le_sup_left g f fun k => (h k).mono le_sup_right)
  | @only _ _ Z _ m a =>
    obtain ⟨B, a⟩ := a
    exact ⟨fun i g => if g ∈ Z then B i g else 0, a.mono fun i a 𝕜 g f h => by by_cases k : g ∈ Z <;> simp [k, a 𝕜 g f h]⟩

theorem moderate (h : L.Models Φ A) (R) : ∀ᶠ R' in atTop, ∀ t, ∀ᶠ u in atTop, ∀ᶠ i in σ.𝒰, ∀ 𝕜 g f,
    (∀ k, f k ∈ Sec 𝕜 (region P R') fun _ => size t i) → ∀ z ∈ region P R, ‖A i g f z‖₊ ≤ size u i := by
  induction h generalizing R with
  | var n =>
    filter_upwards [eventually_ge_atTop R] with R' l t; filter_upwards [eventually_ge_atTop t] with u k
    exact .of_forall fun i 𝕜 g f h z m => ((h n).2 z (region_mono l m)).trans (size_mono k)
  | zero => simp
  | add _ _ a b =>
    filter_upwards [a R, b R] with R' a b t; filter_upwards [a t, b t] with u a b; filter_upwards [a, b] with i a b 𝕜 g f h z m
    exact (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le (a 𝕜 g f h z m) (b 𝕜 g f h z m))
  | app m o a =>
    obtain ⟨⟨R₁, c, b⟩, _, k⟩ := And.intro (o.bound R) m.isFn_large.exists
    filter_upwards [a R₁] with R' a t
    obtain ⟨v, a⟩ := (a t).exists
    filter_upwards [eventually_ge_atTop (c + v)] with u l; filter_upwards [a, b, k] with i a b k 𝕜 g f h z m
    grw [← l, size_add]; exact b _ _ _ ⟨k _ le_sup_left g f fun k => (h k).1.mono le_sup_right, a 𝕜 g f h⟩ z m
  | only _ m a =>
    filter_upwards [a R] with R' a t; filter_upwards [a t] with u a; filter_upwards [a] with i a 𝕜 g f h
    split_ifs; exacts [a 𝕜 g f h, by simp]

theorem fine (h : L.Models Φ A) : ∀ᶠ Z in L.fine, ∀ g ∈ Z.set, ∀ i f, A i g f = A i Z.pt f := by
  induction h with
  | add _ _ a b => filter_upwards [a, b] with Z a b g m; simp [a g m, b g m]
  | app _ o a => filter_upwards [a] with Z a g m; simp [a g m]
  | only _ m a => filter_upwards [a, fine_mem m] with Z a b g m; rw [b g m]; simp [a g m]
  | _ => simp

theorem like (h : L.Models Φ A) : ∀ᶠ Z in L.fine, ∀ (X : Type) (𝔉 : Filter (σ × X)) (p : L.Pairing 𝔉) (F : σ × X → κ → P → Cl) (s : κ → L.Fun),
    (∀ k, p.Like (F · k) (L.only Z.set (s k))) → p.Like (fun x => A x.1 Z.pt (F x)) (L.only Z.set (Φ s)) := by
  induction h with
  | var n => exact .of_forall fun _ _ _ _ _ _ h => h n
  | zero => exact .of_forall fun _ _ _ _ _ _ _ => by rw [map_zero]; exact .zero
  | add _ _ a b => filter_upwards [a, b] with Z a b _ _ p F s h; rw [map_add]; exact (a _ _ p F s h).add (b _ _ p F s h)
  | app _ o a => filter_upwards [a] with Z a _ _ p F s h; rw [only_app _ o]; exact (a _ _ p F s h).app o
  | only _ m a =>
    filter_upwards [a, fine_inter m] with Z a e _ _ p F s h
    rw [only_only Z.measurable m, e]; split_ifs; exacts [a _ _ p F s h, only_empty (L := L) ▸ .zero]

theorem near_over (h : L.Models Φ A) (e : L.LeOver 𝕜 (Φ s) τ) (w : IsWeight τ) (k : ∀ᶠ i in σ.𝒰, ∀ g f, (∀ k, IsFn 𝕜 (f k)) → IsFn 𝕜 (A i g f)) :
    ∀ᶠ x in L.shadow 𝕜 s ρ, ∀ R t, ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ‖A i (x.g i) (x.f i) z‖₊ ≤ τ i (x.g i) z ⊔ size t i :=
  mem_inf_of_right (CountableGenerateSets.basic ⟨Φ, A, τ, h, k, w, e, rfl⟩)

theorem null_over (h : L.Models Φ A) (e : Φ s = 0) (k : ∀ᶠ i in σ.𝒰, ∀ g f, (∀ k, IsFn 𝕜 (f k)) → IsFn 𝕜 (A i g f)) :
    ∀ᶠ x in L.shadow 𝕜 s ρ, IsNull fun i => A i (x.g i) (x.f i) := by simpa [IsNull] using h.near_over (ρ := ρ) (e ▸ .zero) (.const 0) k

theorem null (h : L.Models Φ A) (e : Φ s = 0) (ρ) : ∀ᶠ 𝕜 in atTop, ∀ᶠ x in L.shadow 𝕜 s ρ, IsNull fun i => A i (x.g i) (x.f i) :=
  h.isFn.mono fun _ => h.null_over e

theorem bound_over (h : L.Models Φ A) (e : L.LeOver 𝕜 (Φ s) τ) (m : IsMetric τ) (k : ∀ᶠ i in σ.𝒰, ∀ g f, (∀ k, IsFn 𝕜 (f k)) → IsFn 𝕜 (A i g f)) :
    ∀ᶠ x in L.shadow 𝕜 s ρ, ∀ R, ∀ᶠ i in σ.𝒰, A i (x.g i) (x.f i) ∈ Sec 𝕜 (region P R) (τ i (x.g i)) := by
  filter_upwards [h.near_over e m.toIsWeight k, L.shadow_obeys 𝕜 s ρ] with x a ⟨w, n, _⟩ R
  obtain ⟨t, l⟩ := (m.eventually_ge R L.bounded).exists
  filter_upwards [a R t, l, k] with i a l k using ⟨k _ _ (n i), fun z m => (a z m).trans (max_le le_rfl (l _ (subset_closure (w i)) z m))⟩

theorem bound (h : L.Models Φ A) (e : L.Le (Φ s) τ) (m : IsMetric τ) (ρ) :
    ∀ᶠ 𝕜 in atTop, ∀ᶠ x in L.shadow 𝕜 s ρ, ∀ R, ∀ᶠ i in σ.𝒰, A i (x.g i) (x.f i) ∈ Sec 𝕜 (region P R) (τ i (x.g i)) := by
  filter_upwards [e.eventually, h.isFn] with _ e using h.bound_over e m

theorem bdd [OpensMeasurableSpace H] (h : L.Models Φ A) (e : L.Bdd (R + 1) t (Φ s)) (k : ∀ᶠ i in σ.𝒰, ∀ g f, (∀ k, IsFn 𝕜 (f k)) → IsFn 𝕜 (A i g f)) :
    ∀ᶠ x in L.shadow 𝕜 s ρ, ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, ‖A i (x.g i) (x.f i) z‖₊ ≤ size t i := by
  choose b l using fun R => (Φ s).exists_bdd (R + 1)
  refine (h.bound_over (leOver_stair (b := fun n => if n ≤ R then t else b n) fun n => ?_) (isMetric_stair _) k).mono fun x h =>
    (h R).mono fun i h z m => by simpa [stair, level_le, m] using h.2 z m
  split_ifs; exacts [e.mono (by omega) le_rfl, l n]

end Models

end Cuts

end SteinbergRankThree.Lam
