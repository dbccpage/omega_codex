import Gln.GaussianModel.SteinbergForms.Lamination.Forests.MonomialSplitting
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.Main
noncomputable section
namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ)
open scoped NNReal Pointwise
open Finset

variable [SteinbergRankThree.Datum] {σ : Scale} {P Γ H V J κ : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]
  {μ ρ : σ → H → P → ℝ≥0} {t top ε : ℝ} [Group Γ] [MulAction Γ P] [MulAction Γ H] [Fintype J] [Fintype V] [Nonempty J]

open Classical in
omit [SteinbergRankThree.Datum] [Leaf P] [Fintype V] in
theorem Test.le_of_not_passes {x : Test P V J} {θ a} (h : ¬x.Passes top θ a) (l : ∀ v, ∑ j, a v j ≤ top) (v) :
    ∑ j, a v j ≤ if v ∈ x.S then ∑ j, x.β v j else top := by
  split_ifs with m; swap; exact l v
  exact not_lt.1 fun k => h ⟨v, m, (_root_.em _).imp (⟨·, (exists_lt_of_sum_lt k).imp fun _ h => h.2.le⟩) (⟨·, k.trans_le (l v)⟩)⟩

variable (Γ) in
structure IsShape (top : ℝ) (c : (J → P → ℝ≥0) → H → Set (J → ℝ)) : Prop where
  lower {θ g β β'} : β ∈ c θ g → β' ≤ β → β' ∈ c θ g
  lt {θ g β} : β ∈ c θ g → ∑ j, β j < top
  measurable (θ β) : MeasurableSet {g | β ∈ c θ g}
  smul {θ g β} {γ : Γ} : β ∈ c θ (γ • g) → β ∈ c (fun j z => θ j (γ • z)) g

theorem Cross.Room.dim_le [IsLamination P Γ H] [Finite κ] {X : Cross P Γ H V J} {p j} (h : X.Room p j μ ρ top) (L : Label K P Γ H)
    (fin : dim (L.sections j) ≠ ⊤) {c : κ → V → (J → P → ℝ≥0) → H → Set (J → ℝ)} (sh : ∀ k v, IsShape Γ top (c k v)) (o : 0 < ε) {Y : L.Sub}
    (big : ∀ k θ (a : V → J → ℝ), 0 ≤ a → (∀ v, ∑ j, a v j ≤ top) → ∀ φ, X.IsPiece j L.toCuts (fun i g z => μ i g z * ρ i g z) top θ a φ →
      ∀ Z, MeasurableSet Z → (∀ g ∈ Z, ∀ v, (a v · + ε) ∉ c k v (θ v) g) → L.series j (L.only Z φ) ∈ Y) :
    dim ((L.T j fun i g z => μ i g z * ρ i g z) ⊓ X.ker L.toCuts fun x g => ∀ k, ∃ v ∈ x.S, x.β v ∈ c k v (x.θ v) g) ≤ dim Y := by
  classical
  lamination_instances P Γ H
  set T := L.T j fun i g z => μ i g z * ρ i g z
  set O : Test P V J → H → Prop := fun x g => ∀ k, ∃ v ∈ x.S, x.β v ∈ c k v (x.θ v) g
  set N := T ⊓ X.ker L.toCuts O
  let G (Q : Test P V J → H → Prop) (t : ℝ) := ⨆ u : Set.Ioi t, T ⊓ X.ker L.toCuts fun x g => x.order top < u.1 ∧ Q x g
  have mem {Q t s} : s ∈ G Q t ↔ ∃ u > t, s ∈ T ∧ s ∈ X.ker L.toCuts fun x g => x.order top < u ∧ Q x g :=
    (Submodule.mem_iSup_of_directed _ (Antitone.directed_le fun a b l => inf_le_inf_left _ (ker_anti fun _ _ _ => .imp_left (·.trans_le l)))).trans
      ⟨fun ⟨u, h⟩ => ⟨u, u.2, h⟩, fun ⟨u, l, h⟩ => ⟨⟨u, l⟩, h⟩⟩
  let F := G fun _ _ => True
  have f {A Q t} (l : A ≤ G Q t) : dim A ≠ ⊤ := dim_ne_top_of_le fin (l.trans (iSup_le fun _ => inf_le_of_left_le inf_le_left))
  have step t : realModuleDim₂ (N ⊓ F t) - realModuleDim₂ (N ⊓ F (t + ε / 2)) ≤ realModuleDim₂ (Y ⊓ F t) - realModuleDim₂ (Y ⊓ F (t + ε / 2)) := by
    let B := G (fun x g => ¬O x g) (t + ε / 2) ⊓ F t
    have a : B ≤ F t := inf_le_right
    have b : F (t + ε / 2) ≤ B := fun s m => let ⟨u, l, a, b⟩ := mem.1 m
      ⟨mem.2 ⟨u, l, a, ker_anti (by simp +contextual) b⟩, mem.2 ⟨u, by linarith, a, b⟩⟩
    have e : N ⊓ F t ⊓ B ≤ N ⊓ F (t + ε / 2) := fun s m => let ⟨u, l, a, b⟩ := mem.1 m.2.1
      ⟨m.1.1, mem.2 ⟨u, l, a, ker_inf (O := O) (fun x => Measurable.setOf (.forall fun k => .exists fun v => .and measurable_const ((sh k v).measurable ..).mem))
        ⟨m.1.1.2, by simpa only [and_true] using! b⟩⟩⟩
    have d : F t ≤ Y ⊓ F t ⊔ B := fun s m => by
      obtain ⟨u, l, a, b⟩ := mem.1 m
      refine h.mem_of_pieces a l (by simpa only [and_true] using b) fun θ a a₀ le lt φ piece => only_mem_of_fine .univ ?_
      filter_upwards [eventually_all.2 fun k => eventually_all.2 fun v => fine_mem ((sh k v).measurable (θ v) (a v · + ε))] with Z same _
      obtain ⟨dec, inT⟩ := piece.feeds (h.isMetric.1.mul h.isSchwarz.1) h.keeps Z.measurable
      have ker {Q} := piece.series_mem (O := Q) h.pos.le h.across Z.measurable
      have inF : L.series j (L.only Z.set φ) ∈ F t := mem.2 ⟨_, lt, inT, ker (fun _ _ _ => id) fun x _ _ l => by_contra fun n =>
        l.1.not_ge (sum_le_sum fun v _ => by convert Test.le_of_not_passes n le v)⟩
      by_cases! out : ∃ k, ∀ v, (a v · + ε) ∉ c k v (θ v) Z.pt
      · obtain ⟨k, out⟩ := out
        exact ⟨dec, Submodule.mem_sup_left ⟨big k θ a a₀ le φ piece _ Z.measurable fun g m v => mt (same k v g m).1 (out v), inF⟩⟩
      refine ⟨dec, Submodule.mem_sup_right ⟨mem.2 ⟨t + ε, by linarith, inT, ker (fun x γ g => .imp_right (mt fun l k => (l k).imp fun v m =>
        ⟨m.1, by have := (sh k v).smul (γ := γ⁻¹) (g := γ • g) (θ := fun j z => x.θ v j (γ • z)) (β := x.β v) (by rw [inv_smul_smul]; exact m.2); simpa using this⟩)) fun x g m l => by_contra fun n => l.2 fun k => ?_⟩, inF⟩⟩
      obtain ⟨v, b⟩ := out k
      replace b : (a v · + ε) ∈ c k v (θ v) g := (same k v g m).2 b
      have x₁ := single_le_sum (fun v _ => sub_nonneg.2 (Test.le_of_not_passes n le v)) (mem_univ v)
      have x₂ := (sh k v).lt b
      have x₃ := single_le_sum (fun _ _ => o.le) (mem_univ (Classical.arbitrary J))
      rw [sum_sub_distrib] at x₁; rw [sum_add_distrib] at x₂
      replace x₁ : (if v ∈ x.S then ∑ j, x.β v j else top) < ∑ j, a v j + ε := by have := l.1; unfold Test.order at this; linarith
      split_ifs at x₁ with s; swap; linarith
      have e : x.θ v = θ v := by_contra fun e => n ⟨v, s, .inr ⟨e, by linarith⟩⟩
      refine ⟨v, s, e ▸ (sh k v).lower b fun j => ?_⟩
      have := single_le_sum (f := fun j => x.β v j - a v j) (fun j _ => sub_nonneg.2 (le_of_not_ge fun l => n ⟨v, s, .inl ⟨e, j, l⟩⟩)) (mem_univ j)
      rw [sum_sub_distrib] at this; dsimp only; linarith
    linarith [realModuleDim_sup_add_inf₂ (f (inf_le_right (a := N) (b := F t))) (f a), realModuleDim_sup_add_inf₂ (f (inf_le_right (a := Y) (b := F t))) (f a),
      realModuleDim_mono₂ (f inf_le_right) e, realModuleDim_mono₂ (f (sup_le inf_le_right a)) ((sup_le (inf_le_right (a := N)) a).trans d),
      realModuleDim_mono₂ (f (inf_le_right.trans a)) (le_inf (inf_le_inf_left Y (b.trans a)) (inf_le_right.trans b))]
  have all (n : ℕ) : ∀ t, Fintype.card V * top ≤ t + n * (ε / 2) → realModuleDim₂ (N ⊓ F t) ≤ realModuleDim₂ (Y ⊓ F t) := by
    induction n with
    | zero =>
      refine fun t k => realModuleDim_mono₂ (f inf_le_right) fun s m => ?_
      obtain ⟨u, l, a, b⟩ := mem.1 m.2
      exact h.mem_of_pieces a l (by simpa only [and_true] using b) fun θ a _ le lt => (lt.not_ge ((sum_le_sum fun v _ => le v).trans (by simpa using k))).elim
    | succ n ih => exact fun t k => by linarith [step t, ih (t + ε / 2) (by push_cast at k; linarith)]
  obtain ⟨n, l⟩ := exists_nat_ge ((Fintype.card V * top + 1) / (ε / 2))
  have e : N ≤ F (-1) := fun s m => mem.2 ⟨0, by simp, m.1, mem_ker_of fun x Z _ k g m => ((k g m).2.1.not_ge (sum_nonneg fun v _ => by
    split_ifs; exacts [sum_nonneg fun j _ => (k g m).1.1 v j, h.pos.le])).elim⟩
  have := all n (-1) (by linarith [(div_le_iff₀ (half_pos o)).1 l])
  rw [inf_eq_left.2 e] at this
  exact ((ENNReal.toReal_le_toReal (f e) (f inf_le_right)).1 this).trans (dim_mono inf_le_left)

end SteinbergForms.Lam
