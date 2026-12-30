import Gln.GaussianModel.SteinbergForms.Lamination.LocalIdeals.Skoda
import Gln.GaussianModel.SteinbergForms.Lamination.LocalIdeals.MonomialIdeals
noncomputable section
namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ)
open scoped NNReal Pointwise
open Finset

variable [SteinbergRankThree.Datum] {σ : Scale} {P Γ H V J : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] [Fintype J]

def spanWeight (p : J → ℕ) (Z : (J → P → ℝ≥0) → Set H) (A : Set (J → P → ℝ≥0)) (g : H) (z : P) : ℝ≥0 :=
  ∏ᶠ θ ∈ {θ | θ ∈ A ∧ g ∈ Z θ}, univ.sup fun j => θ j z ^ p j

variable (P Γ H V J) in
structure Cross where
  p : V → J → ℕ
  pos (v j) : 0 < p v j
  leaves : V → (J → P → ℝ≥0) → Set H
  twist : V → P → ℝ≥0
  measurable (v θ) : MeasurableSet (leaves v θ)
  smul_mem {v θ g} {γ : Γ} : γ • g ∈ leaves v θ → g ∈ leaves v fun j z => θ j (γ • z)
  le_one {v θ g} : g ∈ leaves v θ → ∀ j z, θ j z ≤ 1
  twist_pos (v z) : 0 < twist v z
  nef_twist (v) : ∃ 𝕜, Nef 𝕜 (twist v)
  nef {v θ g} : g ∈ leaves v θ → ∀ j, ∃ 𝕜, Nef 𝕜 fun z => twist v z * θ j z ^ p v j
  finite (v R) {C} : IsCompact C → ∃ E : Finset _, ∀ g ∈ C, ∀ z ∈ region P R, ∀ θ ∉ E, g ∈ leaves v θ → (univ.sup fun j => θ j z ^ p v j) = 1
  semi (v A) : ∃ 𝕜, ∀ R g, ∃ n > 0, NefOn 𝕜 (region P R) ((fun z => twist v z * spanWeight (p v) (leaves v) A g z) ^ n)
  apart (v θ) {C} : IsCompact C → ∃ η > 0, ∀ g ∈ C, ∀ z, η ≤ spanWeight (p v) (leaves v) {θ} g z ⊔ spanWeight (p v) (leaves v) {θ}ᶜ g z

variable (P V J) in
structure Test where
  S : Finset V
  θ : V → J → P → ℝ≥0
  β : V → J → ℝ

@[simps] def Test.comp (x : Test P V J) (γ : Γ) : Test P V J := ⟨x.S, fun v j z => x.θ v j (γ • z), x.β⟩

open Classical in
def Test.order [Fintype V] (x : Test P V J) (top : ℝ) : ℝ := ∑ v, if v ∈ x.S then ∑ j, x.β v j else top

namespace Cross
variable (X : Cross P Γ H V J) {v : V} {θ : J → P → ℝ≥0} {A B : Set (J → P → ℝ≥0)} {g : H}

def weight (v : V) : Set (J → P → ℝ≥0) → H → P → ℝ≥0 := spanWeight (X.p v) (X.leaves v)

open Classical in
def axis (v : V) (θ : J → P → ℝ≥0) (j : J) (g : H) (z : P) : ℝ≥0 := if g ∈ X.leaves v θ then θ j z ^ X.p v j else 1

open Classical in
theorem weight_singleton (v θ g z) : X.weight v {θ} g z = if g ∈ X.leaves v θ then univ.sup fun j => θ j z ^ X.p v j else 1 := by
  rw [weight, spanWeight]; split_ifs with h
  · rw [show {x | x ∈ ({θ} : Set _) ∧ g ∈ X.leaves v x} = {θ} by grind, finprod_mem_singleton]
  · rw [show {x | x ∈ ({θ} : Set _) ∧ g ∈ X.leaves v x} = ∅ by grind, finprod_mem_empty]

open Classical in
theorem exists_prod (v R) {C} (c : IsCompact C) :
    ∃ E : Finset _, ∀ A, ∀ g ∈ C, ∀ z ∈ region P R, X.weight v A g z = ∏ θ ∈ E, if θ ∈ A then X.weight v {θ} g z else 1 := by
  refine (X.finite v R c).imp fun E h A g m z r => ?_
  simp only [weight_singleton, ← ite_and, ← prod_filter]
  exact finprod_cond_eq_prod_of_cond_iff _ fun {θ} n => ⟨fun k => mem_filter.2 ⟨by_contra fun e => n (h g m z r θ e k.2), k⟩, fun k => (mem_filter.1 k).2⟩

open Classical in
theorem exists_prod_at (v g z) : ∃ E : Finset _, ∀ A, X.weight v A g z = ∏ θ ∈ E, if θ ∈ A then X.weight v {θ} g z else 1 :=
  let ⟨R, r⟩ := exists_region z; (X.exists_prod v R (isCompact_singleton (x := g))).imp fun _ h A => h A g rfl z r

theorem singleton_le_one (v θ g z) : X.weight v {θ} g z ≤ 1 := by
  rw [weight_singleton]; split_ifs with h; exacts [Finset.sup_le fun j _ => pow_le_one' (X.le_one h j z) _, le_rfl]

@[simp] theorem weight_empty (v g z) : X.weight v ∅ g z = 1 := by simp [weight, spanWeight]

theorem weight_mul_le {C} (l : C ⊆ A ∪ B) (v g z) : X.weight v A g z * X.weight v B g z ≤ X.weight v C g z := by
  obtain ⟨E, e⟩ := X.exists_prod_at v g z
  rw [e A, e B, e C, ← prod_mul_distrib]
  refine prod_le_prod fun θ _ => ?_
  have o := X.singleton_le_one v θ g z
  split_ifs <;> first | grind | simp [o, mul_le_one', mul_le_of_le_one_left']

theorem weight_anti (l : A ⊆ B) (v g z) : X.weight v B g z ≤ X.weight v A g z := by simpa using X.weight_mul_le (A := ∅) (B := B) (C := A) (by simpa) v g z
theorem weight_le_one (v A g z) : X.weight v A g z ≤ 1 := by simpa using X.weight_anti A.empty_subset v g z

theorem weight_le (a : θ ∈ A) (m : g ∈ X.leaves v θ) (z) : X.weight v A g z ≤ univ.sup fun j => θ j z ^ X.p v j :=
  (X.weight_anti (Set.singleton_subset_iff.2 a) v g z).trans (by simp only [weight_singleton, m, ite_true, le_rfl])

theorem isWeight (v A) : IsWeight fun _ : σ => X.weight v A := .of_locally fun R C c => by
  classical
  obtain ⟨E, e⟩ := X.exists_prod v R c
  refine ⟨_, .prod (s := E) (ρ := fun θ _ g z => if θ ∈ A then X.weight v {θ} g z else 1) fun θ _ => ?_, fun _ g m z r => e A g m z r⟩
  by_cases h : θ ∈ A <;> simp only [h, ite_true, ite_false]; swap; exact .const 1
  exact ⟨fun _ => (isStep_mem (X.measurable v θ)).mono fun g g' e => by simp only [weight_singleton, e],
    fun _ _ => ⟨0, .of_forall fun _ _ _ => by simpa using X.singleton_le_one ..⟩⟩

theorem isSemiAfterTwist_twist_weight (v A) : IsSemiAfterTwist σ (X.twist v) (X.weight v A) := ⟨X.isWeight v A, X.weight_le_one v A, (X.nef_twist v).choose_spec.isWeight.mul (X.isWeight v A),
  let ⟨𝕜, h⟩ := X.semi v A; (eventually_ge_atTop 𝕜).mono fun _ l R g => (h R g).imp fun _ h => ⟨h.1, h.2.mono l⟩⟩

theorem controlled_axis_by_twist (v θ j) : IsSemiAfterTwist σ (X.twist v) (X.axis v θ j) := by
  classical
  unfold axis
  obtain e | ⟨g, m⟩ := (X.leaves v θ).eq_empty_or_nonempty
  · simpa [e] using IsSemiAfterTwist.one (σ := σ) (H := H) (X.nef_twist v).choose_spec.isNef
  have o (z) := pow_le_one' (X.le_one m j z) (X.p v j)
  refine ⟨.ite (X.measurable v θ) (isWeight_of_le_one fun _ => o) (.const 1), fun _ z => by split_ifs <;> simp [o], .of_nef ?_⟩
  simpa using IsNef.ite (σ := σ) (X.measurable v θ) (X.nef m j).choose_spec.isNef (X.nef_twist v).choose_spec.isNef

theorem weight_smul (v) (γ : Γ) (g z) : X.weight v .univ (γ • g) (γ • z) = X.weight v .univ g z :=
  finprod_mem_eq_of_bijOn (fun θ j z => θ j (γ • z)) (Set.InvOn.bijOn (f' := fun θ j z => θ j (γ⁻¹ • z)) ⟨fun _ _ => by simp, fun _ _ => by simp⟩
    (fun _ h => ⟨trivial, X.smul_mem h.2⟩) fun _ h => ⟨trivial, X.smul_mem (by simpa using h.2)⟩) fun _ _ => rfl

theorem exists_nearest (v R) {C} (c : IsCompact C) :
    ∃ (E : Finset _) (B : ℝ≥0), ∀ g ∈ C, ∀ z ∈ region P R, ∃ θ ∈ E, X.weight v {θ} g z ≤ B * X.weight v .univ g z := by
  classical
  obtain ⟨E, e⟩ := X.exists_prod v R c
  choose η p h using fun θ => X.apart v θ c
  obtain ⟨ε, ⟨q, o⟩, l⟩ := (Eventually.and (Ioo_mem_nhdsGT (one_pos (α := ℝ≥0))) (E.eventually_all.2 fun θ _ => nhdsWithin_le_nhds (eventually_lt_nhds (p θ)))).exists
  refine ⟨insert 0 E, (ε ^ #E)⁻¹, fun g m z r => ?_⟩
  simp only [le_inv_mul_iff₀ (pow_pos q _)]
  by_cases! k : ∀ θ ∈ E, ε ≤ X.weight v {θ} g z
  · exact ⟨0, by simp, mul_le_of_le_of_le_one (by simpa [e .univ g m z r] using pow_card_le_prod _ _ _ k) (X.weight_le_one ..)⟩
  obtain ⟨θ, a, b⟩ := k
  refine ⟨θ, by simp [a], le_trans (mul_le_mul_left ((pow_le_of_le_one zero_le o.le (card_ne_zero_of_mem a)).trans ?_) _) (X.weight_mul_le (A := {θ}ᶜ) (Set.compl_union_self _).ge ..)⟩
  exact ((lt_max_iff.1 ((l θ a).trans_le (h θ g m z))).resolve_left b.not_gt).le

def withLargerTwist (σ : Scale) (ω : P → ℝ≥0) (pos : ∀ z, 0 < ω z) (h : ∀ v, ∃ τ, (IsNef fun (_ : σ) (_ : H) => τ) ∧ ∀ z, ω z = τ z * X.twist v z) [Nonempty H] :
    Cross P Γ H V J := { X with
  twist _ := ω
  twist_pos _ := pos
  nef_twist v := let ⟨_, n, e⟩ := h v; (n.mul (X.nef_twist v).choose_spec.isNef).nef.exists.imp fun _ k => funext e ▸ k (Classical.arbitrary H)
  nef {v _ g} m j := let ⟨_, n, e⟩ := h v; (n.mul (X.nef m j).choose_spec.isNef).nef.exists.imp fun _ k => by simpa only [e, mul_assoc] using k g
  semi v A := let ⟨_, n, e⟩ := h v; by simpa only [e, mul_assoc, weight] using ((IsSemi.of_nef n).mul (X.isSemiAfterTwist_twist_weight v A).3).2.exists }

def Across (ρ : σ → H → P → ℝ≥0) : Prop :=
  ∀ (S : Finset V) (θ : V → J → P → ℝ≥0) g, (∀ v ∈ S, g ∈ X.leaves v (θ v)) → IsAxes (uncurry θ) (S ×ˢ univ) fun z i g => ρ i g z

def Has (x : Test P V J) (g : H) : Prop := 0 ≤ x.β ∧ ∀ v ∈ x.S, g ∈ X.leaves v (x.θ v)

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (L : Cuts K P H)

def box (x : Test P V J) : L.Sub := ⨆ n ∈ x.S ×ˢ univ, L.vanishTo (uncurry x.θ n) (X.p n.1 n.2 * x.β n.1 n.2)

def ker (O : Test P V J → H → Prop) : L.Sub := ⨅ (x) (Z) (_ : MeasurableSet Z) (_ : ∀ g ∈ Z, X.Has x g ∧ O x g), (X.box L x).comap (L.only Z)

variable {X L} {O O' : Test P V J → H → Prop} {s : L.Fun}

theorem mem_box {x : Test P V J} (m : v ∈ x.S) (j) (h : s ∈ L.vanishTo (x.θ v j) (X.p v j * x.β v j)) : s ∈ X.box L x := mem_biSup (v, j) (by simpa) h

theorem mem_ker : s ∈ X.ker L O ↔ ∀ x Z, MeasurableSet Z → (∀ g ∈ Z, X.Has x g ∧ O x g) → L.only Z s ∈ X.box L x := by
  simp only [ker, Submodule.mem_iInf, Submodule.mem_comap]

theorem mem_ker_of (h : ∀ x Z, MeasurableSet Z → (∀ g ∈ Z, X.Has x g ∧ O x g) → ∀ g ∈ Z, L.only Z s ∈ X.box L x) : s ∈ X.ker L O :=
  mem_ker.2 fun x Z m k => Z.eq_empty_or_nonempty.elim (fun e => by simp [e]) fun ⟨g, o⟩ => h x Z m k g o

theorem ker_anti (l : ∀ x g, X.Has x g → O x g → O' x g) : X.ker L O' ≤ X.ker L O := fun _ h =>
  mem_ker.2 fun x Z m k => mem_ker.1 h x Z m fun g o => ⟨(k g o).1, l x g (k g o).1 (k g o).2⟩

theorem only_mem_ker {Y} (m : MeasurableSet Y) (h : s ∈ X.ker L O') (l : ∀ x, ∀ g ∈ Y, X.Has x g → O x g → O' x g) : L.only Y s ∈ X.ker L O :=
  mem_ker.2 fun x Z a k => only_only a m s ▸ mem_ker.1 h x _ (a.inter m) fun g o => ⟨(k g o.1).1, l x g o.2 (k g o.1).1 (k g o.1).2⟩

theorem ker_inf (m : ∀ x, MeasurableSet {g | O x g}) : X.ker L O ⊓ X.ker L (fun x g => O' x g ∧ ¬O x g) ≤ X.ker L O' := fun s h =>
  mem_ker.2 fun x Z a k => by
    rw [← Z.inter_union_sdiff {g | O x g}, only_union (a.inter (m x)) (a.diff (m x)) (by grind)]
    exact add_mem (mem_ker.1 h.1 x _ (a.inter (m x)) fun g o => ⟨(k g o.1).1, o.2⟩) (mem_ker.1 h.2 x _ (a.diff (m x)) fun g o => ⟨(k g o.1).1, (k g o.1).2, o.2⟩)

theorem _root_.SteinbergForms.Lam.act_mem_vanishTo [IsFoliation P Γ H] {L : Label K P Γ H} {s : L.Fun} {θ : P → ℝ≥0} {t} (j) (γ : Γ) (o : ∀ z, θ z ≤ 1)
    (h : s ∈ L.vanishTo (fun z => θ (γ • z)) t) : L.act j γ s ∈ L.vanishTo θ t :=
  let ⟨_, w, l⟩ := h
  ⟨_, w.translate j γ, Label.le_act l (w.mul (isWeight_of_le_one fun _ _ => pow_le_one' (o _) _)) fun _ => .of_forall fun i g _ _ z _ => by
    simp [Cocycle.translate, mul_assoc]⟩

theorem series_mem_ker [IsFoliation P Γ H] {L : Label K P Γ H} {s : L.Fun} {ρ : σ → H → P → ℝ≥0} (a : X.Across ρ)
    (inv : ∀ x (γ : Γ) g, O x (γ • g) → O (x.comp γ) g) (j) (h : s ∈ X.ker L.toCuts O) : L.series j s ∈ X.ker L.toCuts O := mem_ker_of fun x Z m k g o => by
  lamination_instances P Γ H
  have ax := a x.S x.θ g (k g o).1.2
  refine tsum_mem (s := (X.box L.toCuts x).comap (L.only Z)) ((ax.isClosed _).preimage (continuous_only Z)) fun γ => ?_
  rw [Submodule.mem_comap, ← smul_inv_smul γ Z, ← Label.act_only γ (m.const_smul _)]
  refine map_mem_biSup _ (mem_ker.1 h (x.comp γ) _ (m.const_smul γ⁻¹) fun g o => ?_) fun n m s h => mem_biSup n m (act_mem_vanishTo j γ (ax.le_one m) h)
  obtain ⟨⟨p, a⟩, b⟩ := k _ (Set.mem_inv_smul_set_iff.1 o)
  exact ⟨⟨p, fun v m => X.smul_mem (a v m)⟩, inv x γ g b⟩

end Cross
end SteinbergForms.Lam
