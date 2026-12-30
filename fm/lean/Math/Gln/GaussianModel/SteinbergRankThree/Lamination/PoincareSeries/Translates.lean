import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Products.Mixtures
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Product

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] {ρ ρ' : σ → H → P → ℝ≥0}

variable (P) in
theorem exists_region_smul [LeafAction P Γ] (γ : Γ) (R) : ∃ R', ∀ z ∈ region P R, γ • z ∈ region P R' := (LeafAction.isFn γ).exists_mapsTo R

variable [IsFoliation P Γ H]

namespace Label

variable {L : Label K P Γ H} {Z : Set H} {f : σ → P → Cl} {𝕜 : Coef}

variable (L) in
theorem measurable_window : MeasurableSet L.window := by lamination_instances P Γ H; exact L.isOpen_window.measurableSet

theorem measurable_smul (_ : Label K P Γ H) (m : MeasurableSet Z) (γ : Γ) : MeasurableSet (γ • Z) := by
  lamination_instances P Γ H; exact m.const_smul γ

variable (L) in
theorem measurable_smul_window (γ : Γ) : MeasurableSet (γ • L.window) := L.measurable_smul L.measurable_window γ

theorem in_move {γ : Γ} {R R'} {τ τ' : σ → P → ℝ≥0} {s} (h : L.In (fun i => Sec 𝕜 (region P R') (τ' i)) s)
    (m : ∀ z ∈ region P R, γ⁻¹ • z ∈ region P R') (l : ∀ i, ∀ z ∈ region P R, τ' i (γ⁻¹ • z) ≤ τ i z) :
    L.In (fun i => Sec 𝕜 (region P R) (τ i)) fun z => L.move γ (γ⁻¹ • z) * s (γ⁻¹ • z) := by
  lamination_instances P Γ H
  refine ((L.lies γ R' (.of_forall fun i => ?_) h.lies).apply ()).mono (.of_forall fun i => ?_)
  · rintro _ ⟨v, a, rfl⟩
    exact ⟨fun _ => ⟨_, a.1⟩, fun f b => ⟨_, Integral.mul_mem_Sec ⟨b.1.mono bot_le, b.2⟩ a, rfl⟩⟩
  · rintro _ ⟨_, ⟨_, ⟨v, a, rfl⟩, rfl⟩, rfl⟩
    exact ⟨a.1.comp ((LeafAction.isFn _).mono bot_le), fun z n => (a.2 _ (m z n)).trans (l i z n)⟩

theorem push_apply (γ : Γ) (s : L.Fun) (z) : L.push γ s z = L.move γ (γ⁻¹ • z) * s (γ⁻¹ • z) := by
  lamination_instances P Γ H
  suffices h : ∀ s z, L.push γ s (γ • z) = L.move γ z * s z by simpa using h s (γ⁻¹ • z)
  rw [push]
  refine Classical.epsilon_spec (p := fun Φ : L.End => ∀ s z, Φ s (γ • z) = L.move γ z * s z)
    ⟨⟨⟨fun s => .mk (fun z => L.move γ (γ⁻¹ • z) * s (γ⁻¹ • z)) fun R => ?_, ?_⟩, ?_⟩, ?_⟩
  · obtain ⟨R', m⟩ := exists_region_smul P γ⁻¹ R
    exact (s.exists_bdd R').imp fun t h => in_move h m fun _ _ _ => le_rfl
  · intros; ext1; simp [mul_add]
  · intros; ext1; simp [mul_assoc]
  · simp

theorem bdd_push {γ : Γ} {R R' t} {s : L.Fun} (h : L.Bdd R' t s) (m : ∀ z ∈ region P R, γ⁻¹ • z ∈ region P R') : L.Bdd R t (L.push γ s) :=
  funext (push_apply γ s) ▸ in_move h m fun _ _ _ => le_rfl

@[fun_prop] theorem continuous_push (γ : Γ) : Continuous (L.push γ) := by
  lamination_instances P Γ H
  exact Jets.continuous_of_bdd fun R => (exists_region_smul P γ⁻¹ R).imp fun _ m => ⟨0, fun s t h => by simpa using bdd_push h m⟩

theorem push_one : L.push 1 = L.only .univ := by ext s z : 2; simp [push_apply, L.move_one, Cuts.only_apply]

theorem push_only (γ : Γ) (m : MeasurableSet Z) (s : L.Fun) : L.push γ (L.only Z s) = L.only (γ • Z) (L.push γ s) := by
  ext1; simp only [push_apply, Cuts.only_apply, ← mul_assoc, L.move_cut _ _ m]

theorem push_push (γ δ : Γ) (s : L.Fun) : L.push γ (L.push δ s) = L.only (γ • L.window) (L.push (γ * δ) s) := by
  ext1 z
  have h := L.move_mul γ δ ((γ * δ)⁻¹ • z)
  simp only [L.move_cut _ _ (L.measurable_smul_window _), mul_inv_rev, mul_smul, smul_inv_smul] at h
  simp only [push_apply, Cuts.only_apply, ← mul_assoc, h, mul_inv_rev, mul_smul]

theorem app_push_app (γ : Γ) {A B B'} (a : IsOper A) (b : IsOper B) (b' : IsOper B')
    (h : ∀ᶠ i in σ.𝒰, ∀ f g : P → Cl, IsFn ⊥ f → IsFn ⊥ g → (A i fun z => (g * B i f) (γ⁻¹ • z)) = fun z => (g * B' i f) (γ⁻¹ • z)) (s : L.Fun) :
    L.app A (L.push γ (L.app B s)) = L.push γ (L.app B' s) := by
  lamination_instances P Γ H
  obtain ⟨𝕜, ⟨l, -⟩, l', -⟩ := (b.eventually.and b'.eventually).exists
  refine DFunLike.coe_injective (Jets.Takes.app_eq ⟨𝕜, fun R => ?_⟩ a)
  obtain ⟨R₁, m⟩ := exists_region_smul P γ⁻¹ R
  obtain ⟨R₂, t, u⟩ := b.bound R₁
  obtain ⟨t', v⟩ := s.exists_bdd (R₂ + 1)
  have k := L.lies γ R₁ (Λ := fun i => Set.image2 (fun g f k => g * ![B, B'] k i f) (Integral ⊥ (region P R₁)) (Sec ⊥ (region P R₂) fun _ => size t' i))
    ?_ ((v.lies_app (A := ![B, B']) (by simp [b, b'])).mono (.of_forall fun i => ?_))
  rotate_left
  · filter_upwards [l, l'] with i l l'
    rintro _ ⟨g, x, f, y, rfl⟩
    refine ⟨fun k => ⟨𝕜, (x.1.mono bot_le).mul ?_⟩, fun g' x' => ⟨_, mul_mem x' x, f, y, by simp [mul_assoc]⟩⟩
    fin_cases k; exacts [l.isFn (y.1.mono bot_le), l'.isFn (y.1.mono bot_le)]
  · rintro _ ⟨f, y, rfl⟩; exact ⟨1, one_mem _, f, y, by simp⟩
  refine ⟨t + t', ?_⟩
  convert k.mono ?_ using 1
  · ext k z : 2; fin_cases k <;> exact push_apply ..
  · filter_upwards [l, u, h] with i l u h
    rintro _ ⟨_, ⟨g, x, f, y, rfl⟩, rfl⟩
    have w := Integral.mul_mem_Sec (𝕜 := 𝕜) ⟨x.1.mono bot_le, x.2⟩ ⟨l.isFn (y.1.mono bot_le), u _ _ f y⟩
    refine ⟨_, ⟨w.1.comp ((LeafAction.isFn γ⁻¹).mono bot_le), fun z n => size_add t t' i ▸ w.2 _ (m z n)⟩, ?_⟩
    ext1 k; fin_cases k; exacts [rfl, h f g y.1 x.1]

theorem push_mul (γ : Γ) (h : IsMult f) (s : L.Fun) : L.push γ (L.mul f s) = L.mul (fun i z => f i (γ⁻¹ • z)) (L.push γ s) := by
  lamination_instances P Γ H
  simpa [Jets.mul] using (app_push_app γ (h.comp (LeafAction.isFn γ⁻¹)).isOper .id h.isOper
    (.of_forall fun i _ _ _ _ => funext fun z => mul_left_comm (G := Cl) ..) s).symm

theorem leOver_push {s : L.Fun} (b : L.LeOver 𝕜 s ρ) (w : IsWeight ρ) (γ : Γ) : L.LeOver 𝕜 (L.push γ s) fun i g z => ρ i (γ⁻¹ • g) (γ⁻¹ • z) := by
  classical
  lamination_instances P Γ H
  intro R Z τ m l
  obtain ⟨R', r⟩ := exists_region_smul P γ⁻¹ R
  obtain ⟨t, u⟩ := (w.eventually_le R' L.bounded).exists
  have n := (m.inter L.measurable_window).const_smul γ⁻¹
  convert in_move (τ := τ) (b R' _ (fun i z => if γ • z ∈ region P R then τ i (γ • z) else size t i) n ?_) r (by simp +contextual) using 2
  · simp only [push_apply, ← mul_assoc, L.move_cut _ _ n, smul_inv_smul]
    rw [L.cut_inter m L.measurable_window, L.cut_window, ← L.cut_inter m .univ, Set.inter_univ]
  · filter_upwards [l, u] with i l u g a z c
    split_ifs with k
    · simpa using l _ (Set.mem_inv_smul_set_iff.1 a.1) _ k
    · exact u g (subset_closure a.2) z c

end Label

end SteinbergRankThree.Lam
