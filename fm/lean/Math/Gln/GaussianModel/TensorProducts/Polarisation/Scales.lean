import Gln.GaussianModel.TensorProducts.Polarisation.QuadraticErrorBoundsCost.Rules

noncomputable section
namespace GaussianTensorProducts.Polar
open Grand.Limit Filter

variable {ι : Type} (R : ι → ℝ)

def above (C : (ι → ℝ) → Prop) (z : C fun _ => 0) (m : ∀ {a b}, C a → C b → C fun i => max (a i) (b i)) : Filter (ι → ℝ) where
  sets := {S | ∃ K, C K ∧ ∀ Q, C Q → K ≤ Q → Q ∈ S}
  univ_sets := ⟨_, z, fun _ _ _ => trivial⟩
  sets_of_superset := fun ⟨K, b, h⟩ l => ⟨K, b, fun Q x y => l (h Q x y)⟩
  inter_sets := fun ⟨_, b, h⟩ ⟨_, b', h'⟩ => ⟨_, m b b', fun Q x y => ⟨h Q x (le_sup_left.trans y), h' Q x (le_sup_right.trans y)⟩⟩

instance {C : (ι → ℝ) → Prop} {z m} : (above C z m).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨K, b, h⟩ => ⟨K, h K b le_rfl⟩

abbrev huge : Filter (ι → ℝ) := above (Bounded R) (.const _) .max
abbrev faint : Filter (ι → ℝ) := above (Negligible R) .zero .max

variable {R} {Q δ t : ι → ℝ}

theorem huge_ge (b : Bounded R Q) : ∀ᶠ K in huge R, ∀ i, Q i ≤ K i := ⟨Q, b, fun _ _ l => l⟩
theorem huge_one : ∀ᶠ K in huge R, Bounded R K ∧ ∀ i, 1 ≤ K i := ⟨_, .const 1, fun _ b l => ⟨b, l⟩⟩
theorem faint_ge (b : Negligible R δ) : ∀ᶠ ε in faint R, ∀ i, δ i ≤ ε i := ⟨δ, b, fun _ _ l => l⟩
theorem faint_zero : ∀ᶠ δ in faint R, Negligible R δ ∧ ∀ i, 0 ≤ δ i := ⟨_, .zero, fun _ b l => ⟨b, l⟩⟩

variable (R) in
def tiny : Filter (ι → ℝ) := (huge R).map fun K i => (K i)⁻¹

instance : (tiny R).NeBot := map_neBot

theorem tiny_pos : ∀ᶠ ε in tiny R, Bounded R ε ∧ (Bounded R fun i => (ε i)⁻¹) ∧ ∀ i, 0 < ε i := eventually_map.2 <| huge_one.mono fun _ ⟨b, l⟩ =>
  ⟨.inv_of_le one_pos l, by simpa, fun i => inv_pos.2 (one_pos.trans_le (l i))⟩

theorem tiny_le (b : Bounded R Q) : ∀ᶠ ε in tiny R, ∀ i, ε i * Q i ≤ 1 := eventually_map.2 <|
  (huge_one.and (huge_ge b)).mono fun _ h i => inv_mul_le_one_of_le₀ (h.2 i) (zero_le_one.trans (h.1.2 i))

theorem tiny_le_mul (b : Bounded R Q) : ∀ᶠ ε in tiny R, ∀ i {x y}, 0 ≤ y → x ≤ Q i * y → ε i * x ≤ y := (tiny_pos.and (tiny_le b)).mono fun _ h i _ _ z l =>
  (mul_le_mul_of_nonneg_left l (h.1.2.2 i).le).trans (mul_assoc _ (Q i) _ ▸ mul_le_of_le_one_left z (h.2 i))

variable {I P : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {u v : ι → P → ℝ} {S : ι → Set P} {𝒯 : Theory R P}

theorem huge_size : BoundedSize R u → ∀ᶠ K in huge R, ∀ i p, |u i p| ≤ K i * majorant p | ⟨_, b, h⟩ => (huge_ge b).mono fun _ l i => (h i).mono (l i)

theorem huge_gauge (h : BoundedSize R u) (b : Bounded R fun i => Real.exp |t i|) : ∀ᶠ K in huge R, ∀ i p, |u i p| ≤ K i * majorant (flow (t i) p) :=
  (huge_size (Pos.size_flow (t := (-t ·)) (by simpa) h)).mono fun _ l i p => by simpa [flow_flow, flow_zero] using l i (flow (t i) p)

theorem tiny_of_huge {g : ι → P → ℝ} (z : ∀ i p, 0 < g i p) (h : ∀ᶠ K in huge R, ∀ i p, |u i p| ≤ K i * g i p) : ∀ᶠ ε in tiny R, ∀ i p, |ε i * u i p| ≤ g i p :=
  let ⟨_, b, l⟩ := (huge_one.and h).exists
  (tiny_pos.and (tiny_le_mul b.1)).mono fun _ h i p => by rw [abs_mul, abs_of_pos (h.1.2.2 i)]; exact h.2 i (z i p).le (l i p)

theorem tiny_size (h : BoundedSize R u) : ∀ᶠ ε in tiny R, ∀ i p, |ε i * u i p| ≤ majorant p := tiny_of_huge (fun _ => majorant_pos) (huge_size h)

variable (R S u v) in
abbrev AtMost : Prop := ∀ᶠ δ in faint R, ∀ i, ∀ p ∈ S i, u i p ≤ v i p + δ i * majorant p

theorem atMost_of (d : Negligible R δ) (h : ∀ i, ∀ p ∈ S i, u i p ≤ v i p + δ i * majorant p) : AtMost R u v S :=
  (faint_ge d).mono fun _ l i p m => (h i p m).trans (by have := majorant_pos p; grw [l i])

theorem AtMost.out (h : AtMost R u v S) : ∃ δ : ι → ℝ, Negligible R δ ∧ (∀ i, 0 ≤ δ i) ∧ ∀ i, ∀ p ∈ S i, u i p ≤ v i p + δ i * majorant p :=
  (faint_zero.and h).exists.imp fun _ => and_assoc.1

theorem huge_below : 𝒯.Below u v → ∀ᶠ K in huge R, AtMost R (|u · ·|) (fun i p => K i * |v i p|) 𝒯.good
  | ⟨_, _, b, d, h⟩ => (huge_ge b).mono fun _ l => atMost_of d fun i p m => (h i p m).trans (by grw [l i])

theorem tiny_below : 𝒯.Below u v → ∀ᶠ ε in tiny R, AtMost R (fun i p => |ε i * u i p|) (|v · ·|) 𝒯.good
  | ⟨_, _, b, d, h⟩ => (tiny_pos.and (tiny_le b)).mono fun _ ⟨⟨e, _, z⟩, l⟩ => atMost_of (e.mul_negligible d) fun i p m => by
    rw [abs_mul, abs_of_pos (z i)]
    linarith [mul_le_mul_of_nonneg_left (h i p m) (z i).le, mul_le_of_le_one_left (abs_nonneg (v i p)) (l i)]

@[simps] def _root_.GaussianTensorProducts.Theory.only (𝒯 : Theory R P) (S : ι → Set P) : Theory R P := ⟨fun i => 𝒯.good i ∩ S i, fun _ _ => 0, fun _ => majorant⟩

theorem _root_.GaussianTensorProducts.Theory.Below.only (h : 𝒯.Below u v) (S) : (𝒯.only S).Below u v := h.shrink fun _ => Set.inter_subset_left
theorem le_only : 𝒯.full.TheoryLe (𝒯.only S) := ⟨fun _ => Set.inter_subset_left, .refl, .zero⟩

theorem _root_.GaussianTensorProducts.Theory.Standard.exists_part (h : 𝒯.Standard u) (c : ∀ i, IsConvex (𝒯.hodge i)) (s : BoundedSize R 𝒯.hodge) :
    ∃ (v : ι → P → ℝ) (Λ : ι → ℝ), 𝒯.Vertical v ∧ BoundedSize R v ∧ Bounded R Λ ∧
      ∀ i, 1 ≤ Λ i ∧ IsConvex (fun p => 𝒯.hodge i p / 8 + v i p) ∧ IsConvex fun p => Λ i * (𝒯.hodge i p / 8 + v i p) - u i p := by
  obtain ⟨a, b, v⟩ := h.vertical
  have one (i) : 1 ≤ 8 * big (a i) := by linarith [one_le_big (a i)]
  have inv := Bounded.inv_of_le (R := R) one_pos one
  refine ⟨_, _, v.const_mul inv, (h.size.sub (s.mul b)).mul inv, (Bounded.const 8).mul b.big, fun i => ?_⟩
  have z := big_pos (a i)
  have k := (c i).const_mul (sub_nonneg.2 (le_big (a i)))
  exact ⟨one i, ((k.add (h.1 i)).div_const (zero_le_one.trans (one i))).congr fun _ => by field_simp; ring, k.congr fun _ => by field_simp; ring⟩

end GaussianTensorProducts.Polar
