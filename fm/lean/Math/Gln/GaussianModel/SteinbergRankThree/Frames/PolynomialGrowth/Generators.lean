import Gln.GaussianModel.SteinbergRankThree.Frames.PolynomialGrowth.DenseFunctions
import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.Actions
import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.Plateau
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Presentation

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Real

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {H : HaarGroup} {P : Type} [MulAction H P] {S : Surface Ω H P} {ι : Type} [Finite ι]
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] (v : S.Var) {B : Ω.Sub ι} {C : ℕ}

omit [IsRich Ω] in
variable (S) in
theorem plateau_cell (t) : ∀ᶠ α in plateau H t, S.IsCell α := ((plateau_support S.nhd_mem).and plateau_ne_zero).mono fun _ h => ⟨h.1, h.2⟩

def holderClass (C : ℕ) : Class Ω where
  Mem B := v.field B ∧ ∃ k, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ α in plateau H (ε ^ C), v.acts α B B ≤ k * ε
  top := ⟨v.field.top, 0, .of_forall fun _ => (plateau_cell S _).mono fun _ e => by simp [v.acts_const_left e v.field.top v.const.top]⟩
  inf := fun {_ _ X Y} ⟨x, k, a⟩ ⟨y, l, b⟩ => ⟨v.field.inf x y, k + l, by
    filter_upwards [a, b] with ε a b
    filter_upwards [a, b, plateau_cell S _] with α a b e
    linarith [v.acts_sup_add_inf e x y X Y, v.acts_nonneg α (X ⊔ Y) (X ⊔ Y)]⟩
  map := fun ⟨x, k, a⟩ => ⟨v.field.map x, k, a.mono fun ε a => by
    filter_upwards [a, plateau_cell S _] with α a e
    rw [← v.acts_comap e (v.field.map x)]
    exact (v.acts_mono e (v.field.comap (v.field.map x)) x le_rfl (Lin.Sub.map_le_iff.1 le_rfl)).trans a⟩
  comap := fun ⟨x, k, a⟩ => ⟨v.field.comap x, k, a.mono fun ε a => by
    filter_upwards [a, plateau_cell S _] with α a e
    rw [v.acts_comap e x]
    exact (v.acts_mono e x x (Lin.Sub.map_le_iff.2 le_rfl) le_rfl).trans a⟩

variable {v}

theorem holderClass_perm (b : v.holderClass C B) (g) : v.holderClass C (perm g B) := ⟨v.field.perm_mem g b.1, b.2.imp fun _ a => a.mono fun ε a => by
  filter_upwards [a, plateau_cell S _] with α a e
  rwa [v.acts_perm e b.1]⟩

theorem holderAlong_of_class (b : v.holderClass C B) : v.HolderAlong B := by
  obtain ⟨k, h⟩ := b.2
  refine ⟨2 * C, ?_⟩
  filter_upwards [(Coordinates.tendsto_pow_nhdsGT two_ne_zero).eventually h, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (((continuous_const_mul k).tendsto' 0 0 (mul_zero k)).eventually_le_const one_pos)] with ε h (p : 0 < ε) (l : k * ε ≤ 1)
  rw [pow_mul]
  exact h.mono fun α h => h.trans (by nlinarith)

namespace Symmetries
variable (R : v.Symmetries Φ)

theorem act_mem_field (b : R.field B) (g) : R.field (v.act g B) := let ⟨φ, _, e⟩ := R.translate g; e b ▸ R.act.mem φ b

def uniformClass : Class Ω where
  Mem B := R.field B ∧ ∀ (φ) (𝒦 : Set H), IsCompact 𝒦 → ∃ C, ∀ g ∈ 𝒦, ∀ s, (v.degreeGauge 0).IsBoundedOnFrames (R.act (φ * R.Fr s) (v.act g B)) (C * exp s)
  top := ⟨R.field.top, fun _ _ _ => ⟨0, fun _ _ _ => by simpa using Gauge.IsBoundedOnFrames.const (Class.top _)⟩⟩
  inf a b := ⟨R.field.inf a.1 b.1, fun φ 𝒦 c => let ⟨C, h⟩ := a.2 φ 𝒦 c; let ⟨D, k⟩ := b.2 φ 𝒦 c; ⟨C + D, fun g m s => by
    rw [PHom.map_inf _ (R.field_le a.1) (R.field_le b.1), PHom.map_inf _ (R.act_mem_field a.1 g) (R.act_mem_field b.1 g), add_mul]
    exact (h g m s).inf (k g m s)⟩⟩
  map a := ⟨R.field.map a.1, fun φ 𝒦 c => (a.2 φ 𝒦 c).imp fun _ h g m s => by
    rw [PHom.map_map _ _ (R.field_le a.1), PHom.map_map _ _ (R.act_mem_field a.1 g)]; exact (h g m s).map _⟩
  comap a := ⟨R.field.comap a.1, fun φ 𝒦 c => (a.2 φ 𝒦 c).imp fun _ h g m s => by
    rw [PHom.map_comap _ _ (R.field_le a.1), PHom.map_comap _ _ (R.act_mem_field a.1 g)]; exact (h g m s).comap _⟩

theorem uniformClass_perm (b : R.uniformClass B) (p) : R.uniformClass (perm p B) :=
  ⟨R.field.perm_mem p b.1, fun φ 𝒦 c => (b.2 φ 𝒦 c).imp fun _ h g m s => by
    rw [(v.act g).map_perm p (R.field_le b.1), (R.act _).map_perm p (R.act_mem_field b.1 g)]; exact (h g m s).copy p⟩

theorem hasSteady_of_generators {I : Type*} {A : I → Ω.Sub ι} (l : R.field ≤ R.const.adjoin A) (u : ∀ i, R.uniformClass (A i))
    (h : ∀ i, v.holderClass C (A i)) : R.HasDenseSteady := by
  let Q := R.uniformClass ⊓ v.holderClass C
  let F : SubField Ω := ⟨Q.closure, Class.closed_closure _, fun g _ x => ((Class.closed_closure Q).preimage (perm g)).closure_le.2
    (fun _ _ _ (q : Q _) => Q.le_closure ⟨R.uniformClass_perm q.1 g, holderClass_perm q.2 g⟩) x⟩
  have k : R.const.adjoin A ≤ F := by
    refine SubField.adjoin_le.2 ⟨fun _ _ X c => Q.le_closure ?_, fun i => Q.le_closure ⟨u i, h i⟩⟩
    have x := R.const_le c
    refine ⟨⟨R.le c, fun _ _ _ => ⟨0, fun g _ s => ?_⟩⟩, v.const_le x, 0, .of_forall fun _ => (plateau_cell S _).mono fun _ e => ?_⟩
    · rw [v.act_const g x, zero_mul]; exact .const (R.const_le (R.act_const _ c))
    · simp [v.acts_const_left e (v.const_le x) x]
  intro X x ε p
  obtain ⟨B, b, d⟩ := Class.closure_iff.1 (k (l x)) ε p
  exact ⟨B, ⟨b.1.1, fun φ _ => b.1.2 φ _, holderAlong_of_class b.2⟩, d.le⟩

end Symmetries
end SteinbergRankThree.Surface.Var
