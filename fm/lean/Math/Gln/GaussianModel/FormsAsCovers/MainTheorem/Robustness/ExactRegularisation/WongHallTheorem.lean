import Gln.GaussianModel.QuaternionForms.Length.Gauge
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

noncomputable section
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open QuaternionForms Finset Submodule
open scoped ENNReal

variable {Λ V V' α β : Type} [Ring Λ] (G : Gauge Λ) [AddCommGroup V] [Module Λ V] [AddCommGroup V'] [Module Λ V'] [Fintype α] [Fintype β]

variable (V) in
class Short : Prop where
  fin : G (⊤ : Submodule Λ V) ⊥ ≠ ∞

def ln (U : Submodule Λ V) : ℝ := (G U ⊥).toReal

theorem Short.ne [h : Short V G] (U T : Submodule Λ V) : G U T ≠ ∞ := ne_top_of_le_ne_top h.fin (G.mono le_top bot_le)

theorem gauge_pi (U : Submodule Λ V) : G (pi .univ fun _ : α => U) ⊥ = Fintype.card α * G U ⊥ := by
  simpa using G.pi (fun _ : α => U) fun _ => ⊥

instance [h : Short V G] : Short (α → V) G := ⟨by rw [← pi_top (φ := fun _ : α => V) .univ, gauge_pi]; exact ENNReal.mul_ne_top (by simp) h.fin⟩

theorem submoduleLength_nonneg (U : Submodule Λ V) : 0 ≤ ln G U := ENNReal.toReal_nonneg
@[simp] theorem submoduleLength_bot : ln G (⊥ : Submodule Λ V) = 0 := by simp [ln]
theorem length_pi_eq_card_mul₂ (U : Submodule Λ V) : ln G (pi .univ fun _ : α => U) = Fintype.card α * ln G U := by simp [ln, gauge_pi]
theorem length_top_pi_eq_card_mul : ln G (⊤ : Submodule Λ (α → V)) = Fintype.card α * ln G (⊤ : Submodule Λ V) := by rw [← length_pi_eq_card_mul₂, pi_top]

def blk (X : β → α → V →ₗ[Λ] V') : (α → V) →ₗ[Λ] β → V' := .pi fun j => ∑ i, X j i ∘ₗ .proj i
@[simp] theorem blk_apply (X : β → α → V →ₗ[Λ] V') (v j) : blk X v j = ∑ i, X j i (v i) := by simp [blk]

section
variable [Short V G] {U T : Submodule Λ V}

@[gcongr] theorem length_mono_of_le (l : U ≤ T) : ln G U ≤ ln G T := ENNReal.toReal_mono (Short.ne G _ _) (G.mono_left l)

theorem submoduleLength_sup_add_inf (U T : Submodule Λ V) : ln G (U ⊔ T) + ln G (U ⊓ T) = ln G U + ln G T := by
  simp only [ln]; rw [← ENNReal.toReal_add, G.sup_add_inf bot_le, ENNReal.toReal_add] <;> exact Short.ne G _ _

variable [Short V' G] (f : V →ₗ[Λ] V')

theorem submoduleLength_map_add_inf_ker (U) : ln G (U.map f) + ln G (U ⊓ f.ker) = ln G (U : Submodule Λ V) := by
  rw [ln, ln, ← ENNReal.toReal_add (Short.ne G _ _) (Short.ne G _ _), G.map_add_ker]; rfl

theorem submoduleLength_range_add_ker : ln G f.range + ln G f.ker = ln G (⊤ : Submodule Λ V) := by simpa using submoduleLength_map_add_inf_ker G f ⊤

theorem length_le_length_add_length_ker {T : Submodule Λ V'} (l : ∀ v ∈ U, f v ∈ T) : ln G U ≤ ln G T + ln G (U ⊓ f.ker) := by
  linarith [submoduleLength_map_add_inf_ker G f U, length_mono_of_le G (map_le_iff_le_comap.2 l)]

theorem submoduleLength_map_sup_add_inf_comap (U T) : ln G (map f U ⊔ T) + ln G (U ⊓ comap f T) = ln G T + ln G U := by
  have a := submoduleLength_map_add_inf_ker G f (U ⊓ comap f T)
  rw [← map_inf_eq_map_inf_comap, inf_assoc, inf_of_le_right (LinearMap.ker_le_comap f)] at a
  linarith [submoduleLength_sup_add_inf G (map f U) T, submoduleLength_map_add_inf_ker G f U]

variable {𝓛 : Type} [AddCommGroup 𝓛]

open Classical in
def graft (x : 𝓛) (y : β → 𝓛) (X : α → α → 𝓛) (o : α) : Option (β × α) → Option (β × α) → 𝓛
  | none, none => x
  | none, some q => if q.2 = o then y q.1 else 0
  | some _, none => 0
  | some p, some q => if q.1 = p.1 then X p.2 q.2 else 0

theorem ker_graft (ρ : 𝓛 →+ V →ₗ[Λ] V') (x) (y : β → 𝓛) (X o) :
    letI Z := (blk fun p q : α => ρ (X p q)).ker; letI Z' := (blk fun p q => ρ (graft x y X o p q)).ker
    ln G Z' ≤ Fintype.card β * ln G Z + ln G (ρ x).ker ∧
      ln G Z' + ln G (⨆ l, (Z.map (.proj o)).map (ρ (y l))) ≤ Fintype.card β * ln G Z + ln G (Z'.map (.proj none)) := by
  classical
  set Z := (blk fun p q : α => ρ (X p q)).ker; set Z' := (blk fun p q => ρ (graft x y X o p q)).ker
  let P := pi .univ fun _ : β => Z
  let res : (Option (β × α) → V) →ₗ[Λ] β → α → V := .pi fun l => .pi fun m => .proj (some (l, m))
  let f : (β → α → V) →ₗ[Λ] V' := ∑ l, ρ (y l) ∘ₗ .proj o ∘ₗ .proj l
  have mem {v} (m : v ∈ Z') : res v ∈ P ∧ ρ x (v none) + f (res v) = 0 := by
    have e {p : Prop} {_ : Decidable p} (a v) : ρ (if p then a else 0) v = if p then ρ a v else 0 := by split <;> simp
    refine ⟨fun l _ => funext fun p => ?_, ?_⟩
    · simpa [Fintype.sum_option, graft, Fintype.sum_prod_type, e, res] using congrFun m (some (l, p))
    · simpa [Fintype.sum_option, graft, Fintype.sum_prod_type, e, res, f] using congrFun m none
  have zero : res.ker ⊓ (LinearMap.proj none : _ →ₗ[Λ] V).ker = ⊥ := eq_bot_iff.2 fun v m => funext fun
    | none => m.2
    | some p => congrFun₂ m.1 p.1 p.2
  have a := length_le_length_add_length_ker G res fun v m => (mem m).1
  have b := length_le_length_add_length_ker G (U := Z' ⊓ res.ker) (.proj none) (T := (ρ x).ker) fun v m => by simpa [show res v = 0 from m.2] using (mem m.1).2
  have c := length_le_length_add_length_ker G (U := Z' ⊓ (LinearMap.proj none).ker) res (T := P ⊓ f.ker) fun v m => ⟨(mem m.1).1, by simpa [show v none = 0 from m.2] using (mem m.1).2⟩
  rw [inf_assoc, zero, inf_bot_eq, submoduleLength_bot] at b; rw [inf_assoc, inf_comm _ res.ker, zero, inf_bot_eq, submoduleLength_bot] at c
  have d : ⨆ l, (Z.map (.proj o)).map (ρ (y l)) ≤ P.map f := iSup_le <| by
    rintro l _ ⟨_, ⟨v, m, rfl⟩, rfl⟩
    refine ⟨Pi.single l v, fun k _ => by by_cases h : k = l <;> simp_all, ?_⟩
    simp only [f, LinearMap.sum_apply]; rw [sum_eq_single l] <;> simp +contextual
  have p : ln G P = _ := length_pi_eq_card_mul₂ G Z
  constructor <;> linarith [length_mono_of_le G d, submoduleLength_map_add_inf_ker G f P, submoduleLength_map_add_inf_ker G (.proj none) Z']
end

theorem exists_wong_hall {𝓛 : Type} [AddCommGroup 𝓛] {ι : Type*} {A B : ι → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module Λ (A i)] [∀ i, AddCommGroup (B i)]
    [∀ i, Module Λ (B i)] (_ : ∀ i, Short (A i) G) (_ : ∀ i, Short (B i) G) (ρ : ∀ i, 𝓛 →+ A i →ₗ[Λ] B i) (y : β → 𝓛)
    (flat : ∀ (μ : Type) [Fintype μ] [Nonempty μ] (X : μ → μ → 𝓛), ∃ x, ∀ i, Fintype.card μ * ln G (ρ i x).ker ≤ ln G (blk fun p q => ρ i (X p q)).ker)
    {ε : ℝ} (pos : 0 < ε) : ∃ x, ∀ i D, (∀ U, ln G U ≤ ln G (⨆ l, map (ρ i (y l)) U) + D) → ln G (ρ i x).ker ≤ D + ε * ln G (⊤ : Submodule Λ (A i)) := by
  set Hall := fun i D => ∀ U, ln G U ≤ ln G (⨆ l, map (ρ i (y l)) U) + D
  have wong (j : ℕ) : ∃ (μ : Type) (_ : Fintype μ) (o : μ), j ≤ Fintype.card μ ∧ ∀ x, ∃ X : μ → μ → 𝓛, ∀ i D, Hall i D →
      letI Z := (blk fun p q => ρ i (X p q)).ker; ln G Z ≤ Fintype.card μ * ln G (ρ i x).ker ∧
        ln G Z + j * ln G (ρ i x).ker ≤ Fintype.card μ * ln G (ρ i x).ker + ln G (Z.map (.proj o)) + j * D := by
    induction j with
    | zero =>
      refine ⟨Option (Empty × Unit), inferInstance, none, by simp, fun x => ⟨graft x 0 0 (), fun i D _ => ?_⟩⟩
      have := (ker_graft G (β := Empty) (ρ i) x 0 0 ()).1
      simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_empty, Nat.cast_zero, zero_mul, zero_add, add_zero, Nat.cast_one, one_mul] at this ⊢
      exact ⟨this, le_add_of_le_of_nonneg this (submoduleLength_nonneg ..)⟩
    | succ j ih =>
      obtain ⟨μ, _, o, big, ih⟩ := ih
      refine ⟨Option (Option β × μ), inferInstance, none, by simp; nlinarith, fun x => ?_⟩
      obtain ⟨X, ih⟩ := ih x
      refine ⟨graft x (Option.elim · 0 y) X o, fun i D hall => ?_⟩
      obtain ⟨a, b⟩ := ih i D hall
      obtain ⟨c, d⟩ := ker_graft G (ρ i) x (Option.elim · 0 y) X o
      have e := hall ((blk fun p q => ρ i (X p q)).ker.map (.proj o))
      simp only [iSup_option, Option.elim_none, Option.elim_some, _root_.map_zero, Submodule.map_zero, bot_sup_eq] at d
      simp only [Fintype.card_option, Fintype.card_prod] at c d ⊢; push_cast at c d ⊢
      have := mul_le_mul_of_nonneg_left a (Fintype.card β).cast_nonneg
      constructor <;> linarith
  obtain ⟨j, big⟩ := exists_nat_gt (2 / ε)
  have j0 : (0 : ℝ) < j := lt_trans (by positivity) big
  obtain ⟨μ, _, o, le, wong⟩ := wong j
  have : Nonempty μ := ⟨o⟩
  replace le : (j : ℝ) ≤ Fintype.card μ := mod_cast le
  specialize flat μ
  generalize (Fintype.card μ : ℝ) = K at *
  have K0 := j0.trans_le le
  have rounds (p : ℕ) : ∃ x, ∀ i D, Hall i D → ln G (ρ i x).ker ≤ D + (ε / 2 + (1 - j / K) ^ p) * ln G (⊤ : Submodule Λ (A i)) := by
    induction p with
    | zero => exact ⟨0, fun i D h => by have := h ⊥; simp at this ⊢; nlinarith [submoduleLength_nonneg G (⊤ : Submodule Λ (A i))]⟩
    | succ p ih =>
      obtain ⟨x, ih⟩ := ih
      obtain ⟨X, h⟩ := wong x
      refine (flat X).imp fun z k i D hall => le_of_mul_le_mul_left ?_ K0
      have a := (h i D hall).2
      grw [length_mono_of_le G (le_top (a := (blk fun p q => ρ i (X p q)).ker.map (.proj o)))] at a
      have s := submoduleLength_nonneg G (⊤ : Submodule Λ (A i))
      have eq (s : ℝ) : K * (1 - j / K) ^ (p + 1) * s = (K - j) * (1 - j / K) ^ p * s := by rw [pow_succ']; field_simp
      linarith [k i, eq (ln G (⊤ : Submodule Λ (A i))), mul_le_mul_of_nonneg_left (ih i D hall) (sub_nonneg.2 le), mul_le_mul_of_nonneg_left ((div_lt_iff₀ pos).1 big).le s]
  obtain ⟨p, small⟩ := exists_pow_lt_of_lt_one (half_pos pos) (sub_lt_self 1 (div_pos j0 K0))
  exact (rounds p).imp fun x h i D k => (h i D k).trans (by have := submoduleLength_nonneg G (⊤ : Submodule Λ (A i)); gcongr; linarith)

end FormsAsCovers.Summit.Robustness.Exact
