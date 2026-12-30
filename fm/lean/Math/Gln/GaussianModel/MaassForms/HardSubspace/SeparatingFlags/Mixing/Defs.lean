import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Defs

noncomputable section
namespace Maass.HardSubspace₂.SeparatingFlags₂.Mixing
open GaussianFoundations Filter Equiv
open scoped BigOperators
variable {L : Lin} {α ι : Type} [Fintype α] {S : Set α}

open Classical in
def proj (S : Set α) : Mat α α := .of fun x a => if a ∈ S then x a else 0

omit [Fintype α] in
@[simp] theorem proj_app {M : Type} [AddCommGroup M] (x : α → M) : (proj S).app x = S.indicator x := by
  rw [proj, Mat.of_app]; rfl

def summands (S : Set α) : L.Sub α := .ker (proj Sᶜ)

@[simp] theorem mem_summands {x : α → L.M} : x ∈ (summands S : L.Sub α) ↔ ∀ a ∉ S, x a = 0 := by simp [summands, funext_iff]

@[gcongr] theorem summands_mono {T : Set α} (h : S ⊆ T) : (summands S : L.Sub α) ≤ summands T := fun _ m =>
  mem_summands.2 fun a n => mem_summands.1 m a (n <| h ·)

variable [Ranked L]

theorem rk_summands : rk (summands S : L.Sub α) = S.ncard := by
  have : (summands S : L.Sub α).map (.pull ((↑) : S → α)) = ⊤ := top_unique fun x _ =>
    ⟨Function.extend (↑) x 0, mem_summands.2 fun a n => Function.extend_apply' _ _ _ (by simpa), by simp⟩
  rw [← rk_map_eq (f := .pull ((↑) : S → α)), this, rk_top, Nat.card_coe_set_eq]
  simp only [mem_summands, Mat.pull_app, funext_iff, Subtype.forall, Pi.zero_apply]; grind

def ofFun (f : α → ℝ) : GaussianFoundations.Flag (L.Sub α) :=
  letI : MeasurableSpace α := ⊤
  .ofVar (P := .count) (X := f) (fun t => summands {a | t ≤ f a}) (fun _ _ l => summands_mono fun _ => l.trans) .of_discrete
    (by simp [MeasureTheory.Measure.real]) fun t => by
      rw [rk_summands, MeasureTheory.Measure.real, MeasureTheory.Measure.count_apply_finite _ (Set.toFinite _), Set.ncard_eq_toFinset_card]; simp

@[simp] theorem ofFun_apply (f : α → ℝ) (t : ℝ) : (ofFun f : GaussianFoundations.Flag (L.Sub α)) t = summands {a | t ≤ f a} := rfl

def mix (F : GaussianFoundations.Flag (L.Sub α)) (f : α → ℝ) : ℝ := (-F.pair (ofFun f) - F.pair (ofFun (-f))) / Fintype.card α

def permute (π : α → Perm ι) : Mat ((ι → Bool) × α) ((ι → Bool) × α) := .pull fun p => (p.1 ∘ π p.2, p.2)

omit [Fintype α] in
theorem unimodular_permute (π : α → Perm ι) : Unimodular (permute π) := fun _ _ =>
  Function.bijective_iff_has_inverse.2 ⟨(permute π⁻¹).app, fun _ => by simp [permute, Function.comp_def], fun _ => by simp [permute, Function.comp_def]⟩

def sgn (b : Bool) : ℝ := if b then -1 else 1

def charge {κ : Type} [Fintype ι] [Fintype κ] (π : α → Perm ι) (x y : ι × κ → ℝ) (a : α) : ℝ :=
  (∑ i, ∑ k, x (i, k) * y (π a i, k)) / √(Fintype.card ι * Fintype.card κ)

structure Separates [Fintype ι] [DecidableEq ι] (n : ℕ) (c C : ℝ) (π : α → Perm ι) (F : GaussianFoundations.Flag (L.Sub α)) : Prop where
  lawSupportedInIccNegOneOne : F.LawSupportedIn (Set.Icc (-1) 1)
  lowers (i j) : Lowers (proj {a | π a i = j}) F (C / √(Fintype.card ι))
  mixes : c ≤ 𝔼 y : ι × Fin n → Bool, 𝔼 x : ι × Fin n → Bool, mix F (charge π (sgn ∘ x) (sgn ∘ y))
  still : displacement F (unimodular_permute π) ≤ C / √n

def HasSeparatingPermutations (P : Class L) : Prop := ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
  ∃ (ι α : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nonempty ι) (_ : Fintype α) (_ : Nonempty α) (π : α → Perm ι) (F : GaussianFoundations.Flag (L.Sub α)),
    (∀ t, P (F t)) ∧ Separates n c C π F

class Claim : Prop where
  out {L : Lin} [Ranked L] [Complete L] (two : ∀ v : L.M, v + v = 0 → v = 0) {P : Class L} :
    P.Closed → HasSeparatingFlags P → HasSeparatingPermutations P

end Maass.HardSubspace₂.SeparatingFlags₂.Mixing
