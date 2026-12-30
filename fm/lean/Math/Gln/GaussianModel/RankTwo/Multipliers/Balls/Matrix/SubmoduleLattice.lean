import Gln.GaussianModel.RankTwo.Multipliers.Balls.PointsWithModule.Defs

noncomputable section
namespace RankTwoForms.Spot
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Finset

variable {Ω L : Lin} [Tensor Ω] [Tensor L] {k F : SubField Ω} {ψ : Spot k F L} {U U' : Set Site} {Y A : Ω.Sub Unit} {Z Z' : L.Sub Unit} {α : Type*}

theorem rk_inf_le (z : On (U ∪ ψ.sites) Z) (y : F Y) (o : On (U ∪ ψ.sites)ᶜ Y) : rk (Z ⊓ ψ Y) ≤ rk Z * rk Y :=
  ψ.stable y (by grind) o (by rwa [compl_compl])

theorem rk_value {ι : Type} [Finite ι] {Y : Ω.Sub ι} (y : F Y) (o : On ψ.sitesᶜ Y) : rk (ψ Y) = rk Y := ψ.spec.rk_eq ⟨y, o⟩

theorem keeps_of_off (u : On U Z) (o : On ψ.sitesᶜ Z) : ψ.Keeps U Z := ⟨On.inl u, fun {Y} y p => by
  have q : On ψ.sitesᶜ Y := by sites
  rw [← ψ.rk_value y q]
  exact Indep.rk_inf (by sites [ψ.on y q p])⟩

theorem keeps_value (a : F A) (o : On ψ.sitesᶜ A) (u : On U A) : ψ.Keeps U (ψ A) := ⟨ψ.on a o u, fun {Y} y p => by
  have q : On ψ.sitesᶜ Y := by sites
  refine (rk_inf_le (ψ.on a o u) y p).antisymm ?_
  rw [ψ.rk_value a o, ← Indep.rk_inf (by sites), ← ψ.rk_value (F.inf a y) (by sites)]
  exact rk_mono (ψ.spec.inf_le ⟨a, o⟩ ⟨y, q⟩)⟩

namespace Keeps

@[simp] theorem top : ψ.Keeps U ⊤ := keeps_of_off (by simp) (by simp)
@[simp] theorem bot : ψ.Keeps U ⊥ := keeps_of_off (by simp) (by simp)

theorem mono (h : ψ.Keeps U Z) (l : U ⊆ U') : ψ.Keeps U' Z := ⟨by sites [h.on], fun y p => h.rk_inf y (by sites)⟩

section
variable (h : ψ.Keeps U Z) (h' : ψ.Keeps U Z')
include h h'

theorem modular (y : F Y) (o : On (U ∪ ψ.sites)ᶜ Y) : rk (Z ⊓ Z' ⊓ ψ Y) = rk (Z ⊓ Z') * rk Y ∧ rk ((Z ⊔ Z') ⊓ ψ Y) = rk (Z ⊔ Z') * rk Y ∧
    rk ((Z ⊔ Z') ⊓ ψ Y) ≤ rk (Z ⊓ ψ Y ⊔ Z' ⊓ ψ Y) := by
  have a := rk_inf_le (Class.inf _ h.on h'.on) y o
  have b := rk_inf_le (Class.sup _ h.on h'.on) y o
  have c := rk_sup_add_inf (Z ⊓ ψ Y) (Z' ⊓ ψ Y)
  have d : rk (Z ⊓ ψ Y ⊔ Z' ⊓ ψ Y) ≤ rk ((Z ⊔ Z') ⊓ ψ Y) := rk_mono (by order)
  have e := congr($(rk_sup_add_inf Z Z') * rk Y)
  rw [h.rk_inf y o, h'.rk_inf y o, ← inf_inf_distrib_right] at c
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem inf : ψ.Keeps U (Z ⊓ Z') := ⟨Class.inf _ h.on h'.on, fun y o => (h.modular h' y o).1⟩
theorem sup : ψ.Keeps U (Z ⊔ Z') := ⟨Class.sup _ h.on h'.on, fun y o => (h.modular h' y o).2.1⟩

variable (y : F Y) (o : On (U ∪ ψ.sites)ᶜ Y)
include y o

theorem sup_inf : (Z ⊔ Z') ⊓ ψ Y = Z ⊓ ψ Y ⊔ Z' ⊓ ψ Y := (eq_of_le_of_rk_le (by order) (h.modular h' y o).2.2).symm

theorem excess_inf_value_eq_mul_rank : exc (Z ⊓ ψ Y) Z' = exc Z Z' * rk Y := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_right_comm, h.rk_inf y o, (h.inf h').rk_inf y o, sub_mul]

omit h' in
theorem rk_sup : rk (Z ⊔ ψ Y) = rk Y + rk Z * (1 - rk Y) := by
  linarith [rk_sup_add_inf Z (ψ Y), h.rk_inf y o, ψ.rk_value y (by sites)]

theorem excess_sup_value_eq_mul_corank : exc Z (Z' ⊔ ψ Y) = exc Z Z' * (1 - rk Y) := by
  rw [exc, exc, ← sup_assoc, (h.sup h').rk_sup y o, h'.rk_sup y o]; ring

theorem inf_sup : Z ⊓ Z' ⊔ ψ Y = (Z ⊔ ψ Y) ⊓ (Z' ⊔ ψ Y) := eq_of_le_of_rk_le (by order) <| by
  have c := rk_sup_add_inf (Z ⊔ ψ Y) (Z' ⊔ ψ Y)
  rw [← sup_sup_distrib_right, h.rk_sup y o, h'.rk_sup y o, (h.sup h').rk_sup y o] at c
  linarith [(h.inf h').rk_sup y o, congr($(rk_sup_add_inf Z Z') * (1 - rk Y))]

theorem rk_layer : rk (Z' ⊔ Z ⊓ ψ Y) = rk Z' + exc Z Z' * rk Y := by
  rw [← h.excess_inf_value_eq_mul_rank h' y o, exc, sup_comm]; ring

end

theorem finsetInf {s : Finset α} {Z : α → L.Sub Unit} (h : ∀ a ∈ s, ψ.Keeps U (Z a)) : ψ.Keeps U (s.inf Z) :=
  s.inf_induction top (fun _ a _ b => a.inf b) h

theorem finsetSup {s : Finset α} {Z : α → L.Sub Unit} (h : ∀ a ∈ s, ψ.Keeps U (Z a)) : ψ.Keeps U (s.sup Z) :=
  s.sup_induction bot (fun _ a _ b => a.sup b) h

protected theorem atLeast {s : Finset α} {Z : α → L.Sub Unit} (h : ∀ a ∈ s, ψ.Keeps U (Z a)) (r) : ψ.Keeps U (atLeast s Z r) :=
  finsetSup fun _ t => finsetInf fun a m => h a ((mem_powersetCard.1 t).1 m)

protected theorem sorted {Z : ℕ → L.Sub Unit} {n} (h : ∀ a < n, ψ.Keeps U (Z a)) (r) : ψ.Keeps U (sorted Z n r) := sorted_induction _ top bot sup inf h r

end Keeps

theorem isClosed_keeps : IsClosed {Z | ψ.Keeps U Z} := IsSeqClosed.isClosed fun Z _ h t =>
  ⟨On.of_tendsto t (.of_forall fun n => (h n).on), fun {Y} y o =>
    (isClosed_eq (f := fun Z => rk (Z ⊓ ψ Y)) (g := fun Z => rk Z * rk Y) (by fun_prop) (by fun_prop)).mem_of_tendsto t (.of_forall fun n => (h n).rk_inf y o)⟩

end RankTwoForms.Spot
