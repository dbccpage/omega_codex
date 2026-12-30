import Gln.GaussianModel.Ramanujan.HardFields.Basic
import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.Limits.DirectSum

noncomputable section

namespace RamanujanBound.HardFields

open GaussianFoundations Lin.Sub Maass.HardSubspace₂.Scales

variable {L : Lin} [Ranked L] {ι κ ρ A P : Type} [Finite ι] [Finite κ] [Fintype ρ] [Nonempty ρ] {p : ℕ}

variable (L ρ) in
abbrev summed : Lin := (Maass.HardSubspace₂.Copies.whole L ρ).lin

def ofCoords : (ρ → L.M) ≃+ (summed L ρ).M :=
  .ofBijective (AddMonoidHom.mk' (fun v => (Maass.HardSubspace₂.Copies.whole L ρ).cls (fun _ : Unit => ⟨v, trivial⟩) ()) fun _ _ => rfl)
    ⟨(injective_iff_map_eq_zero _).2 fun v h => mem_bot.1 (mem_right.1 ((Subquot.cls_eq_zero _).1 (funext fun _ : Unit => h)) ()), fun x =>
      let ⟨t, e⟩ := Subquot.cls_surjective _ fun _ : Unit => x; ⟨(t ()).1, congr($e ())⟩⟩

def flagMapToSummed : GaussianFoundations.Flag.Map (L.Sub (ι × ρ)) ((summed L ρ).Sub ι) :=
  .ofScale (Subquot.induce _) (fun _ _ => Subquot.induce_mono _) (Subquot.induce_top _) (Fintype.card ρ)⁻¹ fun X => by
    simp [Maass.HardSubspace₂.Copies.rk_whole, Subquot.lift_induce]

@[simp] theorem mem_flagMapToSummed {X : L.Sub (ι × ρ)} {x} : x ∈ flagMapToSummed X ↔ (fun p => ofCoords.symm (x p.1) p.2) ∈ X := by
  obtain ⟨v, rfl⟩ := ofCoords.surjective.comp_left x
  refine (Subquot.cls_mem_induce (Maass.HardSubspace₂.Copies.whole L ρ) (t := fun i => ⟨v i, trivial⟩)).trans ?_
  simp; rfl

theorem gap_flagMapToSummed (y z : SubspaceFlag₂ L (ι × ρ)) : measureRootMeanSquare (gap (y.map flagMapToSummed) (z.map flagMapToSummed)) = measureRootMeanSquare (gap y z) := by
  have s : (flagMapToSummed (L := L) (ι := ι) (ρ := ρ)).Scales (Fintype.card ρ)⁻¹ :=
    ⟨by simp [Fintype.card_pos], fun X => show rk (Subquot.induce _ X) = _ by simp [Maass.HardSubspace₂.Copies.rk_whole, Subquot.lift_induce]⟩
  rw [← sq_eq_sq₀ (measureRootMeanSquare_nonneg _) (measureRootMeanSquare_nonneg _), rootMeanSquare_gap, rootMeanSquare_gap, div_pow, div_pow, s.d2_sq_eq fun _ _ => by ext; simp, Real.sq_sqrt (by simp),
    Real.sq_sqrt (Nat.cast_nonneg _), Nat.card_prod, Nat.card_eq_fintype_card (α := ρ)]
  push_cast; ring

theorem exists_forget [Complete L] [HasChar L p] [Finite A] [Finite P] (e : A ↪ P) {y : SubspaceFlag₂ L (P → Bool)} (b : Bounded y) :
    ∃ (L : Lin) (_ : Ranked L) (_ : Complete L) (_ : HasChar L p) (z : SubspaceFlag₂ L (A → Bool)), Bounded z ∧ whole z = exchangeDisplacement y (.range e) ∧
      ∀ g w, Lowers y (onPos e g) w → Lowers z g w := by
  open Maass.HardSubspace₂.SeparatingFlags₂.Flags in
  have := Fintype.ofFinite (P → Bool)
  refine ⟨summed L (P → Bool), _, inferInstance, inferInstance, (front e y).map flagMapToSummed, b.imp (by simp +contextual [front]), ?_, fun g w h t v m => ?_⟩
  · refine Eq.trans ?_ ((gap_flagMapToSummed _ _).trans (moves_swap e y (Maass.HardSubspace₂.unimodular_swap L.M).1))
    rw [whole]
    congr 2 <;> ext t v
    · simp
    simp only [GaussianFoundations.Flag.map_apply, mem_spread, mem_flagMapToSummed]
    exact ⟨fun h => ⟨fun p => ofCoords.symm (v p.1.swap) p.2, mem_copies.2 h, by ext; simp⟩, fun ⟨x, h, k⟩ r => by
      convert mem_copies.1 h r using 2 with p; simpa using congr($k.symm ((p.1, r), p.2))⟩
  simp only [front, GaussianFoundations.Flag.map_apply, mem_flagMapToSummed, mem_rename, mem_push] at m ⊢
  intro z; convert h t _ (m z) using 1
  have a (u : P → Bool) : Function.extend (out e) u z ∘ .inl = u ∘ e := funext fun a => by rw [Function.comp_apply, ← out_at e, extend_at]; rfl
  have b (u : P → Bool) a : Function.extend (out e) (Function.extend e a u) z ∘ .inr = Function.extend (out e) u z ∘ .inr := funext fun p => by
    by_cases h : ∃ q, out e q = .inr p; swap; simp only [Function.comp_apply, Function.extend_apply' _ _ _ h]
    obtain ⟨q, h⟩ := h
    simp only [Function.comp_apply, ← h, extend_at]; exact Function.extend_apply' _ _ _ fun ⟨a, k⟩ => by simp [← k] at h
  ext u
  simp only [onPos_app, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk, a, b, show ∀ a u, Function.extend e a u ∘ e = a from fun _ _ => funext (extend_at _ _ _)]
  exact (g.app_natural ((Pi.evalAddMonoidHom _ _).comp ofCoords.symm.toAddMonoidHom) v _).symm

end RamanujanBound.HardFields
