import Gln.GaussianModel.RankTwo.Square.Interpolation.HeightBoundsCost.TiltedHeightLimit
import Gln.GaussianModel.RankTwo.Square.FunctionField.Field
import Gln.GaussianModel.Foundations.Limit.Main

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ)

theorem exists_germ_mirror : ∃ μ : SitedFieldEmbedding (FnField Θ Θ.field) (FnField Θ Θ.field),
    ∀ {ι : Type} [Finite ι] {A : Posn → L.Sub ι}, Q.IsFn₂ A → μ (germ Θ _ A) = germ Θ _ (mirror Θ A) := by
  have all {ι : Type} [Finite ι] (Y : (FnField Θ Θ.field).Sub ι) : ∃ A, Q.IsFn₂ A ∧ germ Θ _ A = Y := (Q.exists_germ Y).imp fun _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  have neg := Posn.tendsto_neg_cocompact
  obtain ⟨m, e⟩ : ∃ m : ∀ {ι : Type} [Finite ι], (FnField Θ Θ.field).Sub ι → (FnField Θ Θ.field).Sub ι,
      ∀ {ι : Type} [Finite ι] {A : Posn → L.Sub ι}, Q.IsFn₂ A → m (germ Θ _ A) = germ Θ _ (mirror Θ A) := by
    refine ⟨fun Y => germ Θ _ (mirror Θ (all Y).choose), fun {ι _ A} a => ?_⟩
    obtain ⟨b, e⟩ := (all (germ Θ _ A)).choose_spec
    exact (b.mirror.germ_eq_iff a.mirror.1).2 ((((b.germ_eq_iff a.1).1 e).comp neg).congr fun t => ((Θ.tr t).dist_eq (b.mem _) (a.mem _)).symm)
  refine (Q.exists_fEmb le_rfl (fun A => m (germ Θ _ A)) (fun {_ _ A B} a b => ?_) (fun f A a => ?_) (fun f A a => ?_) (fun g A a => ?_) fun {_ _ A} a => ?_).imp
    fun μ h _ _ _ a => (h a.1).trans (e a)
  all_goals obtain ⟨A', x, k⟩ := all (germ Θ _ A)
  · obtain ⟨B', y, k'⟩ := all (germ Θ _ B)
    rw [a.germ_inf b, ← k, ← k', ← x.germ_inf y.1, e x, e y, e (x.inf y), ← x.mirror.germ_inf y.mirror.1]
    exact congrArg _ (funext fun t => (Θ.tr t).map_inf (x.mem _) (y.mem _))
  · rw [a.germ_map, ← k, ← x.germ_map, e x, e (x.map f), ← x.mirror.germ_map]
    exact congrArg _ (funext fun t => (Θ.tr t).map_map _ (x.mem _))
  · rw [a.germ_comap, ← k, ← x.germ_comap, e x, e (x.comap f), ← x.mirror.germ_comap]
    exact congrArg _ (funext fun t => (Θ.tr t).map_comap _ (x.mem _))
  · rw [a.germ_perm, ← k, ← x.germ_perm, e x, e (x.perm g), ← x.mirror.germ_perm]
    exact congrArg _ (funext fun t => (Θ.tr t).map_perm _ (x.mem _))
  · rw [← a.rk_germ, ← k, e x, x.rk_germ, x.mirror.rk_germ]
    exact tendsto_nhds_unique (Functions.tendsto_rk x.mirror.1) (((Functions.tendsto_rk x.1).comp neg).congr fun t => ((Θ.tr t).rk_eq (x.mem _)).symm)

end RankTwoForms.Square
