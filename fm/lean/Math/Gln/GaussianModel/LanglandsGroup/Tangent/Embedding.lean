import Gln.GaussianModel.LanglandsGroup.Tangent.Defs
import Gln.GaussianModel.Foundations.Moduli

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Moduli

variable {L L' : Lin} [World L] [World L'] {Θ : Integers.Theta L} {Θ' : Integers.Theta L'}

theorem KeepsFlow.field_eq [HasCopies L'] {τ : PartialFieldEmb Θ.field L'} (h : KeepsFlow Θ Θ' τ) : Θ'.field = constants L' ⊔ τ.range := by
  have low : constants L' ⊔ τ.range ≤ Θ'.field := sup_le Θ'.constants_le fun _ _ _ ⟨X, m, x⟩ => x ▸ h.mem m
  refine (SpecZ.theta_le (left_lt_sup.2 fun l => ?_) low fun ξ => sup_le (fun _ _ X n => ?_) ?_).antisymm low
  · obtain ⟨s, t, ne⟩ := Θ.exists_ne
    have := (Θ'.cover.act.const (Flow.line.real (t - s)) (l ⟨_, Θ.mem s, rfl⟩)).symm.trans (h.flow _ (Θ.mem s))
    rw [Θ.cover.act_theta, Flow.pos_real, add_sub_cancel] at this
    exact ne ((τ.eq_iff (Θ.mem s) (Θ.mem t)).1 this)
  · exact ⟨Θ'.constants_le n, SubField.sup_left ((Θ'.cover.act.const _ n).symm.subst n)⟩
  · rintro _ _ _ ⟨X, m, rfl⟩
    exact ⟨h.mem m, SubField.sup_right ⟨_, Θ.cover.act.mem _ m, (h.flow _ m).symm⟩⟩

variable (Θ Θ') in
theorem exists_keepsFlow [Integers.Large L] [Integers.Large L'] (e : PartialFieldEmb (constants L) L') (le : e.range ≤ constants L') :
    ∃ (L₁ : Lin) (_ : World L₁) (_ : Integers.Large L₁) (φ : Ext L' L₁) (τ : PartialFieldEmb Θ.field L₁), φ.KeepsSlopes ∧ KeepsFlow Θ (Θ'.map φ.weak) τ ∧
      ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Neutral X → τ X = φ (e X) := by
  obtain ⟨D, _, _, _, ⟨R⟩⟩ := exists_specZ Θ'
  obtain ⟨L₁, _, φ, keeps, large⟩ := GaussianFoundations.Large.exists_large R.primes R.swaps
  obtain ⟨τ, ext, -, gen, flow⟩ := R.smooth.exists_integers Θ (R.ext.toFieldEmbedding.compPartialFieldEmb e) fun _ _ _ ⟨X, m, x⟩ => x ▸ R.const (le ⟨X, m, rfl⟩)
  have act {ι : Type} [Finite ι] {X : L.Sub ι} (m : Θ.field X) ξ := R.act_ext φ (Θ₁ := Θ'.map (φ.comp R.ext).weak) (fun _ => rfl) ξ
    (R.smooth.moduli_le (gen.ge (SubField.sup_right ⟨X, m, rfl⟩)))
  have const {ι : Type} [Finite ι] {X : L.Sub ι} (n : Neutral X) : φ.toFieldEmbedding.compPartialFieldEmb τ X = φ.comp R.ext (e X) := congrArg (φ ·) (ext n)
  refine ⟨L₁, _, large, φ.comp R.ext, φ.toFieldEmbedding.compPartialFieldEmb τ, (keeps.comp R.keeps).slopes, ⟨fun n => ?_, fun m => (act m 0).1, fun t _ m => ?_⟩, const⟩
  · rw [const n]
    exact (φ.comp R.ext).neutral_iff.2 (le ⟨_, n, rfl⟩)
  · exact (act m (Flow.line.pos t)).2.trans (congrArg (φ ·) (flow _ m).symm)

end LanglandsGroupTheory
