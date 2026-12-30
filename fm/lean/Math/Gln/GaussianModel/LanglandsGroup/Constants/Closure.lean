import Gln.GaussianModel.LanglandsGroup.Constants.Hull
import Gln.GaussianModel.LanglandsGroup.Constants.GaloisClosure

namespace LanglandsGroupTheory.Constants
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass
open SteinbergRankThree (SmallField)
open SteinbergRankThree.Constants.Small (Extends)

variable {L L' L₀ : Lin} [World L] [HasCopies L] [World L'] [HasCopies L'] [World L₀] [HasCopies L₀] {Θ : Integers.Theta L} {Θ' : Integers.Theta L'}
  {Θ₀ : Integers.Theta L₀} {Z Z' Z₀ : Flow} {N : Cover Θ Z} {N' : Cover Θ' Z'} {N₀ : Cover Θ₀ Z₀} {F c : SubField L}

theorem IsBase.exists_closure (h : IsBase N F) (absolute : IsClosure Θ.field N.field) (generate : N.field ≤ constants L ⊔ F)
    (lo : F ⊓ constants L ≤ c) (hi : c ≤ constants L) (rich : c.Rich) : ∃ c' ≤ constants L, IsClosure c c' ∧ IsClosure (c ⊔ F) (c' ⊔ F) := by
  have isRich_field₂ := h.sup_property_of_left lo rich
  have stable := h.stable hi
  obtain ⟨c', le', cl'⟩ := exists_closure_le (isClosure_constants L) rich hi
  obtain ⟨E, le, cl⟩ := exists_closure_le (closed_of_closure absolute (Integers.rich Θ.constants_le)) isRich_field₂ stable.le
  have ge := le_of_galois cl.1
  have flow z : E ≤ (N.act z).preimage E := fun _ _ X x =>
    ⟨le x, range_le_closure cl isRich_field₂.packings cl.1 isRich_field₂ ((N.act z).restrict le) (fun _ _ _ => stable.act_mem z) ⟨X, x, rfl⟩⟩
  have galois : IsGaloisExt c (E ⊓ constants L) := by
    obtain ⟨G, _, _, _, _, _, ⟨ρ⟩⟩ := cl.1
    have neutral g {ι : Type} [Finite ι] {X : L.Sub ι} (x : E X) (n : Neutral X) : Neutral (ρ g X) := by
      refine neutral_of_compact (le (ρ.mem g x)) (isCompact_range (ρ.continuous x)) fun t => ?_
      obtain ⟨g', e⟩ := ρ.conjugate ((N.act (Z.real t)⁻¹).restrict le) ((ρ g).comp ((N.act (Z.real t)⁻¹).restrict le) fun _ _ _ y => (flow _ y).2)
        fun _ _ _ y => ρ.fixes g (stable.act_mem _ y)
      have := congrArg (N.act (Z.real t) ·) (show ρ g (N.act (Z.real t)⁻¹ X) = _ from e x)
      exact ⟨g', by simpa [N.act.const _ n, le (ρ.mem g' x), N.act.one_apply] using this.symm⟩
    convert ρ.of_stable (.id L) (F := E ⊓ constants L) fun g _ _ X x => ⟨x.1, _, ⟨ρ.mem g x.1, neutral g x.1 x.2⟩, rfl⟩
    show c = (c ⊔ F) ⊓ (E ⊓ constants L)
    rw [← inf_assoc, inf_eq_left.2 ge, h.sup_inf_constants lo hi]
  refine ⟨c', le', cl', ?_⟩
  convert cl
  refine le_antisymm (sup_le (le_sup_right.trans (cl.le (cl'.1.enlarge rich le_sup_left))) (le_sup_right.trans ge))
    (le_trans ?_ (sup_le_sup_right (cl'.le galois) F))
  intro _ _ X x
  rw [(Criterion.le_hull _ X).antisymm (Criterion.hull_le (generate (le x)) le_rfl)]
  exact h.hull_mem (le_sup_right.trans ge) le (fun _ => flow _) x

omit [HasCopies L] in
theorem neutral_of_extends {𝔽 : SmallField N₀} {j f} (e : Extends 𝔽 N j f) {ι : Type} [Finite ι] {X : L₀.Sub ι} (x : 𝔽.field X) (n : Neutral (j X)) :
    Neutral X := neutral_of_compact (𝔽.le x) (isCompact_singleton (x := X)) fun t => by
  obtain ⟨z, h⟩ := e.onto (Z₀.real t)
  exact (j.eq_iff (𝔽.act_mem _ x) x).1 (by rw [← h, ← e.act z x, N.act.const z n])

theorem Interpolates.exists_closure {𝔽 : SmallField N₀} {j j' f f'} (h : Interpolates 𝔽) (e : Extends 𝔽 N j f) (e' : Extends 𝔽 N' j' f')
    (absolute : IsClosure Θ'.field N'.field) (generate : N'.field ≤ constants L' ⊔ j'.range) (σ : PartialFieldEmb c L') (hi : c ≤ constants L)
    (hi' : σ.range ≤ constants L') (rich : c.Rich)
    (lo : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L₀.Sub ι⦄, 𝔽.field X → Neutral X → c (j X) ∧ σ (j X) = j' X) :
    ∃ E ≤ constants L ⊔ j.range, IsClosure (c ⊔ j.range) E := by
  have lo' : j'.range ⊓ constants L' ≤ σ.range := by
    rintro _ _ _ ⟨⟨X, x, rfl⟩, n⟩
    exact ⟨_, lo x (neutral_of_extends e' x n)⟩
  obtain ⟨c', le, cl, cl'⟩ := (h.isBase e').exists_closure absolute generate lo' hi' (rich.range σ)
  obtain ⟨ρ, neutral, back⟩ := (isClosure_constants L).embeds cl.1 (rich.range σ) σ.symm ((PartialFieldEmb.range_le _).2 fun _ _ _ x => hi (σ.symm_mem x))
  replace back {ι : Type} [Finite ι] {X : L.Sub ι} (x : c X) : c' (σ X) ∧ ρ (σ X) = X :=
    ⟨le_of_galois cl.1 (σ.range_self x), (back (σ.range_self x)).trans (σ.symm_apply_apply x)⟩
  obtain ⟨τ, const, old⟩ := h.exists_sup e' e ρ le (ρ.range_le.2 fun _ _ _ x => (neutral x).2) fun _ _ _ x n => (lo x n).2 ▸ back (lo x n).1
  have into {k k'} (l : k ≤ c') (m : k ≤ ρ.preimage k') : k ⊔ j'.range ≤ τ.preimage (k' ⊔ j.range) := by
    refine sup_le ?_ ?_
    · intro _ _ _ x; exact ⟨SubField.sup_left (l x), SubField.sup_left ((const (l x)).symm ▸ (m x).2)⟩
    · rintro _ _ _ ⟨X, x, rfl⟩; exact ⟨SubField.sup_right (j'.range_self x), SubField.sup_right ⟨X, x, (old x).symm⟩⟩
  refine ⟨τ.range, τ.range_le.2 fun _ _ _ x => (into le_rfl neutral x).2, ?_⟩
  convert closure_range cl' ((h.isBase e').sup_property_of_left lo' (rich.range σ)) τ
  refine le_antisymm (sup_le ?_ ?_) ((PartialFieldEmb.range_le _).2 fun _ _ _ x => (into (le_of_galois cl.1) ?_ x).2)
  · intro _ _ X x; exact ⟨σ X, SubField.sup_left (σ.range_self x), (const (back x).1).trans (back x).2⟩
  · rintro _ _ _ ⟨X, x, rfl⟩; exact ⟨j' X, SubField.sup_right (j'.range_self x), old x⟩
  · rintro _ _ _ ⟨X, x, rfl⟩; exact ⟨(back x).1, (congrArg (c ·) (back x).2).mpr x⟩

end LanglandsGroupTheory.Constants
