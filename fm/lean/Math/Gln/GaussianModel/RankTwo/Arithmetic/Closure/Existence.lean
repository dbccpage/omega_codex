import Gln.GaussianModel.RankTwo.Arithmetic.Defs
import Gln.GaussianModel.RankTwo.BaseField.Covers.Closure

namespace RankTwoForms.Arithmetic
open GaussianFoundations GaussianFoundations.Integers

instance Closures.nonempty {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] (Θ : Integers.Theta L) [O : Nonempty Θ.Over] : Nonempty (Closure Θ) := by
  obtain ⟨Ω, G, _, _, _, _, _, E, flow, cl, cl', old, base, h, G', _, _, _, _, _, K, E', i, cls, le, cont, onto, inc, mem, tr, comm⟩ := exists_closure O.some
  have (c : RayClass) : ∃ g, cls g = c ∧ (c = 0 → g = 1) := by
    obtain rfl | n := eq_or_ne c 0
    · refine ⟨1, ?_, fun _ => rfl⟩
      simpa using congr($(Θ.injective (((tr 1 (Θ.mem 0)).trans (Θ.cover.act_theta ..)).symm.trans (E'.one_apply (E.le (Θ.mem 0))))).2.2)
    · exact (onto c).imp fun _ e => ⟨e, (n · |>.elim)⟩
  choose τ cls_τ one using this
  let act (t : LogLeg) := (flow (t.1, t.2.1, 0)).comp (E' (τ (rayClass t.2.2))) fun _ _ _ => E'.mem _
  have main {ι : Type} [Finite ι] {X : L.Sub ι} (m : Ω X) {t} (z : t.2.2 = 0) : act t X = flow (t.1, t.2.1, 0) X := by simp [act, z, one, E'.one_apply m]
  have into {ι : Type} [Finite ι] t {X : L.Sub ι} (m : Ω X) : Ω (act t X) := (h (E'.mem _ m)).1 _
  refine ⟨Ω, E.le, cl, G, E, act, into, fun m => (main m rfl).trans (h m).2.1, fun s t _ m z => ?_, fun m => ?_, fun t _ m => ?_, G', K, O.some.old.constants_le.trans le,
    E', i, inc, ⟨cls, cont⟩, mem _, tr, fun _ _ _ m z => by rw [main m z, main (E'.mem _ m) z, comm _ _ m],
    fun c => ⟨_, cls_τ _, fun t u _ m => (main (t := (t, u, 0)) (E'.mem _ m) rfl).symm⟩, _, cl', O.some.auxiliary_comparison,
    fun t s => (congrArg _ (E'.fixes _ (le (O.some.old.mem s)))).trans (old ..)⟩
  · refine .trans ?_ (((h (E'.mem _ m)).2.2.1 (s.1, s.2.1, 0) (t.1, t.2.1, 0)).trans (by rfl))
    obtain z | z := z
    · rw [main m z]; simp [act, z, comm _ _ m]
    · rw [main (into s m) z]; simp [act, z]
  · exact continuous_apply_emb (σ := fun t : LogLeg => flow (t.1, t.2.1, 0)) (fun _ m => (h m).2.2.2.1.comp (by fun_prop)) (fun _ => E'.mem _ m)
      ((continuous_of_discreteTopology (f := fun c => E' (τ (rayClass c)) _)).comp continuous_snd.snd)
  · refine (congrArg _ (tr _ m)).trans ((base _ (Θ.cover.act.mem _ m)).trans ((Θ.cover.act.apply_apply _ _ m).trans ?_))
    exact congrArg (Θ.tr · _) (show (0, 0, _) + posn _ = posn t by simp [cls_τ])

end RankTwoForms.Arithmetic
