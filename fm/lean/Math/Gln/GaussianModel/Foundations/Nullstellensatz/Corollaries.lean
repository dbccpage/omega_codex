import Gln.GaussianModel.Foundations.Statement.Nullstellensatz.FlatExtensions
import Gln.GaussianModel.Foundations.Nullstellensatz.Symmetry.Main
import Gln.GaussianModel.Foundations.Nullstellensatz.Gates.NonflatSpecialisation
import Gln.GaussianModel.Foundations.Nullstellensatz.OrdinaryFields.ClassicalGaloisGroup

namespace GaussianFoundations.Nullstellensatz
open Galois Set Symmetry Constants

theorem lemma55 : FlatFamilyProperties := fun K _ _ rich E => by
  refine ⟨fun V B S c o h => .of_closure c o (closure_mono (by exact fun _ ⟨F, C, k⟩ => ⟨_, _, F.j, C, k⟩) h), fun V B => ⟨fun ⟨h, s⟩ => ?_, fun ⟨F, σ, e, f, m⟩ => ?_⟩,
    fun F => ⟨.trans, .trans rich, fun g => .of_comp F.j (.galois rich g)⟩⟩
  · let F := E.j.range ⊔ B.field
    obtain ⟨j, e⟩ := exists_fEmb_lift F.incl E.j fun _ _ X => F.exists_incl (SubField.sup_left (E.j.range_self X))
    exact ⟨⟨_, j⟩, F.incl, e, ⟨FlatTheory.generated F.incl (e ▸ h) fun _ X => e ▸ F.incl_mem X,
      .hasNoNewConstants_of_range_le (σ := F.incl) rich (by rw [e]; exact F.range_incl.le.trans (sup_le le_baseConstantPart (le_baseConstants_of_swaps s)))⟩,
      fun n a => by simpa using SubField.sup_right (B.mem_field n a)⟩
  refine ⟨?_, (SubField.Swaps.image σ f.same).mono (e ▸ (SubField.image_image ..).le) (Family.field_le.2 m)⟩
  choose B' q using fun n a => σ.range_apply.1 (m n a)
  obtain rfl := funext₂ q
  exact FlatTheory.congr (f.1.family B') (e ▸ (typeOver_image ..).symm)

theorem proposition56 : FlatExtensionAmalgamation := fun _ _ _ E F f => by
  by_cases h : Rich F.Ω ∧ E.IsFlat
  · obtain ⟨C, τ, e, k⟩ := h.2.amalgam F.j h.1; exact ⟨C, τ, e, fun _ => ⟨k.1, fun _ => k⟩⟩
  · obtain ⟨C, τ, e, k⟩ := f.amalgam F.j; exact ⟨C, τ, e, by tauto⟩

theorem lieGaloisExtensionHypotheses_holds : LieGaloisExtensionHypotheses := fun G _ _ _ _ _ _ _ lie K _ _ E γ r f e => by
  obtain ⟨M⟩ := MatrixGroup.nonempty lie
  have := M.isClosedEmbedding.metrizableSpace
  obtain ⟨u, S, n, t, -, o⟩ := γ.exists_normal_on f (e ▸ r.image E.j) countable_empty
  obtain ⟨P, rfl, -⟩ := exists_spins t countable_empty
  exact ⟨P, u, f, e, n, o⟩

theorem flatConstants : FlatConstants := fun _ _ _ _ _ _ f c => f.turn_eq c fun _ => not_not.1

open Equiv Lin.Sub Filter Topology in
theorem flatMayEnlarge : FlatSecondClauseIsNeeded := by
  obtain ⟨K, _, _, e, d⟩ := Ordinary.exists_completion (Lines.Example.lin ℚ Bool)
  obtain ⟨f, inj, -⟩ := Site.exists_new (ℕ × ℕ) Set.countable_empty
  let P : Spins := ⟨ℕ, f, inj⟩
  choose X o r using fun n => show ∃ X : K.Sub Unit, On {f (0, n)} X ∧ rk X = 1 / 2 by
    generalize f (0, n) = s
    have w : Lines.Example.Within {s} fun (i : Bool) (η : Site → Bool) => Function.update η s i := fun i η ω => by simp [Finset.piecewise_singleton]
    have p := w.isPacking (K := ℚ) (· s) (by simp) (fun η => ⟨η s, η, by simp⟩) fun i => ⟨fun η => Function.update η s i, by simp⟩
    exact ⟨e (packBase (w.graph ℚ)), e.on (Class.packBase _ (by simpa using w.on)), by rw [e.rk_eq, p.rk_base]; simp⟩
  have : Unbounded (hyperfilter ℕ : Filter ℕ) := .of_le_cofinite hyperfilter_le_cofinite
  obtain ⟨L, _, _, Λ, _⟩ := exists_fUltra (hyperfilter ℕ) fun _ => K
  have o' n : On (P.sites {0}) (X n) := On.mono (o n) (singleton_subset_iff.2 ⟨(0, n), rfl, rfl⟩)
  have x : Families.supported (fun _ => K) X := ⟨_, P.countable_sites _, o'⟩
  have oy : On (P.sites {0}) (Λ.lim X) := ⟨_, le_rfl, P.countable_sites _, fun g h => by rw [← Λ.lim_perm g x]; simp only [On.fixed (o' _) h]⟩
  have ry : rk (Λ.lim X) = 1 / 2 := tendsto_nhds_unique (Λ.tendsto_rk x) (by simp [r])
  have ind (Θ : K.Sub (Unit ⊕ Unit)) : rk (Λ.diagonal Θ ⊓ (Λ.lim X).pow _) = rk Θ / 2 :=
    (d _).induction_on (p := fun Θ => rk (Λ.diagonal Θ ⊓ (Λ.lim X).pow _) = rk Θ / 2) Θ
      (isClosed_eq (continuous_rk.comp (Λ.diagonal.toEmb.continuous.inf continuous_const)) (by fun_prop)) fun Θ => by
      obtain ⟨S, h⟩ := Lines.Example.exists_local Θ
      rw [Λ.diagonal_apply, ← Λ.lim_pow x, ← Λ.lim_inf (by simp) (Families.pow _ x)]
      refine tendsto_nhds_unique (Λ.tendsto_rk (Families.inf _ (by simp) (Families.pow _ x))) (tendsto_nhds_of_eventually_eq ?_)
      filter_upwards [hyperfilter_le_cofinite ((show Function.Injective fun n : ℕ => f (0, n) from fun _ _ => by simp [inj.eq_iff]).tendsto_cofinite.eventually S.eventually_cofinite_notMem)] with n m
      rw [rk_inf_pow (On.indep (e.on h.on) (o n) (by simpa using m)), r]; ring
  refine ⟨K, _, ‹_›, ⟨L, Λ.diagonal⟩, d.rich, FlatTheory.ultra Λ fun _ => FlatTheory.refl K, fun h => ?_⟩
  obtain ⟨_, m, -, p, l⟩ := h (P.move (swap 0 1)) ∅ countable_empty (by simp) (X := Λ.lim X) trivial (1 / 2) (by simp)
  obtain ⟨Θ, rfl⟩ := Λ.diagonal.range_apply.1 m
  have one := rk_map_le .snd (Λ.diagonal Θ); rw [p.target, Λ.diagonal.rk_eq] at one
  have sum := rk_sup_add_inf (Λ.diagonal Θ) ((Λ.lim X).pow _); rw [ind, rk_pow, ry, Λ.diagonal.rk_eq] at sum
  have i := P.indep oy (P.on_copy oy 1)
  rw [(Gates.turn_eq_iff p).2 (by rw [ry, Λ.diagonal.rk_eq]; norm_num at one sum ⊢; linarith), dist_eq_rk, i.rk_sup, i.rk_inf] at l
  norm_num [ry] at l

theorem timesExists : TimesExists := fun _ _ _ _ _ c y z => isLeast_times ⟨c, y⟩ ⟨c, z⟩

end GaussianFoundations.Nullstellensatz
