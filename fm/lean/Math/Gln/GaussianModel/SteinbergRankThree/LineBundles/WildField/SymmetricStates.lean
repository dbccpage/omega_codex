import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.SubspaceSplitting
import Gln.GaussianModel.Foundations.Ultralimits.Completeness
import Gln.GaussianModel.Foundations.ChargedBits.Covariances

noncomputable section

namespace SteinbergRankThree.Bundles.DeFinettiTheory

open GaussianFoundations Lin.Sub Filter Topology Equiv
open GaussianFoundations.TestsBoundedBy (move move_eq exists_move_eq perm_move)

variable {M : Lin} [Sited M] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α]

variable (M) in
structure State where
  N : Lin
  [ranked : Ranked N]
  φ : Lax M N
  symm {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (g X) : rk ((φ (perm g X)).comap f) = rk ((φ X).comap f)

attribute [instance] State.ranked

namespace State

variable (M) in
@[simps] abbrev self : State M := ⟨M, (Hom.id M).toLax, fun f g X => by simp [← Hom.map_comap]⟩

variable (s : State M)

def orbits : Families fun _ : Perm Site => s.N := formulas fun g => s.φ.comp (perm g).toLax

theorem orbits_value (X : M.Sub ι) : s.orbits fun g => s.φ (perm g X) := formulas_value _ X

theorem orbits_eval (A : Formula M ι) : s.orbits fun g => ((s.φ (perm g A.X)).comap A.f).map A.p := formulas_eval _ A

theorem rk_orbits {Y : Perm Site → s.N.Sub ι} (h : s.orbits Y) (g) : rk (Y g) = rk (Y 1) := by
  obtain ⟨A, e⟩ := h
  simp only [← e, A.rk_eval, Lax.comp_apply, s.symm]

theorem rk_move (f : Mat ι κ) (e X) : rk ((s.φ (move e X)).comap f) = rk ((s.φ X).comap f) := by
  obtain ⟨g, q⟩ := exists_move_eq e X; rw [q, s.symm]

def type (k : Σ n m, Mat (Fin n) (Fin m) × M.Sub (Fin m)) : ℝ := rk ((s.φ k.2.2.2).comap k.2.2.1)

instance instTopologicalSpace : TopologicalSpace (State M) := .induced type inferInstance

theorem inducing : IsInducing (type (M := M)) := ⟨rfl⟩

theorem exists_type (f : Mat ι κ) (X : M.Sub κ) : ∃ k, ∀ s : State M, rk ((s.φ X).comap f) = s.type k := by
  obtain ⟨n, ⟨a⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨m, ⟨b⟩⟩ := Finite.exists_equiv_fin κ
  refine ⟨⟨n, m, (Mat.pull b.symm).comp (f.comp (.pull a)), X.reindex b⟩, fun s => ?_⟩
  rw [← rk_reindex a, type]; congr 1; ext; simp

@[fun_prop] theorem continuous_comap (f : Mat ι κ) (X : M.Sub κ) : Continuous fun s : State M => rk ((s.φ X).comap f) := by
  obtain ⟨k, e⟩ := exists_type f X
  simp only [e]; exact (continuous_apply k).comp inducing.continuous

@[fun_prop] theorem continuous_eval (A : Formula M ι) : Continuous fun s : State M => rk (A.eval s.φ) := by
  simp only [A.rk_eval]; exact (continuous_comap ..).sub (continuous_comap ..)

theorem continuous_map (f : Mat ι κ) (X : M.Sub ι) : Continuous fun s : State M => rk ((s.φ X).map f) := by
  simpa [Formula.eval] using continuous_eval ⟨X, (1 : Mat ι ι), f⟩

theorem continuous_value (X : M.Sub ι) : Continuous fun s : State M => rk (s.φ X) := by simpa using continuous_map (1 : Mat ι ι) X

theorem exists_limit {I : Type} (𝒰 : Ultrafilter I) (s : I → State M) : ∃ t, Tendsto s 𝒰 (𝓝 t) := by
  let Λ := ultra 𝒰 fun i => (s i).N
  have t {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : M.Sub κ) := Λ.tendsto_rk fun i => ((s i).φ X).comap f
  simp only [Λ.lim_comap _ trivial] at t
  refine ⟨⟨_, ⟨fun X => Λ.lim fun i => (s i).φ X, by simp, by simp, fun {_ _ _ _ f _ _} l => ?_⟩, fun f g X => ?_⟩, ?_⟩
  · exact Λ.lim_comap f trivial ▸ Λ.lim_mono (.of_forall fun i => (s i).φ.le_comap l)
  · exact tendsto_nhds_unique (t f _) (by simpa only [symm] using t f X)
  · exact inducing.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun k => t ..)

instance : CompactSpace (State M) := by
  refine ⟨inducing.isCompact_iff.2 (isCompact_iff_isCompact_univ.2 (isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_))⟩
  choose s _ e using fun x : type (M := M) '' .univ => x.2
  obtain ⟨t, h⟩ := exists_limit 𝒰 s
  refine ⟨⟨_, t, trivial, rfl⟩, trivial, tendsto_subtype_rng (f := id) |>.2 ?_⟩
  simpa only [Function.comp_def, e, id] using inducing.tendsto_nhds_iff.1 h

structure Cut where
  {α : Type}
  [finite : Finite α]
  B : Formula M α
  e : Site ↪ Site
  off : On (Set.range e)ᶜ B.X
  proper : ⊥ < B.eval s.φ ∧ B.eval s.φ < ⊤

attribute [instance] Cut.finite

omit [Sited M] in
theorem size_mul_rk {N : Lin} [Ranked N] (S : Subquot N α) (f : Mat ι κ) (Y : N.Sub κ) : S.size * rk ((S.lax Y).comap f) =
    rk ((Y.left α ⊓ S.top.right κ ⊔ S.bot.right κ).comap (Subquot.mat α f) ⊓ S.top.right ι) - Nat.card ι * rk S.bot := by
  rw [← S.lift_induce, ← S.lift_comap, S.rk_lift, S.lax_apply]; ring

variable {s}

abbrev Cut.state (c : s.Cut) (b : Bool) : State M where
  N := (piece c.proper b).lin
  φ := (piece c.proper b).lax.comp (s.φ.comp (move c.e).toLax)
  symm {ι κ} _ _ f g X := by
    obtain ⟨S, -, o⟩ := exists_on X
    have p : perm (g.viaEmbedding c.e) (move c.e X) = move c.e (perm g X) := perm_move o fun _ _ => Perm.viaEmbedding_apply ..
    have q : perm (g.viaEmbedding c.e) c.B.X = c.B.X := On.fixed c.off fun _ => Perm.viaEmbedding_apply_of_notMem _ _ _
    have {U V : Perm Site → s.N.Sub c.α} (u : s.orbits U) (v : s.orbits V) := s.rk_orbits (Y := fun h =>
      ((s.φ (perm h (move c.e X))).left c.α ⊓ (U h).right κ ⊔ (V h).right κ).comap (Subquot.mat c.α f) ⊓ (U h).right ι)
        (by have := s.orbits_value (move c.e X); in_families) (g.viaEmbedding c.e)
    refine mul_left_cancel₀ (piece c.proper b).size_pos.ne' ?_
    simp only [Lax.comp_apply, size_mul_rk, sub_left_inj]
    cases b
    · simpa only [p, q, perm_one, piece, Formula.eval] using this s.orbits.top (s.orbits_eval c.B)
    · simpa only [p, q, perm_one, piece, Formula.eval] using this (s.orbits_eval c.B) s.orbits.bot

end State

end SteinbergRankThree.Bundles.DeFinettiTheory
