import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

noncomputable section
namespace RamanujanBound.Average.Edge
open CategoryTheory Limits

variable {F R : Type} [Field F] [AddCommGroup R] [Module F R] {C : Type*} [Category C] [Abelian C] {T T' U V : C}

variable (F V) in
class Acts where
  θ : F →+* End V

variable [Acts F V]

scoped instance instModuleHom_gaussianModel (T : C) : Module F (T ⟶ V) := .compHom _ (Acts.θ (F := F) (V := V))

theorem smul_def (c : F) (f : T ⟶ V) : c • f = f ≫ Acts.θ c := rfl
@[simp] theorem comp_smul (c : F) (g : T' ⟶ T) (f : T ⟶ V) : g ≫ (c • f) = c • (g ≫ f) := (Category.assoc ..).symm

@[simps] def pre (g : T' ⟶ T) : (T ⟶ V) →ₗ[F] (T' ⟶ V) := ⟨⟨(g ≫ ·), by simp⟩, by simp⟩

structure Univ (Λ Λ' P : Submodule F R) (ρ : R →ₗ[F] (U ⟶ V)) where
  W : C
  p : W ⟶ U
  ev : R →ₗ[F] (W ⟶ V)
  agree : ∀ f ∈ Λ, ev f = p ≫ ρ f
  vanish : ∀ f ∈ Λ', ev f = 0
  zero {T : C} (g : T ⟶ W) : g ≫ p = 0 → (∀ f ∈ P, g ≫ ev f = 0) → g = 0
  lift {T : C} (u : T ⟶ U) (l : R →ₗ[F] (T ⟶ V)) : (∀ f ∈ Λ, l f = u ≫ ρ f) → (∀ f ∈ Λ', l f = 0) →
    ∃ g : T ⟶ W, g ≫ p = u ∧ ∀ f ∈ P, g ≫ ev f = l f

variable {Λ Λ' P : Submodule F R} {ρ : R →ₗ[F] (U ⟶ V)}

theorem Univ.ext (W : Univ Λ Λ' P ρ) {g g' : T ⟶ W.W} (h : g ≫ W.p = g' ≫ W.p) (e : ∀ f ∈ P, g ≫ W.ev f = g' ≫ W.ev f) : g = g' :=
  sub_eq_zero.1 (W.zero _ (by simp [h]) fun f hf => by simp [e f hf])

theorem exists_glue (u : T ⟶ U) (h : ∀ f ∈ Λ ⊓ Λ', u ≫ ρ f = 0) :
    ∃ l : R →ₗ[F] (T ⟶ V), (∀ f ∈ Λ, l f = u ≫ ρ f) ∧ ∀ f ∈ Λ', l f = 0 := by
  let q := Λ'.mkQ ∘ₗ Λ.subtype
  obtain ⟨s, hs⟩ := (q.ker.liftQ q le_rfl).exists_leftInverse_of_injective (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  refine ⟨q.ker.liftQ (pre u ∘ₗ ρ ∘ₗ Λ.subtype) (fun f hf => h f ⟨f.2, by simpa [q] using hf⟩) ∘ₗ s ∘ₗ Λ'.mkQ, fun f hf => ?_, fun f hf => ?_⟩
  · have : s (Submodule.Quotient.mk f) = Submodule.Quotient.mk ⟨f, hf⟩ := congr($hs (Submodule.Quotient.mk ⟨f, hf⟩))
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, this]; rfl
  · simp [(Submodule.Quotient.mk_eq_zero _).2 hf]

theorem comp_span_eq_zero {u : T ⟶ U} {s : Set R} (h : ∀ f ∈ s, u ≫ ρ f = 0) : ∀ f ∈ Submodule.span F s, u ≫ ρ f = 0 :=
  fun _ hf => (Submodule.span_le (p := (pre u ∘ₗ ρ).ker)).2 h hf

theorem Univ.insert (W : Univ Λ Λ' P ρ) (h : Λ ⊔ Λ' ≤ P) (r : R) : Nonempty (Univ Λ Λ' (P ⊔ .span F {r}) ρ) := by
  by_cases hr : r ∈ P
  · rw [sup_of_le_left (by simpa)]; exact ⟨W⟩
  obtain ⟨c, c0, c1⟩ := LinearMap.exists_extend_of_notMem (0 : P →ₗ[F] F) hr 1
  replace c0 (f) (hf : f ∈ P) : c f = 0 := congr($c0 ⟨f, hf⟩)
  obtain ⟨h, h'⟩ := sup_le_iff.1 h
  refine ⟨W.W ⊞ V, biprod.fst ≫ W.p, pre biprod.fst ∘ₗ W.ev + c.smulRight (biprod.snd - biprod.fst ≫ W.ev r),
    fun f hf => by simp [c0 f (h hf), W.agree f hf], fun f hf => by simp [c0 f (h' hf), W.vanish f hf], fun g a b => ?_, fun u l a b => ?_⟩
  · ext
    · simpa using W.zero (g ≫ biprod.fst) (by simpa) fun f hf => by simpa [c0 f hf] using b f (Submodule.mem_sup_left hf)
    · simpa [c1] using b r (Submodule.mem_sup_right (Submodule.mem_span_singleton_self r))
  · obtain ⟨g, a, b⟩ := W.lift u l a b
    refine ⟨biprod.lift g (l r), by simpa, fun f hf => ?_⟩
    obtain ⟨f, m, _, hd, rfl⟩ := Submodule.mem_sup.1 hf
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hd
    rw [map_add, map_smul]
    simp [c0 f m, c1, b f m]

theorem nonempty_univ (ρ : R →ₗ[F] (U ⟶ V)) (h : (Λ ⊓ Λ').FG) (h' : ∃ D : Submodule F R, D.FG ∧ P = Λ ⊔ Λ' ⊔ D) :
    Nonempty (Univ Λ Λ' P ρ) := by
  classical
  obtain ⟨_, ⟨s, rfl⟩, rfl⟩ := h'
  induction s using Finset.induction with
  | insert r s _ ih =>
    rw [Finset.coe_insert, Submodule.span_insert, sup_comm (Submodule.span F {r}), ← sup_assoc]
    exact ih.some.insert le_sup_left r
  | empty =>
    obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.1 h
    let q := Pi.lift fun i => ρ (s i)
    obtain ⟨e, a, b⟩ := exists_glue (Λ := Λ) (Λ' := Λ') (ρ := ρ) (kernel.ι q) <| hs ▸ comp_span_eq_zero <| Set.forall_mem_range.2 fun i => by
      simpa [q, -kernel.condition_assoc] using kernel.condition_assoc q (Pi.π _ i)
    refine ⟨kernel q, kernel.ι q, e, a, b, fun g z _ => zero_of_comp_mono _ z, fun u l a' b' => ⟨kernel.lift q u ?_, kernel.lift_ι .., fun f hf => ?_⟩⟩
    · ext i
      have : s i ∈ Λ ⊓ Λ' := hs ▸ Submodule.subset_span ⟨i, rfl⟩
      simp [q, ← a' _ this.1, b' _ this.2]
    · obtain ⟨f, m, g, hg, rfl⟩ := Submodule.mem_sup.1 (by simpa using hf : f ∈ Λ ⊔ Λ')
      simp [a f m, b g hg, a' f m, b' g hg]

end RamanujanBound.Average.Edge
