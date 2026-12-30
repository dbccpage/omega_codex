import Gln.GaussianModel.Foundations.Integers.GaloisExtensions.Lemmas
import Gln.GaussianModel.Foundations.Integers.FinitenessCriterion.UltrapowerHulls

noncomputable section
namespace GaussianFoundations.Integers.Twist
open Lin.Sub Filter Topology Galois Criterion

structure Setting (L M : Lin) [World L] [Tensor M] [Complete M] (G : Type) [Group G] [TopologicalSpace G] where
  ρ : Action G M
  faithful : ρ.Faithful
  lie : NoSmallSubgroups G
  β : ℝ → SitedFieldEmbedding M M
  β_zero {ι : Type} [Finite ι] (X : M.Sub ι) : β 0 X = X
  β_β {ι : Type} [Finite ι] (s t) (X : M.Sub ι) : β t (β s X) = β (s + t) X
  comm {ι : Type} [Finite ι] (t g) (X : M.Sub ι) : ρ g (β t X) = β t (ρ g X)
  e : PartialFieldEmb ρ.fixed L
  swaps : (Neutral : Class L).HasSwaps
  const : constants L ≤ e.range
  β_const {ι : Type} [Finite ι] (t) {X : M.Sub ι} : ρ.fixed X → Neutral (e X) → β t X = X
  generated (F : SubField M) : (∀ {ι : Type} [Finite ι] (X : M.Sub ι) (C),
    (ρ.fixed X ∧ ∀ t, Bdl (e (β t X)) ∧ ht (e (β t X)) ≤ C * Real.exp t) → F X) → ρ.fixed ≤ F

variable {L M M' Ω : Lin} [World L] [Tensor M] [Tensor M'] [Tensor Ω] {ι κ : Type} [Finite ι] [Finite κ] {C C' : ℝ} (Λ : Power M M')

def seqField (P : Families fun _ : ℕ => M) : SubField M' := sInf {F | ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : ℕ → M.Sub ι⦄, P X → F (Λ.lim X)}

section
variable {Λ} {P : Families fun _ : ℕ => M} {X : ℕ → M.Sub ι}

theorem seqField_lim (p : P X) : seqField Λ P (Λ.lim X) := SubField.sInf_apply.2 fun _ h => h p

theorem seqField_le {F : SubField M'} (l : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : ℕ → M.Sub ι⦄, P X → F (Λ.lim X)) : seqField Λ P ≤ F := sInf_le l

theorem seqField_near [Λ.Termwise] (h : ∀ {ι : Type} [Finite ι] (g) {X : ℕ → M.Sub ι}, P X → P fun n => perm g (X n))
    (m : seqField Λ P (Λ.lim X)) {ε : ℝ} (hε : 0 < ε) : ∃ Y, P Y ∧ ∀ᶠ n in hyperfilter ℕ, dist (X n) (Y n) < ε := by
  have := seqField_le (F := closureField (Λ.image P) fun g _ ⟨_, _, p, e⟩ => ⟨_, trivial, h g p, by simp [e]⟩)
    (fun _ _ X p => Class.le_closure (Λ.image P) ⟨X, trivial, p, rfl⟩) m
  obtain ⟨_, ⟨Y, -, p, rfl⟩, d⟩ := (Class.closure_iff (P := Λ.image P)).1 this ε hε
  exact ⟨Y, p, (Λ.tendsto_dist X Y).eventually_lt_const d⟩
end

namespace Setting
attribute [simp] β_zero β_β comm
variable [Complete M] {G : Type} [Group G] [TopologicalSpace G] (D : Setting L M G) {X Y : M.Sub ι}

theorem fixed_β (t) (h : D.ρ.fixed X) : D.ρ.fixed (D.β t X) := by simp_all

theorem rich : D.ρ.fixed.Rich := rich_of_rich_range D.e (.of_hasSwaps (hasPackings le_rfl) D.swaps D.const)

def galExt : GalExt D.ρ.fixed ⊤ G := ⟨fun g => (D.ρ g).toPartialFieldEmb ⊤, fun _ _ => id, fun _ => D.ρ.one_apply _, fun _ _ _ _ => D.ρ.mul_apply ..,
  fun _ => D.ρ.continuous _, fun g h => D.faithful g fun ι _ X => h ι X trivial, by simp⟩

theorem conjugate [Theory] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (σ τ : PartialFieldEmb (⊤ : SubField M) Ω)
    (h : ∀ {ι : Type} [Finite ι] {X : M.Sub ι}, D.ρ.fixed X → τ X = σ X) : ∃ g, ∀ {ι : Type} [Finite ι] (X : M.Sub ι), τ X = σ (D.ρ g X) :=
  (((Theory.out M).facts D.galExt D.rich).conjugate σ τ (SitedFieldEmbedding.id Ω).toPoint (SitedFieldEmbedding.id Ω).toPoint fun _ _ _ => h).imp fun _ e _ _ _ => e trivial

theorem compositum [Theory] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Complete Ω] (σ : SitedFieldEmbedding M Ω) {F : SubField Ω}
    (l : D.ρ.fixed ≤ F.preimage σ) : ∃ (H : Subgroup (Unit → G)) (E : GalExt F (F ⊔ σ.range) H), CompactSpace H ∧
      ∀ {ι : Type} [Finite ι] (h : H) (X : M.Sub ι), E h (σ X) = σ (D.ρ (h.1 ()) X) := by
  have := (Theory.out M).compositum (fun _ : Unit => D.galExt) (fun _ => σ.toPartialFieldEmb ⊤) F (fun _ => D.rich) fun _ _ _ _ h => l h
  rw [iSup_const] at this
  obtain ⟨H, E, c, e⟩ := this
  exact ⟨H, E, isCompact_iff_compactSpace.1 c.isCompact, fun h X => e h () trivial⟩

def HasExponentialHeightBound (X : M.Sub ι) (C : ℝ) : Prop := D.ρ.fixed X ∧ ∀ t, Bdl (D.e (D.β t X)) ∧ ht (D.e (D.β t X)) ≤ C * Real.exp t

namespace HasExponentialHeightBound
variable {D} (h : D.HasExponentialHeightBound X C)

theorem top : D.HasExponentialHeightBound (⊤ : M.Sub ι) 0 := by simp [HasExponentialHeightBound]

include h

theorem ht_le : Bdl (D.e X) ∧ ht (D.e X) ≤ C := by simpa using h.2 0
theorem nonneg : 0 ≤ C := (ht_nonneg h.ht_le.1).trans h.ht_le.2
theorem mono (l : C ≤ C') : D.HasExponentialHeightBound X C' := ⟨h.1, fun t => (h.2 t).imp_right (·.trans (by gcongr))⟩

theorem inf (k : D.HasExponentialHeightBound Y C') : D.HasExponentialHeightBound (X ⊓ Y) (C + C') := ⟨D.ρ.fixed.inf h.1 k.1, fun t => by
  rw [Hom.map_inf, D.e.map_inf (D.fixed_β t h.1) (D.fixed_β t k.1)]
  exact ⟨Bdl.inf (h.2 t).1 (k.2 t).1, by linarith [ht_inf_le (h.2 t).1 (k.2 t).1, (h.2 t).2, (k.2 t).2]⟩⟩

theorem map (f : Mat ι κ) : D.HasExponentialHeightBound (X.map f) C := ⟨D.ρ.fixed.map h.1, fun t => by
  rw [Hom.map_map, D.e.map_map f (D.fixed_β t h.1)]; exact ⟨Bdl.map (h.2 t).1, (ht_map_le f (h.2 t).1).trans (h.2 t).2⟩⟩

theorem comap (f : Mat κ ι) : D.HasExponentialHeightBound (X.comap f) C := ⟨D.ρ.fixed.comap h.1, fun t => by
  rw [Hom.map_comap, D.e.map_comap f (D.fixed_β t h.1)]; exact ⟨Bdl.comap (h.2 t).1, (ht_comap_le f (h.2 t).1).trans (h.2 t).2⟩⟩

protected theorem perm (g) : D.HasExponentialHeightBound (perm g X) C := ⟨D.ρ.fixed.perm_mem g h.1, fun t => by
  rw [SitedFieldEmbedding.map_perm, D.e.map_perm g (D.fixed_β t h.1), subbundle_perm_iff, ht_perm g (h.2 t).1]; exact h.2 t⟩

theorem flow (s) : D.HasExponentialHeightBound (D.β s X) (C * Real.exp s) := ⟨D.fixed_β s h.1, fun t => by simpa [mul_assoc, Real.exp_add] using h.2 (s + t)⟩

end HasExponentialHeightBound

theorem dense (x : D.ρ.fixed X) : ∀ ε > 0, ∃ Y, (∃ C, D.HasExponentialHeightBound Y C) ∧ dist X Y < ε :=
  let P : Class M := ⟨fun X => ∃ C, D.HasExponentialHeightBound X C, ⟨_, .top⟩, fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, h.inf k⟩, fun ⟨_, h⟩ => ⟨_, h.map _⟩, fun ⟨_, h⟩ => ⟨_, h.comap _⟩⟩
  P.closure_iff.1 (D.generated (closureField P fun g _ ⟨_, h⟩ => ⟨_, h.perm g⟩) (fun _ C h => P.le_closure ⟨C, h⟩) x)

def bounded : Families fun _ : ℕ => M where
  Mem X := ∃ C, ∀ n, D.HasExponentialHeightBound (X n) C
  top := ⟨0, fun _ => .top⟩
  inf := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, fun n => (h n).inf (k n)⟩
  map := fun ⟨_, h⟩ => ⟨_, fun n => (h n).map _⟩
  comap := fun ⟨_, h⟩ => ⟨_, fun n => (h n).comap _⟩

def Kb : SubField M' := seqField Λ D.bounded

theorem Kb_lim_of_height_bound {X : ℕ → M.Sub ι} (h : ∀ n, D.HasExponentialHeightBound (X n) C) : D.Kb Λ (Λ.lim X) := seqField_lim ⟨C, h⟩

variable [Λ.Termwise]

theorem exists_bounded_near_of_Kb_lim {X : ℕ → M.Sub ι} (m : D.Kb Λ (Λ.lim X)) {ε : ℝ} (hε : 0 < ε) : ∃ Y, D.bounded Y ∧ ∀ᶠ n in hyperfilter ℕ, dist (X n) (Y n) < ε :=
  seqField_near (P := D.bounded) (fun g _ ⟨_, h⟩ => ⟨_, fun n => (h n).perm g⟩) m hε

theorem Kb_le_star_fixed : D.Kb Λ ≤ star Λ D.ρ.fixed := seqField_le fun _ _ _ ⟨_, h⟩ => star_lim Λ fun n => (h n).1

def twist (s : ℕ → ℝ) : SitedFieldEmbedding M M' := ⟨Λ.limEmb (fun n => (D.β (s n)).toEmb) fun _ => trivial, by simp⟩

theorem twist_apply (s) : D.twist Λ s X = Λ.lim fun n => D.β (s n) X := rfl

theorem twist_mem {s : ℕ → ℝ} (l : ∀ n, s n ≤ 0) : D.ρ.fixed ≤ (D.Kb Λ).preimage (D.twist Λ s) := fun _ _ _ x =>
  ((D.Kb Λ).preimage _).closed.of_dist fun ε hε =>
    let ⟨Y, ⟨_, h⟩, d⟩ := D.dense x ε hε
    ⟨Y, D.Kb_lim_of_height_bound Λ fun n => (h.flow (s n)).mono (mul_le_of_le_one_right h.nonneg (Real.exp_le_one_iff.2 (l n))), d⟩

end Setting
end GaussianFoundations.Integers.Twist
