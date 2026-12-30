import Gln.Reciprocity.FontaineMazur.Local.Infinity.SharpBoxes

noncomputable section

open CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.Local.Infinity

variable {I : Type*} {S : Scale I} {P : I → Points} {V A : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Finite (V i)]
  [∀ i, AddCommGroup (A i)] {β : ∀ i, (P i).Pairing} {f : ∀ i, V i →+ A i} {Z W ξ : ∀ i, (P i).Point (V i)}

variable (S β f Z) in
def Injects : Prop := ∀ E : Elements S β, ∀ z ∈ E.group Z, E.map f z = 0 → z = 0

variable (S β Z) in
def Specialises (sources : Set (∀ i, (P i).Point (V i))) : Prop :=
  ∀ u : ∀ i, (P i).Point (V i), (S.Bounded fun i => ‖u i‖ ^ 2) →
    ∃ Y ∈ sources, S.Small fun i => ⟪u i, Y i⟫ - (β i).pair (u i) (Z i)

theorem Injects.inf_ker (h : Injects S β f Z) (E : Elements S β) : E.group Z ⊓ (E.map f).ker = ⊥ :=
  eq_bot_iff.2 fun z m => h E z m.1 m.2

theorem Injects.eq (h : Injects S β f Z) {E : Elements S β} {z z'} (m : z ∈ E.group Z) (m' : z' ∈ E.group Z)
    (e : E.map f z = E.map f z') : z = z' := sub_eq_zero.1 (h E _ (sub_mem m m') (by simp [e]))

theorem Injects.mono (h : Injects S β f Z) (le : ∀ E : Elements S β, E.group W ≤ E.group Z) : Injects S β f W :=
  fun E z m => h E z (le E m)

variable [S.Moderate V] [S.Moderate A] [∀ i, (β i).IsLocal]

theorem injects_iff [S.IsCrudeSubgroup₂ Z] : Injects S β f Z ↔ S.Small fun i => (β i).pair ((P i).noise (f i)) (Z i) := by
  refine ⟨fun h => small_of_elements β fun E => by rw [← E.dim_group_inf_ker, h.inf_ker, E.dim_bot], fun h E z m e => ?_⟩
  exact ((E.dim_nonpos_iff _).1 ((E.dim_group_inf_ker Z f).trans_le (E.value_nonpos h))).le ⟨m, e⟩

theorem Injects.generic [S.IsCrudeSubgroup₂ Z] (h : Injects S β f Z) : Injects S (fun i => (P i).innerPairing) f Z :=
  injects_iff.2 <| (injects_iff.1 h).mono fun i => by simpa using (β i).inner_le_pair ..

theorem Specialises.lifts {sources} [S.IsCrudeSubgroup₂ Z] (h : Specialises S β Z sources) (hZ : Injects S β f Z)
    (sW : S.IsSharp W) (hW : Injects S β f W) (sξ : S.IsSharp ξ) (onto : ∀ E : Generic S P, (E.map f).ker ⊔ E.group ξ = ⊤)
    (each : ∀ Y ∈ sources, S.IsCrudeSubgroup₂ Y ∧ ∀ E : Generic S P, ∀ z ∈ E.group W,
      ∃ z' ∈ E.group Y, z' ∈ E.group ξ ∧ E.map f z' = E.map f z) (E : Elements S β) :
    ∀ z ∈ E.group W, ∃ z' ∈ E.group Z, z' ∈ E.group ξ ∧ E.map f z' = E.map f z := by
  have := sW.1; have := sξ.1
  obtain ⟨B, join⟩ : ∃ B, IsJoin S W (fun i => (P i).subgroupPointNoise (f i).ker) B :=
    ⟨_, isJoin sW (sharp_subgroupPointNoise _) fun E => by rw [E.group_subgroupPointNoise_ker, hW.generic.inf_ker]⟩
  have := join.sharp.1
  have eB {β : ∀ i, (P i).Pairing} [∀ i, (β i).IsLocal] (h : Injects S β f W) (E : Elements S β) :
      E.group B = ((E.group W).map (E.map f)).comap (E.map f) := by
    rw [join.group_eq E (by rw [E.group_subgroupPointNoise_ker, h.inf_ker]), E.group_subgroupPointNoise_ker, AddSubgroup.comap_map_eq]
  have span (E : Generic S P) : E.group B ⊔ E.group ξ = ⊤ := by
    rw [eB hW.generic, AddSubgroup.comap_map_eq, sup_assoc, onto, sup_top_eq]
  obtain ⟨u, meet⟩ : ∃ u, IsMeet S B ξ u := ⟨_, isMeet join.sharp sξ span⟩
  have := meet.sharp.1
  obtain ⟨Y, mem, small⟩ := h u meet.sharp.1.bounded_norm_sq
  obtain ⟨crude, lifts⟩ := each Y mem
  have source : S.Small fun i => -(P i).mass (W i) - ⟪u i, Y i⟫ := small_of_elements (fun i => (P i).innerPairing) fun E => by
    rw [Ruler.value_sub, Ruler.value_neg, ← E.dim_group, value_inner meet.sharp crude, sub_nonpos, ← E.dim_map _ (E.map f) (hW.generic E)]
    refine E.dim_le_of_surjOn _ _ (E.map f) ?_
    rintro _ ⟨z, m, rfl⟩
    obtain ⟨z', mY, mξ, e⟩ := lifts E z m
    rw [meet.group_eq E (span E), eB hW.generic]
    exact ⟨z', ⟨⟨⟨z, m, e.symm⟩, mξ⟩, mY⟩, e⟩
  intro z m
  obtain ⟨z', ⟨mu, mZ⟩, e⟩ := E.surjOn_of_injOn (E.group u ⊓ E.group Z) ((E.group W).map (E.map f)) (E.map f)
    (fun x m => (eB hW E).le (E.group_mono meet.left m.1)) (fun x m => hZ E x m.2)
    ((E.dim_map_le ..).trans <| by
      rw [meet.sharp.dim_inf, E.dim_group, ← Ruler.value_neg]; exact (E.value_le source).trans (E.value_le small))
    _ ⟨z, m, rfl⟩
  exact ⟨z', mZ, E.group_mono meet.right mu, e⟩

end FontaineMazurTheory.Local.Infinity
