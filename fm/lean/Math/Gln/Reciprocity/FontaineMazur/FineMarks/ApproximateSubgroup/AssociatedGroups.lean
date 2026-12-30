import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.AlmostHomomorphismAction
import Gln.Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.Extension

noncomputable section

open Function Set Real FontaineMazurTheory.Traces
open scoped Pointwise

namespace FontaineMazurTheory.Fine.Scale

variable {I : Type*} {S : Scale I} {P : I → Points} {β : ∀ i, (P i).Pairing} [∀ i, (β i).IsLocal] (E : Elements S β)
  {A B : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)] [∀ i, AddCommGroup (B i)] [∀ i, Finite (B i)]
  [S.Moderate A] [S.Moderate B] {θ : ∀ i, A i → B i} {x x' x₀ : ∀ i, (P i).Point (A i)} {y y₀ : ∀ i, (P i).Point (B i)}
  {K K' K₀ : ∀ i, Set (A i)} {L L₀ : ∀ i, Set (B i)}

theorem Represents.dim_group (h : S.Represents x K) : E.dim (E.group x) = E.value fun i => log (K i).ncard := by
  have := h.isCrudeSubgroup
  rw [E.dim_group, ← E.value_neg]
  exact E.value_eq h.mass fun _ => by grind

variable {E} in
theorem Represents.inducedElementHom_mem_of_represents (h : S.Represents x K) (k : S.Represents y L) (hθ : S.IsAlmostHom θ) (m : S.Maps θ K L) {a}
    (mem : a ∈ E.group x) : E.inducedElementHom θ a ∈ E.group y :=
  have := h.isCrudeSubgroup
  have := k.isCrudeSubgroup
  (h.arrow k hθ m).inducedElementHom_mem_group hθ mem

theorem IsMeetSum.group (m : S.IsMeetSum θ K L K₀ L₀) (hθ : S.IsAlmostHom θ) (h : S.Represents x K) (k : S.Represents y L)
    (h₀ : S.Represents x₀ K₀) (k₀ : S.Represents y₀ L₀) :
    E.group x₀ = E.group x ⊓ (E.group y).comap (E.inducedElementHom θ) ∧ E.group y₀ = (E.group x).map (E.inducedElementHom θ) ⊔ E.group y := by
  have ext := m.isExtension hθ k.approx
  have hz := (h.sum k).image hθ.shear
  set z := fun i => (P i).relabel (shearBy (θ i)) ((P i).sum (x i) (y i))
  clear_value z
  have := hz.isCrudeSubgroup; have := h.isCrudeSubgroup; have := k.isCrudeSubgroup; have := h₀.isCrudeSubgroup; have := k₀.isCrudeSubgroup
  have mem (a b) : E.pair a b ∈ E.group z ↔ a ∈ E.group x ∧ b - E.inducedElementHom θ a ∈ E.group y := by
    have inv := hθ.shear.symm
    have first := hθ.comp (isAlmostHom_fst (B := B))
    have e : E.inducedElementHom (fun i => (shearBy (θ i)).symm) (E.pair a b) = E.pair a (b - E.inducedElementHom θ a) :=
      (E.almostHomMap_prod isAlmostHom_fst (isAlmostHom_snd.sub first) _).trans <| by
        rw [E.almostHomMap_sub isAlmostHom_snd first, ← E.inducedElementHom_comp hθ isAlmostHom_fst]; simp
    refine ⟨fun mem => ?_, fun mem => ?_⟩
    · simpa [e] using hz.inducedElementHom_mem_of_represents (h.sum k) inv (hθ.shear.within_equiv_image.1 within_self) mem
    · have := (h.sum k).inducedElementHom_mem_of_represents (E := E) hz hθ.shear maps_image (a := E.pair a (b - E.inducedElementHom θ a)) (by simpa using mem)
      simpa only [← e, E.inducedElementHom_comp hθ.shear inv, Equiv.apply_symm_apply, E.inducedElementHom_id] using this
  obtain ⟨t, s⟩ := ext.exists_shear (fun _ => isSplitting_prodComm) h₀ hz k₀
  have ker : E.dim (E.group z ⊓ E.snd.ker) = E.dim (E.group x₀) := by
    have e i : (P i).subgroupPointNoise (AddMonoidHom.snd (A i) (B i)).ker =
        (P i).relabel ((shearBy (t i)).trans (.prodComm _ _)) ((P i).sum 0 ((P i).neg _)) := by
      rw [Points.subgroupPointNoise_ker, ← Points.noise_infoSubWhole_fst, Points.noise_relabel_infoSubWhole]; rfl
    rw [← E.snd_map, E.dim_group_inf_ker, E.dim_group]
    simp only [← Points.subgroupPointNoise_ker]
    rw [s.value_pair_right β]
    simp only [e]
    simp
  have total : E.dim (E.group z) = E.dim (E.group x₀) + E.dim (E.group y₀) := by
    simp [E.dim_group, E.value_eq s.small_mass fun _ => le_rfl]
  have left := E.surjOn_of_injOn (E.group x₀) (E.group z ⊓ E.snd.ker) (E.map fun i => .inl (A i) (B i))
    (fun a mem => ⟨E.map_mem_group _ (h₀.arrow hz (isAlmostHom _) ext.maps_left) mem, by simp⟩) (by simp) ker.le
  have right := E.eq_of_le_of_dim_le (X := (E.group z).map E.snd) (X' := E.group y₀)
    (AddSubgroup.map_le_iff_le_comap.2 fun a => E.map_mem_group _ (hz.arrow k₀ (isAlmostHom _) ext.maps_right))
    (by linarith [E.dim_map_add (E.group z) E.snd])
  constructor <;> ext a
  · exact ⟨fun ha => by simpa [mem] using E.map_mem_group _ (h₀.arrow hz (isAlmostHom _) ext.maps_left) ha,
      fun ha => by simpa using left (E.pair a 0) (by simpa [mem] using ha)⟩
  · simp [← right, E.exists_pair, mem, AddSubgroup.mem_sup, ← eq_sub_iff_add_eq']

namespace Represents

variable [BoundedPrimes A] [BoundedPrimes B]

theorem group_image (h : S.Represents x K) (hθ : S.IsAlmostHom θ) (k : S.Represents y fun i => θ i '' K i) :
    E.group y = (E.group x).map (E.inducedElementHom θ) := by
  simpa using (IsMeetSum.group E ⟨fun _ _ => by rw [h.approx.within_inter hθ.isApprox_ker, hθ.within_ker, within_zero],
    fun _ _ => hθ.within_image.trans (exists_congr fun _ => and_congr_right' (.trans ⟨Close.few, .mk⟩ within_zero.symm))⟩
    hθ h represents_zero (h.approx.inter hθ.isApprox_ker).represents k).2

theorem group_range (k : S.Represents y fun i => range (θ i)) (hθ : S.IsAlmostHom θ) : E.group y = (E.inducedElementHom θ).range := by
  simpa [AddMonoidHom.range_eq_map] using represents_neg.group_image E hθ (y := y) (by simpa using k)

theorem group_preimage (k : S.Represents y L) (hθ : S.IsAlmostHom θ) (h : S.Represents x fun i => almostPreimage (θ i) (L i)) :
    E.group x = (E.group y).comap (E.inducedElementHom θ) := by
  refine (IsMeetSum.group E ⟨fun _ _ => ?_, fun _ _ => ?_⟩ hθ represents_neg k h
    (hθ.isApprox_range.sum k.approx).represents).1.trans (by simp)
  · simp [hθ.within_preimage k.approx, within_univ]
  · simp only [within_sum, within_range, within_univ, true_and]
    exact ⟨fun ⟨_, ⟨a, c⟩, w⟩ => ⟨a, (Close.rfl.sub c.symm).within w⟩, fun ⟨a, w⟩ => ⟨_, ⟨a, .rfl⟩, w⟩⟩

theorem group_ker (h : S.Represents x fun i => almostKer (θ i)) (hθ : S.IsAlmostHom θ) : E.group x = (E.inducedElementHom θ).ker := by
  simpa using represents_zero.group_preimage E hθ (x := x) (by simpa [almostPreimage, almostKer, sub_eq_zero] using h)

end Represents

theorem IsAlmostHom.rank_almostHomMap [BoundedPrimes A] [BoundedPrimes B] (h : S.IsAlmostHom θ) :
    E.rank (E.inducedElementHom θ) = E.value fun i => logRange (θ i) := by
  rw [Elements.rank, ← h.isApprox_range.represents.group_range E h]
  exact h.isApprox_range.represents.dim_group E

end FontaineMazurTheory.Fine.Scale
