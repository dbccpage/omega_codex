import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.AuxiliaryLattice

noncomputable section
namespace RankTwoForms.Component
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {E : K.Sub Unit} {S T : Set Site} {Y Y' Z : K.Mod Unit}

variable (E S Y Y') in
structure Cancels : Prop where
  le {Z : K.Mod Unit} : Lies S Z → Y ≤ Z → Y' ≤ Z
  len_eq {Z : K.Mod Unit} : Lies S Z → Y ≲ Z → len Y Z = rk E * len Y' Z

theorem Cancels.inf (e : On Sᶜ E) (y : Lies S Y) (p : 0 < rk E) : Cancels E S (Y ⊓ sub E) Y := by
  refine ⟨fun {Z} z l => (smul_le_smul_iff_of_fibreRank (I := lat E) (by simpa using p.ne')).1 ?_, fun {Z} z w => ?_⟩
  · rw [lat_smul, lat_smul]; simpa
  · obtain ⟨t, w⟩ := w
    have : Y ≲ Z := ⟨t, (smul_le_smul_iff_of_fibreRank (I := lat E) (by simpa using p.ne')).1 (by rw [lat_smul, lat_smul]; simpa using w)⟩
    simpa using Hall.len_inf_pow (Q := E) Y Z

theorem exists_cancels (p : 0 < rk E) (c : S.Countable) (e : On Sᶜ E) (l : Y ≤ sub E) : ∃ Y', Cancels E S Y Y' ∧ (∀ T ⊆ S, Lies Tᶜ Y → Lies Tᶜ Y') ∧
    ∀ Z, Lies S Z → Z ⊓ sub E ≲ Y → Z ≲ Y' ∧ len (Z ⊓ sub E) Y = rk E * len Z Y' := by
  obtain ⟨U, u, o⟩ := exists_lies (Y.prod (sub E))
  obtain ⟨d⟩ := nonempty_spectator (Z := lat E) (fun h => by simp [show E = ⊥ from lat_inj.1 (by simpa using h)] at p) c (c.union u)
  have a {Z} (z : Lies S Z) : d.down (Z ⊓ sub E) = Z := by have := d.cancel z; rwa [lat_smul, pow_unit] at this
  refine ⟨d.down Y, ⟨fun z i => a z ▸ d.mono (le_inf i l), fun {Z} z w => ?_⟩, fun _ => d.off, fun Z z w => ⟨a z ▸ d.within w, ?_⟩⟩
  · simpa [a z, len_inf_of_le l] using (d.len_down (X := Y) (Y := Z ⊓ sub E) (by sites) (by sites) (by simpa) (by within)).symm
  · simpa [a z] using (d.len_down (by sites) (by sites) (by simp) w).symm

theorem exists_cancels_off (p : 0 < rk E) (c : S.Countable) (e : On Sᶜ E) (l : Y ≤ sub E) :
    ∃ (Y' : _) (R : Set Site), R.Countable ∧ Disjoint S R ∧ Cancels E Rᶜ Y Y' := by
  obtain ⟨U, u, _, _⟩ := Site.exists_large ((eventually_lies Y).and (eventually_on E))
  obtain ⟨f, i, d⟩ : ∃ f : ℕ → Site, f.Injective ∧ Disjoint (S ∪ U) (.range f) := by
    obtain ⟨g, d⟩ := Site.exists_disjoint (Set.countable_range (Infinite.natEmbedding Site)) (c.union u)
    exact ⟨g ∘ _, g.injective.comp (Infinite.natEmbedding _).injective, by rwa [Set.range_comp]⟩
  obtain ⟨Y', h, off, -⟩ := exists_cancels p (c.union (Set.countable_range f)) (by sites) l
  obtain ⟨U', s, u', o'⟩ := Lies.exists_countable (off _ Set.subset_union_right (by sites))
  have key {Z : K.Mod Unit} (z : Lies ((U ∪ U') \ S)ᶜ Z) : ∃ g, move g Y = Y ∧ move g Y' = Y' ∧ Lies (S ∪ .range f) (move g Z) := by
    obtain ⟨T, k, t, z⟩ := Lies.exists_countable z
    obtain ⟨n, j⟩ := Set.countable_iff_exists_injOn.1 t
    obtain ⟨j, e⟩ := Site.exists_extend t (i.comp_injOn j)
    have m : j '' T ⊆ .range f := Set.image_subset_iff.2 fun x m => by simp [e x m]
    obtain ⟨g, a, b⟩ := Site.exists_glue₂ ((c.union u).union u') (t.mono (Set.sdiff_subset (t := S))) 1 j (by sites)
      (.mono_right ((Set.image_mono Set.sdiff_subset).trans m) (by rw [Equiv.Perm.coe_one, Set.image_id]; sites))
    refine ⟨g, Lies.fixed (by sites) a, Lies.fixed (by sites) a, Lies.mono (Lies.image z g) (Set.image_subset_iff.2 fun x k => ?_)⟩
    by_cases h : x ∈ S
    exacts [by simp [a x (by simp [h]), h], by simp [b x ⟨k, h⟩, e x k]]
  refine ⟨Y', (U ∪ U') \ S, (u.union u').mono Set.sdiff_subset, Set.disjoint_sdiff_right, fun z l => ?_, fun z w => ?_⟩ <;> obtain ⟨g, a, b, z⟩ := key z
  · exact move_le_move_iff.1 (b.trans_le (h.le z (a ▸ move_le_move_iff.2 l)))
  · rw [← len_move g Y, ← len_move g Y', a, b, h.len_eq z (a ▸ w.move g)]

end RankTwoForms.Component
