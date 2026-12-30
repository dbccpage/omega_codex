import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ResidueFields.RootResidues
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Statements

open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing

noncomputable section
namespace NormFunctor.ResidualImageExponent
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem red_eq {R : Rep m (Ol l)} {g g' : G} (h : ∀ i j, ‖(gen R g').val i j - (gen R g).val i j‖ < 1) :
    red R g' = red R g := by
  ext i j
  have e := h i j
  change residue (Ol l) ((R g').val i j) = residue (Ol l) ((R g).val i j)
  rw [← sub_eq_zero, ← map_sub, Classicality.EsymmFrobeniusIterate.norm_lt_iff]
  simpa [gen, Matrix.GeneralLinearGroup.map_apply] using e

theorem red_fin {L : Fld} {R : Rep m (Ol l)} (hR : IsRep (Gal L) R) : ((red R) '' (Gal L : Set G)).Finite := by
  classical
  have hK : IsCompact (Gal L : Set G) := (isClosed_Gal L).isCompact
  obtain ⟨t, ht⟩ := hK.elim_nhdsWithin_subcover'
    (fun g _ => {g' | ∀ i j, ‖(gen R g').val i j - (gen R g).val i j‖ < 1}) (fun g hg => by
      have hc : ∀ i j, ContinuousWithinAt (fun g' => (gen R g').val i j) (Gal L : Set G) g := fun i j =>
        (continuous_id.matrix_elem i j).continuousAt.comp_continuousWithinAt (hR.2 g hg)
      have ev := Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
        (hc i j).eventually (Metric.ball_mem_nhds ((gen R g).val i j) one_pos)
      exact ev.mono fun g' h i j => by simpa [Metric.mem_ball, dist_eq_norm] using h i j)
  refine ((t.image Subtype.val).finite_toSet.image (red R)).subset ?_
  rintro _ ⟨g', hg', rfl⟩
  have hu := ht hg'
  simp only [Set.mem_iUnion] at hu
  obtain ⟨x, hxt, hx⟩ := hu
  exact ⟨x, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hxt), (red_eq hx).symm⟩

theorem red_mul {L : Fld} {R : Rep m (Ol l)} (hR : IsRep (Gal L) R) {a b : G} (ha : a ∈ Gal L) (hb : b ∈ Gal L) :
    red R (a * b) = red R a * red R b := by
  show Matrix.GeneralLinearGroup.map _ (R (a * b)) = Matrix.GeneralLinearGroup.map _ (R a) * Matrix.GeneralLinearGroup.map _ (R b)
  rw [hR.1 a ha b hb, map_mul]

theorem reduction_apply_pow {L : Fld} {R : Rep m (Ol l)} (hR : IsRep (Gal L) R) {g : G} (hg : g ∈ Gal L) (k : ℕ) :
    red R (g ^ k) = red R g ^ k := by
  induction k with
  | zero =>
    have := red_mul hR (one_mem (Gal L)) (one_mem (Gal L))
    rw [one_mul] at this
    rw [pow_zero, pow_zero]
    exact mul_left_cancel (a := red R 1) (by rw [mul_one]; exact this.symm)
  | succ k ih => rw [pow_succ, red_mul hR (pow_mem hg k) hg, ih, pow_succ]

theorem period {Γ : Type} [Group Γ] {a : Γ} {i j : ℕ} (h : i < j) (e : a ^ i = a ^ j) : a ^ (j - i) = 1 := by
  have e2 : a ^ j = a ^ i * a ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' h.le]
  rw [e2] at e
  exact (mul_left_cancel (a := a ^ i) (by rw [mul_one]; exact e)).symm

theorem red_pow {L : Fld} {R : Rep m (Ol l)} (hR : IsRep (Gal L) R) : ∃ N > 0, ∀ g ∈ Gal L, red R g ^ N = 1 := by
  obtain ⟨F, hF⟩ := (red_fin hR).exists_finset_coe
  refine ⟨F.card.factorial, Nat.factorial_pos _, fun g hg => ?_⟩
  have hm : ∀ k ∈ Finset.range (F.card + 1), red R g ^ k ∈ F := fun k _ => by
    rw [← Finset.mem_coe, hF, ← reduction_apply_pow hR hg]
    exact ⟨_, pow_mem hg k, rfl⟩
  obtain ⟨i, hi, j, hj, hij, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp) hm
  have key : ∀ i j, i < j → j < F.card + 1 → red R g ^ i = red R g ^ j → red R g ^ F.card.factorial = 1 := by
    intro i j h hj e
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt h) (by omega : j - i ≤ F.card)
    rw [hc, pow_mul, period h e, one_pow]
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key i j h (Finset.mem_range.1 hj) e
  · exact key j i h (Finset.mem_range.1 hi) e.symm

theorem eig_pow {R : Rep m (Ol l)} {g : G} {N : ℕ} (hN : red R g ^ N = 1) {x : Ql l}
    (hx : x ∈ Classicality.eig (gen R g).val) : ‖x ^ N - 1‖ < 1 := by
  have hx' : x ∈ spectrum (Ql l) ((R g).val.map (algebraMap (Ol l) (Ql l))) := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact (Polynomial.mem_roots'.1 hx).2
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map] at hx'
  have hI : IsIntegral (Ol l) x := ⟨(R g).val.charpoly, Matrix.charpoly_monic _, by
    rw [← Polynomial.eval_map]; exact hx'⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hI
  have h0 : (R g).val.charpoly.eval y = 0 := by
    have := hx'.eq_zero
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply] at this
    exact (map_eq_zero_iff _ (IsFractionRing.injective (Ol l) (Ql l))).1 this
  have h1 := congrArg (residue (Ol l)) h0
  rw [map_zero, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, ← Matrix.charpoly_map] at h1
  have hs : residue (Ol l) y ∈ spectrum (kl l) (red R g).val := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly]; exact h1
  have hp : residue (Ol l) y ^ N ∈ spectrum (kl l) ((red R g).val ^ N) := spectrum.pow_image_subset _ N ⟨_, hs, rfl⟩
  rw [← Units.val_pow_eq_pow_val, hN, Units.val_one] at hp
  have ht : residue (Ol l) y ^ N = 1 := by
    by_contra hne
    apply spectrum.mem_iff.1 hp
    rw [← map_one (algebraMap (kl l) (Matrix (Fin m) (Fin m) (kl l))), ← map_sub]
    exact (Ne.isUnit (sub_ne_zero.2 hne)).map _
  have := (Classicality.EsymmFrobeniusIterate.norm_lt_iff l (y ^ N - 1)).1 (by rw [map_sub, map_pow, map_one, ht, sub_self])
  simpa using this

theorem resExp {L : Fld} {R : Rep m (Ol l)} (hR : IsRep (Gal L) R) :
    ∃ N > 0, ∀ N', N ∣ N' → ∀ g ∈ Gal L, ∀ x ∈ Classicality.eig (gen R g).val, ‖x ^ N' - 1‖ < 1 := by
  obtain ⟨N, hN, h⟩ := red_pow hR
  refine ⟨N, hN, fun N' hd g hg x hx => eig_pow ?_ hx⟩
  obtain ⟨c, rfl⟩ := hd
  rw [pow_mul, h g hg, one_pow]
end NormFunctor.ResidualImageExponent
end
