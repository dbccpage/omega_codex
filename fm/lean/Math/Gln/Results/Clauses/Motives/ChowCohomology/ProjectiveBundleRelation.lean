import Gln.Results.Clauses.Motives.Correspondences.AdicCoefficientSteps

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)

namespace MainClauses.ArithmeticGeometry.Chow

namespace Formula

variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : Type} [Field κ] {T X Y : Scheme.{0}}

theorem pull_pull (f : T ⟶ X) (g : X ⟶ Y) (i : ℕ) (x : H ℓ Y i) : pull f i (pull g i x) = pull (f ≫ g) i x :=
  (LinearMap.congr_fun (EtaleCohomologyTheory.W_pull_comp f g i) x).symm

theorem exists_point (x : X) : ∃ (L : Type) (_ : Field L) (s : Sp L ⟶ X), Set.range s = {x} :=
  ⟨X.residueField x, inferInstance, X.fromSpecResidueField x, Scheme.range_fromSpecResidueField x⟩

theorem range_comp (s : T ⟶ X) (g : X ⟶ Y) : Set.range (s ≫ g) = g '' Set.range s := by
  rw [← Set.range_comp]
  rfl

theorem not_coords_zero {n : ℕ} {L : Type} [Field L] {s : Sp L ⟶ Space κ n} (h : HasCoords (B := .of L) s 0) : False := by
  obtain ⟨i, hi⟩ := h.unit
  exact not_isUnit_zero (M₀ := L) hi

theorem separated (n : ℕ) : (Space κ n).IsSeparated := by
  have := Space.isProper κ n
  refine ⟨?_⟩
  rw [← terminal.comp_from (Space.π κ n)]
  infer_instance

theorem secant_class (maps : St_maps) (h : Hyper ℓ κ) {n : ℕ} {f g : T ⟶ Space κ n} {k : T ⟶ Space κ (sq n)} (hk : IsSecant f g k) :
    pull k 2 (h.h _) = pull f 2 (h.h n) + pull g 2 (h.h n) := by
  obtain ⟨k', segre, linear⟩ := ((maps κ).2.2.1 T n f g hk.2.1).2 k hk
  rw [h.linear linear, h.segre segre]

theorem cl_of (h : Hyper ℓ κ) {t : T ⟶ Sp κ} {n : ℕ} (x : T ⟶ Space κ n) (hx : x ≫ Space.π κ n = t) :
    h.cl (t := t) (FreeAbelianGroup.of ⟨n, x, hx⟩) = pull x 2 (h.h n) :=
  FreeAbelianGroup.lift_apply_of _ _

end Formula

open Formula in
theorem st_strata (cup : Cup) (maps : St_maps) (vanish : St_vanish) : St_strata := by
  intro κ _ S t r
  induction r with
  | zero =>
    intro n C split
    refine ⟨Fin.elim0, fun ℓ _ h E π k _ points => ?_⟩
    have : IsEmpty E := ⟨fun y => by
      obtain ⟨L, _, s, -⟩ := exists_point y
      obtain ⟨w, hw, coords⟩ := points L s
      obtain rfl : w = 0 := split L _ hw
      exact not_coords_zero coords⟩
    exact ((cup ℓ).empty E _).elim _ _
  | succ r ih =>
    rintro n C ⟨x, hx, split⟩
    obtain ⟨D, hD⟩ := ih _ _ split
    refine ⟨Fin.snoc (α := fun _ => Div t) (fun i => D i - FreeAbelianGroup.of ⟨n, x, hx⟩) (FreeAbelianGroup.of ⟨n, x, hx⟩),
      fun ℓ _ h E π k base points => ?_⟩
    obtain ⟨U, k', sec, hU⟩ := ((maps κ).2.2.1 E n (π ≫ x) k (by rw [base, Category.assoc, hx])).1
    have := separated (κ := κ) n
    have cover : ∀ y : E, y ∈ Set.range U.ι ∨ y ∈ Set.range (equalizer.ι (π ≫ x) k) := by
      intro y
      by_cases hy : y ∈ U
      · exact .inl (by rwa [Scheme.Opens.range_ι])
      · obtain ⟨L, _, s, hs⟩ := exists_point y
        have e : s ≫ π ≫ x = s ≫ k := by
          by_contra ne
          exact hy (Set.singleton_subset_iff.1 (hs ▸ (hU L s).2 ne))
        right
        rw [← equalizer.lift_ι s e, range_comp] at hs
        exact Set.image_subset_range _ _ (hs.ge rfl)
    refine (vanish.1 E U _ U.ι (equalizer.ι (π ≫ x) k) cover).2 ℓ _ _ _ _ _ _ ?_ ?_
    · rw [(cup ℓ).pull_prod]
      refine Eq.trans (congrArg (prod r) (funext fun i => ?_)) (hD ℓ h U (U.ι ≫ π) k' (by rw [sec.1]; simp only [Category.assoc, hx]) fun L _ s => ?_)
      · simp only [Fin.init, Fin.snoc_castSucc, map_sub, cl_of, pull_pull, secant_class maps h sec]
        abel
      · obtain ⟨w, hw, coords⟩ := points L (s ≫ U.ι)
        obtain ⟨a, ha⟩ := exists_coords_field (s ≫ U.ι ≫ π ≫ x)
        rw [Category.assoc] at hw coords
        exact ⟨_, ⟨a, w, by simpa only [Category.assoc] using ha, hw, rfl⟩, sec.2.2 L s a w ha coords⟩
    · simp only [Fin.snoc_last, map_sub, cl_of, pull_pull, equalizer.condition, sub_self]

end MainClauses.ArithmeticGeometry.Chow
