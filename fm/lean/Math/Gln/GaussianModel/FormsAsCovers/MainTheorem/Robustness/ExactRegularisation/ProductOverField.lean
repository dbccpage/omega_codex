import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.ComparableProducts

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open CategoryTheory Limits Finset RamanujanBound RamanujanBound.Axes GenericFibreTheory.Rational Transport Ranks CochainComplex
open FormsAsCovers.Rate.Fast (Models exists_models Flat CohomologyBoundedBy)
open Language.Thick (coh len_coh)
open Transport.Frame (rowsOf irreg rowModuleFunctor)
open scoped ENNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Gauged R] {X Y Z : 𝔸.Mod R} {a : G} {M : Rate.Moves 𝒜 .univ} {𝒞 : ℕ → GrMod 𝒜 (ModuleCat.{0} R) → G → Prop}
local notation "ℓ" => Gauged.gauge (R := R)

variable (𝔸 M 𝒞) in
structure AreLayers : Prop where
  sub {k : ℕ} {N N' : GrMod 𝒜 (ModuleCat.{0} R)} {a : G} (f : N ⟶ N') : ℓ (f.app a).hom.ker ⊥ = 0 → 𝒞 k N' a → 𝒞 k N a
  quot {k : ℕ} {N N' : GrMod 𝒜 (ModuleCat.{0} R)} {a : G} (f : N ⟶ N') : ℓ ⊤ (f.app a).hom.range = 0 → 𝒞 k N a → 𝒞 k N' a
  sum {k : ℕ} {N N' : GrMod 𝒜 (ModuleCat.{0} R)} {a : G} : 𝒞 k N a → 𝒞 k N' a → 𝒞 k (N ⊞ N') a
  copies {k : ℕ} {N : GrMod 𝒜 (ModuleCat.{0} R)} {a g : G} (n : ℕ) : 𝒞 k N (a + g) → 𝒞 (k + 1) ((copies 𝔸 R M n g).obj N) a

theorem isExt_smooth (t : IsExt X Y Z) (F : List (Factor M)) : IsExt (smooth F X) (smooth F Y) (smooth F Z) := by
  obtain ⟨_, _, t⟩ := t
  obtain ⟨T, s, ⟨e⟩⟩ := exists_splits (FinPart.isTri_iff.1 t)
  have m {X : 𝔸.Mod R} {K} (e : X.obj ≅ (𝔸.Q R).obj K) : (ons F X).obj ≅ (𝔸.Q R).obj ((ops 𝔸 R F).F.obj K) := List.rec e (fun f _ => f.iso) F
  exact (FinPart.isExt_iff.2 (((ops 𝔸 R F).splits s).isTri.isExt.of_iso (m (ShortComplex.π₁.mapIso e)).symm (m (ShortComplex.π₂.mapIso e)).symm
    (m (ShortComplex.π₃.mapIso e)).symm)).shift _

namespace AreLayers
variable (h : AreLayers 𝔸 M 𝒞)
include h

theorem iff {k N N'} (f : N ⟶ N') (z : off ℓ (f.app a).hom = 0) : 𝒞 k N a ↔ 𝒞 k N' a := ⟨h.quot f (add_eq_zero.1 z).2, h.sub f (add_eq_zero.1 z).1⟩

theorem mono {k N N'} (f : N ⟶ N') [Mono f] : 𝒞 k N' a → 𝒞 k N a := h.sub f (QuaternionForms.Gauge.eq_zero _ (ModuleCat.ker_eq_bot_of_mono ((GrMod.eval _ _ a).map f)).le)

theorem terms {K : GradedComplex 𝒜 R} {F : List (Factor M)} (c : ∀ l : List _, l.Sublist F → ∀ j, 𝒞 0 (K.X j) (a + (l.map (·.g)).sum)) (j) : 𝒞 F.length (((ops 𝔸 R F).F.obj K).X j) a := by
  induction F generalizing a j with
  | nil => simpa using! c [] .slnil j
  | cons f F ih =>
    exact h.mono (HomologicalComplex.homotopyCofiber.XIsoBiprod (((f.nat 𝔸 R).mapHomologicalComplex _).app ((ops 𝔸 R F).F.obj K)) j _ rfl).hom
      (h.sum (h.copies _ (ih (fun l s => by simpa using c l (s.cons _)) _)) (h.copies _ (ih (fun l s => by simpa [add_assoc] using c _ (s.cons_cons _)) _)))

theorem regular (X : 𝔸.Mod R) (F : List (Factor M)) (c : ∀ l : List _, l.Sublist F → irreg X (a + (l.map (·.g)).sum) = 0 ∧ 𝒞 0 (rowsOf X) (a + (l.map (·.g)).sum)) :
    𝒞 F.length (rowsOf (smooth F X)) a := by
  obtain ⟨K, m⟩ := exists_models X
  obtain ⟨⟨u, p⟩, v, q⟩ := And.intro (exists_points (m.rows 0).2.some) (exists_rows (models_iterate_factors m F) (-(2 * (r + 1))))
  refine (h.iff v (q a)).1 ?_; clear v q
  generalize -(2 * (r + 1) : ℤ) = o
  let φ a := (irreg X a).toNNReal
  have flat : Flat φ K := fun j n a => (m.elen_homology_eq_len_rows j a).trans_le (ENNReal.ofReal_le_ofReal (le_sub_iff_add_le.2 (by
    simpa [n] using! sum_le_hasSum {j, 0} (fun _ _ => len_nonneg _) (hasSum_row X a))))
  have le : Flat φ (truncLE K 0) := flat.of fun j => (le_or_gt j 0).imp
    (fun l => have := quasiIsoAt_ιTruncLE K 0 j l; ⟨isoOfQuasiIsoAt (ιTruncLE _ 0) j⟩) fun l => isZero_of_isLE _ 0 j l
  have ge {K : GradedComplex 𝒜 R} (h : Flat φ K) : Flat φ (truncGE K 0) := h.of fun j => (le_or_gt 0 j).imp
    (fun l => have := quasiIsoAt_πTruncGE K 0 j l; ⟨(isoOfQuasiIsoAt (πTruncGE K 0) j).symm⟩) fun l => isZero_of_isGE _ 0 j l
  have _l (K : GradedComplex 𝒜 R) := quasiIsoAt_ιTruncLE K 0 0 le_rfl
  have _g (K : GradedComplex 𝒜 R) := quasiIsoAt_πTruncGE K 0 0 le_rfl
  have near {K L : GradedComplex 𝒜 R} {f : K ⟶ L} (s : CohomologyBoundedBy (φ + φ) (mappingCone f)) : 𝒞 F.length (((ops 𝔸 R F).F.obj K).homology o) a ↔ 𝒞 F.length (((ops 𝔸 R F).F.obj L).homology o) a := by
    obtain ⟨ψ, small, _, s⟩ := exists_slim_mappingCone_ops (K := fun _ : Unit => K) (L := fun _ => L) (u := fun _ => f) 𝔸 F fun _ => s
    obtain ⟨g, k, -⟩ := exists_near s o
    have z := small a (x := 0) fun l s => by simp [φ, (c l s).1]
    have e (K : GradedComplex 𝒜 R) := h.iff (k := F.length) (homsIso (fun _ : Unit => K) o ()).hom (off_iso ((GrMod.eval _ _ a).map (Iso.hom _)))
    exact (e _).symm.trans ((h.iff (g ()) (by specialize k a; grw [z] at k; simpa using k)).trans (e _))
  rw [← near (le.cohomologyBoundedBy_mappingCone flat (ιTruncLE _ 0)), near (le.cohomologyBoundedBy_mappingCone (ge le) (πTruncGE _ 0))]
  have zero {n} (l : n ≠ 0) : IsZero ((truncGE (truncLE K 0) 0).X n) :=
    have : IsStrictlyLE (truncGE (truncLE K 0) 0) 0 := by unfold CochainComplex.truncGE; infer_instance
    l.lt_or_gt.elim (isZero_of_isStrictlyGE _ 0 n ·) (isZero_of_isStrictlyLE _ 0 n ·)
  refine h.quot (HomologicalComplex.homologyπ ..) (QuaternionForms.Gauge.eq_zero _ (ModuleCat.range_eq_top_of_epi ((GrMod.eval _ _ a).map (HomologicalComplex.homologyπ ..))).ge)
    (h.mono (HomologicalComplex.iCycles ..) (h.terms (fun l s j => ?_) o))
  replace c := (h.iff u (p _)).2 (c l s).2
  obtain rfl | n := eq_or_ne j 0
  · exact h.mono (((truncGE (truncLE K 0) 0).iCyclesIso 0 1 (by simp) ((zero one_ne_zero).eq_of_tgt ..)).symm ≪≫
      HomologicalComplex.isoHomologyπ _ (-1) 0 (by simp) ((zero (by simp)).eq_of_src ..) ≪≫ (isoOfQuasiIsoAt (πTruncGE _ 0) 0).symm ≪≫ isoOfQuasiIsoAt (ιTruncLE K 0) 0).hom c
  · have := (zero n).mono (0 : _ ⟶ K.homology 0); exact h.mono 0 c
end AreLayers

theorem exists_onto (t : IsExt X Y Z) : ∃ f : rowsOf Y ⟶ rowsOf Z, ∀ a, ℓ ⊤ (f.app a).hom.range ≤ .ofReal (irreg X a) := by
  obtain ⟨_, q, t⟩ := t
  refine ⟨(rowModuleFunctor R 𝒜).map (cohMap q), fun a => (gauge_points _).2.trans_le (ENNReal.ofReal_le_ofReal ?_)⟩
  have := sum_le_hasSum {1, 0} (fun _ _ => len_nonneg _) (hasSum_row X a)
  rw [sum_pair one_ne_zero] at this
  rw [len_cokernel, irreg]; linarith [coker_le t a]

end FormsAsCovers.Summit.Robustness.Exact
