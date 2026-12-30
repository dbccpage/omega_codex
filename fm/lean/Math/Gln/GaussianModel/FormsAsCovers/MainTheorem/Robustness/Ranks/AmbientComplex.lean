import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.SubmoduleHull
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.NegativeRowTruncation

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Ranks
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw sec)
open Language.Thick (coh len_coh)
open Transport.Frame (irreg IsSharp)
open RamanujanBound.Descent (cone toCone tri_cone)
open Rate.Roof (Rows Row toRows isIso_toRows serreQuotientRank free exists_desc good_free)
open HomologicalComplex
open scoped ENNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R]

local notation "𝒬" => Serre.Quot (BigLength.null R)

theorem exists_image {P : GrMod 𝒜 𝒬} {M N : GrMod 𝒜 (Spaces R)} (f : P ⟶ M.map (isFinite R).ι) (g : P ⟶ N.map (isFinite R).ι) : ∃ (Z : _) (u : Z ⟶ M) (v : Z ⟶ N), ∀ c,
    (Epi (f.app c) → Epi (u.app c)) ∧ ((∀ {V} (w : V ⟶ P.obj c), w ≫ f.app c = 0 → w ≫ g.app c = 0) → Mono (u.app c)) ∧
      ((∀ {V} (w : V ⟶ P.obj c), w ≫ g.app c = 0 → w ≫ f.app c = 0) → Mono (v.app c)) := by
  let k := biprod.lift f g
  have fin c : isFinite R ((image k).obj c) := (isFinite R).prop_of_mono ((image.ι k).app c)
    ((isFinite R).prop_X₂_of_shortExact ((ShortComplex.Splitting.ofHasBinaryBiproduct (M.map (isFinite R).ι) (N.map (isFinite R).ι)).map (GrMod.eval 𝒜 _ c)).shortExact
      (M.obj c).2 (N.obj c).2)
  let Z : GrMod 𝒜 (Spaces R) := (restrictMod (isFinite R) ((Functor.const (Discrete Unit)).obj (image k)) fun _ => fin).obj ⟨()⟩
  let lift {M : GrMod 𝒜 (Spaces R)} (u : image k ⟶ M.map (isFinite R).ι) : Z ⟶ M := ⟨fun c => ObjectProperty.homMk (u.app c), fun _ _ _ => ObjectProperty.hom_ext _ (u.comm ..)⟩
  have mono {M : GrMod 𝒜 (Spaces R)} (p : _ ⟶ M.map (isFinite R).ι) c (z : ∀ {V} (w : V ⟶ P.obj c), w ≫ (k ≫ p).app c = 0 → w ≫ f.app c = 0 ∧ w ≫ g.app c = 0) :
      Mono ((lift (image.ι k ≫ p)).app c) := (isFinite R).ι.mono_of_mono_map <| Preadditive.mono_of_cancel_zero ((image.ι k ≫ p).app c) fun w e => by
    obtain ⟨_, ε, _, x, d⟩ := surjective_up_to_refinements_of_epi ((factorThruImage k).app c) w
    replace d : ε ≫ w ≫ (image.ι k).app c = x ≫ k.app c := by rw [reassoc_of% d, ← GrMod.comp_app, image.fac]
    obtain ⟨a, b⟩ := z x (by rw [GrMod.comp_app, ← reassoc_of% d]; exact (ε ≫= e).trans comp_zero)
    exact zero_of_comp_mono _ (zero_of_epi_comp ε (d.trans (by simp [k, biprod.lift_eq, reassoc_of% a, reassoc_of% b])))
  refine ⟨Z, lift (image.ι k ≫ biprod.fst), lift (image.ι k ≫ biprod.snd), fun c => ⟨fun _ => (isFinite R).ι.epi_of_epi_map ?_,
    fun z => mono _ c fun w e => ?_, fun z => mono _ c fun w e => ?_⟩⟩
  · exact epi_of_epi_fac (GrMod.congr_app (show factorThruImage k ≫ image.ι k ≫ biprod.fst = f by simp [k]) c)
  · rw [biprod.lift_fst] at e; exact ⟨e, z w e⟩
  · rw [biprod.lift_snd] at e; exact ⟨z w e, e⟩

theorem saturated_sigma {ι : Type} {K : ι → GradedComplex 𝒜 R} {a} (s : ∀ i, 𝔸.Saturated (K i) a) : 𝔸.Saturated (∐ K) a := fun j =>
  have (i : Discrete ι) : IsIso (((Discrete.functor K).whiskerLeft (𝔸.toH R a j)).app i) := s i.1 j
  have := NatIso.isIso_of_isIso_app ((Discrete.functor K).whiskerLeft (𝔸.toH R a j))
  isIso_app_coconePt_of_preservesColimit (Discrete.functor K) (𝔸.toH R a j) _ (colimit.isColimit _)

theorem exists_large [Algebra ℚ R] [Module ℝ G] {A : Rich 𝔸} {h : G} (ample : IsAmple A h) {b : ℕ} (one : 1 ≤ b) (M : GrMod 𝒜 𝒬) :
    ∃ (X : 𝔸.Large R) (P : _) (p : P ⟶ M) (ξ : P ⟶ (Rows 𝔸 R 0).obj X), Clean A ((r + 2) • b • h) 0 X ∧ (∀ c, b • h - c ∈ A.nef → Epi (p.app c) ∧ ∃ d, p.app c ≫ d = ξ.app c) ∧
      ∀ c, c - (r + 2) • b • h ∈ A.nef → ∀ {V} (w : V ⟶ P.obj c), w ≫ ξ.app c = 0 → w ≫ p.app c = 0 := by
  have good {g} (m : g ∈ A.nef) (n : ℕ) := A.good (add_mem m (nsmul_mem A.mem n))
  have le : (r + 2) • b • h - b • h ∈ A.nef := by simpa using nef_sub (m := 1) (n := r + 2) (nsmul_mem ample.nef b)
  obtain ⟨K, p, sat, onto⟩ : ∃ (K : GradedComplex 𝒜 R) (p : (K.homology 0).map (toQuot R) ⟶ M), (∀ c, c - b • h ∈ A.nef → 𝔸.Saturated K c) ∧ ∀ c, b • h - c ∈ A.nef → Epi (p.app c) := by
    choose f e using fun c : {c // b • h - c ∈ A.nef} => exists_desc (M := M.map (Frame.points R)) (g := c.1) (𝟙 _)
    let u := homologyMap (Sigma.desc fun c => (single _ (.up ℤ) 0).map (f c)) 0 ≫ (singleObjHomologySelfIso ..).hom
    refine ⟨_, (GrMod.mapCoefficientsFunctor 𝒜 (toQuot R)).map u ≫ ⟨fun _ => (Frame.pointsIso R).inv.app _, fun _ _ _ => (Frame.pointsIso R).inv.naturality _⟩,
      fun c m => saturated_sigma fun i => good_free _ (good (nef_trans m i.2)), fun c m => ?_⟩
    have : Epi ((f ⟨c, m⟩).app c) := (ModuleCat.epi_iff_surjective _).2 fun v =>
      ⟨_, (e ⟨c, m⟩ c v ⟨1, by simpa using SetLike.one_mem_graded 𝒜⟩).trans congr($((M.map (Frame.points R)).act_one c) v)⟩
    have : Epi (u.app c) := epi_of_epi_fac (GrMod.congr_app (show ((singleObjHomologySelfIso ..).inv ≫ homologyMap
      (Sigma.ι (fun c : {c // b • h - c ∈ A.nef} => (single _ (.up ℤ) 0).obj (free 𝒜 ((M.map (Frame.points R)).obj c.1) c.1)) ⟨c, m⟩) 0) ≫ u = f ⟨c, m⟩ by
      simp [u, ← homologyMap_comp_assoc]) c)
    exact epi_comp ((toQuot R).map (u.app c)) ((Frame.pointsIso R).inv.app _)
  let θ : (K.homology 0).map (toQuot R) ⟶ (Rows 𝔸 R 0).obj ((𝔸.Q R).obj K) := (toRows 𝔸 R 0).app K
  obtain ⟨P, u, first, last⟩ := exists_cover ((kernel.ι p ≫ θ).app (b • h))
  obtain ⟨X, q, clean, same⟩ := kill_all (Γ := {c | (r + 2) • b • h - c ∈ A.nef}) (Δ := {c | c - (r + 2) • b • h ∈ A.nef}) (fun _ u _ v => good (nef_trans u v)) (cone u)
  refine ⟨X, _, p, θ ≫ (Rows 𝔸 R 0).map (toCone u ≫ q), clean, fun c m => ⟨onto c m, ?_⟩, fun c m V w z => ?_⟩
  · have : Epi ((ShortComplex.mk _ _ (kernel.condition p)).map (GrMod.eval 𝒜 _ c)).g := onto c m
    exact ((ShortComplex.exact_kernel p).map (GrMod.eval 𝒜 _ c)).desc' _ ((Category.assoc ..).symm.trans (Clean.zero_large clean ample one
      ((kernel.ι p ≫ θ) ≫ (Rows 𝔸 R 0).map (toCone u ≫ q)) (nef_sub ample.nef le_rfl)
      (first ((Row 𝔸 R _ 0).map (toCone u ≫ q)) (by rw [← Functor.map_comp, ← hrank_eq_zero, (tri_cone u).zero_assoc]; simp)) m))
  have : IsIso (θ.app c) := isIso_toRows (sat c (nef_trans m le)) 0
  obtain ⟨Y, k, t⟩ := IsTri.cocone q
  have k := desc_zero (tri_cone u) (v := w ≫ θ.app c) (p := inv (θ.app c) ≫ p.app c) ((Category.comp_id _).symm.trans (desc_zero t
    (by rw [Category.assoc, ← Functor.map_comp, Category.assoc]; exact z) ((Category.comp_id _).trans (hrank_eq_zero.1 (by rw [← same c m, t.zero, hrank_zero])))))
    (last (good (nef_trans m le)) _ fun s _ => by
      rw [← Category.assoc, ← (kernel.ι p ≫ θ).comm, GrMod.comp_app, Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc, ← GrMod.comp_app, kernel.condition]; simp)
  rwa [Category.assoc, IsIso.hom_inv_id_assoc] at k

theorem exists_ambient (r p : ℕ) [NeZero r] : ∃ q : ℕ, ∀ (i : Frame.Case r) {h}, IsAmple i.A h → ∀ M, ∃ (X : i.𝔸.Mod i.c.R) (Z : _) (u : Z ⟶ M) (v : Z ⟶ coh 0 X),
    Clean i.A (p • h) 0 X.obj ∧ (∀ c, p • h - c ∈ i.A.nef → IsIso (u.app c)) ∧ ∀ c, c - q • h ∈ i.A.nef → Mono (v.app c) := by
  obtain ⟨a, ha⟩ : ∃ a, a = (r + 2) * (p + 1) := ⟨_, rfl⟩
  have pa : p + 1 ≤ a := ha ▸ Nat.le_mul_of_pos_left _ (by omega)
  have aa : a ≤ (r + 2) * a := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨b, ab, hull⟩ := exists_large_hull r (a := p) (p := (r + 2) * a) (by omega)
  refine ⟨(r + 2) * b, fun i h ample M => ?_⟩
  have nef := ample.nef
  obtain ⟨X, P, π, ξ, clean, early, late⟩ := exists_large (b := b) ample (by omega) (M.map (isFinite _).ι)
  obtain ⟨O, j, o, inj, first, -⟩ := hull i ample ξ clean <| by
    obtain ⟨_, d, e⟩ := early _ (nef_sub nef le_rfl)
    rw [← e, Rate.Roof.serreQuotientRank_epi_comp]; exact ne_top_of_le_ne_top (M.obj (b • h)).2 (Rate.Roof.serreQuotientRank_le_src d)
  obtain ⟨d, t⟩ := (tri_cone j).inv
  have zero {c} (m : a • h - c ∈ i.A.nef) : (Row _ _ c 0).map d = 0 := (mul_smul (r + 2) a h ▸ o).zero_large ample (by omega) ((Rows _ _ 0).map d) (nef_sub nef le_rfl)
    (hrank_eq_zero.1 (by simpa [t.zero] using inj a aa d)) m
  have rest : Clean i.A ((r + 2) • (p + 1) • h) 0 (cone j) := fun c m k l => by
    rw [smul_smul, ← ha] at m
    have x := clean (c := c) (nef_trans (by rw [smul_smul]; exact nef_sub nef (le_trans (by omega) (Nat.le_mul_of_pos_left b (by omega)))) m) k l
    obtain n | rfl := ne_or_eq k (-1)
    · exact zero₃ (tri_cone j).isExt (o (nef_trans (nef_sub nef) m) _ (by omega)) x
    obtain ⟨e, v⟩ := t.inv
    simpa [hrank_eq_zero.2 (zero m), x] using (cohomologyLength_eq_hrank_add v c 0).trans_le (add_le_add (hrank_le_src e ..) le_rfl)
  obtain ⟨Z, u, v, k⟩ := exists_image (N := coh 0 O) (pullback.fst ξ ((Rows _ _ 0).map j) ≫ π) (pullback.snd ξ ((Rows _ _ 0).map j))
  have sq c := (IsPullback.of_hasPullback ξ ((Rows _ _ 0).map j)).map (GrMod.eval _ _ c)
  have comm {c V} (w : V ⟶ _) : (w ≫ (pullback.fst ξ ((Rows _ _ 0).map j)).app c) ≫ ξ.app c = (w ≫ (pullback.snd ξ ((Rows _ _ 0).map j)).app c) ≫ (Row _ _ c 0).map j := by
    rw [Category.assoc, Category.assoc]; exact w ≫= (sq c).w
  refine ⟨O, Z, u, v, o.mono (nef_sub nef), fun c m => ?_, fun c m => (k c).2.2 fun w z =>
    (Category.assoc ..).symm.trans (late c (by rwa [smul_smul]) _ ((comm w).trans ((z =≫ _).trans zero_comp)))⟩
  obtain ⟨_, f, e⟩ := early c (nef_trans (nef_sub nef) m)
  have : Mono ((Row _ _ c 0).map j) := ((Ordinary.operation i.𝔸 i.c.R []).exact_rows 0 t c).mono_g (zero (nef_trans (nef_sub nef) m))
  obtain ⟨l, fac⟩ := @ShortComplex.Exact.lift' _ _ _ _ _ ((Ordinary.operation i.𝔸 i.c.R []).exact_rows 0 (tri_cone j) c) _ (ξ.app c)
    (rest.zero_large ample (by omega) (ξ ≫ (Rows _ _ 0).map (toCone j)) (nef_sub nef) (first _ (tri_cone j).zero) m) this
  have : Epi ((pullback.fst ξ ((Rows _ _ 0).map j)).app c) := epi_of_epi_fac ((sq c).lift_fst (𝟙 _) l ((Category.id_comp _).trans fac.symm))
  have := (k c).1 (epi_comp ((pullback.fst ξ ((Rows _ _ 0).map j)).app c) (π.app c))
  have := (k c).2.1 fun w z => zero_of_comp_mono ((Row _ _ c 0).map j) ((comm w).symm.trans (by
    rw [← e, ← Category.assoc, Category.assoc w]; exact (z =≫ f).trans zero_comp))
  exact isIso_of_mono_of_epi _

end FormsAsCovers.Summit.Robustness.Ranks
