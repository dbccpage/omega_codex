import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.RowModule
import Gln.GaussianModel.FormsAsCovers.GenericFibre.TestFunctions.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Transport.Frame
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes GenericFibreTheory.Rational Finset FormsAsCovers.Language FormsAsCovers.Rate.Fast
open RamanujanBound.Descent (coneCongr)
open FormsAsCovers.Shear (tw)
open FormsAsCovers.Language.Thick (coh)
open CochainComplex (mappingCone)
open scoped ENNReal NNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 𝔸' : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {T : Set G} {δ : GrMod 𝒜 (ModuleCat.{0} R) → G → ℝ≥0∞} {φ : G → ℝ≥0} {K L : GradedComplex 𝒜 R}
  {X Y Z : 𝔸.Mod R} {a b g k : G} {x : ℝ}

attribute [local instance] Abelian.hasFiniteBiproducts

structure IsDefect (T : Set G) (δ : GrMod 𝒜 (ModuleCat.{0} R) → G → ℝ≥0∞) : Prop where
  le (M : GrMod 𝒜 (ModuleCat.{0} R)) (a : G) : δ M a ≤ elen (M.obj a)
  pull {M N : GrMod 𝒜 (ModuleCat.{0} R)} (f : M ⟶ N) {a : G} {x : ℝ≥0∞} : (∀ g ∈ T, elen (kernel (f.app (a + g))) ≤ x) → δ M a ≤ δ N a + x
  push {M N : GrMod 𝒜 (ModuleCat.{0} R)} (f : M ⟶ N) (a : G) : δ N a ≤ δ M a + elen (cokernel (f.app a))
  sum (M N : GrMod 𝒜 (ModuleCat.{0} R)) (a : G) : δ (M ⊞ N) a ≤ δ M a + δ N a
  twist (M : GrMod 𝒜 (ModuleCat.{0} R)) (g a : G) : δ (M.twist g) a = δ M (a + g)

def stray (δ : GrMod 𝒜 (ModuleCat.{0} R) → G → ℝ≥0∞) (N : GrMod 𝒜 (Spaces R)) (a : G) : ℝ := (δ ((rowModuleFunctor R 𝒜).obj N) a).toReal

def Tied (φ : G → ℝ≥0) (K L : GradedComplex 𝒜 R) : Prop := ∃ U V : ShortComplex (GradedComplex 𝒜 R), GenericFibreTheory.Rational.Splits U ∧ GenericFibreTheory.Rational.Splits V ∧ U.X₁ = K ∧ V.X₁ = L ∧
  U.X₃ = V.X₃ ∧ CohomologyBoundedBy φ U.X₂ ∧ CohomologyBoundedBy φ V.X₂

theorem Tied.apply (h : Tied φ K L) (V : Ordinary 𝒜) : Tied (spread V φ) ((V.operation 𝔸 R).F.obj K) ((V.operation 𝔸 R).F.obj L) := by
  induction V generalizing K L φ with
  | nil => exact h
  | cons x V ih =>
    obtain ⟨_, _, s, s', rfl, rfl, e, l, l'⟩ := h
    let τ := (onModules 𝒜 R).map x.hom
    exact ih ⟨_, _, s.cone τ, s'.cone τ, rfl, rfl, congrArg (naturalConeFunctor τ).obj e, (l.on _).cone (l.on _) _, (l'.on _).cone (l'.on _) _⟩

namespace IsDefect
variable (d : IsDefect T δ)
include d

section
variable {M N : GrMod 𝒜 (ModuleCat.{0} R)}

theorem sub (f : M ⟶ N) [Mono f] (a) : δ M a ≤ δ N a := (d.pull f (x := 0) fun _ _ =>
  (elength_zero (isZero_kernel_of_mono ((GrMod.eval 𝒜 _ _).map f))).le).trans (add_zero _).le

theorem quot (f : M ⟶ N) [Epi f] (a) : δ N a ≤ δ M a := (d.push f a).trans_eq <|
  (congrArg _ (elength_zero (isZero_cokernel_of_epi ((GrMod.eval 𝒜 _ a).map f)))).trans (add_zero _)

theorem zero (z : IsZero M) (a) : δ M a = 0 := le_zero_iff.1 ((d.le M a).trans (elength_zero ((GrMod.eval 𝒜 _ a).map_isZero z)).le)

open ZeroObject in
theorem exists_sum {ι : Type*} (s : Finset ι) {P : ι → GrMod 𝒜 (ModuleCat.{0} R)} (q : ∀ i, P i ⟶ M) :
    ∃ (Q : _) (f : Q ⟶ M), (∀ a, δ Q a ≤ ∑ i ∈ s, δ (P i) a) ∧ ∀ i ∈ s, ∃ u, u ≫ f = q i := by
  induction s using cons_induction with
  | empty => exact ⟨0, 0, fun a => (d.zero (isZero_zero _) a).le, by simp⟩
  | cons i s _ ih =>
    obtain ⟨Q, f, l, e⟩ := ih
    exact ⟨_, biprod.desc (q i) f, fun a => by grw [d.sum, l, sum_cons], forall_mem_cons _ _ |>.2 ⟨⟨_, biprod.inl_desc ..⟩, fun j m =>
      let ⟨u, e⟩ := e j m; ⟨u ≫ biprod.inr, by simpa⟩⟩⟩

theorem total {ι : Type*} [Fintype ι] {P : ι → GrMod 𝒜 (ModuleCat.{0} R)} {p : ∀ i, M ⟶ P i} {q : ∀ i, P i ⟶ M} (e : ∑ i, p i ≫ q i = 𝟙 M) (a) :
    δ M a ≤ ∑ i, δ (P i) a := by
  obtain ⟨Q, f, l, k⟩ := d.exists_sum univ q
  choose u k using fun i => k i (mem_univ i)
  have : Epi f := epi_of_epi_fac (f := ∑ i, p i ≫ u i) (h := 𝟙 _) (by simpa [Preadditive.sum_comp, k])
  exact (d.quot f a).trans (l a)

theorem generate (𝔸 : Axes 𝒜 r) (e : a + 𝔸.h = b) (c) : δ M b ≤ (r + 1) * δ M a + Sheaf.defect 𝔸 M a b c := by
  obtain rfl := e
  obtain ⟨Q, f, l, k⟩ := d.exists_sum univ fun i => (toTwistF 𝒜 _ (𝔸.cen i) 𝔸.h).app M
  refine (d.twist ..).ge.trans ((d.push f a).trans (add_le_add (by simpa using l a) ?_))
  let p : (Sheaf.KoszulIndex r → M.obj (a + 𝔸.h)) →ₗ[R] ↥(cokernel (f.app a)) := (cokernel.π (f.app a)).hom ∘ₗ LinearMap.proj (φ := fun _ => M.obj (a + 𝔸.h)) univ
  have onto : (cokernel.π (f.app a)).hom.range = (Sheaf.kos 𝔸 M (a + 𝔸.h) c).ker.map p := by
    refine le_antisymm ?_ fun _ ⟨_, _, e⟩ => ⟨_, e⟩
    rintro _ ⟨v : M.obj (a + 𝔸.h), rfl⟩
    refine ⟨Pi.single univ v, funext fun U => ?_, congrArg (cokernel.π (f.app a)) (Pi.single_eq_same (M := fun _ : Sheaf.KoszulIndex r => M.obj (a + 𝔸.h)) univ v)⟩
    rw [Sheaf.kos_apply]
    exact sum_eq_zero fun i _ => by rw [Pi.single_eq_of_ne fun e : U.erase i = univ => notMem_erase i U (e ▸ mem_univ i), map_zero, smul_zero]
  rw [← imageLength_of_epi (cokernel.π (f.app a)), erank, onto, mlen_map_eq_gauge_ker]
  refine (Grand.ParametrisedFamilies.gauge R).anti_right ?_
  rintro _ ⟨v, rfl⟩
  have z i w : cokernel.π (f.app a) (M.act a (a + 𝔸.h) (𝔸.x i) w) = 0 := let ⟨u, e⟩ := k i (mem_univ i)
    congr(cokernel.π (f.app a) (($e).app a w)).symm.trans congr($(cokernel.condition (f.app a)) (u.app a w))
  change (cokernel.π (f.app a)).hom (Sheaf.kos 𝔸 M a (a + 𝔸.h) v univ) = 0
  rw [Sheaf.kos_apply]
  exact (map_sum (cokernel.π (f.app a)).hom ..).trans (sum_eq_zero fun i _ => by rw [map_zsmul, z, smul_zero])

end

theorem terms {ψ : G → ℝ≥0} (h : ∀ n a, δ (K.X n) a ≤ ψ a) (V : Ordinary 𝒜) : ∀ n a, δ (((V.operation 𝔸 R).F.obj K).X n) a ≤ spread V ψ a := by
  induction V generalizing K ψ with
  | nil => exact h
  | cons x V ih =>
    have on A n a : δ (((onComplex K).obj A).X n) a ≤ ∑ i, (ψ (a + (A.X i).g) : ℝ≥0∞) := let ⟨p, q, e⟩ := exists_total K A
      (d.total (p := fun i => (p i).f n) (q := fun i => (q i).f n) (((HomologicalComplex.eval _ _ n).map_sum (fun i => p i ≫ q i) _).symm.trans
        (HomologicalComplex.congr_hom e n)) a).trans (sum_le_sum fun _ _ => (d.twist ..).trans_le (h ..))
    exact ih (K := mappingCone ((onComplex K).map x.hom)) fun n a =>
      (d.sub (HomologicalComplex.homotopyCofiber.XIsoBiprod ((onComplex K).map x.hom) n _ rfl).hom a).trans (by push_cast; grw [d.sum, on, on])

theorem tied (h : Tied φ K L) {x : ℝ≥0} (l : ∀ g ∈ insert 0 T, φ (a + g) ≤ x) (j) : δ (K.homology j) a ≤ δ (L.X j) a + x + x := by
  obtain ⟨U, V, s, s', rfl, rfl, e, u, v⟩ := h
  replace s := shortExact_of_splits s; replace s' := shortExact_of_splits s'
  have rel : (ComplexShape.up ℤ).Rel (j - 1) j := by simp
  refine (d.push (s.δ _ _ rel) a).trans (add_le_add ?_ ((length_cokernel_le_of_exact ((GrMod.exact_iff _).1 (s.homology_exact₁ _ _ rel) a)).trans
    ((u _ a).trans (by simpa using l 0 (.inl rfl)))))
  grw [e, ← d.sub (V.X₁.iCycles j), ← d.quot (V.X₁.homologyπ j)]
  exact d.pull (s'.δ _ _ rel) fun g m => (length_kernel_le_of_exact ((GrMod.exact_iff _).1 (s'.homology_exact₃ _ _ rel) _)).trans ((v _ _).trans (ENNReal.coe_le_coe.2 (l g (.inr m))))

open CochainComplex in
theorem exists_tied (h : Flat φ K) (k : Flat φ L) (c : ∀ a, δ (K.homology 0) a ≤ φ a) (c' : ∀ a, δ (L.homology 0) a ≤ φ a) (f : K ⟶ L) :
    ∃ N, Tied (φ + φ + (φ + φ)) (mappingCone f) N ∧ ∀ n a, δ (N.X n) a ≤ (φ + φ + (φ + φ)) a := by
  have le {K : GradedComplex 𝒜 R} (h : Flat φ K) : Flat φ (truncLE K 0) := h.of fun j => (le_or_gt j 0).imp
    (fun l => have := quasiIsoAt_ιTruncLE K 0 j l; ⟨isoOfQuasiIsoAt (ιTruncLE K 0) j⟩) fun l => isZero_of_isLE _ 0 j l
  have ge {K : GradedComplex 𝒜 R} (h : Flat φ K) : Flat φ (truncGE K 0) := h.of fun j => (le_or_gt 0 j).imp
    (fun l => have := quasiIsoAt_πTruncGE K 0 j l; ⟨(isoOfQuasiIsoAt (πTruncGE K 0) j).symm⟩) fun l => isZero_of_isGE _ 0 j l
  have (K : GradedComplex 𝒜 R) := quasiIsoAt_ιTruncLE K 0 0 le_rfl
  have (K : GradedComplex 𝒜 R) := quasiIsoAt_πTruncGE K 0 0 le_rfl
  have term {K : GradedComplex 𝒜 R} (c : ∀ a, δ (K.homology 0) a ≤ φ a) (n a) : δ ((truncGE (truncLE K 0) 0).X n) a ≤ φ a := by
    have s : IsStrictlyLE (truncGE (truncLE K 0) 0) 0 := by unfold CochainComplex.truncGE; infer_instance
    obtain l | rfl | l := lt_trichotomy n 0
    · exact (d.zero (isZero_of_isStrictlyGE _ 0 n l) a).trans_le bot_le
    · exact (d.sub (((truncGE (truncLE K 0) 0).iCyclesIso 0 1 (by simp) ((isZero_of_isStrictlyLE _ 0 1 one_pos).eq_of_tgt ..)).symm ≪≫
        HomologicalComplex.isoHomologyπ _ (-1) 0 (by simp) ((isZero_of_isStrictlyGE _ 0 (-1) (by simp)).eq_of_src ..) ≪≫
        (isoOfQuasiIsoAt (πTruncGE _ 0) 0).symm ≪≫ isoOfQuasiIsoAt (ιTruncLE K 0) 0).hom a).trans (c a)
    · exact (d.zero (isZero_of_isStrictlyLE _ 0 n l) a).trans_le bot_le
  obtain ⟨u, p⟩ := exists_cohomologyBoundedBy_mappingCone (ιTruncLE_naturality f 0) ((le h).cohomologyBoundedBy_mappingCone h _) ((le k).cohomologyBoundedBy_mappingCone k _)
  obtain ⟨v, q⟩ := exists_cohomologyBoundedBy_mappingCone (πTruncGE_naturality (truncLEMap f 0) 0).symm ((le h).cohomologyBoundedBy_mappingCone (ge (le h)) _) ((le k).cohomologyBoundedBy_mappingCone (ge (le k)) _)
  exact ⟨_, ⟨_, _, splits_cone u, splits_cone v, rfl, rfl, rfl, p, q⟩, fun n a =>
    (d.sub (HomologicalComplex.homotopyCofiber.XIsoBiprod (truncGEMap (truncLEMap f 0) 0) n _ rfl).hom a).trans
      ((d.sum ..).trans ((add_le_add (term c _ a) (term c' _ a)).trans (by simp)))⟩

variable {M N : GrMod 𝒜 (Spaces R)}

theorem ofReal (N a) : δ ((rowModuleFunctor R 𝒜).obj N) a = .ofReal (stray δ N a) :=
  (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ((length_gradedPoints_obj N a).trans_ne (by simp)) (d.le ..))).symm

theorem stray_le (N a) : stray δ N a ≤ len (N.obj a) := ENNReal.toReal_le_of_le_ofReal (len_nonneg _) ((d.le ..).trans (length_gradedPoints_obj N a).le)

theorem of_le (p : 0 ≤ x) (l : δ ((rowModuleFunctor R 𝒜).obj M) a ≤ δ ((rowModuleFunctor R 𝒜).obj N) b + .ofReal x) : stray δ M a ≤ stray δ N b + x :=
  ENNReal.toReal_le_of_le_ofReal (add_nonneg ENNReal.toReal_nonneg p) (by rwa [ENNReal.ofReal_add (p := stray δ N b) ENNReal.toReal_nonneg p, ← d.ofReal])

theorem stray_iso (e : M ≅ N) (a) : stray δ M a = stray δ N a :=
  congrArg _ ((d.sub ((rowModuleFunctor R 𝒜).mapIso e).hom a).antisymm (d.sub ((rowModuleFunctor R 𝒜).mapIso e).inv a))

theorem stray_sum (F : 𝔸.Mod R ⥤ GrMod 𝒜 (Spaces R)) [F.Additive] (X Y a) : stray δ (F.obj (X ⊞ Y)) a ≤ stray δ (F.obj X) a + stray δ (F.obj Y) a :=
  have := preservesBinaryBiproducts_of_preservesBiproducts (F ⋙ rowModuleFunctor R 𝒜)
  d.of_le ENNReal.toReal_nonneg ((d.sub ((F ⋙ rowModuleFunctor R 𝒜).mapBiprod X Y).hom a).trans ((d.sum ..).trans_eq (congrArg _ (d.ofReal ..))))

theorem stray_tw (j g a) : stray δ (coh j ((tw 𝔸 R g).obj X)) a = stray δ (coh j X) (a + g) :=
  (d.stray_iso (rows_tw j g X).some a).trans (congrArg _ (d.twist ((rowModuleFunctor R 𝒜).obj (coh j X)) g a))

variable (F : 𝔸.Mod R ⥤ GrMod 𝒜 (Spaces R)) [F.IsHomological]

theorem stray_left (a) : IsExt X Y Z → stray δ (F.obj Y) a ≤ stray δ (F.obj X) a + len ((F.obj Z).obj a) := fun ⟨f, _, _, t⟩ => by
  refine d.of_le (len_nonneg _) ((d.push ((rowModuleFunctor R 𝒜).map (F.map f)) a).trans (add_le_add le_rfl ?_))
  have e := length_cokernel_add_erank ((points R).map ((F.map f).app a).hom)
  rw [length_points_obj, erank_points] at e
  refine ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (e.trans_le ((ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le))
  exact ((len_exact (F.map_distinguished_exact _ t) a).trans (add_comm ..)).trans_le (add_le_add (rank_le_tgt _) le_rfl)

theorem stray_right (p : 0 ≤ x) (l : ∀ g ∈ T, len ((F.obj X).obj (a + g)) ≤ x) : IsExt X Y Z → stray δ (F.obj Y) a ≤ stray δ (F.obj Z) a + x :=
  fun ⟨_, f, _, t⟩ => d.of_le p <| d.pull ((rowModuleFunctor R 𝒜).map (F.map f)) fun g m => by
    have e := elen_kernel_add_erank ((points R).map ((F.map f).app (a + g)).hom)
    rw [length_points_obj, erank_points] at e
    refine ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (e.trans_le ((ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le))
    exact (len_exact (F.map_distinguished_exact _ t) _).trans_le (add_le_add ((rank_le_src _).trans (l g m)) le_rfl)

theorem models (m : Models 𝔸 K X) (j a) : δ (K.homology j) a = .ofReal (stray δ (coh j X) a) := by
  obtain ⟨fin, ⟨e⟩⟩ := m.rows j
  rw [show stray δ (coh j X) a = _ from d.stray_iso e a, ← d.ofReal]
  let u : K.homology j ⟶ (rowModuleFunctor R 𝒜).obj (toSpaces.obj ⟨_, fin⟩) := ⟨fun _ => (toPoints R).app _, fun _ _ _ => (toPoints R).naturality _⟩
  have i b : IsIso ((toQuot R).map (u.app b)) := inferInstanceAs (IsIso ((toQuot R).map ((toPoints R).app _)))
  exact ((d.pull u (x := 0) fun _ _ => le_of_eq ((Serre.isZero_q (BigLength.null R)).1 ((isZero_kernel_of_mono _).of_iso (PreservesKernel.iso (toQuot R) _)))).trans
    (add_zero _).le).antisymm ((d.push u a).trans_eq ((congrArg _ ((Serre.isZero_q (BigLength.null R)).1
      ((isZero_cokernel_of_epi _).of_iso (PreservesCokernel.iso (toQuot R) (u.app a))))).trans (add_zero _)))

theorem cone (h : ∀ W ∈ [X, Y], ∀ a, (∀ j ≠ 0, len ((coh j W).obj a) ≤ φ a) ∧ stray δ (coh 0 W) a ≤ φ a) (t : IsExt X Y Z) (V : Ordinary 𝒜) {x : ℝ≥0}
    (l : ∀ g ∈ insert 0 T, spread V (φ + φ + (φ + φ)) (a + g) ≤ x) (j) : stray δ (coh j (V.apply Z)) a ≤ 3 * x := by
  obtain ⟨u, _, t⟩ := t
  replace t := FinPart.isTri_iff.1 t
  obtain ⟨U, -, ⟨e⟩⟩ := exists_splits t
  let i := ShortComplex.π₁.mapIso e ≪≫ asIso ((𝔸.Q R).map ((𝔸.toCech R).app U.X₁))
  let b := ShortComplex.π₂.mapIso e ≪≫ asIso ((𝔸.Q R).map ((𝔸.toCech R).app U.X₂))
  have sq : u.hom ≫ b.hom = i.hom ≫ (𝔸.Q R).map ((𝔸.cech R).map U.f) := (e.hom.comm₁₂_assoc _).symm.trans <| by
    simp only [i, Iso.trans_hom, Category.assoc]; exact _ ≫= (Functor.whiskerRight (𝔸.toCech R) (𝔸.Q R)).naturality U.f
  have of {W K} (w : W ∈ [X, Y]) (m : Models 𝔸 K W) : Flat φ K ∧ ∀ a, δ (K.homology 0) a ≤ φ a :=
    ⟨fun j n a => (m.elen_homology_eq_len_rows j a).trans_le (ENNReal.ofReal_le_coe.2 ((h W w a).1 j n)), fun a => (d.models m 0 a).trans_le (ENNReal.ofReal_le_coe.2 (h W w a).2)⟩
  have p := of (W := X) (by simp) ⟨⟨i⟩, 𝔸.saturated_cech _⟩; have q := of (W := Y) (by simp) ⟨⟨b⟩, 𝔸.saturated_cech _⟩
  obtain ⟨N, tied, terms⟩ := d.exists_tied p.1 q.1 p.2 q.2 ((𝔸.cech R).map U.f)
  have := d.tied (tied.apply (𝔸 := 𝔸) V) l j
  grw [d.terms terms V, show spread V _ a ≤ x by simpa using l 0 (.inl rfl), d.models (X := V.apply Z)
    ⟨apply_model V (t.coneIso.symm ≪≫ (coneCongr i b sq).symm ≪≫ (𝔸.isTri_cone _).coneIso), saturated_apply V fun a =>
      saturated_mapping _ (𝔸.saturated_cech _ a) (𝔸.saturated_cech _ a)⟩] at this
  exact (ENNReal.ofReal_le_coe (b := x + x + x).1 this).trans_eq (by push_cast; ring)

end IsDefect

def Tail (b : ℕ) (X : 𝔸.Mod R) (a : G) (x : ℝ) : Prop := ∀ J : Finset ℤ, (∀ j ∈ J, b < |j|) → ∑ j ∈ J, len ((coh j X).obj a) ≤ x

theorem Tail.apply {b} (h : ∀ a, Tail b X a (φ a)) (V : Ordinary 𝒜) (a) : Tail (b + V.length) (V.apply X) a (spread V φ a) := by
  induction V generalizing X φ b with
  | nil => exact h a
  | cons x V ih =>
    rw [List.length_cons, ← add_assoc, add_right_comm]
    have on A a : Tail b (((onMod 𝔸 R).obj A).obj X) a (∑ i, φ (a + (A.X i).g)) := fun J l => by
      have e j : len ((coh j (((onMod 𝔸 R).obj A).obj X)).obj a) = ∑ i, len ((coh j X).obj (a + (A.X i).g)) :=
        (len_congr (matSum (onMod 𝔸 R ⋙ (evaluation _ _).obj X ⋙ Ordinary.spaces 𝔸 R [] j ⋙ GrMod.eval 𝒜 _ a) A)).trans <| (len_biproduct _).trans <| sum_congr rfl fun i _ =>
          len_congr ((GrMod.eval 𝒜 _ a).mapIso ((Ordinary.spaces 𝔸 R [] j).mapIso ((onModIso 𝔸 R _).app X) ≪≫ (rows_tw j _ X).some))
      simp only [e]; exact sum_comm.trans_le (sum_le_sum fun _ _ => h _ J l)
    refine ih (X := Descent.cone (((onMod 𝔸 R).map x.hom).app X)) fun a J l => ?_
    push_cast
    grw [← on x.left a (J.map (addRightEmbedding 1)) (forall_mem_map.2 fun j m => by have := l j m; simp; grind), ← on x.right a J fun j m => by grind, sum_map, ← sum_add_distrib]
    exact sum_le_sum fun j _ => by
      simp only [Thick.len_coh, Thick.homologyLength_cone_eq_sub_hrank]
      exact (add_le_add (sub_le_self _ ENNReal.toReal_nonneg) (sub_le_self _ ENNReal.toReal_nonneg)).trans_eq (add_comm ..)

def irreg (X : 𝔸.Mod R) (a : G) : ℝ := Tests.Mods.row X a - len ((coh 0 X).obj a)

theorem hasSum_irreg (X : 𝔸.Mod R) (a) : HasSum (fun j => if j = 0 then 0 else len ((coh j X).obj a)) (irreg X a) := hasSum_ite_sub_hasSum (hasSum_row X a) 0

theorem tail_iff : Tail 0 X a x ↔ irreg X a ≤ x := ⟨fun h => hasSum_le_of_sum_le (hasSum_irreg X a) fun J => by simpa [sum_ite] using h {j ∈ J | j ≠ 0} (by simp),
  fun h J l => le_of_eq_of_le (sum_congr rfl fun j m => (ite_eq_right (by simpa using l j m)).symm)
    ((sum_le_hasSum J (fun _ _ => ite_nonneg le_rfl (len_nonneg _)) (hasSum_irreg X a)).trans h)⟩

theorem len_le_irreg {j} (n : j ≠ 0) : len ((coh j X).obj a) ≤ irreg X a := by simpa using (tail_iff (X := X) (a := a)).2 le_rfl {j} (by simpa)

theorem irreg_nonneg (X : 𝔸.Mod R) (a) : 0 ≤ irreg X a := (len_nonneg _).trans (len_le_irreg one_ne_zero)

theorem irreg_tw : irreg ((tw 𝔸 R g).obj X) a = irreg X (a + g) := by simp [irreg, Thick.len_coh, Tests.Mods.row_tw (g := g)]

theorem abs_chi_le (X : 𝔸.Mod R) (a) : |X.obj.chi a - len ((coh 0 X).obj a)| ≤ irreg X a := by
  obtain ⟨N, e⟩ := (chi_eq_sum X a).exists
  rw [e, ← sum_erase_add (a := 0) _ _ (by simp), zpow_zero, one_mul, add_sub_cancel_right]
  exact (abs_sum_le_sum_abs ..).trans (le_of_eq_of_le (sum_congr rfl (by simp)) (tail_iff.2 le_rfl _ (by simp +contextual)))

def defectConstantCost (r : ℕ) : ℝ := GenericFibreTheory.Test.loss r * ((2 * r + 7) * (2 * r + 11))

open GenericFibreTheory.Test in
theorem defect_le [s : Same 𝔸 𝔸'] (h : ∀ p : ℤ, |p| ≤ r + 5 → irreg X (p • 𝔸'.h + a) ≤ x) :
    Sheaf.defect 𝔸' (rowsOf X) a (a + 𝔸'.h) (a + 𝔸'.h + 𝔸'.h) ≤ .ofReal (defectConstantCost r * x) := by
  have e := elength_koszul_homology_eq_defect (𝔸 := 𝔸') (g := a) (a := 0) (rowsOf X)
  conv_rhs at e => rw [← deg_succ 𝔸' a (0 + 1), ← deg_succ, show deg 𝔸' a 0 = a by simp [deg]]
  let u : (rowsOf X).map (toQuot R) ⟶ (coh 0 X).map (isFinite R).ι := ⟨fun _ => (pointsIso R).inv.app _, fun _ _ _ => (pointsIso R).inv.naturality _⟩
  rw [← e, ← serreQuotientLength_obj, serreQuotientLength_congr ((koszulMap (toQuot R) _).symm ≪≫ ShortComplex.homologyMapIso (koszulIso u fun _ _ => NatIso.isIso_app_of_isIso ..) ≪≫
    koszulMap (isFinite R).ι _), ← ENNReal.ofReal_toReal (a := serreQuotientLength ((isFinite R).ι.obj _)) (koszul 𝔸' a (coh 0 X) 0).homology.2]
  have x0 := (irreg_nonneg ..).trans (h 0 (by simp; omega))
  refine ENNReal.ofReal_le_ofReal ((koszulHomologyLength_spaces (g := a) (a := 0) s.1 [] 0 X).trans ?_)
  rw [defectConstantCost, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((sum_le_card_nsmul _ _ x fun p m => ?_).trans ?_) (by positivity)
  · simp only [mem_product, mem_erase, mem_Icc] at m
    exact le_of_eq_of_le (by simp [Thick.len_coh, Ordinary.apply]) ((len_le_irreg m.1.1).trans (h p.2 (by grind)))
  · grw [nsmul_eq_mul, card_product, card_erase_le, Nat.cast_mul]; simp only [Int.card_Icc]
    exact mul_le_mul ((Nat.cast_le.2 (show _ ≤ 2 * r + 7 by omega)).trans (by simp)) ((Nat.cast_le.2 (show _ ≤ 2 * r + 11 by omega)).trans (by simp)) (by positivity) (by positivity)
      |> (mul_le_mul_of_nonneg_right · x0)

variable [Module ℝ G] {A : Rich 𝔸}

theorem exists_spread {V : Ordinary 𝒜} (s : V.IsIn {g | Dom A k g}) : ∃ c : ℝ≥0, ∀ (φ : G → ℝ≥0) a x, (∀ g, Dom A (V.length • k) g → φ (a + g) ≤ x) → spread V φ a ≤ c * x := by
  induction V with
  | nil => exact ⟨1, fun φ a x h => by simpa [Rate.Fast.spread] using h 0 (.zero (by simp))⟩
  | cons y V ih =>
    obtain ⟨⟨p, q⟩, s⟩ := List.forall_mem_cons.1 s
    obtain ⟨c, ih⟩ := ih s
    refine ⟨c * (∑ _ : y.left.ι, 1 + ∑ _ : y.right.ι, 1), fun φ a x h => (ih _ a _ fun g d => ?_).trans (mul_assoc ..).ge⟩
    simp only [add_mul, sum_mul, one_mul, add_assoc]
    exact add_le_add (sum_le_sum fun i _ => h _ ((d.add (p i)).congr (succ_nsmul ..).symm rfl)) (sum_le_sum fun i _ => h _ ((d.add (q i)).congr (succ_nsmul ..).symm rfl))

end FormsAsCovers.Summit.Transport.Frame
