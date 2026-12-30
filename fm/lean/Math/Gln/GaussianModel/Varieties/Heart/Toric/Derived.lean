import Gln.GaussianModel.Varieties.Heart.Toric.Free
import Gln.GaussianModel.Cohomology.GenericBundles.Sheaf.FormsAsWords

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Heart.Graded
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large GaussianCohomology
open FormsAsCovers.Hall.Angles.Free (Fr gen timesFr)
variable {R ι κ : Type} [Ring R] [Norm R] [Neumann R] [Algebra Qbar R] {r : ℕ} {a b : ℤ} {L M N : Graded R r} [Fintype ι] [Fintype κ]

variable (R r) in
abbrev large : Graded R r ⥤ (space r).Large R := toGr R r ⋙ (space r).of R

theorem Short.isTri {f : L ⟶ M} {g : M ⟶ N} (h : Short b f g) : IsTri ((large R r).map f) ((large R r).map g) := by
  have null {X : GrMod (spaceDeg r) (ModuleCat.{0} R)} (z : ∀ a ≥ b, IsZero ((GrMod.eval _ _ a).obj X)) : (space r).negligible R X :=
    negligible_of_imageLength fun _ a => ⟨(b - a).toNat, nonpos_iff_eq_zero.1 ((imageLength_le_tgt _).trans (elength_zero (z _ (by simp; omega))).le)⟩
  let S := ShortComplex.mk ((toGr R r).map f) ((toGr R r).map g) (GrMod.hom_ext fun a => ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext (h.zero a v.1 v.2)))
  refine (space r).isTri_of_short (S := S) ⟨null fun a l => ?_, null fun a l => ?_, null fun a l => ?_⟩
  · have : Mono ((GrMod.eval _ _ a).map S.f) := (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun v z => Subtype.ext (h.inj a l v.1 v.2 congr($z.1)))
    exact (isZero_kernel_of_mono _).of_iso (PreservesKernel.iso ..)
  · refine ((S.map (GrMod.eval _ _ a)).exact_iff_isZero_homology.1 ((ShortComplex.moduleCat_exact_iff _).2 fun v z => ?_)).of_iso (S.mapHomologyIso _).symm
    obtain ⟨w, m, e⟩ := h.exact a l ⟨v.2, congr($z.1)⟩
    exact ⟨⟨w, m⟩, Subtype.ext e⟩
  · have : Epi ((GrMod.eval _ _ a).map S.g) := (ModuleCat.epi_iff_surjective _).2 fun v => have ⟨w, m, e⟩ := h.onto a l v.2; ⟨⟨w, m⟩, Subtype.ext e⟩
    exact (isZero_cokernel_of_epi _).of_iso (PreservesCokernel.iso ..)

def proj (M : ι → Graded R r) (i) : pi M ⟶ M i := homMk (.proj i) (· i trivial) fun _ _ => rfl

open Classical in
def single (M : ι → Graded R r) (i) : M i ⟶ pi M := homMk (.single R (fun i => (M i).V) i)
  (fun h j _ => by obtain rfl | n := eq_or_ne j i <;> simp [*]) fun _ _ => funext fun j => by obtain rfl | n := eq_or_ne j i <;> simp [*]

theorem sum_single (M : ι → Graded R r) : ∑ i, proj M i ≫ single M i = 𝟙 _ := hom_ext fun v => by classical simpa [proj, single] using Finset.univ_sum_single v

def mul (f : Toric R r) (h : f ∈ (toric R r).deg (b - a)) : (line R r).twist a ⟶ (line R r).twist b :=
  homMk (.mulRight R f) (fun {c _} k => show _ ∈ (toric R r).deg (c + b) by simpa using (toric R r).mul_mem k h) fun j _ => ((toric R r).central j _).right_comm _

variable (R r) in
def toLine (a b : ℤ) (e : b + a = 0) : (Fr (fun _ : Fin (r + 1) => 1) b).obj (ModuleCat.of R R) ⟶ ((line R r).twist a).gr :=
  FormsAsCovers.Hall.Angles.Free.lift (ModuleCat.ofHom (.toSpanSingleton R _ ⟨1, show _ ∈ (toric R r).deg (b + a) from e ▸ (toric R r).one_mem⟩))

theorem toLine_gen (e : b + a = 0) (c : R) : Subtype.val ((toLine R r a b e).app b (gen _ b (ModuleCat.of R R) c)) = c • 1 := by
  rw [← ModuleCat.comp_apply, toLine, FormsAsCovers.Hall.Angles.Free.gen_lift]; rfl

theorem toLine_act (e : b + a = 0) (c : R) {g} {m : Fin (r + 1) →₀ ℕ} (h : m.degree = g - b) :
    Subtype.val ((toLine R r a b e).app g ((Angles.Sheaf.line R _ b).act b g (MvPolynomial.monomial m 1) (gen _ b (ModuleCat.of R R) c))) = c • mono R m := by
  rw [← ModuleCat.comp_apply, (toLine R r a b e).comm]
  refine (gr_act _ (MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ((weight_one m).trans h)) _).trans ?_
  refine (congrArg _ (toLine_gen e c)).trans ?_
  rw [map_smul, ← line_poly]
  exact congrArg (c • ·) (poly_comm (M := (line R r).twist a) (N := line R r) (f := .id) (fun _ _ => rfl) ..)

instance (e : b + a = 0) : IsIso (toLine R r a b e) := by
  refine isIso_of_tot _ (fun t z => ?_) fun t => ?_
  · obtain ⟨l, rfl⟩ := Angles.Sheaf.bijective_term.2 t
    have : DirectSum.toModule R ℤ _ (fun g => ((freeRankOneAxial R r).deg (g + a)).subtype) ∘ₗ Pairing.Tot.map (toLine R r a b e) ∘ₗ Finsupp.lsum ℕ (Angles.Sheaf.term _ b) =
        (mono R).repr.symm.toLinearMap := Finsupp.lhom_ext fun m c => by
      refine (congrArg (DirectSum.toModule ..) ((congrArg (Pairing.Tot.map (toLine R r a b e)) ((Finsupp.lsum_single ..).trans ((Angles.Sheaf.term_apply m c).trans
        (Pairing.Tot.smul_of _ (MvPolynomial.isWeightedHomogeneous_monomial _ m 1 (weight_one m)) rfl _)))).trans (Pairing.Tot.map_of ..))).trans ?_
      exact (DirectSum.toModule_lof ..).trans ((toLine_act e c (by ring)).trans (by simp))
    rw [(mono R).repr.symm.map_eq_zero_iff.1 ((LinearMap.congr_fun this l).symm.trans ((congrArg (DirectSum.toModule ..) z).trans (map_zero _))), map_zero]
  · change t ∈ (Pairing.Tot.map _).range
    induction t using DirectSum.induction_on with
    | zero => exact zero_mem _
    | add _ _ p q => exact add_mem p q
    | of g v =>
      have : (freeRankOneAxial R r).deg (g + a) ≤ (Submodule.subtype _ ∘ₗ ((toLine R r a b e).app g).hom).range := (line_deg _).trans_le <| Submodule.span_le.2 <| by
        rintro _ ⟨m, h : _ = _, rfl⟩
        exact ⟨_, (toLine_act e 1 (h.trans (by omega))).trans (one_smul ..)⟩
      obtain ⟨w, k⟩ := this v.2
      exact ⟨Pairing.Tot.of _ g w, (Pairing.Tot.map_of ..).trans (congrArg _ (Subtype.ext k))⟩

theorem hl_large_twist_line {g} (l : 0 ≤ a + g + r) (j) : ((large R r).obj ((line R r).twist a)).hl g j = if j = 0 then moduleLength R ((freeRankOneAxial R r).deg (g + a)) else 0 :=
  cohomologyLength_of_good₂ (Saturated.of_iso (FormsAsCovers.Hall.Angles.Free.Cells.good (𝔸 := space r) _ (show -a ≤ g + r by omega))
    (CategoryTheory.Functor.mapIso _ (asIso (toLine R r a (-a) (by simp))))) j

theorem hl_large_free_lt_top {g} (l : 0 ≤ a + g + r) (j) : ((large R r).obj (free R r ι a)).hl g j < ⊤ ∧ (j ≠ 0 → ((large R r).obj (free R r ι a)).hl g j = 0) := by
  have e := hl_large_twist_line (R := R) l j
  have le : ((large R r).obj (free R r ι a)).hl g j ≤ ∑ _ : ι, ((large R r).obj ((line R r).twist a)).hl g j := by
    rw [hl, ← CategoryTheory.Functor.map_id, ← sum_single, Functor.map_sum]
    exact (hrank_sum_le ..).trans (Finset.sum_le_sum fun i _ => by rw [Functor.map_comp]; exact (hrank_comp_le_left ..).trans (hrank_le_tgt ..))
  replace le := le.trans (Finset.sum_le_sum fun _ _ => e.le)
  refine ⟨le.trans_lt (ENNReal.sum_lt_top.2 fun _ _ => ?_), fun n => by simpa [n] using le⟩
  split; exacts [FinDim.ne_top.lt_top, by simp]

theorem Regular.cohomologyLength_eq_zero {M : Graded R r} {b} (h : M.Regular b) {j} (pos : 0 < j) (l : b ≤ a + j) : ((large R r).obj M).hl a j = 0 := by
  obtain big | _ := lt_or_ge (r : ℤ) j
  · exact cohomologyLength_of_obj_eq_zero _ _ (.inr big)
  obtain ⟨n, p, s, k⟩ := h.exists_cover
  have := cohomologyLength_le_add s.isTri.isExt.rot a j
  rwa [cohomologyLength_shift₂, k.cohomologyLength_eq_zero (j := j + 1) (by omega) (by omega), (hl_large_free_lt_top (by omega) j).2 pos.ne', add_zero, nonpos_iff_eq_zero] at this
termination_by (r + 1 - j).toNat

theorem Regular.isFin (h : M.Regular b) : isFin _ ((large R r).obj M) := by
  obtain ⟨n, p, s, k⟩ := h.exists_cover
  have z (n : ℕ) {j} (ne : j ≠ 0) : ((large R r).obj M).hl (n + b) j = 0 := ne.lt_or_gt.elim (fun l => cohomologyLength_of_obj_eq_zero _ _ (.inl l)) fun l => h.cohomologyLength_eq_zero l (by omega)
  refine (RamanujanBound.isFin _).prop_of_iso (((space r).twistAdd R b (-b) 0 (by simp) ≪≫ (space r).twistZero R).app _) (KeepsFin.fin (F := (space r).twist R (-b)) ?_)
  change esize _ < ⊤
  rw [esize_eq 0 fun j l n _ => by simpa using z n (abs_pos.1 l)]
  simp only [cohomologyLength_twist₂, space_h, nsmul_one]
  refine ENNReal.sum_lt_top.2 fun n _ => (tsum_eq_single 0 fun _ => z n).trans_lt ((cohomologyLength_le_add s.isTri.isExt.rot ..).trans_lt ?_)
  rw [cohomologyLength_shift₂, k.cohomologyLength_eq_zero (by simp) (by omega), add_zero]
  exact (hl_large_free_lt_top (by omega) _).1

class Coherent (M : Graded R r) : Prop where
  out : isFin _ ((large R r).obj M)

theorem Regular.coherent (h : M.Regular b) : Coherent M := ⟨h.isFin⟩

variable (M) in
def twistGr (a : ℤ) : M.gr.twist a ≅ (M.twist a).gr := Axes.Hom.isoMk' (fun _ => .refl _) fun _ _ _ h =>
  ModuleCat.hom_ext <| LinearMap.ext fun v => Subtype.ext ((M.gr_act (by simpa) v).trans ((M.twist a).gr_act h v).symm)

variable (M) in
def twistLarge (a : ℤ) : ((space r).twist R a).obj ((large R r).obj M) ≅ (large R r).obj (M.twist a) :=
  ((space r).twistOf R a).app _ ≪≫ ((space r).of R).mapIso (M.twistGr a)

instance : Coherent (line R r) := regular_line.coherent
instance [h : Coherent M] : Coherent (no_index (M.twist a)) := ⟨(isFin _).prop_of_iso (M.twistLarge a) (KeepsFin.fin h.1)⟩
instance : Coherent (free R r ι a) := (regular_free (neg_add_cancel a).ge).coherent

variable [Coherent L] [Coherent M] [Coherent N]

variable (M) in
def obj : (space r).Mod R := ⟨(large R r).obj M, Coherent.out⟩

def arrow : (M ⟶ N) →+ (M.obj ⟶ N.obj) := .mk' (fun f => ObjectProperty.homMk ((large R r).map f)) fun _ _ => ObjectProperty.hom_ext _ (large R r).map_add

@[simp] theorem arrow_id : arrow (𝟙 M) = 𝟙 _ := ObjectProperty.hom_ext _ ((large R r).map_id _)
@[reassoc] theorem arrow_comp (f : L ⟶ M) (g : M ⟶ N) : arrow f ≫ arrow g = arrow (f ≫ g) := ObjectProperty.hom_ext _ ((large R r).map_comp ..).symm

theorem Short.arrow {f : L ⟶ M} {g : M ⟶ N} (h : Short b f g) : IsTri (arrow f) (arrow g) := FinPart.isTri_iff.2 h.isTri

theorem rank_pi (F : FormsAsCovers.Hall.Angles.RankFn ((space r).Mod R)) {M : ι → Graded R r} {N : κ → Graded R r} [∀ i, Coherent (M i)] [∀ i, Coherent (N i)]
    [Coherent (pi M)] [Coherent (pi N)] (f : pi M ⟶ pi N) :    F.r (arrow f) = F.r (biproduct.matrix fun i j => arrow (single M i ≫ f ≫ proj N j)) := by
  refine (F.le_of_eq_comp (biproduct.lift (arrow <| proj M ·)) (biproduct.desc (arrow <| single N ·)) ?_).antisymm
    (F.le_of_eq_comp (biproduct.desc (arrow <| single M ·)) (biproduct.lift (arrow <| proj N ·)) (biproduct.hom_ext _ _ fun _ => biproduct.hom_ext' _ _ (by simp [arrow_comp])))
  conv_rhs => rw [← Category.id_comp f, ← Category.comp_id f, ← sum_single, ← sum_single]
  rw [← Category.assoc, biproduct.lift_matrix, biproduct.lift_desc]
  simp [Preadditive.comp_sum, Preadditive.sum_comp, arrow_comp]

abbrev twistMap (f : M ⟶ N) (a : ℤ) : M.twist a ⟶ N.twist a := homMk (lin (M := M) (N := N) f) (lin_mem f) (lin_axis f)

variable (M) in
abbrev axis (j : Fin (r + 1)) (e : a + 1 = b) : M.twist a ⟶ M.twist b :=
  homMk (M.P.axis j) (fun h => by simpa [← e, add_assoc] using M.P.axis_mem j h) fun i v => congr($(M.P.comm j i) v)

variable (M) in
def twistIso (a : ℤ) : ((Angles.twists (space r) R).obj a).obj M.obj ≅ (M.twist a).obj :=
  ObjectProperty.isoMk _ (M.twistLarge a)

omit [Algebra Qbar R] [Coherent M] [Coherent N] in
theorem twistLarge_comm {u f} (h : u ≫ ((space r).twistOf R b).hom.app N.gr = ((space r).twistOf R a).hom.app M.gr ≫ ((space r).of R).map f) (k)
    (e : f ≫ (N.twistGr b).hom = (M.twistGr a).hom ≫ (toGr R r).map k) : u ≫ (N.twistLarge b).hom = (M.twistLarge a).hom ≫ (large R r).map k := by
  simp only [twistLarge, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Functor.comp_map (toGr R r)]
  rw [← Category.assoc, h, Category.assoc, Category.assoc, ← ((space r).of R).map_comp, ← ((space r).of R).map_comp, e]

@[reassoc] theorem twist_arrow (f : M ⟶ N) : ((Angles.twists (space r) R).obj a).map (arrow f) ≫ (N.twistIso a).hom = (M.twistIso a).hom ≫ arrow (twistMap f a) := by
  have := twistLarge_comm (((space r).twistOf R a).hom.naturality ((toGr R r).map f)) (twistMap f a) (GrMod.hom_ext fun _ => rfl)
  exact ObjectProperty.hom_ext _ this

@[reassoc] theorem twist_times (j) (e : a + 1 = b) :
    (Angles.twists (space r) R).times a b M.obj (.X j) ≫ (M.twistIso b).hom = (M.twistIso a).hom ≫ arrow (M.axis j e) := by
  have := twistLarge_comm (u := ((space r).mul R ((space r).cen j) a b).app _) (f := (twistMultiplication _ _ ((space r).cen j) a b).app M.gr)
    (by with_unfolding_all exact deriveMap_of (space r) (space r) (twistMultiplication _ _ ((space r).cen j) a b) M.gr) (M.axis j e)
  refine ObjectProperty.hom_ext _ (this (GrMod.hom_ext fun g => ?_))
  exact ModuleCat.hom_ext <| LinearMap.ext fun v => Subtype.ext ((M.gr_act (by simpa [← e] using (space r).mem j) v).trans congr($(M.poly_X j) _))

end GaussianVarieties.Heart.Graded
