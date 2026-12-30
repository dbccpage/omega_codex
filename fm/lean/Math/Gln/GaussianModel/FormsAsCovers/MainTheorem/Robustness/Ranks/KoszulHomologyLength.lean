import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.RowFunctor
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.KoszulProjectiveSpace

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Ranks
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw sec)
open Language.Thick (coh len_coh)
open Transport.Frame (irreg IsSharp)
open Infinity.True.Inverse.Down (kl rl plain)
open Diagonal.PartialClassEmbedding (one total total_ext total_one)
open Transport.Frame (rowModuleFunctor length_gradedPoints_obj erank_points)
open scoped ENNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {𝔸' : Axes 𝒜 r} {M N M' : GrMod 𝒜 (Spaces R)} {a c : G} {n : ℤ} {η : ℝ}

variable (𝔸) in
def koszulHomologyLength₃ (M : GrMod 𝒜 (Spaces R)) (c : G) : ℝ := (∑' j, kl (.ofFn (space r).cen)
  ((HomologicalComplex.single _ _ 0).obj ((Thick.twistRestrictFunctor₂ 𝔸 R c).obj ((Frame.rowModuleFunctor R 𝒜).obj M))) (r + 1) j).toReal

variable (𝔸) in
def onRay (c : G) : GrMod 𝒜 (Spaces R) ⥤ GrMod (spaceDeg r) (ModuleCat.{0} R) := rowModuleFunctor R 𝒜 ⋙ Thick.twistRestrictFunctor₂ 𝔸 R c

instance : (onRay (R := R) 𝔸 c).Additive := inferInstanceAs (rowModuleFunctor R 𝒜 ⋙ Thick.twistRestrictFunctor₂ 𝔸 R c).Additive

theorem length_onRay_koszul (e : n • 𝔸.h + c = a := by module) : elen (((onRay 𝔸 c).obj M).obj n) = .ofReal (len (M.obj a)) := e ▸ length_gradedPoints_obj M _

theorem erank_onRay (f : M ⟶ N) (e : n • 𝔸.h + c = a := by module) : erank (((onRay 𝔸 c).map f).app n) = .ofReal (rank (f.app a)) := e ▸ erank_points (f.app _)

local notation "𝐱" => Infinity.True.Inverse.Down.all (plain r)

attribute [local instance] HasDerivedCategory.standard

variable (𝔸) in
def kos (M : GrMod 𝒜 (Spaces R)) (c : G) : ℤ → ℝ≥0∞ := kl 𝐱 (one.obj ((onRay 𝔸 c).obj M)) (r + 1)

theorem koszulHomologyLength_nonneg₂ : 0 ≤ koszulHomologyLength₃ 𝔸 M c := ENNReal.toReal_nonneg

theorem ofReal_weigh {x : ℕ → ℝ} (p : ∀ k, 0 ≤ x k) : 2 ^ (r + 1) * ∑ k ∈ range (r + 2), ENNReal.ofReal (x k) = .ofReal (2 ^ (r + 1) * ∑ k ∈ range (r + 2), x k) := by
  simp [ENNReal.ofReal_sum_of_nonneg fun k _ => p k]

theorem tot_onRay_le : tot ((onRay 𝔸 c).obj M) (r + 1) ≤ .ofReal (2 ^ (r + 1) * ∑ k ∈ range (r + 2), len (M.obj (c + k • 𝔸.h))) :=
  (total_sum (zero_add _)).trans_eq (.trans (congrArg _ (sum_congr rfl fun _ _ => total_one.trans length_onRay_koszul)) (ofReal_weigh fun _ => len_nonneg _))

theorem tot_onRay : tot ((onRay 𝔸 c).obj M) (r + 1) = .ofReal (koszulHomologyLength₃ 𝔸 M c) := (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top tot_onRay_le)).symm

theorem koszulHomologyLength_le₂ : koszulHomologyLength₃ 𝔸 M c ≤ 2 ^ (r + 1) * ∑ k ∈ range (r + 2), len (M.obj (c + k • 𝔸.h)) :=
  ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) (sum_nonneg fun _ _ => len_nonneg _)) tot_onRay_le

theorem le_add_of_ofReal {x y z : ℝ} (l : ENNReal.ofReal x ≤ .ofReal y + .ofReal z) (p : 0 ≤ y) (q : 0 ≤ z) : x ≤ y + z :=
  (ENNReal.ofReal_le_ofReal_iff (add_nonneg p q)).1 (ENNReal.ofReal_add p q ▸ l)

theorem kos_short {T : ShortComplex (GrMod 𝒜 (Spaces R))} (t : T.ShortExact) (j) : kos 𝔸 T.X₂ c j ≤ kos 𝔸 T.X₁ c j + kos 𝔸 T.X₃ c j ∧
    kos 𝔸 T.X₃ c j ≤ kos 𝔸 T.X₂ c j + kos 𝔸 T.X₁ c (j + 1) ∧ kos 𝔸 T.X₁ c (j + 1) ≤ kos 𝔸 T.X₃ c j + kos 𝔸 T.X₂ c (j + 1) := by
  have := t.mono_f; have := t.epi_g
  let f := (onRay 𝔸 c).map T.f
  have : Mono f := (GrMod.mono_iff _).2 fun n => (ModuleCat.mono_iff_injective _).2 fun _ _ e =>
    have := (isFinite R).ι.map_mono (T.f.app (n • 𝔸.h + c))
    (Frame.small _).symm.injective (this.1 _ _ ((Frame.small _).injective e))
  have s := shortExact_cokernel f
  obtain ⟨g, e⟩ := cokernel.desc' f ((onRay 𝔸 c).map T.g) (by rw [← Functor.map_comp, T.zero, Functor.map_zero])
  have same := kl_congr (l := 𝐱) (a := r + 1) (j := j) g (fun _ => (length_onRay_koszul rfl).trans_ne ENNReal.ofReal_ne_top) fun n => by
    have k : elen (((onRay 𝔸 c).obj T.X₂).obj n) = elen (((onRay 𝔸 c).obj T.X₁).obj n) + elen ((cokernel f).obj n) :=
      serreQuotientLength_add ((s.map_of_exact (GrMod.eval _ _ n)).map_of_exact (toQuot R))
    rw [length_onRay_koszul rfl, length_onRay_koszul rfl, show len (T.X₂.obj _) = _ from SemiLength.len_add _ (t.map_of_exact (GrMod.eval 𝒜 _ (n • 𝔸.h + c))),
      ENNReal.ofReal_add (len_nonneg _) (len_nonneg _)] at k
    rw [← imageLength_epi_comp ((cokernel.π f).app n), ← GrMod.comp_app, e, erank_onRay _ rfl, length_onRay_koszul rfl, rank_of_epi]
    exact ⟨ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top k.ge, le_rfl⟩
  simpa only [kos, same] using Diagonal.PartialClassEmbedding.kl_ext (Diagonal.PartialClassEmbedding.ext_one s) 𝐱 (r + 1) j

theorem tsum_kos : ∑' j, kos 𝔸 M c j = .ofReal (koszulHomologyLength₃ 𝔸 M c) := tot_onRay

theorem koszulHomologyLength_shortExact_le {T : ShortComplex (GrMod 𝒜 (Spaces R))} (t : T.ShortExact) : koszulHomologyLength₃ 𝔸 T.X₂ c ≤ koszulHomologyLength₃ 𝔸 T.X₁ c + koszulHomologyLength₃ 𝔸 T.X₃ c ∧
    koszulHomologyLength₃ 𝔸 T.X₃ c ≤ koszulHomologyLength₃ 𝔸 T.X₂ c + koszulHomologyLength₃ 𝔸 T.X₁ c ∧ koszulHomologyLength₃ 𝔸 T.X₁ c ≤ koszulHomologyLength₃ 𝔸 T.X₃ c + koszulHomologyLength₃ 𝔸 T.X₂ c := by
  have e (M : GrMod 𝒜 (Spaces R)) : ∑' j, kos 𝔸 M c (j + 1) = _ := ((Equiv.addRight 1).tsum_eq (kos 𝔸 M c)).trans tsum_kos
  have k := kos_short (𝔸 := 𝔸) (c := c) t
  refine ⟨?_, ?_, ?_⟩ <;> refine le_add_of_ofReal ?_ koszulHomologyLength_nonneg₂ koszulHomologyLength_nonneg₂
  · simpa only [ENNReal.tsum_add, e, tsum_kos] using ENNReal.tsum_le_tsum fun j => (k j).1
  · simpa only [ENNReal.tsum_add, e, tsum_kos] using ENNReal.tsum_le_tsum fun j => (k j).2.1
  · simpa only [ENNReal.tsum_add, e, tsum_kos] using ENNReal.tsum_le_tsum fun j => (k j).2.2

theorem defect_le_add_of_shortExact₂ {T : ShortComplex (GrMod 𝒜 (Spaces R))} (t : T.ShortExact) : koszulHomologyLength₃ 𝔸 T.X₂ c ≤ koszulHomologyLength₃ 𝔸 T.X₁ c + koszulHomologyLength₃ 𝔸 T.X₃ c := (koszulHomologyLength_shortExact_le t).1

theorem defect_biprod : koszulHomologyLength₃ 𝔸 (M ⊞ N) c = koszulHomologyLength₃ 𝔸 M c + koszulHomologyLength₃ 𝔸 N c := by
  rw [← ENNReal.ofReal_eq_ofReal_iff koszulHomologyLength_nonneg₂ (add_nonneg koszulHomologyLength_nonneg₂ koszulHomologyLength_nonneg₂), ENNReal.ofReal_add koszulHomologyLength_nonneg₂ koszulHomologyLength_nonneg₂, ← tot_onRay, ← tot_onRay, ← tot_onRay]
  exact (tsum_congr fun _ => kl_sum (onRay 𝔸 c ⋙ one) M N).trans ENNReal.tsum_add

theorem abs_koszulHomologyLength_sub_le_sum_isoError (f : M ⟶ N) : |koszulHomologyLength₃ 𝔸 M c - koszulHomologyLength₃ 𝔸 N c| ≤ 2 ^ (r + 1) * ∑ k ∈ range (r + 2), isoError (f.app (c + k • 𝔸.h)) := by
  have k := tot_near (x := fun n => .ofReal (isoError (f.app (c + n • 𝔸.h)))) ((onRay 𝔸 c).map f) (fun _ => (erank_onRay f rfl).trans_ne ENNReal.ofReal_ne_top) (fun n => by
    rw [erank_onRay f (add_comm ..), length_onRay_koszul (add_comm ..), length_onRay_koszul (add_comm ..)]
    exact (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).1 (by
      simp [ENNReal.toReal_add, ENNReal.mul_eq_top, len_nonneg, isoError_nonneg]; simp [isoError_eq])) (zero_add _)
  rw [tot_onRay, tot_onRay, ofReal_weigh fun _ => isoError_nonneg _, sum_congr (g := fun k : ℕ => isoError (f.app (c + k • 𝔸.h))) rfl fun k _ => by rw [zero_add, natCast_zsmul]] at k
  have p : 0 ≤ 2 ^ (r + 1) * ∑ k ∈ range (r + 2), isoError (f.app (c + k • 𝔸.h)) := mul_nonneg (by positivity) (sum_nonneg fun _ _ => isoError_nonneg _)
  exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (le_add_of_ofReal k.1 koszulHomologyLength_nonneg₂ p), sub_le_iff_le_add'.2 (le_add_of_ofReal k.2 koszulHomologyLength_nonneg₂ p)⟩

theorem kos_iso (e : M ≅ N) : kos 𝔸 M c = kos 𝔸 N c := congrFun (Infinity.True.Inverse.Down.kl_iso ((onRay 𝔸 c ⋙ one).mapIso e)) _

theorem koszulHomologyLength_eq_of_iso (e : M ≅ N) : koszulHomologyLength₃ 𝔸 M c = koszulHomologyLength₃ 𝔸 N c := congrArg ENNReal.toReal (tsum_congr (congrFun (kos_iso e)))

theorem koszulHomologyLength_le_of_retract (u : M ⟶ N) (v : N ⟶ M') : koszulHomologyLength₃ 𝔸 M c ≤ koszulHomologyLength₃ 𝔸 N c + 2 ^ (r + 1) * ∑ k ∈ range (r + 2), isoError ((u ≫ v).app (c + k • 𝔸.h)) := by
  have k := (le_abs_self _).trans (abs_koszulHomologyLength_sub_le_sum_isoError (𝔸 := 𝔸) (c := c) (biprod.desc u (kernel.ι v)))
  have l a : isoError ((biprod.desc u (kernel.ι v)).app a) ≤ isoError ((u ≫ v).app a) := by
    have h₁ := rank_frobenius ((biprod.inr : _ ⟶ M ⊞ kernel v).app a) ((biprod.desc u (kernel.ι v)).app a) (v.app a)
    have h₂ := rank_comp_le_right ((biprod.inl : _ ⟶ M ⊞ kernel v).app a) ((biprod.desc u (kernel.ι v) ≫ v).app a)
    have h₃ : len ((M ⊞ kernel v).obj a) = len (M.obj a) + len ((kernel v).obj a) :=
      SemiLength.len_add _ ((ShortComplex.Splitting.ofHasBinaryBiproduct M (kernel v)).map (GrMod.eval 𝒜 _ a)).shortExact
    have h₄ : len (N.obj a) = rank ((kernel.ι v).app a) + rank (v.app a) := len_of_exact ((GrMod.exact_iff _).1 (ShortComplex.exact_kernel v) a)
    simp only [← GrMod.comp_app, biprod.inr_desc, biprod.inr_desc_assoc, biprod.inl_desc_assoc, kernel.condition, GrMod.zero_app, RamanujanBound.rank_zero] at h₁ h₂
    rw [isoError_eq, isoError_eq]; linarith [rank_of_mono ((kernel.ι v).app a), rank_le_tgt (v.app a)]
  grw [defect_biprod, sum_le_sum fun _ _ => l _] at k; linarith [koszulHomologyLength_nonneg₂ (𝔸 := 𝔸) (M := kernel v) (c := c)]

theorem le_step {x y z : ℝ} (l : ENNReal.ofReal x ≤ (r + 1) * .ofReal y + .ofReal z) (p : 0 ≤ y) (q : 0 ≤ z) : x ≤ (r + 1) * y + z :=
  le_add_of_ofReal (by rw [ENNReal.ofReal_mul' p]; exact_mod_cast l) (by positivity) q

theorem rank_app_le_mul_add_koszulHomologyLength (f : M ⟶ N) : rank (f.app (c + (r + 1) • 𝔸.h)) ≤ (r + 1) * rank (f.app (c + r • 𝔸.h)) + koszulHomologyLength₃ 𝔸 M c :=
  le_step (by rw [← erank_onRay (𝔸 := 𝔸) (c := c) (n := r + 1) f, ← erank_onRay (𝔸 := 𝔸) (c := c) (n := r) f, ← tot_onRay]; exact erank_app_succ_le _) (rank_nonneg _) koszulHomologyLength_nonneg₂

theorem rank_earlier (f : N ⟶ M) : rank (f.app c) ≤ (r + 1) * rank (f.app (c + 𝔸.h)) + koszulHomologyLength₃ 𝔸 M c :=
  le_step (by rw [← erank_onRay (𝔸 := 𝔸) (c := c) (n := 0) f, ← erank_onRay (𝔸 := 𝔸) (c := c) (n := 1) f, ← tot_onRay]; exact (erank_earlier _).trans (add_le_add le_rfl (ENNReal.le_tsum _)))
    (rank_nonneg _) koszulHomologyLength_nonneg₂

theorem exists_ray (X : 𝔸.Mod R) (c : G) : ∃ (L : _) (_ : ((Thick.down c).obj X).obj ≅ ((space r).Q R).obj L), (∀ a, (space r).Saturated L a) ∧
    (∀ n j, rl L n j = X.obj.hl (c + n • 𝔸.h) j) ∧ ∀ n : ℤ, kl 𝐱 (one.obj (L.homology 0)) (r + 1 + n) = kos 𝔸 (coh 0 X) (c + n • 𝔸.h) := by
  obtain ⟨K, sat, ⟨i⟩⟩ := X.obj.exists_saturated
  have s n : (space r).Saturated (((Thick.twistRestrictFunctor₂ 𝔸 R c).mapHomologicalComplex _).obj K) n :=
    (𝔸.toSpace.saturated_res_iff (K := (twistComplex 𝒜 R c).obj K)).2 (saturated_twist.2 (sat _))
  have e := (model 𝔸 (space r) (Thick.twistRestrictFunctor₂ 𝔸 R c)).on i
  refine ⟨_, e, s, fun n j => (Infinity.True.Inverse.Down.cohomologyLength_eq_of_saturated (plain r) (s n)).symm.trans ((cohomologyLength_congr₂ e n j).symm.trans ((Thick.hl_down_obj_eq c n j).trans (by rw [add_comm]))), fun n => ?_⟩
  have k : (K.homology 0).map (toQuot R) ≅ (coh 0 X).map (isFinite R).ι := rowsIso sat 0 ≪≫ (Rate.Roof.Rows 𝔸 R 0).mapIso i.symm
  have iso a : IsIso (k.hom.app a) := (GrMod.eval 𝒜 _ a).map_isIso k.hom
  have move (M : GrMod 𝒜 (ModuleCat.{0} R)) : ((Thick.twistRestrictFunctor₂ 𝔸 R c).obj M).twist n ≅ (Thick.twistRestrictFunctor₂ 𝔸 R (c + n • 𝔸.h)).obj M :=
    have e (a : ℤ) : (a + n) • 𝔸.h + c = a • 𝔸.h + (c + n • 𝔸.h) := by module
    Hom.isoMk' (fun a => castIso M (e a)) fun a b _ m =>
      ((M.twist c).restrict_act _ _ 𝔸.toSpace.mem (a := a + n) (b := b + n) (by rwa [add_sub_add_right_eq_sub]) =≫ _).trans <|
        (Hom.cast_comm M (e a) (e b) rfl rfl rfl).trans (_ ≫= (M.twist (c + n • 𝔸.h)).restrict_act _ _ 𝔸.toSpace.mem m).symm
  refine funext fun j => .trans (kl_twist.symm.trans (congrFun₂ (Infinity.True.Inverse.Down.kl_iso
    ((HomologicalComplex.singleMapHomologicalComplex (GrMod.twistF _ _ n) _ 0).app _ ≪≫
      one.mapIso ((GrMod.twistF _ _ n).mapIso ((K.sc 0).mapHomologyIso (Thick.twistRestrictFunctor₂ 𝔸 R c)) ≪≫ move _))) _ j))
    (kl_congr ((Thick.twistRestrictFunctor₂ 𝔸 R _).map (Frame.liftToModuleHom k.hom)) (fun _ => (length_gradedPoints_obj ..).trans_ne ENNReal.ofReal_ne_top) fun b => ⟨?_, ?_⟩)
  · exact ((serreQuotientLength_congr (asIso (k.hom.app (b • 𝔸.h + (c + n • 𝔸.h))))).trans ((length_gradedPoints_obj (coh 0 X) _).trans (Rate.Roof.ofReal_len _)).symm).le
  · exact (Frame.length_cokernel_add_erank ((Frame.liftToModuleHom k.hom).app (b • 𝔸.h + (c + n • 𝔸.h)))).ge.trans (by rw [Frame.null_liftToModuleHom, zero_add]; rfl)

theorem exists_ray' [Same 𝔸' 𝔸] (X : 𝔸'.Mod R) (c : G) : ∃ L, (∀ a, (space r).Saturated (R := R) L a) ∧ (∀ (n : ℕ) j, rl L n j = X.obj.hl (c + n • 𝔸.h) j) ∧
    kl 𝐱 (one.obj (L.homology 0)) (r + 1) = kos 𝔸 (coh 0 X) c := by
  obtain ⟨L, -, s, rows, k⟩ := exists_ray ((switch 𝔸).obj X) c
  exact ⟨L, s, by simp [rows], by simpa [kos_iso (coh_switch 𝔸 0 X).some] using k 0⟩

theorem defect_coh_le_sum_irreg [Same 𝔸' 𝔸] (X : 𝔸'.Mod R) : koszulHomologyLength₃ 𝔸 (coh 0 X) c ≤ 2 ^ (r + 1) * ∑ k ∈ range (r + 2), irreg X (c + k • 𝔸.h) := by
  obtain ⟨L, s, rows, k⟩ := exists_ray' (𝔸 := 𝔸) X c
  replace k : tot _ _ = _ := (tsum_congr (congrFun k)).trans tsum_kos
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (sum_nonneg fun _ _ => Frame.irreg_nonneg ..)), ← k, ← ofReal_weigh fun _ => Frame.irreg_nonneg ..]
  simpa only [zero_add, rows, irreg_eq, ENNReal.ofReal_add side_nonneg side_nonneg, ofReal_side] using tot_homology s (zero_add _)

theorem socle_coh [Same 𝔸' 𝔸] {X : 𝔸'.Mod R} (neg : ∀ k < r + 2, ∀ j < 0, X.obj.hl (c + k • 𝔸.h) j = 0) : kos 𝔸 (coh 0 X) c (-(r + 1)) = 0 := by
  obtain ⟨L, s, rows, k⟩ := exists_ray' (𝔸 := 𝔸) X c
  exact k ▸ socle_homology s (by simpa only [rows])

theorem coker_earlier [Same 𝔸' 𝔸] {X : 𝔸'.Mod R} (neg : ∀ k < r + 2, ∀ j < 0, X.obj.hl (c + k • 𝔸.h) j = 0) (i : M ⟶ coh 0 X) [Mono i] (f : N ⟶ cokernel i) :
    rank (f.app c) ≤ (r + 1) * rank (f.app (c + 𝔸.h)) + koszulHomologyLength₃ 𝔸 M c := by
  refine le_step ?_ (rank_nonneg _) koszulHomologyLength_nonneg₂
  rw [← erank_onRay (𝔸 := 𝔸) (c := c) (a := c) (n := 0) f, ← erank_onRay (𝔸 := 𝔸) (c := c) (a := c + 𝔸.h) (n := 1) f, ← tsum_kos]
  refine (erank_earlier _).trans (add_le_add le_rfl ((kos_short (shortExact_cokernel i) _).2.1.trans ?_))
  dsimp only; rw [socle_coh neg, zero_add]; exact ENNReal.le_tsum _

theorem irreg_le_defect_coh_add [Same 𝔸' 𝔸] {X : 𝔸'.Mod R} (neg : ∀ k < r + 2, ∀ j < 0, X.obj.hl (c + k • 𝔸.h) j = 0) (l : ∀ k ∈ Icc 1 (r + 1), irreg X (c + k • 𝔸.h) ≤ η) :
    irreg X c ≤ koszulHomologyLength₃ 𝔸 (coh 0 X) c + 2 ^ (r + 1) * η := by
  obtain ⟨L, s, rows, k⟩ := exists_ray' (𝔸 := 𝔸) X c
  replace k : tot _ _ = _ := (tsum_congr (congrFun k)).trans tsum_kos
  have p := (Frame.irreg_nonneg ..).trans (l 1 (by simp))
  have := pos_le_tot (c := .ofReal η) s (by simpa only [rows]) fun k m => by simp only [rows]; grw [← ofReal_side, pos_le_irreg, l k m]
  rw [irreg_eq, side_eq_zero (by simpa using neg 0), zero_add]
  exact le_add_of_ofReal (by simpa [ofReal_side, k, show ∀ j, rl L 0 j = _ from rows 0] using this) koszulHomologyLength_nonneg₂ (by positivity)

end FormsAsCovers.Summit.Robustness.Ranks
