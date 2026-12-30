import Gln.GaussianModel.Varieties.Rounding.FiniteComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Functor

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Round
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Finset GaussianVarieties.Round.Graded HomologicalComplex

def shape (l : ℕ) : ComplexShape (Fin (l + 2)) := ⟨fun i j => j.1 + 1 = i, by grind, by grind⟩
def negate (l : ℕ) : (shape l).Embedding (.up ℤ) := ⟨fun p => -p.1, fun _ _ => by grind, fun (h : _ = _) => show _ + 1 = _ by omega⟩

variable {r w l N : ℕ} {B : Graded r} {π : CatCenter B.Space} {v : Values} {C : ℝ} {M M' M'' : B.Window w ⥤ v.C} [M.Additive] [M'.Additive] [M''.Additive]

def termIso (v : Values) (p) : (negate l).extendFunctor v.C ⋙ eval _ _ ((negate l).f p) ≅ eval _ _ p :=
  NatIso.ofComponents (·.extendXIso _ rfl) fun f => by simp [extendMap_f f (negate l) rfl]

theorem koszulAt_sheaf {R : Type} [Ring R] (F : B.All ⥤ ModuleCat.{0} R) [F.Additive] (V) (n : ℕ) :
    koszulAt ((sheaf V).map F) (n + #·) = ((koszul _ V fun T => (n + #T : ℚ)).map F).act := funext₂ fun c U => by
  simp only [Mat.act, F.map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
  refine (sum_congr rfl fun j m => ?_).trans sum_comm
  have d : (n + #U - (n + #(U.erase j)) : ℚ) = 1 := by simp [← card_erase_add_one m]
  rw [Fintype.sum_eq_single (U.erase j) fun T h => by simp [h.symm], ite_eq_left rfl, F.map_zsmul, show axis V j _ _ = (sheaf V).act (n + #(U.erase j)) (n + #U) (.single (Pi.single j 1) 1) from
    (dite_eq_left d).trans (Graded.hom_ext (sheaf_single V (by rw [d]; simp)).symm)]
  rfl

theorem KoszulExact.of_iso {R : Type} [Ring R] {X Y : GrMod (roots r) (ModuleCat.{0} R)} {a} (h : KoszulExact X a) (e : Y ≅ X) : KoszulExact Y a := fun c z => by
  have k {X Y : GrMod (roots r) (ModuleCat.{0} R)} (f : X ⟶ Y) (c U) : koszulAt Y a (fun T => f.app _ (c T)) U = f.app _ (koszulAt X a c U) := by
    simp only [koszulAt, map_sum, map_zsmul, ← ModuleCat.comp_apply, f.comm]
  obtain ⟨b, h⟩ := h _ (funext fun U => (k e.hom c U).trans (by simp [z]))
  exact ⟨_, funext fun U => (k e.inv b U).trans (by rw [h, ← ModuleCat.comp_apply, GrMod.hom_inv_app]; rfl)⟩

namespace Graded.Kernel
variable (L : B.Kernel w)

theorem Scalar.pow {L : B.Kernel w} (h : L.Scalar π) (k : ℕ) : L.Scalar (π ^ k) := by
  induction k with
  | zero => exact ⟨fun V => cast_mem (B.x_zero _ ▸ B.x_mem 0 V :), fun p P f e => by rw [show f = 𝟙 P from hom_ext e, (L.X p).map_id]; rfl⟩
  | succ k ih =>
    refine ⟨fun V => cast_mem (B.comp_mem (h.mem V) (ih.mem V)), fun p P f e => ?_⟩
    let a : P ⟶ P := ⟨_, cast_mem (h.mem _)⟩; let b : P ⟶ P := ⟨_, cast_mem (ih.mem _)⟩
    rw [show f = a ≫ b from hom_ext e, Functor.map_comp]
    exact congr($(h.map p P a rfl) ≫ $(ih.map p P b rfl))

theorem scalar_zero : L.Scalar 0 := ⟨fun _ => zero_mem _, fun p P f e => by rw [show f = 0 from hom_ext e, Functor.map_zero]; rfl⟩

variable (l M) in
abbrev short : B.All ⥤ HomologicalComplex v.C (shape l) := asFunctor
  (c := shape l) ⟨fun p => L.X p.1, fun i j => (ChainComplex.of L.X L.d L.d_d).d i.1 j.1, fun _ _ => (ChainComplex.of L.X L.d L.d_d).shape _ _,
    fun _ _ _ _ _ => (ChainComplex.of L.X L.d L.d_d).d_comp_d ..⟩ ⋙ M.mapHomologicalComplex _

instance : (L.short l M).Additive := ⟨HomologicalComplex.hom_ext _ _ fun p => (L.X p ⋙ M).map_add⟩

theorem short_d (P) (p : ℕ) (a b) : ((L.short l M).obj P).d ⟨p + 1, a⟩ ⟨p, b⟩ = M.map ((L.d p).app P) := by simp

variable (l M) in
abbrev complex : B.All ⥤ CochainComplex v.C ℤ := L.short l M ⋙ (negate l).extendFunctor _

abbrev shortMap (f : M ⟶ M') : L.short l M ⟶ L.short l M' := Functor.whiskerLeft _ (f.mapHomologicalComplex _)

theorem ranks_complex (n) : ranks (B.twist w n ⋙ L.complex l M ⋙ homologyFunctor _ _ 0) = coranks ((B.twist w n).whiskerLeft (L.d 0)) (ranks M) := by
  have e : (negate l).extendFunctor v.C ⋙ homologyFunctor _ _ 0 ≅ opcyclesFunctor _ _ 0 :=
    NatIso.ofComponents (G := homologyFunctor _ _ 0) (·.extendHomologyIso (negate l) (j := 0) (j' := 0) rfl) (fun f => extendHomologyIso_hom_naturality f ..) ≪≫
      NatIso.ofComponents (fun K => K.isoHomologyι 0 _ rfl (K.shape _ _ (Nat.succ_ne_zero _))) fun f => homologyι_naturality f 0
  refine (ranks_congr ((B.twist w n ⋙ L.short l M).isoWhiskerLeft e)).trans (coranks_eq ((B.twist w n).whiskerLeft (L.d 0)) M
    (N := (B.twist w n ⋙ L.short l M) ⋙ opcyclesFunctor _ _ 0) ⟨fun P => ((L.short l M).obj _).pOpcycles 0, fun _ _ f => (p_opcyclesMap ((L.short l M).map ((B.twist w n).map f)) 0).symm⟩
    (fun P => ?_) fun P => ?_).symm <;> rw [Functor.whiskerLeft_app, ← L.short_d (l := l) _ 0 (by simp) (by simp)]
  · exact d_pOpcycles ..
  · exact add_eq_of_eq_sub' ((len_congr ((opcyclesIsCokernel ((L.short l M).obj _) 1 0 ((shape l).prev_eq' rfl)).coconePointUniqueUpToIso (cokernelIsCokernel _))).trans (len_cokernel _))

variable {L}

theorem Bounded.isRegular (h : L.Bounded l N C) (s : L.Scalar π) (k : Kills π (ranks M)) : IsRegular π (L.complex l M) := by
  refine ⟨⟨l + 1, fun j k P => isZero_extend_X _ _ _ fun p => show -(p.1 : ℤ) ≠ j by omega⟩, fun V j n => ?_, fun P f e j => ?_⟩ <;> by_cases! m : ∃ p, (negate l).f p = j
  · obtain ⟨p, rfl⟩ := m
    refine .of_iso (X := (sheaf V).map (L.X p ⋙ M ⋙ ObjectProperty.ι _)) (by rw [KoszulExact, koszulAt_sheaf]; exact h.regular v M V n p (by omega)) ?_
    have e := (L.short l M).isoWhiskerLeft (Functor.isoWhiskerRight (termIso v p) (ObjectProperty.ι _))
    exact GrMod.isoMk (fun _ => e.app _) fun _ _ _ => e.hom.naturality _
  · exact fun c _ => ⟨0, funext fun _ => (ModuleCat.subsingleton_of_isZero ((ObjectProperty.ι _).map_isZero (isZero_extend_X ((L.short l M).obj _) _ _ m))).elim ..⟩
  · obtain ⟨p, rfl⟩ := m
    exact (rank_congr ((termIso v p).app _) ((termIso v p).app _) ((termIso v p).hom.naturality ((L.short l M).map f)).symm).trans ((ranks_of M _).symm.trans (k _ _ (s.map p P f e)))
  · exact (congrArg rank ((isZero_extend_X ((L.short l M).obj _) _ _ m).eq_of_src _ 0)).trans RamanujanBound.rank_zero

theorem Bounded.len_zero (h : L.Bounded l N C) {n : ℕ} (k : n ≤ N) : len (((L.complex l M).obj ⟨B.unit, n⟩).homology 0) ≤ C * len M := by
  refine (len_congr (extendHomologyIso _ (negate l) (j := 0) rfl)).trans_le ?_
  grw [len_le_of_mono (homologyι ..), len_le_of_epi (pOpcycles ..), ← size_ranks]; exact h.size v M n k 0 (by simp)

theorem Bounded.len_neg (h : L.Bounded l N C) {n : ℕ} (k : n ≤ N) {j : ℤ} (a : -l ≤ j) (b : j < 0) : len (((L.complex l M).obj ⟨B.unit, n⟩).homology j) ≤ C * B.defect w (ranks M) := by
  obtain ⟨p, rfl⟩ := Int.eq_negSucc_of_lt_zero b
  refine (len_congr (extendHomologyIso _ (negate l) (j := ⟨p + 1, by omega⟩) rfl ≪≫ homologyIsoSc' ((L.short l M).obj _) ⟨p + 1 + 1, by omega⟩ ⟨p + 1, by omega⟩ ⟨p, by omega⟩
    ((shape l).prev_eq' rfl) ((shape l).next_eq' rfl))).trans_le ((len_homology _).trans_le ?_)
  have := h.exact v M n k p (by omega)
  rw [← L.short_d (l := l) _ p (by omega) (by omega), ← L.short_d (l := l) _ (p + 1) (by omega) (by omega)] at this
  rw [sub_right_comm, sub_sub, sub_le_iff_le_add']; exact this

theorem isTri (a : IsRegular π (L.complex l M)) (b : IsRegular π (L.complex l M')) (c : IsRegular π (L.complex l M'')) {f : M ⟶ M'} {g : M' ⟶ M''} {z}
    (h : ∀ P, ((ShortComplex.mk f g z).map ((evaluation _ _).obj P)).ShortExact) (V) :
    IsTri (a.map b (Functor.whiskerRight (L.shortMap f) _) V) (b.map c (Functor.whiskerRight (L.shortMap g) _) V) := by
  let S (P) := ShortComplex.mk ((L.shortMap (l := l) f).app P) ((L.shortMap g).app P) (HomologicalComplex.hom_ext _ _ fun _ => NatTrans.congr_app z _)
  have s (P j) : ((S P).map ((negate l).extendFunctor _ ⋙ eval _ _ j)).ShortExact := by
    by_cases! m : ∃ p, (negate l).f p = j
    · obtain ⟨p, rfl⟩ := m
      exact ShortComplex.shortExact_of_iso ((S P).mapNatIso (termIso v p)).symm (h _)
    · have z (K : HomologicalComplex v.C _) := isZero_extend_X K _ _ m
      exact .mk' (ShortComplex.exact_of_isZero_X₂ _ (z _)) ((z _).mono _) ((z _).epi _)
  exact FinPart.isTri_iff.2 ((toric r).isTri_Q (S := .mk (IsRegular.strictMap (Functor.whiskerRight (L.shortMap f) ((negate l).extendFunctor _)) (sheaf V))
    (IsRegular.strictMap (Functor.whiskerRight (L.shortMap g) _) _)
    (HomologicalComplex.hom_ext _ _ fun j => GrMod.hom_ext fun a => (((S ⟨V, a⟩).map ((negate l).extendFunctor _ ⋙ eval _ _ j)).map (ObjectProperty.ι _)).zero))
    (shortExact_of_degreewise_shortExact _ fun j => (GrMod.shortExact_iff _).2 fun a => (s ⟨V, a⟩ j).map_of_exact (ObjectProperty.ι _)))

end Graded.Kernel
end GaussianVarieties.Round
