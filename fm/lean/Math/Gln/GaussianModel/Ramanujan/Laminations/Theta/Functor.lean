import Gln.GaussianModel.Ramanujan.Laminations.Theta.Sheaf
import Gln.GaussianModel.Ramanujan.LengthCategory.Ultraproduct

noncomputable section

namespace RamanujanBound.Variety.Frames

open CategoryTheory Limits GrMod Theta Filter Topology

variable {k K : Type} [Field k] [Field K] {X Y : Variety k} {p : ℕ} [Fact p.Prime] {I : Ideal X.A} (F : X.Frames p I) (f : Map Y X) {D : LenCat K}
  {D' : ℕ → LenCat K} (T : ∀ n, LenFunctor K D (D' n) (((p : ℝ) ^ n) ^ X.dim)⁻¹) {M N : Y.Sheaf D}

theorem card_pos (n d : ℕ) : 0 < ((p : ℝ) ^ n) ^ d := by have := (Fact.out : p.Prime).pos; positivity

abbrev term (M : Y.Sheaf D) (g : X.G) (n : ℕ) : Y.Sheaf (D' n) := (F.level n g).sheaf f (M.map (T n).toFunctor)

abbrev termMap (u : M ⟶ N) (g : X.G) (n : ℕ) : F.term f T M g n ⟶ F.term f T N g n := ((F.level n g).system f).map ((mapCoefficientsFunctor _ (T n).toFunctor).map u)

theorem len_term (M : Y.Sheaf D) (g b) : ∀ᶠ n in hyperfilter ℕ, len ((F.term f T M g n).obj b) ≤ Fintype.card F.ι * len (M.obj (b + f.deg F.a)) :=
  ((F.eventually g).filter_mono Nat.hyperfilter_le_atTop).mono fun n h => (System.len_le ..).trans_eq <| by
    rw [RootFrames.system_d, h.1, len_obj (T n).toFunctor]
    have := card_pos (p := p) n X.dim
    simp; field_simp

abbrev family (M : Y.Sheaf D) : Y.Sheaf (BddFamily (hyperfilter ℕ) fun n => D' n) where
  obj b := ⟨fun n => (F.term f T M 0 n).obj b, _, F.len_term f T M 0 b⟩
  act a b := .mk' (fun y => BddFamily.homMk fun n => (F.term f T M 0 n).act a b y) fun _ _ => BddFamily.hom_ext fun _ => map_add ..
  act_of_ne h n := BddFamily.hom_ext fun _ => GrMod.act_of_ne _ h n
  act_one a := BddFamily.hom_ext fun _ => GrMod.act_one _ a
  act_mul c y h e := BddFamily.hom_ext fun _ => GrMod.act_mul _ c y h e

abbrev familyF : Y.Sheaf D ⥤ Y.Sheaf (BddFamily (hyperfilter ℕ) fun n => D' n) where
  obj := F.family f T
  map u := ⟨fun b => BddFamily.homMk fun n => (F.termMap f T u 0 n).app b, fun a b y => BddFamily.hom_ext fun n => (F.termMap f T u 0 n).comm a b y⟩
  map_id M := hom_ext fun b => BddFamily.hom_ext fun n =>
    GrMod.congr_app (show F.termMap f T (𝟙 M) 0 n = 𝟙 _ by rw [termMap, CategoryTheory.Functor.map_id, System.map_id]) b
  map_comp u v := hom_ext fun b => BddFamily.hom_ext fun n =>
    GrMod.congr_app (show F.termMap f T (u ≫ v) 0 n = F.termMap f T u 0 n ≫ F.termMap f T v 0 n by rw [termMap, Functor.map_comp, System.map_comp]) b

instance : (F.familyF f T).Additive where
  map_add {_ _ u v} := hom_ext fun b => BddFamily.hom_ext fun n =>
    GrMod.congr_app (show F.termMap f T (u + v) 0 n = F.termMap f T u 0 n + F.termMap f T v 0 n by rw [termMap, Functor.map_add, System.map_add]) b

instance : PreservesFiniteLimits (F.familyF f T) := by
  refine ((F.familyF f T).preservesFiniteLimits_tfae.out 1 4).1 fun S h => ?_
  have s (n) := h.map_of_exact (mapCoefficientsFunctor Y.deg (T n).toFunctor)
  have i (n) := (mono_iff_mod (FreydMitchellEmbedding _) _).1 (s n).mono_f
  have m (n) := (mono_iff_mod (FreydMitchellEmbedding _) _).2 (((F.level n 0).system f).injective_map (i n))
  refine ⟨(exact_iff _).2 fun b => (BddFamily.exact_iff _).2 fun n => (exact_iff_elements (FreydMitchellEmbedding _) _).2 ?_, (mono_iff _).2 fun b =>
    ⟨fun u v e => BddFamily.hom_ext fun n => ((mono_iff _).1 (m n) b).right_cancellation _ _ congr($(e).hom n)⟩⟩
  exact (exact_modMap ..).1 (((F.level n 0).system f).exact_map (i n) ((exact_iff_mod (FreydMitchellEmbedding _) _).1 (s n).exact)) b

def theta : Y.Sheaf D ⥤ Y.Sheaf (LenCat.ultra (hyperfilter ℕ) D') := F.familyF f T ⋙ mapCoefficientsFunctor Y.deg (NullSerreQuotient.Q _)

instance : (F.theta f T).Additive := by unfold theta; infer_instance

instance : PreservesFiniteLimits (F.theta f T) := comp_preservesFiniteLimits ..

instance : (F.theta f T).Linear K where
  map_smul u c := hom_ext fun b => by
    refine .trans (congrArg (NullSerreQuotient.Q _).map <| BddFamily.hom_ext fun n => ?_) ((NullSerreQuotient.Q _).map_smul c (((F.familyF f T).map u).app b))
    have : (mapCoefficientsFunctor Y.deg (T n).toFunctor).map (c • u) = c • (mapCoefficientsFunctor _ (T n).toFunctor).map u := hom_ext fun a => (T n).toFunctor.map_smul c (u.app a)
    exact GrMod.congr_app (show F.termMap f T (c • u) 0 n = c • F.termMap f T u 0 n by rw [termMap, this, System.map_smul]) b

theorem tendsto_len (M : Y.Sheaf D) (b) : Tendsto (fun n => len ((F.term f T M 0 n).obj b)) (hyperfilter ℕ) (𝓝 (len (((F.theta f T).obj M).obj b))) := by
  convert ((F.family f T M).obj b).tendsto_len using 2
  exact (len_obj (NullSerreQuotient.Q _) _).trans (one_mul _)

theorem tendsto_rank (u : M ⟶ N) (b) :
    Tendsto (fun n => rank ((F.termMap f T u 0 n).app b)) (hyperfilter ℕ) (𝓝 (rank (((F.theta f T).map u).app b))) := by
  have e : rank (((F.theta f T).map u).app b) = _ := rank_map (NullSerreQuotient.Q (BddFamily _ fun n => D' n)) (((F.familyF f T).map u).app b)
  rw [e, one_mul]; exact BddFamily.tendsto_rank (((F.familyF f T).map u).app b)

theorem len_theta (M : Y.Sheaf D) (b) : len (((F.theta f T).obj M).obj b) ≤ Fintype.card F.ι * len (M.obj (b + f.deg F.a)) :=
  le_of_tendsto (F.tendsto_len f T M b) (F.len_term f T M 0 b)

theorem isoError_theta (u : M ⟶ N) (b) : isoError (((F.theta f T).map u).app b) ≤
    Fintype.card F.ι * isoError (u.app (b + f.deg F.a)) + Fintype.card F.ι ^ 2 * isoError (u.app (b + f.deg (F.a + F.a + F.a))) := by
  refine le_of_tendsto' (Ultra.tendsto_isoError (((F.familyF f T).map u).app b)) fun n => (System.isoError_le ..).trans_eq ?_
  rw [RootFrames.system_d, RootFrames.system_e, (F.zero n).1]
  have := card_pos (p := p) n X.dim
  simp [isoError_map (T n).toFunctor]; field_simp

end RamanujanBound.Variety.Frames
