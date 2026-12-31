import Gln.GaussianModel.Ramanujan.Laminations.Theta.Functor
import Gln.GaussianModel.Ramanujan.Sheaf.Saturation

noncomputable section

namespace RamanujanBound

open CategoryTheory Limits GrMod Variety Filter Topology

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k K : Type} [Field k] [Field K] {X Y : Variety k} {ι κ : Type} [Fintype ι] [Fintype κ] {I : Ideal X.A}

namespace Theta

section
variable (κ) (D : Type) [SmallCategory D] [Abelian D]

abbrev copies : D ⥤ D where
  obj W := ⨁ fun _ : κ => W
  map u := biproduct.map fun _ => u

instance : (copies κ D).Additive where

instance [Linear K D] : (copies κ D).Linear K where

theorem copies_exact : PreservesFiniteLimits (copies κ D) ∧ PreservesFiniteColimits (copies κ D) := by
  refine ((copies κ D).exact_tfae.out 2 4).1 fun S h => (exact_iff_elements (FreydMitchellEmbedding D) _).2 fun w => ?_
  have e {V W : D} (u : V ⟶ W) (w) (i : κ) : sumEquiv (FreydMitchellEmbedding D) _ ((FreydMitchellEmbedding D).map (biproduct.map fun _ => u) w) i = (FreydMitchellEmbedding D).map u (sumEquiv (FreydMitchellEmbedding D) _ w i) := by
    have := congr((FreydMitchellEmbedding D).map $(biproduct.map_π (fun _ => u) i) w)
    rwa [Functor.map_comp, Functor.map_comp] at this
  have h := exact_map_elements (FreydMitchellEmbedding D) h
  change (FreydMitchellEmbedding D).map (biproduct.map fun _ : κ => S.g) w = 0 ↔ ∃ v, (FreydMitchellEmbedding D).map (biproduct.map fun _ => S.f) v = w
  rw [← (sumEquiv (FreydMitchellEmbedding D) _).map_eq_zero_iff, (sumEquiv (FreydMitchellEmbedding D) _).symm.surjective.exists]
  simp only [← (sumEquiv (FreydMitchellEmbedding D) _).injective.eq_iff, funext_iff, e, LinearEquiv.apply_symm_apply]
  exact (forall_congr' fun i => h _).trans Classical.skolem

abbrev copiesF (D : LenCat K) : LenFunctor K D D (Fintype.card κ) :=
  ⟨copies κ D, inferInstance, inferInstance, (copies_exact κ D).1, (copies_exact κ D).2, ⟨by simp [len_biproduct]⟩⟩

end

structure Similar {A D : Type*} [Category A] [Category D] [Preadditive D] (S T : A ⥤ Y.Sheaf D) (d : Y.G) (s : Y.A) where
  out (M : A) : S.obj M ⟶ (T.obj M).twist d
  into (M : A) : T.obj M ⟶ (S.obj M).twist d
  map_out {M N : A} (u : M ⟶ N) (b) : (S.map u).app b ≫ (out N).app b = (out M).app b ≫ (T.map u).app (b + d)
  map_into {M N : A} (u : M ⟶ N) (b) : (T.map u).app b ≫ (into N).app b = (into M).app b ≫ (S.map u).app (b + d)
  out_into (M : A) (b) : (out M).app b ≫ (into M).app (b + d) = (S.obj M).act b (b + d + d) s
  into_out (M : A) (b) : (into M).app b ≫ (out M).app (b + d) = (T.obj M).act b (b + d + d) s

def Similar.map {A D D' : Type*} [Category A] [Category D] [Preadditive D] [Category D'] [Preadditive D'] {S T : A ⥤ Y.Sheaf D} {d s}
    (h : Similar S T d s) (U : D ⥤ D') [U.Additive] : Similar (S ⋙ mapCoefficientsFunctor _ U) (T ⋙ mapCoefficientsFunctor _ U) d s where
  out M := (mapCoefficientsFunctor _ U).map (h.out M)
  into M := (mapCoefficientsFunctor _ U).map (h.into M)
  map_out u b := (U.map_comp ..).symm.trans ((U.congr_map (h.map_out u b)).trans (U.map_comp ..))
  map_into u b := (U.map_comp ..).symm.trans ((U.congr_map (h.map_into u b)).trans (U.map_comp ..))
  out_into M b := (U.map_comp ..).symm.trans (U.congr_map (h.out_into M b))
  into_out M b := (U.map_comp ..).symm.trans (U.congr_map (h.into_out M b))

variable {D : Type} [SmallCategory D] [Abelian D]

variable (D) in
abbrev System.functor (S : System Y ι κ) : Y.Sheaf D ⥤ Y.Sheaf D where
  obj := S.sheaf
  map := S.map

theorem System.saturated (S : System Y ι κ) {Z : Set Y.Point} {M : Y.Sheaf D} (h : Y.SaturatedOn Z M.el) : Y.SaturatedOn Z (S.sheaf M).el := by
  classical
  refine ⟨fun e => S.val_ext fun i => h.eq fun x z => (e x z).imp fun s e => ⟨e.1, by rw [← map_smul, e.2, map_zero, smul_zero]⟩, fun s m a e => ?_⟩
  choose n hn using fun i => h.glue s (fun j => S.val M i (m j)) a fun j l => by rw [← map_smul, e, map_smul]
  have z (j) : ∑ i, S.r i j • n i = 0 := h.cancel a fun l => by simp only [Finset.smul_sum, smul_comm (s l).val, hn, val_sum, smul_zero]
  choose w _ hw using fun b => S.exists_val (b := b) (fun i => M.el.proj_mem _ (n i)) fun j => by
    simp only [← M.el.proj_add_smul (S.mem ..), ← map_sum, z, map_zero]
  refine ⟨∑ b ∈ Finset.univ.biUnion fun i => M.el.degrees (n i), w (b - S.d), fun j => S.val_ext fun i => ?_⟩
  simp only [map_smul, map_sum, hw, sub_add_cancel, ← hn]
  rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem _ (Finset.mem_univ i)) (by simp +contextual), Mod.sum_proj]

end Theta

open Theta

set_option warning.simp.varHead false in
@[local simp] theorem Theta.copies_map {D : Type} [SmallCategory D] [Abelian D] {V W : D} (u : V ⟶ W) :
    no_index ((copies κ D).mapAddHom u) = biproduct.map fun _ => u := rfl

theorem Variety.RootFrames.similar {Q : ℕ} {g : X.G} (F : X.RootFrames κ ι I Q g) (f : Variety.Map Y X) (D : Type) [SmallCategory D] [Abelian D] (i : ι) :
    Nonempty (Theta.Similar ((F.system f).functor D) (mapCoefficientsFunctor _ (copies κ D)) (F.system f).d (f.ring (F.s i))) := by
  classical
  have m (α v) (b : Y.G) : f.ring ((F.frame i).θ α (F.vec v)) ∈ Y.deg (b + (F.system f).d + (F.system f).d - b) := by
    simpa [add_assoc] using f.map_mem ((F.frame i).θ_mem α ((F.frame v.1).v_mem v.2))
  have z (α) := (F.solves_iff f _).1 <| F.solves (N := Y.O) (b := f.deg F.a) (φ := f.ring.toAddMonoidHom.comp ((F.frame i).θ α))
    ⟨by simp [RootFrame.θ_mul], fun h => by simpa [add_comm] using f.map_mem ((F.frame i).θ_mem α h), fun h e => by simp [(F.frame i).θ_zero α h e]⟩
  refine ⟨fun M => ⟨fun b => biproduct.lift fun α => (F.system f).π M b (i, α), fun a b x => biproduct.hom_ext _ _ (by simp [-system_d])⟩,
    fun M => ⟨fun b => biproduct.desc fun α => (F.system f).lift M (fun v => M.act _ _ (f.ring ((F.frame i).θ α (F.vec v)))) fun j => ?_, fun a b x => ?_⟩,
    fun u b => biproduct.hom_ext _ _ (by simp [-system_d]), fun u b => ?_, fun M b => System.hom_ext fun v => ?_, fun M b => ?_⟩
  · simp only [M.act_comp (m ..), ← map_sum]; exact (congrArg _ (z α j)).trans (map_zero _)
  · exact biproduct.hom_ext' _ _ fun α => System.hom_ext (by simp [-system_d, M.act_comp (m ..), M.act_comp' (m ..), mul_comm])
  · exact biproduct.hom_ext' _ _ fun α => System.hom_ext (by simp [-system_d])
  · have := (F.system f).sum_π M b (i, v) =≫ M.act _ (b + (F.system f).d + (F.system f).d + (F.system f).d) 1
    simp only [Preadditive.sum_comp, Category.assoc, M.act_comp (System.mem' ..), one_mul, zero_comp] at this
    simp only [show ∀ w v, (F.system f).r w v = f.ring (_ - _) from fun _ _ => rfl, map_sub, Preadditive.comp_sub, Finset.sum_sub_distrib, apply_ite f.ring,
      apply_ite (M.act _ _), comp_ite, map_zero, comp_zero, sub_eq_zero] at this
    rw [Fintype.sum_prod_type] at this
    rw [Category.assoc]; simpa [-system_d, Preadditive.sum_comp, biproduct.lift_desc_assoc] using this
  · refine biproduct.hom_ext' _ _ fun α => biproduct.hom_ext _ _ fun β => ?_
    obtain rfl | e := eq_or_ne α β
    · simp [-system_d, (F.frame i).θ_self]
    · simp [-system_d, (F.frame i).θ_ne e, e]

namespace Variety.Frames

variable {p : ℕ} [Fact p.Prime] (F : X.Frames p I) (f : Variety.Map Y X) {D : LenCat K} {D' : ℕ → LenCat K}
  (T : ∀ n, LenFunctor K D (D' n) (((p : ℝ) ^ n) ^ X.dim)⁻¹)

abbrev fibres : LenFunctor K D (BddFamily (hyperfilter ℕ) fun n => D' n) 1 :=
  .toFamily _ (fun n => (T n).comp (copiesF (Fin X.dim → Fin (p ^ n)) _) (by simp [(card_pos n X.dim).ne'])) (tendsto_const_nhds (x := 1))

abbrev fibre : LenFunctor K D (LenCat.ultra (hyperfilter ℕ) D') 1 := (fibres T).trans (NullSerreQuotient.functor ..)

theorem similar (i : F.ι) : Nonempty (Theta.Similar (F.theta f T) (mapCoefficientsFunctor _ (fibre T).toFunctor) (f.deg F.a) (f.ring (F.s i))) := by
  have h (n) := (F.level n 0).similar f (D' n) i
  simp only [RootFrames.system_d, F.zero] at h
  have h (n) := (h n).some
  exact ⟨Theta.Similar.map (S := F.familyF f T) (T := mapCoefficientsFunctor _ (fibres T).toFunctor)
    ⟨fun M => ⟨fun b => BddFamily.homMk fun n => ((h n).out _).app b, fun a b x => BddFamily.hom_ext fun n => ((h n).out _).comm a b x⟩,
      fun M => ⟨fun b => BddFamily.homMk fun n => ((h n).into (M.map (T n).toFunctor)).app b,
        fun a b x => BddFamily.hom_ext fun n => ((h n).into (M.map (T n).toFunctor)).comm a b x⟩,
      fun u b => BddFamily.hom_ext fun n => (h n).map_out ((mapCoefficientsFunctor _ (T n).toFunctor).map u) b,
      fun u b => BddFamily.hom_ext fun n => (h n).map_into ((mapCoefficientsFunctor _ (T n).toFunctor).map u) b,
      fun M b => BddFamily.hom_ext fun n => (h n).out_into _ b,
      fun M b => BddFamily.hom_ext fun n => (h n).into_out (M.map (T n).toFunctor) b⟩ (NullSerreQuotient.Q _)⟩

end Variety.Frames

end RamanujanBound
