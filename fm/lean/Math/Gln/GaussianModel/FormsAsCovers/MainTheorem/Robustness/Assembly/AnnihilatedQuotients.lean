import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RoundingLatticeQuotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness
open CategoryTheory Limits QuaternionForms RamanujanBound RamanujanBound.Axes Filter Topology Finset
open Ranks (koszulHomologyLength₃ weight Stage)
open scoped ENNReal

namespace Sub
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {R V : Type} [Ring R]
  [AddCommGroup V] [Module R V] {φ : B →+* Module.End R V} (A : Sub 𝒜 φ) (I : Set (G × G))

def moved : Sub 𝒜 φ := ⟨fun D => ⨆ p ∈ I, ⨆ x ∈ 𝒜 (D - p.2), (A.row p.1).map (φ x), fun a b y k => iSup₂_le fun p i => iSup₂_le fun x m => Submodule.map_le_iff_le_comap.1 <|
  le_iSup₂_of_le p i (le_iSup₂_of_le (y * x) (sub_add_sub_cancel b a p.2 ▸ SetLike.mul_mem_graded k m) (by rw [map_mul, Module.End.mul_eq_comp, Submodule.map_comp]))⟩

variable {I} in
theorem le_moved {a b} (m : (a, b) ∈ I) : A.row a ≤ (A.moved I).row b :=
  le_iSup₂_of_le _ m (le_iSup₂_of_le 1 (sub_self b ▸ SetLike.one_mem_graded 𝒜) (by simp [Module.End.one_eq_id]))

variable [BigLength R] [Gauged R] {A} {C J : Sub 𝒜 φ}

theorem IsFinite.exists_hom_elen_cokernel_eq_zero (h : A.IsFinite) (C) : ∃ p : A.mod C ⟶ (Transport.Frame.rowModuleFunctor R 𝒜).obj (A.sp C), ∀ a, elen (cokernel (p.app a)) = 0 := by
  rw [h.sp_eq]; exact ⟨Transport.Frame.liftToModuleHom (M := A.mod C) (𝟙 _), fun a => @Transport.Frame.null_liftToModuleHom _ _ _ _ _ _ _ _ _ _ _ _ _ a ⟨fun _ _ e => (cancel_epi (𝟙 _)).1 e⟩⟩

theorem IsFinite.exists_onto {W : Type} [AddCommGroup W] [Module R W] {χ : B →+* Module.End R W} {F : Sub 𝒜 χ} {u} (h : A.IsFinite) (map : IsMap χ φ u) (onto : F.map map = A) (C) :
    ∃ p : F.mod (.sum ∅ id) ⟶ (Transport.Frame.rowModuleFunctor R 𝒜).obj (A.sp C), ∀ a, Gauged.gauge ⊤ (p.app a).hom.range = 0 := by
  obtain ⟨p, null⟩ := h.exists_hom_elen_cokernel_eq_zero C
  refine ⟨hom map (fun D => Submodule.map_le_iff_le_comap.1 (onto.le D)) (by simp) ≫ p, fun a => ?_⟩
  rw [GrMod.comp_app, ModuleCat.hom_comp, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 ((cls_surjective _).forall.2 fun v =>
    let ⟨w, m, e⟩ := onto.ge _ v.2; ⟨cls _ ⟨w, m⟩, congrArg (cls _) (Subtype.ext e)⟩))]
  have k := Gauged.gauge.add_of_le (le_top (a := (p.app a).hom.range)) bot_le
  rw [← erank_eq, ← Gauged.eq, ← add_zero (erank _), ← null a, imageLength_add_cokernel, Transport.Frame.length_gradedPoints_obj] at k
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (k.trans (zero_add _).symm)

theorem IsFinite.act_moved {I a b x} (h : A.IsFinite) (m : (a, b) ∈ I) (k : x ∈ 𝒜 (b - a)) (one : φ x = 1) : (A.sp (A.moved I ⊔ C)).act a b x = 0 := by
  rw [← RamanujanBound.rank_eq_zero_iff, h.rank_act k, one, Module.End.one_eq_id, Submodule.map_id, row_sup, Gauge.eq_zero _ (le_sup_of_le_left (A.le_moved m))]; rfl
end Sub

variable {ι : Type} {𝒰 : Ultrafilter ι} {r N K : ℕ} {η : ℝ}

theorem Sub.IsFinite.exists_quotient {l : Stage r} [Gauged l.c.R] {V : Type} [AddCommGroup V] [Module l.c.R V] {φ : l.B →+* Module.End l.c.R V} {A C J : Sub l.𝒜 φ}
    (fin : A.IsFinite) (le : J ≤ A) (reg : ∀ n ∈ Icc 1 (2 * K), koszulHomologyLength₃ l.ample.axes (A.sp C) (n • l.h) ≤ η)
    (small : (Gauged.gauge (J.row (K • l.h)) (C.row (K • l.h))).toReal ≤ η) : ∃ f : A.sp C ⟶ A.sp (J ⊔ C), ∀ n ∈ Icc 1 K, isoError (f.app (n • l.h)) ≤ (r + 2) ^ K * η := by
  obtain ⟨f, g, z, s⟩ := fin.exists_short le C
  refine ⟨g, fun n m => ?_⟩
  rw [mem_Icc] at m
  have e := s.map_of_exact (GrMod.eval _ _ (n • l.h))
  have : Epi (g.app (n • l.h)) := e.epi_g
  have sum : len ((A.sp C).obj (n • l.h)) = rank (f.app (n • l.h)) + rank (g.app (n • l.h)) := len_of_exact e.exact
  have down := Ranks.rank_down (𝔸 := l.ample.axes) (a := n • l.h) (η := η) (q := K) (n := K - n) f
    (fun k _ => by rw [Transport.IsAmple.axes_h, ← add_smul]; exact reg _ (mem_Icc.2 (by omega)))
    (by rw [Transport.IsAmple.axes_h, ← add_smul, Nat.add_sub_cancel' m.2]; exact (rank_le_src _).trans ((fin.mono le).len_sp_obj_eq_toReal.trans_le small)) (Nat.sub_le ..)
  rw [isoError_eq]; linarith [rank_of_epi (g.app (n • l.h))]

namespace Whole
open Values
variable {P : Type} [Grand.Limit.Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {𝕋 : Summit.Near.EvenSiteBaseChange X.self} {h : Deg H}
  {V W : Type} [AddCommGroup V] [Module 𝕋.base.Cᵐᵒᵖ V] [AddCommGroup W] [Module 𝕋.base.Cᵐᵒᵖ W] {φ : X.self.all.Alg H →+* Module.End 𝕋.base.Cᵐᵒᵖ V}
  {χ : X.self.all.Alg H →+* Module.End 𝕋.base.Cᵐᵒᵖ W} {A C : Sub (X.self.all.deg H) φ} {F : Sub (X.self.all.deg H) χ} {D : Set (P → ℝ)}

variable (h D N) in
def killed : Set (Deg H × Deg H) := {p | ∃ n ∈ Icc 1 N, ∃ g : Deg H, g.1 ∈ D ∧ (n • h, n • h + g) = p}

set_option maxHeartbeats 800000 in
theorem exists_covers (am : Transport.IsAmple (X.self.all.rich H) h) {Γ : Bed H 𝕋} {j u} (bed : Γ.R.IsRowMatrixModel (F.mod (.sum ∅ id)) j) (map : IsMap χ φ u) (onto : F.map map = A)
    (one : ∀ g : Deg H, 0 ≤ g.1 → φ (X.self.all.of g 1) = 1) (small : Transport.AreSmall X.self D ((N : ℝ)⁻¹ • h)) (fin : A.IsFinite) (late : N + d < K)
    (reg : ∀ n ∈ Icc 1 (2 * K), koszulHomologyLength₃ am.axes (A.sp C) (n • h) ≤ η) (kills : (Rk ((A.moved (killed N h D)).row (K • h)) (C.row (K • h))).toReal ≤ η) :
    letI ε := (d + 2) ^ K * η; ∃ (M : _) (f : A.sp C ⟶ M), (∀ n ∈ Icc 1 K, isoError (f.app (n • h)) ≤ ε) ∧ Covers Γ D h N (η + weight d * ε) M := by
  have mem {g : Deg H} (m : g.1 ∈ D) (a) : X.self.all.of g 1 ∈ X.self.all.deg H (a + g - a) := by rw [add_sub_cancel_left]; exact Tests.Filtration.of_mem ..
  have le : A.moved (killed N h D) ≤ A := fun c => iSup₂_le <| by
    rintro _ ⟨n, _, g, m, rfl⟩
    exact iSup₂_le fun x k => Submodule.map_le_iff_le_comap.2 fun v i => A.stable k (by simpa [one g (small _ m).1] using A.stable (mem m _) i)
  obtain ⟨f, near⟩ := Sub.IsFinite.exists_quotient (l := stage 𝕋 am ⟨∅, ∅, ∅⟩) fin le reg kills
  obtain ⟨p, null⟩ := fin.exists_onto map onto (A.moved (killed N h D) ⊔ C)
  refine ⟨_, f, near, ⟨_, j, p, bed, fun n _ => (null _).trans_le bot_le⟩, ⟨am.axes, rfl, fun n m => ?_⟩, small,
    fun g m n k => fin.act_moved (I := killed N h D) ⟨n, mem_Icc.2 k, g, m, rfl⟩ (mem m _) (one g (small _ m).1)⟩
  · rw [Set.mem_Icc] at m
    exact (Ranks.defect_le_add_of_isoError_le (𝔸 := am.axes) f fun k _ => by rw [Transport.IsAmple.axes_h, ← add_smul]; exact near _ (mem_Icc.2 (by omega))).2.trans
      (add_le_add (reg n (mem_Icc.2 (by omega))) le_rfl)

end Whole
end FormsAsCovers.Summit.Robustness
