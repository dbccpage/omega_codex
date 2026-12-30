import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.KernelSections
import Gln.GaussianModel.SteinbergForms.Cycles.SheafLimits
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.ThinSections

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Variety

variable {G : DimGroup} {ι : Type} [Fintype ι] {E : ℕ → Lin} [∀ i, Tensor (E i)] [∀ i, Complete (E i)] [∀ i, IsRich (E i)] {Z : ℕ → Type}
  [∀ i, MulAction G (Z i)] {V : ∀ i, Variety (E i) G (Z i)}

abbrev stage [∀ i, (V i).Smooth] (v : ∀ i, Vars ι (V i)) {𝒰 : Ultrafilter ℕ} (free : (𝒰 : Filter ℕ) ≤ atTop) : Stage G ι :=
  letI h := (FrameWithGenericSections.exists_areGood G).choose_spec.choose_spec
  { E, Z, V, vars := v, 𝒰, free, narrow_pos := h.1, areGood i := (h.2 _ (v i).toGround _ i.succ_pos).choose_spec, .. }

variable (ι) in
structure Lift {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type} [MulAction G P] {S : Variety Ω G P} (F : S.Ground) where
  K : Lin
  Q : Type
  [tensor : Tensor K]
  [complete : Complete K]
  [rich : IsRich K]
  [action : MulAction G Q]
  V : Variety K G Q
  [smooth : V.Smooth]
  ext : S.Ext V
  vars : Vars ι V
  eq : vars.toGround = ext.ground F

attribute [instance] Lift.tensor Lift.complete Lift.rich Lift.action Lift.smooth

instance {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] (F : S.Ground) : Nonempty (Lift ι F) := by
  obtain ⟨K, _, _, _, Q, _, V, e, z, f, h⟩ := S.exists_independent
  obtain ⟨v, k⟩ := exists_vars (ι := ι) (h.anti (e.ground_mono F.le_ground))
  have := (e.target_like f.le).smooth
  exact ⟨K, Q, V, e, v, k⟩

variable (X : Stage G ι) {V' : Variety (FieldUltraproduct X.𝒰 E) G (∀ i, Z i)} (F : ∀ i, (V i).Ground) (F' : V'.Ground)

structure Stage.Extends where
  ext (i : ℕ) : (V i).Ext (X.V i)
  emb : SitedFieldEmbedding (FieldUltraproduct X.𝒰 E) X.Big
  isLim : Ground.IsLim F F'
  const (i : ℕ) : (F i).const.image (ext i).emb = (X.vars i).const
  mem (i : ℕ) : (F i).frames.MapsTo (ext i).frame (X.vars i).frames
  embUltralimit {κ : Type} [Finite κ] (A : ∀ i, (E i).Sub κ) : emb (ulim X.𝒰 A) = ulim X.𝒰 fun i => (ext i).emb (A i)

namespace Stage.Extends
variable {X F F'} (e : X.Extends F F')

include e in
theorem exists_seq (U) : ∃ T : ∀ i, Frame (E i) G (Z i), U ∈ F'.frames → (∀ i, T i ∈ (F i).frames) ∧ Frame.IsLim 1 T U := by
  have (i : ℕ) := ((V i).exists_frame Width.pos_one).nonempty
  by_cases m : U ∈ F'.frames <;> simp [m, e.isLim.frames]

def toOver : X.Over F' :=
  letI h {U} (m : U ∈ F'.frames) := (e.exists_seq U).choose_spec m
  haveI n {U} (m : U ∈ F'.frames) (i) := (F i).subset ((h m).1 i)
  haveI fit {U ψ} (m : U ∈ F'.frames) (f : V'.Fits U ψ) (i) : (V i).Fits ((e.exists_seq U).choose i) ψ := by
    simpa using (h m).2.fits (n m i) (e.isLim.nhd_eq i ▸ f.small) (e.isLim.bound_eq i ▸ f.wide)
  { emb := e.emb
    seq U i := (e.ext i).frame ((e.exists_seq U).choose i)
    const := by
      rw [e.isLim.const]
      refine le_antisymm ?_ fun κ _ A c => ?_
      · rintro _ _ _ ⟨A, c, rfl⟩
        obtain ⟨a, _, m, rfl⟩ := SubField.uprod_apply.1 c
        exact (e.embUltralimit a).symm ▸ SubField.uprod_ultralimit (.of_forall fun i => (e.const i).le ⟨_, m i, rfl⟩)
      have : Finite κ := ‹_›
      obtain ⟨a, _, m, rfl⟩ := SubField.uprod_apply.1 c
      choose b k l using fun i => (e.const i).ge (m i)
      exact ⟨_, SubField.uprod_ultralimit (.of_forall k), (e.embUltralimit b).trans (congrArg _ (funext l))⟩
    mem m i := e.mem i ((h m).1 i)
    width m i := by simp [(e.ext i).width_eq (n m i), (h m).2.width]
    sites m i := ((e.ext i).sites_eq (n m i)).trans_subset ((h m).2.sites i)
    fits m f i := (e.ext i).fits (fit m f i)
    space m := by simp only [(h m).2.space, e.embUltralimit, (e.ext _).space_eq (n m _)]
    K m x ψ := ⟨fun i => (e.ext i).pt (x i), by simp only [(h m).2.K, e.embUltralimit, (e.ext _).K_eq (n m _)]; simp⟩
    D m m' d f f' := by
      simp only [e.isLim.D_eq (h m).1 (h m').1 (h m).2 (h m').2 d f f', e.embUltralimit, (e.ext _).D_eq (n m _) (n m' _) ((h m).2.disjoint (h m').2 d _)] }

theorem kernel_eq {T : ∀ i, Frame (E i) G (Z i)} {U} (m : U ∈ F'.frames) (t : ∀ i, T i ∈ (F i).frames) (l : Frame.IsLim 1 T U) (j ψ) :
    e.toOver.kernel j U ψ = ulim X.𝒰 fun i => ((e.ext i).frame (T i)).K ((X.vars i).var j).pt ψ := by
  obtain ⟨t', l'⟩ := (e.exists_seq U).choose_spec m
  change ulim X.𝒰 (fun i => ((e.ext i).frame ((e.exists_seq U).choose i)).K _ ψ) = _
  generalize (e.exists_seq U).choose = T' at t' l'
  have (i : ℕ) : Tendsto (fun y => dist ((T' i).K y ψ) ((T i).K y ψ)) (V i).generic
      (𝓝 (dist (((e.ext i).frame (T' i)).K ((X.vars i).var j).pt ψ) (((e.ext i).frame (T i)).K ((X.vars i).var j).pt ψ))) := by
    have v {T} (m : T ∈ (F i).frames) := ((X.vars i).var j).values_K (((X.vars i).le j).frames (e.mem i m)) ψ
    simp only [dist_eq_rk]
    refine (((((X.vars i).var j).tendsToType.tendsto_rk ((v (t' i)).sup (v (t i)))).sub
      (((X.vars i).var j).tendsToType.tendsto_rk ((v (t' i)).inf (v (t i))))).comp (e.ext i).tendsto_generic).congr fun y => ?_
    simp only [Function.comp, (e.ext i).K_eq ((F i).subset (t i)), (e.ext i).K_eq ((F i).subset (t' i)), ← Hom.map_sup, ← Hom.map_inf, Emb.rk_eq]
  choose y h using fun i : ℕ => (Metric.tendsto_nhds.1 (this i) _ (Nat.one_div_pos_of_nat (n := i))).exists
  exact ultralimit_eq_iff.2 (.congr_dist (by simpa using ultralimit_eq_iff.1 ((l'.K y ψ).symm.trans (l.K y ψ))) (squeeze_zero (fun _ => dist_nonneg) (h · |>.le) X.tendsto_inv))

end Stage.Extends
end SteinbergForms.Twigs
