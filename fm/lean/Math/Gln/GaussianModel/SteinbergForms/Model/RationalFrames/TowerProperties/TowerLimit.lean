import Gln.GaussianModel.SteinbergForms.Model.LaminationLimit
import Gln.GaussianModel.SteinbergForms.Frames.ScalarSections.Main
import Gln.GaussianModel.SteinbergForms.Frames.ScalarSections.Transport
import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.Main
import Gln.GaussianModel.SteinbergForms.FactorTheorem.FactorTheorem.RescalingLimit

namespace SteinbergForms.Model.Tower
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms Filter Topology Variety
open SteinbergRankThree (AdicField)

variable [Datum] {K : Lin} [Tensor K]

section
variable [Complete K] [IsRich K] {X : Variety K 𝔾 Lam.Point} (Λ : Tower X)

noncomputable def up : Λ.L.Ext Λ.S := Λ.ext.comp (.ofFull _)

theorem like : Λ.S.Like X := (Λ.ext.target_like Λ.faithful.frames_eq.le).trans (Λ.L.full_like.trans Λ.limitOf.like)

theorem mem_frames {T} (m : T ∈ Λ.L.frames) : Λ.up.frame T ∈ Λ.v.frames := Λ.frames_eq.ge (Λ.up.mem m)

theorem ground_le : (Λ.up.ground Λ.L.ground).GroundFieldLe Λ.v.toGround := ⟨Λ.faithful.const_eq.ge, Set.image_subset_iff.2 fun _ => Λ.mem_frames⟩

theorem rational (x) : Λ.v.Rational (Λ.ext.pt x) := fun _ u ψ => by
  obtain ⟨T, m, rfl⟩ := Λ.faithful.frames_eq.le (Λ.v.subset u)
  exact Λ.faithful.const_eq.ge ⟨_, trivial, (Λ.ext.K_eq m x ψ).symm⟩

instance pointed : Λ.v.Pointed := ⟨Λ.ext.tendsto_generic.frequently (.of_forall Λ.rational)⟩

theorem frequently_generic_mem_image_pi_range : ∃ᶠ x in Λ.S.generic, x ∈ Λ.up.pt '' Set.univ.pi fun _ => .range (Ext.ofFull X).pt :=
  Λ.up.tendsto_generic.frequently (.of_forall fun x => ⟨x, fun i _ => ⟨x i, rfl⟩, rfl⟩)

theorem hasForms {H normal} (h : X.ground.HasForms H normal) : Λ.v.toGround.HasForms H :=
  ((h.full.limit X.isFull_full ratio_pos Λ.limits.ge Λ.limits.le).map Λ.up).mono Λ.ground_le

noncomputable def toLimit : Wronskian.Limit (fun _ => K) (hyperfilter ℕ) Λ.v (fun _ => X.frames) ratio :=
  let L := Wronskian.Limit.of (v := ⟨_, _, Λ.v.generic.anti Λ.ground_le⟩) (fun _ => .ofFull X) Λ.up ratio_pos (fun _ _ => id) Λ.limits le_rfl rfl
    Λ.frequently_generic_mem_image_pi_range
  ⟨L.incl, L.emb, L.pt, Λ.ground_le.const, L.dense, fun p c r h => (L.frame p c r h).imp fun _ => .imp_left (Λ.ground_le.frames ·), fun {U ψ} u h x => by
    obtain ⟨U, m, rfl⟩ := Λ.faithful.frames_eq.le (Λ.v.subset u)
    have ⟨T, t, c⟩ := m
    have n := Λ.L.subset_full t
    have k : exc (Λ.ext.frame T).space ((Λ.ext.frame T).K (Λ.ext.pt x) ψ) = _ :=
      L.onto (U := Λ.ext.frame T) ⟨T, t, rfl⟩ (by rwa [Λ.ext.width_eq n, ← c.width, ← Λ.ext.width_eq m]) x
    rw [Λ.ext.K_eq n, Λ.ext.space_eq n, Λ.ext.unit_eq n, Λ.ext.emb.excess_hom_eq] at k
    change exc _ (Frame.K _ (Λ.ext.pt x) ψ) = _
    rw [Λ.ext.K_eq m, Λ.ext.space_eq m, Λ.ext.unit_eq m, Λ.ext.emb.excess_hom_eq, mul_comm, ← div_eq_iff U.unit_pos.ne', c.excess_kernel_eq_of_isCopy, k,
      mul_div_cancel_left₀ _ T.unit_pos.ne']⟩

end

variable {σ : Scale} [ValuedField K] [AdicField σ K] [HasLabels K] {X : Variety K 𝔾 Lam.Point} (Λ : Tower X) (lam : X.frames = Lam.frames K)
include lam

theorem carries [Λ.S.UniqueFrames] : Λ.v.Carries :=
  ((Lam.hasCarriers (S := fun _ : ℕ => X) (fun _ => lam.ge) (fun _ => Λ.limitOf.like.bound_eq.ge) (fun _ => Λ.limitOf.like.nhd_eq.le) Λ.L.nhd_mem).limit
    (k := fun _ => ⊤) (k' := ⊤) (fun _ => .ofFull X) one_le_ratio (fun _ => le_top) (fun _ _ m => X.subset_full m) (fun _ _ _ => trivial)
      fun T _ m l => Λ.limits.ge ⟨T, m, l⟩).carries_of_ext Λ.up Λ.ground_le.const (fun _ => Λ.mem_frames) Λ.frequently_generic_mem_image_pi_range

theorem wronskians : Λ.v.Wronskians (Lam.rate / (m + 1)) := Λ.toLimit.wronskians (fun _ => lam) (fun _ => Λ.like.nhd_eq.le) one_le_ratio

end SteinbergForms.Model.Tower
