import Gln.GaussianModel.SteinbergRankThree.Frames.Conjugates
import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.Basic

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Real

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E α : Profile G} {N A : Ω.Sub Unit} {X Y : Sys Ω} {ε c d d' : ℝ} {t : Finset Φ}

variable (v) in
theorem exists_isJetSys (e : S.IsCell E) (x : X.Over v.const v.field) : ∃ Y, v.IsJetSys E X Y :=
  let ⟨B, h⟩ := v.exists_isJets e (v.field.inf (v.const_le x.source) x.kernel)
  ⟨_, _, _, B, X.sys_source, h, rfl⟩

theorem IsJetSys.over (h : v.IsJetSys E X Y) (e : S.IsCell E) (x : X.Over v.const v.field) : Y.Over v.const v.field := by
  obtain ⟨N, A, B, rfl, h, rfl⟩ := h
  obtain ⟨n, a, p⟩ := Sys.over_sys.1 x
  have a := v.field.inf (v.const_le n) a
  exact Sys.over_sys.2 ⟨n, h.field e a, by simpa [h.excess_eq_of_const_of_le e a n inf_le_left]⟩

theorem IsJetSys.degLe [v.Pointed] (h : v.IsJetSys E X Y) (j : v.JetsAdd E c) (x : v.DegLe X d) : v.DegLe Y (d + c) := by
  obtain ⟨N, A, B, rfl, h, rfl⟩ := h
  obtain ⟨n, a, p⟩ := Sys.over_sys.1 x.over
  have o : (sys N (N ⊓ A)).Over v.const v.field := Sys.over_sys.2 ⟨n, v.field.inf (v.const_le n) a, by simpa⟩
  exact j inf_le_left h (x.of_covers o ((into_congr (by simp)).covers v.rich o x.over))

namespace Symmetries
variable {R : v.Symmetries Φ} {φ : Φ}

variable (R) in
structure IsJetSys (E : Profile G) (X Y : Sys Ω) : Prop where
  «over» : Y.Over R.const R.field
  self : v.IsJetSys E X Y
  conj {φ : Φ} : S.IsCell ((R.scaling φ).app E) → v.IsJetSys ((R.scaling φ).app E) (R.conj φ X) (R.conj φ Y)

namespace ThickPointsRational
variable (h : R.ThickPointsRational)
include h

theorem field_shade (e : S.IsCell E) (a : R.field A) (τ) : R.field (v.shade E τ A) := by
  have a' := R.field_le a
  obtain l | rfl | p := lt_trichotomy τ 0
  · rw [v.shade_of_neg e a' l]; exact R.field.bot
  · exact (R.field.closed Unit).mem_of_tendsto ((v.tendsto_shade e a' 0).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self))
      (mem_of_superset (Ioo_mem_nhdsGT one_pos) fun τ m => h.mem e.small e.ne_zero m a)
  obtain l | l := lt_or_ge τ 1
  · exact h.mem e.small e.ne_zero ⟨p, l⟩ a
  · rw [v.shade_of_one_le e a' l]; exact R.field.top

theorem act_shade (e : S.IsCell E) (e' : S.IsCell ((R.scaling φ).app E)) (a : R.field A) (τ) :
    R.act φ (v.shade E τ A) = v.shade ((R.scaling φ).app E) τ (R.act φ A) := by
  have a' := R.field_le a
  have b := R.field_le (R.act.mem φ a)
  obtain l | rfl | p := lt_trichotomy τ 0
  · simp [v.shade_of_neg e a' l, v.shade_of_neg e' b l]
  · have l : 𝓝[>] (0 : ℝ) ≤ 𝓝[≥] 0 := nhdsWithin_mono _ Set.Ioi_subset_Ici_self
    exact tendsto_nhds_unique_of_eventuallyEq
      (((R.act φ).toPartialRankEmbedding.tendsto_iff (.of_forall (h.field_shade e a)) (h.field_shade e a 0)).2 ((v.tendsto_shade e a' 0).mono_left l))
      ((v.tendsto_shade e' b 0).mono_left l) (mem_of_superset (Ioo_mem_nhdsGT one_pos) fun τ m => h.act φ e.small e'.small e.ne_zero m a)
  obtain l | l := lt_or_ge τ 1
  · exact h.act φ e.small e'.small e.ne_zero ⟨p, l⟩ a
  · simp [v.shade_of_one_le e a' l, v.shade_of_one_le e' b l]

theorem exists_jets (e : S.IsCell E) (n : R.const N) (a : R.field A) (p : 0 < exc N A) :
    ∃ B ≤ N, R.IsJetSys E (sys N A) (sys N B) ∧ dist (N ⊓ A) B ≤ 2 * v.acts E (N ⊓ A) (N ⊓ A) := by
  have k := R.field.inf (R.le n) a
  have k' := R.field_le k
  obtain ⟨Z, z, o, -⟩ := Sys.exists_sites (N ⊓ A) N
  obtain ⟨u, Z', w, c, -, d, o'⟩ := IsEnergyMinimisingPair.exists_label R.rich z
  have off : u.Off (N ⊓ A) := o'.off_of_disjoint d o
  have j := v.isJets_stack e k' w (fun V => R.const_le (c V)) off
  have b := v.stack_mem (F := R.field) e k' w (fun V => R.le (c V)) off fun τ _ => h.field_shade e k τ
  refine ⟨_, j.le_const e k' (R.const_le n) inf_le_left, ⟨Sys.over_sys.2 ⟨n, b, by simpa [j.excess_eq_of_const_of_le e k' (R.const_le n) inf_le_left]⟩,
    ⟨N, A, _, rfl, j, rfl⟩, fun {φ} e' => ⟨_, _, _, (R.conj_sys φ n a).symm, ?_, (R.conj_sys φ n b).symm⟩⟩, ?_⟩
  · have x : (R.act φ).toPPoint.Extends (R.act φ) := ⟨le_rfl, fun _ => rfl⟩
    have c' : u.In R.field.toClass := fun V => R.le (c V)
    refine ⟨u.value x.toFound c', w.value _ _, fun V => R.const_le (R.act_const φ (c V)), ?_⟩
    rw [← (R.act φ).map_inf (R.le n) a]
    simp only [← h.act_shade e e' k]
    exact (v.hasIntegral_stack e k' off).value x.toFound R.field.closed c' (h.field_shade e k)
  · have l := v.excess_stack_le_acts e k' w off off
    have r := j.rk_eq e k'
    rw [dist_eq_excess_add_excess]; simp only [exc, sup_comm] at l ⊢; linarith

theorem exists_isJetSys (e : S.IsCell E) (x : X.Over R.const R.field) : ∃ Y, R.IsJetSys E X Y :=
  let ⟨_, _, j, _⟩ := h.exists_jets e x.source x.kernel x.pos
  ⟨_, X.sys_source ▸ j⟩

theorem thin_isJetSys (x : X.Over R.const R.field) (p : 0 < ε) :
    ∀ᶠ E in thin G, ∃ Y, R.IsJetSys E X Y ∧ ∀ φ, Into v.const ε (R.conj φ X) (R.conj φ Y) := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨n, a, q⟩ := Sys.over_sys.1 x
  filter_upwards [S.thin_isCell, (v.tendsto_acts_thin (R.field_le (R.field.inf (R.le n) a))).eventually_le_const
    (show 0 < ε / 4 * exc N A by positivity)] with E e l
  obtain ⟨B, le, j, d⟩ := h.exists_jets e n a q
  exact ⟨_, j, fun φ => R.into_conj φ ((into_of_dist (δ := ε / 2) R.rich (Sys.over_sys.1 j.over).2.2
    (by rw [inf_eq_right.2 le]; linarith)).mono (by linarith)) x j.over⟩

end ThickPointsRational

variable [v.Pointed]

theorem DegLe.mono (h : R.DegLe t X d) (l : d ≤ d') : R.DegLe t X d' :=
  ⟨h.over, fun {φ} m => (h.le m).mono (mul_le_mul_of_nonneg_left l (R.scale_pos φ).le)⟩

theorem DegLe.mul (x : R.DegLe t X d) (y : R.DegLe t Y d') : R.DegLe t (X * Y) (d + d') :=
  ⟨x.over.mul y.over, fun {φ} m => by rw [R.conj_mul φ x.over y.over, mul_add]; exact (x.le m).mul (y.le m)⟩

theorem DegLe.pow (x : R.DegLe t X d) (n : ℕ) : R.DegLe t (X ^ n) (n * d) :=
  ⟨x.over.pow n, fun {φ} m => by rw [R.conj_pow φ x.over, mul_left_comm]; exact (x.le m).pow n⟩

end Symmetries
end SteinbergRankThree.Surface.Var
