import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.Values

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Limit Stage
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep IsProj Small)
open Divisor (deg volume)

namespace Limit
variable {K : Lin} [Tensor K] [ValuedField K] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {e : K.Map ι ι} {M : K.Mod ι} {A : K.Sub ι}

theorem act_proj (i : e.comp e = e) (l : e.act (ball 0) ≤ ball 0) : e.act (ball 0) = lat e.range := by
  refine (le_inf (act_le_range ..) l).antisymm fun u m => (mem_act _).2 ⟨u, m.2, ?_⟩
  obtain ⟨w, -, rfl⟩ := (mem_act _).1 ((act_sub e ⊤).ge m.1)
  simpa using congr(sub.onMap $i w)

theorem eq_lat (l : M ≤ lat A) (h : rk A ≤ len M (ball 1)) : M = lat A := by
  have e := len_eq_of_le_left l (ball 1)
  rw [len_lat_ball _ zero_le_one] at e
  have := le_inf (le_of_len (Y := lat A) (Z := M ⊔ ball 1) (by within) (by linarith)) le_rfl
  rw [sup_inf_assoc_of_le _ l, inf_comm, lat_inf_ball _ zero_le_one] at this
  exact l.antisymm (nakayama this one_pos)

omit [Tensor K] [ValuedField K] in
theorem comp_sum {α : Type*} (s : Finset α) (f : K.Map κ μ) (g : α → K.Map ι κ) : f.comp (∑ j ∈ s, g j) = ∑ j ∈ s, f.comp (g j) := by ext1; simp

theorem range_comp_le (f : K.Map κ μ) (g : K.Map ι κ) : (f.comp g).range ≤ f.range := (Lin.Map.image_comp ..).trans_le (Lin.Map.image_mono _ le_top)

end Limit

variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {I : Type} {𝒰 : Ultrafilter I} {X Λ : Type}

namespace Limit.Blow
variable (V : ValuedPow 𝒰 1 K) [IsScaled V] {k : I → ℕ} {S : Set Site} {d d' : ℕ} {e e' x : I → Bop K} (α : Blow 𝒰 k S d e) (β : Blow 𝒰 k S d' e')

theorem one_comp (h : Limited 𝒰 x) : (β.magnusAuxiliaryRingMap V β 1).comp (α.magnusAuxiliaryRingMap V β x) = α.magnusAuxiliaryRingMap V β x := by
  rw [magnus_limitOperator_comp V _ _ _ (y := 1) h (.const 1), one_mul, mag_mul_left V _ _ h]

theorem one_le : (α.magnusAuxiliaryRingMap V α 1).act (ball 0) ≤ ball 0 := magnus_limitOperator_act_le_of_deep V _ _ (.const 1) fun _ l => .of_forall fun _ => Deep.one.mono l.le
theorem one_act : (α.magnusAuxiliaryRingMap V α 1).act (ball 0) = lat (α.magnusAuxiliaryRingMap V α 1).range := act_proj (one_comp V _ _ (.const 1)) (α.one_le V)
theorem range_le (h : Limited 𝒰 x) : (α.magnusAuxiliaryRingMap V β x).range ≤ (β.magnusAuxiliaryRingMap V β 1).range := α.one_comp V β h ▸ range_comp_le ..

theorem magnus_limitOperator_act_le_of_tendsto_zero {t : ℝ} (h : Limited 𝒰 x) (z : ∀ s < t, Tendsto (fun i => k i * (x i).len s) 𝒰 (𝓝 0)) : (α.magnusAuxiliaryRingMap V β x).act (ball 0) ≤ ball t := by
  refine le_ball_iff_lead.2 fun r p => ?_
  obtain ⟨s, p, q⟩ := exists_between p
  refine le_ball_iff_lead.1 (le_of_len ((α.magnus_limitOperator_act_ball_bounded V β h).trans (by simp)) (le_of_tendsto_of_tendsto' (α.tendsto_len V β h s) (z s q) fun i => ?_)) r p
  grw [(α.isProj i).deep.len_mul_right (t := s) _, (β.isProj i).deep.len_mul_left (t := s) _]

theorem tendsto_rank : Tendsto (fun i => k i * (e i).rank) 𝒰 (𝓝 (rk (α.magnusAuxiliaryRingMap V α 1).range)) := by
  simpa [one_act, len_lat_ball, (α.isProj _).idem, (α.isProj _).len] using α.tendsto_len V α (x := 1) (.const 1) 1

end Limit.Blow

namespace Stages
variable (Z : Stages n K 𝒰 X Λ) (V : ValuedPow 𝒰 1 K) [IsScaled V] (v : Λ) {D E : Divisor n} {d : ℕ} {e x y : I → Bop K}

abbrev one (D) := (Z.frame D).magnusAuxiliaryRingMap V (Z.frame D) 1
abbrev space (D) := ((Z.jets v D).magnusAuxiliaryRingMap V (Z.jets v D) 1).range
def jet (D E) := (Z.frame D).magnusAuxiliaryRingMap V (Z.jets v E) (Z.read v D E)
abbrev basis (D) := (Z.jets v D).magnusAuxiliaryRingMap V (Z.frame D) (Z.lift v D)

theorem fine_one : Z.Fine 1 := Z.fine (Z.const_mem (c := fun _ => 1) (.const 1) fun _ => .one)

theorem rk_one (D) : rk (Z.one V D).range = Z.unit * volume D := tendsto_nhds_unique (Blow.tendsto_rank ..) (Z.rank_proj D)

theorem rk_space (D) : rk (Z.space V v D) = Z.unit * volume D := by
  simpa [value_const, Blow.one_act, len_lat_ball, IsProj.one.len] using Z.len_jets V v (Z.fine (Z.const_mem (.const 1) (by simp))) D 1

theorem magnus_limitOperator_jets_read_mul (α : Blow 𝒰 Z.copies Z.sites d e) {W a} (h : Z.Acts (Z.pts W) a (fun _ => D) (fun _ => E) x y) (f : Z.Fine a) (p : Limited 𝒰 x) (q : Limited 𝒰 y) (F) :
    α.magnusAuxiliaryRingMap V (Z.jets v F) (Z.read v E F * y) = (rep _ (Z.value V v a)).comp (α.magnusAuxiliaryRingMap V (Z.jets v F) (Z.read v D F * x)) := by
  have A : Limited 𝒰 (Z.read v D F * x) := (Z.limited_read v D F).mul p
  have B := (Z.limited_read v E F).mul q
  have C := (Z.limited_jets v f F).mul A
  rw [← Z.magnus_limitOperator_mix_mul V v α f A, eq_comm, ← sub_eq_zero]
  exact (α.magnus_limitOperator_sub V _ C B).symm.trans (α.magnus_limitOperator_eq_zero_of_tendsto V _ (C.sub B) (Z.null_of_acts v h f p q F))

theorem jet_comp (α : Blow 𝒰 Z.copies Z.sites d e) (h : Limited 𝒰 x) (D E) :
    (Z.jet V v D E).comp (α.magnusAuxiliaryRingMap V (Z.frame D) x) = α.magnusAuxiliaryRingMap V (Z.jets v E) (Z.read v D E * x) := by
  rw [jet, Blow.magnus_limitOperator_comp V _ _ _ h (Z.limited_read ..), mul_assoc, Z.magnus_limitOperator_jets_read_mul V v α ((Z.acts_proj D).right h) Z.fine_one
    (by rwa [one_mul]) ((Z.frame D).limited.mul h), show Z.value V v 1 = 1 from (Z.value_const V v _).trans (limitBoundedOperator_one V), _root_.map_one, one_mul]
  rfl

theorem jet_basis (D E) : (Z.jet V v D E).comp (Z.basis V v D) = (Z.jets v D).magnusAuxiliaryRingMap V (Z.jets v E) (Z.read v D E * Z.lift v D) :=
  Z.jet_comp V v _ (Z.limited_lift v D) D E

theorem jet_basis_self (D) : (Z.jet V v D D).comp (Z.basis V v D) = (Z.jets v D).magnusAuxiliaryRingMap V (Z.jets v D) 1 := by
  have A := (Z.limited_read v D D).mul (Z.limited_lift v D)
  have B := (Z.jets v D).limited
  rw [jet_basis, ← Blow.mag_mul_left V _ _ (x := 1) (.const 1), mul_one, eq_comm, ← sub_eq_zero]
  exact (Blow.magnus_limitOperator_sub V _ _ B A).symm.trans (Blow.magnus_limitOperator_eq_zero_of_tendsto V _ _ (B.sub A) (Z.read_lift v D))

theorem range_jet (D) : (Z.jet V v D D).range = Z.space V v D :=
  (Blow.range_le V _ _ (Z.limited_read ..)).antisymm (by rw [← jet_basis_self]; exact range_comp_le ..)

theorem range_basis (D) : (Z.basis V v D).range = (Z.one V D).range := eq_of_le_of_rk_le (Blow.range_le V _ _ (Z.limited_lift ..)) <| by
  rw [rk_one, ← Z.rk_space V v, space, ← jet_basis_self, Lin.Map.range, Lin.Map.image_comp]; exact Lin.Map.rk_image_le ..

def lattice (D) := (Z.basis V v D).act (ball (-Z.height v D))

theorem jet_le {w : Λ} {c : ℝ} (h : ∀ j, Z.weight v (Z.point w j) D ≤ c) (E) : (Z.jet V w D E).act (Z.lattice V v D) ≤ ball (-c) := by
  rw [lattice, ← act_comp, Z.jet_comp V w _ (Z.limited_lift v D)]
  exact (act_le_ball_add (Blow.magnus_limitOperator_act_le_of_tendsto_zero V _ _ ((Z.limited_read ..).mul (Z.limited_lift ..)) fun _ => Z.null_read E h) le_rfl).trans
    (ball_le_ball (by linarith))

theorem le_len (h : deg D ≤ deg E ∨ deg E ≤ deg D) :
    Z.unit * min (volume D) (volume E) ≤ len (((Z.jet V v D E).comp (Z.basis V v D)).act (ball 0)) (ball 1) := by
  have t := Blow.tendsto_len V (Z.jets v D) (Z.jets v E) ((Z.limited_read v D E).mul (Z.limited_lift v D)) 1
  simp only [mul_assoc, Z.lift_sum] at t; simp only [← mul_assoc, Z.sum_read] at t
  exact Z.jet_basis V v D E ▸ le_of_forall_sub_le fun ε p => ge_of_tendsto t (Z.len_read v h ε p)

theorem act_le (D E) : ((Z.jet V v D E).comp (Z.basis V v D)).act (ball 0) ≤ ball 0 := by
  simpa [lattice, act_ball _ (-_), twist_le_iff] using Z.jet_le V v (fun j => (Z.height_eq v j D).le) E

theorem into (h : deg D ≤ deg E) : sub (Z.one V D).range ⊓ (Z.jet V v D E).submodulePreimage (ball (-Z.height v D)) = Z.lattice V v D := by
  have l := Z.le_len V v (.inl h)
  rw [min_eq_left (Divisor.volume_le h), ← Z.rk_one V] at l
  have r : ((Z.jet V v D E).comp (Z.basis V v D)).range = (Z.jet V v D E).image (Z.one V D).range := by rw [← Z.range_basis V v]; exact Lin.Map.image_comp ..
  have e := eq_lat (le_inf (act_le_range ..) (Z.act_le V v D E)) ((r ▸ Lin.Map.rk_image_le ..).trans l)
  rw [e, len_lat_ball _ zero_le_one, r] at l
  have z : (Z.one V D).range ⊓ (Z.jet V v D E).ker = ⊥ := rk_eq_zero.1 (le_antisymm (by linarith [(Z.jet V v D E).rk_exact (Z.one V D).range]) (rk_nonneg _))
  have m : Z.lattice V v D ≤ sub (Z.one V D).range := Z.range_basis V v D ▸ act_le_range ..
  refine le_antisymm ((act_le_act_iff' (f := Z.jet V v D E) ?_).1 ?_) (le_inf m (act_le_iff.1 (Z.jet_le V v (fun j => (Z.height_eq v j D).le) E)))
  · exact (disjoint_iff.2 z).mono_left (span_le_iff.2 (sup_le inf_le_left m))
  · rw [act_inf_preact, lattice, ← act_comp, act_ball, e, r, twist_lat, act_sub]
where
  act_le_act_iff' {L : Lin} [Tensor L] [ValuedField L] {a b : ℕ} {f : L.Map (Fin a) (Fin b)} {M N} (h : Disjoint (span (M ⊔ N)) f.ker) :
    f.act M ≤ f.act N ↔ M ≤ N := by rw [act_le_iff, ← inf_eq_left, inf_preact_act h, inf_eq_left]

abbrev toJets : Jets n V.K Λ where
  sites := Z.sites
  countable := Z.countable
  dim := Z.dim
  unit := Z.unit
  unit_pos := Z.unit_pos
  proj := Z.one V
  proj_proj _ := Blow.one_comp V _ _ (.const 1)
  proj_le _ := Blow.one_le ..
  on_proj _ := Blow.magnus_on_limitOperator_graph V _ _ (.const 1) (by simp)
  rk_proj := Z.rk_one V
  height := Z.height
  jet := Z.jet V
  jet_proj v D E := by rw [Z.jet_comp V v _ (x := 1) (.const 1), mul_one]; rfl
  on_jet v D E := Blow.magnus_on_limitOperator_graph V _ _ (Z.limited_read ..) fun _ => (Z.on_read ..).mono Z.core_subset
  lattice := Z.lattice V
  comm v D := by
    constructor
    · refine within_inf_iff.2 ⟨.of_le (Z.into V v le_rfl ▸ inf_le_left), ?_⟩
      rw [lattice, act_ball, twist_within_iff]; exact Blow.magnus_limitOperator_act_ball_bounded V _ _ (Z.limited_lift v D)
    · obtain ⟨t, l⟩ := (Blow.magnus_limitOperator_act_ball_bounded V (Z.frame D) (Z.jets v D) (Z.limited_read v D D)).trans (ball_within_ball 0 (-Z.height v D))
      refine ⟨t, Z.into V v le_rfl ▸ le_inf (twist_le_sub.2 (lat_le_sub _)) (act_le_iff.1 ?_)⟩
      grw [act_twist, lat_le_ball]; exact l
  jet_le v D := Z.jet_le V v fun j => (Z.height_eq v j D).le
  onto v D E h := by
    rw [lattice, ← act_comp, act_ball, range_jet]
    refine congrArg _ (eq_lat (le_inf ((act_le_range ..).trans (sub.mono ((range_comp_le ..).trans (Blow.range_le V _ _ (Z.limited_read ..)))))
      (Z.act_le V v D E)) ?_)
    simpa only [rk_space, min_eq_right (Divisor.volume_le h)] using Z.le_len V v (.inr h)
  into v _ _ := Z.into V v
  range_le v D E := Z.range_jet V v E ▸ Blow.range_le V _ _ (Z.limited_read ..)
  gauss := Z.gauss
  gauss_lattice D := by
    refine (le_inf (Z.into V _ le_rfl ▸ inf_le_left) ?_).antisymm (Z.into V _ le_rfl ▸ inf_le_inf_left _ (act_le_iff.1 ?_))
    · exact (act_le_ball_add (Blow.magnus_limitOperator_act_le_of_deep V _ _ (t := Z.height Z.gauss D) (Z.limited_lift ..) fun s l =>
        (Z.deep_gauss D _ (sub_pos.2 l)).mono fun _ h => h.1.mono) le_rfl).trans (by simp)
    · exact Blow.magnus_limitOperator_act_le_of_deep V _ _ (Z.limited_read ..) fun s l => (Z.deep_gauss D _ (sub_pos.2 l)).mono fun _ h => h.2.mono

end Stages
end SteinbergForms.Filling
