import Gln.GaussianModel.QuaternionForms.Spectral.Quotient.PowerSeriesLattices

noncomputable section
namespace QuaternionForms.Refine
open GaussianFoundations.Laurent Set Function MulOpposite MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {E R ι : Type} [VField E] [VComplete E] [NRing R] {θ : Act R (MvPowerSeries ι (𝒪 E))} [θ.Unital] {I J : Sub ι E}
  {V W : Set (Pt R)} {f : MvPowerSeries ι (𝒪 E)} {p : Pt R}

namespace Model
variable (m : Model θ I) (n : Model θ J)

def cut (V : Set (Pt R)) : MvPowerSeries ι (𝒪 E) →ₗ[(𝒪 E)ᵐᵒᵖ] m.κ → E where
  toFun f k := m.ρ.proj V * m.j f k
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_assoc]

theorem cut_apply (k) : m.cut V f k = m.ρ.proj V * m.j f k := rfl
theorem mem_cut : f ∈ (m.cut V).ker ↔ ∀ k, m.ρ.proj V * m.j f k = 0 := funext_iff

theorem cut_mul {x} (l : ∀ f ∈ I, x * f ∈ J) (z : Frame) (c : ∀ a, a ⫫ z → Commute (θ a) x) (v : MeasurableSet V) (h : f ∈ (m.cut V).ker) :
    x * f ∈ (n.cut V).ker := n.mem_cut.2 fun i => by
  classical
  have e (f) : n.j (x * f) i = ∑ k, n.j (x * m.basis k) i * m.j f k := by
    have t (c : (𝒪 E)ᵐᵒᵖ) (f) : x * c • f = c • (x * f) := by simp only [smul_eq, mul_assoc]
    symm; simpa [lift_apply, sub_eq_zero, mul_sub, Finset.mul_sum, t] using congrFun ((n.ker _).2 (l _ (m.lift_j f))) i
  have c (k) : m.ρ.Maps n.ρ (n.j (x * m.basis k) i) := .of (m.frame, n.frame, z) (by simp) fun a p => by
    simp only [apart_prod] at p
    rw [← n.act p.2.1, (c a p.2.2).left_comm, e]; simp [m.act p.1, j_basis]
  rw [e, ← 𝒪.incl_apply, map_sum, Finset.mul_sum]
  exact Finset.sum_eq_zero fun k _ => by rw [𝒪.incl_apply, 𝒪.coe_mul, ← mul_assoc, ← (c k).gen.mul_proj v, mul_assoc, m.mem_cut.1 h, mul_zero]

theorem cut_mono (l : I ≤ J) (v : MeasurableSet V) : (m.cut V).ker ≤ (n.cut V).ker := fun f h => by
  simpa only [one_mul] using m.cut_mul n (x := 1) (by simpa) default (by simp) v h

theorem rk_cut (v : MeasurableSet V) : Rk ⊤ (m.cut V).ker = Fintype.card m.κ * m.ρ.measure V := by
  have : (m.cut V).range = .pi univ fun _ => (𝒪 E)ᵐᵒᵖ ∙ m.ρ.proj V := by
    ext r; simp only [Submodule.mem_pi, mem_univ, forall_const, Submodule.mem_span_singleton]
    refine ⟨by rintro ⟨f, rfl⟩ k; exact ⟨op (m.j f k), rfl⟩, fun h => ?_⟩
    choose c e using h
    exact (m.onto fun k => (c k).unop).imp fun f h => funext fun k => by simp [cut_apply, h, ← e, ← mul_assoc, (m.ρ.isProj_proj v).1]
  rw [LinearMap.ker, ← Rk.range_left, this, ← Submodule.pi_univ_bot, Rk.pi, ← Rk_span_field, Submodule.span_span_of_tower]
  simp [← img.eq_1, Act.rank_proj v]

end Model

variable (θ) in
def part (V : Set (Pt R)) (I : Sub ι E) : Sub ι E := ⨅ m : Model θ I, (m.cut V).ker

open Classical in
variable (θ) in
def meas (I : Sub ι E) : Measure (Pt R) := if h : Lat θ I then (Fintype.card h.out.some.κ : ℝ≥0∞) • h.out.some.ρ.measure else 0

instance : (meas θ I).Regular := by unfold meas; split; exacts [.smul (by simp), inferInstance]

theorem Model.part_eq (m : Model θ I) (v : MeasurableSet V) : part θ V I = (m.cut V).ker := (iInf_le _ m).antisymm (le_iInf fun n => m.cut_mono n le_rfl v)
theorem Model.mem_part (m : Model θ I) (v : MeasurableSet V) : f ∈ part θ V I ↔ ∀ k, m.ρ.proj V * m.j f k = 0 := by rw [m.part_eq v, m.mem_cut]
theorem le_part : I ≤ part θ V I := le_iInf fun m f h => m.mem_cut.2 (by simp [(m.ker f).2 h])

theorem Lat.rk_part (h : Lat θ I) (v : MeasurableSet V) : Rk ⊤ (part θ V I) = meas θ I V := by
  rw [h.out.some.part_eq v, Model.rk_cut _ v]; simp [meas, h]

theorem Model.meas_eq (m : Model θ I) : meas θ I = (Fintype.card m.κ : ℝ≥0∞) • m.ρ.measure := by
  ext V v; rw [← Lat.rk_part ⟨⟨m⟩⟩ v, m.part_eq v, m.rk_cut v]; rfl

namespace Lat
variable (h : Lat θ I)
include h

theorem part_mono (l : I ≤ J) (v : MeasurableSet V) : part θ V I ≤ part θ V J := le_iInf fun n => iInf_le_of_le h.out.some (Model.cut_mono _ n l v)

theorem mul_mem_part {x} (l : ∀ f ∈ I, x * f ∈ I) {γ : Type*} [MulAction 𝔖 γ] [Nominal γ] (z : γ) (c : ∀ a, a ⫫ z → Commute (θ a) x) (v : MeasurableSet V)
    (k : f ∈ part θ V I) : x * f ∈ part θ V I := by
  obtain ⟨w, p⟩ := exists_frame z
  rw [h.out.some.part_eq v] at k ⊢; exact Model.cut_mul _ _ l w (fun a k => c a (p.of_frame k)) v k

theorem part_anti (l : V ⊆ W) (v : MeasurableSet V) (w : MeasurableSet W) : part θ W I ≤ part θ V I := fun f k => by
  obtain ⟨⟨m⟩⟩ := h
  exact (m.mem_part v).2 fun i => by rw [← inter_eq_left.2 l, ← Act.proj_mul v w, mul_assoc, (m.mem_part w).1 k, mul_zero]

theorem part_union (v : MeasurableSet V) (w : MeasurableSet W) : part θ V I ⊓ part θ W I ≤ part θ (V ∪ W) I := fun f k => by
  have := h.part_anti sdiff_le (w.diff v) w k.2
  obtain ⟨⟨m⟩⟩ := h
  exact (m.mem_part (v.union w)).2 fun i => by
    rw [show V ∪ W = V ∪ W \ V by simp, ← Act.proj_add v (w.diff v) disjoint_sdiff_right, add_mul, (m.mem_part v).1 k.1, (m.mem_part (w.diff v)).1 this, add_zero]

theorem part_univ : part θ univ I = I := by
  obtain ⟨⟨m⟩⟩ := h
  exact le_antisymm (fun f k => (m.ker f).1 (funext fun i => 𝒪.ext (by simpa [← 𝒪.coe_mul, -𝒪.coe_inj] using (m.mem_part .univ).1 k i))) le_part

theorem part_compl (v : MeasurableSet V) : part θ V I ⊓ part θ Vᶜ I ≤ I := by simpa [h.part_univ] using h.part_union v v.compl
theorem meas_univ : meas θ I univ = Rk ⊤ I := by rw [← h.rk_part .univ, h.part_univ]
theorem rk_ne_top (l : I ≤ J) : Rk ⊤ J ≠ ∞ := Rk.ne_top_of_le (h.meas_univ ▸ measure_ne_top _ _) le_rfl l

theorem exists_frame : ∃ z : Frame, ∀ a, a ⫫ z → ∀ f ∈ I, θ a * f ∈ I := by
  obtain ⟨⟨m⟩⟩ := h
  exact ⟨m.frame, fun a p f k => (m.ker _).1 (funext fun i => by simp [m.act p, (m.ker f).2 k])⟩

protected theorem part (v : MeasurableSet V) : Lat θ (part θ V I) := by
  obtain ⟨m⟩ := h.out
  refine h.of_le le_part (m.part_eq v ▸ saturated_bot_pi_field.comap _) (m.frame, m.ρ) fun a p f k => (m.mem_part v).2 fun i => ?_
  rw [m.act (apart_prod.1 p).1, 𝒪.coe_mul, (Act.commute_proj v (apart_prod.1 p).2).left_comm, (m.mem_part v).1 k, mul_zero]

theorem meas_anti (k : Lat θ J) (l : I ≤ J) : meas θ J ≤ meas θ I := Measure.le_iff.2 fun V v => by
  rw [← h.rk_part v, ← k.rk_part v]; exact Rk.anti_right (h.part_mono l v)

theorem eq_of_rk (l : I ≤ J) (k : Rk ⊤ I ≤ Rk ⊤ J) : I = J := h.saturated.eq_of_le' l le_top k (h.rk_ne_top l)

theorem part_eq (k : Lat θ J) (l : I ≤ J) (v : MeasurableSet V) (e : meas θ I V ≤ meas θ J V) : part θ V I = part θ V J :=
  (h.part v).eq_of_rk (h.part_mono l v) (by rwa [h.rk_part v, k.rk_part v])

theorem part_self (v : MeasurableSet V) (e : meas θ I Vᶜ = 0) : part θ V I = I :=
  (h.eq_of_rk le_part (by rw [h.rk_part v, ← h.meas_univ, ← measure_add_measure_compl v, e, add_zero])).symm

theorem part_le (k : Lat θ J) (l : I ≤ J) (v : MeasurableSet V) (e : meas θ J Vᶜ = 0) : part θ V I ≤ J := (h.part_mono l v).trans (k.part_self v e).le

theorem meas_part (v : MeasurableSet V) : meas θ (part θ V I) = (meas θ I).restrict V := by
  have k := h.part v
  have e := Rk.sup_add_inf_right (X := part θ V I) (Y := part θ Vᶜ I) le_top
  rw [(h.part_compl v).antisymm (le_inf le_part le_part), h.rk_part v, h.rk_part v.compl, measure_add_measure_compl v, ← h.meas_univ] at e
  have z : meas θ (part θ V I) Vᶜ = 0 := by
    rw [← k.rk_part v.compl, ← le_zero_iff]
    exact (Rk.anti_right (sup_le le_part (h.part_mono le_part v.compl))).trans
      (ENNReal.le_of_add_le_add_right (measure_ne_top (meas θ I) univ) (by rw [e, zero_add]))
  refine Measure.eq_of_le_of_measure_univ_eq ?_ (by simp [k.meas_univ, h.rk_part v])
  rw [← Measure.restrict_eq_self_of_ae_mem (s := V) z]; exact Measure.restrict_mono le_rfl (h.meas_anti k le_part)

theorem part_eq_of_inf (v : MeasurableSet V) (l : part θ V I ≤ J) (k : J ⊓ part θ Vᶜ I ≤ I) : part θ V I = J := by
  refine (h.part v).eq_of_rk l (ENNReal.le_of_add_le_add_right (measure_ne_top (meas θ I) Vᶜ) ?_)
  rw [h.rk_part v, measure_add_measure_compl v, h.meas_univ, ← h.rk_part v.compl]
  exact (Rk.anti_right k).trans (Rk.inf_le_add ..)

theorem part_iInf {α : Type*} {J : α → Sub ι E} (k : ∀ i, Lat θ (J i)) (e : I = ⨅ i, J i) (v : MeasurableSet V) : part θ V I = ⨅ i, part θ V (J i) :=
  have l (i) : I ≤ J i := e ▸ iInf_le _ i
  h.part_eq_of_inf v (le_iInf fun i => h.part_mono (l i) v)
    ((le_iInf fun i => (inf_le_inf (iInf_le _ i) (h.part_mono (l i) v.compl)).trans ((k i).part_compl v)).trans e.ge)

theorem inf {J' : Sub ι E} (k : Lat θ J) (k' : Lat θ J') (l : I ≤ J ⊓ J') : Lat θ (J ⊓ J') := by
  obtain ⟨z, s⟩ := k.exists_frame
  obtain ⟨w, t⟩ := k'.exists_frame
  exact h.of_le l (k.saturated.inf k'.saturated) (z, w) fun a p f m => ⟨s a (apart_prod.1 p).1 f m.1, t a (apart_prod.1 p).2 f m.2⟩

end Lat

variable (θ) in
def stalk (p : Pt R) (I : Sub ι E) : Set (MvPowerSeries ι (𝒪 E)) := {f | ∃ V, IsOpen V ∧ p ∈ V ∧ f ∈ part θ V I}

theorem mem_stalk (h : f ∈ I) : f ∈ stalk θ p I := ⟨univ, isOpen_univ, trivial, le_part h⟩

namespace Lat

theorem stalk_mono (h : Lat θ I) (l : I ≤ J) : stalk θ p I ⊆ stalk θ p J := fun _ ⟨V, o, m, k⟩ => ⟨V, o, m, h.part_mono l o.measurableSet k⟩

theorem stalk_inf (l : Lat θ (I ⊓ J)) (h : Lat θ I) (k : Lat θ J) : f ∈ stalk θ p I → f ∈ stalk θ p J → f ∈ stalk θ p (I ⊓ J)
  | ⟨V, v, m, a⟩, ⟨W, w, n, b⟩ => ⟨_, v.inter w, ⟨m, n⟩, by
    have u := (v.inter w).measurableSet
    rw [l.part_iInf (J := fun b => bif b then I else J) (by simp [h, k]) (inf_eq_iInf ..) u, iInf_bool_eq]
    exact ⟨h.part_anti inter_subset_left u v.measurableSet a, k.part_anti inter_subset_right u w.measurableSet b⟩⟩

theorem mem_of_stalk (h : Lat θ I) (c : IsCompact V) (e : meas θ I Vᶜ = 0) (k : ∀ p ∈ V, f ∈ stalk θ p I) : f ∈ I := by
  obtain ⟨W, w, l, m⟩ : ∃ W, MeasurableSet W ∧ V ⊆ W ∧ f ∈ part θ W I := by
    refine c.induction_on ⟨∅, .empty, le_rfl, by simp [h.out.some.mem_part]⟩ (fun _ _ l ⟨W, w, s, m⟩ => ⟨W, w, l.trans s, m⟩)
      (fun _ _ ⟨_, v, s, m⟩ ⟨_, w, t, n⟩ => ⟨_, v.union w, union_subset_union s t, h.part_union v w ⟨m, n⟩⟩) fun p m => ?_
    obtain ⟨W, o, n, k⟩ := k p m
    exact ⟨W, mem_nhdsWithin_of_mem_nhds (o.mem_nhds n), W, o.measurableSet, le_rfl, k⟩
  rwa [h.part_self w (measure_mono_null (compl_subset_compl.2 l) e)] at m

end Lat
end QuaternionForms.Refine
