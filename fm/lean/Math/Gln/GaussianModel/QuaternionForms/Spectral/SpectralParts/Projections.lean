import Gln.GaussianModel.QuaternionForms.Spectral.SpectralParts.Borel

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Parts

variable {E E' R R' : Type} [VField E] [VField E'] [NRing R] [NRing R'] {γ : Type*} [MulAction 𝔖 γ] [Nominal γ] {z : γ}
  {ρ ρ' ρ'' τ : Act R (𝒪 E)} {a b : R} {s c : ℝ} {f : E} {V W : Set (Pt R)}

namespace Parts

theorem maps_smul {B : Type} [NRing B] {ρ τ : Act R B} {f} (m : ρ.Maps τ f) (g : 𝔖) : (g • ρ).Maps (g • τ) (g • f) :=
  let ⟨z, e⟩ := m.exists_frame
  ⟨by simp [Act.smul_apply, ← smul_mul', m.left], g • z, fun a p => by
    simp only [Act.smul_apply, ← smul_mul', e (g⁻¹ • a) (by simpa using p.smul g⁻¹)]⟩

theorem isSummandQuotient_smul (d : ρ.IsSummandQuotient ρ' ρ'') (g : 𝔖) : (g • ρ).IsSummandQuotient (g • ρ') (g • ρ'') :=
  ⟨by simp [Act.smul_apply, ← d.add], by simpa [Act.smul_apply] using maps_smul d.sub g, by simpa [Act.smul_apply] using maps_smul d.quot g⟩

theorem eq_zero (m : ρ.gen.Maps τ.gen f) (h : ρ.measure Vᶜ = 0) (k : τ.measure V = 0) : f = 0 := by simpa [Measure.real, h, k] using rank_le m V

def IsSpectrallySupportedOn (ρ : Act R (𝒪 E)) (V : Set (Pt R)) (f : E) : Prop := ∃ (τ : Act R (𝒪 E)) (u : E), τ.gen.Maps ρ.gen u ∧ τ.measure Vᶜ = 0 ∧ u ∣ f

theorem IsSpectrallySupportedOn.map {h : E} (m : ρ.gen.Maps τ.gen h) : IsSpectrallySupportedOn ρ V f → IsSpectrallySupportedOn τ V (h * f) := fun ⟨σ, _, n, k, d⟩ => ⟨σ, _, m.mul n, k, mul_dvd_mul_left h d⟩

theorem on_iff_sub (d : ρ.IsSummandQuotient ρ' ρ'') (h : ρ'.measure Vᶜ = 0) (k : ρ''.measure V = 0) : IsSpectrallySupportedOn ρ V f ↔ (ρ' 1 : E) ∣ f :=
  ⟨fun ⟨_, _, m, z, u⟩ => (unit_dvd.2 ((quot_mul_eq_zero d m.left).1 (eq_zero (d.quot.gen.mul m) z k))).trans u, (⟨_, _, d.sub.gen, h, ·⟩)⟩

theorem rank_sub (d : ρ.IsSummandQuotient ρ' ρ'') (h : ρ'.measure Vᶜ = 0) (k : ρ''.measure V = 0) : ‖(ρ' 1 : E)‖ = ρ.measure.real V := by
  simp [← real_univ, Measure.real, d.measure, k, measure_of_measure_compl_eq_zero h]

variable [VComplete E]

theorem exists_proj (ρ : Act R (𝒪 E)) (m : MeasurableSet V) : ∃ p, ρ.IsProj V p ∧ IsSpectrallySupportedOn ρ V p ∧ IsSpectrallySupportedOn ρ Vᶜ (ρ 1 - p) := by
  obtain ⟨ρ', ρ'', d, h, k⟩ := exists_exact ρ m
  obtain ⟨τ', τ'', D, H, K⟩ := exists_exact ρ m.compl
  have l : ρ.measure.real V ≤ ‖(τ'' 1 * ρ' 1 : E)‖ := by
    simpa [Measure.real, d.measure, k, compl_compl V ▸ H] using real_le D d.sub.gen V
  obtain ⟨x, X⟩ := exists_mul_of_rank ((rank_sub d h k).trans_le l)
  obtain ⟨y, Y⟩ := mul_dvd_of_rank <| l.trans' <| by
    simp [← real_univ, Measure.real, D.measure, compl_compl V ▸ H, measure_of_measure_compl_eq_zero K]
  have e : x * τ'' 1 = ρ' 1 * y := by rw [Y, ← mul_assoc, ← X]
  refine ⟨x * τ'' 1, ⟨by rw [mul_assoc, maps_right D.quot.gen], fun τ f n => ⟨fun z => ?_, fun z => ?_⟩⟩, (on_iff_sub d h k).2 ⟨y, e⟩, ?_⟩
  · obtain ⟨u, rfl⟩ := (on_iff_sub d h k).1 ⟨τ, f, n, z, dvd_rfl⟩
    rw [← mul_assoc, mul_assoc x, ← X]
  · rw [mul_assoc, eq_zero (D.quot.gen.mul n) (by simpa) K, mul_zero]
  · rw [on_iff_sub D H K, unit_dvd, e, ← quot_mul_eq_zero D (by simp [mul_sub, ← mul_assoc, maps_left d.sub.gen]), mul_sub, ← mul_assoc, ← Y,
      maps_right D.quot.gen, sub_self]

theorem _root_.QuaternionForms.Act.isProj_proj (ρ : Act R (𝒪 E)) (m : MeasurableSet V) : ρ.IsProj V (ρ.proj V) := by
  have := (exists_proj ρ m).imp fun _ => And.left
  simpa [Act.proj, this] using this.choose_spec

theorem IsSpectrallySupportedOn.fixed (m : MeasurableSet V) : IsSpectrallySupportedOn ρ V f → ρ.proj V * f = f :=
  fun ⟨τ, u, n, z, _, e⟩ => by rw [e, ← mul_assoc, ((ρ.isProj_proj m).2 τ u n).1 z]

theorem IsSpectrallySupportedOn.killed (m : MeasurableSet V) : IsSpectrallySupportedOn ρ Vᶜ f → ρ.proj V * f = 0 :=
  fun ⟨τ, u, n, z, _, e⟩ => by rw [e, ← mul_assoc, ((ρ.isProj_proj m).2 τ u n).2 (by simpa using z), zero_mul]

theorem proj_eq (m : MeasurableSet V) (h : IsSpectrallySupportedOn ρ V f) (k : IsSpectrallySupportedOn ρ Vᶜ (ρ 1 - f)) : ρ.proj V = f := by
  simpa [mul_sub, h.fixed m, (ρ.isProj_proj m).1, sub_eq_zero] using k.killed m

theorem on_proj (ρ : Act R (𝒪 E)) (m : MeasurableSet V) : IsSpectrallySupportedOn ρ V (ρ.proj V) := let ⟨_, _, h, k⟩ := exists_proj ρ m; proj_eq m h k ▸ h

theorem _root_.QuaternionForms.Act.proj_compl (m : MeasurableSet V) : ρ.proj Vᶜ = ρ 1 - ρ.proj V :=
  let ⟨_, _, h, k⟩ := exists_proj ρ m; proj_eq m h k ▸ proj_eq m.compl k (by simpa)

theorem proj_eq_map {τ : Act R' (𝒪 E')} [VComplete E'] {W} (j : E' →+ E) (m : MeasurableSet V) (n : MeasurableSet W) (o : j (τ 1) = ρ 1)
    (h : ∀ f, IsSpectrallySupportedOn τ W f → IsSpectrallySupportedOn ρ V (j f)) (k : ∀ f, IsSpectrallySupportedOn τ Wᶜ f → IsSpectrallySupportedOn ρ Vᶜ (j f)) : ρ.proj V = j (τ.proj W) :=
  proj_eq m (h _ (on_proj τ n)) (by simpa [Act.proj_compl n, o] using k _ (on_proj τ n.compl))

theorem IsSpectrallySupportedOn.mono (h : IsSpectrallySupportedOn ρ V f) (m : MeasurableSet V) (l : ∀ᵐ x ∂ρ.measure, x ∈ V → x ∈ W) : IsSpectrallySupportedOn ρ W f := by
  obtain ⟨ρ', ρ'', d, H, K⟩ := exists_exact ρ m
  rw [d.measure, ae_add_measure_iff] at l
  exact ⟨ρ', _, d.sub.gen, mp_mem (mem_ae_iff.2 H) l.1, (on_iff_sub d H K).1 h⟩

end Parts

namespace Act

section
variable [VComplete E]

set_option linter.unusedSectionVars false in
theorem exists_part (m : MeasurableSet V) (p : ρ ⫫ z) : ∃ ρ' ρ'', ρ.IsSummandQuotient ρ' ρ'' ∧ ρ'.measure = ρ.measure.restrict V ∧
    ρ''.measure = ρ.measure.restrict Vᶜ ∧ ρ.proj V * ρ' 1 = ρ' 1 ∧ ρ' 1 * ρ.proj V = ρ.proj V ∧ ρ' ⫫ z ∧ ρ'' ⫫ z := by
  obtain ⟨ρ', ρ'', d, h, k⟩ := exists_exact ρ m
  obtain ⟨g, e, q⟩ := p.exists_copy (ρ', ρ'')
  replace d := e ▸ isSummandQuotient_smul d g
  rw [← measure_smul g] at h k
  refine ⟨_, _, d, ?_, ?_, ((on_iff_sub d h k).2 dvd_rfl).fixed m, unit_dvd.1 ((on_iff_sub d h k).1 (on_proj ρ m)), prod_apart.1 q⟩
  · rw [d.measure, Measure.restrict_add, Measure.restrict_eq_zero.2 k, add_zero, Measure.restrict_eq_self_of_ae_mem h]
  · rw [d.measure, Measure.restrict_add, Measure.restrict_eq_zero.2 h, zero_add, Measure.restrict_eq_self_of_ae_mem (s := Vᶜ) (compl_mem_ae_iff.2 k)]

@[simp] theorem proj_univ : ρ.proj univ = ρ 1 := (ρ.isProj_proj .univ).1.symm.trans (IsSpectrallySupportedOn.fixed .univ ⟨ρ, _, .refl _, by simp, dvd_rfl⟩)
@[simp] theorem proj_empty : ρ.proj ∅ = 0 := by simpa using ρ.proj_compl .univ

theorem Maps.mul_proj (h : ρ.gen.Maps τ.gen f) (m : MeasurableSet V) : f * ρ.proj V = τ.proj V * f := .symm <| by
  simpa [proj_compl m, mul_sub, maps_right h, ((on_proj ρ m).map h).fixed m, sub_eq_zero] using ((on_proj ρ m.compl).map h).killed m

theorem proj_mul (m : MeasurableSet V) (n : MeasurableSet W) : ρ.proj V * ρ.proj W = ρ.proj (V ∩ W) := by
  obtain ⟨τ, u, h, k, y, e⟩ := on_proj ρ n
  have : τ.proj (V ∩ W) = τ.proj V := proj_eq_map (.id E) (m.inter n) m rfl
    (fun _ o => o.mono m (Eventually.mono k fun _ i j => ⟨j, i⟩)) fun _ o => o.mono m.compl (.of_forall fun _ => mt And.left)
  have z := ((on_proj ρ n.compl).mono (W := (V ∩ W)ᶜ) n.compl (.of_forall fun _ => mt And.right)).killed (m.inter n)
  rw [proj_compl n, mul_sub, (ρ.isProj_proj (m.inter n)).1, sub_eq_zero] at z
  rw [z, e, ← mul_assoc, ← mul_assoc, ← h.mul_proj m, ← h.mul_proj (m.inter n), this]

theorem proj_add (m : MeasurableSet V) (n : MeasurableSet W) (d : Disjoint V W) : ρ.proj V + ρ.proj W = ρ.proj (V ∪ W) := by
  have := ρ.proj_mul (m.union n) m.compl
  rw [proj_compl m, mul_sub, (ρ.isProj_proj (m.union n)).1, proj_mul (m.union n) m, union_inter_cancel_left, ← sdiff_eq, union_sdiff_left,
    d.sdiff_eq_right] at this
  rw [← this, add_sub_cancel]

theorem rank_proj (m : MeasurableSet V) : ‖ρ.proj V‖ = ρ.measure.real V := by
  obtain ⟨ρ', ρ'', d, h, k⟩ := exists_exact ρ m
  exact rank_sub d h k ▸ (rank_le_of_dvd ((on_iff_sub d h k).1 (on_proj ρ m))).antisymm (rank_le_of_dvd ⟨_, (((on_iff_sub d h k).2 dvd_rfl).fixed m).symm⟩)

theorem proj_congr (m : MeasurableSet V) (n : MeasurableSet W) (e : ∀ᵐ x ∂ρ.measure, x ∈ V ↔ x ∈ W) : ρ.proj V = ρ.proj W :=
  proj_eq_map (.id E) m n rfl (fun _ o => o.mono n (e.mono fun _ => Iff.mpr)) fun _ o => o.mono n.compl (e.mono fun _ i => mt i.1)

theorem smul_proj (m : MeasurableSet V) (g : 𝔖) : g • ρ.proj V = (g • ρ).proj V :=
  have h {V} (f) : IsSpectrallySupportedOn ρ V f → IsSpectrallySupportedOn (g • ρ) V (g • f) := fun ⟨τ, u, n, k, y, e⟩ => ⟨g • τ, _, maps_smul n g, by simpa, g • y, by simp [e]⟩
  (proj_eq_map (DistribSMul.toAddMonoidHom E g) m m (by simp [smul_apply]) h h).symm

set_option linter.unusedSectionVars false in
theorem proj_apart (m : MeasurableSet V) (p : ρ ⫫ z) : ρ.proj V ⫫ z := p.of fun g e => by rw [smul_proj m, e]

theorem commute_proj (m : MeasurableSet V) (p : a ⫫ ρ) : Commute (ρ.proj V) (ρ a) :=
  have _ := p
  Eq.symm <| Maps.mul_proj (.of a (by simp) fun b q => by simp only [gen_apply, ← 𝒪.coe_mul, ← map_mul, q.comm.eq]) m

theorem Maps.range_eq_proj (h : τ.gen.Maps ρ.gen f) (r : ‖(τ 1 : E)‖ ≤ ‖f‖) (m : MeasurableSet V) :
    τ.measure = ρ.measure.restrict V ↔ f ∣ ρ.proj V ∧ ρ.proj V ∣ f := by
  refine ⟨fun e => ?_, fun ⟨u, w⟩ => ?_⟩
  · have d : ρ.proj V ∣ f := ⟨f, (IsSpectrallySupportedOn.fixed m ⟨τ, f, h, by simp [e, m], dvd_rfl⟩).symm⟩
    exact ⟨dvd_of_rank d (by simpa [rank_proj m, ← real_univ, e] using r), d⟩
  · obtain ⟨ρ', ρ'', d, e, -, p, q, -⟩ := ρ.exists_part m apart_unit
    exact e ▸ (d.gen.maps_sub h ((unit_dvd.2 q).trans w)).measure_eq r (rank_le_of_dvd (u.trans ⟨_, p.symm⟩))

theorem proj_comap {τ : Act R' (𝒪 E)} {φ : R →ᵣ R'} (e : ∀ a, a ⫫ z → ρ a = τ (φ a)) (m : MeasurableSet V) :
    ρ.proj V = τ.proj (Pt.comap φ ⁻¹' V) :=
  have h {V} (m : MeasurableSet V) (f) : IsSpectrallySupportedOn τ (Pt.comap φ ⁻¹' V) f → IsSpectrallySupportedOn ρ V f := fun ⟨σ, u, n, k, d⟩ =>
    ⟨σ.comp φ.toAct, u, maps_congr (τ := τ.comp φ.toAct) (n.pull φ) e, by rwa [measure_comp_toAct, Measure.map_apply (by fun_prop) m.compl], d⟩
  proj_eq_map (.id E) m (Pt.measurable_comap φ m) (by simp [e 1 one_apart]) (h m) (h m.compl)

theorem map_proj [VComplete E'] (j : E →ᵥ E') (m : MeasurableSet V) : j (ρ.proj V) = (j.int.toAct.comp ρ).proj V :=
  have h {V} (f) : IsSpectrallySupportedOn ρ V f → IsSpectrallySupportedOn (j.int.toAct.comp ρ) V (j f) := fun ⟨τ, u, n, k, d⟩ =>
    ⟨j.int.toAct.comp τ, j u, n.push j.toNHom.toAct, by simpa, map_dvd j d⟩
  (proj_eq_map (j : E →+ E') m m rfl h h).symm

theorem proj_rescale [VComplete E'] {j : E →ₒ E'} {y : 𝒪 E →ᵣ 𝒪 E'} (p : 0 < c) (i : ∀ a, (y a : E') = j a) (e : ∀ s a, rks s (j a) = rks (s / c) a)
    (m : MeasurableSet V) : (y.toAct.comp ρ).proj V = j (ρ.proj (Pt.scale c ⁻¹' V)) :=
  have G (τ : Act R (𝒪 E)) : (y.toAct.comp τ).gen = j.toNHom.toAct.comp τ.gen := ext fun _ => i _
  have M := (Pt.continuous_scale (R := R) p).measurable
  have h {V} (m : MeasurableSet V) (f) : IsSpectrallySupportedOn ρ (Pt.scale c ⁻¹' V) f → IsSpectrallySupportedOn (y.toAct.comp ρ) V (j f) := fun ⟨τ, u, n, k, d⟩ =>
    ⟨y.toAct.comp τ, j u, by rw [G, G]; exact n.push _, by rwa [measure_rescale p (by simp [i, e]), Measure.map_apply M m.compl], map_dvd j d⟩
  proj_eq_map (j : E →+ E') m (M m) (i _).symm (h m) (h m.compl)

end

theorem ae_len_le (p : a ⫫ ρ) (q : b ⫫ ρ) (d : ρ b ∣ ρ a) : ∀ᵐ x ∂ρ.measure, x.len b ≤ x.len a := by
  obtain ⟨E', _, _, j, -⟩ := exists_scalars E
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (by fun_prop) fun V m _ => ?_
  have P : j.int.toAct.comp ρ ⫫ (a, b) := by apart
  obtain ⟨u, e⟩ : j.int.toAct.comp ρ b ∣ j.int.toAct.comp ρ a := map_dvd j.int d
  obtain ⟨_, τ, D, -, k, -, -, -, Q⟩ := exists_part m.compl P
  rw [compl_compl] at k
  simp only [apart_prod] at P Q
  rw [← measure_int_comp j, ← k, ← len_pad Q.1.symm, ← len_pad Q.2.symm]
  refine len_le_of_rks fun s o => ?_
  have : (τ a : E') = τ b * u := by rw [← Parts.quot_apply D P.1.symm Q.1.symm, e, 𝒪.coe_mul, ← mul_assoc, Parts.quot_apply D P.2.symm Q.2.symm]
  linarith [this ▸ rks_mul_int_le u.v_nonneg s (τ b), one_sub_rks_pad (ρ := τ) (a := a) o.le, one_sub_rks_pad (ρ := τ) (a := b) o.le]

end Act
end QuaternionForms
