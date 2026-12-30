import Gln.GaussianModel.QuaternionForms.Ramification.LocalFields.TateLemma

noncomputable section
namespace QuaternionForms.Local.Fields
open WeilGroup MulAction Subgroup PadicAbsoluteGaloisGroup Filter
open scoped Topology
variable {p : ℕ} [hp : Fact p.Prime] {x y π : PadicAlgCl p} {v w : WeilGroup p} {H J K : Subgroup (WeilGroup p)} {b i r s t : ℝ}
  {L : IntermediateField ℚ_[p] (PadicAlgCl p)}

theorem mem_lower (u : Uniformiser L π) (m : w ∈ 𝕀) : gal w ∈ lower L r ↔ ‖w • π - π‖ ≤ ‖π‖ ^ (r + 1) := by
  rw [← u.primeNorm]
  exact ⟨fun h => h π u.mem u.lt.le, fun h x a b => (u.move_le (fun _ _ h => h.inertia m) a b).trans h⟩

theorem herbrand_eq [FiniteDimensional ℚ_[p] L] (u : Uniformiser L π) (v : Uniformiser (fixed (inertiaOf L)) π) (pos : 0 ≤ s) :
    herbrand L s = phi π (s + 1) - 1 := by
  suffices ∀ r, ((lower L r).relIndex (lower L 0) : ℝ)⁻¹ = share π (r + 1) by
    simp only [herbrand, this, intervalIntegral.integral_comp_add_right, zero_add]
    exact (intervalIntegral.integral_interval_sub_left (a := 0) u.share_anti.intervalIntegrable u.share_anti.intervalIntegrable).symm.trans
      (congrArg _ (u.phi_start le_rfl))
  intro r
  have j := inertial L
  have c : close π (r + 1) = conj ((lower L r).comap gal ⊓ 𝕀) π := by
    ext y; simp only [close, Finset.mem_filter, mem_conj, Subgroup.mem_inf, Subgroup.mem_comap]
    have := @mem_lower p _ π (r := r) (L := L) (u := u); grind
  have le : inertiaOf L ≤ (lower L r).comap gal ⊓ 𝕀 := fun w m =>
    ⟨(mem_lower u m.2).2 (by simp [mem_fixed.1 v.mem w m]; positivity), m.2⟩
  rw [← relIndex_eq_of_cosets (H := (𝕀).map gal), ← relIndex_comap, share, c, j.card_conj v le_rfl,
    ← relIndex_mul_relIndex _ _ _ le inf_le_right, inf_relIndex_right, ← j.card_conj v inf_le_right, Nat.cast_mul,
    div_mul_cancel_left₀ card_conj_pos.ne']
  · rintro - ⟨w, m, rfl⟩; exact (mem_lower u m).2 (sub_le (by simp) (by simp))
  intro σ h
  obtain ⟨w, m, e⟩ := exists_inertia_eq (M := L) (σ := σ) fun x a b => (h x a b).trans_lt (by simpa [u.primeNorm] using u.lt)
  exact ⟨gal w, ⟨w, m, rfl⟩, fun x m _ => by simp [← e x m, u.primeNorm]; positivity⟩

theorem forall_lower [FiniteDimensional ℚ_[p] L] (u : Uniformiser L π) (v : Uniformiser (fixed (inertiaOf L)) π) (m : w ∈ 𝕀) :
    (∀ r ≥ 0, herbrand L r ≤ t - 1 → gal w ∈ lower L r) ↔ depth π w ≤ (p : ℝ) ^ (-t) := by
  obtain ⟨i, rfl⟩ := u.phi_surjective t
  simp +contextual only [ge_iff_le, herbrand_eq u v, sub_le_sub_iff_right, u.phi_strictMono.le_iff_le, mem_lower u m, depth_le_iff (inertial L) v]
  refine ⟨fun h => ?_, fun h r _ l => h.trans (u.rpow_le_iff.2 l)⟩
  obtain l | l := le_total i 1
  exacts [(sub_le (by simp) (by simp)).trans (u.rpow_le_iff.2 l), by simpa [l] using h (i - 1)]

theorem mem_ram : w ∈ ramificationGroup p t ↔ w ∈ 𝕀 ∧ ∀ J π, Inertial J → Uniformiser (fixed J) π → depth π w ≤ (p : ℝ) ^ (-t) := by
  simp only [ramificationGroup, upper, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_iInf]
  refine and_congr_right fun m => ⟨fun h J π j u => ?_, fun h L _ _ => ?_⟩
  · let L := FiniteGaloisIntermediateField.adjoin ℚ_[p] {π}
    obtain ⟨x, a, b⟩ := exists_uniformiser L.toIntermediateField
    refine (depth_le j u (inertial _) (fun w k => ?_) b m).trans ((forall_lower a b m).1 (h _ inferInstance inferInstance))
    exact (j.smul_eq_iff u k.2).1 ((mem_inertiaOf.1 k).1 _ (FiniteGaloisIntermediateField.subset_adjoin _ _ rfl))
  · obtain ⟨x, a, b⟩ := exists_uniformiser L
    exact (forall_lower a b m).2 (h _ _ (inertial L) b)

theorem ram_start (l : t ≤ 1) : ramificationGroup p t = 𝕀 := le_antisymm inf_le_left fun w m => mem_ram.2 ⟨m, fun J π j u => by
  rw [← u.phi_start l, depth_le_iff j u]; exact (sub_le (by simp) (by simp)).trans (u.rpow_le_iff.2 l)⟩

theorem ram_zero : ramificationGroup p 0 = 𝕀 := ram_start zero_le_one
theorem Inertial.le_ram (j : Inertial J) : J ≤ ramificationGroup p 0 := j.le.trans ram_zero.ge

theorem isClosed_smul (x : 𝕂) (P : 𝕂 → Prop) : IsClosed {w : 𝕎 | P (w • x)} := (isClosed_apply x P).preimage continuous_gal

instance _root_.QuaternionForms.Local.normal_ram (s : ℝ) : (ramificationGroup p s).Normal := by
  suffices (upper p (s - 1)).Normal from normal_inf_normal _ _
  refine ⟨fun σ m τ => ?_⟩
  simp only [upper, Subgroup.mem_iInf] at m ⊢
  intro L a b r c d x e l
  rw [← PadicAbsoluteGaloisGroup.norm_apply τ.symm]
  simpa using m L a b r c d (τ.symm x) (IntermediateField.normal_iff_forall_map_le'.1 b.to_normal τ.symm ⟨x, e, rfl⟩) (by simpa)

variable (p) in
theorem _root_.QuaternionForms.Local.isFiltration_ram : IsFiltration (ramificationGroup p) where
  anti r s l w m := mem_ram.2 ⟨m.1, fun J π j u => ((mem_ram.1 m).2 J π j u).trans (Real.rpow_le_rpow_of_exponent_le one_lt_p.le (neg_le_neg l))⟩
  start l := by rw [ram_start l, ram_zero]
  isOpen := by rw [ram_zero]; exact isOpen_inertia
  compact s := by
    rw [show (ramificationGroup p s : Set 𝕎) = ↑𝕀 ∩ {w | _} from Set.ext fun _ => mem_ram]
    refine isCompact_inertia.inter_right ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun π => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_smul π (gauss 𝕀 π ‖· - π‖ ≤ _)
  normal _ := le_normalizer_of_normal
  left {s w} h := mem_ram.2 ⟨(h _ (sub_one_lt s)).1, fun J π j u => ge_of_tendsto (x := 𝓝[<] s)
    ((Real.continuous_const_rpow p_pos.ne').comp continuous_neg).continuousWithinAt
    (eventually_nhdsWithin_of_forall fun r l => (mem_ram.1 (h r l)).2 J π j u)⟩
  eq_one {w} h := gal_injective <| AlgEquiv.ext fun x => by
    have j := inertial_top.adjoin x
    obtain ⟨π, u⟩ := j.exists_uniformiser
    refine ((j.smul_eq_iff u (h 0).1).1 (by_contra fun ne => ?_)).1
    obtain ⟨r, e⟩ := u.exists_rpow (norm_sub_pos_iff.2 ne)
    have := (depth_le_iff j u).1 ((mem_ram.1 (h (phi π (r + 1)))).2 _ _ j u)
    rw [e, u.rpow_le_iff] at this; linarith

namespace Inertial
variable (j : Inertial J)
include j

theorem filtration : IsFiltration (up (ramificationGroup p) J) := (isFiltration_ram p).up j.isOpen j.le_ram
theorem up_zero : up (ramificationGroup p) J 0 = J := (isFiltration_ram p).up_zero j.isOpen j.le_ram

variable (u : Uniformiser (fixed J) π)
include u

theorem conj_ram (i) : conj (ramificationGroup p (phi π i)) π = close π i := by
  ext y; simp only [close, Finset.mem_filter, mem_conj]
  refine ⟨fun ⟨w, m, e⟩ => ⟨⟨w, m.1, e⟩, e ▸ (depth_le_iff j u).1 ((mem_ram.1 m).2 _ _ j u)⟩, ?_⟩
  rintro ⟨⟨w, m, rfl⟩, l⟩
  let ι := {z : Subgroup 𝕎 × 𝕂 // Inertial z.1 ∧ Uniformiser (fixed z.1) z.2}
  have : Nonempty ι := ⟨⟨(J, π), j, u⟩⟩
  let C (z : ι) := {g : 𝕎 | g • π = w • π} ∩ {g | depth z.1.2 g ≤ (p : ℝ) ^ (-phi π i)}
  have c (z) : IsClosed (C z) := (isClosed_smul π (· = _)).inter (isClosed_smul z.1.2 (gauss 𝕀 _ ‖· - _‖ ≤ _))
  obtain ⟨g, h⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun z => ↑𝕀 ∩ C z) (fun a b => by
      have k := b.2.1.inf a.2.1.isOpen
      obtain ⟨x, v⟩ := k.exists_uniformiser
      exact ⟨⟨(_, x), k, v⟩, fun g h => ⟨h.1, h.2.1, (depth_le a.2.1 a.2.2 k inf_le_left v h.1).trans h.2.2⟩,
        fun g h => ⟨h.1, h.2.1, (depth_le b.2.1 b.2.2 k inf_le_right v h.1).trans h.2.2⟩⟩) (fun a => by
      have k := j.inf a.2.1.isOpen
      obtain ⟨x, v⟩ := k.exists_uniformiser
      obtain ⟨g, h, e⟩ := exists_depth_eq j u k inf_le_right v m
      have m := mul_mem m (j.le h)
      exact ⟨w * g, m, by simp [mul_smul, mem_fixed.1 u.mem g h], (depth_le a.2.1 a.2.2 k inf_le_left v m).trans (e ▸ (depth_le_iff j u).2 l)⟩)
    (fun z => isCompact_inertia.inter_right (c z)) fun z => (isClosed_of_isOpen _ isOpen_inertia).inter (c z)
  rw [Set.mem_iInter] at h
  exact ⟨g, mem_ram.2 ⟨(h this.some).1, fun K x k v => (h ⟨(K, x), k, v⟩).2.2⟩, (h this.some).2.1⟩

omit u in
theorem slope_eq (r) : ((ramificationGroup p r ⊔ J).relIndex (ramificationGroup p 0) : ℝ) = J.relIndex 𝕀 / J.relIndex (ramificationGroup p r) := by
  rw [← ram_zero, ← (isFiltration_ram p).index_mul j.le_ram r, Nat.cast_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 ((isFiltration_ram p).index_ne j.isOpen r))]

theorem psi_phi (i) : psi (ramificationGroup p) J (phi π i) = i := by
  have f := isFiltration_ram p
  have m := f.slope_mono j.isOpen
  have := MeasureTheory.integral_eq_of_hasDerivAt_off_countable (psi (ramificationGroup p) J ∘ phi π) (fun _ => 1) (a := 0) (b := i)
    (u.share_anti.countable_not_continuousAt.union (m.countable_not_continuousAt.preimage u.phi_strictMono.injective))
    ((f.continuous_psi j.isOpen).comp u.continuous_phi).continuousOn (fun r h => ?_) intervalIntegrable_const
  · simpa [u.phi_start zero_le_one] using this.symm
  refine ((intervalIntegral.integral_hasDerivAt_right (a := 0) m.intervalIntegrable m.measurable.stronglyMeasurable.stronglyMeasurableAtFilter
    (not_not.1 (not_or.1 h.2).2)).comp r (intervalIntegral.integral_hasDerivAt_right (a := 0) u.share_anti.intervalIntegrable
    u.share_anti.measurable.stronglyMeasurable.stronglyMeasurableAtFilter (not_not.1 (not_or.1 h.2).1))).congr_deriv ?_
  rw [j.slope_eq, ← j.card_conj u le_rfl, ← j.card_conj u (H := ramificationGroup p _) inf_le_left, j.conj_ram u, ← inv_div]
  exact inv_mul_cancel₀ ((inv_pos.2 card_conj_pos).trans_le le_share).ne'

theorem exists_ram_smul (m : w ∈ 𝕀) : (∃ g ∈ ramificationGroup p t, g • π = w • π) ↔ ‖w • π - π‖ ≤ ‖π‖ ^ psi (ramificationGroup p) J t := by
  obtain ⟨i, rfl⟩ := u.phi_surjective t
  rw [← mem_conj, j.conj_ram u, j.psi_phi u, close, Finset.mem_filter, and_iff_right (smul_mem_conj m _ self_mem_conj)]

theorem rpow_psi (t) : ‖π‖ ^ psi (ramificationGroup p) J t = (p : ℝ) ^ (-∫ r in 0..t, (J.relIndex (ramificationGroup p r) : ℝ)⁻¹) := by
  rw [Real.rpow_neg_eq_inv_rpow, ← norm_p, ← j.pow_index u, ← Real.rpow_natCast_mul u.pos.le]
  simp only [psi, j.slope_eq, div_eq_mul_inv, intervalIntegral.integral_const_mul]

theorem mem_up_sup (h : Inertial H) (le : J ≤ H) (m : w ∈ H) : w ∈ up (ramificationGroup p) H t ⊔ J ↔ ‖w • π - π‖ ≤ ‖π‖ ^ psi (up (ramificationGroup p) H) J t := by
  have f := isFiltration_ram p
  obtain ⟨s, rfl⟩ := f.psi_surjective h.isOpen t
  rw [h.filtration.mem_sup (le.trans h.up_zero.ge), f.psi_psi h.isOpen h.le_ram j.isOpen le, f.up_psi h.isOpen, ← j.exists_ram_smul u (h.le m)]
  refine ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b.2, by rw [← e, mul_smul, mem_fixed.1 u.mem c d]⟩, fun ⟨g, a, e⟩ => ?_⟩
  have k := (j.smul_eq_iff u (mul_mem ((𝕀).inv_mem a.1) (h.le m))).1 (by rw [mul_smul, ← e, inv_smul_smul])
  exact ⟨g, ⟨by simpa using mul_mem m (inv_mem (le k)), a⟩, _, k, by simp⟩

theorem oneBreak_iff (h : Inertial H) (le : J ≤ H) : OneBreak (up (ramificationGroup p) H) J b ↔ ∀ w ∈ H, w ∉ J → ‖w • π - π‖ = ‖π‖ ^ b := by
  have f := h.filtration
  constructor
  · intro k w m n
    obtain ⟨r, e⟩ := u.exists_rpow (norm_sub_pos_iff.2 (mt (j.smul_eq_iff u (h.le m)).1 n))
    obtain ⟨s, rfl⟩ := f.psi_surjective j.isOpen r
    have a (t) := j.mem_up_sup u h le m (t := t)
    simp only [e, u.rpow_le_iff, (f.psi_strictMono j.isOpen).le_iff_le] at a
    obtain rfl : b = s := ((a b).1 (by rwa [k.sup, h.up_zero])).eq_of_not_lt fun l => n (sup_le (k.below s l) le_rfl ((a s).2 le_rfl))
    rw [e, k.psi_low f le_rfl]
  intro k
  obtain ⟨s, e⟩ := f.psi_surjective j.isOpen b
  have sup : up (ramificationGroup p) H s ⊔ J = up (ramificationGroup p) H 0 := ((sup_le up_le le).antisymm fun w m =>
    by_cases (p := w ∈ J) mem_sup_right fun n => (j.mem_up_sup u h le m).2 (by rw [e, k w m n])).trans h.up_zero.symm
  obtain rfl := (f.psi_eq_self sup.ge).symm.trans e
  refine ⟨j.isOpen, sup, fun r l w m => by_contra fun n => (f.psi_strictMono j.isOpen l).not_ge ?_⟩
  rw [e, ← u.rpow_le_iff, ← k w (up_le m) n]; exact (j.mem_up_sup u h le (up_le m)).1 (mem_sup_left m)

end Inertial

theorem _root_.QuaternionForms.Local.exists_ram_iff (M : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] M] (σ : PadicAbsoluteGaloisGroup p) {t : ℝ} (pos : 0 < t) :
    (∃ w ∈ ramificationGroup p t, ∀ x ∈ M, gal w x = σ x) ↔
      ∀ x ∈ M, ‖x‖ ≤ 1 → ‖σ x - x‖ ≤ (p : ℝ) ^ (-∫ r in 0..t, ((M.fixingSubgroup.comap gal).relIndex (ramificationGroup p r) : ℝ)⁻¹) := by
  obtain ⟨π, u, v⟩ := exists_uniformiser M
  have j := inertial M
  have e (r) : (M.fixingSubgroup.comap gal).relIndex (ramificationGroup p r) = (inertiaOf M).relIndex (ramificationGroup p r) :=
    congrArg index (Subgroup.ext fun w => (and_iff_left w.2.1).symm)
  simp only [e, ← j.rpow_psi v]
  refine ⟨fun ⟨w, m, e⟩ x a b => e x a ▸ (j.move_le v m.1 (le_fixed a) b).trans ((j.exists_ram_smul v m.1).1 ⟨w, m, rfl⟩), fun h => ?_⟩
  obtain ⟨w, m, e⟩ := exists_inertia_eq (M := M) (σ := σ) fun x a b =>
    (h x a b).trans_lt (Real.rpow_lt_one u.pos.le u.lt (pos.trans_le ((isFiltration_ram p).le_psi j.isOpen pos.le)))
  obtain ⟨g, a, b⟩ := (j.exists_ram_smul v m).2 (by rw [smul_def, e _ u.mem]; exact h _ u.mem u.lt.le)
  have k := (j.smul_eq_iff v (mul_mem ((𝕀).inv_mem m) a.1)).1 (by rw [mul_smul, b, inv_smul_smul])
  refine ⟨g, a, fun x m => .trans ?_ (e x m)⟩
  have := (mem_inertiaOf.1 k).1 x m
  rwa [mul_smul, inv_smul_eq_iff] at this

end QuaternionForms.Local.Fields
