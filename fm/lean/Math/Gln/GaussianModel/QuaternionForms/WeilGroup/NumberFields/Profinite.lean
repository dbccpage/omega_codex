import Gln.GaussianModel.QuaternionForms.Ramification.ClassicalTheorems

noncomputable section
namespace QuaternionForms.Weil.Numbers
open Set MulAction WeilGroup Group
variable {G : Type*} [Group G] {A : Set G} {g : G}

theorem eq_top_of_conj (K : Subgroup G) [K.FiniteIndex] (h : ∀ g, ∃ x : G, x⁻¹ * (g * x) ∈ K) : K = ⊤ := by
  classical
  let H := (toPermHom G (G ⧸ K)).range
  let _ := Fintype.ofFinite (G ⧸ K)
  have : IsPretransitive H (G ⧸ K) := ⟨fun x y => let ⟨g, e⟩ := exists_smul_eq G x y; ⟨⟨_, g, rfl⟩, e⟩⟩
  obtain ⟨_⟩ := (pretransitive_iff_unique_quotient_of_nonempty H (G ⧸ K)).1 this
  have le (g : H) : 1 ≤ Fintype.card (fixedBy (G ⧸ K) g) := by
    obtain ⟨_, g, rfl⟩ := g
    obtain ⟨x, m⟩ := h g
    exact Fintype.card_pos_iff.2 ⟨x, (QuotientGroup.eq.2 m).symm⟩
  have := (Finset.sum_eq_sum_iff_of_le (s := .univ) fun g _ => le g).1 (by
    rw [sum_card_fixedBy_eq_card_orbits_mul_card_group, Fintype.card_unique]; simp) 1 (by simp)
  rw [← Nat.card_eq_fintype_card, fixedBy_one_eq_univ, Nat.card_univ] at this
  exact Subgroup.index_eq_one.1 this.symm

theorem mem_conjugates : g ∈ conjugatesOfSet A ↔ ∃ x, ∃ a ∈ A, x * a * x⁻¹ = g := by
  simp only [mem_conjugatesOfSet_iff, isConj_iff]; tauto

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem isCompact_conjugates (c : IsCompact A) : IsCompact (conjugatesOfSet A) := by
  convert (isCompact_univ.prod c).image (f := fun x : G × G => x.1 * x.2 * x.1⁻¹) (by fun_prop)
  ext; simp [mem_conjugates]

theorem mem_of_quotients [TotallyDisconnectedSpace G] (c : IsClosed A)
    (h : ∀ U : Subgroup G, U.Normal → IsOpen (U : Set G) → ∃ a ∈ A, (a : G ⧸ U) = g) : g ∈ A := by_contra fun n => by
  obtain ⟨U, s⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (c.preimage (continuous_const_mul g)).isOpen_compl (by simpa)
  obtain ⟨a, m, e⟩ := h U.toSubgroup inferInstance U.isOpen
  exact s (QuotientGroup.eq.1 e.symm) (by simpa)

variable {p : ℕ} [Fact p.Prime] {v w : WeilGroup p}

export QuaternionForms.Local.Fields (mem_inertia continuous_gal ram_zero)

theorem continuous_deg : Continuous (deg (p := p)) := continuous_toAdd.comp continuous_subtype_val.snd

theorem isCompact_deg (n : ℤ) : IsCompact {w : WeilGroup p | deg w = n} := by
  obtain ⟨w, rfl⟩ := Local.deg_surjective (p := p) n
  convert ((Local.isFiltration_ram p).compact 0).image (continuous_mul_const w)
  ext; simp [ram_zero, mem_inertia, add_neg_eq_zero]

theorem exists_conj (σ : PadicAbsoluteGaloisGroup p) (w : WeilGroup p) : ∃ v, deg v = deg w ∧ gal v = σ * gal w * σ⁻¹ := by
  obtain ⟨a, b, e, h⟩ := w.2
  exact ⟨⟨(σ * w.1.1 * σ⁻¹, w.1.2), a, b, e, fun x l => by simpa using (σ.norm_apply _).trans_lt (h (σ⁻¹ x) (by simpa))⟩, rfl, rfl⟩

theorem eq_top_of_classes {H : Subgroup (WeilGroup p)} (c : IsClosed (H : Set (WeilGroup p)))
    (h : ∀ w (n : ℕ), 0 < n → deg w = n → ∃ σ, ∃ v ∈ H, deg v = n ∧ σ * gal v * σ⁻¹ = gal w) : H = ⊤ := top_unique fun w _ => by
  obtain ⟨-, θ, t, one, -⟩ := h _ 1 one_pos (Local.deg_surjective (p := p) 1).choose_spec
  refine (Local.gal_injective.mem_set_image.1 (mem_of_quotients (((isCompact_deg (deg w)).inter_left c).image continuous_gal).isClosed fun U _ o => ?_)).1
  have := U.quotient_finite_of_isOpen o
  have n : NeZero U.index := ⟨U.index_ne_zero_of_finite⟩
  let f := ((QuotientGroup.mk' U).comp gal).prod (.mk' (fun w => Multiplicative.ofAdd (deg w : ZMod U.index)) (by simp))
  have kill (k : ℤ) : (gal θ : PadicAbsoluteGaloisGroup p ⧸ U) ^ (U.index * k) = 1 := by simp [zpow_mul, Subgroup.index]
  have := Subgroup.finiteIndex_of_le ((H.map f).ker_le_comap f)
  obtain ⟨v, m, e⟩ := (eq_top_of_conj ((H.map f).comap f) fun w => by
    obtain ⟨k, l⟩ := exists_lt_nsmul (Int.natCast_pos.2 n.pos) (-deg w)
    obtain ⟨j, d⟩ := Int.eq_succ_of_zero_lt (a := deg w + U.index * k) (by simp at l; linarith)
    obtain ⟨σ, v, m, a, b⟩ := h (w * θ ^ (U.index * k : ℤ)) (j + 1) j.succ_pos (by simpa [one])
    obtain ⟨x, e⟩ := Local.denseRange_gal.exists_mem_open (o.preimage (continuous_const_mul σ⁻¹)) ⟨σ, by simp⟩
    replace b : (gal x * gal v * (gal x : PadicAbsoluteGaloisGroup p ⧸ U)⁻¹ : PadicAbsoluteGaloisGroup p ⧸ U) = gal w := by simpa [kill, QuotientGroup.eq.2 e] using congrArg (QuotientGroup.mk' U) b
    exact ⟨x, v, m, by simp [f, ← b, a.trans d.symm]⟩).ge (Subgroup.mem_top w)
  obtain ⟨k, d⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (deg v) (deg w) U.index).1 (congrArg (·.2) e)
  exact ⟨_, ⟨v * θ ^ (U.index * k), ⟨mul_mem m (zpow_mem t _), by simp [one, ← d]⟩, rfl⟩, by simpa [kill, f] using congrArg (·.1) e⟩

end QuaternionForms.Weil.Numbers
