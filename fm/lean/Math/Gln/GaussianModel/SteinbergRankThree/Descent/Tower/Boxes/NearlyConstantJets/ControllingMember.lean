import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.NearlyConstantJets.CellIdeals
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Holder.Defs
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.BallMass.HammingFlagAtPoint

namespace SteinbergRankThree.Descent.Tower.Steady
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology
open RankTwoForms (SubsystemClass subsystemClassMk Spot)
open RankTwoForms.SubsystemClass

variable {Ω : Lin} [Tensor Ω] {G : HaarGroup} {ζ ζ' : Profile G}

theorem hamming_self (C A : Ω.Sub Unit) (n : ℕ) : (subsystemClassMk C ⊤ A).hamming n n = subsystemClassMk C ⊤ A ^ n := by
  obtain ⟨g, T, p, -, c, t, a⟩ := RankTwoForms.exists_copies_three C ⊤ A
  rw [← Finset.card_range n, hamming_card p c t a, Mass.pow_card p c t a, atLeast_card]
  simp

theorem exists_inside (p : 0 < ζ 1) : ∃ γ : Profile G, γ.Inside ζ ∧ 0 < γ 1 := ⟨_, inside_lower ζ (half_pos p), by simpa [p.le]⟩

variable [Complete Ω] {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {T : Frame Ω G P} {s : Set (Ω.Sub Unit)}

theorem exists_member (h : v.Ample s) (m : T ∈ v.frames) (f : S.Fits T ζ) (p : 0 < ζ' 1) : ∃ Y ∈ s, v.field Y ∧
    ∀ {Ω' : Lin} [Tensor Ω'] {k F : SubField Ω'} (z : Frozen k F v) (B), ζ' ≤ B → B ≤ ζ → ∀ᶠ α in thin G,
      ∀ {L : Lin} [Tensor L] (ψ : Spot k F L) (n : ℕ), ψ.share (z.cell T B α ^ n) ≤ ψ.share ((subsystemClassMk (z.value Y) ⊤ (z.lift Y)).hamming n n) := by
  obtain ⟨β, i, b⟩ := exists_inside p
  obtain ⟨γ, ⟨room, le⟩, g⟩ := exists_thin ((thin_room i).and (thin_le p))
  obtain ⟨χ, one, peak, supp, h⟩ := h _ ((γ.continuous.tendsto 1).eventually_const_le (half_lt_self g))
  obtain ⟨t, t0, lt⟩ := exists_pos_rat_lt (half_pos g)
  obtain ⟨w, wide⟩ := exists_rat_gt (max (S.bound * t) (S.bound * ζ.peak))
  obtain ⟨T₀, m₀, width, _, mem, Q, q, c, rfl⟩ := h t w t0 (by order)
  have under : (t : ℝ) • χ ≤ γ := le_def.2 fun x => by
    obtain e | e := eq_or_ne (χ x) 0
    · simp [e, γ.nonneg]
    · have : t * χ x ≤ γ x := (mul_le_of_le_one_right (by positivity) (peak ▸ χ.le_peak x)).trans (lt.le.trans (supp (subset_tsupport _ e)))
      simpa [t0.le]
  have ne : (t : ℝ) • χ ≠ 0 := fun e => by simpa [one, t0.not_ge] using congr($e 1)
  generalize (t : ℝ) • χ = a at *
  have fk := v.field_K m₀ a; have fq := v.const_le q; have fs := v.const_le (v.const_space m₀); have y := Class.sup _ fk fq
  refine ⟨_, mem, y, fun {_ _ k F} z B low up => ?_⟩
  have f₀ : S.Fits T₀ B := .mono ⟨v.subset m₀, f.small, by order⟩ up
  have fa : S.Fits T₀ a := f₀.mono (by order)
  have pos : 0 < exc ⊤ (T₀.K v.pt a ⊔ Q) := lt_of_lt_of_le (by
    rw [excess_eq_rank_sub_rank_inf₂, inf_comm, sup_inf_assoc_of_le _ (T₀.K_le ..), c.symm.inf_eq_bot, sup_bot_eq, ← inf_eq_right.2 (T₀.K_le v.pt a), ← excess_eq_rank_sub_rank_inf₂, S.exc_K fa]
    exact mul_pos T₀.unit_pos (area_pos.2 ne)) (excess_mono₃ (le_top (a := T₀.space)) le_rfl)
  rw [← z.lift.exc_apply_apply (Class.top _) y, z.lift.map_top] at pos
  have x : (subsystemClassMk _ ⊤ _).Over k F := over_subsystemClassMk.2 ⟨z.const y, le_top, Class.top _, z.field y, pos⟩
  filter_upwards [thin_le b, S.thin_fits f.mem, thin_ne_zero] with α l fit n0 L _ ψ n
  obtain ⟨U, u, o, -⟩ := exists_sites (z.value Q) ⊤ ⊤
  have w := z.over_cell m fit n0 B
  have := z.on_value m₀ a; have := z.on_space m₀; have := z.on_lift m₀ a
  have lies := (z.lies m₀ (T₀.countable.union u) Set.subset_union_left (room.mono l under under low) m f₀ (f.mono up) fa).sup w (by sites) (by sites)
    (On.inr o) (z.const fq)
  rw [← z.value.map_sup fs fq, c.sup_eq_top, z.value.map_top] at lies
  rw [z.value.map_sup fk fq, z.lift.map_sup fk fq, ← z.agree q] at x ⊢
  rw [hamming_self]
  exact lies.share_pow_le ψ (T₀.countable.union u) (by sites) (Class.top _) (by sites) w x n

end SteinbergRankThree.Descent.Tower.Steady
