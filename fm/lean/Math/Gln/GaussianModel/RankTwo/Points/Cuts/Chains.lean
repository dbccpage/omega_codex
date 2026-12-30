import Gln.GaussianModel.RankTwo.Points.Cuts.Defs
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Basic

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Finset Equiv
variable {K : Lin} [Tensor K] {P : Type} {w : Weight P} {N Z : K.Sub Unit} {A B : P → K.Sub Unit} {d d' η η' : ℝ} {S T S' T' : Set Site}

namespace Weight.CutSharesBoundedOff
variable (h : w.CutSharesBoundedOff N A B S T d η)
include h

theorem nonneg : 0 ≤ d := by simpa using h (n := 0) (Y := fun _ => N) (g := 1) ⟨le_rfl, antitone_const, by simp⟩

theorem mono (l : d ≤ d') (k : η ≤ η' := by rfl) : w.CutSharesBoundedOff N A B S T d' η' := fun _ _ _ c => (h c).trans (by gcongr)

theorem enlarge (s : S ⊆ S') (t : T ⊆ T') : w.CutSharesBoundedOff N A B S' T' d η := fun _ _ _ c => h ⟨c.le, c.anti, fun l k =>
  ⟨(c.sites l k).1.mono s (Set.image_mono t), On.mono (c.sites l k).2 (by gcongr)⟩⟩

theorem step {g : Perm Site} (l : Z ≤ N) (s : Disjoint S (g '' T)) (n : On (g '' T)ᶜ N) :
    w.CutSharesBoundedOff Z A B S T (d + η - w fun z => exc N (Z ⊔ (A z ⊔ perm g (B z)))) η := fun m Y u c => by
  have := h (n := m + 1) (Y := fun i => i.casesOn N Y) (g := fun i => i.casesOn g u)
    ⟨le_rfl, antitone_nat_of_succ_le fun | 0 => c.le.trans l | i + 1 => c.anti i.le_succ,
      fun | 0, _ => ⟨s, n⟩ | i + 1, k => c.sites i (by omega)⟩
  have k : (w fun z => exc N (Z ⊔ (A z ⊔ perm g (B z)))) ≤ w fun z => exc N (Y 0 ⊔ (A z ⊔ perm g (B z))) :=
    w.mono fun z => excess_mono₃ le_rfl (sup_le_sup_right c.le _)
  simp only [sum_range_succ', Nat.rec_zero, Nat.cast_succ] at this; linarith

end Weight.CutSharesBoundedOff

namespace Weight.CutSharesBoundedOffCountable

theorem mono (h : w.CutSharesBoundedOffCountable N A B d η) (l : d ≤ d') (k : η ≤ η' := by rfl) : w.CutSharesBoundedOffCountable N A B d' η' :=
  let ⟨S, T, s, t, h⟩ := h; ⟨S, T, s, t, h.mono l k⟩

theorem exists_on [HasLim A] [HasLim B] (h : w.CutSharesBoundedOffCountable N A B d η) (Z : K.Sub Unit) :
    ∃ S T : Set Site, S.Countable ∧ T.Countable ∧ On S Z ∧ (∀ z, On S (A z)) ∧ (∀ z, On T (B z)) ∧ w.CutSharesBoundedOff N A B S T d η := by
  obtain ⟨S, T, s, t, h⟩ := h
  obtain ⟨S', s', n, a⟩ := exists_common_sites Z A
  obtain ⟨T', t', -, b⟩ := exists_common_sites ⊤ B
  exact ⟨_, _, s.union s', t.union t', On.mono n Set.subset_union_right, fun z => On.mono (a z) Set.subset_union_right,
    fun z => On.mono (b z) Set.subset_union_right, h.enlarge Set.subset_union_left Set.subset_union_left⟩

protected theorem perm (h : w.CutSharesBoundedOffCountable N A B d η) (u v : Perm Site) : w.CutSharesBoundedOffCountable (perm u N) (fun z => perm u (A z)) (fun z => perm v (B z)) d η := by
  obtain ⟨S, T, s, t, h⟩ := h
  refine ⟨_, _, s.image u, t.image v, fun n Y g c => le_of_eq_of_le (sum_congr rfl fun l _ => congr_arg w <| funext fun z => ?_) <|
    h (n := n) (Y := fun l => perm u⁻¹ (Y l)) (g := fun l => u⁻¹ * (g l * v))
    ⟨by simpa using (perm u⁻¹).mono c.le, fun _ _ k => (perm u⁻¹).mono (c.anti k), fun l k => ?_⟩⟩
  · rw [← (perm u⁻¹).excess_hom_eq]; simp only [Hom.map_sup, perm_mul, perm_inv_perm]
  · obtain ⟨a, y⟩ := c.sites l k
    simp only [Perm.coe_mul, Set.image_comp]
    exact ⟨by simpa using (Set.disjoint_image_iff u⁻¹.injective).2 a, by simpa only [Equiv.image_compl] using On.image y u⁻¹⟩

theorem of_compl [HasLim A] [HasLim B] (h : w.CutSharesBoundedOffCountable ⊤ (fun z => A z ⊔ Z) B d η) (i : Disjoint Z N) (le : ∀ z, A z ≤ N) : w.CutSharesBoundedOffCountable N A B d η := by
  obtain ⟨S, T, s, t, oZ, -, b, h⟩ := h.exists_on Z
  obtain ⟨S', s', oN, a⟩ := exists_common_sites N A
  refine ⟨_, T, s.union s', t, fun n Y g c => le_of_eq_of_le (sum_congr rfl fun l m => congr_arg w <| funext fun z => ?_) <|
    h.enlarge Set.subset_union_left subset_rfl ⟨le_top, c.anti, c.sites⟩⟩
  have := (c.sites l (mem_range.1 m)).1; have := a z; have := On.image (b z) (g l)
  generalize perm (g l) (B z) = V at *
  have y (l) : Y l ≤ N ⊔ V := le_sup_of_le_left ((c.anti l.zero_le).trans c.le)
  have e := inf_sup_pow (X := A z ⊔ Z) (X' := N) (Q := V) (by sites) (by sites)
  rw [Lin.Sub.pow_unit, sup_inf_assoc_of_le _ (le z), i.eq_bot, sup_bot_eq] at e
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, e, ← sup_inf_assoc_of_le _ (y _), ← inf_assoc, inf_eq_left.2 (inf_le_of_left_le (y l))]

end Weight.CutSharesBoundedOffCountable

namespace Samp
variable {X V : Samp K P}

theorem cutBound_samp_iff [HasLim A] [HasLim B] (l : ∀ z, A z ≤ N) :
    (sampledSystem₂ N A).SampledCutSharesBounded w (sampledSystem₂ ⊤ B) d η ↔ w.CutSharesBoundedOffCountable N A B (d * w (sampledSystem₂ N A).rank) (η * w (sampledSystem₂ N A * sampledSystem₂ ⊤ B).rank) := by
  obtain ⟨u, n, a⟩ := exists_perm N A
  obtain ⟨v, -, b⟩ := exists_perm ⊤ B
  simp only [inf_eq_right.2 (l _), top_inf_eq] at a b
  rw [SampledCutSharesBounded, and_iff_right (by simp), n, a, b]
  exact ⟨fun h => by simpa only [perm_inv_perm] using h.perm u⁻¹ v⁻¹, fun h => h.perm u v⟩

theorem source_eq_top (h : V.size = 1) : V.source = ⊤ := eq_of_le_of_rk_le le_top (by simpa [size] using h.ge)

theorem samp_top_kernel (h : V.size = 1) : sampledSystem₂ ⊤ V.kernel = V := by rw [← source_eq_top h, sampled_source_kernel]

theorem sampledCutSharesBounded_map {K' : Lin} [Tensor K'] (x : Galois.Point K K') (size : V.size = 1)
    (h : w.CutSharesBoundedOffCountable (x X.source) (fun z => x (X.kernel z)) (fun z => x (V.kernel z)) (d * w X.rank) (η * w (X * V).rank)) :
    (X.map x).SampledCutSharesBounded w (V.map x) d η := by
  have e : V.map x = sampledSystem₂ ⊤ fun z => x (V.kernel z) := by rw [map, source_eq_top size]; simp
  rw [e]; refine (cutBound_samp_iff fun z => x.mono (X.kernel_le z)).2 ?_
  rwa [← e, ← map, ← Samp.map_mul, rank_map, rank_map]

theorem SampledCutSharesBounded.mono (h : X.SampledCutSharesBounded w V d η) (l : d ≤ d') (k : η ≤ η' := by rfl) : X.SampledCutSharesBounded w V d' η' :=
  have p (X : Samp K P) : 0 ≤ w X.rank := w.share_nonneg ..
  ⟨h.1, h.2.mono (mul_le_mul_of_nonneg_right l (p _)) (mul_le_mul_of_nonneg_right k (p _))⟩

end Samp
end RankTwoForms
