import Gln.GaussianModel.Foundations.Nullstellensatz.MeanField.SeveralUnknowns
import Gln.GaussianModel.Foundations.Nullstellensatz.MeanField.Hilbert

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Set Filter Topology Lin.Sub Mean

section
variable {L : Lin} [Tensor L] [Complete L] {P : Spins} {Y V : L.Sub Unit} {d : ℕ}

theorem Mean.le_meanOn_uniform (o : On (P.sites {0}) Y) (n : 0 < rk Y) (l : P.power Y d ≤ V) : 1 ≤ (P.statePower (uniform Y) d).meanOn V := by
  have w := (isState_uniform o n.ne').bounded
  have h := Shadow.le_meanOn_sub bot_le (P.power_le_statePower w (inv_pos.2 n).le d)
  have e : uniform Y (rk Y)⁻¹ = Y := by rw [uniform, Flag.smul_apply _ (inv_pos.2 n), div_self (inv_pos.2 n).ne']; simp [Flag.ind_apply, zero_lt_one.not_ge]
  simp only [e, rk_bot, Flag.meanOn_bot, sub_zero, P.rk_power o, ← mul_pow, inv_mul_cancel₀ n.ne', one_pow] at h
  linarith [(supermodular_meanOn (P.isWeight_statePower w d).choose_spec).ge l]

theorem Mean.power_le_of_meanOn {ρ : RankOneConstantFlag L} {t} (s : IsState (P.sites {0}) ρ) (t0 : 0 < t) (h : 1 ≤ (P.statePower ρ d).meanOn V) : P.power (ρ t) d ≤ V :=
  excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' (le_of_mul_le_mul_left (by
    linarith [mul_exc_le_mean_sub_meanOn (P.power_le_statePower s.bounded t0.le d) (P.isWeight_statePower s.bounded d) V, (P.isState_statePower s d).mean]) (pow_pos t0 d)))

end

theorem Mean.exists_flat_sub (H : ExistsFlatSpecialisation) {K : Lin} [Tensor K] [Complete K] (rich : Rich K) {P : Spins} {E : Extension K} {Y : E.Ω.Sub Unit}
    (o : On (P.sites {0}) Y) (n : 0 < rk Y) : ∃ (E' : Extension K) (Y' : E'.Ω.Sub Unit), E'.IsFlat ∧ On (P.sites {0}) Y' ∧
      (∀ W, On (P.sites {0}) W → rk (Y ⊓ E.j W) ≤ rk (Y' ⊓ E'.j W)) ∧ ∀ d Z, P.power Y d ≤ E.j Z → P.power Y' d ≤ E'.j Z := by
  have u := isState_uniform o n.ne'
  obtain ⟨E', ρ, f, s, b, -, p⟩ := H K rich P E _ u
  replace b : ρ.LawSupportedIn (Icc 0 (rk Y)⁻¹) := (IsWeight.ae s.bounded).and (b _ ((lawSupportedIn_uniform Y).mono Icc_subset_Iic_self))
  refine ⟨E', ρ.above 0, f, Flag.In.above s.on (On.closed _ _) 0, fun W w => ?_, fun d Z l => ?_⟩
  · have h := p 1 _ (P.isTest_ind (P.on_compl w))
    have h₁ := Shadow.meanOn_sub_le_mul (y := ρ) (inf_le_right (a := ρ.above 0) (b := E'.j W)) fun _ l => inf_le_inf_right _ (ρ.le_above l)
    have h₂ := (supermodular_meanOn b).le (bot_le (a := ρ.above 0 ⊓ E'.j W))
    simp only [P.statePower_one u.bounded, P.statePower_one s.bounded, Flag.map_ind, Flag.pair_ind, meanOn_uniform, Flag.meanOn_bot, rk_bot,
      Flag.Map.ofEmb_apply] at h h₂
    exact le_of_mul_le_mul_left (by linarith) (inv_pos.2 n)
  obtain ⟨V, v, l', least⟩ := exists_hull E.j (P.countable_sites _) (P.on_power o d) (empty_subset _)
  refine le_of_tendsto (Tendsto.finset_inf_nhds_apply fun n _ => ((P.copy n).continuous.tendsto _).comp (ρ.tendsto_above 0))
    (eventually_nhdsWithin_of_forall fun t t0 => (power_le_of_meanOn s t0 ((le_meanOn_uniform o n l').trans ?_)).trans (E'.j.mono (least Z (by simp) l)))
  simpa using p d _ (P.isTest_ind (P.on_compl (On.mono v sdiff_subset)))

theorem theoremA_of (H : FlatVariationalPrinciple) (H' : ExistsFlatSpecialisation) : MaximalRankOfSolutions := by
  intro K _ _ rich P Z o
  obtain ⟨E, X, -, s, t, most⟩ := exists_largest H rich P o
  suffices ∃ (F : Extension K) (Y : _), F.IsFlat ∧ P.Solves Z F.j Y ∧ rk X ≤ rk Y from
    let ⟨F, Y, f, y, l⟩ := this; ⟨F, Y, f, y, l.antisymm (most F Y y) ▸ ⟨t, most⟩⟩
  obtain l | p := le_or_gt (rk X) 0
  · exact ⟨⟨K, .id K⟩, ⊥, .refl rich, ⟨Class.bot _, fun d l => (P.power_le _ l).trans (by simp)⟩, l.trans (rk_nonneg _)⟩
  obtain ⟨F, Y, f, y, r, e⟩ := exists_flat_sub H' rich s.1 p
  exact ⟨F, Y, f, ⟨y, fun d l => e d _ (s.2 d l)⟩, by simpa using r ⊤ (Class.top _)⟩

theorem corollary643_of (H : ExistsFlatSpecialisation) : SubspacesOfConstantSums := by
  classical
  intro K _ _ rich P J _ ι _ S E X h
  have := Fintype.ofFinite J
  obtain ⟨Φ, pk, -, off⟩ := Class.Ample.exists_packing (P := (⊤ : SubField K).toClass) ⟨⟨SubField.closed _, SubField.perm_mem _⟩, rich.packings⟩
    ((Σ a, ι a) ⊕ Unit) (P.countable_sites {0})
  obtain ⟨T, c, oΦ⟩ := exists_on Φ
  obtain ⟨P', e, -⟩ := exists_spins ((P.countable_sites {0}).union c) countable_empty
  have sub : P.sites {0} ⊆ P'.sites {0} := e ▸ subset_union_left
  replace oΦ : On (P'.sites {0}) Φ := e ▸ On.inr oΦ
  let sum {L : Lin} (X : ∀ a, L.Sub (ι a)) := (Lin.Sub.sigma X).prod (⊤ : L.Sub Unit)
  let W a : K.Sub ((Σ a, ι a) ⊕ Unit) := (Lin.Sub.sigma fun b => if b = a then ⊤ else ⊥).prod ⊥
  have oW U a : On U (W a) := Class.prod _ (Class.sigma _ fun b => by split <;> simp) (Class.bot _)
  have os {L : Lin} [Sited L] {X : ∀ a, L.Sub (ι a)} (o : ∀ a, On (S a) (X a)) : On (P.sites {0}) (sum X) :=
    Class.prod _ (Class.sigma _ fun a => On.mono (o a) (h a).1) (Class.top _)
  have r (E : Extension K) {X : ∀ a, E.Ω.Sub (ι a)} (o : ∀ a, On (S a) (X a)) a :
      rk (pack (E.j Φ) (sum X) ⊓ E.j (pack Φ (W a))) = rk (X a) / Nat.card ((Σ a, ι a) ⊕ Unit) := by
    rw [Hom.map_pack, ← (pk.hom E.j.toHom).packs.pack_inf, (pk.hom E.j.toHom).rk_pack (On.indep_compl (Class.inf _ (os o) (E.j.on (oW _ a))) (E.j.on off))]
    congr 1
    rw [show sum X ⊓ E.j (W a) = (Lin.Sub.sigma fun b => X b ⊓ E.j (if b = a then ⊤ else ⊥)).prod ⊥ by ext; simp [sum, W, forall_and, and_assoc]]
    rw [rk_prod, rk_sigma, Fintype.sum_eq_single a] <;> simp +contextual
  obtain ⟨E', Y, flat, y, large, eqs⟩ := exists_flat_sub H rich (Class.pack _ (E.j.on oΦ) (On.mono (os (h · |>.2)) sub)) (by
    rw [(pk.hom E.j.toHom).rk_pack (On.indep_compl (os (h · |>.2)) (E.j.on off)), rk_prod]
    exact div_pos (add_pos_of_nonneg_of_pos (rk_nonneg _) (by simp)) (Nat.cast_pos.2 Nat.card_pos))
  let f a : Mat ((Σ a, ι a) ⊕ Unit) (ι a) := .pull fun i => .inl ⟨a, i⟩
  have o'' a := Class.map _ (f := f a) (Class.unpack _ (E'.j.on oΦ) y)
  choose X' o' le reach using fun a => exists_hull (.id _) (P'.countable_sites _) (o'' a) (sdiff_subset (t := S a))
  have d a := sdiff_sdiff_cancel_left ((h a).1.trans sub)
  simp only [d, SitedFieldEmbedding.id_apply] at o' le reach
  refine ⟨E', X', flat, fun a => ⟨o' a, ?_⟩, fun w Z l => ?_⟩
  · have : Y ≤ pack (E'.j Φ) (sum X') := ((pk.hom E'.j.toHom).packs.gc _ _).1 fun x m => by simpa [sum] using fun a => le a ⟨x, m, by simp [f]⟩
    have := (large _ (Class.pack _ oΦ (oW _ a))).trans (rk_mono (inf_le_inf_right _ this))
    rwa [r E (h · |>.2), r E' o', div_le_div_iff_of_pos_right (Nat.cast_pos.2 Nat.card_pos)] at this
  obtain ⟨g, conj⟩ := exists_conj_word (α := ι) P sub
  rw [← (perm g).le_iff, ← SitedFieldEmbedding.map_perm, conj fun a => On.mono (h a).2 (h a).1] at l
  rw [← (perm g).le_iff, ← SitedFieldEmbedding.map_perm, conj fun a => On.mono (o' a) (h a).1]
  obtain ⟨R, -, o, reach⟩ := reach_word P' (fun a => sdiff_subset) (fun a => (d a).symm ▸ (h a).2) (fun a => On.mono (o' a) ((h a).1.trans sub)) o'' reach w
  obtain ⟨U, u, c, o⟩ := On.exists_countable o
  obtain ⟨V, v, l', least⟩ := exists_hull E.j c o (empty_subset _)
  refine (reach _ (E'.j.on (On.mono v (sdiff_subset.trans u))) ?_).trans (E'.j.mono (least _ (by simp) l))
  obtain ⟨Z', iff⟩ := exists_packed P' pk oΦ f w V
  replace iff E Y y := iff E Y ⊤ y (Class.top _)
  simp only [pow_top, inf_top_eq] at iff
  refine (iff E' Y y).2 (eqs _ _ ((iff E _ (Class.pack _ (E.j.on oΦ) (On.mono (os (h · |>.2)) sub))).1 (le_trans ?_ l')))
  clear * - pk
  induction w with
  | nil => rfl
  | cons a w ih =>
    refine tens_mono ih (Lax.mono _ (map_le_iff.2 ?_))
    rw [(pk.hom E.j.toHom).packs.unpack_pack]; exact fun x m => by simpa [f] using Lin.Sub.mem_sigma.1 (Lin.Sub.mem_prod.1 m.1).1 a

end GaussianFoundations.Nullstellensatz
