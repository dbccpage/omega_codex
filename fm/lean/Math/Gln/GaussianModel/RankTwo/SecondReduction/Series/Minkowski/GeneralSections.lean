import Gln.GaussianModel.RankTwo.SecondReduction.Series.Minkowski.Envelope
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Minkowski.ExactExchange
import Gln.GaussianModel.RankTwo.Square.Interpolation.Congruences

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Graphs Maass Lin.Sub TopologicalSpace Minkowski

variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {U Y : L.Sub κ} {V : L.Div} {A : Set Site} {x m ε : ℝ}
  {T : Type} [TopologicalSpace T] [SeparableSpace T] [Nonempty T] {J : T → L.Sub κ}

theorem Minkowski.exists_sites (c : Continuous J) : ∃ S : Set Site, S.Countable ∧ ∀ t, On S (J t) :=
  (exists_on_family fun n => J (denseSeq T n)).imp fun S ⟨s, o⟩ => ⟨s, fun t => ⟨S, le_rfl, s, fun g f =>
    (denseRange_denseSeq T).induction_on (p := fun t => perm g (J t) = J t) t (isClosed_eq (by fun_prop) c) fun n => On.fixed (o n) f⟩⟩

theorem Envelope.exists_off {R : L.Sub (ι ⊕ κ)} {C : L.Sub ι} (h : Envelope V R C U) (a : A.Countable) (c : On Aᶜ C) (u : On Aᶜ U) :
    ∃ R, Envelope V R C U ∧ On Aᶜ R := by
  obtain ⟨g, e, o⟩ := exists_perm_off a (Class.prod _ c u) R
  rw [Lax.map_prod, Lin.Sub.prod_inj] at e; exact ⟨_, by simpa only [e] using h.perm g, o⟩

variable [Sheaves L] [Places L]

theorem Minkowski.excTo_le_add (l : Y ≤ U) (J : L.Sub κ) (v : L.Place) {θ : ℝ} (p : 0 ≤ θ) :
    excessUpToDepth U J v θ ≤ excessUpToDepth Y J v θ + (exc U J - exc (val v Y) (val v (U ⊓ J))) * θ := by
  have a := excessUpToDepth_le U J (Y ⊔ U ⊓ J) J v p
  have b := Square.Interpolation.excTo_sup_le Y (U ⊓ J) J v p
  have c : θ * exc (val v Y) (val v (U ⊓ J)) ≤ excessUpToDepth Y (U ⊓ J) v θ := by
    simpa [p, excessUpToDepth] using MeasureTheory.integral_mono (by simp) (integrableOn_excessAtDepth Y (U ⊓ J) v 0 θ) (excess_val_le_excessAt Y (U ⊓ J) v)
  rw [excess_of_ge₂ (sup_le l inf_le_left), excess_self₃] at a; rw [GaussianFoundations.Crossings.excTo_of_le (X := U ⊓ J) inf_le_right, exc] at b
  rw [excess_eq_rank_sub_rank_inf₂ U]; linarith

variable [HasCopies L] [HasGeneral L] [Minkowski V] (pos : 0 ≤ V) (b : Bdl U) (p : 0 ≤ x) (s : SlopesGe 0 ⊥ U (-(x * ddeg V))) (c : Continuous J)
  (ep : 0 < ε) (a : A.Countable) (oU : On Aᶜ U) (oJ : ∀ t, On Aᶜ (J t))
include pos b p s c ep a oU oJ

theorem exists_general_envelope {H : L.Sub ι} (n : Neutral H) (oH : On Aᶜ H) (l : rk H ≤ rk U) : ∃ R, ∃ Y ≤ U, Envelope (x • V) R H Y ∧ On Aᶜ R ∧
    ∀ t v, Away (x • V) v → min (rk H) (exc U (J t)) ≤ exc (val v Y) (val v (U ⊓ J t)) + ε := by
  have h := GaussianFoundations.Integers.rich (le_refl (GaussianFoundations.Integers.constants L))
  obtain ⟨C, nC, oC, rC⟩ : ∃ C : L.Sub κ, Neutral C ∧ On Aᶜ C ∧ rk C = rk U := by
    obtain ⟨C, n, -, -, r⟩ := h.exists_between (t := rk U) Neutral.bot (Neutral.top (ι := κ)) bot_le (rk_mono bot_le) (rk_mono le_top)
    obtain ⟨g, -, o⟩ := exists_perm_off a oU C
    exact ⟨_, (neutral_perm g).2 n, o, by simpa⟩
  obtain ⟨R, k⟩ := exists_envelope b p s nC rC
  obtain ⟨R, k, oR⟩ := k.exists_off a oC oU
  let K (t : T ⊕ Unit) := R.relPreimage (t.elim J fun _ => ⊤)
  have cK : Continuous K := continuous_relPreimage continuous_const (c.sumElim continuous_const)
  have top : K (.inr ()) = C := (relPreimage_top R).trans k.source
  obtain ⟨S, cS, oS⟩ := exists_sites cK
  replace oS t : On (S ∩ Aᶜ) (K t) := On.inter (oS t) (Class.relPreimage _ oR (by cases t; exacts [oJ _, Class.top _]))
  obtain ⟨e, -, ex⟩ := Exchange.exists_continuous (fun _ : Unit => cK) (cS.mono (Set.inter_subset_left (t := Aᶜ))) a
  obtain ⟨Q, G, d, rG, g⟩ := HasGeneral.exists_general e a nC (top ▸ oS _) (top ▸ ex () _) (rk_nonneg H) (rC ▸ l) ep
  have oY : On Aᶜ (R.relImage G) := Class.relImage _ oR (On.mono g.on_sites (Set.union_subset Set.inter_subset_right d.subset_compl_left))
  obtain ⟨I, nI, i⟩ := h.exists_graphIso Neutral.bot n Neutral.bot g.neutral bot_le bot_le (by simp [rG, rk_bot])
  obtain ⟨R', r⟩ := (envelope_iff (V := x • V)).2 (by simpa using (Between.of_neutral i nI).trans (k.between.restrict g.neutral.1 g.le)) |>.exists_off
    (R := (G.comap .fst ⊓ R).relComp I) a oH oY
  refine ⟨R', _, k.relImage_le, r.1, r.2, fun t v w => ?_⟩
  have j := k.graphIso_val w (smul_div_nonneg p pos)
  have le : K (.inl t) ≤ C := top ▸ relPreimage_mono le_rfl le_top
  have im : R.relImage (K (.inl t)) = U ⊓ J t := by simp [K, k.relImage_relPreimage, inf_comm]
  have keep {X} (l : X ≤ C) := Reduction.Keeps.relImage (φ := val v) (R := R) (X := X) (by simp [Reduction.Keeps, j.source, k.source])
    (by simp [Reduction.Keeps, j.target, k.target]) (by simp [k.kernel]) (k.source ▸ l)
  rw [← im, keep g.le, keep le, j.excess_relImage ((val v).mono g.le) bot_le, ← rG,
    show exc U (J t) = exc (val v C) (val v (K (.inl t))) by
      rw [excess_of_ge₂ ((val v).mono le), excess_eq_rank_sub_rank_inf₂, ← im, k.rk_relImage]; simp [le, rC, rk_bot]]
  exact g.min_le (.place v) (on_val v (oS _)) (e.exact_of_turn_perm_eq (.place v) (ex () _))

theorem exists_generators (μ : Type) [Finite μ] (lo : ∀ t, exc U (J t) ≤ Nat.card μ) (hi : Nat.card μ ≤ rk U) :
    ∃ a : L.Map μ κ, On Aᶜ a.graph ∧ a.range ≤ U ∧ Envelope (x • V) a.graph ⊤ a.range ∧ ht a.graph ≤ x * ddeg V * Nat.card μ ∧
      ∀ t v θ, Away (x • V) v → 0 ≤ θ → excessUpToDepth U (J t) v θ ≤ excessUpToDepth a.range (J t) v θ + ε * θ := by
  obtain ⟨R, Y, l, k, o, h⟩ := exists_general_envelope pos b p s c ep a oU oJ (Neutral.top (ι := μ)) (Class.top _) (by simpa)
  refine ⟨.ofGraph R k.source k.slack, ?_⟩
  simp only [Lin.Map.range, Lin.Map.image, Lin.Map.graph_ofGraph, k.relImage_source]
  refine ⟨o, l, k, by simpa [ht_top] using k.ht_le (smul_div_nonneg p pos), fun t v θ w n => (excTo_le_add l _ v n).trans ?_⟩
  have := h t v w; rw [rk_top, min_eq_right (lo t)] at this
  gcongr; linarith

end RankTwoForms.Integers
