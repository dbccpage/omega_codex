import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.HardSubspaceWidth.CostFunction
import Gln.GaussianModel.RankTwo.Algebraicity.NarrowDegeneration.WidthBound

noncomputable section
namespace RankTwoForms.Hybrid.Narrow
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Maass.Anchored Displacement Lin.Sub Finset
open Algebraicity₂.Narrow (Between mix_eq_sup turn_mix)

variable {Ω : Lin} [Tensor Ω] {K F : SubField Ω} {T : Set Site} {J : Type} [Fintype J] {W : Maass.Partition Ω J} {Z A₀ C N Y : Ω.Sub Unit} {A A' G B B' : J → Ω.Sub Unit}
  {φ : J → Graph Ω} {σ : ℝ}

theorem inf_sup_eq (a : On T A₀) (z : On T Z) (c : On Tᶜ C) : C ⊓ A₀ ⊔ Z = (A₀ ⊔ Z) ⊓ (C ⊔ Z) := by
  rw [← inf_sup_assoc_of_le _ le_sup_right, inf_comm _ C, (On.indep_compl a c).symm.inf_sup (On.indep_compl z c).symm, sup_assoc, sup_of_le_right (inf_le_right (b := Z))]

theorem mix_inf_le (a : ∀ j, On T (A j)) (a' : ∀ j, On T (A' j)) (z : On T Z) (e : ∀ j, A j ⊔ Z = A' j ⊔ Z) (w : W.In (On Tᶜ)) (g : ∀ j, On Tᶜ (G j)) :
    W.mix G ⊓ W.mix A ⊔ Z ≤ W.mix G ⊓ W.mix A' ⊔ Z := by
  refine sup_le ?_ le_sup_right
  rw [← W.mix_inf, ← W.mix_inf, W.mix_unit, W.mix_unit]
  refine Finset.sup_le fun j m => le_trans ?_ (sup_le_sup_right (le_sup m) _)
  have o := Class.inf _ (g j) (w j)
  rw [inf_right_comm _ (A' j), inf_sup_eq (a' j) z o, ← e, ← inf_sup_eq (a j) z o, inf_right_comm]
  exact le_sup_left

variable (K F T W Z A₀ A σ B B' Y φ) in
structure Twisted : Prop where
  countable : T.Countable
  kernel : F Z ∧ On T Z
  first : K A₀ ∧ On T A₀
  label (j) : K (A j) ∧ On T (A j)
  generate (j) : A j ⊔ Z = A₀ ⊔ Z
  const_event : W.In K.toClass
  off_event : W.In (On Tᶜ)
  between : Between W (K.toClass ⊓ On Tᶜ) σ B B' Y
  middle : K Y ∧ On Tᶜ Y
  chart (j) : IsChart (φ j)
  field (j) : F (φ j) ∧ On Tᶜ (φ j)
  off (j) : W.Off (φ j)
  idle (j) : Indep (φ j) (B j) ∧ Indep (φ j) (B' j)

namespace Twisted
variable (t : Twisted K F T W Z A₀ Y A B B' φ σ)
include t

theorem mix_sup (g : ∀ j, On Tᶜ (G j)) : W.mix G ⊓ W.mix A ⊔ Z = W.mix G ⊓ A₀ ⊔ Z := by
  rw [← W.mix_const (t.off_event.off_compl t.first.2)]
  exact (mix_inf_le (fun j => (t.label j).2) (fun _ => t.first.2) t.kernel.2 t.generate t.off_event g).antisymm
    (mix_inf_le (fun _ => t.first.2) (fun j => (t.label j).2) t.kernel.2 (fun j => (t.generate j).symm) t.off_event g)

theorem turn_le : turn (W.mix φ) Y ≤ univ.sup B' := by
  rw [← mix_eq_sup t.between.le_event, ← turn_mix t.chart t.off fun j => (t.idle j).2, turn_eq_relImage, turn_eq_relImage, mix_eq_sup t.between.le_event]
  exact relImage_mono le_rfl t.between.le_high

theorem excess_turn₂ : exc (univ.sup B') (turn (W.mix φ) Y) = exc (univ.sup B') Y := by
  rw [excess_of_ge₂ t.turn_le, excess_of_ge₂ t.between.le_high, rk_turn (isChart_mix t.chart t.off).isPacking]

theorem off_turn : On Tᶜ (turn (W.mix φ) Y) := turn_mem _ (t.off_event.mix fun j => (t.field j).2) t.middle.2

theorem rank : exc (W.mix B' ⊓ W.mix A) (turn (W.mix φ) Y ⊔ Z) = exc A₀ Z * exc (univ.sup B') Y := by
  have o j := (t.between.high_mem j).2
  rw [← t.excess_turn₂, ← mix_eq_sup t.between.le_event, ← excess_inf_sup_of_on_compl₂ t.first.2 t.kernel.2 (t.off_event.mix o) t.off_turn, exc, sup_comm _ Z, ← sup_assoc, t.mix_sup o,
    sup_assoc, inf_comm]; rfl

theorem gap : exc (univ.sup B') Y + exc Y (univ.sup B) = ∑ j, (rk (B' j) - rk (B j)) := by
  have b := t.between
  rw [excess_of_ge₂ b.le_high, excess_of_ge₂ b.low_le, sum_sub_distrib, Algebraicity₂.Narrow.rk_graded fun j => (b.le j).trans (b.le_event j), Algebraicity₂.Narrow.rk_graded b.le_event]; ring

theorem «over» (l : K ≤ F) (p : 0 < exc A₀ Z) (q : 0 < exc (univ.sup B') Y) : (sys (W.mix B' ⊓ W.mix A) (turn (W.mix φ) Y ⊔ Z)).Over K F :=
  Sys.over_sys.2 ⟨Class.inf _ (t.const_event.mix fun j => (t.between.high_mem j).1) (t.const_event.mix fun j => (t.label j).1),
    Class.sup _ (turn_mem _ (Partition.In.mix (fun j => l (t.const_event j)) fun j => (t.field j).1) (l t.middle.1)) t.kernel.1, t.rank ▸ mul_pos p q⟩

variable [Complete Ω] (c : Cost K F)

theorem cost_twisted_functional_le_sum : c (W.mix B' ⊓ W.mix A ⊓ (turn (W.mix φ) Y ⊔ Z)) + exc Y (univ.sup B) * c (A₀ ⊓ Z) ≤
    ∑ j, (rk (B' j) - rk (B j)) * c (A₀.prod (A j) ⊓ (φ j ⊔ .prod ⊥ Z)) := by
  have ⟨cT, z, a₀, a, gen, cw, ow, b, ⟨y, oy⟩, chart, sub, off, idle⟩ := t
  have cA := cw.mix fun j => (a j).1
  have cB := cw.mix fun j => (b.low_mem j).1
  have cB' := cw.mix fun j => (b.high_mem j).1
  have oB := ow.mix fun j => (b.low_mem j).2
  have lo : W.mix B ≤ Y := (mix_eq_sup fun j => (b.le j).trans (b.le_event j)).trans_le b.low_le
  have hi : Y ≤ W.mix B' := b.le_high.trans (mix_eq_sup b.le_event).ge
  have sK : F (Lin.Sub.prod (⊥ : Ω.Sub Unit) Z) := Class.prod _ (Class.bot _) z.1
  have oK : On T (Lin.Sub.prod (⊥ : Ω.Sub Unit) Z) := Class.prod _ (Class.bot _) z.2
  have sZ j := Class.inf _ (c.le (Class.prod _ a₀.1 (a j).1)) (Class.sup _ (sub j).1 sK)
  have sum {G : J → Ω.Sub Unit} (g : ∀ j, K (G j) ∧ On Tᶜ (G j)) (l : ∀ j, G j ≤ W j) (i : ∀ j, Indep (φ j) (G j)) :
      c ((W.mix G ⊓ A₀).prod (W.mix G ⊓ W.mix A) ⊓ (W.mix φ ⊔ .prod ⊥ Z)) = ∑ j, rk (G j) * c (A₀.prod (A j) ⊓ (φ j ⊔ .prod ⊥ Z)) := by
    rw [← W.mix_sup_const off (ow.off_compl oK), ← W.mix_inf_const _ (ow.off_compl a₀.2), ← W.mix_inf, ← W.mix_prod, ← W.mix_inf,
      c.mix cw fun j => Class.inf _ (c.le (Class.prod _ (Class.inf _ (g j).1 a₀.1) (Class.inf _ (g j).1 (a j).1))) (Class.sup _ (sub j).1 sK)]
    refine sum_congr rfl fun j _ => ?_
    rw [← c.inf_pow (sZ j) (g j).1 ((On.indep_compl (Class.prod _ a₀.2 (a j).2) (g j).2).inf_left ((i j).sup_left (On.indep_compl oK (g j).2)))]
    have e (Q : Ω.Sub Unit) : Q.pow (Unit ⊕ Unit) = Q.prod Q := by ext; simp [Unique.forall_iff]
    congr 1; ext x
    have : ∀ x ∈ G j, x ∈ W j := l j
    simp only [e, Lin.Sub.mem_inf, mem_prod]; clear * - this; grind only
  choose u e using fun j => exists_units (chart j)
  obtain ⟨Φ, uΦ, mΦ, eΦ⟩ := Anchored.exists_mixture W (fun j => (u j).isUnit) (by simpa only [e])
  simp only [e] at eΦ
  have oΦ : On Tᶜ Φ.graph := eΦ ▸ ow.mix fun j => (sub j).2
  have fix {Z : Ω.Sub Unit} (z : On T Z) : Op.turnEmb uΦ Z = Z := Anchored.turn_of_indep uΦ (On.indep_compl z oΦ)
  have fixB : Op.turnEmb uΦ (W.mix B) = W.mix B := by rw [Op.turnEmb_apply, eΦ, turn_mix chart off fun j => (idle j).1]
  set Γ := W.mix φ ⊔ .prod ⊥ Z with eΓ
  have sΓ : F Γ := Class.sup _ (Partition.In.mix (fun j => c.le (cw j)) fun j => (sub j).1) sK
  have rel x y : Γ.Rel x y ↔ y - (fun i => Φ (x i)) ∈ Z := by
    have m z : z ∈ Φ.graph ↔ Φ (z (.inl ())) = z (.inr ()) := mem_iff_rel.trans Op.rel_graph
    simp only [eΓ, ← eΦ, Lin.Sub.Rel, Lin.Sub.mem_sup, m, mem_prod, mem_bot, ← eq_sub_iff_add_eq', exists_eq_right]
    refine ⟨fun ⟨z, p, q, r⟩ => ?_, fun h => ⟨Sum.elim x fun i => Φ (x i), rfl, by simp [funext_iff], h⟩⟩
    convert r using 1; ext ⟨⟩
    simp [← p, show x () = z (.inl ()) from sub_eq_zero.1 (congrFun q ())]
  have im : W.mix B' ⊓ W.mix A ⊓ Γ.relImage (Y ⊓ A₀) ⊔ W.mix B ⊓ W.mix A = W.mix B' ⊓ W.mix A ⊓ (turn (W.mix φ) Y ⊔ Z) := by
    have : Γ.relImage (Y ⊓ A₀) = Op.turnEmb uΦ (Y ⊓ A₀) ⊔ Z := by
      ext; simp only [mem_relImage, rel, Lin.Sub.mem_sup, Op.turnEmb_apply, Op.mem_turn_graph, exists_exists_and_eq_and, ← eq_sub_iff_add_eq', exists_eq_right]
    rw [this, Hom.map_inf, fix a₀.2, Op.turnEmb_apply, inf_sup_eq a₀.2 z.2 (turn_mem _ oΦ oy), ← inf_assoc,
      inf_of_le_left (b := A₀ ⊔ Z) (inf_le_of_right_le (W.mix_le_iff'.2 fun j => inf_le_of_left_le (gen j ▸ le_sup_left))), ← eΦ]
    exact sup_of_le_left (le_inf (by gcongr 1; exact lo.trans hi) (inf_le_of_left_le (le_sup_of_le_left (fixB.ge.trans (Lax.mono _ lo)))))
  have pre : Y ⊓ A₀ ⊓ Γ.relPreimage (W.mix B ⊓ W.mix A) ⊔ W.mix B ⊓ A₀ = Y ⊓ A₀ ⊓ (W.mix B ⊔ Z) := by
    have : Γ.relPreimage (W.mix B ⊓ W.mix A) = W.mix B ⊓ A₀ ⊔ Z := by
      ext x
      rw [← Op.apply_mem_turn uΦ (X := _ ⊔ _), ← Op.turnEmb_apply uΦ, Hom.map_sup, Hom.map_inf, fixB, fix a₀.2, fix z.2, ← t.mix_sup fun j => (b.low_mem j).2]
      simp only [mem_relPreimage, rel, Lin.Sub.mem_sup, ← eq_sub_iff_add_eq', exists_eq_right]
      exact exists_congr fun _ => and_congr_right' sub_mem_comm_iff
    rw [this, inf_sup_eq a₀.2 z.2 oB, ← inf_assoc, inf_of_le_left (b := A₀ ⊔ Z) (inf_le_of_right_le le_sup_left)]
    exact sup_of_le_left (le_inf (inf_le_inf_right _ lo) (inf_le_of_left_le le_sup_left))
  have := c.relation sΓ (Class.inf _ cB a₀.1) (Class.inf _ y a₀.1) (Class.inf _ cB' a₀.1) (Class.inf _ cB cA) (Class.inf _ cB' cA)
    (inf_le_inf_right _ lo) (inf_le_inf_right _ hi) (inf_le_inf_right _ (lo.trans hi))
  rw [im, pre, sum b.low_mem (fun j => (b.le j).trans (b.le_event j)) fun j => (idle j).1, sum b.high_mem b.le_event fun j => (idle j).2] at this
  obtain ⟨D, d, oD, compl⟩ := c.is.rich.exists_isCompl_off (le_baseConstantPart cB) cT oB
  have p := c.inf_le (Class.inf _ (c.le (Class.inf _ y a₀.1)) (Class.sup _ (c.le cB) z.1)) d
  have e : (W.mix B ⊔ Z) ⊓ (D ⊔ Z) = Z := by simpa [compl.inf_eq_bot] using (inf_sup_pow (On.indep_compl z.2 oB).symm (On.indep_compl z.2 oD).symm).symm
  have r : exc Y (W.mix B) = rk (D ⊓ Y) := by
    have := rk_sup_add_inf (W.mix B) (D ⊓ Y)
    rw [← sup_inf_assoc_of_le _ lo, ← inf_assoc, compl.sup_eq_top, compl.inf_eq_bot, top_inf_eq, bot_inf_eq, rk_bot] at this
    linarith [excess_of_ge₂ lo]
  rw [show D ⊓ (Y ⊓ A₀ ⊓ (W.mix B ⊔ Z)) = A₀ ⊓ Z ⊓ (D ⊓ Y).pow _ by rw [Cut.pow_unit]; clear * - e; order,
    c.inf_pow (Class.inf _ (c.le a₀.1) z.1) (Class.inf _ d y) (On.indep_compl (Class.inf _ a₀.2 z.2) (Class.inf _ oD oy))] at p
  simp only [← mix_eq_sup fun j => (b.le j).trans (b.le_event j), r, sub_mul, sum_sub_distrib]
  linarith

theorem sys_le {x : J → ℝ} (p : 0 < exc A₀ Z) (q : 0 < exc (univ.sup B') Y) (h : ∀ j, c (A₀.prod (A j) ⊓ (φ j ⊔ .prod ⊥ Z)) ≤ exc A₀ Z * x j) :
    exc (univ.sup B') Y * (c.sys (sys (W.mix B' ⊓ W.mix A) (turn (W.mix φ) Y ⊔ Z)) - c.sys (sys A₀ Z)) ≤ ∑ j, (rk (B' j) - rk (B j)) * (x j - c.sys (sys A₀ Z)) := by
  have o := Sys.over_sys.1 (t.over c.is.le p q)
  have := (t.cost_twisted_functional_le_sum c).trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (sub_nonneg.2 (rk_mono (t.between.le j))))
  simp only [mul_left_comm _ (exc A₀ Z), ← mul_sum] at this
  simp only [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, ← t.gap, c.sys_eq o.1 o.2.1, c.sys_eq t.first.1 t.kernel.1, t.rank]
  field_simp
  linarith

end Twisted
end RankTwoForms.Hybrid.Narrow
