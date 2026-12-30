import Gln.GaussianModel.RankTwo.Planes.Words.ShadowCountReader
import Gln.GaussianModel.RankTwo.Planes.Words.MixtureFibres

noncomputable section
namespace RankTwoForms.Planes.Letters
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Finset
open scoped BigOperators
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {α : Type} {S J : Set Site} {s : Source L α}

variable (W) in
theorem exists_rk_special_eq_fibreCorrelation (T : Type) [Fintype T] [Nonempty T] (c : S.Countable ∧ J.Countable) (d : Disjoint S J) : ∃ ρ : Reader W T S J,
    ∀ {I : Type} {𝒰 : Ultrafilter I} {v} (ℒ : ValuedLimit 𝒰 (fun _ => L) v), (∀ᶠ i in 𝒰, (v i).TrivialOn Neutral) →
      ∀ (x : I → Word L T S J) t E, On ρ.Uᶜ E →
        rk (special ℒ (fun i => ρ.cell (x i) t) ⊓ special ℒ fun _ => E) = corr ℒ (fun i => (x i).flag t) E := by
  obtain ⟨ρ, u, w, n, o, e⟩ := exists_stacks W T c d
  refine ⟨ρ, fun ℒ h x t E k => ?_⟩
  simp only [e]; exact rk_special_stack ℒ h w n o c.1 ρ.countable ρ.disjoint (fun i => (x i).isShade.mem t) k

theorem WordConstruction.exists_value (F : WordConstruction W s) : ∃ y : Value W s, ∀ E : F.T → L.Sub Unit, ∃ X : L.Sub Unit,
    ∀ {I : Type} {𝒰 : Ultrafilter I} {v} (ℒ : ValuedLimit 𝒰 (fun _ => L) v), (∀ᶠ i in 𝒰, (v i).TrivialOn Neutral) → ∀ x : I → α,
      2 * rk (special ℒ (fun i => y.val (x i)) ⊓ special ℒ fun _ => X) = 𝔼 t, corr ℒ (fun i => (F.word (x i)).flag t) (E t) := by
  obtain ⟨ρ, u, w, n, o, e⟩ := exists_stacks W F.T F.countable F.disjoint
  have c := F.countable.1.union ρ.countable
  obtain ⟨Q, q, n', o'⟩ := exists_neutral_partition (L := L) (p := fun _ : F.T × Bool => (Fintype.card F.T * 2 : ℝ)⁻¹) (fun _ => by positivity)
    (by simp; field_simp) c
  obtain ⟨R, sub, r, oR : Q.In (On R)⟩ := On.exists_countable_family o'
  let g (x : α) (p : F.T × Bool) := cond p.2 (ρ.cell (F.word x) p.1) (u (.Ioi F.mass))
  have on (x) : ∀ p, On (F.S ∪ ρ.U) (g x p) | (t, true) => ρ.on _ t | (_, false) => On.inr (o _)
  have bdl (x) : ∀ p, Bdl (g x p) | (t, true) => ρ.bdl _ t | (_, false) => (n _).1
  have off (x p) := o'.off_compl (on x p)
  have sum (h : F.T × Bool → ℝ) : ∑ p, rk (Q p) * h p = (𝔼 t, h (t, true) + 𝔼 t, h (t, false)) / 2 := by
    simp only [q, ← mul_sum, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.expect_eq_sum_div_card, sum_add_distrib]; ring
  have mass (x) : 𝔼 t, rk (ρ.cell (F.word x) t) = F.mass := by rw [ρ.rk_cell, F.rk_eq]; field_simp
  have C := F.C_pos
  refine ⟨{
    val x := Q.mix (g x)
    count x := ρ.count (F.word x)
    defect x := ρ.defect (F.word x)
    C := 100 * (F.C + 1)
    sites := F.S ∪ ρ.U ∪ R
    countable := c.union r
    on x := (oR.subset Set.subset_union_right).mix (On.inl <| on x ·)
    rk_val x := ?rk
    bdl x := n'.bdl_mixture (bdl x)
    bounded b := (ρ.bounded (F.bounded b)).imp_right fun k V m => ⟨ρ.defect_nonneg _ m, k V m⟩
    size {x l} z := ?size
    close {x y V h} m k := ?close }, fun E => ?_⟩
  case rk =>
    have := (mass x).ge.trans (expect_le univ_nonempty fun _ _ => rk_le_one _)
    rw [Q.rk_mix (off x), sum]; simp [g, mass, u.rk_eq, show u.law = _ from w, Set.inter_comm (Set.Ioi _), Set.Ioc_inter_Ioi, this, F.mass_pos.le]
  case size =>
    have a := (ρ.ht_cell _).trans ((div_le_iff₀' (by positivity)).2 (F.size z).1)
    have b := expect_nonneg (s := univ) fun t _ => ht_nonneg (ρ.bdl (F.word x) t)
    have := nonneg_of_mul_nonneg_right (b.trans a) C
    refine ⟨?_, fun S V m d => (ρ.sums (F.size z) S V m d).trans (by linarith)⟩
    rw [n'.ht_mix (bdl x) (off x), sum]; simp only [g, cond, (n _).2, Fintype.expect_const]; linarith
  case close =>
    obtain ⟨a, b⟩ := ρ.close m (F.close m k)
    have := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (F.close m k).1) C
    have p := m.toPosDiv
    refine ⟨a.trans (by linarith), ((pow_le_pow_left₀ (distAt_nonneg p ..) ?_ 2).trans b).trans (by linarith)⟩
    simp only [distAt_eq p]
    refine ((Shadow.obeysLiouville_red p).dist_mix_le n' o' (by simpa only [compl_compl] using on x) (by simpa only [compl_compl] using on y)).trans ?_
    rw [sum]; simpa [g] using expect_nonneg fun _ _ => dist_nonneg
  obtain ⟨N, -, k, oN⟩ := On.exists_countable_family fun t => on_univ (E t)
  have dR := Set.subset_compl_iff_disjoint_right.1 sub
  obtain ⟨π, fix, d⟩ := exists_perm_disjoint F.countable.1 k (ρ.countable.union r) (ρ.disjoint.symm.union_left (dR.mono_right Set.subset_union_left))
  have oE (t) : On (ρ.U ∪ R)ᶜ (perm π (E t)) := On.mono (show On (π '' N) _ by simpa using oN t) d.subset_compl_left
  refine ⟨Q.mix fun p => cond p.2 (perm π (E p.1)) ⊥, fun ℒ h x => ?_⟩
  have b (t i) := (F.word (x i)).isShade.mem t
  dsimp only
  rw [rk_special_mix ℒ h n' oR (fun p => .of_on c fun _ => on _ p) (fun _ => inferInstance) (fun _ p => On.compl (on _ p) dR), sum]
  · simp only [g, cond, e, fun t => rk_special_stack ℒ h w n o F.countable.1 ρ.countable ρ.disjoint (b t) (On.mono (oE t) (by simp)),
      fun t => corr_perm_of_fixed ℒ F.countable.1 (b t) fix]
    simp [special, mul_div_cancel₀]
  · rintro - ⟨t, _ | _⟩; exacts [Class.bot _, On.mono (oE t) (by simp)]

end RankTwoForms.Planes.Letters
