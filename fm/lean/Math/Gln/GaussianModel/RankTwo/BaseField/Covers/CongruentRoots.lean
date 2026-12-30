import Gln.GaussianModel.RankTwo.BaseField.Basic
import Gln.GaussianModel.Foundations.Integers.Main

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Integers Lin.Sub Filter Topology Galois Places Sheaf Set
variable {L : Lin} [World L] [HasCopies L] {ι : Type} [Finite ι] {Z : Flow} {Θ : Integers.Theta L} (N : Cover Θ Z)

theorem Cover.facts : N.galExt.Facts := GaussianFoundations.Integers.facts _ Θ.constants_le

variable [Sheaves L] [Places L]

private theorem exists_power {A Y : L.Sub ι} (a : N.field A) (y : N.field Y) (s : Finset Z) : ∃ (κ : Type) (_ : Finite κ) (P Q : L.Sub κ),
    N.field P ∧ N.field Q ∧ (∀ g, ∀ k ∈ s, N.act g A ≤ N.act k Y → N.act g P ≤ Q) ∧ ∀ v z z', ∀ a ≥ 0,
      ∏ k ∈ s, localExcess v a (N.act z A) (N.act (k * z') Y) ≤ localExcess v (s.card * a) (N.act z P) (N.act z' Q) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨Unit, inferInstance, ⊤, ⊥, by simp, by simp, by simp, fun v _ _ _ _ => by simpa [localExcess] using le_sumRk (ι := Unit) v 0 ⊤ ⊥⟩
  | cons k s n ih =>
    obtain ⟨κ, _, P, Q, p, q, le, h⟩ := ih
    obtain ⟨S, c, oA, oY, oP, oQ⟩ := Site.exists_large ((eventually_on A).and ((eventually_on Y).and ((eventually_on P).and (eventually_on Q))))
    obtain ⟨π, d⟩ := Site.exists_disjoint c c
    have p' := N.field.perm_mem π p
    have q' := N.field.perm_mem π q
    have y' := N.act.mem k y
    refine ⟨_, inferInstance, A.tens (perm π P), (N.act k Y).left κ ⊔ (perm π Q).right ι, by in_class, by in_class, fun g j m l => ?_, fun v z z' t pos => ?_⟩
    · rw [PHom.map_tens _ a p', PartialFieldEmb.map_perm _ _ p]
      obtain rfl | m := Finset.mem_cons.1 m
      · exact inf_le_left.trans (le_sup_of_le_left (by gcongr))
      · exact inf_le_right.trans (le_sup_of_le_right (by gcongr; exact le g j m l))
    · rw [Finset.prod_cons, Finset.card_cons, Nat.cast_succ, add_one_mul, add_comm, PHom.map_tens _ a p', PHom.map_sup _ (by in_class) (by in_class),
        PHom.map_left _ y', PHom.map_right _ q', PartialFieldEmb.map_perm _ _ p, PartialFieldEmb.map_perm _ _ q, N.act.apply_apply _ _ y]
      refine (mul_le_mul_of_nonneg_left ?_ (localExcess_nonneg ..)).trans (localExcess_mul_le v pos (by positivity) c (N.act.on _ a oA) (N.act.on _ y oY)
        (On.compl (On.image (N.act.on _ p oP) π) d) (On.compl (On.image (N.act.on _ q oQ) π) d))
      simpa only [localExcess, sumRk_perm, Emb.rk_eq] using h v z z' t pos

theorem Cover.exists_between {P Q : L.Sub ι} (p : N.field P) (q : N.field Q) (h : ∀ g, N.posn g = 0 → N.act g P ≤ Q) :
    ∃ C, Θ.field C ∧ P ≤ C ∧ C ≤ Q := by
  obtain ⟨P, rfl⟩ := N.field.exists_incl p
  obtain ⟨Q, rfl⟩ := N.field.exists_incl q
  exact ⟨N.field.incl (N.galExt.action.span univ P), N.galExt.fixed_action.le N.galExt.action.fixed_span,
    N.field.incl.le_iff.2 (Action.self_le_span _ trivial),
    N.field.incl.le_iff.2 ((Action.span_le_iff _).2 fun g _ => N.field.incl.le_iff.1 (N.galExt.incl_action g P ▸ h g g.2))⟩

theorem Cover.exists_norm {B : L.Sub ι} (m : N.field B) {ε : ℝ} (e : 0 < ε) : ∃ δ > 0, ∃ n > (0 : ℝ), ∃ (κ : Type) (_ : Finite κ) (C : L.Sub κ),
    Θ.field C ∧ ∀ v z z', ∀ a ≥ 0, locDist v (n * a) (N.act z C) (N.act z' C) < δ →
      ∃ g, N.posn g = 0 ∧ locDist v a (N.act z B) (N.act (g * z') B) ≤ ε := by
  obtain ⟨η, p, rfl⟩ : ∃ η > 0, ε = 8 * η := ⟨ε / 8, by positivity, by ring⟩
  obtain ⟨A, a, -, near, h⟩ := N.facts.tame m (on_univ B) p
  obtain ⟨Y, y, -, r, le⟩ := h η p
  obtain ⟨s, pos, cover⟩ := N.isCompact_ker.elim_nhdsWithin_subcover (fun k => {g | N.act g A ≤ N.act k Y}) fun k m => by
    rw [← map_nhds_subtype_val (s := N.ker) ⟨k, m⟩]
    refine (((continuous_mul_const (⟨k, m⟩ : N.ker)⁻¹).tendsto' _ _ (mul_inv_cancel _)).eventually le).mono fun g l => ?_
    simpa [a] using (N.act k).mono (N.act.mem _ a) y l
  obtain ⟨κ, _, P, Q, hP, hQ, sub, prod⟩ := exists_power N a y s
  obtain ⟨C, c, lP, lQ⟩ := N.exists_between hP hQ fun g m => by
    obtain ⟨k, m, l⟩ := mem_iUnion₂.1 (cover m); exact sub g k m l
  refine ⟨η ^ s.card, by positivity, 2 * s.card + 1, by positivity, κ, ‹_›, C, c, fun v z z' t t0 l => ?_⟩
  by_contra! far
  replace c := N.le c
  refine l.not_ge <| calc
    _ = ∏ _ ∈ s, η := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => p.le) fun k hk => ?_
    _ ≤ _ := prod v z z' t t0
    _ ≤ localExcess v (s.card * t) (N.act z C) (N.act z' C) := (localExcess_le _ _ _ _ (N.act z C) (N.act z' C)).trans_eq
      (by simp [hP, hQ, c, excess_eq_zero₂.2 lP, excess_eq_zero₂.2 lQ])
    _ ≤ _ := localExcess_le_locDist v (by positivity) (by simp [c])
    _ ≤ _ := monotone_locDist v _ _ (by linarith)
  have h₁ := (far k (pos k hk)).trans_le (locDist_le_localExcess v t0 (by simp [m]))
  have h₂ := localExcess_le v t (N.act z B) (N.act (k * z') B) (N.act z A) (N.act (k * z') Y)
  rw [PartialRankEmbedding.exc_apply_apply _ m a, PartialRankEmbedding.exc_apply_apply _ y m] at h₂
  linarith [excess_le_dist₂ B A, excess_le_dist₂ A B, dist_comm A B, excess_triangle₄ Y A B, excess_of_ge₂ (show A ≤ Y by simpa [a] using le.self_of_nhds)]

end RankTwoForms
