import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Properties.Defs
import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Properties.GeneralSection02

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField
open Set hiding diagonal

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {F G V : Amb K P} {u u' J J' : K.Mod Unit} {S S₀ T : Set Site} {w γ : Weight P}
  {t t' e e' A H M ε : ℝ} {i : Bool}

namespace Amb

structure Newton (F V : Amb K P) (w γ : Weight P) (S : Set Site) (t H e : ℝ) (u J : K.Mod Unit) : Prop where
  le : u ≤ F.source
  lies : Lies (F.sites ∪ Sᶜ) u
  rank : rk (span u) = F.rank
  deficit : F.deficit w H u ≤ e
  le' : J ≤ (F * V).source
  lies' : Lies ((F * V).sites ∪ Sᶜ) J
  share : ∀ v ∈ ({w, γ} : Set _), (F * V).share v H J ≤ e
  len_le {X R} : Lies (S \ (F * V).sites) X → Lies (S \ V.sites) R → twist H (X * F.source) ≤ R →
    len (X * u) R + t / V.rank * len (X * u) (X * J ⊔ R) ≤ len (X * F.source) R

theorem Newton.zero (f : F.Valid) (l : u ≤ F.source) (o : Lies (F.sites ∪ Sᶜ) u) (r : rk (span u) = F.rank) (d : F.deficit w H u ≤ e) (p : 0 ≤ e) :
    Newton F V w γ S 0 H e u ⊥ :=
  ⟨l, o, r, d, bot_le, Class.bot _, by simpa, fun {X R} _ _ h => by simpa using len_mono_left (by gcongr) R ⟨H, h⟩⟩

theorem Newton.mul (h : Newton F V w γ S t H e u J) (k : Newton G V w γ (S ∪ T) t' H e' u' J') (o : Lies T u) (f : F.Valid) (g : G.Valid) (v : V.Valid)
    (d : Disjoint F.sites G.sites) (s : (F * G * V).sites ⊆ S) (d' : Disjoint (F * G).sites V.sites) (p : 0 ≤ H) (t0 : 0 ≤ t) (t0' : 0 ≤ t') :
    Newton (F * G) V w γ S (t + t') H (e + e') (u * u') (J * G.source ⊔ J' * F.source) := by
  have ⟨l, _, r, a, j, _, x, _⟩ := h
  have ⟨l', _, r', a', j', _, x', _⟩ := k
  have e₁ := mul_right_comm F G V; have e₂ := mul_rotate F G V
  have l₁ : J * G.source ≤ (F * G * V).source := by rw [e₁, mul_source _ G]; gcongr
  have l₂ : J' * F.source ≤ (F * G * V).source := by rw [e₂, mul_source _ F]; gcongr
  refine ⟨by rw [mul_source]; gcongr, by sites, ?_, (deficit_mul_le w F G H u u' f g d l l').trans (add_le_add a a'), sup_le l₁ l₂, by sites,
    fun z m => (share_sup_le z _ H _ _ ((f.mul g d).mul v d') l₁ l₂).trans (add_le_add ?_ ?_), fun {X R} _ _ i => ?_⟩
  · rw [span_mul, Indep.rk_inf (by sites), r, r', mul_rank]
  · rw [e₁, share_mul_source z (F * V) G H J]; exact x z m
  · rw [e₂, share_mul_source z (G * V) F H J']; exact x' z m
  rw [mul_source, ← mul_assoc] at i ⊢
  have m₁ : X * u * G.source ≤ X * F.source * G.source := by gcongr
  have m₂ : X * u * u' ≤ X * u * G.source := by gcongr
  have i' := ((twist H).mono m₁).trans i
  have w : X * u * G.source ≲ R := ⟨H, i'⟩
  have n₁ := h.len_le (X := X * G.source) (R := R) (by sites) ‹_› (by rwa [mul_right_comm])
  have n₂ := k.len_le (X := X * u) (R := R) (by sites) (by sites) i'
  simp only [mul_right_comm X G.source] at n₁
  have q₁ : X * J * G.source ≤ X * (J * G.source ⊔ J' * F.source) := by rw [mul_assoc]; gcongr; exact le_sup_left
  have q₂ : X * u * J' ≤ X * (J * G.source ⊔ J' * F.source) := by rw [mul_assoc, mul_comm u]; gcongr; exact le_sup_of_le_right (by gcongr)
  rw [add_div, ← mul_assoc X]
  linarith [mul_le_mul_of_nonneg_left (len_mono m₂ (sup_le_sup_right q₁ R) (w.trans_le le_sup_right)) (div_nonneg t0 v.rank_pos.le),
    mul_le_mul_of_nonneg_left (len_mono_right (X * u * u') (sup_le_sup_right q₂ R) ⟨H, le_sup_of_le_right (((twist H).mono m₂).trans i')⟩)
      (div_nonneg t0' v.rank_pos.le)]

theorem HasCut.exists_newton [w.IsMean] (h : F.HasCut V w γ t H ε) (f : F.Valid) (v : V.Valid) (old : w.IsMeanExchangeable fun z => span F.source ⊓ F.kernel z)
    (c : S.Countable) (s : (F * V).sites ⊆ S) (p : 0 ≤ H) (e : 0 < ε) : ∃ u J, Newton F V w γ S t H (2 * ε) u J := by
  obtain ⟨U, J, g, n, tn, dU, sp, off, l, o, x, y, z⟩ := h S c
  have d := sp.disjoint
  have : Lies (F.sites ∪ Sᶜ) (cut g J (.range n) F.source) :=
    lies_cut sp.toCopies o (Lies.inl f.lies) (by sites) fun k _ => (off k).subset_compl_left.trans subset_union_right
  have le : cut g J (.range n) F.source ⊔ twist H F.source ≤ F.source := sup_le cut_le (twist_le _ p)
  obtain ⟨u, i, o', r, k⟩ := f.exists_section old le ⟨H, le_sup_right⟩ (by sites) c p e
  rw [share_sup_twist] at k
  refine ⟨u, J, i.trans le, o', r, by rw [deficit_eq]; linarith, l, by sites, by rintro _ (rfl | rfl) <;> linarith, fun {X R} a b m => ?_⟩
  have sp' := sp.of_disjoint (S' := S \ V.sites ∪ U) (by sites) fun k => by sites [off k, sp.toCopies]
  have w : X * F.source ≲ R := ⟨H, m⟩
  have key := sp'.newton_len (M := ⊤) (J := X * J) (Y := X * F.source) (Class.top _) (by sites) (by sites) (Lies.inl b) (by simp) (by simp) (.range n) w
  have w' : cut g (X * J) (.range n) (X * F.source) ≲ R := cut_within w
  have q : X * u ≤ cut g (X * J) (.range n) (X * F.source) ⊔ R := by
    refine le_trans (b := X * (cut g J (.range n) F.source ⊔ twist H F.source)) (by gcongr) ?_
    rw [mul_sup_eq, mul_twist]
    refine sup_le_sup (le_cut_iff.2 ⟨by gcongr; exact cut_le, fun k m => ?_⟩) m
    have := Lies.copy o (sp.fix k); have := off k
    rw [Moves.act_eq_move, move_mul_eq, Lies.fixed (S := S \ V.sites ∪ U) (X := X) (by sites) (sp'.fix k)]; gcongr; exact cut_le_act m
  have a₁ := len_mono_left q R
  have a₂ := len_mono_left q (X * J ⊔ R)
  rw [len_sup] at a₁; rw [len_sup_of_le le_sup_right] at a₂
  refine le_trans (add_le_add a₁ (mul_le_mul ((div_le_iff₀ v.rank_pos).2 tn) a₂ (len_nonneg ..) n.cast_nonneg)) (by simpa using key)

end Amb

namespace Kit.Data
variable {𝒦 : Kit.Data K P}

theorem Stock.plain_valid (h : 𝒦.Stock) (n : 𝒦.Plain F) : F.Valid := n.valid_of fun _ k => k.elim h.valid (·.valid)

theorem Stock.slack_pos (h : 𝒦.Stock) : 0 < 𝒦.slack := by have := h.one_le; have := h.η_pos; rw [slack]; positivity

theorem BoundedDegreeHypotheses.exists_newton (h : 𝒦.BoundedDegreeHypotheses A M ε) (k : 𝒦.Knife A M ε i S₀ V) (f : 𝒦.Plain F) (d : F.deg i ≤ 𝒦.H) (s : F.sites ⊆ S₀)
    (c : S.Countable) (s' : S₀ ∪ V.sites ⊆ S) : ∃ u J, F.Newton V 𝒦.w 𝒦.γ S (F.deg i / A) 𝒦.H (F.count * (2 * 𝒦.slack ^ 3)) u J := by
  have H : 0 ≤ 𝒦.H := by linarith [h.one_le]
  have a : 0 ≤ A := k.deg ▸ k.valid.deg_nonneg i
  have ρ := h.slack_pos; have e := pow_pos ρ 3; have dv := k.disjoint
  have const {F : Amb K P} (q : F.IsConst) (S) : ∃ u J, F.Newton V 𝒦.w 𝒦.γ S (F.deg i / A) 𝒦.H (F.count * (2 * 𝒦.slack ^ 3)) u J := by
    rw [q.deg, zero_div]
    exact ⟨_, _, .zero q.valid le_rfl (Lies.inl q.valid.lies) q.rank.symm (by simp [Amb.deficit, F.share_source _ _ q.valid H, q.count]) (by positivity)⟩
  induction f generalizing S with
  | one => exact const .one S
  | @of F f =>
    obtain f | f := f.symm
    · exact const f S
    have v := h.valid f
    rw [h.count f, Nat.cast_one, one_mul]
    obtain z | z := (v.deg_nonneg i).eq_or_lt
    · obtain ⟨u, l, o, r, x⟩ := v.exists_section (h.old (.of f)) le_rfl (by within) (Lies.inl v.lies) c H e
      rw [← z, zero_div]; rw [F.share_source _ _ v H] at x
      exact ⟨u, _, .zero v l o r (by rw [Amb.deficit]; linarith) (by positivity)⟩
    · exact (k.cut f ⟨z, d⟩ s).exists_newton v k.valid (h.old (.of f)) c ((union_subset_union_left _ s).trans s') H e
  | @mul F G f g dj x y =>
    have f := h.plain_valid f; have g := h.plain_valid g
    have f0 := f.deg_nonneg i; have g0 := g.deg_nonneg i
    simp only [Amb.mul_deg, Amb.mul_count, Nat.cast_add, add_div, add_mul] at d ⊢
    obtain ⟨u, J, n⟩ := x (by linarith) (subset_union_left.trans s) c s'
    obtain ⟨T, t, o⟩ := exists_lies u
    obtain ⟨u', J', n'⟩ := y (by linarith) (subset_union_right.trans s) (c.union t) (s'.trans subset_union_left)
    exact ⟨_, _, n.mul n' o f g k.valid dj ((union_subset_union_left _ s).trans s') (dv.mono_left s) H (by positivity) (by positivity)⟩

end Kit.Data
end RankTwoForms.Lift
