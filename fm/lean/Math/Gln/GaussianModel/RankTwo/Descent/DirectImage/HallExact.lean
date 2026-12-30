import Gln.GaussianModel.MaassForms.RichFields.Hall
import Gln.GaussianModel.MaassForms.RichFields.Complement
import Gln.GaussianModel.MaassForms.Variety.Hull.Basic

noncomputable section
namespace RankTwoForms.Descent.Image
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls
variable {L : Lin} [Tensor L] [Complete L] {k : SubField L} {R : Set Site} {N X J : L.Sub Unit} {u ε : ℝ}

theorem exists_span_near (r : k.Rich) (c : R.Countable) (n : k N) (oN : On Rᶜ N) (x : On R X) (j : old k J) (u0 : 0 ≤ u) (e : 0 < ε) :
    ∃ X' U, X' ≤ X ∧ On R X' ∧ (∀ F, k ≤ F → F X → F J → F X') ∧ k U ∧ U ≤ N ∧ On Rᶜ U ∧ rk U ≤ u ∧
      u * exc X X' + exc (X' ⊓ N) J ≤ exc (X ⊓ N) J ∧ exc (X' ⊓ N) (X ⊓ U ⊔ J) ≤ ε := by
  obtain l | l := le_total (rk N) u
  · exact ⟨X, N, le_rfl, x, fun _ _ h _ => h, n, le_rfl, oN, l, by simp, by rw [excess_eq_zero₂.2 le_sup_left]; exact e.le⟩
  obtain ⟨S₁, l₁, c₁, o₁⟩ := On.exists_countable oN
  obtain ⟨S₂, c₂, d₂, o₂⟩ := exists_on_union R J
  obtain ⟨Q, U, P, m, rfl, d, h, a⟩ := exists_isHall (α := Unit) (J := fun _ => J) r (c₁.union c₂) c n (On.inl o₁) u0 l (half_pos e) fun _ => j
  obtain ⟨-, J', p, near⟩ := a ()
  have oU := h.on_sites
  have big := h.near (X := X) (by sites) p J
  have le := hallSub_le (S := S₁ ∪ S₂) (N := N) (r := rk U) (X := X) (J := J)
  have o := hallSub_on (S := S₁ ∪ S₂) (r := rk U) (J := J) (On.inl o₁) x (by sites)
  have mem (F : SubField L) (l : k ≤ F) := hallSub_mem (S := S₁ ∪ S₂) (r := rk U) (X := X) (J := J) (l n)
  have least := hallRank_le (S := S₁ ∪ S₂) (X := X) (X' := X) (J := J) (On.inl o₁) (by sites) l (by sites) le_rfl
  unfold hallRank at big least
  generalize hallSub (S₁ ∪ S₂) N (rk U) X J = X' at *
  have s₁ := excess_triangle₄ (X ⊓ U) (X' ⊓ U) J
  have s₂ : exc (X ⊓ U) (X' ⊓ U) = exc X X' * rk U := by simpa using excess_inf_pow₃ (X := X) (X' := X') (Q := U) (by sites) (by sites)
  refine ⟨X', U, le, o, mem, m, h.le, by sites, le_rfl, by simpa [excess_of_ge₂ le] using least, ?_⟩
  refine (excess_mono₃ le_rfl (sup_le_sup_right (inf_le_inf_right U le) J)).trans ?_
  rw [sup_comm, exc_sup_eq_sub_of_le (inf_le_inf_left _ h.le)]
  simp only [pow_unit, excess_of_ge₂ le] at big s₂
  nlinarith [rk_le_one X]

theorem exists_span_of_near {X₁ U₁} (r : k.Rich) (c : R.Countable) (n : k N) (oN : On Rᶜ N) {F : SubField L} (kF : k ≤ F) (oF : F ≤ old k) (xF : F X) (jF : F J)
    (l₁ : X₁ ≤ X) (o₁ : On R X₁) (f₁ : F X₁) (k₁ : k U₁) (n₁ : U₁ ≤ N) (off₁ : On Rᶜ U₁) (e : 0 < ε) (s₁ : exc (X₁ ⊓ N) (X ⊓ U₁ ⊔ J) ≤ (ε / 2) ^ 2) :
    ∃ X' U, X' ≤ X₁ ∧ On R X' ∧ F X' ∧ k U ∧ U ≤ N ∧ On Rᶜ U ∧ dist U₁ U ≤ ε ∧ exc X₁ X' ≤ ε ∧ X' ⊓ N ≤ X ⊓ U ⊔ J := by
  let d (p : L.Sub Unit × L.Sub Unit) := √(exc (p.1 ⊓ N) (X ⊓ p.2 ⊔ J))
  have cont : Continuous d := by fun_prop
  let p := {p : L.Sub Unit × L.Sub Unit | p.1 ≤ X₁ ∧ On R p.1 ∧ F p.1 ∧ k p.2 ∧ p.2 ≤ N ∧ On Rᶜ p.2 ∧ dist U₁ p.2 + 2 * d p ≤ ε ∧ exc X₁ p.1 + 2 * d p ≤ ε}
  have cl : IsClosed p := (isClosed_le continuous_fst continuous_const).inter <| ((On.closed R _).preimage continuous_fst).inter <|
    ((F.closed _).preimage continuous_fst).inter <| ((k.closed _).preimage continuous_snd).inter <| (isClosed_le continuous_snd continuous_const).inter <|
    ((On.closed _ _).preimage continuous_snd).inter <| (isClosed_le (f := fun p => dist U₁ p.2 + 2 * d p) (by fun_prop) continuous_const).inter
    (isClosed_le (f := fun p => exc X₁ p.1 + 2 * d p) (by fun_prop) continuous_const)
  have d₁ : d (X₁, U₁) ≤ ε / 2 := Real.sqrt_le_iff.2 ⟨by positivity, s₁⟩
  obtain ⟨⟨X', U⟩, ⟨l, o, m, kU, nU, oU, rU, b⟩, z⟩ := exists_zero_of_step cl
    ⟨(X₁, U₁), le_rfl, o₁, f₁, k₁, n₁, off₁, by simp; linarith, by simp; linarith⟩ cont zero_le_one fun q h η η0 => by
    obtain z | z := le_or_gt (d q) 0
    · exact ⟨q, h, by linarith, by simp [d]; positivity⟩
    obtain ⟨l, o, m, kU, nU, oU, rU, b⟩ := h
    have j' : F (X ⊓ q.2 ⊔ J) := F.sup (F.inf xF (kF kU)) jF
    obtain ⟨X', U, l', o', m', k', n', off, r', b', s⟩ := exists_span_near r c n oN o (oF j') z.le (sq_pos_of_pos (lt_min η0 (half_pos z)))
    have small : d (X', q.2 ⊔ U) ≤ min η (d q / 2) := Real.sqrt_le_iff.2 ⟨by positivity, le_trans (excess_mono₃ le_rfl
      (sup_le (le_sup_of_le_left (inf_le_inf (l.trans l₁) le_sup_right)) (sup_le_sup_right (inf_le_inf_left _ le_sup_left) _))) s⟩
    have a : exc q.1 X' ≤ d q := le_of_mul_le_mul_left (by rw [Real.mul_self_sqrt (exc_nonneg ..)]; linarith [exc_nonneg (X' ⊓ N) (X ⊓ q.2 ⊔ J)]) z
    rw [le_min_iff] at small
    have : dist q.2 (q.2 ⊔ U) ≤ d q := by rw [dist_of_le le_sup_left]; linarith [rk_sup_le q.2 U]
    refine ⟨(X', q.2 ⊔ U), ⟨l'.trans l, o', m' F kF m j', k.sup kU k', sup_le nU n', Class.sup _ oU off, by linarith [dist_triangle U₁ q.2 (q.2 ⊔ U)],
      by linarith [excess_triangle₄ X₁ q.1 X']⟩, small.1, ?_⟩
    rw [Prod.dist_eq, dist_comm, dist_of_le l', ← excess_of_ge₂ l']
    exact max_le (by linarith) (by linarith)
  have d0 : 0 ≤ d (X', U) := Real.sqrt_nonneg _
  exact ⟨X', U, l, o, m, kU, nU, oU, by linarith, by linarith, excess_eq_zero₂.1 ((Real.sqrt_eq_zero (exc_nonneg ..)).1 (z.antisymm d0))⟩

theorem exists_span (r : k.Rich) (c : R.Countable) (n : k N) (oN : On Rᶜ N) (x : On R X) (ox : old k X) (j : old k J) (u0 : 0 ≤ u) (e : 0 < ε) :
    ∃ X' U, X' ≤ X ∧ On R X' ∧ (∀ F, k ≤ F → F X → F J → F X') ∧ k U ∧ U ≤ N ∧ On Rᶜ U ∧ rk U ≤ u + ε ∧
      u * exc X X' + exc (X' ⊓ N) J ≤ exc (X ⊓ N) J + u * ε ∧ X' ⊓ N ≤ X ⊓ U ⊔ J := by
  let F := k ⊔ .single X ⊔ .single J
  have ⟨kF, xF, jF⟩ : k ≤ F ∧ F X ∧ F J := ⟨le_sup_left.trans le_sup_left, SubField.sup_left (SubField.sup_right (by simp)), SubField.sup_right (by simp)⟩
  have oF : F ≤ old k := by simp [F, ox, j, r.swaps_iff_le_exchangeable.1 r.swaps]
  obtain ⟨X₁, U₁, l₁, o₁, f₁, k₁, n₁, off₁, r₁, b₁, s₁⟩ := exists_span_near r c n oN x j u0 (sq_pos_of_pos (half_pos e))
  obtain ⟨X', U, l, o, m, kU, nU, oU, rU, b, s⟩ := exists_span_of_near r c n oN kF oF xF jF l₁ o₁ (f₁ F kF xF jF) k₁ n₁ off₁ e s₁
  refine ⟨X', U, l.trans l₁, o, fun G a b c => (by simp [F, a, b, c] : F ≤ G) m, kU, nU, oU, by linarith [(abs_le.1 (abs_rk_sub_le U₁ U)).1], ?_, s⟩
  nlinarith [excess_triangle₄ X X₁ X', excess_mono₃ (inf_le_inf_right N l) (le_refl J)]

end RankTwoForms.Descent.Image
