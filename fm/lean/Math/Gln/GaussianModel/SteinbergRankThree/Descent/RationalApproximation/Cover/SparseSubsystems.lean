import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Defs
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Maass.Hulls Lin.Sub Filter

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] (j : SitedFieldEmbedding Ω Ω') {k : SubField Ω} {N : Ω'.Sub Unit} {R A J : Ω.Sub Unit}
  {B : GaussianFoundations.Flag (Ω.Sub Unit)} {s ε Λ : ℝ}

namespace Cover

abbrev Casts (N : Ω'.Sub Unit) (B : GaussianFoundations.Flag (Ω.Sub Unit)) : Prop := IsShadow (fun _ => True) (fun Z => rk (N ⊓ j Z)) B

theorem supermodular (N : Ω'.Sub Unit) : Nullstellensatz.Supermodular (fun Z => rk (N ⊓ j Z)) 0 1 :=
  have h := supermodular_meanOn (Shadow.lawSupportedIn_ind N)
  ⟨by simp, fun X Y => by simpa using h.add_le (j X) (j Y), fun l => by simpa using h.ge (j.mono l), fun l => by simpa using h.le (j.mono l)⟩

theorem isLat : GaussianFoundations.Flag.IsLat fun _ : Ω.Sub Unit => True := by constructor <;> simp

theorem exists_casts [Complete Ω] {I : Type} (𝒰 : Ultrafilter I) (N : Ω'.Sub Unit) :
    ∃ B, Casts (j.upow 𝒰) (udiag 𝒰 Ω' N) B ∧ ∀ t, (udiag 𝒰 Ω).range (B t) := by
  obtain ⟨B, b⟩ := (supermodular j N).exists_shadow isLat (by simp)
  refine ⟨B.map (.ofEmb (udiag 𝒰 Ω).toEmb), (supermodular ..).isShadow isLat (fun _ => trivial) fun t Z _ => ?_, fun t => ⟨B t, by simp⟩⟩
  obtain ⟨Z, _, rfl⟩ := exists_ultralimit_eq Z
  have h := le_of_tendsto' ((tendsto_rk_ultralimit 𝒰 fun i => N ⊓ j (Z i)).sub ((tendsto_rk_ultralimit 𝒰 Z).const_mul t)) fun i => b.max t (Z := Z i) trivial
  rw [← (udiag 𝒰 Ω').rk_eq (N ⊓ _), Hom.map_inf] at h
  simpa using h

variable {j}

theorem Casts.sparse_excess_le (b : Casts j N B) (c : ∀ t, k (B t)) (m : IsMinimiser k Λ R A J) (lo : j J ≤ N) (hi : N ≤ j R) (s0 : 0 ≤ s) :
    exc N (j J) ≤ s * exc R J + Λ * (exc N (j (A ⊔ J)) - exc N (j (B s ⊔ (A ⊔ J))) - s * exc (B s) (A ⊔ J)) := by
  have d := supermodular j N
  have sc := b.lawSupportedIn_of_supermodular isLat d
  have le {t} (p : 0 < t) : B t ≤ R := by
    have h := b.max t (Z := B t ⊓ R) trivial
    simp only [Hom.map_inf, inf_comm (j (B t)), ← inf_assoc, inf_eq_left.2 hi] at h
    exact excess_eq_zero₂.1 (le_antisymm (by rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂]; nlinarith) (exc_nonneg ..))
  have key := ((B.integrates_meanOn ⊤).sub (B.integrates_meanOn J)).le
    ((((GaussianFoundations.Flag.const s).integrates_meanOn (⊤ : Ω.Sub Unit)).mul (exc R J - Λ * exc (B s) (A ⊔ J))).add
      (((B.integrates_meanOn (B s)).sub (B.integrates_meanOn (B s ⊓ (A ⊔ J)))).mul Λ)) fun t => by
    obtain p | p := le_or_gt t 0
    · simp [GaussianFoundations.Flag.const_apply, p, p.trans s0, top_unique ((GaussianFoundations.Flag.lawSupportedIn_Icc_iff.1 sc).1.ge.trans (B.antitone p))]
    obtain q | q := le_or_gt t s
    · have h : exc (B t) J ≤ exc R J := by gcongr; exact le p
      simpa [GaussianFoundations.Flag.const_apply, p.not_ge, q, ← inf_assoc, inf_eq_right.2 (B.antitone q), ← GaussianFoundations.excess_eq_rank_sub_rank_inf₂] using h
    · simpa [GaussianFoundations.Flag.const_apply, p.not_ge, q.not_ge, ← inf_assoc, inf_eq_left.2 (B.antitone q.le), ← GaussianFoundations.excess_eq_rank_sub_rank_inf₂, rk_bot] using m.exc_le_mul_exc_sup (c t) (le p)
  have h₁ := (supermodular_meanOn sc).le (bot_le (a := J))
  have h₂ := b.mean
  have h₃ := b.le (Z := B s ⊓ (A ⊔ J)) trivial
  simp [rk_bot] at key h₁ h₂
  rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂ N, GaussianFoundations.excess_eq_rank_sub_rank_inf₂ N, GaussianFoundations.excess_eq_rank_sub_rank_inf₂ N, inf_eq_right.2 lo, j.rk_eq]
  have l := m.nonneg
  linear_combination key + h₁ - h₂ + Λ * (h₃ - b.eq s + d.add_le (B s) (A ⊔ J))

end Cover

theorem Sparse.rawHull_le [Complete Ω] {E : SubField Ω} {k' : SubField Ω'} (h : Sparse (E.image j) N (j A) s ε) (s0 : 0 ≤ s) (ke : k ≤ E) (a : E A)
    (m : IsMinimiser k Λ R A J) (le : N ≤ j R) (n : k' (N ⊓ j J)) (b : Cover.Casts j (N ⊔ j J) B) (c : ∀ t, k (B t)) :
    rawHull k' Λ N (j A) ≤ s * rawHull k Λ R A + ε * Λ := by
  have l := m.nonneg
  have e {Z} (z : J ≤ Z) : exc (N ⊔ j J) (j Z) = exc N (j Z) := by rw [excess_sup_eq_add₅, excess_eq_zero₂.2 (j.mono z), sup_eq_left.2 (j.mono z), zero_add]
  have h₁ := b.sparse_excess_le c m le_sup_right (sup_le le (j.mono m.le)) s0
  rw [e le_rfl, e le_sup_right, e (le_sup_of_le_right le_sup_right)] at h₁
  have h₂ := h (j (B s ⊔ (A ⊔ J))) ⟨_, E.sup (ke (c s)) (E.sup a (ke m.mem)), rfl⟩ (j.mono (le_sup_of_le_right le_sup_left))
  have h₃ : exc (j (B s ⊔ (A ⊔ J))) (j A) = exc J A + exc (B s) (A ⊔ J) := by rw [j.excess_hom_eq, excess_sup_eq_add₅, sup_comm A J, excess_sup_eq_add₅ J]; simp
  have h₄ : exc N (j (A ⊔ J)) ≤ exc N (j A) - exc (N ⊓ j J) (j A) := by rw [← exc_sup_eq_sub_of_le inf_le_left, Hom.map_sup]; gcongr; simp
  rw [m.eq]
  linear_combination Maass.rawHull_le (N := N) (A := j A) l n + excess_self_inf₃ N (j J) + h₁ + Λ * (h₂ + h₄) + Λ * s * h₃

theorem Sparse.mul [Complete Ω] {N P Q : Ω.Sub Unit} {S : Set Site} (h : Sparse k N A s ε) (s0 : 0 ≤ s) (r : k.Rich) (kp : k P) (kq : k Q)
    (cs : S.Countable) (n : On S N) (a : On S A) (p : On Sᶜ P) (q : On Sᶜ Q) : Sparse k (N ⊓ P) (A ⊔ Q) s (ε * exc P Q) := by
  intro Y y le
  rw [excess_inf_sup_of_on_compl₂ n a p q]
  by_cases z : P ≤ Q
  · rw [excess_eq_zero₂.2 z]; nlinarith [exc_nonneg (N ⊓ P) Y, exc_nonneg Y (A ⊔ Q)]
  obtain ⟨T, ct, p', q'⟩ := Sys.exists_sites P Q
  obtain ⟨U, cu, u⟩ := exists_on Y
  obtain ⟨c, i, d⟩ := r.exists_cancel (le_baseConstantPart (k.inf kp kq)) kp (inf_lt_left.2 z) (ct.mono Set.inter_subset_left)
    (Class.inf _ (On.inter p' p) (On.inter q' q)) (On.inter p' p) (cs.union cu)
  have off {X : Ω.Sub Unit} (x : On S X) : On (T ∩ Sᶜ ∪ c.new)ᶜ X := by sites
  have o : On c.newᶜ Y := by sites
  have pos := c.pos
  have key := h _ (i.down (k.inf kp kq) y) ((c.down_off (off a)).ge.trans (c.down_mono (le_sup_left.trans le)))
  rw [c.excess_down_right_eq_div (off n) o, c.excess_down_left_eq_div o (off a)] at key
  simp only [pow_unit, ← GaussianFoundations.excess_eq_rank_sub_rank_inf₂, sup_eq_left.2 (inf_le_of_right_le (le_sup_right.trans le))] at key pos
  have e : P ⊓ (A ⊔ Q) = A ⊓ P ⊔ P ⊓ Q := by simpa using kernel_inf_sup (Class.top _) a p q
  have b : exc (Y ⊓ P) (A ⊔ P ⊓ Q) ≤ exc Y (A ⊔ Q) := calc
    _ ≤ exc (Y ⊓ P) (P ⊓ (A ⊔ Q)) := by rw [e]; gcongr; simp
    _ ≤ _ := by rw [excess_inf_right_of_le₂ inf_le_right]; gcongr; simp
  field_simp at key
  linear_combination key + s * b

end SteinbergRankThree.Descent
