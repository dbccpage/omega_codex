import Gln.GaussianModel.RankTwo.Lift.FixedFrame.RelationsAndHulls
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Uniform
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.ArtinReesKrull

noncomputable section
namespace RankTwoForms.Lift.Fixed
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass Lin.Sub ValuedField Heights

def adder {L : Lin} (X J : L.Sub Unit) : L.Sub ((Unit ⊕ Unit) ⊕ Unit) :=
  X.comap (.pull (.inl ∘ .inl)) ⊓ J.comap (.pull .inr - .pull (.inl ∘ .inl) - .pull (.inl ∘ .inr))

theorem adder_image {L : Lin} (X J A B : L.Sub Unit) : (adder X J).relImage (A.prod B) = X ⊓ A ⊔ (J ⊔ B) := by
  ext z
  have e (x) : (adder X J).Rel x z ↔ (fun i => x (.inl i)) ∈ X ∧ (fun i => z i - x (.inl i) - x (.inr i)) ∈ J := by simp [Lin.Sub.Rel, adder, Pi.sub_def]
  simp only [mem_relImage, sup_comm J, mem_sup_iff_sub, mem_prod, mem_inf, e]
  exact ⟨fun ⟨x, ⟨a, b⟩, h, k⟩ => ⟨_, ⟨h, a⟩, _, b, k⟩, fun ⟨x, ⟨h, a⟩, y, b, k⟩ => ⟨Sum.elim x y, ⟨a, b⟩, h, k⟩⟩

section
variable {K : Lin} [Tensor K] [ValuedField K] {N X J C Z : K.Sub Unit} {Y : K.Mod Unit} {r t Θ : ℝ}

theorem exists_free (l : Y ≤ lat N) (j : lat J ≤ Y) (p : 0 ≤ t) (q : t < Θ) (n : 0 ≤ r)
    (h : (Θ - t) * r + t * (rk N - rk J) ≤ len (lat N) (Y ⊔ ball Θ)) : ∃ G ≤ N, rk G = r ∧ t * r ≤ len (lat G) (Y ⊔ ball t) := by
  have i := intervalIntegrable_rk_lead (K := K) (ι := Unit)
  have y : Y ≤ ball 0 := l.trans (by simp)
  have a : r + rk (lead t Y) ≤ rk N := by
    have a := len_eq_of_le_left l (ball Θ)
    have b := (le_div_iff₀ (sub_pos.2 q)).1 (slope_len_ball Y q).1
    have c := len_mono_left j (ball t)
    rw [len_lat_ball _ (by linarith)] at a c
    nlinarith
  have b : lead t Y ≤ red N := lead_lat N p ▸ lead_mono le_rfl l
  obtain ⟨F, f, d, e⟩ : ∃ F ≤ red N, F ⊓ lead t Y = ⊥ ∧ rk F = r := by
    obtain ⟨F, -, f, e, h⟩ := (rich_top (Ω := K.Res)).exists_general (Y := fun _ : Unit => lead t Y) (N := red N) (fun _ => auxiliaryOperator_top) trivial n
      (by simpa using (le_add_of_nonneg_right (rk_nonneg _)).trans a)
    specialize h ()
    rw [excess_of_ge₂ b, min_eq_left (by simpa [le_sub_iff_add_le]), excess_eq_rank_sub_rank_inf₂, e] at h
    exact ⟨F, f, by simpa using h, e⟩
  obtain ⟨G, g, rfl⟩ := exists_red_le f
  refine ⟨G, g, by simpa using e, ?_⟩
  rw [← len_sup_of_le (le_sup_left (a := Y)), len_sup_ball_eq_integral le_sup_right (sup_le (by simp) y) p]
  refine le_trans (by simp) (intervalIntegral.integral_mono_on (f := fun _ => r) p (by simp) ((i ..).sub (i ..)) fun s m => ?_)
  have k : red G ⊓ lead s Y = ⊥ := le_bot_iff.1 (d ▸ inf_le_inf_left _ (lead_mono m.2 le_rfl))
  have := rk_sup_add_inf (red G) (lead s Y)
  grw [← lead_sup_le, lead_lat G m.1]
  rw [k, rk_bot] at this
  linarith

theorem len_inf_sup_le (X J C : K.Sub Unit) (p : 0 ≤ t) :
    len (lat (X ⊓ (J ⊔ C))) (sub J ⊔ ball t) + len (lat C) (lat X ⊔ (sub J ⊔ ball t)) ≤ t * exc C J := by
  have a := len_mono_left (sup_le (lat_mono le_sup_right) (lat_mono inf_le_right) : lat C ⊔ lat (X ⊓ (J ⊔ C)) ≤ lat (J ⊔ C)) (sub J ⊔ ball t)
  have b := len_le_of_sub_le (Y := lat (J ⊔ C)) (Z := sub J ⊔ ball t) p (le_sup_of_le_right (by simp [twist_lat])) le_sup_left
  have c := len_mono_right (lat C) (sup_le_sup_right (lat_mono (inf_le_left (a := X) (b := J ⊔ C))) (sub J ⊔ ball t))
  rw [len_sup_eq (lat C) _ (sub J ⊔ ball t)] at a
  rw [span_lat, show exc (J ⊔ C) J = exc C J by simp [exc, sup_comm]] at b
  linarith

theorem len_project (y : Y ≤ sub N) (j : J ≤ N) (t) (i : Indep Z N := by sites) : len Y (sub (J ⊔ Z ⊓ N) ⊔ ball t) = len Y (sub (J ⊔ Z) ⊔ ball t) := by
  have e : (sub Z ⊔ ball t) ⊓ sub N = sub Z ⊓ sub N ⊔ ball t ⊓ sub N := by rw [← mul_lat, sup_mul_eq, mul_lat, mul_lat]
  rw [← len_inf_of_le y, ← len_inf_of_le (Z := sub (J ⊔ Z) ⊔ _) y]
  simp only [Hom.map_sup, Hom.map_inf, sup_assoc, sup_inf_assoc_of_le _ (sub.mono j), e, sup_inf_assoc_of_le _ inf_le_right]

end

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  {N X J : E.Sub Unit} {T U : Set Site} {r ε c : ℝ}

theorem isNeutral (u) : Hall.Neutral 𝓛.neutral (𝓛.emb u) := fun _ _ _ _ x y => by
  simpa [𝓛.emb_neutral u x, 𝓛.emb_neutral u y] using 𝓛.red_sup x y

theorem relImage_adder (u t X J) :
    (sub (𝓛.emb u (adder X J))).relImage ((ball 0).prod (ball t)) = lat (𝓛.emb u X) ⊔ (sub (𝓛.emb u J) ⊔ ball t) :=
  .trans (by simp [adder]) (adder_image ..)

variable (n : 𝓛.neutral N) (x : 𝓛.neutral X) (cT : T.Countable) (cU : U.Countable) (o : On T N ∧ On T X ∧ On T J) (e : 0 < ε)
include n x cT cU o e

theorem exists_generic (lo : 0 ≤ r) (hi : r ≤ rk N) (l : X ≤ N) (k : J ≤ N) : ∃ (C : _) (Q : Set Site), Q.Countable ∧ Disjoint (T ∪ U) Q ∧ 𝓛.neutral C ∧
    On (T ∪ Q) C ∧ C ≤ N ∧ rk C = r ∧ ∀ u t Θ, 0 ≤ t → t < Θ →
      len (lat (𝓛.emb u X)) (sub (𝓛.emb u J) ⊔ ball Θ) ≤ (Θ - t) * (rk N - rk J - r) →
        t * (r - ε) ≤ len (lat (𝓛.emb u C)) (lat (𝓛.emb u X) ⊔ (sub (𝓛.emb u J) ⊔ ball t)) := by
  obtain ⟨C, Q, q, d, c, _, i, rfl, h⟩ := exists_hall_uniform (K := 𝓛.K) 𝓛.neutral_isRich (fun _ _ _ _ => 𝓛.const_compatibility _) n o.1 cT cU lo hi e
    (β := Unit) (ι := fun _ => Unit) (μ := fun _ => Unit ⊕ Unit) fun _ => adder X J
  refine ⟨C, Q, q, d, c, ‹_›, i, rfl, fun u t Θ p m b => ?_⟩
  have w := p.trans m.le
  have s {t} (p : 0 ≤ t) (G) : len (lat G) (lat (𝓛.emb u X) ⊔ lat (𝓛.emb u J) ⊔ ball t) = len (lat G) (lat (𝓛.emb u X) ⊔ (sub (𝓛.emb u J) ⊔ ball t)) := by
    rw [eq_comm, ← len_inf_of_le (W := ball 0) (by simp), sup_comm (sub _), ← sup_assoc, sup_inf_assoc_of_le _ (sup_le (by simp) (ball_le_ball p)), sup_right_comm]
    rfl
  obtain ⟨G, g, r, a⟩ := exists_free (sup_le (lat_mono ((𝓛.emb u).mono l)) (lat_mono ((𝓛.emb u).mono k))) le_sup_right p m lo (by
    have a := len_eq_of_le_left (lat_mono ((𝓛.emb u).mono l)) (sub (𝓛.emb u J) ⊔ ball Θ)
    have c := len_eq_of_le_left (lat_mono ((𝓛.emb u).mono k)) (ball Θ)
    have : len (lat (𝓛.emb u N)) (sub (𝓛.emb u J) ⊔ ball Θ) = len (lat (𝓛.emb u N)) (lat (𝓛.emb u J) ⊔ ball Θ) := by
      rw [← len_inf_of_le (W := ball 0) (by simp), sup_comm, sup_inf_assoc_of_le _ (ball_le_ball w), sup_comm]; rfl
    simp only [len_lat_ball _ w, s w, show ∀ X : E.Sub Unit, rk (𝓛.emb u X) = rk X by simp] at c ⊢
    linarith)
  have y : IsPencil T (lat (𝓛.emb u N)) (ball 0) (lat (𝓛.emb u X) ⊔ (sub (𝓛.emb u J) ⊔ ball t)) :=
    { countable := cT, within := by rw [← mul_eq_smul, mul_ball_eq]; within }
  have h₁ := y.len_le_hallLen (Q := Tᶜ) (lat_mono g) (by sites)
  have h₂ := h (𝓛.emb u) () (ball 0) ((ball 0).prod (ball t)) (lat (𝓛.emb u X) ⊔ (sub (𝓛.emb u J) ⊔ ball t)) t (isNeutral u) (by sites) (by sites)
    (relImage_adder ..) p (by simp [twist_lat, le_sup_of_le_right])
  simp only [← mul_eq_smul, mul_ball_eq, twist_zero, span_lat, r] at h₁ h₂
  rw [s p] at a
  linarith

theorem exists_solutions (p : 0 ≤ c) (l : X ≤ N) (k : J ≤ N) : ∃ (Y : _) (Q : Set Site), Q.Countable ∧ Disjoint (T ∪ U) Q ∧ On (T ∪ Q) Y ∧
    Y ≤ X ∧ (∀ {H}, 𝓛.BothSizesLeCost H J → 𝓛.BothSizesLeCost H Y) ∧ ∀ u t Θ, 0 < t → t < Θ → len (lat (𝓛.emb u X)) (sub (𝓛.emb u J) ⊔ ball Θ) ≤ (Θ - t) * c →
      rk X ≤ rk Y + c + ε ∧ len (lat (𝓛.emb u Y)) (sub (𝓛.emb u J) ⊔ ball t) ≤ t * ε := by
  have a {M} (m : M ≤ N) : rk X + rk M ≤ rk (X ⊓ M) + rk N := by linarith [rk_sup_add_inf X M, rk_mono (sup_le l m)]
  rcases le_total (rk N - rk J) c with h | h
  · refine ⟨X ⊓ J, ∅, by simp, by simp, by sites, inf_le_left, fun s => by simpa using (Sizes.BothSizesLeCost.neutral x).inf s, fun u t _ _ _ _ => ⟨by linarith [a k], ?_⟩⟩
    rw [len_of_le (le_sup_of_le_left (inf_le_of_left_le (by simp)))]
    positivity
  obtain ⟨C, Q, q, d, m, _, i, r, h⟩ := exists_generic n x cT cU o e (sub_nonneg.2 h) (by linarith [rk_nonneg J]) l k
  refine ⟨X ⊓ (J ⊔ C), Q, q, d, by sites, inf_le_left, fun s => by simpa using (Sizes.BothSizesLeCost.neutral x).inf (s.sup (.neutral m)), fun u t Θ p w b => ?_⟩
  replace h := h u t Θ p.le w (by simpa using b)
  have y := len_inf_sup_le (𝓛.emb u X) (𝓛.emb u J) (𝓛.emb u C) p.le
  rw [show 𝓛.emb u X ⊓ (𝓛.emb u J ⊔ 𝓛.emb u C) = 𝓛.emb u (X ⊓ (J ⊔ C)) by simp, show exc (𝓛.emb u C) (𝓛.emb u J) = exc C J by simp] at y
  have : rk C - ε ≤ exc C J := le_of_mul_le_mul_left (by rw [r]; linarith [len_nonneg (lat (𝓛.emb u (X ⊓ (J ⊔ C)))) (sub (𝓛.emb u J) ⊔ ball t)]) p
  exact ⟨by linarith [a (sup_le k i), rk_sup_add_inf J C, inf_comm C J ▸ excess_eq_rank_sub_rank_inf₂ C J], by grw [excess_le_rk₂, r] at y; linarith⟩

end RankTwoForms.Lift.Fixed
