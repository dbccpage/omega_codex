import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.Mautner
import Gln.GaussianModel.AllRanks.Growth.Tame
import Gln.GaussianModel.AllRanks.CountingFunctions.PolynomialGrowth

noncomputable section

namespace FormsAsCovers.Blur.Dense
open Grand Grand.Count GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Real Set

def successes (s : ℝ) : ℕ → ℝ → ℝ
  | 0, t => if t ≤ 0 then 1 else 0
  | p + 1, t => (1 - s) * successes s p t + s * successes s p (t - 1)

theorem chernoff {s u : ℝ} (m : s ∈ Icc 0 1) (l : |u| ≤ 1) {f : ℕ → ℝ → ℝ} (zero : ∀ t, f 0 t ≤ exp (-(u * t)))
    (succ : ∀ p t, f (p + 1) t = (1 - s) * f p t + s * f p (t - 1)) (p t) : f p t ≤ exp (p * (s * u + u ^ 2) - u * t) := by
  induction p generalizing t with
  | zero => simpa using zero t
  | succ p ih =>
    calc _ ≤ _ := (succ p t).trans_le (add_le_add (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.2 m.2)) (mul_le_mul_of_nonneg_left (ih _) m.1))
      _ = (1 - s + s * exp u) * exp (p * (s * u + u ^ 2) - u * t) := by rw [add_mul (1 - s), mul_assoc s, ← exp_add]; ring_nf
      _ ≤ exp (s * u + u ^ 2) * exp (p * (s * u + u ^ 2) - u * t) := mul_le_mul_of_nonneg_right (by
        linarith [add_one_le_exp (s * u + u ^ 2), mul_le_mul_of_nonneg_left (le_of_abs_le (abs_exp_sub_one_sub_id_le l)) m.1, mul_le_of_le_one_left (sq_nonneg u) m.2]) (exp_nonneg _)
      _ = _ := by rw [← exp_add]; push_cast; ring_nf

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {H ι : Type} [Group H] [Finite ι] {b Λ : ℝ}

theorem exists_codes (C A : Ω.Sub Unit) (p : ℕ) : ∃ (B : Ω.Sub Unit) (Z : ℝ → Ω.Sub Unit) (S : Set Site), S.Countable ∧ On S B ∧ (∀ t, On S (Z t)) ∧ Antitone Z ∧
    sys ⊤ B = sys ⊤ A ^ p ∧ ∀ {Ω' : Lin} [Tensor Ω'] (x y : SitedFieldEmbedding Ω Ω') {s}, exc (x C) (y A) = exc ⊤ A * s → ∀ t, exc (x (Z t)) (y B) = exc ⊤ A ^ p * successes s p t := by
  induction p with
  | zero =>
    refine ⟨⊥, fun t => if t ≤ 0 then ⊤ else ⊥, ∅, countable_empty, by simp, fun t => ?_, fun s t l => ?_, rfl, fun x y s _ t => ?_⟩ <;> simp only [successes] <;> split_ifs <;>
      first | (exfalso; linarith) | simp [exc]
  | succ p ih =>
    obtain ⟨B, Z, S, c, oB, oZ, anti, e, h⟩ := ih
    obtain ⟨T, c', oC, oA⟩ := Sys.exists_sites C A
    obtain ⟨g, d⟩ := Site.exists_disjoint c' c
    replace oC := On.image oC g; replace oA := On.image oA g
    have left {X : Ω.Sub Unit} (o : On S X) : On (S ∪ g '' T) X := On.mono o subset_union_left
    have right {X : Ω.Sub Unit} (o : On (g '' T) X) : On (S ∪ g '' T) X := On.mono o subset_union_right
    refine ⟨B ⊔ perm g A, fun t => Z t ⊔ Z (t - 1) ⊓ perm g C, _, c.union (c'.image g), Class.sup _ (left oB) (right oA),
      fun t => Class.sup _ (left (oZ _)) (Class.inf _ (left (oZ _)) (right oC)), fun s t l => sup_le_sup (anti l) (inf_le_inf_right _ (anti (by linarith))), ?_, fun {Ω'} _ x y s k t => ?_⟩
    · rw [pow_succ, ← e, ← sys_perm g ⊤ A, sys_mul (by simp) oB (by simp) (On.compl oA d)]; simp
    have mul {N A' : Ω'.Sub Unit} {C} (n : On S N) (a : On S A') (o : On Sᶜ (perm g C)) : exc (N ⊓ x (perm g C)) (A' ⊔ y (perm g A)) = exc N A' * exc (x C) (y A) := by
      rw [← Sys.rank_sys, ← sys_mul n a (x.on o) (y.on (On.compl oA d))]; simp
    have u := mul (C := ⊤) (x.on (oZ t)) (y.on oB) (by simp)
    have v := mul (x.on (oZ (t - 1))) (Class.sup _ (x.on (oZ t)) (y.on oB)) (On.compl oC d)
    have split (P Q R : Ω'.Sub Unit) : exc (P ⊔ Q) R = exc P R + exc Q (P ⊔ R) := by simp only [exc, sup_left_comm Q, sup_assoc]; ring
    have w := split (x (Z t)) (x (Z (t - 1))) (y B)
    rw [← x.map_sup, sup_eq_right.2 (anti (by linarith)), h x y k, h x y k, ← sub_eq_iff_eq_add'] at w
    rw [show exc (x ⊤) (y A) = exc ⊤ A by simp [exc], show x (perm g (⊤ : Ω.Sub Unit)) = ⊤ by simp, inf_top_eq] at u
    rw [x.map_sup, x.map_inf, y.map_sup, split, ← sup_assoc, u, v, ← w, k, h x y k, successes]; ring

namespace Action
variable [Complete Ω] (𝒜 : Action Ω H) {x y : SitedFieldEmbedding Ω Ω'} (same : ∀ X : Ω.Sub Unit, 𝒜.field X → y X = x X) {C A : Ω.Sub Unit} (h : ∀ γ, exc C (𝒜.σ γ A) ≤ b)
include same h

theorem excess_le_rawHull₂ (p : 0 < Λ) : exc (x C) (y A) ≤ Λ * b + Λ⁻¹ * rawHull 𝒜.field Λ ⊤ A := by
  have z : 0 < 1 + Λ⁻¹ := by positivity
  suffices (exc (x C) (y A) - Λ * b + rawHull 𝒜.field Λ ⊤ A) / (1 + Λ⁻¹) ≤ rawHull 𝒜.field Λ ⊤ A by rw [div_le_iff₀ z] at this; linarith
  refine le_rawHull fun K m => (div_le_iff₀ z).2 ?_
  have a := 𝒜.rawHull_le (N := ⊤) (A := A) (Z := C ⊔ K) (b := b + exc K A) 𝒜.field.top p.le fun γ => by
    have : exc (𝒜.σ γ K) (𝒜.σ γ A) = exc K A := by simp
    rw [𝒜.field_iff.1 m] at this
    linarith [Super.excess_submodular₃ C K (𝒜.σ γ A), exc_nonneg (C ⊓ K) (𝒜.σ γ A), h γ]
  have t : exc (x C) (y A) ≤ exc C K + exc K A := (excess_triangle₄ _ (x K) _).trans (add_le_add (by simp) (by simp [← same K m]))
  have e : exc ⊤ K = exc ⊤ (C ⊔ K) + exc C K := by simp [exc]
  linarith [mul_nonneg (inv_pos.2 p).le (exc_nonneg ⊤ K), inv_mul_cancel_left₀ p.ne' (exc K A)]

theorem exc_point_le_of_grows {k : SubField Ω} {φ : Scaling k} {e : ℝ} (le : k ≤ 𝒜.field) (ne : A ≠ ⊤) (grows : φ.Grows e (sys ⊤ A)) : exc (x C) (y A) ≤ b := by
  by_contra! lt
  have b0 := (exc_nonneg ..).trans (h 1)
  have top {Ω' : Lin} [Tensor Ω'] (X) (y : SitedFieldEmbedding Ω Ω') : exc X (y A) ≤ exc ⊤ A := (excess_mono₃ le_top le_rfl).trans (by simp [exc])
  have ρ : 0 < exc ⊤ A := by linarith [top (x C) y]
  have share {Ω' : Lin} [Tensor Ω'] (X) (y : SitedFieldEmbedding Ω Ω') : ∃ s ∈ Icc 0 1, exc X (y A) = exc ⊤ A * s :=
    ⟨_, ⟨div_nonneg (exc_nonneg ..) ρ.le, (div_le_one ρ).2 (top X y)⟩, (mul_div_cancel₀ _ ρ.ne').symm⟩
  obtain ⟨s, m, k₁⟩ := share (x C) y
  obtain ⟨u, rfl⟩ : ∃ u, b = exc ⊤ A * (s - 4 * u) := ⟨(s - b / exc ⊤ A) / 4, by field_simp; ring⟩
  have u0 : 0 < u := by linarith [lt_of_mul_lt_mul_left (k₁ ▸ lt) ρ.le]
  have u1 : |u| ≤ 1 := abs_le.2 ⟨by linarith, by linarith [nonneg_of_mul_nonneg_right b0 ρ, m.2]⟩
  obtain ⟨c, grows⟩ := grows
  have cast := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨p, p1, big, slow⟩ := ((cast.eventually_ge_atTop 1).and (((tendsto_exp_atTop.comp (cast.atTop_mul_const (by positivity : 0 < u ^ 2 / 2))).eventually_ge_atTop 4).and
    (cast.eventually (((isLittleO_log_id_atTop.const_mul_left e).add (Asymptotics.isLittleO_const_id_atTop (c + 2))).def (by positivity : 0 < u ^ 2 / 4))))).exists
  obtain ⟨B, Z, -, -, -, -, -, pow, val⟩ := exists_codes C A p
  have Λ0 := exp_pos (p * (u ^ 2 / 2))
  have sq : (exp (p * (u ^ 2 / 2)))⁻¹ ^ 2 = exp (-(p * u ^ 2)) := by rw [← exp_neg, ← exp_nat_mul]; ring_nf
  have few : (sys ⊤ B).hull k (exp (p * (u ^ 2 / 2))) / exp (p * (u ^ 2 / 2)) ≤ 1 / 2 := by
    have a := hull_div_mul_log_le (k := k) ((over_top.2 ne).pow p) Λ0
    have b : ent k (sys ⊤ A ^ p) ≤ e * log p + c := by simpa [φ.emb_one] using grows (Finset.range p) 1 p p1 (by simp) fun _ _ => ⟨inv_le_one_of_one_le₀ p1, p1⟩
    rw [log_exp] at a; rw [id, Real.norm_natCast] at slow
    exact le_of_mul_le_mul_right (by rw [pow]; linarith [le_of_abs_le slow]) (by positivity : 0 < p * (u ^ 2 / 2))
  have hi := 𝒜.excess_le_rawHull₂ same (C := Z (p * (s - 2 * u))) (A := B) (b := exc ⊤ A ^ p * exp (-(p * u ^ 2))) (fun γ => by
    obtain ⟨r, m, k⟩ := share C (𝒜.σ γ)
    refine (val (.id Ω) _ k _).trans_le (mul_le_mul_of_nonneg_left ((chernoff m u1 (fun t => ?_) (fun _ _ => rfl) ..).trans (exp_le_exp.2 ?_)) (by positivity))
    · rw [successes]; split_ifs; exacts [one_le_exp (by nlinarith), exp_nonneg _]
    · linarith [mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left (k ▸ h γ) ρ) (mul_nonneg p.cast_nonneg u0.le)]) Λ0
  have lo : 1 - successes s p (p * (s - 2 * u)) ≤ exp (-(p * u ^ 2)) := (chernoff (u := -u) (f := (1 - successes s · ·)) m (by simpa)
    (fun t => by rw [successes]; split_ifs; exacts [by simpa using exp_nonneg _, by simpa using by nlinarith]) (fun _ _ => by rw [successes]; ring) ..).trans_eq (by ring_nf)
  rw [Sys.hull_sys, ← Sys.rank_sys, pow, Sys.rank_pow, Sys.rank_sys, div_right_comm, div_le_iff₀ (by positivity), div_eq_inv_mul] at few
  rw [val x y k₁] at hi
  grw [unnormalisedHull_anti_const Λ0.le le, few] at hi
  replace big := inv_anti₀ four_pos big
  rw [← sq] at hi lo
  rw [mul_left_comm, pow_two _⁻¹, mul_inv_cancel_left₀ Λ0.ne'] at hi
  have := pow_le_pow_left₀ (inv_pos.2 Λ0).le big 2
  dsimp only [Function.comp_apply] at big
  linarith [mul_pos (pow_pos ρ p) (show 0 < successes s p (p * (s - 2 * u)) - (exp (p * (u ^ 2 / 2)))⁻¹ - 1 / 2 by linarith)]

end Action

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n]

theorem consts_le : Sht.consts (matrices L) n ≤ legFunctions _ n := by rintro _ _ _ ⟨C, -, rfl⟩; exact legFunctions_iff.2 fun _ => Sht.act_const ..

theorem exc_point_le_of_orbit [NeZero n] {x y : SitedFieldEmbedding (Sht (matrices L) n) Ω'} (same : ∀ {ι : Type} [Finite ι] (X : Lin.Sub _ ι), legFunctions _ n X → y X = x X) {C A : (Sht (matrices L) n).Sub ι}
    (h : ∀ γ, exc C (Sht.act _ (resGL n (RamanujanBound.Cusp.global γ)) A) ≤ b) : exc (x C) (y A) ≤ b := by
  have unit {b} {C A : (Sht (matrices L) n).Sub Unit} (h : ∀ γ, exc C (Sht.act _ (resGL n (RamanujanBound.Cusp.global γ)) A) ≤ b) : exc (x C) (y A) ≤ b := by
    refine le_of_forall_pos_le_add fun ε p => ?_
    obtain ⟨B, tame, d⟩ := Sht.dense_tame.exists_dist_lt A (half_pos p)
    have move {Ω' : Lin} [Tensor Ω'] (X) (y : SitedFieldEmbedding (Sht (matrices L) n) Ω') (A B : Lin.Sub _ Unit) : exc X (y B) ≤ exc X (y A) + dist A B :=
      (excess_triangle₄ _ (y A) _).trans (by simpa using excess_le_dist₂ A B)
    suffices exc (x C) (y B) ≤ b + ε / 2 by linarith [move (x C) y B A, dist_comm A B]
    obtain rfl | ne := eq_or_ne B ⊤
    · rw [excess_eq_zero₂.2 (by simp)]; linarith [(exc_nonneg ..).trans (h 1)]
    exact Action.exc_point_le_of_grows _ same (fun γ => (move C _ A B).trans (add_le_add (h γ) d.le)) consts_le ne (Sht.IsTame.grows ⟨B, ne, tame, rfl⟩)
  cases isEmpty_or_nonempty ι
  · exact (excess_le_rk₂ ..).trans ((rk_le_card _).trans (by simpa using (exc_nonneg ..).trans (h 1)))
  obtain ⟨S, c, oC, oA⟩ := Site.exists_large ((eventually_on C).and (eventually_on A))
  obtain ⟨Φ, packs, m, o⟩ := Class.Ample.exists_packing (P := (Sht.consts (matrices L) n).toClass) ⟨⟨SubField.closed _, SubField.perm_mem _⟩, Sht.packings _ n⟩ ι c
  have z : (0 : ℝ) < Nat.card ι := Nat.cast_pos.2 Nat.card_pos
  have key {Ω' : Lin} [Tensor Ω'] (x y : SitedFieldEmbedding (Sht (matrices L) n) Ω') (e : y Φ = x Φ) : exc (x (pack Φ C)) (y (pack Φ A)) = exc (x C) (y A) / Nat.card ι := by
    rw [Hom.map_pack, Hom.map_pack, e]
    exact (packs.hom x.toHom).excess_pack_eq_div_card ⟨S, x.on oC, x.on o⟩ ⟨S, y.on oA, x.on o⟩
  rw [← div_le_div_iff_of_pos_right z, ← key x y ?_]
  · exact unit fun γ => (key (.id _) _ (legFunctions_iff.1 (consts_le m) γ)).trans_le (div_le_div_of_nonneg_right (h γ) z.le)
  exact same _ (consts_le m)

end FormsAsCovers.Blur.Dense
