import Gln.GaussianModel.MaassForms.Descent.Counting.LinearGrowth
import Gln.GaussianModel.MaassForms.Descent.Counting.Layers
import Gln.GaussianModel.MaassForms.Descent.Counting.Monoid
import Gln.GaussianModel.MaassForms.RichFields.Complement

noncomputable section
namespace Maass.Descent.Counting
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Finset Filter Real

variable {Ω Ω' k₀ R : Lin} [World Ω] [World Ω'] [Tensor k₀] [Complete k₀] [Tensor R] {c : SitedFieldEmbedding k₀ R} {ρ : SitedFieldEmbedding R Ω} {ρ' : SitedFieldEmbedding R Ω'}
  {φ : Frobenius R} {N V X : Sys R} {ν δ T : ℝ}

theorem Above.perm {A : Ω.Sub Unit} (h : Above ν A) (g : Equiv.Perm Site) : Above ν (perm g A) := fun K k => by
  have := h (GaussianFoundations.perm g⁻¹ K) (by simpa)
  rw [← (GaussianFoundations.perm g).rk_eq (_ ⊔ A), Hom.map_sup] at this; simpa using this

theorem Sys.Is.transfer {P : Ω.Sub Unit → Prop} {A B} (a : N.Is A) (b : N.Is B) (H : ∀ {A}, P A → ∀ g, P (perm g A)) (p : P (ρ A)) :
    P (ρ B) := by
  obtain ⟨g, rfl⟩ := a.exists_perm b; rw [ρ.map_perm]; exact H p g

def PigeonholeEntropyBounds (ρ : SitedFieldEmbedding R Ω) (δ T : ℝ) (V : Sys R) : Prop := 0 < V.deg ρ → ∀ X : Sys R, ∀ ν ≥ 1, Above ν (ρ X.kernel) →
  harm ((X * V).embeddedProfile ρ) ≤ (X.deg ρ + T) / (ν * (V.deg ρ / exp δ))

section
variable (h : IsRealisation c ρ)
include h

theorem exists_pigeonholeEntropyBounds {S : Set (Sys R)} (f : S.Finite) (hδ : 0 < δ) : ∃ T > 0, ∀ V ∈ Submonoid.closure S, PigeonholeEntropyBounds ρ δ T V := by
  obtain ⟨γ, hγ, l⟩ := exists_between (sub_pos.2 (one_lt_exp_iff.2 hδ))
  have one (V : Sys R) : ∀ᶠ t in atTop, IsBlock t ((1 + γ) * (V.deg ρ / exp δ)) (ρ V.kernel) := by
    rcases (ht_nonneg (h.bdl V.kernel)).eq_or_lt' with e | p
    · exact (eventually_gt_atTop 0).mono fun t p => by simpa [Sys.deg, degree, e] using isBlock_neutral ⟨h.bdl _, e⟩ p
    have e := target_pos.2 (V.is_kernel.map_ne_top ρ)
    exact eventually_isBlock (h.bdl _) (by rw [Sys.deg, degree]; field_simp; linarith)
  obtain ⟨t, p, H⟩ := ((eventually_gt_atTop 0).and (f.eventually_all.2 fun V _ => one V)).exists
  refine ⟨t + t / γ, by positivity, fun V m => ?_⟩
  have b : IsBlock t ((1 + γ) * (V.deg ρ / exp δ)) (ρ V.kernel) := by
    induction m using Submonoid.closure_induction with
    | mem V m => exact H V m
    | one => exact Sys.is_one.transfer (Sys.is_kernel _) IsBlock.perm (by simpa [h.deg_one] using isBlock_neutral Neutral.bot p)
    | mul U V _ _ u v =>
      obtain ⟨B, b, i⟩ := V.exists_indep U.kernel
      refine (U.is_kernel.mul b i).transfer (Sys.is_kernel _) IsBlock.perm ?_
      rw [h.deg_mul, add_div, mul_add, ρ.toHom.map_sup]
      exact u.sup (V.is_kernel.transfer b IsBlock.perm v) (Sys.indep_map ρ i) (U.is_kernel.map_ne_top ρ) (b.map_ne_top ρ)
  intro d X ν hν a
  obtain ⟨B, v, i⟩ := V.exists_indep X.kernel
  rw [(X.is_kernel.mul v i).embeddedProfile_eq, ρ.toHom.map_sup]
  exact yomdin (h.bdl _) (V.is_kernel.transfer v IsBlock.perm b) (Sys.indep_map ρ i) (X.is_kernel.map_ne_top ρ) (v.map_ne_top ρ) p
    (by positivity) hγ hν a

theorem PigeonholeEntropyBounds.mul_harm (y : PigeonholeEntropyBounds ρ δ T V) (hT : 0 < T) (d : 0 < V.deg ρ) (hν : 1 ≤ ν) (a : Above ν (ρ X.kernel)) :
    let m := ν / (exp δ * (X.deg ρ + T)) * V.deg ρ
    0 < m ∧ m * harm ((X * V).embeddedProfile ρ) ≤ 1 ∧ log m = log ν + log (V.deg ρ) - log (X.deg ρ + T) - δ := by
  have := h.deg_nonneg X
  have : 0 < ν := by linarith
  refine ⟨by positivity, (mul_le_mul_of_nonneg_left (y d X ν hν a) (by positivity)).trans_eq (by field_simp), ?_⟩
  rw [log_mul (by positivity) d.ne', log_div this.ne' (by positivity), log_mul (exp_ne_zero δ) (by positivity), log_exp]; ring

theorem log_le_ent (hν : 1 ≤ ν) (a : Above ν (ρ X.kernel)) (V) : log ν ≤ (X * V).ent ρ := by
  obtain ⟨B, v, i⟩ := V.exists_indep X.kernel
  have m := X.is_kernel.mul v i
  rw [m.ent]; exact (a.mono (by linarith) (by simp)).le_entropy (m.map_ne_top ρ) hν

theorem PigeonholeEntropyBounds.log_le (y : PigeonholeEntropyBounds ρ δ T V) (hT : 0 < T) (d : 0 < V.deg ρ) (hν : 1 ≤ ν) (a : Above ν (ρ X.kernel)) :
    log ν + log (V.deg ρ) ≤ (X * V).ent ρ + log (X.deg ρ + T) + δ := by
  obtain ⟨p, l, e⟩ := y.mul_harm h hT d hν a
  rcases le_total (ν / (exp δ * (X.deg ρ + T)) * V.deg ρ) 1 with k | k
  · linarith [log_nonpos p.le k, log_le_ent h hν a V, log_nonneg hν]
  have := ((profile_profile (ρ (X * V).kernel)).jensen k).1
  simp only [Sys.embeddedProfile, Sys.ent, entropy] at l ⊢; linarith

variable [IsRich k₀]

theorem of_tame_layers {b w : ℝ} (hw : 0 ≤ w)
    (H : ∀ X : Sys R, ∀ ν ≥ 1, Above ν (ρ X.kernel) → log ν + b ≤ (X * V).ent ρ + w * X.deg ρ) (N : Sys R) :
    N.ent ρ + b ≤ (N * V).ent ρ + w * N.deg ρ := by
  obtain ⟨S, s, o⟩ := exists_on V.kernel
  obtain ⟨g, o'⟩ := exists_on_compl s N.kernel
  have i {A : R.Sub Unit} (a : On Sᶜ A) := (On.indep_compl o a).symm
  have n := N.is_kernel.perm g
  rw [n.ent, (n.mul V.is_kernel (i o')).ent, h.deg_eq n, ρ.toHom.map_sup]
  refine of_layers (P := fun B => ∃ A, On Sᶜ A ∧ ρ A = B) (V.is_kernel.map_ne_top ρ) hw ?_ ?_ ⟨_, o', rfl⟩ (n.map_ne_top ρ)
  · rintro _ ⟨A, a, rfl⟩ Λ l
    obtain ⟨K, k⟩ := h.exists_minimiser A l
    obtain ⟨g, e, oK⟩ := exists_perm_off s a (c K)
    have k := k.perm g
    rw [← ρ.map_perm, ← ρ.map_perm, e] at k
    rw [← c.map_perm] at k oK
    obtain ⟨C, -, oC, x⟩ := rich_top.exists_isCompl_off auxiliaryOperator_top s (c.on_iff.1 oK)
    have oC := c.on oC
    refine ⟨h.bdl A, Sys.indep_map ρ (i a), _, _, k, h.neutral C, .of_eq ?_ ?_, Sys.indep_map ρ (i oK), Sys.indep_map ρ (i oC),
      ⟨_, (On _).sup ((On _).inf a oK) oC, by simp⟩, _, (On _).sup a oK, by simp⟩
    · simpa using congr(ρ (c $x.inf_eq_bot))
    · simpa using congr(ρ (c $x.sup_eq_top))
  · rintro _ ⟨A, a, rfl⟩ n ν hν l
    have x := Sys.is_of (A := A) (by rintro rfl; simp at n)
    have := H _ ν hν (x.transfer (Sys.is_kernel _) Above.perm l)
    rwa [(x.mul V.is_kernel (i a)).ent, h.deg_eq x, ρ.toHom.map_sup] at this

theorem ent_le_ent_mul (N V : Sys R) : N.ent ρ ≤ (N * V).ent ρ := by
  simpa using of_tame_layers h (b := 0) le_rfl (fun X ν hν a => by simpa using log_le_ent h hν a V) N

theorem PigeonholeEntropyBounds.ent_le (y : PigeonholeEntropyBounds ρ δ T V) (hT : 0 < T) (d : 0 < V.deg ρ) {s : ℝ} (l : N.deg ρ + T ≤ s) :
    N.ent ρ + log (V.deg ρ) ≤ (N * V).ent ρ + log s + δ := by
  have p : 0 < s := by linarith [h.deg_nonneg N]
  have := of_tame_layers h (V := V) (b := log (V.deg ρ) - log s - δ + 1 - T / s) (inv_pos.2 p).le (fun X ν hν a => by
    have q : 0 < X.deg ρ + T := by linarith [h.deg_nonneg X]
    have := log_le_sub_one_of_pos (div_pos q p)
    rw [log_div q.ne' p.ne'] at this
    linear_combination y.log_le h hT d hν a + this) N
  linear_combination this + (div_le_one p).2 l
end

def frob (φ : Frobenius R) (n : ℤ) : Sys R →* Sys R := Sys.map (φ.pow n)

theorem frob_zero (N : Sys R) : frob φ 0 N = N := (N.is_kernel.map _).eq (by rw [φ.pow_zero]; exact N.is_kernel)

theorem frob_frob (m n : ℤ) (N : Sys R) : frob φ m (frob φ n N) = frob φ (m + n) N :=
  ((N.is_kernel.map _).map _).eq (by rw [← φ.pow_add]; exact N.is_kernel.map _)

def tower (φ : Frobenius R) (r : ℕ) (P : Sys R) (j : ℕ) : Sys R := ∏ i ∈ range j, frob φ (-((i + 1) * r : ℕ)) P

variable [Sheaves Ω] [Places Ω] [Sheaves Ω'] [Places Ω'] (h : IsTame c φ ρ)
include h

theorem realises : IsRealisation c ρ := by convert h.realisation 0; ext : 3; simp [φ.pow_zero]

theorem ent_frob (n : ℤ) (N : Sys R) : (frob φ n N).ent ρ = N.ent ρ :=
  ((N.is_kernel.map _).ent ρ).trans ((h.realisation n).ent_eq (realises h) N)

theorem deg_tower (Q : Sys R) : ∃ C ≥ 1, ∀ r p : ℕ, 0 < r → p ≤ φ.q ^ r → ∀ j n : ℕ, (frob φ n (tower φ r (Q ^ p) j)).deg ρ ≤ C * φ.q ^ n := by
  have q1 := φ.one_lt
  have q0 : 0 < φ.q := by linarith
  obtain ⟨C, C0, H⟩ : ∃ C ≥ 0, ∀ n, (frob φ n Q).deg ρ ≤ C * φ.q ^ n := by
    obtain ⟨C, H⟩ := h.ht_le Q.kernel
    have e := target_pos.2 Q.is_kernel.ne_top
    refine ⟨|C| / (1 - rk Q.kernel), by positivity, fun n => ?_⟩
    rw [frob, (realises h).deg_eq (Q.is_kernel.map _), degree, ρ.rk_eq, (φ.pow n).rk_eq, div_mul_eq_mul_div]
    gcongr; exact (H n).trans (by gcongr; exact le_abs_self C)
  have s := summable_geometric_of_lt_one (inv_pos.2 q0).le (inv_lt_one_of_one_lt₀ q1)
  refine ⟨max 1 (C * ∑' i : ℕ, φ.q⁻¹ ^ i), le_max_left .., fun r p hr hp j n => ?_⟩
  simp only [tower, map_prod, frob_frob, map_pow, (realises h).deg_prod, (realises h).deg_pow]
  calc _ ≤ ∑ i ∈ range j, C * φ.q⁻¹ ^ i * φ.q ^ n := sum_le_sum fun i _ => by
        refine (mul_le_mul hp (H _) ((realises h).deg_nonneg _) (by positivity)).trans ?_
        rw [zpow_add₀ q0.ne', zpow_neg, zpow_natCast, zpow_natCast, add_one_mul, pow_add, inv_pow]
        calc _ = C * (φ.q ^ (i * r))⁻¹ * φ.q ^ n := by field_simp
          _ ≤ _ := by gcongr; exacts [q1.le, Nat.le_mul_of_pos_right i hr]
    _ ≤ _ := by rw [← sum_mul, ← mul_sum]; gcongr; exact le_max_of_le_right (by gcongr; exact s.sum_le_tsum _ fun _ _ => by positivity)

theorem ent_prod_le (P : Sys R) {η : ℝ} (hη : 0 < η) : ∃ C, ∀ n : ℕ → ℕ, ∀ j > 0, ∀ s ≥ 1,
    (∏ i ∈ range j, frob φ (n i) P).deg ρ ≤ s → (∏ i ∈ range j, frob φ (n i) P).ent ρ ≤ C + log s + η * j := by
  refine (growth (h.steady P.kernel) (fun _ => (realises h).bdl _) (by simp) (target_pos.2 P.is_kernel.ne_top) hη).imp fun C H n j hj => ?_
  obtain ⟨S, s, o⟩ := exists_on P.kernel
  obtain ⟨g, k, -⟩ := exists_copies ℕ Set.countable_empty s s (by simp)
  have i : Pairwise fun a b => Indep (perm (g a) (φ.pow (n a) P.kernel)) (perm (g b) (φ.pow (n b) P.kernel)) :=
    fun a b d => On.indep (On.image (SitedFieldEmbedding.on _ o) _) (On.image (SitedFieldEmbedding.on _ o) _) (k.pairwise d)
  have m := Sys.is_prod (N := fun i => frob φ (n i) P) (range j) (fun a => (P.is_kernel.map _).perm (g a)) i
  rw [m.ent, (realises h).deg_eq m, ρ.toHom.map_finsetSup]
  exact H _ (fun a => ⟨n a, g a, ρ.map_perm ..⟩) (fun a b d => Sys.indep_map ρ (i d)) j hj

theorem exists_slow (Q : Sys R) {r p : ℕ} (hr : 0 < r) (hp : p ≤ φ.q ^ r) :
    ∃ j, (tower φ r (Q ^ p) j * Q ^ p).ent ρ ≤ (tower φ r (Q ^ p) j).ent ρ + r * log φ.q + 2 := by
  by_contra! n
  have lo (j : ℕ) : (tower φ r (Q ^ p) 0).ent ρ + j * (r * log φ.q + 2) ≤ (tower φ r (Q ^ p) j).ent ρ := by
    induction j with
    | zero => simp
    | succ j ih =>
      have e : frob φ r (tower φ r (Q ^ p) (j + 1)) = tower φ r (Q ^ p) j * frob φ 0 (Q ^ p) := by
        simp only [tower, prod_range_succ', map_mul, map_prod, frob_frob]
        congr! 3 <;> push_cast <;> ring_nf
      rw [← ent_frob h r (tower φ r _ (j + 1)), e, frob_zero]; push_cast; linarith [n j]
  obtain ⟨B, hB, d⟩ := deg_tower h Q
  obtain ⟨C, H⟩ := ent_prod_le h (Q ^ p) one_pos
  obtain ⟨j, hj⟩ := exists_nat_gt (max 0 (C + log B - (tower φ r (Q ^ p) 0).ent ρ))
  rw [max_lt_iff] at hj
  have e : ∏ i ∈ range j, frob φ ((j - (i + 1)) * r : ℕ) (Q ^ p) = frob φ (j * r : ℕ) (tower φ r (Q ^ p) j) := by
    simp only [tower, map_prod, frob_frob]
    refine prod_congr rfl fun i m => ?_
    congr 2; push_cast [Nat.cast_sub (show i + 1 ≤ j from mem_range.1 m)]; ring
  have q1 := one_le_pow₀ (n := j * r) φ.one_lt.le
  have := H (fun i => (j - (i + 1)) * r) j (mod_cast hj.1) _ (one_le_mul_of_one_le_of_one_le hB q1) (e ▸ d r p hr hp j _)
  rw [e, ent_frob h, log_mul (by linarith) (by linarith), log_pow] at this
  push_cast at this; linarith [lo j]

theorem pigeonhole [IsRich k₀] (h' : IsTame c φ ρ') (Q : Sys R) : ∃ C ≥ 0, ∀ δ > 0, ∀ L : ℕ, ∃ᶠ a : ℕ in atTop, ∃ X : Sys R,
    X.deg ρ ≤ a * Q.deg ρ + C ∧ X.deg ρ' ≤ a * Q.deg ρ' + C ∧ (X * Q ^ (L * a)).ent ρ ≤ X.ent ρ + log (L + 1) + δ := by
  obtain ⟨C, hC, d⟩ := deg_tower h Q
  obtain ⟨C', hC', d'⟩ := deg_tower h' Q
  refine ⟨C + C', by linarith, fun δ hδ L => frequently_atTop.2 fun a => ?_⟩
  by_contra! H
  obtain ⟨n, hn⟩ := exists_nat_gt ((log (a + 1) + log φ.q + 2) / δ)
  obtain ⟨r, lo, hi⟩ := exists_nat_pow_near (x := (((a + 1) * (L + 1) ^ n : ℕ) : ℝ)) (Nat.one_le_cast.2 (Nat.succ_le_of_lt (by positivity))) φ.one_lt
  obtain ⟨j, hj⟩ := exists_slow h Q r.succ_pos hi.le
  have u := d _ _ r.succ_pos hi.le j 0
  have u' := d' _ _ r.succ_pos hi.le j 0
  generalize tower φ _ _ j = N at *
  simp only [Nat.cast_zero, frob_zero, pow_zero] at u u'
  have key (n : ℕ) : N.ent ρ + n * (log (L + 1) + δ) ≤ (N * Q ^ ((a + 1) * (L + 1) ^ n)).ent ρ := by
    induction n with
    | zero => simpa using ent_le_ent_mul (realises h) N _
    | succ n ih =>
      have := H ((a + 1) * (L + 1) ^ n) (a.le_succ.trans (Nat.le_mul_of_pos_right _ (by positivity))) (N * Q ^ ((a + 1) * (L + 1) ^ n))
        (by rw [(realises h).deg_mul, (realises h).deg_pow]; linarith) (by rw [(realises h').deg_mul, (realises h').deg_pow]; linarith)
      rw [mul_assoc N, ← pow_add, show (a + 1) * (L + 1) ^ n + L * ((a + 1) * (L + 1) ^ n) = (a + 1) * (L + 1) ^ (n + 1) by ring] at this
      push_cast; linarith
  have l := log_le_log (pow_pos (one_pos.trans φ.one_lt) r) lo
  push_cast at l hj
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at l
  linarith [key n, (div_lt_iff₀ hδ).1 hn]

end Maass.Descent.Counting
