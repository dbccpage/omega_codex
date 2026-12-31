import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Basic
import Gln.GaussianModel.Foundations.Sites.Binomial
import Gln.GaussianModel.Foundations.Sites.Packing
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace RankTwoForms.Points.Stable
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Finset Equiv

variable {L : Lin} [Tensor L] {P α : Type} [Fintype α] {n : ℕ} (y : P) (z : Fin n → P)

def gain (X : Samp L P) : ℝ := exc (X.source ⊓ univ.inf fun i => X.kernel (z i)) (X.kernel y)

theorem gain_samp_eq_excess (A : P → L.Sub Unit) [HasLim A] : gain y z (sampledSystem₂ ⊤ A) = exc (univ.inf fun i => A (z i)) (A y) := by
  obtain ⟨g, p, q⟩ := Samp.exists_perm ⊤ A
  rw [← (perm g).excess_hom_eq _ (A y), gain, p, q, Hom.map_finsetInf]; simp

theorem exists_off_top {X : Samp L P} (x : X.size = 1) {T : Set Site} (c : T.Countable) :
    ∃ (A : _) (_ : HasLim A), (∀ t, On Tᶜ (A t)) ∧ sampledSystem₂ ⊤ A = X := by
  obtain ⟨N, A, U, u, d, -, a, -, rfl⟩ := X.exists_off c
  have := HasLim.of_on u a
  obtain rfl : N = ⊤ := eq_of_le_of_rk_le le_top (by simpa using x.ge)
  exact ⟨A, this, fun t => On.compl (a t) d, rfl⟩

theorem exists_sorted {A : P → L.Sub Unit} [HasLim A] {C} {σ : P → ℝ} (r : ∀ t, rk (A t) = 1 / 2) (s : ∀ t, exc C (A t) = σ t / 2) (k : ℕ) :
    ∃ (B : _) (_ : HasLim B) (J : ℕ → L.Sub Unit), sampledSystem₂ ⊤ B = sampledSystem₂ ⊤ A ^ k ∧ Antitone J ∧ ∀ i t, exc (J i) (B t) = binTail (σ t) k i * (1 / 2) ^ k := by
  induction k with
  | zero => exact ⟨fun _ => ⊥, inferInstance, fun i => if i = 0 then ⊤ else ⊥, rfl, antitone_nat_of_succ_le (by simp), by rintro (_ | i) <;> simp⟩
  | succ k ih =>
    obtain ⟨B, _, J, e, anti, h⟩ := ih
    obtain ⟨⟨T, c, b⟩, U, u, j⟩ := And.intro (HasLim.exists_on B) (exists_on_family J)
    obtain ⟨V, v, oC, oA⟩ := exists_common_sites C A
    obtain ⟨g, d⟩ := Site.exists_disjoint v (c.union u)
    have a (t) := On.compl (On.image (oA t) g) d
    have b (t) : On (T ∪ U) (B t) := On.inl (b t)
    have j (i) : On (T ∪ U) (J i) := On.inr (j i)
    refine ⟨fun t => B t ⊔ perm g (A t), inferInstance, fun i => J (i - 1) ⊓ perm g C ⊔ J i, ?_, fun i i' l => ?_, fun i t => ?_⟩
    · rw [pow_succ, ← e, ← sampled_perm g ⊤ A, (perm g).map_top, sampledSystem_mul (Class.top _) b (Class.top _) a, inf_idem]
    · exact sup_le_sup (inf_le_inf_right _ (anti (by omega))) (anti l)
    have split (X Y Z : L.Sub Unit) : exc (X ⊔ Y) Z = exc X (Y ⊔ Z) + exc Y Z := by simp [exc, sup_assoc]
    have p := split (J (i - 1)) (J i) (B t)
    have q : exc ⊤ (perm g (A t)) = 1 / 2 := by norm_num [exc, r]
    rw [sup_of_le_left (anti (by omega)), h, h] at p
    rw [split, ← sup_assoc, excess_inf_sup_of_on_compl₂ (j _) (Class.sup _ (j i) (b t)) (On.compl (On.image oC g) d) (a t), eq_sub_of_add_eq p.symm, (perm g).excess_hom_eq, s,
      ← inf_top_eq (J i), excess_inf_sup_of_on_compl₂ (j _) (b t) (Class.top _) (a t), h, q]
    cases i <;> simp [binTail_succ, -one_div] <;> ring

theorem le_gain_pow {A : P → L.Sub Unit} [HasLim A] {C} {ε : ℝ} (r : ∀ t, rk (A t) = 1 / 2) (e : 0 ≤ ε) (h : ∀ i, exc C (A (z i)) + ε ≤ exc C (A y)) (k : ℕ) :
    (1 - (n + 1) * Real.exp (-2 * ε ^ 2 * k)) * (1 / 2) ^ k ≤ gain y z (sampledSystem₂ ⊤ A ^ k) := by
  obtain ⟨B, _, J, eq, -, s⟩ := exists_sorted (C := C) (σ := fun t => 2 * exc C (A t)) r (by simp) k
  have lo (t) : 0 ≤ 2 * exc C (A t) := by simp
  have hi (t) : 2 * exc C (A t) ≤ 1 := by rw [exc, r]; linarith [rk_le_one (C ⊔ A t)]
  set j := ⌈(2 * exc C (A y) - ε) * k⌉₊ with hj
  have a (i) := binTail_hoeffding (m := k) (k := j) (lo (z i)) (hi _) e (le_trans (by gcongr; linarith [h i]) (Nat.le_ceil _))
  have b : 1 - binTail (2 * exc C (A y)) k j ≤ Real.exp (-2 * ε ^ 2 * k) := by
    obtain p | p := le_total ((2 * exc C (A y) - ε) * k) 0
    · simp [hj, Nat.ceil_eq_zero.2 p, Real.exp_nonneg]
    · exact one_sub_binTail_hoeffding (lo y) (hi y) e (Nat.ceil_lt_add_one p).le
  have c : exc (J j) (univ.inf fun i => B (z i)) ≤ ∑ _ : Fin n, Real.exp (-2 * ε ^ 2 * k) * (1 / 2) ^ k :=
    ((excess_mono₃ (Finset.le_inf fun _ _ => le_rfl) le_rfl).trans (exc_finsetInf_le_sum₂ _ (fun _ => J j) _)).trans (sum_le_sum fun i _ => by rw [s]; gcongr; exact a i)
  rw [← eq, gain_samp_eq_excess]
  rw [sum_const, card_fin, nsmul_eq_mul] at c
  linarith [excess_triangle₄ (J j) (univ.inf fun i => B (z i)) (B y), s j y, mul_le_mul_of_nonneg_right b (show (0 : ℝ) ≤ (1 / 2) ^ k by positivity)]

theorem exists_packed [Nonempty α] {Φ : L.Sub ((Σ _ : α, Unit) ⊕ Unit)} (p : IsPacking Φ) (A : P → α → L.Sub Unit) [∀ a, HasLim (A · a)] (C : L.Sub (Σ _ : α, Unit)) :
    ∃ (B : P → L.Sub Unit) (_ : HasLim B) (D : _), (∀ t, rk (B t) = rk (Lin.Sub.sigma (A t)) / Fintype.card α ∧ exc D (B t) = exc C (Lin.Sub.sigma (A t)) / Fintype.card α) ∧
      ∀ Y : Samp L P, Y.size = 1 → gain y z (sampledSystem₂ ⊤ B * Y) = (∑ a, gain y z (sampledSystem₂ ⊤ (A · a) * Y)) / Fintype.card α := by
  choose V v o using fun a => HasLim.exists_on (A · a)
  obtain ⟨T, t, c, sub⟩ := Site.exists_large ((eventually_on C).and (Filter.eventually_all.2 fun a => Site.eventually_subset (v a)))
  have o (t a) : On T (A t a) := On.mono (o a t) (sub a)
  obtain ⟨g, off⟩ := exists_on_compl t Φ
  have p := p.perm g
  generalize perm g Φ = Φ at off p
  have : HasLim fun t => pack Φ (Lin.Sub.sigma (A t)) := by unfold pack; infer_instance
  have i (t) : Indep (Lin.Sub.sigma (A t)) Φ := ⟨T, Class.sigma _ (o t), off⟩
  refine ⟨_, this, pack Φ C, fun t => by simp [p.rk_pack (i t), p.excess_pack_eq_div_card ⟨T, c, off⟩ (i t)], fun Y s => ?_⟩
  obtain ⟨U, sub, u, on⟩ := On.exists_countable off
  obtain ⟨B, _, b, rfl⟩ := exists_off_top s (t.union u)
  have b' (t) : On Uᶜ (B t) := On.mono (b t) (by simp)
  have o' (t a) : On Uᶜ (A t a) := On.mono (o t a) (Set.subset_compl_comm.1 sub)
  have i {X : L.Sub (Σ _ : α, Unit)} (x : On Uᶜ X) : Indep X Φ := ⟨_, x, by rwa [compl_compl]⟩
  have e (t) : pack Φ (Lin.Sub.sigma (A t)) ⊔ B t = pack Φ (Lin.Sub.sigma fun a => A t a ⊔ B t) := by
    have : (Lin.Sub.sigma fun _ : α => B t) = (B t).pow _ := by ext x; simp [Sigma.forall, Unique.forall_iff]
    rw [sigma_sup, p.packs.pack_sup (i (Class.sigma _ (o' t))).base (i (Class.sigma _ fun _ => b' t)).base, this, p.packs.pack_pow ⟨U, on, b' t⟩]; simp
  have e' (X : Fin n → α → L.Sub Unit) (s : Finset _) : (s.inf fun i => pack Φ (Lin.Sub.sigma (X i))) = pack Φ (Lin.Sub.sigma fun a => s.inf (X · a)) := by
    induction s using Finset.induction <;> simp [p.packs.pack_top, sigma_top, sigma_inf, p.packs.pack_inf, *]
  have : HasLim fun t => pack Φ (Lin.Sub.sigma fun a => A t a ⊔ B t) := by unfold pack; infer_instance
  have m (t a) := Class.sup _ (o' t a) (b' t)
  rw [sampledSystem_mul (Class.top _) (fun t => Class.pack _ (On.inr on) (Class.sigma _ fun a => On.inl (o t a))) (Class.top _) b]
  simp only [fun a => sampledSystem_mul (Class.top _) (fun t => On.inl (o t a)) (Class.top _) b, inf_idem, gain_samp_eq_excess, e, e']
  rw [p.excess_pack_eq_div_card (i (Class.sigma _ fun a => Class.finsetInf _ fun _ _ => m _ a)) (i (Class.sigma _ (m y))), excess_sigma]; simp

theorem le_sum_gain [Nonempty α] {Φ : L.Sub ((Σ _ : α, Unit) ⊕ Unit)} (p : IsPacking Φ) (A : P → α → L.Sub Unit) [∀ a, HasLim (A · a)]
    (r : ∀ t a, rk (A t a) = 1 / 2) {C} {ε : ℝ} (e : 0 ≤ ε) (h : ∀ i, exc (Lin.Sub.sigma (A (z i))) C + ε * Fintype.card α ≤ exc (Lin.Sub.sigma (A y)) C) (k : ℕ) :
    (1 - (n + 1) * Real.exp (-2 * ε ^ 2 * k)) * (1 / 2) ^ k * Fintype.card α ^ k ≤ ∑ u : Fin k → α, gain y z (∏ i, sampledSystem₂ ⊤ (A · (u i))) := by
  obtain ⟨B, _, D, b, mix⟩ := exists_packed y z p A C
  have pos : (0 : ℝ) < Fintype.card α := by positivity
  have key (k : ℕ) (Y : Samp L P) (s : Y.size = 1) :
      gain y z (sampledSystem₂ ⊤ B ^ k * Y) * Fintype.card α ^ k = ∑ u : Fin k → α, gain y z ((∏ i, sampledSystem₂ ⊤ (A · (u i))) * Y) := by
    induction k generalizing Y with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, mul_assoc _ _ Y, ← mul_assoc (gain ..), ih _ (by simpa), sum_mul, ← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type_right]
      refine sum_congr rfl fun u _ => ?_
      rw [mul_left_comm, mix _ (by simpa), div_mul_cancel₀ _ pos.ne']; simp [Fin.prod_univ_succ, mul_assoc]
  have := le_gain_pow y z (A := B) (C := D) (fun t => by simp [(b t).1, rk_sigma, r]) e (fun i => by
    rw [(b _).2, (b _).2, div_add' _ _ _ pos.ne', excess_swap₂ _ C, excess_swap₂ _ C]
    gcongr; simp only [rk_sigma, r]; linarith [h i]) k
  have key := key k 1 (by simp)
  simp only [mul_one] at key
  rw [← key]; gcongr

end RankTwoForms.Points.Stable
