import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Product
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.BalancedLattices
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.SampledSystems
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Lift

noncomputable section
namespace RankTwoForms.Component.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {A A' : P → K.Sub Unit} {G G' Y : K.Mod Unit} {e e' m : P → ℝ}
  {V V' : Samp K P} {δ δ' x y y' T μ Λ : ℝ} {S : Set Site} {N : K.Sub Unit}

def miss (A : P → K.Sub Unit) (G : K.Mod Unit) (e : P → ℝ) (z : P) : ℝ := len G (ball (e z) ⊔ sub (A z)) + len (ball (e z)) (G ⊔ sub (A z))

theorem bdd_miss (b : Bdd e) (l : G ≤ ball 0) (v : ball 0 ≲ G) : Bdd (miss A G e) := by
  obtain ⟨⟨c, b⟩, t, v⟩ := And.intro b v
  refine .add (.of_mem (a := 0) (b := |c| * Nat.card Unit) fun z => ⟨len_nonneg .., len_le_mul_card (abs_nonneg _) (le_sup_of_le_left ?_)⟩)
    (.of_mem (a := 0) (b := |t + c| * Nat.card Unit) fun z => ⟨len_nonneg .., len_le_mul_card (abs_nonneg _) (le_sup_of_le_left (le_trans ?_ v))⟩)
  · simpa using twist_le_twist ((le_of_abs_le (b z)).trans (le_abs_self c)) l
  · simp only [twist_ball]; gcongr ball ?_; linarith [le_abs_self (t + c), neg_le_of_abs_le (b z)]

def HasExponent (w : Weight P) (V : Samp K P) (e : P → ℝ) (δ : ℝ) : Prop :=
  Bdd e ∧ ∃ (A G : _) (_ : HasLim A), sampledSystem₂ ⊤ A = V ∧ G ≤ ball 0 ∧ ball 0 ≲ G ∧ w (miss A G e) ≤ δ

namespace HasExponent

theorem congr (h : HasExponent w V e δ) (q : ∀ z, e z = e' z) (l : δ ≤ δ') : HasExponent w V e' δ' := by
  obtain ⟨b, A, G, i, s, u, v, k⟩ := h
  exact funext q ▸ ⟨b, A, G, i, s, u, v, k.trans l⟩

theorem exists_off (h : HasExponent w V e δ) (c : S.Countable) : ∃ (A G : _) (_ : HasLim A) (T : Set Site), T.Countable ∧ Disjoint S T ∧
    (∀ z, On T (A z)) ∧ Lies T G ∧ sampledSystem₂ ⊤ A = V ∧ G ≤ ball 0 ∧ ball 0 ≲ G ∧ w (miss A G e) ≤ δ := by
  obtain ⟨-, A, G, _, rfl, u, ⟨t, v⟩, k⟩ := h
  obtain ⟨⟨T, t', -, a⟩, U, u', g⟩ := And.intro (exists_common_sites ⊤ A) (exists_lies G)
  obtain ⟨π, d⟩ := Site.exists_disjoint (t'.union u') c
  refine ⟨fun z => perm π (A z), move π G, inferInstance, _, (t'.union u').image π, d, fun z => On.image (On.inl (a z)) π, Lies.image (Lies.inr g) π,
    by simpa using sampled_perm π ⊤ A, by simpa, ⟨t, by simpa using v⟩, (w.congr fun z => ?_).trans_le k⟩
  rw [miss, miss, ← len_move π G, ← len_move π (ball _) (G ⊔ _)]; simp [move_sub]

protected theorem one : HasExponent w (1 : Samp K P) (fun _ => 0) 0 :=
  ⟨.const _, fun _ => ⊥, ball 0, inferInstance, rfl, le_rfl, by within, by unfold miss; simp⟩

variable [w.IsMean]

protected theorem mul (h : HasExponent w V e (δ * y)) (h' : HasExponent w V' e' (δ' * y')) (r : ∀ z, V.rank z = y) (r' : ∀ z, V'.rank z = y') :
    HasExponent w (V * V') (fun z => e z + e' z) ((δ + δ') * (y * y')) := by
  obtain ⟨A, G, _, S, c, -, a, g, rfl, u, v, k⟩ := h.exists_off Set.countable_empty
  obtain ⟨A', G', _, T, -, d, a', g', rfl, u', v', k'⟩ := h'.exists_off c
  have a' (z) := On.compl (a' z) d
  have g' := Lies.compl g' d
  have l : G' • G ≤ ball 0 := (smul_le_self u').trans u
  have i : ball 0 ≲ G' • G := v.trans (within_smul v')
  refine ⟨h.1.add h'.1, fun z => A z ⊔ A' z, G' • G, inferInstance, by simp [sampledSystem_mul (Class.top _) a (Class.top _) a'], l, i, ?_⟩
  refine (w.mono (g := fun z => miss A G e z * y' + miss A' G' e' z * y) (fun z => ?_) (bdd_miss (h.1.add h'.1) l i)
    (((bdd_miss h.1 u v).mul (.const _)).add ((bdd_miss h'.1 u' v').mul (.const _)))).trans ?_
  · have p := len_smul_target_le (a z) (a' z) (Z := G') (N := ball (e' z)) (Y := G) (M := ball (e z)) (by within) (by within)
    have q := len_smul_target_le (a z) (a' z) (N := G') (Z := ball (e' z)) (M := G) (Y := ball (e z)) (by within) (by within)
    have s : span G = ⊤ := by obtain ⟨t, v⟩ := v; simpa using span.mono v
    have s' : span G' = ⊤ := by obtain ⟨t, v⟩ := v'; simpa using span.mono v
    simp only [Samp.rank_sampledSystem] at r r'
    simp only [s, s', span_ball, r, r', ball_smul, twist_ball, add_comm (e' z), pow_unit] at p q
    unfold miss; linarith
  · rw [w.map_add, w.mul_const, w.mul_const]
    obtain ⟨z⟩ := w.nonempty
    nlinarith [r z ▸ Samp.rank_nonneg _ z, r' z ▸ Samp.rank_nonneg _ z]

protected theorem pow (h : HasExponent w V e (δ * y)) (r : ∀ z, V.rank z = y) (n : ℕ) : HasExponent w (V ^ n) (fun z => n * e z) (n * δ * y ^ n) := by
  induction n with
  | zero => simpa using HasExponent.one
  | succ n k => exact (k.mul h (by simp [r]) r).congr (by simp [add_mul]) (by simp [pow_succ, add_mul])

theorem of_fibre (s : V.Steady w) (z : V.size = 1) (r : ∀ z, V.rank z = y) {J} (j : Samp.IsSub J (V.map red)) {U : Set P}
    (h : (w fun z => |J.rank z - Uᶜ.indicator (fun _ => y) z|) < δ) : ∀ᶠ θ in 𝓝[>] 0, HasExponent w V (U.indicator fun _ => θ) (θ * δ) := by
  have top : V.source = ⊤ := eq_of_le_of_rk_le le_top (by simpa [Samp.size] using z.ge)
  have e := top ▸ V.sampled_source_kernel
  rw [Samp.map, top] at j
  obtain ⟨J, -, rfl⟩ := Samp.isSub_iff.1 j
  obtain ⟨X, rfl⟩ := red_surjective J
  have r (z) : exc ⊤ (V.kernel z) = y := top ▸ r z
  simp only [Samp.rank_sampledSystem] at h
  filter_upwards [self_mem_nhdsWithin, (w.tendsto_limShare V.kernel X).eventually_lt_const
    ((Weight.SteadyUnderRelations.steady s X).trans_lt (lt_add_of_pos_right _ (sub_pos.2 h)))] with θ (p : 0 < θ) k
  have l : lat X ⊔ ball θ ≤ ball 0 := sup_le (lat_le_ball _) (ball_le_ball p.le)
  have b : Bdd (U.indicator fun _ => θ) := .indicator _ (.const _)
  have d : Bdd fun z => excMod θ X (V.kernel z) := bdd_excMod ..
  refine ⟨b, _, _, inferInstance, e, l, by within, (w.mono (g := fun z => θ * (|exc (red X) (red (V.kernel z)) - Uᶜ.indicator (fun _ => y) z| +
    (excMod θ X (V.kernel z) - exc (red X) (red (V.kernel z))))) (fun z => ?_) (bdd_miss b l (by within))).trans ?_⟩
  · have a : len (lat X ⊔ ball θ) (ball θ ⊔ sub (V.kernel z)) = θ * excMod θ X (V.kernel z) := by
      rw [len_sup_of_le le_sup_left, excMod, sup_comm]; field_simp
    have c := len_eq_of_le_left l (ball θ ⊔ sub (V.kernel z))
    have t := len_target (ball 0) (V.kernel z) p.le
    have i := red_le_excMod (X := X) (Y := V.kernel z) p
    simp only [twist_ball, add_zero, span_ball, r, ← sup_assoc, sup_right_idem] at t c
    by_cases u : z ∈ U
    · simp [miss, u, a, len_of_le (Y := ball θ) (Z := lat X ⊔ ball θ ⊔ _) (le_sup_of_le_left le_sup_right), abs_of_nonneg (exc_nonneg ..)]
    · simp only [miss, u, not_false_eq_true, Set.indicator_of_notMem, Set.mem_compl_iff, Set.indicator_of_mem, len_of_le (le_sup_of_le_left l)]
      nlinarith [neg_le_abs (exc (red X) (red (V.kernel z)) - y)]
  · rw [w.const_mul, w.map_add, w.map_sub]; gcongr; unfold Weight.share at k; linarith

omit [w.IsMean] in
theorem lenHull_le [HasLim A] (h : HasExponent w V (fun z => T - m z) (δ * y)) (r : ∀ z, V.rank z = y) (ρ : ∀ z, exc N (A z) = x) (l : Y ≤ lat N)
    (p : 0 < T) (u : 0 ≤ μ) (le : μ ≤ Λ) (x0 : 0 ≤ x) (y0 : 0 ≤ y) : y * w.lenHull Λ Y (vanish (lat N) A m) ≤
      μ * y * w.lenShare (vanish (lat N) A m) Y + T * ((sampledSystem₂ N A * V).hull w Λ - y * (sampledSystem₂ N A).hullAt w T μ) + 2 * Λ * (δ * y * x) := by
  obtain ⟨⟨S₁, c, n, a⟩, S₂, c', o⟩ := And.intro (exists_common_sites N A) (exists_lies Y)
  obtain ⟨A', G, _, U, -, d, a', g, rfl, i, v, k⟩ := h.exists_off (c.union c')
  have a (z) : On (S₁ ∪ S₂) (A z) := On.inl (a z)
  have a' (z) := On.compl (a' z) d
  have b : Bdd m := by simpa using (Bdd.const T).sub h.1
  have l0 := u.trans le
  simp only [Samp.rank_sampledSystem] at r
  have k {f : P → ℝ} (n : ∀ z, 0 ≤ f z) (l : ∀ z, f z ≤ miss A' G (fun z => T - m z) z * x) : w f ≤ δ * y * x := by
    have b := (bdd_miss (A := A') h.1 i v).mul (.const x)
    exact (w.mono l (b.of_le n l) b).trans (by rw [w.mul_const]; gcongr)
  have j : G • Y ≤ lat N := (smul_le_self i).trans l
  have h₁ := w.mul_lenHull_le_smul a a' y Λ l (Z := G) (N := ball 0) (by within) m fun z => T - m z
  have h₂ := w.lenShare_smul_vanish_le a a' (Z := G) (N := ball 0) (Y := Y) (M := lat N) (by within) (by within) m fun z => T - m z
  have h₃ := w.mul_hullAt_le_smul a a' y T μ (ball 0) (lat N)
  have h₄ := (sampledSystem₂ N A * sampledSystem₂ ⊤ A').hullAt_le_hull w T Λ
  nth_rw 1 [sampledSystem_mul (On.inl n) a (Class.top _) a'] at h₄
  simp only [ball_smul, twist_zero, add_sub_cancel, pow_unit, span_ball, span_lat, r, ρ, sub_self, posPart_zero, zero_mul, Weight.const, mul_zero,
    zero_add, add_zero, inf_top_eq, Samp.hullAt_sampled] at h₁ h₂ h₃ h₄ ⊢
  rw [Weight.hullAt, div_le_iff₀ p] at h₄
  rw [Weight.hullAt.eq_1 _ _ _ _ fun z => A z ⊔ A' z, le_div_iff₀ p] at h₃
  grw [k (f := fun z => _ * x) (fun z => mul_nonneg (len_nonneg ..) x0) fun z => by
    gcongr; refine le_add_of_nonneg_of_le (len_nonneg ..) ?_; rw [twist_ball, add_zero]; gcongr; simp] at h₁
  grw [k (f := fun z => _ * exc _ _) (fun z => mul_nonneg (len_nonneg ..) (exc_nonneg ..)) fun z =>
    mul_le_mul (by simp [miss, vanish_ball, len_nonneg]) (ρ z ▸ excess_mono₃ (le_lat_iff.1 l).1 le_rfl) (exc_nonneg ..) (add_nonneg (len_nonneg ..) (len_nonneg ..))] at h₂
  rw [w.mul_const, ← w.lenShare_def] at h₂
  have q : lat N ≲ᵤ vanish (lat N) (fun z => A z ⊔ A' z) fun _ => T := by within_all
  generalize (vanish (lat N) (fun z => A z ⊔ A' z) fun _ => T) = B at *
  have h₅ := w.lenHull_add_quot Λ j B
  have h₆ := w.lenHull_le_quot_add μ (lat N) (G • Y) B
  have h₇ : w.lenHull μ (lat N) (fun z => B z ⊔ G • Y) ≤ w.lenHull Λ (lat N) fun z => B z ⊔ G • Y := w.lenHull_mono le le_rfl fun _ => le_rfl
  have z := k (f := fun _ => 0) (fun _ => le_rfl) fun z => mul_nonneg (add_nonneg (len_nonneg ..) (len_nonneg ..)) x0
  rw [w.const, mul_zero] at z
  nlinarith

end HasExponent
end RankTwoForms.Component.Frames
