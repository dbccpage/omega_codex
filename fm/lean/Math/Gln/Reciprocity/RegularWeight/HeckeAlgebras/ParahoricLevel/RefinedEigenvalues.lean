import Gln.Reciprocity.RegularWeight.Statements.WeightChange.RefinedLimits

open PadicHodge

noncomputable section
namespace SemistableCompatibility.RefinedEigenvalueRatios
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {R Em Tp : Type} [CommRing R] (Pd : ChangeOfWeight.PlacesOverPData p m R Em Tp)
  {lam : Em → Fin m → ℤ} {α : Pd.V → Fin m → Qp p} {u : Tp → Qp p}

theorem aU_eq_prod_of_trivial_ordering (h : Pd.Ord lam α (fun _ => 1) u) (v : Pd.V) {i : ℕ} (hi : i ≤ m) :
    Pd.aU lam u v i = ∏ l : Fin m, if l.val < i then α v l else 1 := by
  simpa using h.2 v i hi

theorem prod_succ (v : Pd.V) {i : ℕ} (hi : i < m) :
    (∏ l : Fin m, if l.val < i + 1 then α v l else 1) = (∏ l : Fin m, if l.val < i then α v l else 1) * α v ⟨i, hi⟩ := by
  have e : ∀ l : Fin m, (if l.val < i + 1 then α v l else 1) =
      (if l.val < i then α v l else 1) * (if l = ⟨i, hi⟩ then α v l else 1) := fun l => by
    by_cases h1 : l.val < i
    · have : l ≠ ⟨i, hi⟩ := fun h => by rw [h] at h1; exact lt_irrefl _ h1
      rw [if_pos (by omega), if_pos h1, if_neg this, mul_one]
    · by_cases h2 : l = ⟨i, hi⟩
      · subst h2; simp
      · have : ¬ l.val < i + 1 := fun h => h2 (Fin.ext (show l.val = i by omega))
        rw [if_neg this, if_neg h1, if_neg h2, mul_one]
  rw [Finset.prod_congr rfl fun l _ => e l, Finset.prod_mul_distrib]
  simp

theorem prod_ne (hα : ∀ v l, α v l ≠ 0) (v : Pd.V) (i : ℕ) : (∏ l : Fin m, if l.val < i then α v l else 1) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun l _ => by split_ifs <;> simp [hα]
theorem tri_div (a : ℕ) : (a + 1) * (a + 1 - 1) / 2 = a * (a - 1) / 2 + a := by
  rcases a with _ | a
  · simp
  · have : (a + 1 + 1) * (a + 1 + 1 - 1) = (a + 1) * (a + 1 - 1) + 2 * (a + 1) := by
      simp only [Nat.add_sub_cancel]; ring
    rw [this, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

theorem mem_of (S : Subfield (Qp p)) (hO : Pd.Ord lam α (fun _ => 1) u) (hα : ∀ v l, α v l ≠ 0)
    (hαS : ∀ v l, α v l ∈ S) (hπ : ∀ v, ∀ δ ∈ Pd.T v, Pd.π v δ ∈ S) (t : Tp) : u t ∈ S := by
  have key : ∀ v, ∀ i ≤ m, u (Pd.tU v i) ∈ S := fun v i hi => by
    have hA := aU_eq_prod_of_trivial_ordering Pd hO v hi
    have hne := prod_ne Pd hα v i
    rw [← hA] at hne
    unfold ChangeOfWeight.PlacesOverPData.aU at hA hne
    have h1 := left_ne_zero_of_mul hne
    have h2 := right_ne_zero_of_mul hne
    have h0 := left_ne_zero_of_mul h1
    have hu : u (Pd.tU v i) = (∏ l : Fin m, if l.val < i then α v l else 1) /
        ((((p : Qp p) ^ Pd.f v) ^ (i * (i - 1) / 2)) *
          ∏ δ ∈ Pd.T v, Pd.π v δ ^ PeriodModule.partialWeightSum (fun a : Fin m => lam (Pd.em v δ) a.rev) i) := by
      rw [← hA]; field_simp
    rw [hu]
    refine div_mem (prod_mem fun l _ => ?_) (mul_mem (pow_mem (pow_mem (natCast_mem _ _) _) _)
      (prod_mem fun δ hδ => zpow_mem (hπ v δ hδ) _))
    split_ifs
    · exact hαS v l
    · exact one_mem _
  rw [hO.1.2 t]
  exact prod_mem fun v _ => prod_mem fun i _ => pow_mem (key v i (Nat.lt_succ_iff.1 i.2)) _

theorem ratio (hO : Pd.Ord lam α (fun _ => 1) u) (hα : ∀ v l, α v l ≠ 0) (v : Pd.V) (w : ℕ → Qp p)
    (hw : ∀ k ≤ m, w k * ((p : Qp p) ^ Pd.f v) ^ (k * (k - 1) / 2) = Pd.aU lam u v k) :
    (∀ k ≤ m, w k ≠ 0) ∧ ∀ a (ha : a < m), ((p : Qp p) ^ Pd.f v) ^ a * w (a + 1) / w a = α v ⟨a, ha⟩ := by
  have hq : ((p : Qp p) ^ Pd.f v) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hwk : ∀ k ≤ m, w k = (∏ l : Fin m, if l.val < k then α v l else 1) / ((p : Qp p) ^ Pd.f v) ^ (k * (k - 1) / 2) :=
    fun k hk => by rw [← aU_eq_prod_of_trivial_ordering Pd hO v hk, ← hw k hk]; field_simp
  refine ⟨fun k hk => by rw [hwk k hk]; exact div_ne_zero (prod_ne Pd hα v k) (pow_ne_zero _ hq), fun a ha => ?_⟩
  rw [hwk a ha.le, hwk (a + 1) ha, prod_succ Pd v ha, tri_div, pow_add]
  have := prod_ne Pd hα v a
  field_simp
theorem ratio2 (hO : Pd.Ord lam α (fun _ => 1) u) (hα : ∀ v l, α v l ≠ 0) (v : Pd.V) (c : ℕ → Tp)
    (hc : ∀ k ≤ m, c k = Pd.tU v k) :
    (∀ k ≤ m, u (c k) * ∏ d ∈ Pd.T v, Pd.π v d ^ PeriodModule.partialWeightSum (fun a : Fin m => lam (Pd.em v d) a.rev) k ≠ 0) ∧
    ∀ a (ha : a < m), ((p : Qp p) ^ Pd.f v) ^ a *
      (u (c (a + 1)) * ∏ d ∈ Pd.T v, Pd.π v d ^ PeriodModule.partialWeightSum (fun a : Fin m => lam (Pd.em v d) a.rev) (a + 1)) /
      (u (c a) * ∏ d ∈ Pd.T v, Pd.π v d ^ PeriodModule.partialWeightSum (fun a : Fin m => lam (Pd.em v d) a.rev) a) = α v ⟨a, ha⟩ :=
  ratio Pd hO hα v _ fun k hk => by
    rw [hc k hk]; unfold ChangeOfWeight.PlacesOverPData.aU; ring
theorem last {K : Type} [Field K] (qv Q W1 V1 W2 V2 α1 α2 : K) (a1 a2 : ℕ) (hq : qv = Q)
    (h1 : Q ^ a1 * W1 / V1 = α1) (h2 : Q ^ a2 * W2 / V2 = α2) (heq : qv ^ a1 * W1 / V1 = qv * (qv ^ a2 * W2 / V2)) :
    α1 = Q * α2 := by
  subst hq; rw [← h1, ← h2]; exact heq
end SemistableCompatibility.RefinedEigenvalueRatios
