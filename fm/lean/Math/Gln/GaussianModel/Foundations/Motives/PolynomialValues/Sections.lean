import Gln.GaussianModel.Foundations.Motives.PolynomialValues.Defs
import Gln.GaussianModel.Foundations.Motives.Reductions.Curve
import Gln.GaussianModel.Foundations.Slopes.TensorSlopes02

noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Set GaussianFoundations.Flag
open Rules (IsOpenProfile mass comass)
open scoped ENNReal
variable {L : Lin} [World L]

namespace Values
variable {y : L.SubspaceFlag} {a b : ℝ}

def surplus (y : L.SubspaceFlag) (a : ℝ) : ℝ := ∫ x, max (x - a) 0 ∂y.law

theorem antitone_rk (y : L.SubspaceFlag) : Antitone fun t => rk (y t) := fun _ _ l => rk_mono (y.antitone l)
theorem surplus_nonneg (y : L.SubspaceFlag) (a) : 0 ≤ surplus y a := integral_nonneg fun _ => le_max_right ..

theorem integral_rk (y : L.SubspaceFlag) (a b) : ∫ t in a..b, rk (y t) = surplus y a - surplus y b := by
  rw [surplus, surplus, ← (y.integral_above a).2, ← (y.integral_above b).2]
  exact (intervalIntegral.integral_Ioi_sub_Ioi' (y.integral_above a).1 (y.integral_above b).1).symm

theorem le_surplus_sub (y : L.SubspaceFlag) (l : a ≤ b) : (b - a) * rk (y b) ≤ surplus y a - surplus y b := by
  simpa [integral_rk] using intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => rk (y b)) l (by simp) (antitone_rk y).intervalIntegrable
    fun _ m => antitone_rk y m.2

theorem surplus_sub_le (y : L.SubspaceFlag) (l : a ≤ b) : surplus y a - surplus y b ≤ (b - a) * rk (y a) := by
  simpa [integral_rk] using intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => rk (y a)) l (antitone_rk y).intervalIntegrable (by simp)
    fun _ m => antitone_rk y m.1

theorem surplus_anti (y : L.SubspaceFlag) (l : a ≤ b) : surplus y b ≤ surplus y a := by
  linarith [le_surplus_sub y l, mul_nonneg (sub_nonneg.2 l) (rk_nonneg (y b))]

theorem surplus_le_add (y : L.SubspaceFlag) (l : a ≤ b) : surplus y a ≤ surplus y b + (b - a) := by
  linarith [surplus_sub_le y l, mul_le_of_le_one_right (sub_nonneg.2 l) (rk_le_one (y a))]

theorem surplus_of_le (h : y.LawSupportedIn (Ici a)) : surplus y a = y.mean - a := by
  rw [surplus, integral_congr_ae (h.mono fun x m => max_eq_left (sub_nonneg.2 m) : ∀ᵐ x ∂y.law, max (x - a) 0 = x - a),
    integral_sub y.integrable (integrable_const _)]
  simp [mean]

theorem surplus_of_ge (h : y.LawSupportedIn (Iic a)) : surplus y a = 0 :=
  integral_eq_zero_of_ae (Eventually.mono h fun _ m => max_eq_right (sub_nonpos.2 m))

theorem exists_limit {T α : Type*} [SemilatticeSup T] [Nonempty T] [Lattice α] [OrderBot α] [RankLattice α] [CompleteSpace α] {X : T → α}
    (h : Antitone X) : ∃ Y, Tendsto X atTop (𝓝 Y) := by
  have c := (tendsto_atTop_ciInf (f := fun t => rk (X t)) (fun _ _ l => rk_mono (h l)) ⟨0, forall_mem_range.2 fun _ => rk_nonneg _⟩).cauchySeq
  rw [Metric.cauchySeq_iff'] at c
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε p => (c ε p).imp fun N k n l => ?_)
  rw [GaussianFoundations.dist_of_le (h l)]; linarith [(abs_lt.1 (k n l)).1]

theorem exists_stack {m : L.SubspaceFlag} {k : ℝ → L.Sub Unit} {B c H H' : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c) (sc : m.LawSupportedIn (Icc (-B) B)) (z : m.mean = 0)
    (i : ∀ s t, Indep (m s) (k t)) (hm : ∀ t, Bdl (m t) ∧ ht (m t) ≤ H') (mono : MonotoneOn k (Icc (-B) B))
    (hk : ∀ t ∈ Icc (-B) B, Bdl (k t) ∧ ht (k t) ≤ H ∧ rk (k t) = 1 - c * (B - t)) :
    ∃ X, (Bdl X ∧ ht X ≤ H + 2 * B * c * H') ∧ 1 - c * B ≤ rk X ∧ (∀ t ∈ Icc (-B) B, X ≤ m t ⊔ k t) ∧ ∀ A, (∀ t, On A (m t ⊔ k t)) → On A X := by
  let X (T : Finset (Icc (-B) B)) := T.inf fun t => m t ⊔ k t
  let P (X : L.Sub Unit) (t : ℝ) := Bdl X ∧ m t ≤ X ∧ X ≤ m t ⊔ k t ∧
    ht X ≤ (1 - rk (m t)) * H + c * (B - t) * ht (m t) + c * (B + t) * H' ∧ 1 - rk X ≤ c * ((B - t) * (1 - rk (m t)) + t + surplus m t)
  have next {X s t} (hs : s ∈ Icc (-B) B) (h : t ∈ Icc (-B) B) (l : s ≤ t) : P X s → P (X ⊓ (m t ⊔ k t)) t := by
    rintro ⟨b, l1, l2, u, r⟩
    obtain ⟨bk, hk, rk⟩ := hk t h
    have b' := Bdl.sup (hm t).1 bk
    have e : X ⊔ (m t ⊔ k t) = m s ⊔ k t := le_antisymm
      (sup_le (l2.trans (sup_le_sup_left (mono hs h l) _)) (sup_le_sup_right (m.antitone l) _)) (sup_le_sup l1 le_sup_right)
    have h1 := ht_sup_add_inf b b'
    have h2 := rk_sup_add_inf X (m t ⊔ k t)
    rw [e, (i s t).ht_sup (hm s).1 bk, (i t t).ht_sup (hm t).1 bk, rk] at h1
    rw [e, (i s t).rk_sup, (i t t).rk_sup, rk] at h2
    refine ⟨Bdl.inf b b', le_inf ((m.antitone l).trans l1) le_sup_left, inf_le_right, ?_, ?_⟩
    · linarith [mul_le_mul_of_nonneg_left hk (sub_nonneg.2 (antitone_rk m l)), mul_le_mul_of_nonneg_left (hm s).2 (mul_nonneg hc (sub_nonneg.2 l))]
    · linarith [mul_le_mul_of_nonneg_left (surplus_sub_le m l) hc]
  have all T (t : Icc (-B) B) (l : ∀ s ∈ T, s ≤ t) : P (X T ⊓ (m t ⊔ k t)) t := by
    induction T using Finset.induction_on_max generalizing t with
    | empty =>
      refine next ⟨le_rfl, by linarith⟩ t.2 t.2.1 ?_
      simp [P, X, (lawSupportedIn_Icc_iff.1 sc).1, surplus_of_le (sc.mono Icc_subset_Ici_self), z]
    | insert s T lt ih =>
      exact next s.2 t.2 (l s (by simp)) (by simpa only [X, Finset.inf_insert, inf_comm] using ih s fun _ m => (lt _ m).le)
  have last T : Bdl (X T ⊓ (m B ⊔ k B)) ∧ ht (X T ⊓ (m B ⊔ k B)) ≤ H + 2 * B * c * H' ∧ 1 - c * B ≤ rk (X T ⊓ (m B ⊔ k B)) := by
    have h : B ∈ Icc (-B) B := ⟨by linarith, le_rfl⟩
    obtain ⟨b, -, -, u, r⟩ := all T ⟨B, h⟩ fun s _ => s.2.2
    rw [surplus_of_ge (sc.mono Icc_subset_Iic_self)] at r
    exact ⟨b, by linarith [mul_nonneg (rk_nonneg (m B)) ((ht_nonneg (hk B h).1).trans (hk B h).2.1)], by linarith⟩
  obtain ⟨Y, t⟩ := exists_limit (X := fun T => X T ⊓ (m B ⊔ k B)) fun _ _ l => inf_le_inf_right _ (Finset.inf_mono l)
  refine ⟨Y, bdl_and_height_le_of_tendsto t tendsto_const_nhds (.of_forall fun T => ⟨(last T).1, (last T).2.1⟩),
    (isClosed_le continuous_const continuous_rk).mem_of_tendsto t (.of_forall fun T => (last T).2.2), fun s h => le_of_tendsto t ?_, fun A o => ?_⟩
  · filter_upwards [eventually_ge_atTop ({⟨s, h⟩} : Finset (Icc (-B) B))] with T l
    exact inf_le_of_left_le (Finset.inf_le (f := fun t : Icc (-B) B => m t ⊔ k t) (l (Finset.mem_singleton_self _)) :)
  · exact On.of_tendsto t (.of_forall fun T => (On A).inf ((On A).finsetInf fun _ _ => o _) (o B))

theorem exc_finsetInf_le_sum₃ {β : Type*} (s : Finset β) (X : β → L.Sub Unit) (Y : L.Sub Unit) : exc Y (s.inf X) ≤ ∑ i ∈ s, exc Y (X i) := by
  induction s using Finset.cons_induction with
  | empty => simp [exc]
  | cons a s n ih => rw [Finset.inf_cons, Finset.sum_cons]; grw [excess_inf_le₂, ih]

end Values
open Values
variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {C : Curve D Z} {w : ℕ} {ψ : Z → ℝ} {t b : ℝ}

theorem Curve.K_smul (C : Curve D Z) (o : IsOpenProfile ψ) (e : C.energy ψ ≠ ∞) (h : t ∈ Icc 0 b) (m : b * mass ψ < w) :
    Bdl (C.K w (t • ψ)) ∧ ht (C.K w (t • ψ)) ≤ b * comass ψ + b ^ 2 * (C.energy ψ).toReal / w ∧ rk (C.K w (t • ψ)) = 1 - mass ψ / w * t := by
  have ⟨p, q, r⟩ := And.intro (Rules.mass_nonneg o.profile) (And.intro (Rules.comass_nonneg o.profile) (h.1.trans h.2))
  have m' : mass (t • ψ) < w := by rw [Rules.mass_smul]; nlinarith [h.2]
  obtain rfl | a := h.1.eq_or_lt
  · rw [zero_smul, C.K_zero (by simpa using m')]; exact ⟨by simp, by rw [ht_top]; positivity, by simp⟩
  have e' : C.energy (t • ψ) ≠ ∞ := by rw [C.energy_const_smul o a]; finiteness
  refine ⟨(C.bdl_K (o.smul h.1) m').2 e', (C.ht_K_le (o.smul h.1) m' e').trans ?_, by rw [C.rk_K (o.smul h.1) m', Rules.mass_smul]; ring⟩
  rw [C.energy_const_smul o a, ENNReal.toReal_ofReal_mul _ _ (sq_nonneg t), Rules.comass_smul]
  have := h.2; gcongr

namespace Background
variable (S : Background C w)

theorem top_nonneg : 0 ≤ S.top := mul_nonneg S.bound_pos.le (Finset.sum_nonneg fun i _ => Rules.mass_nonneg (S.profiles.1 i).profile)
theorem two_top_lt : 2 * S.top < w := S.wide
include S in
theorem width_pos : (0 : ℝ) < w := by linarith [S.top_nonneg, S.two_top_lt]

theorem mass_lt (i) : 2 * S.bound * mass (S.ψ i) < w := by
  have := Finset.single_le_sum (fun i _ => Rules.mass_nonneg (S.profiles.1 i).profile) (Finset.mem_univ i)
  nlinarith [S.wide, S.bound_pos]

theorem mass_smul_lt (i) (h : t ≤ 2 * S.bound) : mass (t • S.ψ i) < w := by
  rw [Rules.mass_smul]; nlinarith [S.mass_lt i, Rules.mass_nonneg (S.profiles.1 i).profile]

theorem isSections : S.IsSections S.sections := by
  have p := S.width_pos
  choose X b r l o using fun i => exists_stack (k := fun t => C.K w ((S.bound - t) • S.ψ i)) S.bound_pos.le
    (div_nonneg (Rules.mass_nonneg (S.profiles.1 i).profile) p.le) (S.isMark i).1 (S.isMark i).2
    (fun s _ => (On.indep_compl (C.on_K ..) ((S.isMark i).3 s)).symm) (S.ht_mark i)
    (fun s hs t ht l => C.K_anti ((S.profiles.1 i).smul (sub_nonneg.2 ht.2)) ((S.profiles.1 i).smul (sub_nonneg.2 hs.2))
      (S.mass_smul_lt i (by linarith [hs.1])) (smul_le_smul_of_nonneg_right (by linarith) (S.profiles.1 i).1))
    fun t h => C.K_smul (S.profiles.1 i) (S.profiles.2 i) ⟨sub_nonneg.2 h.2, by linarith [h.1]⟩ (S.mass_lt i)
  refine Classical.epsilon_spec (p := S.IsSections) ⟨Finset.univ.inf X, Bdl.finsetInf fun i _ => (b i).1, ?_, ?_,
    fun i τ h => (Finset.inf_le (Finset.mem_univ i)).trans (l i τ h),
    fun h => (On _).finsetInf fun i _ => o i _ fun t => (On _).sup (On.inr (h i t)) (On.inl (C.on_K ..))⟩
  · have := (exc_finsetInf_le_sum₃ .univ X ⊤).trans (Finset.sum_le_sum (g := fun i => mass (S.ψ i) / w * S.bound) fun i _ => by
      simpa [exc, add_comm] using r i)
    rw [← Finset.sum_mul, ← Finset.sum_div, div_mul_eq_mul_div, le_div_iff₀ p] at this
    simp only [exc, top_sup_eq, rk_top, Nat.card_unique, Nat.cast_one] at this
    rw [top]; linarith
  · exact (ht_finsetInf_le fun i _ => (b i).1).trans (Finset.sum_le_sum fun i _ => (b i).2.trans_eq (by field_simp))

end Background
end GaussianFoundations.Motives
