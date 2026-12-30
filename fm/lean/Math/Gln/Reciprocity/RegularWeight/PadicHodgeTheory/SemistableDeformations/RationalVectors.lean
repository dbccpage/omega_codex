import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.IntegralFrobeniusEigenvalues
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.DivisionByXi
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.PeriodMatrixInvariants
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.LiftingRingStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Filtrations
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.TraceForm
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.Twist
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G Ideal

open BreuilKisin
namespace SemistableCompatibility.RationalVectorModule
noncomputable section
variable {p : ℕ} [Fact p.Prime] {K : PadicCoeffField p} {u : Fl p} {N : ℕ}

def Mod (S : Subring (Ainf p)) (O : Subring (B0 p)) (h : ∀ s ∈ S, i0 s ∈ O)
    (G : Matrix (Fin N) (Fin N) (B0 p)) : Submodule S (Fin N → Ainf p) where
  carrier := {a | ∀ i, (G *ᵥ (i0 ∘ a)) i ∈ O}
  zero_mem' i := by
    rw [show i0 ∘ (0 : Fin N → Ainf p) = 0 from funext fun _ => map_zero _, Matrix.mulVec_zero]
    exact zero_mem _
  add_mem' {a b} ha hb i := by
    rw [show i0 ∘ (a + b) = i0 ∘ a + i0 ∘ b from funext fun _ => map_add _ _ _, Matrix.mulVec_add]
    exact add_mem (ha i) (hb i)
  smul_mem' s a ha i := by
    rw [show i0 ∘ (s • a) = i0 s.1 • i0 ∘ a from funext fun _ => map_mul _ _ _, Matrix.mulVec_smul]
    exact mul_mem (h _ s.2) (ha i)

theorem sum_eq {A : Type} [CommRing A] (S : Subring A) {d : ℕ} (m : Fin d → Fin N → A) (s : Fin d → S) :
    ∑ i, s i • m i = (Matrix.of m)ᵀ *ᵥ fun i => (s i).1 := by
  funext j
  simp [Matrix.mulVec, dotProduct, Subring.smul_def, mul_comm]

theorem ind_p (S : Subring (Ainf p)) (M : Submodule S (Fin N → Ainf p))
    (sat : ∀ x, (p : S) • x ∈ M → x ∈ M) {v : Fl p} (h0 : v ≠ 0) (h1 : nF v < 1) (hv : tm v ∈ S) {d : ℕ}
    {m : Fin d → Fin N → Ainf p} (hm : Ind (span {(p : S), ⟨tm v, hv⟩}) M m) (s : Fin d → S)
    (hs : ∀ j, c0 ((∑ i, s i • m i) j) = 0) (i) : c0 (s i).1 = 0 := by
  have H : ∀ (n : ℕ) (s : Fin d → S), (∀ j, c0 ((∑ i, s i • m i) j) = 0) → ∀ i, v ^ n ∣ c0 (s i).1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro s hs
      choose y hy using fun j => (p_dvd_iff _).2 (hs j)
      have e : ∑ i, s i • m i = (p : S) • y := funext hy
      have hy : y ∈ M := sat _ (e ▸ sum_mem fun i _ => M.smul_mem _ (hm.1 i))
      choose a b hab using fun i => mem_span_pair.1
        (hm.2 s (e ▸ Submodule.smul_mem_smul (subset_span (by simp)) hy) i)
      have e1 : ∀ i, c0 (s i).1 = v * c0 (b i).1 := fun i => by
        rw [← hab]
        change c0 ((a i).1 * (p : Ainf p) + (b i).1 * tm v) = _
        rw [map_add, map_mul, map_mul, c0_p, coeffZero_teichmuller]; ring
      intro i
      rw [e1, pow_succ']
      refine mul_dvd_mul_left _ (ih b (fun j => mul_left_cancel₀ h0 ?_) i)
      rw [mul_zero, ← hs j, Finset.sum_apply, Finset.sum_apply, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change v * c0 ((b i).1 * m i j) = c0 ((s i).1 * m i j)
      rw [map_mul, map_mul, e1, mul_assoc]
  obtain ⟨e, he⟩ := exists_pb_dvd_pow_of_nF_lt_one h1
  exact tilt_eq_zero_of_forall_pFlat_pow_dvd fun k => (pow_dvd_pow_of_dvd he k).trans (pow_mul v e k ▸ H _ s hs i)

theorem ind_S (S : Subring (Ainf p)) (sat : ∀ a : Ainf p, p * a ∈ S → a ∈ S) {d : ℕ}
    {m : Fin d → Fin N → Ainf p}
    (h : ∀ s : Fin d → S, (∀ j, c0 ((∑ i, s i • m i) j) = 0) → ∀ i, c0 (s i).1 = 0)
    (s : Fin d → S) (hs : ∑ i, s i • m i = 0) (i) : (s i).1 = 0 := by
  have H : ∀ (n : ℕ) (s : Fin d → S), ∑ i, s i • m i = 0 → ∀ i, (p : Ainf p) ^ n ∣ (s i).1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro s hs
      choose b hb using fun i => (p_dvd_iff _).2 (h s (fun j => by rw [hs]; exact map_zero _) i)
      intro i
      rw [hb, pow_succ']
      refine mul_dvd_mul_left _ (ih (fun i => ⟨b i, sat _ (hb i ▸ (s i).2)⟩)
        (funext fun j => mul_left_cancel₀ p_ne_A ?_) i)
      rw [Pi.zero_apply, mul_zero, ← Pi.zero_apply (M := fun _ => Ainf p) j, ← hs, Finset.sum_apply,
        Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change p * (b i * m i j) = (s i).1 * m i j
      rw [hb, mul_assoc]
  have := A_complete (p := p)
  have := complete_span (J0 p) p_mem_J
  exact haus_dvd (p : Ainf p) fun n => H n s hs i

section
variable {J : Type} {e : J → Ainf p} {l : J → B0 p →+ B0 p} {v : Fl p} (hl : ∀ j, IsBoundedPowerSeriesFunctional K v (l j))
  (hJ : ∀ b k, ∃ F₀ : Finset J, ∀ F ⊇ F₀, Sm k (b - ∑ j ∈ F, i0 (e j) * l j b))
include hl hJ
theorem ind_A (hF : T.Fn p) (G : GL (Fin N) (B0 p)) {d : ℕ} (c : Matrix (Fin N) (Fin d) (Ainf p))
    (hc : ∀ i j, (G⁻¹.val * c.map i0) i j ∈ RigidDiscClosure K v)
    (h : ∀ s : Fin d → Ainf p, (∀ i, s i ∈ Sfr K v) → c *ᵥ s = 0 → s = 0) (a) (ha : c *ᵥ a = 0) : a = 0 := by
  have z : ∀ {n : ℕ} (f : Ainf p →+* B0 p), f ∘ (0 : Fin n → Ainf p) = 0 :=
    fun _ => funext fun _ => map_zero _
  have h1 : ∀ j i, l j (i0 (a i)) = 0 := fun j => by
    choose s hs e using fun i => (hl j).int (a i)
    have h2 := l_mat (hl j) _ hc (i0 ∘ a)
    rw [← Matrix.mulVec_mulVec, ← mv, ha, z, Matrix.mulVec_zero,
      show l j ∘ (0 : Fin N → B0 p) = 0 from funext fun _ => map_zero _,
      show l j ∘ i0 ∘ a = i0 ∘ s from funext e] at h2
    have h3 := congrArg (G.val *ᵥ ·) h2
    simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h3
    rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, ← mv] at h3
    have h4 := h s hs (funext fun i => i0_inj hF ((congrFun h3 i).symm.trans (map_zero _).symm))
    intro i
    rw [show l j (i0 (a i)) = i0 (s i) from e i, h4]; exact map_zero _
  funext i
  refine i0_inj hF ((eq_zero_of_forall_pPowDivisible₂ fun k => ?_).trans (map_zero _).symm)
  obtain ⟨F, hF⟩ := hJ (i0 (a i)) k
  have := hF F subset_rfl
  simp only [h1, mul_zero, Finset.sum_const_zero, sub_zero] at this
  exact this

omit hl in
theorem dense (hF : T.Fn p) (X : GL (Fin N) (B0 p)) {d : ℕ} (c : Matrix (Fin N) (Fin d) (Ainf p)) (C : ℕ)
    (h : ∀ j a, ∃ s, i0 ∘ (c *ᵥ s) = (p : B0 p) ^ C • X.val *ᵥ (l j ∘ (X⁻¹.val *ᵥ (i0 ∘ a))))
    (a : Fin N → Ainf p) (k : ℕ) : ∃ t, ∀ i, p ^ C * a i - (c *ᵥ t) i ∈ J0 p ^ k := by
  classical
  obtain ⟨c1, h1⟩ := exists_forall_pPowDivisible_zero_p_pow_mul fun ij : Fin N × Fin N => X.val ij.1 ij.2
  set y := X⁻¹.val *ᵥ (i0 ∘ a) with hy
  choose F hF' using fun i => hJ (y i) (c1 + k)
  choose s hs using fun j => h j a
  let F' := Finset.univ.biUnion F
  refine ⟨∑ j ∈ F', e j • s j, fun i => mem_ideal_pow_of_pPowDivisible hF ?_⟩
  have e1 : i0 ((p : Ainf p) ^ C * a i - (c *ᵥ ∑ j ∈ F', e j • s j) i) =
      (p : B0 p) ^ C * ∑ r, X.val i r * (y r - ∑ j ∈ F', i0 (e j) * l j (y r)) := by
    have e2 : i0 (a i) = ∑ r, X.val i r * y r := by
      have : X.val *ᵥ y = i0 ∘ a := by rw [hy, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      exact (congrFun this i).symm
    have e3 : ∀ j, i0 ((c *ᵥ (e j • s j)) i) = i0 (e j) * ((p : B0 p) ^ C * ∑ r, X.val i r * l j (y r)) :=
      fun j => by
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul]
        exact congrArg _ (congrFun (hs j) i)
    rw [map_sub, map_mul, map_pow, map_natCast, e2, Matrix.mulVec_sum, Finset.sum_apply, map_sum,
      Finset.sum_congr rfl fun j _ => e3 j]
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e1]
  refine pPowDivisible_mul_left (pPowDivisible_of_le (Nat.zero_le _) (pPowDivisible_p_pow C)) (pPowDivisible_sum _ fun r _ => pPowDivisible_of_p_pow_mul (k := c1) ?_)
  rw [← mul_assoc]
  exact pPowDivisible_mul_left (h1 (i, r)) (hF' r F' (Finset.subset_biUnion_of_mem F (Finset.mem_univ r)))
end

theorem le_of_inj {A : Type} [CommRing A] [IsDomain A] {d : ℕ} (c : Matrix (Fin N) (Fin d) A)
    (h : ∀ a, c *ᵥ a = 0 → a = 0) : d ≤ N := by
  have := LinearMap.finrank_le_finrank_of_injective (f := c.mulVecLin) ((injective_iff_map_eq_zero _).2 h)
  simpa using this
theorem ge_of_dense {d : ℕ} (c : Matrix (Fin N) (Fin d) (Ainf p)) (C : ℕ)
    (h : ∀ (a : Fin N → Ainf p) k, ∃ t, ∀ i, p ^ C * a i - (c *ᵥ t) i ∈ J0 p ^ k) : N ≤ d := by
  refine le_of_inj cᵀ fun x hx => funext fun i => ?_
  have := A_complete (p := p)
  refine mul_left_cancel₀ (pow_ne_zero C p_ne_A) ((haus_eq (J0 p) fun k => ?_).trans (mul_zero _).symm)
  obtain ⟨t, ht⟩ := h (Pi.single i 1) k
  have h1 := sum_mem fun j (_ : j ∈ Finset.univ) => mul_mem_left _ (x j) (ht j)
  have h2 : x ⬝ᵥ (c *ᵥ t) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hx, zero_dotProduct]
  convert h1 using 1
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [show ∑ j, x j * (c *ᵥ t) j = 0 from h2, sub_zero, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp [mul_comm]
theorem det_of_dense (c : Matrix (Fin N) (Fin N) (Ainf p)) (C : ℕ) (h0 : ∀ a, c *ᵥ a = 0 → a = 0)
    (h : ∀ (a : Fin N → Ainf p) k, ∃ t, ∀ i, p ^ C * a i - (c *ᵥ t) i ∈ J0 p ^ k) :
    ∃ n, Associated c.det ((p : Ainf p) ^ n) := by
  have hd : c.det ≠ 0 := fun e => by
    obtain ⟨a, h1, h2⟩ := Matrix.exists_mulVec_eq_zero_iff.2 e
    exact h1 (h0 a h2)
  have : ∀ i j, c.det ∣ p ^ C * c.adjugate i j := fun i j => closed' hd _ fun k => by
    obtain ⟨t, ht⟩ := h (Pi.single j 1) k
    refine ⟨t i, ?_⟩
    have h1 := sum_mem fun r (_ : r ∈ Finset.univ) => mul_mem_left _ (c.adjugate i r) (ht r)
    have h2 : c.adjugate *ᵥ (c *ᵥ t) = c.det • t := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    convert h1 using 1
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [show ∑ r, c.adjugate i r * (c *ᵥ t) r = c.det * t i from congrFun h2 i,
      Finset.sum_eq_single j (fun r _ hj => by simp [hj]) (by simp)]
    simp [mul_comm]
  choose c' hc' using this
  have e : c * Matrix.of c' = (p : Ainf p) ^ C • (1 : Matrix (Fin N) (Fin N) _) := by
    refine smul_cancel (mem_nonZeroDivisors_of_ne_zero hd) ?_
    rw [← Matrix.mul_smul, show c.det • Matrix.of c' = (p : Ainf p) ^ C • c.adjugate from
      Matrix.ext fun i j => (hc' i j).symm, Matrix.mul_smul, Matrix.mul_adjugate, smul_comm]
  have e2 := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, ← pow_mul] at e2
  obtain ⟨n, -, hn⟩ := (dvd_prime_pow p_prime _).1 ⟨_, e2.symm⟩
  exact ⟨n, hn⟩

theorem ex_gen (hF : T.Fn p) (hR : T.CoefficientPeriodRingProperties p ℤ_[p]) (hU : Un K u) (hS : T.BreuilKisinRing p K u) (hP : T.Proj p) {h : ℕ}
    {ρ : Γ p → GL (Fin N) ℤ_[p]} (π : RationalHodgePeriodMatrix K u N h ρ) (b : Bs h π.P) :
    ∃ c : Matrix (Fin N) (Fin N) (Ainf p), (∀ i j, (b.X⁻¹.val * c.map i0) i j ∈ RigidDiscClosure K (u ^ p)) ∧
      (∀ x, (∀ i, (b.X⁻¹.val *ᵥ (i0 ∘ x)) i ∈ RigidDiscClosure K (u ^ p)) →
        ∃ s, (∀ i, s i ∈ Sfr K (u ^ p)) ∧ x = c *ᵥ s) ∧
      (∀ s, (∀ i, s i ∈ Sfr K (u ^ p)) → (∀ j, c0 ((c *ᵥ s) j) = 0) → ∀ i, c0 (s i) = 0) ∧
      ∃ n, Associated c.det ((p : Ainf p) ^ n) := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨⟨J, e, l, hl, hJ⟩, ⟨l1, hl1, h11⟩, hP'⟩ := hP K u hU
  replace hJ := fun b k => (hJ b k).2
  obtain ⟨C, hC⟩ := exists_p_pow_smul_conjugatedOperator_integral π b hF hR hU hS hP'
  obtain ⟨S, hSe⟩ := hS.ring p hp
  obtain ⟨O, hOe, -⟩ := hS.closure_subring p hp
  have mS : ∀ {a}, a ∈ S ↔ a ∈ Sfr K (u ^ p) := by rw [← hSe]; rfl
  have mO : ∀ {a}, a ∈ O ↔ a ∈ RigidDiscClosure K (u ^ p) := by rw [← hOe]; rfl
  have hv : tm (u ^ p) ∈ S := by
    have := s_cons zero_mem_wittResidueField (mS.1 S.one_mem)
    rw [mul_one, zero_add] at this; exact mS.2 this
  let M := Mod S O (fun s hs => mO.2 (i_mem (mS.1 hs))) b.X⁻¹.val
  have sat : ∀ x, (p : S) • x ∈ M → x ∈ M := fun x hx i => by
    obtain ⟨w, hw⟩ := (isUnit_p_bmaxPlusWithCoefficients (p := p) (A := ℤ_[p])).exists_right_inv
    have h1 := mul_mem (mO.2 (o_inv hl1 h11 (mO.1 (natCast_mem O p)) hw)) (hx i)
    rw [show i0 ∘ ((p : S) • x) = (p : B0 p) • i0 ∘ x from funext fun j =>
      (map_mul i0 (p : Ainf p) (x j)).trans (by rw [map_natCast]; rfl), Matrix.mulVec_smul, Pi.smul_apply,
      smul_eq_mul, ← mul_assoc, mul_comm w, hw, one_mul] at h1
    exact h1
  let I : Ideal S := span {(p : S), ⟨_, hv⟩}
  have hI : ∀ s, s ∉ I → IsUnit s := fun s hs => by
    by_cases h1 : IsUnit s.1
    · obtain ⟨t, ht⟩ := h1.exists_right_inv
      exact IsUnit.of_mul_eq_one ⟨t, mS.2 (hS.mem_Sfr_of_mem_rigidDiscClosure _ (o_inv hl1 h11 (i_mem (mS.1 s.2))
        (by rw [← map_mul, ht, map_one])))⟩ (Subtype.ext ht)
    · obtain ⟨a, ha, a', ha', e⟩ := s_nonunit hU hS (mS.1 s.2) h1
      exact (hs (mem_span_pair.2 ⟨⟨a, mS.2 ha⟩, ⟨a', mS.2 ha'⟩, Subtype.ext e.symm⟩)).elim
  have col : ∀ {d} {m : Fin d → Fin N → Ainf p}, Ind I M m →
      ∀ i j, (b.X⁻¹.val * (Matrix.of m)ᵀ.map i0) i j ∈ RigidDiscClosure K (u ^ p) := fun hm i j => mO.1 (hm.1 j i)
  have inj : ∀ {d} {m : Fin d → Fin N → Ainf p}, Ind I M m → ∀ a, (Matrix.of m)ᵀ *ᵥ a = 0 → a = 0 :=
    fun hm => ind_A hl hJ hF b.X _ (col hm) fun s hs e => funext fun i =>
      ind_S S (fun a ha => mS.2 (hS.sat p hp a (mS.1 ha)))
        (ind_p S M sat (pow_ne_zero _ (u_ne hU)) (u_lt hU) hv hm) (fun i => ⟨s i, mS.2 (hs i)⟩)
        ((sum_eq _ _ _).trans e) i
  obtain ⟨d, m, hm, hg⟩ := ex_max I M hI N fun d m hm => le_of_inj _ (inj hm)
  obtain ⟨n, hn⟩ := pow_mem_J (b := tm (u ^ p)) (by rw [coeffZero_teichmuller]; exact u_lt hU)
  have := A_complete (p := p)
  have G := gen (J0 p) S (fun a ha => mS.2 (hS.closed p hp a fun k => (ha k).imp fun s hs => ⟨mS.1 hs.1, hs.2⟩))
    (I ^ (1 + n)) (fun s hs => by
      rw [show I = span {(p : S)} ⊔ span {⟨_, hv⟩} from span_insert _ _] at hs
      obtain ⟨y, z, rfl⟩ := sup_pow_mem hs
      exact add_mem (mul_mem_right _ _ (by simpa using p_mem_J)) (mul_mem_right _ _ hn))
    M m (le_pow I M hg _)
  have G' : ∀ x, (∀ i, (b.X⁻¹.val *ᵥ (i0 ∘ x)) i ∈ RigidDiscClosure K (u ^ p)) →
      ∃ s, (∀ i, s i ∈ Sfr K (u ^ p)) ∧ x = (Matrix.of m)ᵀ *ᵥ s := fun x hx => by
    obtain ⟨s, hs⟩ := G x fun i => mO.2 (hx i)
    exact ⟨_, fun i => mS.1 (s i).2, hs.trans (sum_eq _ _ _)⟩
  have D := dense hJ hF b.X (Matrix.of m)ᵀ C fun j a => by
    obtain ⟨a', ha⟩ := hC _ (hl j) a
    obtain ⟨s, -, hs⟩ := G' a' fun i => by
      rw [ha, ConjugatedOperator, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      exact mO.1 (mul_mem (pow_mem (natCast_mem O p) _) (mO.2 ((hl j).mem _)))
    exact ⟨s, hs ▸ ha⟩
  obtain rfl : d = N := (le_of_inj _ (inj hm)).antisymm (ge_of_dense _ C D)
  exact ⟨_, col hm, G', fun s hs h0 => ind_p S M sat (pow_ne_zero _ (u_ne hU)) (u_lt hU) hv hm
    (fun i => ⟨s i, mS.2 (hs i)⟩) (by rw [sum_eq]; exact h0), det_of_dense _ C (inj hm) D⟩
end
end SemistableCompatibility.RationalVectorModule
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G Ideal

open BreuilKisin
namespace SemistableCompatibility.RationalVectorModule
variable {p : ℕ} [Fact p.Prime]
theorem det_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {N : ℕ}
    (A : Matrix (Fin N) (Fin N) R) : (A.map f).det = f A.det := (f.map_det A).symm
theorem matrix_map_ainf_bmaxPlus_injective (hF : T.Fn p) {N d : ℕ} {A B : Matrix (Fin N) (Fin d) (Ainf p)}
    (h : A.map i0 = B.map i0) : A = B := Matrix.ext fun i j => i0_inj hF (congrFun (congrFun h i) j)

theorem desc (hR : T.PeriodRingPropertiesAll p) (hF : T.Fn p) (hS : T.BreuilKisinRingAll p) (hP : T.Proj p) (hG : T.FarguesModuleFree p) (hI : T.LaurentIndependenceImpliesTilt p)
    (K : PadicCoeffField p) (u : Fl p) (N h : ℕ) (ρ : Γ p → GL (Fin N) ℤ_[p]) (π : RationalHodgePeriodMatrix K u N h ρ) (hU : Un K u) :
    ∃ b : Bs h π.P, (∀ i j, b.X.val i j ∈ RigidDiscClosure K (u ^ p) ∧ b.X⁻¹.val i j ∈ RigidDiscClosure K (u ^ p)) ∧
      ∀ i j, b.𝒜 i j ∈ Sfr K (u ^ p) := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨b⟩ := hG N h π.P π.Q π.A0 π.PQ π.phi
  replace hS := hS K u hU
  obtain ⟨c, hc, hg, hi, n, w, hw⟩ := ex_gen hF (hR _ coef_padicInt₂) hU hS hP π b
  obtain ⟨-, ⟨l, hl, h1⟩, -⟩ := hP K u hU
  obtain ⟨O, hOe, hK⟩ := hS.closure_subring p hp
  have mO : ∀ {a}, a ∈ O ↔ a ∈ RigidDiscClosure K (u ^ p) := by rw [← hOe]; rfl
  let φ : Ainf p →+* Ainf p := φA.toRingHom
  have fi : ∀ A : Matrix (Fin N) (Fin N) (Ainf p), (A.map i0).map f0 = (A.map φ).map i0 := map_ainf_map_frobenius
  have hphi : b.Z.map φ = b.Z * b.𝒜 := b.phi
  have e1 : b.X⁻¹.val * (b.𝒜 * c.map φ).map i0 = π.A0.val * (b.X⁻¹.val * c.map i0).map f0 := by
    rw [Matrix.map_mul, ← Matrix.mul_assoc, ← A0_mul_X_inv_map, Matrix.map_mul, fi, Matrix.mul_assoc]
  choose s hs e using fun j => hg (fun i => (b.𝒜 * c.map φ) i j) fun i => by
    change (b.X⁻¹.val * (b.𝒜 * c.map φ).map i0) i j ∈ _
    rw [e1, Matrix.mul_apply]
    exact mO.1 (sum_mem fun k _ => mul_mem (hK (π.k0 i k).1) (mO.2 (hS.phi.2.2 _ (hc k j))))
  let A' : Matrix (Fin N) (Fin N) (Ainf p) := Matrix.of fun i j => s j i
  have e2 : b.𝒜 * c.map φ = c * A' := Matrix.ext fun i j => congrFun (e j) i
  have cφ : ∀ a, c0 (φ a) = c0 a ^ p := fun _ => rfl
  have hA : c0 b.𝒜.det ≠ 0 := fun h0 => by
    have := congrArg (fun X => c0 (Matrix.det X)) b.ht
    simp only [Matrix.det_mul, map_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one,
      map_pow] at this
    exact pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero p c0_xi_ne)) this.symm
  have hA' : c0 A'.det ≠ 0 := fun h0 => by
    have h2 := congrArg Matrix.det e2
    have h3 := congrArg φ hw
    rw [Matrix.det_mul, Matrix.det_mul, det_map] at h2
    rw [map_mul, map_pow, map_natCast] at h3
    have h4 : b.𝒜.det * w = φ w * A'.det := mul_left_cancel₀ (pow_ne_zero n p_ne_A) (by
      linear_combination (w * φ w) * h2 - b.𝒜.det * w * h3 + φ w * A'.det * hw)
    have h5 := congrArg c0 h4
    rw [map_mul, map_mul, h0, mul_zero] at h5
    exact mul_ne_zero hA (w.isUnit.map c0).ne_zero h5
  have eP : (b.Z * c).map i0 = π.P * (b.X⁻¹.val * c.map i0) := by
    rw [← Matrix.mul_assoc, mul_inv_matrix_eq_map, Matrix.map_mul]
  have e3 : (b.Z * c).map φ = b.Z * c * A' := by
    rw [Matrix.map_mul, hphi, Matrix.mul_assoc, e2, Matrix.mul_assoc]
  have hd := hI K u N (fun g => (ρ g).val) ((b.Z * c).map c0) (A'.map c0) hU
    (fun g hg hu => by
      have h2 : (ρ g).val.map (algebraMap ℤ_[p] (Ainf p)) * (b.Z * c).map (σA g).toRingHom = b.Z * c := by
        refine matrix_map_ainf_bmaxPlus_injective hF ?_
        have h3 : ((b.Z * c).map (σA g).toRingHom).map i0 = ((b.Z * c).map i0).map (gB _ g) :=
          Matrix.ext fun _ _ => (g_i _ _).symm
        have h4 : ((ρ g).val.map (algebraMap ℤ_[p] (Ainf p))).map i0 = (ρ g).val.map (aB _) :=
          Matrix.ext fun _ _ => congrArg (rB p _) ((coord _ coef_padicInt₂).alg _).symm
        have h5 : (b.X⁻¹.val * c.map i0).map (gB _ g) = b.X⁻¹.val * c.map i0 :=
          Matrix.ext fun i j => (hS.gal _ (hc i j) g hg).2 hu
        rw [Matrix.map_mul, h3, h4, eP, Matrix.map_mul, h5, ← Matrix.mul_assoc, π.inv g hg hu]
      have h3 := congrArg (·.map c0) h2
      simp only [Matrix.map_mul (f := c0)] at h3
      rw [← Matrix.map_mul (L := b.Z)] at h3
      exact h3)
    (fun i j => ⟨_, hs j i, rfl⟩) (by rwa [det_map])
    (by rw [← Matrix.map_mul, ← e3]; rfl)
    (fun a ha h0 => by
      choose t ht e using ha
      obtain rfl : a = c0 ∘ t := funext fun i => (e i).symm
      have h2 := congrArg (b.Y.map c0 *ᵥ ·) h0
      simp only [Matrix.mulVec_zero] at h2
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.mul_assoc, Y_mul_Z₂, Matrix.smul_mul, Matrix.one_mul,
        ← mv, Matrix.smul_mulVec] at h2
      refine funext (hi t ht fun j => ?_)
      have h3 : c0 (mu p ^ h * (c *ᵥ t) j) = 0 := congrFun h2 j
      rw [map_mul, map_pow] at h3
      exact (mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ mu_c0))
  have hu : IsUnit c := by
    rw [Matrix.isUnit_iff_isUnit_det]
    cases n with
    | zero => exact IsUnit.of_mul_eq_one _ (hw.trans (pow_zero _))
    | succ n =>
      have := congrArg c0 hw
      rw [map_mul, map_pow, c0_p, zero_pow n.succ_ne_zero] at this
      rw [det_map, Matrix.det_mul, map_mul] at hd
      exact (mul_ne_zero (right_ne_zero_of_mul hd) (w.isUnit.map c0).ne_zero this).elim
  obtain ⟨c, rfl⟩ := hu
  let ci : GL (Fin N) (B0 p) := Matrix.GeneralLinearGroup.map i0 c
  have hX : ∀ i j, (b.X⁻¹ * ci).val i j ∈ O := fun i j => mO.2 (hc i j)
  refine ⟨⟨b.Z * c.val, (b.X⁻¹ * ci)⁻¹, c⁻¹.val * b.Y, A', c⁻¹.val.map φ * b.ℬ * c.val, ?_, fun x hx => ?_,
    ?_, e3, ?_⟩, fun i j => ⟨mO.1 (inv_mem_GL O (fun o ho t e => mO.2 (o_inv hl h1 (mO.1 ho) e)) _ hX i j),
      mO.1 (by rw [inv_inv]; exact hX i j)⟩, fun i j => hs j i⟩
  · rw [Units.mul_inv_eq_iff_eq_mul]; exact eP
  · obtain ⟨a, rfl⟩ := b.gen x hx
    exact ⟨c⁻¹.val *ᵥ a, by rw [Matrix.mulVec_mulVec, Units.mul_inv_cancel_right]⟩
  · rw [← Matrix.mul_assoc, Units.mul_inv_cancel_right, b.ZY]
  · rw [← Units.inv_mul_cancel_left c A', ← e2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (c.val.map φ), ← Matrix.map_mul, Units.mul_inv,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, Matrix.mul_assoc _ b.𝒜, b.ht,
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Units.inv_mul]
end SemistableCompatibility.RationalVectorModule


end
section

open scoped TensorProduct Matrix
open PadicHodge PadicHodge.Z Ideal

open BreuilKisin BreuilKisin.E
namespace SemistableCompatibility.RationalVectorModule
variable {p : ℕ} [Fact p.Prime]
theorem auxiliary_rational_vectors_statement : SemistableCompatibility.T.UBc p := by
  intro K u h hu
  have hK : FiniteDimensional ℚ_[p] K := hu.1
  have hI := iv' p
  have hS := sf' p
  have hv := v_lt hu
  have hM := PadicHodge.max ℤ_[p] (G.coef_padicInt₂ (p := p))
  obtain ⟨m₀, hm₀⟩ := small hv h
  obtain ⟨τ, hτ⟩ := hM.t_mu.symm
  obtain ⟨c', hc'⟩ := in_bd (τ.val ^ h)
  let x : B0 p := iB _ (tm (u ^ p))
  have it : ∀ m b, In (mB p ℤ_[p]) p 0 b → In (mB p ℤ_[p]) p 0 ((fB ℤ_[p] ^ m) b) := fun m => by
    induction m with
    | zero => exact fun _ h => h
    | succ m ih => exact fun b h => by rw [pow_succ']; exact in_φ _ (ih b h)
  have h1 : ∀ m, In (mB p ℤ_[p]) p (h * (m + 1)) ((p : B0 p) ^ (h * m₀) * (fB ℤ_[p] ^ m) x) := fun m => by
    by_cases e : m₀ ≤ m
    · exact In.mono in_p ((in_p.pow _).mul (hm₀ m e)) (by omega)
    · exact In.mono in_p (In.mul (k := h * m₀) ⟨1, by simp⟩ (it m _ (in_i _)))
        (Nat.mul_le_mul_left _ (by omega))
  have h2 : ∀ C, ∃ m, In (mB p ℤ_[p]) p (h * m + C) ((fB ℤ_[p] ^ m) x) := fun C => by
    obtain ⟨m, hm⟩ := small hv (h + C)
    exact ⟨m, In.mono in_p (hm m le_rfl) (by nlinarith)⟩
  refine ⟨h * m₀ + (h * m₀ + c'), fun N ρ π => ?_⟩
  obtain ⟨b, b1, b2⟩ := desc (rg p) (fn p) (sf' p) (proj wkR) (farguesModuleFree_of_Rg (rg p)) (fInd wkR (sf' p)) K u N h ρ π hu
  have S := hS K u hu
  have iv := hI _ K isFiniteFlatAlgebra_padicInt hK
  have fx : ∀ b ∈ K0 ℤ_[p] K, πB b = b := fun b hb => by
    have := (iv.fix b hb).1
    rwa [E.mπ_eq] at this
  let G : GL (Fin N) (B0 p) →* GL (Fin N) (B0 p) := Matrix.GeneralLinearGroup.map πB
  let F : GL (Fin N) (B0 p) →* GL (Fin N) (B0 p) := Matrix.GeneralLinearGroup.map (fB _)
  have GF : ∀ y, G (F y) = F (G y) := fun y => Units.ext (Matrix.ext fun _ _ => π_f _)
  have GG : ∀ y, G (G y) = G y := fun y => Units.ext (Matrix.ext fun _ _ => πB_π _)
  have GA : G π.A0 = π.A0 := Units.ext (Matrix.ext fun i j => fx _ (π.k0 i j).1)
  have ZY : b.Z.map (iB ℤ_[p]) * b.Y.map (iB _) = iB ℤ_[p] (mu p) ^ h • (1 : Matrix _ _ (B0 p)) := by
    rw [← Matrix.map_mul, b.ZY, map_smul', map_pow]
  have nz : iB ℤ_[p] (mu p) ^ h ∈ nonZeroDivisors (B0 p) :=
    pow_mem (mul_mem_nonZeroDivisors.1 (by
      have := hM.t_nzd
      rwa [← hτ] at this)).1 _
  let A := b.𝒜.map (iB ℤ_[p])
  have eA : A = (b.X * π.A0 * (F b.X)⁻¹).val := by
    have e1 : (b.Z.map (iB ℤ_[p])).map (fB _) = b.Z.map (iB _) * A := by
      rw [← Matrix.map_mul, ← b.phi]; ext1 i j; exact f_i _
    have e2 := π.phi
    rw [← b.ZX, Matrix.map_mul, e1, Matrix.mul_assoc, Matrix.mul_assoc] at e2
    have e3 := congrArg (b.Y.map (iB ℤ_[p]) * ·) e2
    simp only [← Matrix.mul_assoc, mul_comm_of_smul nz ZY, Matrix.smul_mul, Matrix.one_mul] at e3
    rw [Units.val_mul, Units.val_mul, ← smul_cancel nz e3]
    exact (Units.mul_inv_cancel_right _ (F b.X)).symm
  let X := b.X * (G b.X)⁻¹
  let a := G b.X * π.A0 * (F (G b.X))⁻¹
  have ea : a.val = A.map πB := by
    rw [eA]; change _ = (G _).val; simp only [a, map_mul, map_inv, GA, GF]
  have eX : X.val * a.val = A * (F X).val := by
    rw [eA, ← Units.val_mul, ← Units.val_mul]; congr 1; simp only [X, a, map_mul, map_inv]; group
  let B := b.ℬ.map (iB ℤ_[p])
  have AB : A * B = iB ℤ_[p] (φA (xi p)) ^ h • (1 : Matrix _ _ (B0 p)) := by
    rw [← Matrix.map_mul, b.ht, map_smul', map_pow]
  have aB' : a.val * B.map πB = (p : B0 p) ^ h • (1 : Matrix _ _ (B0 p)) := by
    rw [ea, ← Matrix.map_mul, AB, map_smul', map_pow, π_i, O.ainfProj_frobenius, ainfProj_xi fl1]; simp
  choose E hE using fun i j => teichmuller_dvd_sub_piA hv (b2 i j)
  let E' := (Matrix.of E).map (iB ℤ_[p])
  have eE : A = a.val + x • E' := by
    rw [ea]; ext1 i j
    simp only [A, E', x, Matrix.add_apply, Matrix.map_apply, π_i, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, ← map_mul, ← hE, ← map_add, add_sub_cancel]
  choose W hW using fun i j => (S.pi _ (b1 i j).1).2
  choose W' hW' using fun i j => (S.pi _ (b1 i j).2).2
  have mm : ∀ {Y Y' : Matrix (Fin N) (Fin N) (B0 p)}, (∀ i j, In (mB p ℤ_[p]) p 0 (Y i j)) →
      (∀ i j, In (mB p ℤ_[p]) p 0 (Y' i j)) → ∀ i j, In (mB p ℤ_[p]) p 0 ((Y * Y') i j) :=
    fun k k' i j => by
      rw [Matrix.mul_apply]; exact .sum _ fun l => (k i l).mul (k' l j)
  have iA : ∀ (Y : Matrix (Fin N) (Fin N) (Ainf p)) i j, In (mB p ℤ_[p]) p 0 (Y.map (iB _) i j) :=
    fun _ _ _ => in_i _
  have iπ : ∀ (Y : Matrix (Fin N) (Fin N) (Ainf p)) i j,
      In (mB p ℤ_[p]) p 0 ((Y.map (iB _)).map πB i j) := fun _ _ _ => by
    simp only [Matrix.map_apply, π_i]; exact in_i _
  have k1 := bound isUnit_p_bmaxPlusWithCoefficients in_p (fB _) (map_natCast _ _) in_φ in_bd (s := p)
    (fun m => ⟨1, ⟨1, by simp⟩, by simp⟩) h1 h2 (X.val - 1) A (B.map πB) (E' * B.map πB)
    (Matrix.of W * (G b.X)⁻¹.val) (iA _) (iπ _) (mm (iA _) (iπ _)) (by
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_sub,
        Matrix.sub_mul, show A * X.val.map (fB _) = _ from eX.symm, Matrix.mul_assoc, aB',
        Matrix.mul_one, eE, Matrix.add_mul, aB', Matrix.smul_mul, Matrix.mul_smul, smul_sub]
      rw [Matrix.mul_one]; abel) (by
      rw [← Matrix.smul_mul, show x • Matrix.of W = b.X.val - (G b.X).val from
        Matrix.ext fun i j => (hW i j).symm, Matrix.sub_mul, Units.mul_inv]; rfl)
  have k2 := bound isUnit_p_bmaxPlusWithCoefficients in_p (fB _) (map_natCast _ _) in_φ in_bd (s := iB _ (φA (xi p)))
    (fun m => by
      obtain ⟨w, hw⟩ := hM.frobenius_xi_eq_p_mul_unit
      refine ⟨_, it m (mB p _ w⁻¹.val) ⟨w⁻¹.val, by simp⟩, ?_⟩
      have : iB ℤ_[p] (φA (xi p)) = mB p _ ((p : AmaxWithCoefficients p ℤ_[p]) * w.val) := congrArg (mB p _) hw
      rw [← map_mul, this, ← map_mul, Units.mul_inv_cancel_right]; simp)
    h1 h2 (X⁻¹.val - 1) a.val B (-(E' * B))
    ((G b.X).val * Matrix.of W') (ea ▸ iπ _) (iA _) (fun i j => by
      have := In.mul (k := 0) (a := -1) ⟨-1, by simp⟩ (mm (Y := E') (Y' := B) (iA _) (iA _) i j)
      rwa [neg_one_mul] at this) (by
      have e1 : a.val * (F X)⁻¹.val = X⁻¹.val * A := by
        rw [Units.mul_inv_eq_iff_eq_mul, Matrix.mul_assoc, ← eX, Units.inv_mul_cancel_left]
      rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_sub,
        Matrix.sub_mul, show a.val * X⁻¹.val.map (fB _) = _ from e1, Matrix.mul_assoc, AB,
        Matrix.mul_one, Matrix.mul_smul, smul_sub, ← AB, Matrix.mul_one]
      conv_lhs => rw [eE, Matrix.add_mul, Matrix.smul_mul]
      rw [smul_neg]; abel) (by
      rw [← Matrix.mul_smul, show x • Matrix.of W' = b.X⁻¹.val - (G b.X)⁻¹.val from
        Matrix.ext fun i j => (hW' i j).symm, Matrix.mul_sub, Units.mul_inv]
      simp [X])
  have one : ∀ (Y : Matrix (Fin N) (Fin N) (B0 p)), (∀ i j, In (mB p ℤ_[p]) p 0
      ((p : B0 p) ^ (h * m₀) * (Y - 1) i j)) → ∀ i j, In (mB p ℤ_[p]) p 0 (((p : B0 p) ^ (h * m₀) • Y) i j) :=
    fun Y k i j => by
      have := (k i j).add ((in_p.pow (h * m₀)).mul (iA 1 i j))
      rwa [Matrix.map_one _ (map_zero _) (map_one _), ← mul_add, Matrix.sub_apply, sub_add_cancel] at this
  have toSm : ∀ {y : B0 p}, In (mB p ℤ_[p]) p 0 y → IsPowMultipleOfAmax p ℤ_[p] 0 y := fun ⟨z, hz⟩ =>
    ⟨z, by rw [hz, pow_zero, one_mul]⟩
  have hQ : π.Q = ((τ.val ^ h) : B0 p) • (b.X⁻¹.val * b.Y.map (iB ℤ_[p])) := by
    have e1 : π.P * (((τ.val ^ h) : B0 p) • (b.X⁻¹.val * b.Y.map (iB ℤ_[p]))) = tB p ℤ_[p] ^ h • 1 := by
      calc π.P * (((τ.val ^ h) : B0 p) • (b.X⁻¹.val * b.Y.map (iB ℤ_[p])))
          = (b.Z.map (iB ℤ_[p]) * b.X.val) * (((τ.val ^ h) : B0 p) • (b.X⁻¹.val * b.Y.map (iB ℤ_[p]))) := by
            rw [b.ZX]
        _ = tB p ℤ_[p] ^ h • 1 := by
          rw [Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc b.X.val, Units.mul_inv, Matrix.one_mul,
            ZY, smul_smul, ← hτ, ← mul_pow, mul_comm]
          rfl
    have nzt : tB p ℤ_[p] ^ h ∈ nonZeroDivisors (B0 p) := mem_nonZeroDivisors_of_ne_zero (pow_ne_zero h tBmax_ne_zero)
    have e2 := mul_comm_of_smul nzt π.PQ
    have e3 : π.Q * π.P * (((τ.val ^ h) : B0 p) • (b.X⁻¹.val * b.Y.map (iB ℤ_[p]))) =
        π.Q * π.P * π.Q := by rw [Matrix.mul_assoc, e1, Matrix.mul_assoc, π.PQ]
    rw [e2, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul] at e3
    ext i j
    exact (mul_left_cancel₀ (pow_ne_zero h tBmax_ne_zero) (congrFun (congrFun e3 i) j)).symm
  have eX' : X⁻¹.val = (G b.X).val * b.X⁻¹.val := by simp [X, mul_inv_rev]
  have ea' : (G b.X).val * π.A0.val * (G b.X)⁻¹.val.map (fB ℤ_[p]) = a.val := by
    show _ = ((G b.X) * π.A0 * (F (G b.X))⁻¹).val
    rw [← map_inv F]
    rfl
  refine ⟨G b.X, B.map πB, fun i j => ⟨(S.pi _ (b1 i j).1).1, ?_⟩, fun i j => ⟨?_, ?_, ?_, toSm (iπ _ i j)⟩, ?_⟩
  · change πB (b.X⁻¹.val i j) ∈ K0 ℤ_[p] K
    exact (S.pi _ (b1 i j).2).1
  · have e : π.P * (G b.X)⁻¹.val = b.Z.map (iB ℤ_[p]) * X.val := by
      calc π.P * (G b.X)⁻¹.val = (b.Z.map (iB ℤ_[p]) * b.X.val) * (G b.X)⁻¹.val := by rw [b.ZX]
        _ = _ := by rw [Matrix.mul_assoc]; rfl
    have k := In.mono in_p ((in_p.pow (h * m₀ + c')).mul (mm (Y := b.Z.map (iB ℤ_[p])) (Y' := (p : B0 p) ^ (h * m₀) • X.val) (iA b.Z) (one _ k1) i j)) (Nat.zero_le _)
    refine toSm ?_
    rw [e]
    convert k using 1
    rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]; ring
  · have e : (G b.X).val * π.Q = ((τ.val ^ h) : B0 p) • (X⁻¹.val * b.Y.map (iB ℤ_[p])) := by
      rw [hQ, Matrix.mul_smul, eX', Matrix.mul_assoc]
    have k := In.mono in_p ((in_p.pow (h * m₀)).mul (hc'.mul (mm (Y := (p : B0 p) ^ (h * m₀) • X⁻¹.val) (Y' := b.Y.map (iB ℤ_[p])) (one _ k2) (iA b.Y) i j))) (Nat.zero_le _)
    refine toSm ?_
    rw [e]
    convert k using 1
    simp only [Matrix.smul_apply, Matrix.smul_mul, smul_eq_mul]; ring
  · rw [ea', ea]; exact toSm (iπ b.𝒜 i j)
  · rw [ea']; exact aB'
end SemistableCompatibility.RationalVectorModule
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin BreuilKisin.BoundedProjections Polynomial

namespace SemistableCompatibility
noncomputable section
namespace PeriodDenominatorBound
variable {p : ℕ} [Fact p.Prime]

def Bd (c : ℕ) (b : B0 p) : Prop := Sm 0 ((p : B0 p) ^ c * b)

theorem bd_mono {c c' : ℕ} (h : c ≤ c') {b : B0 p} (hb : Bd c b) : Bd c' b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold Bd; rw [pow_add, mul_comm ((p : B0 p) ^ c), mul_assoc]
  exact small_mul_of_small_zero (small_mono₃ (Nat.zero_le _) (small_prime_pow k)) hb
theorem bd_add {c : ℕ} {b b' : B0 p} (h : Bd c b) (h' : Bd c b') : Bd c (b + b') := by
  unfold Bd; rw [mul_add]; exact small_add₂ h h'
theorem bd_mul {c c' : ℕ} {b b' : B0 p} (h : Bd c b) (h' : Bd c' b') : Bd (c + c') (b * b') := by
  have := small_mul₃ h h'
  unfold Bd; rw [pow_add]; convert this using 1; ring
theorem bd_zero (c : ℕ) : Bd c (0 : B0 p) := by unfold Bd; rw [mul_zero]; exact small_zero₂ 0
theorem bd_sum {c : ℕ} {ι : Type} (s : Finset ι) {x : ι → B0 p} (h : ∀ i ∈ s, Bd c (x i)) :
    Bd c (∑ i ∈ s, x i) := Finset.sum_induction _ _ (fun _ _ => bd_add) (bd_zero c) h
theorem bd_i (a : Ainf p) : Bd 0 (iB ℤ_[p] a) := by unfold Bd; rw [pow_zero, one_mul]; exact small_zero_i0 a
theorem bd_int (a : ℤ_[p]) : Bd 0 (aB ℤ_[p] a) := by
  rw [BreuilKisin.LimitsOfData.aB_z]; exact bd_i _
theorem bd_one : Bd 0 (1 : B0 p) := by simpa using bd_i (p := p) 1
theorem bd_neg {c : ℕ} {b : B0 p} (h : Bd c b) : Bd c (-b) := by
  have := bd_mul (bd_int (-1)) h
  simpa using this
theorem bd_p (k : ℕ) : Bd 0 ((p : B0 p) ^ k) := by
  unfold Bd; rw [pow_zero, one_mul]; exact small_mono₃ (Nat.zero_le _) (small_prime_pow (p := p) k)
theorem bd_ppow {c k : ℕ} {b : B0 p} (h : Bd (c + k) b) : Bd c ((p : B0 p) ^ k * b) := by
  unfold Bd at *; rw [← mul_assoc, ← pow_add]; exact h
theorem bd_ex (b : B0 p) : ∃ c, Bd c b := exists_small_prime_pow_mul b
theorem bd_f {c : ℕ} {b : B0 p} (h : Bd c b) : Bd c (fB ℤ_[p] b) := by
  have := BreuilKisin.FreenessAndGeneration.small_map_of_morphism (mφ p ℤ_[p]) h
  unfold Bd; rwa [map_mul, map_pow, map_natCast] at this
theorem bd_g (g : Γ p) {c : ℕ} {b : B0 p} (h : Bd c b) : Bd c (gB ℤ_[p] g b) := by
  have := BreuilKisin.FreenessAndGeneration.small_map_of_morphism (mσ ℤ_[p] g) h
  unfold Bd; rwa [map_mul, map_pow, map_natCast] at this
theorem bd_zero_iff {b : B0 p} : Bd 0 b ↔ IsPowMultipleOfAmax p ℤ_[p] 0 b := by unfold Bd; rw [pow_zero, one_mul]

variable {n : ℕ}
def MBd (c : ℕ) (M : Matrix (Fin n) (Fin n) (B0 p)) : Prop := ∀ i j, Bd c (M i j)

theorem matrixBound_mono₂ {c c' : ℕ} (h : c ≤ c') {M : Matrix (Fin n) (Fin n) (B0 p)} (hM : MBd c M) : MBd c' M :=
  fun i j => bd_mono h (hM i j)
theorem matrixBound_add {c : ℕ} {M M' : Matrix (Fin n) (Fin n) (B0 p)} (h : MBd c M) (h' : MBd c M') : MBd c (M + M') :=
  fun i j => bd_add (h i j) (h' i j)
theorem matrixBound_mul {c c' : ℕ} {M M' : Matrix (Fin n) (Fin n) (B0 p)} (h : MBd c M) (h' : MBd c' M') :
    MBd (c + c') (M * M') := fun i j => by
  rw [Matrix.mul_apply]; exact bd_sum _ fun l _ => bd_mul (h i l) (h' l j)
theorem matrixBound_one : MBd 0 (1 : Matrix (Fin n) (Fin n) (B0 p)) := fun i j => by
  rw [Matrix.one_apply]; split_ifs
  · exact bd_one
  · exact bd_zero 0
theorem matrixBound_zero (c : ℕ) : MBd c (0 : Matrix (Fin n) (Fin n) (B0 p)) := fun _ _ => bd_zero c
theorem matrixBound_pow {c : ℕ} {M : Matrix (Fin n) (Fin n) (B0 p)} (h : MBd c M) (k : ℕ) : MBd (k * c) (M ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact matrixBound_one
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact matrixBound_mul ih h
theorem matrixBound_smul {c c' : ℕ} {a : B0 p} (ha : Bd c a) {M : Matrix (Fin n) (Fin n) (B0 p)} (h : MBd c' M) :
    MBd (c + c') (a • M) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul]; exact bd_mul ha (h i j)
theorem matrixBound_sum₂ {c : ℕ} {ι : Type} (s : Finset ι) {M : ι → Matrix (Fin n) (Fin n) (B0 p)}
    (h : ∀ i ∈ s, MBd c (M i)) : MBd c (∑ i ∈ s, M i) := fun a b => by
  rw [Matrix.sum_apply]; exact bd_sum _ fun i hi => h i hi a b
theorem exists_matrixBound (M : Matrix (Fin n) (Fin n) (B0 p)) : ∃ c, MBd c M := by
  obtain ⟨c, hc⟩ := exists_forall_small_prime_pow_mul fun ij : Fin n × Fin n => M ij.1 ij.2
  exact ⟨c, fun i j => hc (i, j)⟩
theorem matrixBound_map_padicInt (a : Matrix (Fin n) (Fin n) ℤ_[p]) : MBd 0 (a.map (aB ℤ_[p])) := fun _ _ => bd_int _
theorem matrixBound_map_frobenius {c : ℕ} {M : Matrix (Fin n) (Fin n) (B0 p)} (h : MBd c M) : MBd c (M.map (fB ℤ_[p])) :=
  fun i j => bd_f (h i j)
theorem matrixBound_map_galois (g : Γ p) {c : ℕ} {M : Matrix (Fin n) (Fin n) (B0 p)} (h : MBd c M) : MBd c (M.map (gB ℤ_[p] g)) :=
  fun i j => bd_g g (h i j)

def PBd (c : ℕ) (f : SemistablePeriodRing₂ p ℤ_[p]) : Prop := ∀ k, Bd c (f.coeff k)

theorem polyBound_mono {c c' : ℕ} (h : c ≤ c') {f : SemistablePeriodRing₂ p ℤ_[p]} (hf : PBd c f) : PBd c' f := fun k => bd_mono h (hf k)
theorem polyBound_C {c : ℕ} {b : B0 p} (h : Bd c b) : PBd c (C b) := fun k => by
  rw [coeff_C]; split_ifs
  · exact h
  · exact bd_zero c
theorem polyBound_X : PBd 0 (X : SemistablePeriodRing₂ p ℤ_[p]) := fun k => by
  rw [coeff_X]; split_ifs
  · exact bd_one
  · exact bd_zero 0
theorem polyBound_add {c : ℕ} {f g : SemistablePeriodRing₂ p ℤ_[p]} (hf : PBd c f) (hg : PBd c g) : PBd c (f + g) := fun k => by
  rw [coeff_add]; exact bd_add (hf k) (hg k)
theorem polyBound_mul {c c' : ℕ} {f g : SemistablePeriodRing₂ p ℤ_[p]} (hf : PBd c f) (hg : PBd c' g) : PBd (c + c') (f * g) := fun k => by
  rw [coeff_mul]; exact bd_sum _ fun x _ => bd_mul (hf _) (hg _)
theorem polyBound_zero (c : ℕ) : PBd c (0 : SemistablePeriodRing₂ p ℤ_[p]) := fun k => by rw [coeff_zero]; exact bd_zero c
theorem polyBound_sum {c : ℕ} {ι : Type} (s : Finset ι) {x : ι → SemistablePeriodRing₂ p ℤ_[p]} (h : ∀ i ∈ s, PBd c (x i)) :
    PBd c (∑ i ∈ s, x i) := Finset.sum_induction _ _ (fun _ _ => polyBound_add) (polyBound_zero c) h
theorem polyBound_pow {c : ℕ} {f : SemistablePeriodRing₂ p ℤ_[p]} (h : PBd c f) (k : ℕ) : PBd (k * c) (f ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul, ← C_1]; exact polyBound_C bd_one
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact polyBound_mul ih h

def MatrixPolyBound (c : ℕ) (M : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p ℤ_[p])) : Prop := ∀ i j, PBd c (M i j)

theorem matrixPolyBound_mono {c c' : ℕ} (h : c ≤ c') {M : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p ℤ_[p])} (hM : MatrixPolyBound c M) :
    MatrixPolyBound c' M := fun i j => polyBound_mono h (hM i j)
theorem matrixPolyBound_mul {c c' : ℕ} {M M' : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p ℤ_[p])} (h : MatrixPolyBound c M) (h' : MatrixPolyBound c' M') :
    MatrixPolyBound (c + c') (M * M') := fun i j => by
  rw [Matrix.mul_apply]; exact polyBound_sum _ fun l _ => polyBound_mul (h i l) (h' l j)
theorem matrixPolyBound_add {c : ℕ} {M M' : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p ℤ_[p])} (h : MatrixPolyBound c M) (h' : MatrixPolyBound c M') :
    MatrixPolyBound c (M + M') := fun i j => polyBound_add (h i j) (h' i j)
theorem matrixPolyBound_smul {c c' : ℕ} {a : SemistablePeriodRing₂ p ℤ_[p]} (ha : PBd c a) {M : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p ℤ_[p])}
    (h : MatrixPolyBound c' M) : MatrixPolyBound (c + c') (a • M) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul]; exact polyBound_mul ha (h i j)
theorem matrixPolyBound_sum {c : ℕ} {ι : Type} (s : Finset ι) {M : ι → Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p ℤ_[p])}
    (h : ∀ i ∈ s, MatrixPolyBound c (M i)) : MatrixPolyBound c (∑ i ∈ s, M i) := fun a b => by
  rw [Matrix.sum_apply]; exact polyBound_sum _ fun i hi => h i hi a b
theorem matrixPolyBound_map_C {c : ℕ} {M : Matrix (Fin n) (Fin n) (B0 p)} (h : MBd c M) : MatrixPolyBound c (M.map C) :=
  fun i j => polyBound_C (h i j)
theorem matrixPolyBound_pow {c : ℕ} {M : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p ℤ_[p])} (h : MatrixPolyBound c M) (k : ℕ) :
    MatrixPolyBound (k * c) (M ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    have : (1 : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p ℤ_[p])) = (1 : Matrix (Fin n) (Fin n) (B0 p)).map C :=
      (Matrix.map_one _ (map_zero _) (map_one _)).symm
    rw [this]; exact matrixPolyBound_map_C matrixBound_one
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact matrixPolyBound_mul ih h
end PeriodDenominatorBound
end
end SemistableCompatibility
end
section

open scoped Matrix Nat
open PadicHodge PadicHodge.Z BreuilKisin BreuilKisin.BoundedProjections Polynomial

namespace SemistableCompatibility
noncomputable section
namespace NilpotentExpInterpolation
open PeriodDenominatorBound NilpotentMatrixExponential
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem pow_rel (N a : Matrix (Fin n) (Fin n) (B0 p)) (hr : N * a = (p : B0 p) • (a * N.map (fB ℤ_[p])))
    (j : ℕ) : N ^ j * a = ((p : B0 p) ^ j) • (a * (N ^ j).map (fB ℤ_[p])) := by
  induction j with
  | zero => simp [Matrix.map_one _ (map_zero _) (map_one _)]
  | succ j ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, ← Matrix.mul_assoc, hr, Matrix.smul_mul, smul_smul,
      pow_succ', Matrix.map_mul, Matrix.mul_assoc, mul_comm]

theorem nil_h (h : ℕ) (N a B : Matrix (Fin n) (Fin n) (B0 p)) (ha : MBd 0 a) (hB : MBd 0 B)
    (hr : N * a = (p : B0 p) • (a * N.map (fB ℤ_[p]))) (hab : a * B = (p : B0 p) ^ h • (1 : Matrix (Fin n) (Fin n) _)) :
    N ^ (h + 1) = 0 := by
  set M := N ^ (h + 1) with hMdef
  have e1 : (p : B0 p) ^ h • M = (p : B0 p) ^ h • ((p : B0 p) • (a * M.map (fB ℤ_[p]) * B)) := by
    have := congrArg (· * B) (pow_rel N a hr (h + 1))
    simp only [Matrix.mul_assoc, hab, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at this
    rw [this, smul_smul, ← pow_succ, Matrix.mul_assoc]
  have e2 : M = (p : B0 p) • (a * M.map (fB ℤ_[p]) * B) := by
    ext i j
    have := congrFun (congrFun e1 i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ (pow_ne_zero h p_ne) this
  obtain ⟨c, hc⟩ := exists_matrixBound M
  have e3 : (p : B0 p) ^ c • M = (p : B0 p) • (a * ((p : B0 p) ^ c • M).map (fB ℤ_[p]) * B) := by
    have : ((p : B0 p) ^ c • M).map (fB ℤ_[p]) = (p : B0 p) ^ c • M.map (fB ℤ_[p]) := by
      ext i j; simp
    rw [this, Matrix.mul_smul, Matrix.smul_mul, smul_comm, ← e2]
  have key : ∀ k i j, Sm k (((p : B0 p) ^ c • M) i j) := by
    intro k
    induction k with
    | zero => intro i j; rw [Matrix.smul_apply, smul_eq_mul]; exact hc i j
    | succ k ih =>
      intro i j
      rw [e3, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      have hs : Sm k (∑ l, (a * ((p : B0 p) ^ c • M).map (fB ℤ_[p])) i l * B l j) := small_sum₂ _ fun l _ => by
        rw [mul_comm]; refine small_mul_of_small_zero (bd_zero_iff.1 (hB l j)) ?_
        rw [Matrix.mul_apply]
        exact small_sum₂ _ fun r _ => small_mul_of_small_zero (bd_zero_iff.1 (ha i r)) (by
          rw [Matrix.map_apply]; exact BreuilKisin.FreenessAndGeneration.small_map_of_morphism (mφ p ℤ_[p]) (ih r l))
      have := small_mul₃ (small_prime_pow (p := p) 1) hs
      rwa [pow_one, add_comm] at this
  ext i j
  have := eq_zero_of_small_all (fun k => key k i j)
  rw [Matrix.smul_apply, smul_eq_mul] at this
  simpa using (mul_eq_zero.1 this).resolve_left (pow_ne_zero c p_ne)
end NilpotentExpInterpolation

namespace NilpotentExpInterpolation
open NilpotentMatrixExponential
variable {n : ℕ}

theorem interp (h : ℕ) : ∃ (D : ℤ) (a : Fin (h + 1) → ℤ), D ≠ 0 ∧
    ∀ i : Fin (h + 1), ∑ s : Fin (h + 1), a s * ((s : ℕ) : ℤ) ^ (i : ℕ) = if (i : ℕ) = 1 then D else 0 := by
  let V : Matrix (Fin (h + 1)) (Fin (h + 1)) ℤ := Matrix.vandermonde fun s : Fin (h + 1) => ((s : ℕ) : ℤ)
  let e : Fin (h + 1) → ℤ := fun i => if (i : ℕ) = 1 then 1 else 0
  refine ⟨V.det, V.transpose.adjugate *ᵥ e, ?_, fun i => ?_⟩
  · exact Matrix.det_vandermonde_ne_zero_iff.2 fun x y hxy => Fin.ext (by exact_mod_cast hxy)
  · have h1 : V.transpose *ᵥ (V.transpose.adjugate *ᵥ e) = V.det • e := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.det_transpose, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    have h2 := congrFun h1 i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, V, Matrix.vandermonde_apply, Pi.smul_apply,
      smul_eq_mul, e] at h2
    rw [show (if (i : ℕ) = 1 then V.det else 0) = V.det * (if (i : ℕ) = 1 then 1 else 0) by split_ifs <;> simp]
    rw [← h2]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _

variable {R : Type} [CommRing R]

theorem nexp_natCast_smul (hf : ∀ i : ℕ, IsUnit ((i ! : ℕ) : R)) {Y : Matrix (Fin n) (Fin n) R} (hY : IsNilpotent Y) (s : ℕ) :
    nilpotentExp ((s : R) • Y) = nilpotentExp Y ^ s := by
  induction s with
  | zero => simp [nexp_zero_eq_one]
  | succ s ih =>
    rw [Nat.cast_succ, add_smul, one_smul, nexp_add_of_commute _ _ hf (hY.smul _) hY ((Commute.refl Y).smul_left _), ih, pow_succ]

theorem interp_sum (hf : ∀ i : ℕ, IsUnit ((i ! : ℕ) : R)) (h : ℕ) (D : ℤ) (a : Fin (h + 1) → ℤ)
    (ha : ∀ i : Fin (h + 1), ∑ s : Fin (h + 1), a s * ((s : ℕ) : ℤ) ^ (i : ℕ) = if (i : ℕ) = 1 then D else 0)
    {Y : Matrix (Fin n) (Fin n) R} (hY : Y ^ (h + 1) = 0) :
    ∑ s : Fin (h + 1), (a s : R) • nilpotentExp Y ^ (s : ℕ) = (D : R) • Y := by
  have hN : IsNilpotent Y := ⟨_, hY⟩
  have e1 : ∀ s : Fin (h + 1), nilpotentExp Y ^ (s : ℕ) = ∑ i : Fin (h + 1),
      (Ring.inverse ((i ! : ℕ) : R) * ((s : ℕ) : R) ^ (i : ℕ)) • Y ^ (i : ℕ) := fun s => by
    rw [← nexp_natCast_smul hf hN, nexp_eq_sum_range _ (h + 1) (by rw [_root_.smul_pow, hY, smul_zero]), Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [_root_.smul_pow, smul_smul]
  have e2 : ∀ i : Fin (h + 1), ∑ s : Fin (h + 1), (a s : R) * ((s : ℕ) : R) ^ (i : ℕ) =
      if (i : ℕ) = 1 then (D : R) else 0 := fun i => by
    have := congrArg (Int.cast : ℤ → R) (ha i)
    push_cast at this
    rw [this]
  simp_rw [e1, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have e3 : ∀ i : Fin (h + 1), ∑ s : Fin (h + 1), ((a s : R) * (Ring.inverse ((i ! : ℕ) : R) * ((s : ℕ) : R) ^ (i : ℕ))) • Y ^ (i : ℕ) =
      (Ring.inverse ((i ! : ℕ) : R) * if (i : ℕ) = 1 then (D : R) else 0) • Y ^ (i : ℕ) := fun i => by
    rw [← Finset.sum_smul, ← e2, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun s _ => by ring
  rw [Finset.sum_congr rfl fun i _ => e3 i]
  rcases h with _ | h
  · have : Y = 0 := by simpa using hY
    subst this; simp
  · rw [Finset.sum_eq_single (1 : Fin (h + 2))]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ 1 := fun e => hb (Fin.ext (by simp [e]))
      simp [this]
    · simp
end NilpotentExpInterpolation
end
end SemistableCompatibility
end
section

open scoped Matrix Nat
open PadicHodge PadicHodge.Z BreuilKisin BreuilKisin.BoundedProjections Polynomial

namespace SemistableCompatibility
noncomputable section
namespace DenominatorBoundCancellation
open PeriodDenominatorBound NilpotentExpInterpolation NilpotentMatrixExponential
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem bound_zero_intCast_bmaxPlus (z : ℤ) : Bd 0 (z : B0 p) := by
  have := bd_int (p := p) (z : ℤ_[p])
  rwa [map_intCast] at this

theorem bound_log (h e : ℕ) (D : ℤ) (a : Fin (h + 1) → ℤ)
    (ha : ∀ i : Fin (h + 1), ∑ s : Fin (h + 1), a s * ((s : ℕ) : ℤ) ^ (i : ℕ) = if (i : ℕ) = 1 then D else 0)
    {Y : Matrix (Fin n) (Fin n) (B0 p)} (hY : Y ^ (h + 1) = 0) (hE : MBd e (nilpotentExp Y)) :
    MBd (h * e) ((D : B0 p) • Y) := by
  rw [← interp_sum fac_B h D a ha hY]
  refine matrixBound_sum₂ _ fun s _ => ?_
  have := matrixBound_smul (bound_zero_intCast_bmaxPlus (a s)) (matrixBound_mono₂ (Nat.mul_le_mul_right e (Nat.lt_succ_iff.1 s.2)) (matrixBound_pow hE s))
  rwa [zero_add] at this

theorem bd_unit {w : ℤ_[p]} (hw : w ≠ 0) : ∃ v : ℕ, ∀ c (b : B0 p), Bd c (aB ℤ_[p] w * b) → Bd (c + v) b := by
  refine ⟨w.valuation, fun c b hb => ?_⟩
  have hs : aB ℤ_[p] w = aB ℤ_[p] ((PadicInt.unitCoeff hw : ℤ_[p]ˣ) : ℤ_[p]) * (p : B0 p) ^ w.valuation := by
    have := congrArg (aB (p := p) ℤ_[p]) (PadicInt.unitCoeff_spec hw)
    rwa [map_mul, map_pow, map_natCast] at this
  have e : aB ℤ_[p] (((PadicInt.unitCoeff hw)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (aB ℤ_[p] w * b) = (p : B0 p) ^ w.valuation * b := by
    rw [hs, ← mul_assoc, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  have := bd_mul (bd_int (((PadicInt.unitCoeff hw)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) hb
  rw [e, zero_add] at this
  unfold Bd at this ⊢
  rwa [pow_add, mul_assoc]

theorem exists_bound_of_t_pow_mul (k : ℕ) : ∃ c0 : ℕ, ∀ e (b : B0 p), Bd e (tB p ℤ_[p] ^ k * b) → Bd (e + c0) b := by
  obtain ⟨c0, hc⟩ := (BreuilKisin.rg p ℤ_[p] PadicHodge.G.coef_padicInt₂).tdiv k
  refine ⟨c0, fun e b hb => ?_⟩
  unfold Bd at hb ⊢
  have h1 : IsPowMultipleOfAmax p ℤ_[p] (0 + c0) (tB p ℤ_[p] ^ k * ((p : B0 p) ^ (e + c0) * b)) := by
    have := small_mul₃ (small_prime_pow (p := p) c0) hb
    rw [zero_add]; rw [add_zero] at this; convert this using 1; rw [pow_add]; ring
  exact hc 0 _ h1
end DenominatorBoundCancellation
end
end SemistableCompatibility
end
section

open scoped Matrix Nat
open PadicHodge PadicHodge.Z BreuilKisin BreuilKisin.BoundedProjections Polynomial

namespace SemistableCompatibility
noncomputable section
namespace PolynomialBoundExponential
open PeriodDenominatorBound NilpotentMatrixExponential
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem fac_S (i : ℕ) : IsUnit ((i ! : ℕ) : SemistablePeriodRing₂ p ℤ_[p]) := by
  simpa using (fac_B (p := p) (A := ℤ_[p]) i).map (C : B0 p →+* SemistablePeriodRing₂ p ℤ_[p])

theorem polyBound_neg {c : ℕ} {f : SemistablePeriodRing₂ p ℤ_[p]} (h : PBd c f) : PBd c (-f) := fun k => by
  rw [coeff_neg]; exact bd_neg (h k)

theorem nexp_smul_map_C_eq_sum (h : ℕ) (M : Matrix (Fin n) (Fin n) (B0 p)) (hM : M ^ (h + 1) = 0) (y : SemistablePeriodRing₂ p ℤ_[p]) :
    nilpotentExp (y • M.map C) = ∑ s ∈ Finset.range (h + 1),
      y ^ s • (Ring.inverse ((s ! : ℕ) : B0 p) • M ^ s).map C := by
  rw [nexp_eq_sum_range _ (h + 1) (by rw [_root_.smul_pow, ← Matrix.map_pow, hM, Matrix.map_zero _ (map_zero _), smul_zero])]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.map_smul' _ _ _ (map_mul _), NilpotentMatrixExponential.map_inv _ (fac_B s), map_natCast, _root_.smul_pow, Matrix.map_pow,
    smul_comm]

theorem gen (h cy cw E : ℕ) (y : SemistablePeriodRing₂ p ℤ_[p]) (hy : y.natDegree ≤ 1) (hyb : PBd cy y)
    (W : ℕ → Matrix (Fin n) (Fin n) (B0 p)) (hW : ∀ s ≤ h, MBd cw (W s)) (hE : h * cy + cw ≤ E) (i j : Fin n) :
    ((∑ s ∈ Finset.range (h + 1), (C ((p : B0 p) ^ E) * y ^ s) • (W s).map C) i j).natDegree ≤ h ∧
      ∀ k, IsPowMultipleOfAmax p ℤ_[p] 0 (((∑ s ∈ Finset.range (h + 1), (C ((p : B0 p) ^ E) * y ^ s) • (W s).map C) i j).coeff k) := by
  have e : (∑ s ∈ Finset.range (h + 1), (C ((p : B0 p) ^ E) * y ^ s) • (W s).map C) i j =
      ∑ s ∈ Finset.range (h + 1), C ((p : B0 p) ^ E) * (y ^ s * C (W s i j)) := by
    rw [Matrix.sum_apply]
    exact Finset.sum_congr rfl fun s _ => by
      rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]; ring
  rw [e]
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
    have hs' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
    refine (natDegree_C_mul_le _ _).trans ((natDegree_mul_C_le _ _).trans ((natDegree_pow_le).trans ?_))
    calc s * y.natDegree ≤ s * 1 := Nat.mul_le_mul_left _ hy
      _ ≤ h := by omega
  · intro k
    rw [finsetSum_coeff]
    refine bd_zero_iff.1 (bd_sum _ fun s hs => ?_)
    have hs' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
    rw [coeff_C_mul]
    refine bd_ppow (c := 0) ?_
    have h1 := polyBound_mul (polyBound_pow hyb s) (polyBound_C (hW s hs' i j)) k
    refine bd_mono ?_ h1
    have : s * cy ≤ h * cy := Nat.mul_le_mul_right _ hs'
    omega
end PolynomialBoundExponential
end
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin

namespace SemistableCompatibility
noncomputable section
namespace DeRhamApproximation
variable {p : ℕ} [Fact p.Prime]

def IsBreuilKisinApproximable (K : PadicCoeffField p) (u : Fl p) (h : ℕ) (x : BdRPlus p) : Prop :=
  ∃ c : ℕ, ∃ s ∈ Sfr K u, aD p (xi p) ^ h ∣ (p : BdRPlus p) ^ c * x - aD p s

variable {K : PadicCoeffField p} {u : Fl p} {h : ℕ}

theorem isBreuilKisinApproximable_of_p_pow_mul {x : BdRPlus p} (k : ℕ) (hx : IsBreuilKisinApproximable K u h ((p : BdRPlus p) ^ k * x)) : IsBreuilKisinApproximable K u h x := by
  obtain ⟨c, s, hs, d⟩ := hx
  exact ⟨c + k, s, hs, by rwa [pow_add, mul_assoc]⟩

variable (S : Subring (Ainf p)) (hS : (S : Set (Ainf p)) = Sfr K u)
include hS

omit hS in
theorem isBreuilKisinApproximable_of_mem_breuilKisinRing {s : Ainf p} (hs : s ∈ Sfr K u) : IsBreuilKisinApproximable K u h (aD p s) :=
  ⟨0, s, hs, by simp⟩

theorem isBreuilKisinApproximable_add {x y : BdRPlus p} (hx : IsBreuilKisinApproximable K u h x) (hy : IsBreuilKisinApproximable K u h y) : IsBreuilKisinApproximable K u h (x + y) := by
  obtain ⟨c, s, hs, d⟩ := hx
  obtain ⟨c', s', hs', d'⟩ := hy
  have m : ∀ {a}, a ∈ Sfr K u → a ∈ S := fun h => by rwa [← hS] at h
  have m' : ∀ {a}, a ∈ S → a ∈ Sfr K u := fun h => by rwa [← hS]
  refine ⟨c + c', (p : Ainf p) ^ c' * s + (p : Ainf p) ^ c * s',
    m' (add_mem (mul_mem (pow_mem (natCast_mem _ _) _) (m hs)) (mul_mem (pow_mem (natCast_mem _ _) _) (m hs'))), ?_⟩
  have e : (p : BdRPlus p) ^ (c + c') * (x + y) - aD p ((p : Ainf p) ^ c' * s + (p : Ainf p) ^ c * s') =
      (p : BdRPlus p) ^ c' * ((p : BdRPlus p) ^ c * x - aD p s) + (p : BdRPlus p) ^ c * ((p : BdRPlus p) ^ c' * y - aD p s') := by
    simp only [map_add, map_mul, map_pow, map_natCast]; ring
  rw [e]; exact dvd_add (d.mul_left _) (d'.mul_left _)

theorem isBreuilKisinApproximable_mul {x y : BdRPlus p} (hx : IsBreuilKisinApproximable K u h x) (hy : IsBreuilKisinApproximable K u h y) : IsBreuilKisinApproximable K u h (x * y) := by
  obtain ⟨c, s, hs, d⟩ := hx
  obtain ⟨c', s', hs', d'⟩ := hy
  have m : ∀ {a}, a ∈ Sfr K u → a ∈ S := fun h => by rwa [← hS] at h
  have m' : ∀ {a}, a ∈ S → a ∈ Sfr K u := fun h => by rwa [← hS]
  refine ⟨c + c', s * s', m' (mul_mem (m hs) (m hs')), ?_⟩
  have e : (p : BdRPlus p) ^ (c + c') * (x * y) - aD p (s * s') =
      ((p : BdRPlus p) ^ c * x - aD p s) * ((p : BdRPlus p) ^ c' * y) + aD p s * ((p : BdRPlus p) ^ c' * y - aD p s') := by
    simp only [map_mul]; ring
  rw [e]; exact dvd_add (d.mul_right _) (d'.mul_left _)

theorem isBreuilKisinApproximable_intCast (z : ℤ) : IsBreuilKisinApproximable K u h (z : BdRPlus p) := by
  have m' : ∀ {a}, a ∈ S → a ∈ Sfr K u := fun h => by rwa [← hS]
  exact ⟨0, z, m' (intCast_mem _ _), by simp⟩

theorem isBreuilKisinApproximable_neg {x : BdRPlus p} (hx : IsBreuilKisinApproximable K u h x) : IsBreuilKisinApproximable K u h (-x) := by
  have := isBreuilKisinApproximable_mul S hS (isBreuilKisinApproximable_intCast S hS (-1)) hx
  simpa using this

theorem isBreuilKisinApproximable_sub {x y : BdRPlus p} (hx : IsBreuilKisinApproximable K u h x) (hy : IsBreuilKisinApproximable K u h y) : IsBreuilKisinApproximable K u h (x - y) := by
  rw [sub_eq_add_neg]; exact isBreuilKisinApproximable_add S hS hx (isBreuilKisinApproximable_neg S hS hy)

theorem isBreuilKisinApproximable_sum {ι : Type} (s : Finset ι) {x : ι → BdRPlus p} (hx : ∀ i ∈ s, IsBreuilKisinApproximable K u h (x i)) :
    IsBreuilKisinApproximable K u h (∑ i ∈ s, x i) :=
  Finset.sum_induction _ _ (fun _ _ => isBreuilKisinApproximable_add S hS) (by simpa using isBreuilKisinApproximable_intCast S hS (h := h) 0) hx

theorem isBreuilKisinApproximable_pow {x : BdRPlus p} (hx : IsBreuilKisinApproximable K u h x) (n : ℕ) : IsBreuilKisinApproximable K u h (x ^ n) := by
  induction n with
  | zero => simpa using isBreuilKisinApproximable_intCast S hS (h := h) 1
  | succ n ih => rw [pow_succ]; exact isBreuilKisinApproximable_mul S hS ih hx

def MatrixApproximable {n : ℕ} (K : PadicCoeffField p) (u : Fl p) (h : ℕ) (M : Matrix (Fin n) (Fin n) (BdRPlus p)) : Prop :=
  ∀ i j, IsBreuilKisinApproximable K u h (M i j)

theorem matrixApproximable_mul {n : ℕ} {M M' : Matrix (Fin n) (Fin n) (BdRPlus p)} (hM : MatrixApproximable K u h M) (hM' : MatrixApproximable K u h M') :
    MatrixApproximable K u h (M * M') := fun i j => by
  rw [Matrix.mul_apply]; exact isBreuilKisinApproximable_sum S hS _ fun l _ => isBreuilKisinApproximable_mul S hS (hM i l) (hM' l j)

theorem matrixApproximable_one {n : ℕ} : MatrixApproximable K u h (1 : Matrix (Fin n) (Fin n) (BdRPlus p)) := fun i j => by
  rw [Matrix.one_apply]; split_ifs
  · simpa using isBreuilKisinApproximable_intCast S hS (h := h) 1
  · simpa using isBreuilKisinApproximable_intCast S hS (h := h) 0

theorem matrixApproximable_pow {n : ℕ} {M : Matrix (Fin n) (Fin n) (BdRPlus p)} (hM : MatrixApproximable K u h M) (k : ℕ) :
    MatrixApproximable K u h (M ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact matrixApproximable_one S hS
  | succ k ih => rw [pow_succ]; exact matrixApproximable_mul S hS ih hM

theorem matrixApproximable_smul {n : ℕ} {a : BdRPlus p} (ha : IsBreuilKisinApproximable K u h a) {M : Matrix (Fin n) (Fin n) (BdRPlus p)}
    (hM : MatrixApproximable K u h M) : MatrixApproximable K u h (a • M) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul]; exact isBreuilKisinApproximable_mul S hS ha (hM i j)

theorem matrixApproximable_sum {n : ℕ} {ι : Type} (s : Finset ι) {M : ι → Matrix (Fin n) (Fin n) (BdRPlus p)}
    (hM : ∀ i ∈ s, MatrixApproximable K u h (M i)) : MatrixApproximable K u h (∑ i ∈ s, M i) := fun a b => by
  rw [Matrix.sum_apply]; exact isBreuilKisinApproximable_sum S hS _ fun i hi => hM i hi a b

end DeRhamApproximation

namespace DeRhamApproximation
variable {p : ℕ} [Fact p.Prime] {K : PadicCoeffField p} {u : Fl p} {h : ℕ}
variable (S : Subring (Ainf p)) (hS : (S : Set (Ainf p)) = Sfr K u)
include hS

omit hS in
theorem isBreuilKisinApproximable_algebraMap (hR : T.BreuilKisinRing p K u) {a : Qp p} (ha : a ∈ K) : IsBreuilKisinApproximable K u h (algClosureToBdRPlus p a) := hR.rat a ha h

omit hS in
theorem isBreuilKisinApproximable_map_of_mem_field (hR : T.BreuilKisinRing p K u) {a : Qp p} (ha : a ∈ K) : IsBreuilKisinApproximable K u h (fD p a) := by
  rw [coe_algClosureToBdRPlus]; exact isBreuilKisinApproximable_algebraMap hR ha

omit hS in
theorem mem_Sfr_of_mem_Wk {w : Ainf p} (hw : w ∈ WittResidueFieldSet K) : w ∈ Sfr K u := by
  refine ⟨fun i => if i = 0 then w else 0, fun i => ?_, fun N => ?_⟩
  · show (if i = 0 then w else 0) ∈ WittResidueFieldSet K
    split_ifs
    · exact hw
    · exact fun j => ⟨⟨1, one_pos, by simp [(Fact.out : p.Prime).ne_zero]⟩, fun g _ => by simp⟩
  · rcases N with _ | N
    · simp
    · rw [Finset.sum_range_succ']
      simp

theorem isBreuilKisinApproximable_of_mem_K0 (hR : T.BreuilKisinRing p K u) {b : B0 p} (hb : b ∈ K0 ℤ_[p] K) : IsBreuilKisinApproximable K u h (ιp b) := by
  obtain ⟨c, hc⟩ := hb
  refine isBreuilKisinApproximable_of_p_pow_mul c ?_
  have e : (p : BdRPlus p) ^ c * ιp b = ιp ((p : B0 p) ^ c * b) := by simp
  rw [e]
  generalize (p : B0 p) ^ c * b = y at hc
  induction hc using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨a, w, hw, rfl⟩ := hy
    rw [map_mul, BreuilKisin.LimitsOfData.ι_aB]
    refine isBreuilKisinApproximable_mul S hS (isBreuilKisinApproximable_map_of_mem_field hR ?_) ?_
    · rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (Qp p)]; exact K.algebraMap_mem _
    · rw [show iB ℤ_[p] w = rB p ℤ_[p] (iR p ℤ_[p] w) from rfl, ιp_i]; exact isBreuilKisinApproximable_of_mem_breuilKisinRing (mem_Sfr_of_mem_Wk hw)
  | zero => simpa using isBreuilKisinApproximable_intCast S hS (h := h) 0
  | add x y _ _ hx hy => rw [map_add]; exact isBreuilKisinApproximable_add S hS hx hy
  | neg x _ hx => rw [map_neg]; exact isBreuilKisinApproximable_neg S hS hx

omit hS in
theorem isBreuilKisinApproximable_inverse_factorial (hR : T.BreuilKisinRing p K u) (i : ℕ) : IsBreuilKisinApproximable K u h (Ring.inverse ((i.factorial : ℕ) : BdRPlus p)) := by
  have hne : ((i.factorial : ℕ) : Qp p) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have e : Ring.inverse ((i.factorial : ℕ) : BdRPlus p) = fD p (((i.factorial : ℕ) : Qp p)⁻¹) := by
    have h1 : fD p (((i.factorial : ℕ) : Qp p)⁻¹) * ((i.factorial : ℕ) : BdRPlus p) = 1 := by
      rw [← map_natCast (fD p), ← map_mul, inv_mul_cancel₀ hne, map_one]
    let U : (BdRPlus p)ˣ := ⟨_, _, (mul_comm _ _).trans h1, h1⟩
    show Ring.inverse (U : BdRPlus p) = _
    rw [Ring.inverse_unit]; rfl
  rw [e]
  exact isBreuilKisinApproximable_map_of_mem_field hR (inv_mem (natCast_mem K _))

theorem matrixApproximable_nexp (hR : T.BreuilKisinRing p K u) {n : ℕ} {M : Matrix (Fin n) (Fin n) (BdRPlus p)} (hM : MatrixApproximable K u h M) :
    MatrixApproximable K u h (nilpotentExp M) :=
  matrixApproximable_sum S hS _ fun i _ => matrixApproximable_smul S hS (isBreuilKisinApproximable_inverse_factorial hR i) (matrixApproximable_pow S hS hM i)
end DeRhamApproximation
end
end SemistableCompatibility
end
section

open scoped Matrix Nat
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin Polynomial

namespace SemistableCompatibility
noncomputable section
namespace HodgeMatrixTwist
open DeRhamApproximation NilpotentMatrixExponential
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem nexp_smul_mul_nexp_smul_eq_add {R : Type} [CommRing R] (hf : ∀ i : ℕ, IsUnit ((i ! : ℕ) : R)) {M : Matrix (Fin n) (Fin n) R}
    (hM : IsNilpotent M) (a b : R) : nilpotentExp (a • M) * nilpotentExp (b • M) = nilpotentExp ((a + b) • M) := by
  rw [add_smul, nexp_add_of_commute _ _ hf (hM.smul a) (hM.smul b) (((Commute.refl M).smul_left a).smul_right b)]

theorem fac_Dp (i : ℕ) : IsUnit ((i ! : ℕ) : BdRPlus p) := by
  simpa using (fac_B (p := p) (A := ℤ_[p]) i).map ιp

theorem map_nil {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {M : Matrix (Fin n) (Fin n) R}
    (hM : IsNilpotent M) : IsNilpotent (M.map f) := by
  obtain ⟨k, hk⟩ := hM
  exact ⟨k, by rw [← Matrix.map_pow, hk, Matrix.map_zero _ (map_zero f)]⟩

theorem twist_inv (ρ : Γ p → GL (Fin n) ℤ_[p]) (P0 Nm : Matrix (Fin n) (Fin n) (B0 p))
    (hNm : IsNilpotent Nm) (l : BdRPlus p) (g : Γ p) (hl : σDp g l = l + ιp (logKummerCocycle ℤ_[p] g))
    (hN : Nm.map (gB ℤ_[p] g) = Nm)
    (hP : (ρ g).val.map (aB ℤ_[p]) * P0.map (gB ℤ_[p] g) = P0 * nilpotentExp (logKummerCocycle ℤ_[p] g • Nm)) :
    ((ρ g).val.map (ιp.comp (aB ℤ_[p]))) * (P0.map ιp * nilpotentExp ((-l) • Nm.map ιp)).map (σDp g) =
      P0.map ιp * nilpotentExp ((-l) • Nm.map ιp) := by
  have e1 : (P0.map ιp).map (σDp g) = (P0.map (gB ℤ_[p] g)).map ιp := by
    ext i j; simp only [Matrix.map_apply]; exact (ιp_σ g _).symm
  have e2 : (Nm.map ιp).map (σDp g) = Nm.map ιp := by
    ext i j; simp only [Matrix.map_apply]; rw [← ιp_σ]; exact congrArg ιp (congrFun (congrFun hN i) j)
  have hNi := map_nil ιp hNm
  have e3 : (nilpotentExp ((-l) • Nm.map ιp)).map (σDp g) = nilpotentExp ((-(l + ιp (logKummerCocycle ℤ_[p] g))) • Nm.map ιp) := by
    rw [nilpotentExp_map _ _ fac_Dp (hNi.smul _)]
    congr 1
    rw [Matrix.map_smul' _ _ _ (map_mul _), e2, map_neg, hl]
  have e4 : ((ρ g).val.map (ιp.comp (aB ℤ_[p]))) * (P0.map (gB ℤ_[p] g)).map ιp =
      P0.map ιp * nilpotentExp (ιp (logKummerCocycle ℤ_[p] g) • Nm.map ιp) := by
    have := congrArg (·.map ιp) hP
    simp only [Matrix.map_mul] at this
    have e5 : (ρ g).val.map (ιp.comp (aB ℤ_[p])) = ((ρ g).val.map (aB ℤ_[p])).map ιp := by ext; rfl
    rw [e5, this, nilpotentExp_map _ _ fac_B (hNm.smul _), Matrix.map_smul' _ _ _ (map_mul _)]
  rw [Matrix.map_mul, e1, e3, ← Matrix.mul_assoc, e4, Matrix.mul_assoc, nexp_smul_mul_nexp_smul_eq_add fac_Dp hNi]
  congr 2
  ring_nf
end HodgeMatrixTwist

namespace HodgeMatrixTwist
open DeRhamApproximation NilpotentMatrixExponential
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem exists_approximable_hodge_factorization {K : PadicCoeffField p} {u : Fl p} (hK : FiniteDimensional ℚ_[p] K) (hR : T.BreuilKisinRing p K u) {h : ℕ} (ρ : Γ p → GL (Fin n) ℤ_[p])
    (P0 Q0 Nm : Matrix (Fin n) (Fin n) (B0 p)) (hNm : IsNilpotent Nm) (hK0 : ∀ i j, Nm i j ∈ K0 ℤ_[p] K)
    (hfix : ∀ g ∈ K.fixingSubgroup, Nm.map (gB ℤ_[p] g) = Nm)
    (hPQ : P0 * Q0 = tB p ℤ_[p] ^ h • (1 : Matrix (Fin n) (Fin n) (B0 p)))
    (hP : ∀ g ∈ K.fixingSubgroup, (ρ g).val.map (aB ℤ_[p]) * P0.map (gB ℤ_[p] g) = P0 * nilpotentExp (logKummerCocycle ℤ_[p] g • Nm))
    (lam : B0 p) (l : BdRPlus p) (hl : ∀ g, σDp g l = l + ιp (logKummerCocycle ℤ_[p] g)) (hapx : IsBreuilKisinApproximable K u h (l - ιp lam)) :
    ∃ (M : GL (Fin n) (BdRPlus p)) (lm : Fin n → ℕ) (G : Matrix (Fin n) (Fin n) (BdRPlus p)),
      (P0 * nilpotentExp ((-lam) • Nm)).map ιp = M.val * (Matrix.diagonal fun l => aD p (xi p) ^ lm l) * G ∧
      ∀ i j, ∃ c : ℕ, ∃ s ∈ Sfr K u, aD p (xi p) ^ h ∣ (p : BdRPlus p) ^ c * G i j - aD p s := by
  obtain ⟨S, hSe⟩ := hR.ring 1 one_pos
  rw [pow_one] at hSe
  have := hK
  have hNi := map_nil ιp hNm
  obtain ⟨w, hw⟩ := associated_tBdRPlus_xi (p := p)
  have hPlQl : (P0.map ιp * nilpotentExp ((-l) • Nm.map ιp)) * (((w : BdRPlus p) ^ h) • (nilpotentExp (l • Nm.map ιp) * Q0.map ιp)) =
      aD p (xi p) ^ h • (1 : Matrix (Fin n) (Fin n) (BdRPlus p)) := by
    rw [Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (nilpotentExp _), nexp_smul_mul_nexp_smul_eq_add fac_Dp hNi, neg_add_cancel,
      zero_smul, nexp_zero_eq_one, Matrix.one_mul, ← Matrix.map_mul, hPQ, Matrix.map_smul' _ _ _ (map_mul _),
      Matrix.map_one _ (map_zero _) (map_one _), smul_smul, map_pow, ← mul_pow]
    congr 2
    rw [mul_comm]; exact hw
  obtain ⟨γ, M, lm, -, hγ, hM⟩ := core (bdRPlusProperties_holds p) n h K.fixingSubgroup _ _ K.fixingSubgroup_isOpen hPlQl
    fun g hg => ⟨Matrix.GeneralLinearGroup.map (ιp.comp (aB ℤ_[p])) (ρ g),
      twist_inv ρ P0 Nm hNm l g (hl g) (hfix g hg) (hP g hg)⟩
  rw [← coe_algClosureToBdRPlus] at hM
  have hK' : ∀ i j, γ⁻¹.val i j ∈ K := fun i j => by
    rw [← InfiniteGalois.fixedField_fixingSubgroup K]
    rintro ⟨g, hg⟩
    have h1 := congrArg (·.map (g : Qp p →+* Qp p)) γ.mul_inv
    simp only [Matrix.map_mul, RingHom.coe_coe, hγ g hg] at h1
    rw [Matrix.map_one _ (map_zero _) (map_one _)] at h1
    exact congrFun (congrFun (Units.inv_eq_of_mul_eq_one_right h1).symm i) j
  refine ⟨M, lm, γ⁻¹.val.map (fD p) * nilpotentExp ((l - ιp lam) • Nm.map ιp), ?_, fun i j => ?_⟩
  · have e1 : (P0 * nilpotentExp ((-lam) • Nm)).map ιp = P0.map ιp * nilpotentExp ((-l) • Nm.map ιp) *
        nilpotentExp ((l - ιp lam) • Nm.map ιp) := by
      rw [Matrix.map_mul, nilpotentExp_map _ _ fac_B (hNm.smul _), Matrix.map_smul' _ _ _ (map_mul _), Matrix.mul_assoc,
        nexp_smul_mul_nexp_smul_eq_add fac_Dp hNi, map_neg]
      congr 3; ring
    rw [e1, ← hM, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (γ.val.map _), ← Matrix.map_mul,
      Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Matrix.mul_assoc]
  · exact matrixApproximable_mul S hSe (fun a b => by rw [Matrix.map_apply]; exact isBreuilKisinApproximable_map_of_mem_field hR (hK' a b))
      (matrixApproximable_nexp S hSe hR (matrixApproximable_smul S hSe hapx fun a b => isBreuilKisinApproximable_of_mem_K0 S hSe hR (hK0 a b))) i j
end HodgeMatrixTwist
end
end SemistableCompatibility
end
section

open scoped Matrix Nat
open PadicHodge PadicHodge.Z BreuilKisin Polynomial

namespace SemistableCompatibility
noncomputable section
namespace NilpotentConjugationShape
open NilpotentMatrixExponential HodgeMatrixTwist PolynomialBoundExponential
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem conj_nil {R : Type} [CommRing R] (Y : GL (Fin n) R) {M : Matrix (Fin n) (Fin n) R} (hM : IsNilpotent M) :
    IsNilpotent (Y.val * M * Y⁻¹.val) := by
  obtain ⟨k, hk⟩ := hM
  refine ⟨k, ?_⟩
  have : ∀ j, (Y.val * M * Y⁻¹.val) ^ j = Y.val * M ^ j * Y⁻¹.val := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Y⁻¹.val Y.val, Units.inv_mul, Matrix.one_mul]
  rw [this, hk]; simp

theorem nexp_mul_inv_eq_inv_mul_nexp_conj {R : Type} [CommRing R] (_hf : ∀ i : ℕ, IsUnit ((i ! : ℕ) : R)) (Y : GL (Fin n) R)
    (M : Matrix (Fin n) (Fin n) R) (hM : IsNilpotent M) (d : R) :
    nilpotentExp (d • M) * Y⁻¹.val = Y⁻¹.val * nilpotentExp (d • (Y.val * M * Y⁻¹.val)) := by
  have hM' := conj_nil Y hM
  refine nexp_mul_eq_mul_nexp_of_intertwine _ _ _ (hM.smul d) (hM'.smul d) ?_
  rw [Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

theorem tau_rel (ρ : Γ p → GL (Fin n) ℤ_[p]) (τ : Γ p) (P0 Nm : Matrix (Fin n) (Fin n) (B0 p)) (hNm : IsNilpotent Nm)
    (Y : GL (Fin n) (B0 p)) (lam : B0 p)
    (hP : (ρ τ).val.map (aB ℤ_[p]) * P0.map (gB ℤ_[p] τ) = P0 * nilpotentExp (logKummerCocycle ℤ_[p] τ • Nm))
    (hN : Nm.map (gB ℤ_[p] τ) = Nm) (hY : Y⁻¹.val.map (gB ℤ_[p] τ) = Y⁻¹.val) :
    (ρ τ).val.map (aB ℤ_[p]) * (P0 * nilpotentExp ((-lam) • Nm) * Y⁻¹.val).map (gB ℤ_[p] τ) =
      P0 * nilpotentExp ((-lam) • Nm) * Y⁻¹.val *
        nilpotentExp ((logKummerCocycle ℤ_[p] τ - (gB ℤ_[p] τ lam - lam)) • (Y.val * Nm * Y⁻¹.val)) := by
  rw [Matrix.mul_assoc _ Y⁻¹.val, ← nexp_mul_inv_eq_inv_mul_nexp_conj fac_B Y Nm hNm, Matrix.map_mul, Matrix.map_mul, hY,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP, nilpotentExp_map _ _ fac_B (hNm.smul _), Matrix.map_smul' _ _ _ (map_mul _), hN,
    Matrix.mul_assoc P0, nexp_smul_mul_nexp_smul_eq_add fac_B hNm]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (nilpotentExp _) (nilpotentExp _), nexp_smul_mul_nexp_smul_eq_add fac_B hNm, map_neg]
  congr 3; ring_nf

theorem p_shape (P : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p ℤ_[p])) (P0 Nm : Matrix (Fin n) (Fin n) (B0 p))
    (hNm : IsNilpotent Nm) (Y : GL (Fin n) (B0 p)) (lam : B0 p)
    (hP : P = P0.map C * nilpotentExp (-((X : SemistablePeriodRing₂ p ℤ_[p]) • Nm.map C))) :
    P * Y⁻¹.val.map C = (P0 * nilpotentExp ((-lam) • Nm) * Y⁻¹.val).map C *
      nilpotentExp ((C lam - X) • (Y.val * Nm * Y⁻¹.val).map C) := by
  let YC : GL (Fin n) (SemistablePeriodRing₂ p ℤ_[p]) := Matrix.GeneralLinearGroup.map C Y
  have hC := map_nil C hNm
  have eY : Y⁻¹.val.map C = YC⁻¹.val := rfl
  have e1 : (Y.val * Nm * Y⁻¹.val).map C = YC.val * Nm.map C * YC⁻¹.val := by
    simp only [Matrix.map_mul]; rfl
  rw [e1, Matrix.map_mul, Matrix.map_mul, nilpotentExp_map _ _ fac_B (hNm.smul _), Matrix.map_smul' _ _ _ (map_mul _), eY,
    Matrix.mul_assoc, ← nexp_mul_inv_eq_inv_mul_nexp_conj fac_S YC _ hC, ← Matrix.mul_assoc, Matrix.mul_assoc (P0.map C),
    nexp_smul_mul_nexp_smul_eq_add fac_S hC, hP, map_neg, ← neg_smul]
  congr 4; ring_nf

theorem mul_eq_nilpotentExp_X_sub_C_mul (Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p ℤ_[p])) (Q0 Nm : Matrix (Fin n) (Fin n) (B0 p))
    (hNm : IsNilpotent Nm) (Y : GL (Fin n) (B0 p)) (lam : B0 p)
    (hQ : Q = nilpotentExp ((X : SemistablePeriodRing₂ p ℤ_[p]) • Nm.map C) * Q0.map C) :
    Y.val.map C * Q = nilpotentExp ((X - C lam) • (Y.val * Nm * Y⁻¹.val).map C) *
      (Y.val * (nilpotentExp (lam • Nm) * Q0)).map C := by
  let YC : GL (Fin n) (SemistablePeriodRing₂ p ℤ_[p]) := Matrix.GeneralLinearGroup.map C Y
  have hC := map_nil C hNm
  have hC' := conj_nil YC hC
  have e1 : (Y.val * Nm * Y⁻¹.val).map C = YC.val * Nm.map C * YC⁻¹.val := by
    simp only [Matrix.map_mul]; rfl
  have e2 : ∀ s : SemistablePeriodRing₂ p ℤ_[p], YC.val * nilpotentExp (s • Nm.map C) = nilpotentExp (s • (YC.val * Nm.map C * YC⁻¹.val)) * YC.val :=
    fun s =>
      (nexp_mul_eq_mul_nexp_of_intertwine _ _ _ (hC'.smul s) (hC.smul s) (by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one])).symm
  have eL : Y.val.map C = YC.val := rfl
  have eR : (Y.val * (nilpotentExp (lam • Nm) * Q0)).map C = YC.val * (nilpotentExp (C lam • Nm.map C) * Q0.map C) := by
    rw [Matrix.map_mul, Matrix.map_mul, nilpotentExp_map _ _ fac_B (hNm.smul _), Matrix.map_smul' _ _ _ (map_mul _), eL]
  rw [e1, eR, eL, hQ, ← Matrix.mul_assoc, e2, ← Matrix.mul_assoc YC.val, e2,
    ← Matrix.mul_assoc (nilpotentExp _) (nilpotentExp _ * YC.val), ← Matrix.mul_assoc (nilpotentExp _) (nilpotentExp _), nexp_smul_mul_nexp_smul_eq_add fac_S hC']
  congr 3; ring_nf
end NilpotentConjugationShape
end
end SemistableCompatibility
end
section

open scoped Matrix Nat
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin Polynomial

namespace SemistableCompatibility
noncomputable section
namespace FixedPeriodMatrix
open DeRhamApproximation HodgeMatrixTwist NilpotentMatrixExponential
variable {p : ℕ} [Fact p.Prime] {N : ℕ}

theorem fix_K0 {K : PadicCoeffField p} (hIv : BreuilKisin.T.PeriodRingInvariants p ℤ_[p] K) {Nm : Matrix (Fin N) (Fin N) (B0 p)}
    (hK0 : ∀ i j, Nm i j ∈ K0 ℤ_[p] K) (g : Γ p) (hg : g ∈ K.fixingSubgroup) : Nm.map (gB ℤ_[p] g) = Nm := by
  ext i j; exact (hIv.fix _ (hK0 i j)).2.2 g hg

theorem mk_per {K : PadicCoeffField p} {u : Fl p} (hu : Un K u) (hR : T.BreuilKisinRing p K u) (hIv : BreuilKisin.T.PeriodRingInvariants p ℤ_[p] K) {h : ℕ}
    (ρ : Γ p → GL (Fin N) ℤ_[p]) (P0 Q0 Nm : Matrix (Fin N) (Fin N) (B0 p)) (A : GL (Fin N) (B0 p))
    (hNm : IsNilpotent Nm) (hK0 : ∀ i j, Nm i j ∈ K0 ℤ_[p] K)
    (hA : ∀ i j, A.val i j ∈ K0 ℤ_[p] K ∧ A⁻¹.val i j ∈ K0 ℤ_[p] K)
    (hrel : Nm * A.val = (p : B0 p) • (A.val * Nm.map (fB ℤ_[p]))) (hφ : P0.map (fB ℤ_[p]) = P0 * A.val)
    (hPQ : P0 * Q0 = tB p ℤ_[p] ^ h • (1 : Matrix (Fin N) (Fin N) (B0 p)))
    (hP : ∀ g ∈ K.fixingSubgroup, (ρ g).val.map (aB ℤ_[p]) * P0.map (gB ℤ_[p] g) = P0 * nilpotentExp (logKummerCocycle ℤ_[p] g • Nm))
    (lam : B0 p) (l : BdRPlus p) (hlφ : fB ℤ_[p] lam = p * lam) (hlσ : ∀ g, σDp g l = l + ιp (logKummerCocycle ℤ_[p] g))
    (hlg : ∀ g ∈ K.fixingSubgroup, σF g u = u → gB ℤ_[p] g lam = lam + logKummerCocycle ℤ_[p] g)
    (hapx : ∀ h, IsBreuilKisinApproximable K u h (l - ιp lam)) :
    ∃ π : RationalHodgePeriodMatrix K u N h ρ, π.P = P0 * nilpotentExp ((-lam) • Nm) ∧ π.Q = nilpotentExp (lam • Nm) * Q0 ∧ π.A0 = A := by
  have hfix := fun g hg => fix_K0 hIv hK0 g hg
  have hNf := map_nil (fB ℤ_[p]) hNm
  refine ⟨⟨P0 * nilpotentExp ((-lam) • Nm), nilpotentExp (lam • Nm) * Q0, A, fun g hg hgu => ?_, ?_, ?_, hA,
    exists_approximable_hodge_factorization hu.1 hR ρ P0 Q0 Nm hNm hK0 hfix hPQ hP lam l hlσ (hapx h)⟩, rfl, rfl, rfl⟩
  · rw [Matrix.map_mul, ← Matrix.mul_assoc, hP g hg, nilpotentExp_map _ _ fac_B (hNm.smul _),
      Matrix.map_smul' _ _ _ (map_mul _), hfix g hg, map_neg, hlg g hg hgu, Matrix.mul_assoc,
      nexp_smul_mul_nexp_smul_eq_add fac_B hNm]
    congr 3; ring
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (nilpotentExp _), nexp_smul_mul_nexp_smul_eq_add fac_B hNm, neg_add_cancel, zero_smul,
      nexp_zero_eq_one, Matrix.one_mul, hPQ]
  · have e : nilpotentExp ((-lam) • Nm) * A.val = A.val * nilpotentExp ((-(p * lam)) • Nm.map (fB ℤ_[p])) :=
      nexp_mul_eq_mul_nexp_of_intertwine _ _ _ (hNm.smul _) (hNf.smul _) (by
        rw [Matrix.smul_mul, hrel, Matrix.mul_smul, smul_smul]; congr 1; ring)
    rw [Matrix.map_mul, hφ, nilpotentExp_map _ _ fac_B (hNm.smul _), Matrix.map_smul' _ _ _ (map_mul _), map_neg, hlφ,
      Matrix.mul_assoc, ← e, Matrix.mul_assoc]
end FixedPeriodMatrix
end
end SemistableCompatibility
end
section

open scoped Matrix Nat
open PadicHodge PadicHodge.Z BreuilKisin Polynomial

namespace SemistableCompatibility
noncomputable section
namespace InverseMatrixShape
open NilpotentMatrixExponential PolynomialBoundExponential
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem comm_smul {R : Type} [CommRing R] [IsDomain R] {P Q : Matrix (Fin n) (Fin n) R} {c : R} (hc : c ≠ 0)
    (h : P * Q = c • (1 : Matrix (Fin n) (Fin n) R)) : Q * P = c • (1 : Matrix (Fin n) (Fin n) R) := by
  have hd : Q.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at this
    exact pow_ne_zero _ hc this.symm
  have h1 : (Q * P - c • 1) * Q = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
      sub_self]
  have h2 : (Q * P - c • 1) * (Q * Q.adjugate) = 0 := by rw [← Matrix.mul_assoc, h1, Matrix.zero_mul]
  rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one] at h2
  exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left hd)

theorem cc_fSp (f : SemistablePeriodRing₂ p ℤ_[p]) : (fSp p ℤ_[p] f).coeff 0 = fB ℤ_[p] (f.coeff 0) := by
  have : (constantCoeff : SemistablePeriodRing₂ p ℤ_[p] →+* B0 p).comp (fSp p ℤ_[p]) = (fB ℤ_[p]).comp constantCoeff :=
    Polynomial.ringHom_ext (fun a => by simp [fSp_C]) (by simp [fSp_X])
  have := RingHom.congr_fun this f
  simpa [constantCoeff_apply] using this

theorem cc_mul (M M' : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p ℤ_[p])) :
    (M * M').map (fun f => f.coeff 0) = M.map (fun f => f.coeff 0) * M'.map (fun f => f.coeff 0) := by
  ext i j
  simp [Matrix.mul_apply, Polynomial.mul_coeff_zero, finsetSum_coeff]

theorem nexp_neg_mul_nexp₂ (M : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p ℤ_[p])) (hM : IsNilpotent M) :
    nilpotentExp (-M) * nilpotentExp M = 1 := by
  rw [← nexp_add_of_commute _ _ fac_S hM.neg hM (Commute.refl M).neg_left, neg_add_cancel, nexp_zero_eq_one]

theorem q_shape (P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p ℤ_[p])) (P0 Q0 Nm : Matrix (Fin n) (Fin n) (B0 p)) (h : ℕ)
    (hNm : IsNilpotent Nm) (hPQ : P * Q = tSp p ℤ_[p] ^ h • (1 : Matrix (Fin n) (Fin n) _))
    (hP : P = P0.map C * nilpotentExp (-((X : SemistablePeriodRing₂ p ℤ_[p]) • Nm.map C)))
    (h0 : P0 * Q0 = tB p ℤ_[p] ^ h • (1 : Matrix (Fin n) (Fin n) (B0 p))) :
    Q = nilpotentExp ((X : SemistablePeriodRing₂ p ℤ_[p]) • Nm.map C) * Q0.map C := by
  have hN := (HodgeMatrixTwist.map_nil C hNm).smul (X : SemistablePeriodRing₂ p ℤ_[p])
  have ht : tSp p ℤ_[p] ^ h ≠ 0 := pow_ne_zero _ (by
    rw [Ne, C_eq_zero]; exact tBmax_ne_zero)
  have e1 : P * (nilpotentExp ((X : SemistablePeriodRing₂ p ℤ_[p]) • Nm.map C) * Q0.map C) = tSp p ℤ_[p] ^ h • (1 : Matrix (Fin n) (Fin n) _) := by
    rw [hP, Matrix.mul_assoc, ← Matrix.mul_assoc (nilpotentExp _), nexp_neg_mul_nexp₂ _ hN, Matrix.one_mul, ← Matrix.map_mul, h0,
      Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_one _ (map_zero _) (map_one _), map_pow]
  have hQP := comm_smul ht hPQ
  have e2 := congrArg (Q * ·) e1
  simp only [← Matrix.mul_assoc, hQP, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at e2
  refine Matrix.ext fun i j => ?_
  have := congrFun (congrFun e2 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact (mul_left_cancel₀ ht this).symm
end InverseMatrixShape
end
end SemistableCompatibility
end
section

open scoped Matrix Nat
open PadicHodge PadicHodge.Z BreuilKisin BreuilKisin.BoundedProjections Polynomial

namespace SemistableCompatibility
noncomputable section
namespace MonodromyDenominatorBound
open NilpotentMatrixExponential PeriodDenominatorBound NilpotentExpInterpolation DenominatorBoundCancellation
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem n1_bound (h c c0 k v c1 : ℕ) (D : ℤ) (a : Fin (h + 1) → ℤ)
    (ha : ∀ i : Fin (h + 1), ∑ s : Fin (h + 1), a s * ((s : ℕ) : ℤ) ^ (i : ℕ) = if (i : ℕ) = 1 then D else 0)
    (z : ℤ_[p]) (hc0 : ∀ e (b : B0 p), Bd e (tB p ℤ_[p] ^ h * b) → Bd (e + c0) b)
    (hv : ∀ e (b : B0 p), Bd e (aB ℤ_[p] ((D : ℤ_[p]) * z) * b) → Bd (e + v) b)
    (hc1 : ∀ e (b : B0 p), Bd e (tB p ℤ_[p] ^ 1 * b) → Bd (e + c1) b)
    (N1 P1 Q1 R : Matrix (Fin n) (Fin n) (B0 p)) (τ : Γ p) (d : B0 p) (hR : MBd 0 R)
    (hN1 : N1 ^ (h + 1) = 0) (hQP : Q1 * P1 = tB p ℤ_[p] ^ h • (1 : Matrix (Fin n) (Fin n) (B0 p)))
    (hτ : R * P1.map (gB ℤ_[p] τ) = P1 * nilpotentExp (d • N1)) (hP1 : MBd c P1) (hQ1 : MBd c Q1)
    (hd : (p : B0 p) ^ k * d = W.zB p ℤ_[p] z * tB p ℤ_[p]) :
    MBd (h * (2 * c + c0) + v + c1) N1 := by
  have e1 : tB p ℤ_[p] ^ h • nilpotentExp (d • N1) = Q1 * (R * P1.map (gB ℤ_[p] τ)) := by
    rw [hτ, ← Matrix.mul_assoc, hQP, Matrix.smul_mul, Matrix.one_mul]
  have hb1 : MBd (c + (0 + c)) (tB p ℤ_[p] ^ h • nilpotentExp (d • N1)) := by
    rw [e1]; exact matrixBound_mul hQ1 (matrixBound_mul hR (matrixBound_map_galois τ hP1))
  have hE : MBd (2 * c + c0) (nilpotentExp (d • N1)) := fun i j => by
    have := hc0 _ _ (by simpa [Matrix.smul_apply] using hb1 i j)
    exact bd_mono (by omega) this
  have hY : (d • N1) ^ (h + 1) = 0 := by rw [_root_.smul_pow, hN1, smul_zero]
  have hL := bound_log h (2 * c + c0) D a ha hY hE
  intro i j
  have h1 := bd_mul (bd_p (p := p) k) (hL i j)
  have e2 : (p : B0 p) ^ k * (((D : B0 p) • d • N1) i j) = aB ℤ_[p] ((D : ℤ_[p]) * z) * (tB p ℤ_[p] ^ 1 * N1 i j) := by
    rw [BreuilKisin.LimitsOfData.aB_z, map_mul, map_intCast, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, pow_one]
    linear_combination ((D : B0 p) * N1 i j) * hd
  rw [e2, zero_add] at h1
  exact bd_mono (by omega) (hc1 _ _ (hv _ _ h1))
end MonodromyDenominatorBound
end
end SemistableCompatibility
end
section

open scoped Matrix Nat
open PadicHodge PadicHodge.Z BreuilKisin BreuilKisin.BoundedProjections Polynomial

namespace SemistableCompatibility
noncomputable section
namespace LinearPolynomialBound
open DeRhamApproximation PeriodDenominatorBound NilpotentExpInterpolation DenominatorBoundCancellation HodgeMatrixTwist FixedPeriodMatrix PolynomialBoundExponential InverseMatrixShape MonodromyDenominatorBound NilpotentConjugationShape NilpotentMatrixExponential
variable {p : ℕ} [Fact p.Prime]

theorem deg_y (lam : B0 p) : (C lam - X : SemistablePeriodRing₂ p ℤ_[p]).natDegree ≤ 1 :=
  (natDegree_sub_le _ _).trans (by simp)
theorem deg_y' (lam : B0 p) : (X - C lam : SemistablePeriodRing₂ p ℤ_[p]).natDegree ≤ 1 :=
  (natDegree_sub_le _ _).trans (by simp)
theorem polyBound_C_sub_X {cl : ℕ} {lam : B0 p} (h : Bd cl lam) : PBd cl (C lam - X : SemistablePeriodRing₂ p ℤ_[p]) := by
  rw [sub_eq_add_neg]; exact polyBound_add (polyBound_C h) (polyBound_neg (polyBound_mono (Nat.zero_le _) polyBound_X))
theorem polyBound_X_sub_C {cl : ℕ} {lam : B0 p} (h : Bd cl lam) : PBd cl (X - C lam : SemistablePeriodRing₂ p ℤ_[p]) := by
  rw [sub_eq_add_neg]; exact polyBound_add (polyBound_mono (Nat.zero_le _) polyBound_X) (polyBound_neg (polyBound_C h))
end LinearPolynomialBound

open LinearPolynomialBound DeRhamApproximation PeriodDenominatorBound NilpotentExpInterpolation DenominatorBoundCancellation HodgeMatrixTwist FixedPeriodMatrix PolynomialBoundExponential InverseMatrixShape MonodromyDenominatorBound NilpotentConjugationShape NilpotentMatrixExponential
variable {p : ℕ} [Fact p.Prime]

theorem ubF : T.UniformBoundImplication p := by
  intro _hE _hC hI hL hU K h hK
  obtain ⟨u, hu⟩ := BreuilKisin.E.exists_uniformizer_of_finiteDimensional₂ hK
  have hR : BreuilKisin.T.BreuilKisinRing p K u := BreuilKisin.sf' p K u hu
  have hIv : BreuilKisin.T.PeriodRingInvariants p ℤ_[p] K := BreuilKisin.iv' p ℤ_[p] K BreuilKisin.E.isFiniteFlatAlgebra_padicInt hK
  obtain ⟨lam, l, hlφ, hlσ, hlg, hlapx, τ, hτK, k, z, hz, hkz⟩ := hL K u hu
  obtain ⟨c, hc⟩ := hU K u h hu
  obtain ⟨D, a, hD, ha⟩ := interp h
  obtain ⟨c0, hc0⟩ := exists_bound_of_t_pow_mul (p := p) h
  obtain ⟨c1, hc1⟩ := exists_bound_of_t_pow_mul (p := p) 1
  obtain ⟨v, hv⟩ := bd_unit (p := p) (w := (D : ℤ_[p]) * z) (mul_ne_zero (Int.cast_ne_zero.2 hD) hz)
  obtain ⟨cl, hcl⟩ := bd_ex lam
  obtain ⟨cf, hcf⟩ := exists_forall_small_prime_pow_mul fun s : Fin (h + 1) => Ring.inverse (((s : ℕ) ! : ℕ) : B0 p)
  refine ⟨(h * cl + (c + (cf + h * (h * (2 * c + c0) + v + c1)))) +
    (h * cl + (c + (cf + h * (h * (2 * c + c0) + v + c1)))), fun N ρ ⟨P, Q, hP, hPQ⟩ => ?_⟩
  set cN := h * (2 * c + c0) + v + c1 with hcN
  set E := h * cl + (c + (cf + h * cN)) with hE
  obtain ⟨A, Nm, hφ, -, hnil, hrel, hK0s, hPe, hP0⟩ := hI.phi ℤ_[p] K N h ρ P Q BreuilKisin.E.isFiniteFlatAlgebra_padicInt hK hP hPQ
  set P0 := P.map fun f => f.coeff 0 with hP0d
  set Q0 := Q.map fun f => f.coeff 0 with hQ0d
  have h0 : P0 * Q0 = tB p ℤ_[p] ^ h • (1 : Matrix (Fin N) (Fin N) (B0 p)) := by
    rw [hP0d, hQ0d, ← cc_mul, hPQ]
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, tSp, ← C_pow]
    split_ifs
    · rw [mul_one, mul_one, coeff_C_zero]
    · simp
  have hφ0 : P0.map (fB ℤ_[p]) = P0 * A.val := by
    have eA : (A.val.map C).map (fun f : SemistablePeriodRing₂ p ℤ_[p] => f.coeff 0) = A.val := Matrix.ext fun i j => by simp
    have h1 := congrArg (Matrix.map · fun f : SemistablePeriodRing₂ p ℤ_[p] => f.coeff 0) hφ
    rw [cc_mul, eA] at h1
    refine Matrix.ext fun i j => ?_
    have h2 := congrFun (congrFun h1 i) j
    simp only [cc_fSp, Matrix.map_apply] at h2
    exact h2
  have hP0' : ∀ g ∈ K.fixingSubgroup, (ρ g).val.map (aB ℤ_[p]) * P0.map (gB ℤ_[p] g) = P0 * nilpotentExp (logKummerCocycle ℤ_[p] g • Nm) :=
    fun g hg => hP0 g hg
  have hPe' : P = P0.map C * nilpotentExp (-((X : SemistablePeriodRing₂ p ℤ_[p]) • Nm.map C)) := hPe
  obtain ⟨π, hπP, hπQ, hπA⟩ := mk_per hu hR hIv ρ P0 Q0 Nm A hnil (fun i j => (hK0s i j).2.2)
    (fun i j => ⟨(hK0s i j).1, (hK0s i j).2.1⟩) hrel hφ0 h0 hP0' lam l hlφ hlσ hlg hlapx
  obtain ⟨Y, B, hY, hbd, hYB⟩ := hc N ρ π
  rw [hπA] at hbd hYB
  have e1 : Y⁻¹.val.map (fB ℤ_[p]) * Y.val.map (fB ℤ_[p]) = 1 := by
    rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  have hrel1 : (Y.val * Nm * Y⁻¹.val) * (Y.val * A.val * Y⁻¹.val.map (fB ℤ_[p])) =
      (p : B0 p) • ((Y.val * A.val * Y⁻¹.val.map (fB ℤ_[p])) * (Y.val * Nm * Y⁻¹.val).map (fB ℤ_[p])) := by
    simp only [Matrix.map_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Y⁻¹.val Y.val, Units.inv_mul, Matrix.one_mul, ← Matrix.mul_assoc Nm, hrel]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Y⁻¹.val.map _) (Y.val.map _), e1, Matrix.one_mul]
  have hN1 := nil_h h _ _ B (fun i j => bd_zero_iff.2 (hbd i j).2.2.1) (fun i j => bd_zero_iff.2 (hbd i j).2.2.2)
    hrel1 hYB
  have hYτ : Y⁻¹.val.map (gB ℤ_[p] τ) = Y⁻¹.val := fix_K0 hIv (fun i j => (hY i j).2) τ hτK
  have hτ1 := tau_rel ρ τ P0 Nm hnil Y lam (hP0' τ hτK) (fix_K0 hIv (fun i j => (hK0s i j).2.2) τ hτK) hYτ
  have ht : tB p ℤ_[p] ^ h ≠ 0 := pow_ne_zero _ tBmax_ne_zero
  have hQP := comm_smul ht π.PQ
  have hQP1 : (Y.val * π.Q) * (π.P * Y⁻¹.val) = tB p ℤ_[p] ^ h • (1 : Matrix (Fin N) (Fin N) (B0 p)) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc π.Q, hQP, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Units.mul_inv]
  rw [hπP, hπQ] at hQP1 hbd
  have hN1b : MBd cN (Y.val * Nm * Y⁻¹.val) := n1_bound h c c0 k v c1 D a ha z hc0 hv hc1 (Y.val * Nm * Y⁻¹.val) (P0 * nilpotentExp ((-lam) • Nm) * Y⁻¹.val)
    (Y.val * (nilpotentExp (lam • Nm) * Q0)) ((ρ τ).val.map (aB ℤ_[p])) τ _ (matrixBound_map_padicInt _) hN1 hQP1 hτ1
    (fun i j => (hbd i j).1) (fun i j => (hbd i j).2.1) hkz
  have hQs := q_shape P Q P0 Q0 Nm h hnil hPQ hPe' h0
  have hW : ∀ s ≤ h, MBd (cf + h * cN) (Ring.inverse ((s ! : ℕ) : B0 p) • (Y.val * Nm * Y⁻¹.val) ^ s) :=
    fun s hs => matrixBound_mono₂ (by have := Nat.mul_le_mul_right cN hs; omega)
      (matrixBound_smul (hcf ⟨s, Nat.lt_succ_of_le hs⟩) (matrixBound_pow hN1b s))
  have eP : C ((p : B0 p) ^ E) • (P * Y⁻¹.val.map C) = ∑ s ∈ Finset.range (h + 1),
      (C ((p : B0 p) ^ E) * (C lam - X) ^ s) • ((P0 * nilpotentExp ((-lam) • Nm) * Y⁻¹.val) *
        (Ring.inverse ((s ! : ℕ) : B0 p) • (Y.val * Nm * Y⁻¹.val) ^ s)).map C := by
    rw [p_shape P P0 Nm hnil Y lam hPe', nexp_smul_map_C_eq_sum h _ hN1, Matrix.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.mul_smul, smul_smul]
    simp only [Matrix.map_mul]
  have eQ : C ((p : B0 p) ^ E) • (Y.val.map C * Q) = ∑ s ∈ Finset.range (h + 1),
      (C ((p : B0 p) ^ E) * (X - C lam) ^ s) • ((Ring.inverse ((s ! : ℕ) : B0 p) • (Y.val * Nm * Y⁻¹.val) ^ s) *
        (Y.val * (nilpotentExp (lam • Nm) * Q0))).map C := by
    rw [mul_eq_nilpotentExp_X_sub_C_mul Q Q0 Nm hnil Y lam hQs, nexp_smul_map_C_eq_sum h _ hN1, Matrix.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.smul_mul, smul_smul]
    simp only [Matrix.map_mul]
  refine ⟨C ((p : B0 p) ^ E) • (P * Y⁻¹.val.map C), C ((p : B0 p) ^ E) • (Y.val.map C * Q), fun g hg => ?_, ?_,
    fun i j => ?_⟩
  · have hYg : (Y⁻¹.val.map C).map (galoisActionPolynomial ℤ_[p] g) = Y⁻¹.val.map C := Matrix.ext fun i j => by
      simp only [Matrix.map_apply, gSp_C]
      rw [(hIv.fix _ (hY i j).2).2.2 g hg]
    rw [Matrix.map_smul' _ _ _ (map_mul _), gSp_C, map_pow, map_natCast, Matrix.map_mul, hYg, Matrix.mul_smul,
      ← Matrix.mul_assoc, hP g hg]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (Y⁻¹.val.map C),
      ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, hPQ, smul_smul,
      ← C_mul, ← pow_add]
  · have gP := gen h cl (c + (cf + h * cN)) E (C lam - X) (deg_y lam) (polyBound_C_sub_X hcl) _
      (fun s hs => matrixBound_mul (fun a b => (hbd a b).1) (hW s hs)) le_rfl i j
    have gQ := gen h cl ((cf + h * cN) + c) E (X - C lam) (deg_y' lam) (polyBound_X_sub_C hcl) _
      (fun s hs => matrixBound_mul (hW s hs) (fun a b => (hbd a b).2.1)) (by omega) i j
    rw [← eP] at gP
    rw [← eQ] at gQ
    exact ⟨gP.1, gQ.1, fun k => ⟨gP.2 k, gQ.2 k⟩⟩
end
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin BreuilKisin.LimitsOfData Polynomial

set_option linter.unusedSectionVars false
namespace SemistableCompatibility.PolynomialLimitFunctionals
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem p_pow_dvd_polynomial_iff_coeff {R : Type} [CommRing R] {k : ℕ} {f : R[X]} :
    (p : R[X]) ^ k ∣ f ↔ ∀ i, (p : R) ^ k ∣ f.coeff i := by
  rw [show (p : R[X]) ^ k = C ((p : R) ^ k) by simp]; exact C_dvd_iff_dvd_coeff _ _

theorem poly_lim {R m n : Type} [CommRing R] [IsAdicComplete (Ideal.span {(p : R)}) R] (h : ℕ)
    (Y : ℕ → Matrix m n R[X]) (hd : ∀ k i j, (Y k i j).natDegree ≤ h)
    (hY : ∀ k, DvdMatrix ((p : R[X]) ^ k) (Y (k + 1) - Y k)) :
    ∃ L : Matrix m n R[X], (∀ i j, (L i j).natDegree ≤ h) ∧ ∀ k, DvdMatrix ((p : R[X]) ^ k) (L - Y k) := by
  classical
  choose c hc using fun i j (a : ℕ) => prec_dvd (p : R) (fun k => (Y k i j).coeff a) fun k => by
    simpa using p_pow_dvd_polynomial_iff_coeff.1 (hY k i j) a
  refine ⟨Matrix.of fun i j => ∑ a ∈ Finset.range (h + 1), (monomial a (c i j a) : R[X]), fun i j => ?_,
    fun k i j => p_pow_dvd_polynomial_iff_coeff.2 fun a => ?_⟩
  · rw [Matrix.of_apply]
    refine natDegree_sum_le_of_forall_le _ _ fun a ha => (natDegree_monomial_le (R := R) _).trans ?_
    simpa [Nat.lt_succ_iff] using ha
  · simp only [Matrix.sub_apply, Matrix.of_apply, coeff_sub, finsetSum_coeff, coeff_monomial,
      Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with ha
    · exact hc i j a k
    · rw [coeff_eq_zero_of_natDegree_lt ((hd k i j).trans_lt (by omega))]; simp

theorem poly_sep {R m n : Type} [CommRing R] [IsAdicComplete (Ideal.span {(p : R)}) R]
    {X Y : Matrix m n R[X]} (h : ∀ k, DvdMatrix ((p : R[X]) ^ k) (X - Y)) : X = Y := by
  ext i j a
  exact sub_eq_zero.1 (by simpa using haus_dvd (p : R) fun k => p_pow_dvd_polynomial_iff_coeff.1 (h k i j) a)

theorem p_pow_dvd_matrix_map_C {R m n : Type} [CommRing R] {k : ℕ} {X : Matrix m n R} (h : DvdMatrix ((p : R) ^ k) X) :
    DvdMatrix ((p : R[X]) ^ k) (X.map C) := by simpa using h.map (p := p) (C : R →+* R[X])

theorem p_pow_dvd_matrix_map_derivative {R m n : Type} [CommRing R] {k : ℕ} {X : Matrix m n R[X]} (h : DvdMatrix ((p : R[X]) ^ k) X) :
    DvdMatrix ((p : R[X]) ^ k) (X.map fun f => derivative f) := fun i j => by
  obtain ⟨q, hq⟩ := h i j
  refine ⟨derivative q, ?_⟩
  rw [Matrix.map_apply, hq, show (p : R[X]) ^ k = C ((p : R) ^ k) by simp, derivative_C_mul]

def cgM (g : Γ p) : M0' p := cM p ℤ_[p] (logT (kummerCocycle₃ g))
theorem mB_cgM_eq_cKB (g : Γ p) : mB p ℤ_[p] (cgM g) = logKummerCocycle ℤ_[p] g := rfl
def gXM (g : Γ p) : (M0' p)[X] →+* (M0' p)[X] := eval₂RingHom (C.comp (gM g)) (X + C (cgM g))
abbrev amaxPolynomialMap : (M0' p)[X] →+* SemistablePeriodRing₂ p ℤ_[p] := mapRingHom (mB p ℤ_[p])
theorem amaxPolynomialMap_injective : Function.Injective (amaxPolynomialMap (p := p)) := Polynomial.map_injective _ amax_to_bmaxPlus_injective
theorem galoisAmaxPolynomial_C (g : Γ p) (a : M0' p) : gXM g (C a) = C (gM g a) := by simp [gXM]
theorem gSp_amaxPolynomialMap (g : Γ p) (f : (M0' p)[X]) : galoisActionPolynomial ℤ_[p] g (amaxPolynomialMap f) = amaxPolynomialMap (gXM g f) := by
  have : (galoisActionPolynomial ℤ_[p] g).comp amaxPolynomialMap = amaxPolynomialMap.comp (gXM g) := Polynomial.ringHom_ext
    (fun a => by simp [galoisActionPolynomial, gXM, galois_mB]) (by simp [galoisActionPolynomial, gXM, mB_cgM_eq_cKB])
  exact RingHom.congr_fun this f
theorem mapX_inj {m n : Type} {X Y : Matrix m n (M0' p)[X]} (h : X.map amaxPolynomialMap = Y.map amaxPolynomialMap) : X = Y := by
  exact Matrix.ext fun i j => amaxPolynomialMap_injective (congrFun (congrFun h i) j)
theorem mapX_g {m n : Type} (g : Γ p) (X : Matrix m n (M0' p)[X]) :
    (X.map (gXM g)).map amaxPolynomialMap = (X.map amaxPolynomialMap).map (galoisActionPolynomial ℤ_[p] g) := by exact Matrix.ext fun _ _ => (gSp_amaxPolynomialMap g _).symm
theorem mapX_z {m n : Type} (X : Matrix m n ℤ_[p]) : (X.map (C.comp zM)).map (amaxPolynomialMap (p := p)) = X.map (coeffToPolynomialPeriods p ℤ_[p]) := by
  ext; simp [periodMap_padicInt_eq]
theorem mapX_der {m n : Type} (X : Matrix m n (M0' p)[X]) :
    (X.map fun f => derivative f).map amaxPolynomialMap = (X.map amaxPolynomialMap).map fun f => derivative f := by
  ext; simp [derivative_map]
theorem galoisAmaxPolynomial_C_padicInt (g : Γ p) (a : ℤ_[p]) : gXM g (C (zM a)) = C (zM a) := by rw [galoisAmaxPolynomial_C, galois_zM]

theorem lift {f : SemistablePeriodRing₂ p ℤ_[p]} {h : ℕ} (hd : f.natDegree ≤ h) (hs : ∀ k, IsPowMultipleOfAmax p _ 0 (f.coeff k)) :
    ∃ f₀ : (M0' p)[X], amaxPolynomialMap f₀ = f ∧ f₀.natDegree ≤ h := by
  choose z hz using hs
  refine ⟨∑ a ∈ Finset.range (h + 1), monomial a (z a), ?_, ?_⟩
  · rw [map_sum, as_sum_range' f (h + 1) (by omega)]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [hz a]
  · refine natDegree_sum_le_of_forall_le _ _ fun a ha => (natDegree_monomial_le _).trans ?_
    simpa [Nat.lt_succ_iff] using ha

theorem exists_functionals_approx (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] (h : ℕ) : ∃ (c : ℕ) (I : Type) (e : I → (M0' p)[X])
    (μ : I → SemistablePeriodRing₂ p ℤ_[p] →+ SemistablePeriodRing₂ p ℤ_[p]) (ν : I → (M0' p)[X] → M0' p),
    (∀ j a b, (∀ g ∈ K.fixingSubgroup, gB ℤ_[p] g a = a) → μ j (C a * b) = C a * μ j b) ∧
    (∀ j b, ∀ g ∈ K.fixingSubgroup, galoisActionPolynomial ℤ_[p] g (μ j b) = μ j b) ∧
    (∀ j f, μ j (amaxPolynomialMap f) = C (mB p _ (ν j f))) ∧ (∀ j, (e j).natDegree ≤ h) ∧
    ∀ f : (M0' p)[X], f.natDegree ≤ h → ∀ k, ∃ F : Finset I, (∀ j ∉ F, (p : M0' p) ^ k ∣ ν j f) ∧
      ∀ F' ⊇ F, (p : (M0' p)[X]) ^ k ∣ p ^ c * f - ∑ j ∈ F', C (ν j f) * e j := by
  classical
  obtain ⟨c, I, e, μ, ν, m1, m2, m3, m4⟩ := funs K
  refine ⟨c, I × Fin (h + 1), fun x => C (e x.1) * X ^ (x.2 : ℕ),
    fun x => AddMonoidHom.mk' (fun f => C (μ x.1 (f.coeff x.2))) fun a b => by simp,
    fun x f => ν x.1 (f.coeff x.2), fun x a b ha => ?_, fun x b g hg => ?_, fun x f => ?_,
    fun x => ?_, fun f hf k => ?_⟩
  · simp [coeff_C_mul, m1 _ _ _ ha]
  · show galoisActionPolynomial ℤ_[p] g (C (μ x.1 (b.coeff x.2))) = C (μ x.1 (b.coeff x.2))
    simp only [galoisActionPolynomial, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, m2 _ _ g hg]
  · simp [m3]
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.lt_succ_iff.1 x.2.2))
  · choose F h1 h2 using fun m : Fin (h + 1) => m4 (f.coeff m) k
    refine ⟨Finset.univ.biUnion fun m => F m ×ˢ {m}, fun x hx => h1 x.2 x.1 fun h => hx
      (Finset.mem_biUnion.2 ⟨x.2, Finset.mem_univ _, Finset.mem_product.2 ⟨h, Finset.mem_singleton_self _⟩⟩),
      fun F' hF => ?_⟩
    have ef : (p : (M0' p)[X]) ^ c * f =
        ∑ m : Fin (h + 1), (p : (M0' p)[X]) ^ c * (C (f.coeff m) * X ^ (m : ℕ)) := by
      rw [← Finset.mul_sum]; congr 1
      conv_lhs => rw [as_sum_range' f (h + 1) (by omega)]
      rw [Finset.sum_range]; simp only [C_mul_X_pow_eq_monomial]
    beta_reduce
    rw [← Finset.sum_fiberwise F' (fun x => x.2), ef, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun m _ => ?_
    have e1 : ∑ x ∈ F'.filter (fun x => x.2 = m), C (ν x.1 (f.coeff x.2)) * (C (e x.1) * X ^ (x.2 : ℕ)) =
        C (∑ j ∈ (F'.filter fun x => x.2 = m).image Prod.fst, ν j (f.coeff m) * e j) * X ^ (m : ℕ) := by
      rw [Finset.sum_image (fun x hx y hy hxy => Prod.ext hxy
        (((Finset.mem_filter.1 hx).2).trans (Finset.mem_filter.1 hy).2.symm)), map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.1 hx).2, map_mul]; ring
    obtain ⟨q, hq⟩ := h2 m ((F'.filter fun x => x.2 = m).image Prod.fst) fun j hj => Finset.mem_image.2
      ⟨(j, m), Finset.mem_filter.2 ⟨hF (Finset.mem_biUnion.2 ⟨m, Finset.mem_univ _,
        Finset.mem_product.2 ⟨hj, Finset.mem_singleton_self _⟩⟩), rfl⟩, rfl⟩
    rw [e1]
    refine ⟨C q * X ^ (m : ℕ), ?_⟩
    have := congrArg C hq
    simp only [map_sub, map_mul, map_pow, map_natCast] at this
    linear_combination (X ^ (m : ℕ) : (M0' p)[X]) * this
end
end SemistableCompatibility.PolynomialLimitFunctionals
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin BreuilKisin.LimitsOfData Polynomial SemistableCompatibility.PolynomialLimitFunctionals

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
namespace SemistableCompatibility.InvariantsFiniteGeneration
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_bound_linearIndependent_invariants (F K : Type) {Λ G ι : Type} [Field F] [Field K] [CommRing Λ] [IsDomain Λ] [Algebra F K]
    [Algebra K Λ] [Algebra F Λ] [IsScalarTower F K Λ] [Module.Finite F K] [Fintype ι] [DecidableEq ι]
    (σ : G → Λ →+* Λ) (ρ : G → Matrix ι ι Λ)
    (hK : ∀ a b : Λ, b ≠ 0 → (∀ g, σ g a * b = a * σ g b) → ∃ κ : K, a = κ • b)
    (hf : ∀ g (z : K), σ g (algebraMap K Λ z) = algebraMap K Λ z) : ∃ r, ∀ (d : ℕ) (v : Fin d → ι → Λ),
      (∀ g i, ρ g *ᵥ (σ g ∘ v i) = v i) → LinearIndependent F v → d ≤ r := by
  let τ : G → (ι → Λ) →+ (ι → Λ) := fun g =>
    ((ρ g).mulVecLin.toAddMonoidHom).comp ((σ g).toAddMonoidHom.compLeft _)
  have τe : ∀ g v, τ g v = ρ g *ᵥ (σ g ∘ v) := fun _ _ => rfl
  have hτ : ∀ g (c : Λ) v, τ g (c • v) = σ g c • τ g v := fun g c v => by
    rw [τe, τe, ← Matrix.mulVec_smul]; congr 1; ext; simp
  let L' : Submodule K (ι → Λ) :=
    { carrier := {x | ∀ g, τ g x = x}
      zero_mem' := fun g => map_zero _
      add_mem' := fun {x y} a b g => by rw [map_add, a, b]
      smul_mem' := fun z x a g => by rw [← algebraMap_smul Λ, hτ, a, hf] }
  have fin : Module.Finite K L' := by
    rw [← Module.rank_lt_aleph0_iff]
    refine (rank_le (n := Fintype.card ι) fun s hs => ?_).trans_lt Cardinal.natCast_lt_aleph0
    have := indep σ τ hτ hK _ (fun g (l : s) => l.1.2 g) (hs.map' L'.subtype L'.ker_subtype)
    simpa using this.fintype_card_le_finrank
  haveI : Module.Finite F L' := Module.Finite.trans K L'
  refine ⟨Module.finrank F L', fun d v h1 h2 => ?_⟩
  have : LinearIndependent F fun i => (⟨v i, fun g => h1 g i⟩ : L') :=
    LinearIndependent.of_comp (L'.subtype.restrictScalars F) h2
  simpa using this.fintype_card_le_finrank

theorem exists_equivariant_map_amaxPolynomial_bdr : ∃ Φ : (M0' p)[X] →+* (BdRPlus p)[X], (∀ a, Φ (C a) = C (ιp (mB p _ a))) ∧
    (∀ g f, Φ (gXM g f) = (Φ f).map (σDp g)) ∧
    ∀ h (f : (M0' p)[X]), f.natDegree ≤ h → (∀ m ≤ h, (Φ f).coeff m = 0) → f = 0 := by
  obtain ⟨l, -, hl⟩ := PadicHodge.Z.ex_ell (p := p)
  let κ : M0' p →+* BdRPlus p := ιp.comp (mB p _)
  have κg : ∀ g x, κ (gM g x) = σDp g (κ x) := fun g x => (congrArg ιp (galois_mB g x).symm).trans (ιp_σ g _)
  let Φ : (M0' p)[X] →+* (BdRPlus p)[X] := (compRingHom (X + C l)).comp (mapRingHom κ)
  have ΦC : ∀ a, Φ (C a) = C (κ a) := fun a => by simp [Φ]
  refine ⟨Φ, ΦC, fun g f => ?_, fun h f hf hc => ?_⟩
  · have : Φ.comp (gXM g) = (mapRingHom (σDp g)).comp Φ := Polynomial.ringHom_ext
      (fun a => by simp [gXM, ΦC, κg]) (by
        simp only [RingHom.comp_apply, gXM, coe_eval₂RingHom, eval₂_X, map_add, ΦC, coe_mapRingHom]
        simp only [Φ, RingHom.comp_apply, coe_mapRingHom, map_X, coe_compRingHom, X_comp, Polynomial.map_add,
          Polynomial.map_C, hl]
        simp only [map_add, κ, RingHom.comp_apply, mB_cgM_eq_cKB]
        rw [add_assoc]; rfl)
    exact RingHom.congr_fun this f
  · have d : (Φ f).natDegree ≤ h := natDegree_comp_le.trans (by
      rw [natDegree_X_add_C, mul_one]; exact natDegree_map_le.trans hf)
    have z : Φ f = 0 := Polynomial.ext fun m => by
      rcases le_or_gt m h with hm | hm
      · exact hc m hm
      · simpa using coeff_eq_zero_of_natDegree_lt (d.trans_lt hm)
    have e : (f.map κ).comp (X + C l) = 0 := z
    have e2 := congrArg (·.comp (X - C l)) e
    simp only [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X, zero_comp] at e2
    exact Polynomial.map_injective κ (ιp_inj.comp amax_to_bmaxPlus_injective) (by simpa using e2)

theorem invariants_degree_le_finitely_generated (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] (N h : ℕ) (ρ : Γ p → Matrix (Fin N) (Fin N) ℤ_[p]) :
    ∃ (d : ℕ) (P : Matrix (Fin N) (Fin d) (M0' p)[X]), (∀ i j, (P i j).natDegree ≤ h) ∧
      (∀ g ∈ K.fixingSubgroup, (ρ g).map (C.comp zM) * P.map (gXM g) = P) ∧ ∀ x : Fin N → (M0' p)[X],
        (∀ i, (x i).natDegree ≤ h) → (∀ g ∈ K.fixingSubgroup, (ρ g).map (C.comp zM) *ᵥ (gXM g ∘ x) = x) →
        ∃ a : Fin d → ℤ_[p], x = P *ᵥ (C.comp zM ∘ a) := by
  classical
  letI : Algebra ℤ_[p] (M0' p)[X] := (C.comp zM).toAlgebra
  have zs : ∀ (z : ℤ_[p]) (x : Fin N → (M0' p)[X]), z • x = C (zM z) • x := fun _ _ => rfl
  have gs : ∀ g (z : ℤ_[p]) (x : Fin N → (M0' p)[X]), gXM g ∘ (C (zM z) • x) = C (zM z) • (gXM g ∘ x) :=
    fun g z x => by ext1 i; simp [galoisAmaxPolynomial_C_padicInt]
  let L : Submodule ℤ_[p] (Fin N → (M0' p)[X]) :=
    { carrier := {x | (∀ i, (x i).natDegree ≤ h) ∧
        ∀ g ∈ K.fixingSubgroup, (ρ g).map (C.comp zM) *ᵥ (gXM g ∘ x) = x}
      zero_mem' := ⟨fun i => by simp, fun g _ => by ext; simp [Matrix.mulVec, dotProduct]⟩
      add_mem' := fun {x y} a b => ⟨fun i => (natDegree_add_le _ _).trans (max_le (a.1 i) (b.1 i)),
        fun g hg => by
          rw [show gXM g ∘ (x + y) = gXM g ∘ x + gXM g ∘ y by ext1; simp, Matrix.mulVec_add, a.2 g hg, b.2 g hg]⟩
      smul_mem' := fun z x a => ⟨fun i => (natDegree_C_mul_le (zM z) (x i)).trans (a.1 i),
        fun g hg => by rw [zs, gs, Matrix.mulVec_smul, a.2 g hg]⟩ }
  letI : Algebra K (BdRPlus p) := ((fD p).comp (algebraMap K (Qp p))).toAlgebra
  haveI : IsScalarTower ℚ_[p] K (BdRPlus p) := .of_algebraMap_eq fun q => (algClosureToBdRPlus_padic q).symm
  have κz : ∀ z, ιp (mB p _ (zM z)) = qD p z := fun z => (ι_aB z).trans ((algClosureToBdRPlus_padicInt z).trans (qD_eq_aD_algebraMap z).symm)
  obtain ⟨Φ, ΦC, Φg, Φ0⟩ := exists_equivariant_map_amaxPolynomial_bdr (p := p)
  let w : (Fin N → (M0' p)[X]) → Fin N × Fin (h + 1) → BdRPlus p := fun x q => (Φ (x q.1)).coeff q.2
  let ρ' : Γ p → Matrix (Fin N × Fin (h + 1)) (Fin N × Fin (h + 1)) (BdRPlus p) := fun g a b =>
    if a.2 = b.2 then qD p (ρ g a.1 b.1) else 0
  have wi : ∀ x ∈ L, ∀ g ∈ K.fixingSubgroup, ρ' g *ᵥ (σDp g ∘ w x) = w x := fun x hx g hg => by
    funext a
    have := congrArg (fun f => (Φ f).coeff a.2) (congrFun (hx.2 g hg) a.1)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply, RingHom.comp_apply, map_sum,
      map_mul, ΦC, Φg, finsetSum_coeff, coeff_C_mul, coeff_map, κz] at this
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ρ', w, Function.comp_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact this
  obtain ⟨r, hr⟩ := exists_bound_linearIndependent_invariants ℚ_[p] K (fun g : K.fixingSubgroup => σDp g) (fun g => ρ' g)
    (fun a b hb h => by
      obtain ⟨κ, h1, h2⟩ := ratio (K := K) a b hb fun g hg => h ⟨g, hg⟩
      exact ⟨⟨κ, h1⟩, h2⟩) fun g z =>
    (galois_algClosureToBdRPlus _ _).trans (congrArg _ ((IntermediateField.mem_fixingSubgroup_iff _ _).1 g.2 _ z.2))
  have tf0 : ∀ f : (M0' p)[X], C (zM (p : ℤ_[p])) * f = 0 → f = 0 := fun f hf => Polynomial.ext fun m =>
    amax_eq_zero_of_p_mul_eq_zero₃ _ (by simpa [coeff_C_mul] using congrArg (coeff · m) hf)
  obtain ⟨d, v, hv⟩ := fg (p := p) (L := L)
    (fun x hx => Subtype.ext (funext fun i => tf0 _ (congrFun (congrArg Subtype.val hx) i)))
    (fun x hx => Subtype.ext (funext fun i => Polynomial.ext fun m => M_haus fun k => by
      obtain ⟨y, rfl⟩ := hx k
      exact ⟨(y.1 i).coeff m, show (C (zM ((p : ℤ_[p]) ^ k)) * y.1 i).coeff m = _ by rw [coeff_C_mul]; simp⟩))
    r fun d v hv => by
    refine hr d (fun i => w (v i).1) (fun g i => wi _ (v i).2 g g.2)
      (Fintype.linearIndependent_iff.2 fun a ha i => ?_)
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[p]) a
    choose z hz using hb
    have hz' : ∀ i, (z i : ℚ_[p]) = (b : ℤ_[p]) * a i := hz
    have h0 := Fintype.linearIndependent_iff.1 hv z (Subtype.ext (funext fun j => ?_)) i
    · have := hz' i
      rw [h0] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (by simpa using nonZeroDivisors.ne_zero b.2)
    · refine Φ0 h _ ((∑ i, z i • v i).2.1 j) fun m hm => ?_
      have := congrArg (qD p b * ·) (congrFun ha (j, ⟨m, by omega⟩))
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Finset.mul_sum, w] at this
      simp only [Algebra.smul_def, mul_zero] at this
      simp only [Submodule.coe_sum, Submodule.coe_smul, zs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum,
        map_mul, ΦC, finsetSum_coeff, κz, hz', map_mul, mul_assoc, coeff_C_mul]
      exact (Finset.sum_congr rfl fun _ _ => rfl).trans this
  refine ⟨d, Matrix.of fun i j => (v j).1 i, fun i j => (v j).2.1 i, fun g hg => ?_, fun x h1 h2 => ?_⟩
  · exact Matrix.ext fun i j => congrFun ((v j).2.2 g hg) i
  · obtain ⟨a, ha⟩ := hv ⟨x, h1, h2⟩
    refine ⟨a, funext fun i => ?_⟩
    have := congrFun (congrArg Subtype.val ha) i
    simp only [Submodule.coe_sum, Submodule.coe_smul, zs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this]
    simp [Matrix.mulVec, dotProduct, mul_comm]
end
end SemistableCompatibility.InvariantsFiniteGeneration
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin BreuilKisin.LimitsOfData Polynomial SemistableCompatibility.PolynomialLimitFunctionals SemistableCompatibility.InvariantsFiniteGeneration

set_option linter.unusedSectionVars false
namespace SemistableCompatibility.PPowerCoefficientCancel
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem coeff_p_pow_mul {R : Type} [CommRing R] (k m : ℕ) (f : R[X]) :
    ((p : R[X]) ^ k * f).coeff m = (p : R) ^ k * f.coeff m := by
  rw [← C_eq_natCast, ← C_pow, coeff_C_mul]
theorem amaxPolynomial_p_pow_mul_cancel {k : ℕ} {f g : (M0' p)[X]} (h : (p : (M0' p)[X]) ^ k * f = p ^ k * g) : f = g :=
  Polynomial.ext fun m => amax_p_pow_mul_cancel (by rw [← coeff_p_pow_mul, ← coeff_p_pow_mul, h])
theorem natDegree_p_pow_mul_le {R : Type} [CommRing R] (k : ℕ) (f : R[X]) : ((p : R[X]) ^ k * f).natDegree ≤ f.natDegree := by
  rw [← C_eq_natCast, ← C_pow]; exact natDegree_C_mul_le _ _
theorem der_C {R a b c : Type} [CommRing R] [Fintype b] (P : Matrix a b R[X]) (q : Matrix b c R) :
    (P * q.map C).map (fun f => derivative f) = P.map (fun f => derivative f) * q.map C := by
  ext i j : 1; simp [Matrix.mul_apply, derivative_mul]
theorem map_derivative_p_pow_smul {R a b : Type} [CommRing R] (k : ℕ) (M : Matrix a b R[X]) :
    (((p : R[X]) ^ k) • M).map (fun f => derivative f) = ((p : R[X]) ^ k) • M.map (fun f => derivative f) := by
  ext i j : 1; simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, ← C_eq_natCast, ← C_pow, derivative_C_mul]

theorem exists_finite_factorization_of_null_family (K : PadicCoeffField p) [FiniteDimensional ℚ_[p] K] {N n h : ℕ} (ρ : Γ p → Matrix (Fin N) (Fin N) ℤ_[p])
    {I : Type} (e : I → (M0' p)[X]) (D : I → Matrix (Fin N) (Fin n) (M0' p)[X])
    (Xm : Matrix (Fin N) (Fin n) (M0' p)[X]) (he : ∀ j, (e j).natDegree ≤ h)
    (hD : ∀ j a b, (D j a b).natDegree ≤ h)
    (h1 : ∀ j, ∀ g ∈ K.fixingSubgroup, (ρ g).map (C.comp zM) * (D j).map (gXM g) = D j)
    (h2 : ∀ k, ∃ F : Finset I, (∀ j ∉ F, DvdMatrix ((p : (M0' p)[X]) ^ k) (D j)) ∧
      ∀ F' ⊇ F, DvdMatrix ((p : (M0' p)[X]) ^ k) (Xm - ∑ j ∈ F', e j • D j)) :
    ∃ (d : ℕ) (P : Matrix (Fin N) (Fin d) (M0' p)[X]) (Q : Matrix (Fin d) (Fin n) (M0' p)[X]),
      (∀ g ∈ K.fixingSubgroup, (ρ g).map (C.comp zM) * P.map (gXM g) = P) ∧ P * Q = Xm ∧
      ∀ k, ∃ F : Finset I, ∀ F' ⊇ F, DvdMatrix ((p : (M0' p)[X]) ^ k)
        ((P.map fun f => derivative f) * Q - ∑ j ∈ F', e j • (D j).map fun f => derivative f) := by
  classical
  have := isAdicComplete_MA_span_p (p := p) (A := ℤ_[p])
  obtain ⟨d, P, -, hP, hg⟩ := invariants_degree_le_finitely_generated K N h ρ
  have key : ∀ k j, DvdMatrix ((p : (M0' p)[X]) ^ k) (D j) → ∃ q : Matrix (Fin d) (Fin n) (M0' p),
      D j = (p : (M0' p)[X]) ^ k • (P * q.map C) := fun k j hj => by
    obtain ⟨Z, hZ⟩ := hj.ex
    have hi : ∀ g ∈ K.fixingSubgroup, (ρ g).map (C.comp zM) * Z.map (gXM g) = Z := fun g hg => by
      have := h1 j g hg
      rw [hZ, map_smul', map_pow, map_natCast, Matrix.mul_smul] at this
      exact Matrix.ext fun a b => amaxPolynomial_p_pow_mul_cancel (congrFun (congrFun this a) b)
    have hZd : ∀ a b, (Z a b).natDegree ≤ h := fun a b => natDegree_le_iff_coeff_eq_zero.2 fun m hm => by
      have := congrArg (coeff · m) (congrFun (congrFun hZ a) b)
      simp only [Matrix.smul_apply, smul_eq_mul, coeff_p_pow_mul] at this
      rw [coeff_eq_zero_of_natDegree_lt ((hD j a b).trans_lt (by exact_mod_cast hm))] at this
      exact amax_p_pow_mul_cancel (by rw [← this, mul_zero])
    choose a ha using fun b => hg (fun i => Z i b) (fun i => hZd i b) fun g hg' =>
      funext fun i => congrFun (congrFun (hi g hg') i) b
    refine ⟨Matrix.of fun i b => zM (a b i), hZ.trans (congrArg _ ?_)⟩
    exact Matrix.ext fun i b => (congrFun (ha b) i).trans (by simp [Matrix.mulVec, dotProduct, Matrix.mul_apply])
  have derq : ∀ k j (q : Matrix (Fin d) (Fin n) (M0' p)), D j = (p : (M0' p)[X]) ^ k • (P * q.map C) →
      (D j).map (fun f => derivative f) = (p : (M0' p)[X]) ^ k • ((P.map fun f => derivative f) * q.map C) :=
    fun k j q hq => by rw [hq, map_derivative_p_pow_smul, der_C]
  choose F h3 h4 using h2
  have step : ∀ k (F' F'' : Finset I), F k ⊆ F' → F' ⊆ F'' → ∃ q : Matrix (Fin d) (Fin n) (M0' p)[X],
      (∀ a b, (q a b).natDegree ≤ h) ∧
      ∑ j ∈ F'', e j • D j = ∑ j ∈ F', e j • D j + (p : (M0' p)[X]) ^ k • (P * q) ∧
      ∑ j ∈ F'', e j • (D j).map (fun f => derivative f) = ∑ j ∈ F', e j • (D j).map (fun f => derivative f) +
        (p : (M0' p)[X]) ^ k • ((P.map fun f => derivative f) * q) := fun k F' F'' a b => by
    choose! q hq using fun j (hj : j ∉ F k) => key k j (h3 k j hj)
    refine ⟨∑ j ∈ F'' \ F', e j • (q j).map C, fun x y => ?_, ?_, ?_⟩
    · rw [Matrix.sum_apply]
      exact natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_mul_C_le (e j) (q j x y)).trans (he j)
    · rw [← Finset.sum_sdiff b, add_comm, Matrix.mul_sum, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hq j fun h => (Finset.mem_sdiff.1 hj).2 (a h), Matrix.mul_smul, smul_comm]
    · rw [← Finset.sum_sdiff b, add_comm, Matrix.mul_sum, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [derq k j _ (hq j fun h => (Finset.mem_sdiff.1 hj).2 (a h)), Matrix.mul_smul, smul_comm]
  let G : ℕ → Finset I := fun k => (Finset.range (k + 1)).biUnion F
  have hG : ∀ k, F k ⊆ G k := fun k => Finset.subset_biUnion_of_mem F (by simp)
  choose q hqd hq hq' using fun k => step k (G k) (G (k + 1)) (hG k)
    (Finset.biUnion_subset_biUnion_of_subset_left _ (by simp))
  choose q0 hq0 using fun j => key 0 j (fun _ _ => by simp)
  let Y : ℕ → Matrix (Fin d) (Fin n) (M0' p)[X] := fun k =>
    ∑ j ∈ G 0, e j • (q0 j).map C + ∑ i ∈ Finset.range k, (p : (M0' p)[X]) ^ i • q i
  have hY : ∀ k, P * Y k = ∑ j ∈ G k, e j • D j := fun k => by
    induction k with
    | zero => simp [Y, Matrix.mul_sum, hq0]
    | succ k ih => rw [hq, ← ih]; simp [Y, Finset.sum_range_succ, Matrix.mul_add, add_assoc]
  have hY' : ∀ k, (P.map fun f => derivative f) * Y k = ∑ j ∈ G k, e j • (D j).map (fun f => derivative f) :=
    fun k => by
    induction k with
    | zero => simp [Y, Matrix.mul_sum, fun j => derq 0 j _ (hq0 j)]
    | succ k ih => rw [hq', ← ih]; simp [Y, Finset.sum_range_succ, Matrix.mul_add, add_assoc]
  have hYd : ∀ k a b, (Y k a b).natDegree ≤ h := fun k a b => by
    simp only [Y, Matrix.add_apply, Matrix.sum_apply]
    exact natDegree_add_le_of_degree_le
      (natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_mul_C_le (e j) _).trans (he j))
      (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_p_pow_mul_le i _).trans (hqd i a b))
  obtain ⟨Q, -, hQ⟩ := poly_lim (p := p) h Y hYd fun k => by
    simpa [Y, Finset.sum_range_succ] using DvdMatrix.of_smul (c := (p : (M0' p)[X]) ^ k) (q k)
  refine ⟨d, P, Q, hP, poly_sep (p := p) fun k => ?_, fun k => ⟨G k, fun F' hF' => ?_⟩⟩
  · have := ((hQ k).mul_l P).sub (h4 k _ (hG k))
    rw [Matrix.mul_sub, hY] at this
    convert this using 1; abel
  · obtain ⟨q', -, -, e3⟩ := step k (G k) F' (hG k) hF'
    have := ((hQ k).mul_l (P.map fun f => derivative f)).sub
      (DvdMatrix.of_smul (c := (p : (M0' p)[X]) ^ k) ((P.map fun f => derivative f) * q'))
    rw [Matrix.mul_sub, hY'] at this
    rw [e3]; convert this using 1; abel
end
end SemistableCompatibility.PPowerCoefficientCancel
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin BreuilKisin.LimitsOfData Polynomial

set_option linter.unusedSectionVars false
namespace SemistableCompatibility.CanonicalPeriodMatrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem gSp_C' (g : Γ p) (b : B0 p) : galoisActionPolynomial ℤ_[p] g (C b) = C (gB ℤ_[p] g b) := by simp [galoisActionPolynomial]
theorem chi_unit (g : Γ p) : IsUnit (chi g) := by unfold chi; exact Units.isUnit _
theorem g_tau (g : Γ p) (c h : ℕ) : galoisActionPolynomial ℤ_[p] g (C ((p : B0 p) ^ c * tB p ℤ_[p] ^ h)) =
    C (W.zB p ℤ_[p] (chi g)) ^ h * C ((p : B0 p) ^ c * tB p ℤ_[p] ^ h) := by
  rw [gSp_C', map_mul, map_pow, map_pow, map_natCast, W.σ_t, ← map_pow, ← map_mul]; congr 1; ring
theorem tau_ne (c h : ℕ) : C ((p : B0 p) ^ c * tB p ℤ_[p] ^ h) ≠ 0 :=
  C_ne_zero.2 (mul_ne_zero (isUnit_p_bmaxPlusWithCoefficients.pow c).ne_zero (pow_ne_zero _ tBmax_ne_zero))
theorem map_aSp {m n : Type} (g : Γ p) (T : Matrix m n ℤ_[p]) :
    (T.map (coeffToPolynomialPeriods p ℤ_[p])).map (galoisActionPolynomial ℤ_[p] g) = T.map (coeffToPolynomialPeriods p ℤ_[p]) := by
  ext i j : 1
  simp only [Matrix.map_apply, coeffToPolynomialPeriods, RingHom.comp_apply, gSp_C']
  exact congrArg C (g_aB g _)

theorem exists_invariant_matrix_mul_eq_smul (hIv : T.PeriodInvariants₂ p) {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {N N' d c h : ℕ}
    {ρ : Γ p → GL (Fin N) ℤ_[p]} {ρ' : Γ p → GL (Fin N') ℤ_[p]} {P Q : Matrix (Fin N) (Fin N) (SemistablePeriodRing₂ p ℤ_[p])}
    {P' : Matrix (Fin N') (Fin d) (SemistablePeriodRing₂ p ℤ_[p])} (T : Matrix (Fin N) (Fin N') ℤ_[p])
    (hT : ∀ g ∈ K.fixingSubgroup, T * (ρ' g).val = (ρ g).val * T) (h1 : HasInvariantPeriodColumns K.fixingSubgroup ρ P)
    (h2 : P * Q = C ((p : B0 p) ^ c * tB p ℤ_[p] ^ h) • (1 : Matrix (Fin N) (Fin N) _))
    (h3 : HasInvariantPeriodColumns K.fixingSubgroup ρ' P') : ∃ a : Matrix (Fin N) (Fin d) (B0 p),
      (∀ i j, ∀ g ∈ K.fixingSubgroup, gB ℤ_[p] g (a i j) = a i j) ∧
      Q * T.map (coeffToPolynomialPeriods p ℤ_[p]) * P' = C ((p : B0 p) ^ c * tB p ℤ_[p] ^ h) • a.map C := by
  have nz := tau_ne (p := p) c h
  have h4 := mul_comm_of_smul (mem_nonZeroDivisors_of_ne_zero nz) h2
  have gQ : ∀ g ∈ K.fixingSubgroup, Q.map (galoisActionPolynomial ℤ_[p] g) =
      C (W.zB p _ (chi g)) ^ h • (Q * (ρ g).val.map (coeffToPolynomialPeriods p ℤ_[p])) := fun g hg => BreuilKisin.LimitsOfData.smul_cancel nz (by
    have e := congrArg (·.map (galoisActionPolynomial ℤ_[p] g)) h2
    simp only [Matrix.map_mul, map_smul', Matrix.map_one _ (map_zero _) (map_one _), g_tau] at e
    rw [← Matrix.one_mul (Q.map _), ← Matrix.smul_mul, ← h4]
    conv_lhs => rw [← h1 g hg]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, e, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    congr 1; ring)
  have gW : ∀ g ∈ K.fixingSubgroup, (Q * T.map (coeffToPolynomialPeriods p ℤ_[p]) * P').map (galoisActionPolynomial ℤ_[p] g) =
      C (W.zB p _ (chi g)) ^ h • (Q * T.map (coeffToPolynomialPeriods p ℤ_[p]) * P') := fun g hg => by
    rw [Matrix.map_mul, Matrix.map_mul, gQ g hg, map_aSp, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc Q,
      ← Matrix.map_mul, ← hT g hg, Matrix.map_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (P'.map _), h3 g hg]
  choose b hbK hb using fun i j => hIv.inv ℤ_[p] K h ((Q * T.map (coeffToPolynomialPeriods p ℤ_[p]) * P') i j) isFiniteFlatAlgebra_padicInt_self inferInstance
    fun g hg => congrFun (congrFun (gW g hg) i) j
  obtain ⟨u, hu⟩ := ((isUnit_p_bmaxPlusWithCoefficients (p := p) (A := ℤ_[p])).pow c).exists_right_inv
  refine ⟨Matrix.of fun i j => u * b i j, fun i j g hg => ?_, ?_⟩
  · have e1 := congrArg (gB ℤ_[p] g) hu
    rw [map_mul, map_pow, map_natCast, map_one] at e1
    have gu : gB ℤ_[p] g u = u := (isUnit_p_bmaxPlusWithCoefficients.pow c).mul_left_cancel (e1.trans hu.symm)
    have e2 := congrFun (congrFun (gW g hg) i) j
    rw [Matrix.map_apply, Matrix.smul_apply, hb, gSp_C', smul_eq_mul, ← map_pow, ← map_mul] at e2
    have e3 := C_injective e2
    rw [map_mul, map_pow, W.σ_t] at e3
    have nz' : (W.zB p ℤ_[p] (chi g) * tB p ℤ_[p]) ^ h ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero ((chi_unit g).map _).ne_zero tBmax_ne_zero)
    have e4 : gB ℤ_[p] g (b i j) = b i j := mul_left_cancel₀ nz' (by rw [mul_pow]; linear_combination e3)
    rw [Matrix.of_apply, map_mul, gu, e4]
  · ext i j : 1
    rw [hb, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul, ← map_mul]
    congr 1
    linear_combination (-tB p ℤ_[p] ^ h * b i j) * hu

theorem map_mul_invariant_map_C {H : Subgroup (Γ p)} {μ : SemistablePeriodRing₂ p ℤ_[p] →+ SemistablePeriodRing₂ p ℤ_[p]}
    (hμ : ∀ a b, (∀ g ∈ H, gB ℤ_[p] g a = a) → μ (C a * b) = C a * μ b) {l m n : Type} [Fintype m] :
    (∀ (a : Matrix l m (B0 p)) (X : Matrix m n (SemistablePeriodRing₂ p ℤ_[p])), (∀ i j, ∀ g ∈ H, gB ℤ_[p] g (a i j) = a i j) →
      (a.map C * X).map μ = a.map C * X.map μ) ∧ ∀ (a : Matrix m n (B0 p)) (X : Matrix l m (SemistablePeriodRing₂ p ℤ_[p])),
      (∀ i j, ∀ g ∈ H, gB ℤ_[p] g (a i j) = a i j) → (X * a.map C).map μ = X.map μ * a.map C := by
  refine ⟨fun a X h => ?_, fun a X h => ?_⟩ <;> ext i j : 1 <;>
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum] <;> refine Finset.sum_congr rfl fun k _ => ?_
  · exact hμ _ _ (h _ _)
  · rw [mul_comm, hμ _ _ (h _ _), mul_comm]

theorem canonP (hIv : T.PeriodInvariants₂ p) {K : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] {N N' c h : ℕ}
    {ρ : Γ p → GL (Fin N) ℤ_[p]} {ρ' : Γ p → GL (Fin N') ℤ_[p]} {P Q : Matrix (Fin N) (Fin N) (SemistablePeriodRing₂ p ℤ_[p])}
    {P' Q' : Matrix (Fin N') (Fin N') (SemistablePeriodRing₂ p ℤ_[p])} (T : Matrix (Fin N) (Fin N') ℤ_[p])
    (hT : ∀ g ∈ K.fixingSubgroup, T * (ρ' g).val = (ρ g).val * T) (h1 : HasInvariantPeriodColumns K.fixingSubgroup ρ P)
    (h2 : P * Q = C ((p : B0 p) ^ c * tB p ℤ_[p] ^ h) • (1 : Matrix (Fin N) (Fin N) _))
    (h3 : HasInvariantPeriodColumns K.fixingSubgroup ρ' P')
    (h4 : P' * Q' = C ((p : B0 p) ^ c * tB p ℤ_[p] ^ h) • (1 : Matrix (Fin N') (Fin N') _))
    {μ : SemistablePeriodRing₂ p ℤ_[p] →+ SemistablePeriodRing₂ p ℤ_[p]}
    (hμ : ∀ a b, (∀ g ∈ K.fixingSubgroup, gB ℤ_[p] g a = a) → μ (C a * b) = C a * μ b) :
    P * Q.map μ * T.map (coeffToPolynomialPeriods p ℤ_[p]) = T.map (coeffToPolynomialPeriods p ℤ_[p]) * (P' * Q'.map μ) := by
  have nz := tau_ne (p := p) c h
  obtain ⟨a, ha, e⟩ := exists_invariant_matrix_mul_eq_smul hIv T hT h1 h2 h3
  have e1 : P * a.map C = T.map (coeffToPolynomialPeriods p ℤ_[p]) * P' := BreuilKisin.LimitsOfData.smul_cancel nz (by
    rw [← Matrix.mul_smul, ← e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.one_mul])
  have e2 : a.map C * Q' = Q * T.map (coeffToPolynomialPeriods p ℤ_[p]) := BreuilKisin.LimitsOfData.smul_cancel nz (by
    rw [← Matrix.smul_mul, ← e, Matrix.mul_assoc, h4, Matrix.mul_smul, Matrix.mul_one])
  have hTa : T.map (coeffToPolynomialPeriods p ℤ_[p]) = (T.map (aB ℤ_[p])).map C := Matrix.ext fun _ _ => rfl
  rw [Matrix.mul_assoc, hTa, ← (map_mul_invariant_map_C hμ).2 (T.map (aB ℤ_[p])) _ (fun i j g _ => g_aB _ _), ← hTa, ← e2,
    (map_mul_invariant_map_C hμ).1 _ _ ha, ← Matrix.mul_assoc, e1, Matrix.mul_assoc]
end
end SemistableCompatibility.CanonicalPeriodMatrix
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z BreuilKisin BreuilKisin.LimitsOfData Polynomial SemistableCompatibility.PolynomialLimitFunctionals SemistableCompatibility.PPowerCoefficientCancel SemistableCompatibility.CanonicalPeriodMatrix

set_option linter.unusedSectionVars false
namespace SemistableCompatibility
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace MatrixDegreeSmallness

theorem natDegree_mul_map_C_le {R a b c : Type} [CommRing R] [Fintype b] {h : ℕ} (P : Matrix a b R[X])
    (hP : ∀ i j, (P i j).natDegree ≤ h) (q : Matrix b c R) : ∀ i j, ((P * q.map C) i j).natDegree ≤ h :=
  fun i j => natDegree_sum_le_of_forall_le _ _ fun l _ => (natDegree_mul_C_le _ _).trans (hP i l)
theorem degCl {R a b c : Type} [CommRing R] [Fintype b] {h : ℕ} (P : Matrix b c R[X])
    (hP : ∀ i j, (P i j).natDegree ≤ h) (q : Matrix a b R) : ∀ i j, ((q.map C * P) i j).natDegree ≤ h :=
  fun i j => natDegree_sum_le_of_forall_le _ _ fun l _ => (natDegree_C_mul_le _ _).trans (hP l j)
theorem map_derivative_map_C_mul {R a b c : Type} [CommRing R] [Fintype b] (M : Matrix a b R) (P : Matrix b c R[X]) :
    (M.map C * P).map (fun f => derivative f) = M.map C * P.map (fun f => derivative f) := by
  ext i j : 1; simp [Matrix.mul_apply, derivative_mul]
theorem map_derivative_mul_map_C {R a b c : Type} [CommRing R] [Fintype b] (P : Matrix a b R[X]) (M : Matrix b c R) :
    (P * M.map C).map (fun f => derivative f) = P.map (fun f => derivative f) * M.map C := der_C P M
theorem map_amaxPolynomialMap_padicInt {m n : Type} (X : Matrix m n ℤ_[p]) : ((X.map zM).map C).map (amaxPolynomialMap (p := p)) = X.map (coeffToPolynomialPeriods p ℤ_[p]) :=
  Matrix.ext fun _ _ => by simp only [Matrix.map_apply, coe_mapRingHom, map_C, periodMap_padicInt_eq]; rfl
theorem small_of_pow_dvd {k : ℕ} {f : (M0' p)[X]} (h : (p : (M0' p)[X]) ^ k ∣ f) : SmS k (amaxPolynomialMap f) := by
  obtain ⟨q, rfl⟩ := h
  intro m
  refine ⟨q.coeff m, ?_⟩
  rw [map_mul, map_pow, map_natCast, coeff_p_pow_mul]; simp [amaxPolynomialMap]
end MatrixDegreeSmallness
open MatrixDegreeSmallness

theorem baseLimitImplication_holds : T.BaseLimitImplication p := by
  intro _ hIv hU K _ h N n ρ U Nk ρk Uk G T adm t1 t2 g1 g2 g3
  classical
  have := isAdicComplete_MA_span_p (p := p) (A := ℤ_[p])
  obtain ⟨c, hc⟩ := hU K h inferInstance
  obtain ⟨c', I, e, μ, ν, m1, m2, m3, me, m4⟩ := exists_functionals_approx K h
  choose P Q p1 p2 p3 using fun k => hc _ _ (adm k)
  have p2' : ∀ k, P k * Q k = C ((p : B0 p) ^ c * tB p ℤ_[p] ^ h) • 1 := fun k => by
    rw [p2 k, map_mul, map_pow C (tB p ℤ_[p])]
  choose P₀ hP hPd using fun k i j => lift (p3 k i j).1 fun m => ((p3 k i j).2.2 m).1
  choose Q₀ hQ hQd using fun k i j => lift (p3 k i j).2.1 fun m => ((p3 k i j).2.2 m).2
  have eP : ∀ k, (Matrix.of (P₀ k)).map amaxPolynomialMap = P k := fun k => Matrix.ext fun i j => hP k i j
  have eQ : ∀ k, (Matrix.of (Q₀ k)).map amaxPolynomialMap = Q k := fun k => Matrix.ext fun i j => hQ k i j
  have eQ' : ∀ k j, (((Matrix.of (Q₀ k)).map (ν j)).map C).map amaxPolynomialMap = (Q k).map (μ j) := fun k j =>
    Matrix.ext fun a b => by simp only [Matrix.map_apply, Matrix.of_apply, ← hQ, m3]; simp [amaxPolynomialMap]
  obtain ⟨D, hD⟩ : ∃ D : ∀ k, I → Matrix (Fin (Nk k)) (Fin n) (M0' p)[X], ∀ k j,
      D k j = Matrix.of (P₀ k) * ((Matrix.of (Q₀ k)).map (ν j)).map C * ((Uk k).map zM).map C := ⟨_, fun _ _ => rfl⟩
  have eD : ∀ k j, (D k j).map amaxPolynomialMap = P k * (Q k).map (μ j) * (Uk k).map (coeffToPolynomialPeriods p ℤ_[p]) := fun k j => by
    rw [hD, Matrix.map_mul, Matrix.map_mul, eP, eQ', map_amaxPolynomialMap_padicInt]
  have hDd : ∀ k j a b, (D k j a b).natDegree ≤ h := fun k j a b => by
    rw [hD]; exact natDegree_mul_map_C_le _ (natDegree_mul_map_C_le _ (fun a b => hPd k a b) _) _ a b
  have d1 : ∀ k j, D k j = ((T k).map zM).map C * D (k + 1) j := fun k j => mapX_inj (by
    rw [eD, Matrix.map_mul, eD, map_amaxPolynomialMap_padicInt, ← t2 k, Matrix.map_mul, ← Matrix.mul_assoc,
      canonP hIv (T k) (t1 k) (p1 k) (p2' k) (p1 (k + 1)) (p2' (k + 1)) (m1 j), Matrix.mul_assoc,
      Matrix.mul_assoc])
  have d2 : ∀ k j, ∀ g ∈ K.fixingSubgroup, (ρk k g).val.map (C.comp zM) * (D k j).map (gXM g) = D k j :=
    fun k j g hg => mapX_inj (by
      have : ((Q k).map (μ j)).map (galoisActionPolynomial ℤ_[p] g) = (Q k).map (μ j) := Matrix.ext fun _ _ => m2 _ _ g hg
      rw [Matrix.map_mul, mapX_g, mapX_z, eD, Matrix.map_mul, Matrix.map_mul, map_aSp, this,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, p1 k g hg])
  have eGC : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℤ_[p]), M.map (C.comp zM) = (M.map zM).map C :=
    fun M => Matrix.ext fun _ _ => rfl
  choose L hLd hL using fun j => poly_lim (p := p) h (fun k => ((G k).map zM).map C * D k j)
    (fun k => degCl _ (hDd k j) _) fun k => by
      have := ((g1 k).map (C.comp zM)).mul_r (D (k + 1) j)
      rwa [Matrix.map_sub _ (map_sub _), Matrix.sub_mul, Matrix.map_mul, Matrix.mul_assoc, eGC, eGC, eGC, ← d1,
        ← eGC] at this
  let τ₀ : M0' p := (p : M0' p) ^ c * cM p ℤ_[p] (tC p) ^ h
  have hτ : ∀ k, Matrix.of (P₀ k) * Matrix.of (Q₀ k) = C τ₀ • (1 : Matrix _ _ _) := fun k => mapX_inj (by
    rw [Matrix.map_mul, eP, eQ, p2', map_smul', Matrix.map_one _ (map_zero _) (map_one _)]
    simp [τ₀, tB])
  have apx : ∀ k, ∃ F : Finset I, (∀ j ∉ F, DvdMatrix ((p : (M0' p)[X]) ^ k) (((Matrix.of (Q₀ k)).map (ν j)).map C)) ∧
      ∀ F' ⊇ F, DvdMatrix ((p : (M0' p)[X]) ^ k) ((p : (M0' p)[X]) ^ c' • Matrix.of (Q₀ k) -
        ∑ j ∈ F', e j • ((Matrix.of (Q₀ k)).map (ν j)).map C) := fun k => by
    choose F f1 f2 using fun z : Fin (Nk k) × Fin (Nk k) => m4 (Q₀ k z.1 z.2) (hQd k z.1 z.2) k
    have hF : ∀ z, F z ⊆ Finset.univ.biUnion F := fun z => Finset.subset_biUnion_of_mem F (Finset.mem_univ z)
    refine ⟨Finset.univ.biUnion F, fun j hj a b => ?_, fun F' hF' a b => ?_⟩
    · simpa using map_dvd C (f1 (a, b) j fun h => hj (hF _ h))
    · simpa [Matrix.sum_apply, mul_comm] using f2 (a, b) F' ((hF _).trans hF')
  obtain ⟨d, P', Q', q1, q2, q3⟩ := exists_finite_factorization_of_null_family K ρ e L (((p : (M0' p)[X]) ^ c' * C τ₀) • (U.map zM).map C) me
    (fun j a b => hLd j a b) (fun j g hg => poly_sep (p := p) fun k => by
      have := ((((hL j k).map (gXM g)).mul_l ((ρ g).map (C.comp zM))).add
        (((g2 k g hg).map (C.comp zM)).mul_r ((D k j).map (gXM g)))).sub (hL j k)
      have e : (((G k).map zM).map C).map (gXM g) = ((G k).map zM).map C := Matrix.ext fun _ _ => galoisAmaxPolynomial_C_padicInt _ _
      simp only [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
        e, eGC] at this
      simp only [← eGC, d2 k j g hg] at this
      convert this using 1; abel) fun k => by
    obtain ⟨F, f1, f2⟩ := apx k
    refine ⟨F, fun j hj => ?_, fun F' hF' => ?_⟩
    · have h0 := f1 j hj
      simpa [hD] using (hL j k).add ((((h0.mul_l (Matrix.of (P₀ k))).mul_r (((Uk k).map zM).map C)).mul_l
        (((G k).map zM).map C)))
    · have := (((((f2 F' hF').mul_l (Matrix.of (P₀ k))).mul_r (((Uk k).map zM).map C)).mul_l
        (((G k).map zM).map C)).add (((g3 k).map (C.comp zM)).smul ((p : (M0' p)[X]) ^ c' * C τ₀))).sub
        (DvdMatrix.sum fun j (_ : j ∈ F') => (hL j k).smul (e j))
      simp only [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, smul_sub, Finset.sum_sub_distrib, hD, eGC] at this
      rw [hτ, Matrix.smul_mul, Matrix.one_mul] at this
      simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at this ⊢
      convert this using 1; abel
  obtain ⟨u, hu⟩ := ((isUnit_p_bmaxPlusWithCoefficients (p := p) (A := ℤ_[p])).pow (c' + c)).exists_right_inv
  obtain ⟨uc, huc⟩ := ((isUnit_p_bmaxPlusWithCoefficients (p := p) (A := ℤ_[p])).pow c).exists_right_inv
  have hCu : (p : SemistablePeriodRing₂ p ℤ_[p]) ^ (c' + c) * C u = 1 := by simpa using congrArg C hu
  have hCuc : (p : SemistablePeriodRing₂ p ℤ_[p]) ^ (c' + c) * C uc = (p : SemistablePeriodRing₂ p ℤ_[p]) ^ c' := by
    simpa using congrArg C (show (p : B0 p) ^ (c' + c) * uc = p ^ c' by rw [pow_add, mul_assoc, huc, mul_one])
  refine ⟨d, P'.map amaxPolynomialMap, C u • Q'.map amaxPolynomialMap, c' + c, fun g hg => ?_, ?_, fun k Pk Qk hPk hPQ => ?_⟩
  · rw [← mapX_g, ← mapX_z, ← Matrix.map_mul, q1 g hg]
  · rw [Matrix.mul_smul, ← Matrix.map_mul, q2, map_smul', map_amaxPolynomialMap_padicInt, smul_smul]
    congr 1
    have e1 : amaxPolynomialMap ((p : (M0' p)[X]) ^ c' * C τ₀) = (p : SemistablePeriodRing₂ p ℤ_[p]) ^ (c' + c) * tSp p ℤ_[p] ^ h := by
      have e0 : mB p ℤ_[p] τ₀ = (p : B0 p) ^ c * tB p ℤ_[p] ^ h := by simp [τ₀, tB]
      rw [map_mul, map_pow, map_natCast, coe_mapRingHom, map_C, e0, C_mul, C_pow, C_pow, C_eq_natCast]; ring
    rw [e1, ← mul_assoc, mul_comm (C u), hCu, one_mul]
  · have huc' : P k * (C uc • Q k) = tSp p ℤ_[p] ^ h • (1 : Matrix _ _ _) := by
      rw [Matrix.mul_smul, p2', smul_smul, ← map_mul, ← mul_assoc, mul_comm uc, huc, one_mul, map_pow]
    have eθ := hIv.theta ℤ_[p] K.fixingSubgroup (Nk k) (Nk k) h (ρk k) Pk Qk (P k) (C uc • Q k) isFiniteFlatAlgebra_padicInt_self
      K.fixingSubgroup_isOpen hPk (p1 k) hPQ huc'
    have eΘ : (Pk.map fun f => derivative f) * Qk =
        C uc • ((Matrix.of (P₀ k)).map (fun f => derivative f) * Matrix.of (Q₀ k)).map amaxPolynomialMap := by
      rw [eθ, Matrix.mul_smul, Matrix.map_mul, mapX_der, eP, eQ]
    have pmX : ∀ (m : ℕ) (f : (M0' p)[X]), (p : SemistablePeriodRing₂ p ℤ_[p]) ^ m * amaxPolynomialMap f = amaxPolynomialMap ((p : (M0' p)[X]) ^ m * f) :=
      fun m f => by simp
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · rw [eΘ, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, hCuc, Matrix.map_apply, pmX]
      exact small_of_pow_dvd (by simp)
    · have E : (p : SemistablePeriodRing₂ p ℤ_[p]) ^ (c' + c) • (((P'.map amaxPolynomialMap).map fun f => derivative f) * (C u • Q'.map amaxPolynomialMap) -
          (G k).map (coeffToPolynomialPeriods p ℤ_[p]) * ((Pk.map fun f => derivative f) * Qk) * (Uk k).map (coeffToPolynomialPeriods p ℤ_[p])) =
          ((P'.map fun f => derivative f) * Q' - (p : (M0' p)[X]) ^ c' • (((G k).map zM).map C *
            ((Matrix.of (P₀ k)).map (fun f => derivative f) * Matrix.of (Q₀ k)) * ((Uk k).map zM).map C)).map amaxPolynomialMap := by
        rw [eΘ, ← mapX_der, Matrix.mul_smul, ← Matrix.map_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub,
          smul_smul, smul_smul, hCu, one_smul, hCuc, Matrix.map_sub _ (map_sub _), map_smul']
        simp only [Matrix.map_mul, map_amaxPolynomialMap_padicInt, map_pow, map_natCast]
      have e2 := congrFun (congrFun E i) j
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at e2
      rw [e2]
      refine small_of_pow_dvd ?_
      suffices key : DvdMatrix ((p : (M0' p)[X]) ^ k) ((P'.map fun f => derivative f) * Q' - (p : (M0' p)[X]) ^ c' •
          (((G k).map zM).map C * ((Matrix.of (P₀ k)).map (fun f => derivative f) * Matrix.of (Q₀ k)) *
            ((Uk k).map zM).map C)) from key i j
      have dsub : ∀ {a b : Type} (M M' : Matrix a b (M0' p)[X]),
          (M - M').map (fun f => derivative f) = M.map (fun f => derivative f) - M'.map (fun f => derivative f) :=
        fun M M' => Matrix.map_sub _ (fun a b => (derivative (R := M0' p)).map_sub a b) M M'
      have eD' : ∀ j, (D k j).map (fun f => derivative f) = (Matrix.of (P₀ k)).map (fun f => derivative f) *
          ((Matrix.of (Q₀ k)).map (ν j)).map C * ((Uk k).map zM).map C := fun j => by rw [hD, map_derivative_mul_map_C, map_derivative_mul_map_C]
      obtain ⟨F1, hF1⟩ := q3 k
      obtain ⟨F2, -, hF2⟩ := apx k
      have hA := hF1 (F1 ∪ F2) Finset.subset_union_left
      have hB : DvdMatrix ((p : (M0' p)[X]) ^ k) (∑ j ∈ F1 ∪ F2, e j • ((L j).map (fun f => derivative f) -
          ((G k).map zM).map C * (D k j).map fun f => derivative f)) := DvdMatrix.sum fun j _ => by
        have := p_pow_dvd_matrix_map_derivative (hL j k)
        rw [dsub, map_derivative_map_C_mul] at this
        exact this.smul (e j)
      have hC := (((hF2 (F1 ∪ F2) Finset.subset_union_right).mul_l
        ((Matrix.of (P₀ k)).map fun f => derivative f)).mul_r (((Uk k).map zM).map C)).mul_l (((G k).map zM).map C)
      have := (hA.add hB).sub hC
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        smul_sub, Finset.sum_sub_distrib, Matrix.mul_assoc, eD'] at this ⊢
      convert this using 1; abel
end
end SemistableCompatibility
end
section

namespace SemistableCompatibility
structure SemistablePeriodLaws (p : ℕ) [Fact p.Prime] : Prop where
  iv : T.PeriodInvariants₂ p
  sq : T.SqP p
  ops : T.PeriodFormalOperations p
  int : T.SemistableIntegralPeriods p
  law : T.SemistableRepLaws p
  wd : T.WeilDeligneLaws p

section
variable {p : ℕ} [Fact p.Prime]
theorem semistableUniformBound_of_periodLaws (X : SemistablePeriodLaws p) (hE : T.NilpotentExpLaws p) (hC : T.LogCocycleLaws p) : T.SemistableUniformBound p :=
  ubF hE hC X.iv (lamHolds p) RationalVectorModule.auxiliary_rational_vectors_statement
theorem semistableLimitOverPadicInt_of_periodLaws (X : SemistablePeriodLaws p) (hE : T.NilpotentExpLaws p) (hC : T.LogCocycleLaws p) : T.SemistableLimitOverPadicInt p :=
  baseLimitImplication_holds hC X.iv (semistableUniformBound_of_periodLaws X hE hC)
theorem semistable_limit_monodromy_bound_of_periodLaws (X : SemistablePeriodLaws p) (hE : T.NilpotentExpLaws p) (hC : T.LogCocycleLaws p) : T.SemistableLimitMonodromyBound p :=
  limJ X.iv X.ops (semistableLimitOverPadicInt_of_periodLaws X hE hC)
end

variable (X : ∀ (p : ℕ) [Fact p.Prime], SemistablePeriodLaws p ∧ T.NilpotentExpLaws p ∧ T.LogCocycleLaws p)
include X
theorem semistable_bounded_monodromy_closed : T.ClJ := semistable_bounded_monodromy_closed_of_laws fun p _ =>
  ⟨BreuilKisin.fn p, (X p).1.sq, (X p).1.int, (X p).1.ops, semistable_limit_monodromy_bound_of_periodLaws (X p).1 (X p).2.1 (X p).2.2, PhiModuleTheory.G.wdTw p, (X p).1.law⟩
theorem boxReg_B : T.BoxReg := boxReg_of fun p _ => (X p).1.wd
theorem semistableBoxLimit_holds : T.SemistableBoxLimit := semistableBox_closed_under_limits fun p _ =>
  ⟨(X p).1.iv, (X p).1.ops, (X p).1.int, semistable_limit_monodromy_bound_of_periodLaws (X p).1 (X p).2.1 (X p).2.2, semistableLimitOverPadicInt_of_periodLaws (X p).1 (X p).2.1 (X p).2.2,
    (X p).1.sq, (X p).1.law⟩
theorem algBox_B : SemistableCompatibility.CrystallineLimits.AlgBox := CrystallineLimits.algBox_of fun p _ =>
  ⟨(X p).1.iv, (X p).1.ops, (X p).1.int, semistable_limit_monodromy_bound_of_periodLaws (X p).1 (X p).2.1 (X p).2.2, semistableLimitOverPadicInt_of_periodLaws (X p).1 (X p).2.1 (X p).2.2,
    (X p).1.sq, (X p).1.law⟩
end SemistableCompatibility
end
