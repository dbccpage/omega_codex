import Gln.GaussianModel.AbcAndZeta.ModuloPrime.SpectralMeasure.Main
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.SpectralMeasure.JetCurve
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.ParabolicBundle.HarderNarasimhan.Frobenius
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.ParabolicBundle.HarderNarasimhan.Perturbation

open Function Set Discrete CatZeroCone EuclideanCone ParabolicBundle ModP MetricLattice
open DigitProfile FiltrationCone CenteredFamily JetFlag SpectralMeasure
open scoped NNReal RealInnerProductSpace Topology Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

namespace FibreDescentReading

abbrev MSet := {U : Set ℝ // MeasurableSet U}

def flat (U : MSet) (τ : ℝ≥0) : DigitProfile := onAllDigits ((Profile.const τ).indicator U.1 U.2)

open Classical in
theorem flat_apply (U : MSet) (τ : ℝ≥0) (j μ) : flat U τ j μ = if μ ∈ U.1 then τ else 0 := by
  simp [flat, Set.indicator_apply]

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {W : GaussianModel K} [W.IsModP p]
  (S : SpectralMeasure W p) {n : ℕ} {Δ : Type} [Fintype Δ] [AddCommGroup Δ]
  {U : MSet} {τ θ b : ℝ≥0} {y : CenteredFamily W.M.Filtration Δ}

def Reads (y : CenteredFamily W.M.Filtration Δ) (U : MSet) (τ : ℝ≥0) (f : Δ → ZMod (p ^ n)) : Prop :=
  LeAlong f (S.filtration n (flat U τ)) y

theorem step_flat (pos : 0 < θ) :
    (S.filtration n (flat U τ)).step θ = if θ ≤ τ then S.part n U else ⊥ := by
  rw [flat, S.step_filtration_onAllDigits _ pos, ← map_bot (S.part n), ← apply_ite]
  congr 1
  ext μ
  by_cases h : θ ≤ τ <;> by_cases m : μ ∈ U.1 <;> simp [Profile.superlevelSet, h, m, pos.ne']

theorem reads_iff [y.IsSelfAbsorbing] (pos : 0 < τ) (f : Δ →+ ZMod (p ^ n)) :
    Reads S y U τ f ↔ (S.part n U).restrict f ≤ y.step τ := by
  constructor
  · intro h
    simpa [step_flat S pos] using LeAlong.step h τ
  · refine fun h => leAlong_of_step fun θ hθ => ?_
    rw [step_flat S hθ]
    split_ifs with le
    · exact h.trans (step_le_step IsSelfAbsorbing.le_self le)
    · exact ((Indicator.gc_restrict_preimage _ f).l_bot).le.trans bot_le

theorem reads_cancel [hy : y.IsSelfAbsorbing] (pos : 0 < τ) (f : Δ →+ ZMod (p ^ n))
    (lt : τ + b < θ) (h : Reads S (y ∔ b • 1) U θ f) : Reads S y U τ f := by
  rw [reads_iff S pos]
  rw [reads_iff S (lt_of_le_of_lt zero_le lt)] at h
  obtain ⟨ϱ, le⟩ := hy.exists_le
  have h1 : y ≤ ϱ • (y.step τ).family ∔ τ • 1 := le_smul_step_coneAdd (LeAlong.coneAdd_right le _)
  have h2 := coneAdd_le_coneAdd h1 (smul_le_smul (one_le_one) b)
  refine h.trans (step_le_of_le_coneAdd (ϱ := ϱ) ?_ lt)
  rwa [coneAdd_smul_coneAdd_smul] at h2

theorem digitPart_mono {V V' : ℕ → MSet} (le : ∀ i < n, V i ≤ V' i) :
    S.digitPart n V ≤ S.digitPart n V' := by
  rw [S.le_digitPart_iff]
  intro i
  by_cases h : i < n
  · exact S.restrict_digitPart_le (le i h)
  · rw [Indicator.restrict_pow_eq_bot (not_lt.1 h)]
    exact bot_le

theorem digitPart_sup {V V' : ℕ → MSet} (h : Antitone V) (h' : Antitone V') :
    S.digitPart n (V ⊔ V') = S.digitPart n V ⊔ S.digitPart n V' := by
  have le : S.digitPart n V ⊔ S.digitPart n V' ≤ S.digitPart n (V ⊔ V') :=
    sup_le (digitPart_mono S fun _ _ => le_sup_left) (digitPart_mono S fun _ _ => le_sup_right)
  refine (le.eq_of_not_lt fun lt => (ValuedLattice.val_strictMono lt).ne ?_).symm
  have m := ValuedLattice.val_sup_add_val_inf (S.digitPart n V) (S.digitPart n V')
  rw [← S.digitPart_inf, S.val_digitPart n h, S.val_digitPart n h', S.val_digitPart n (h.inf h')] at m
  rw [S.val_digitPart n (h.sup h')]
  have e (i) : S.measure.real ((V ⊔ V') i).1 + S.measure.real ((V ⊓ V') i).1 =
      S.measure.real (V i).1 + S.measure.real (V' i).1 :=
    MeasureTheory.measureReal_union_add_inter (V' i).2
  have := Finset.sum_congr (s₁ := Finset.range n) rfl fun i _ => e i
  simp only [Finset.sum_add_distrib] at this
  linarith

def ReadsOn (y : CenteredFamily W.M.Filtration Δ) [y.IsSelfAbsorbing] (θ : ℝ≥0) (f : Δ →+ ZMod (p ^ n))
    (E : Set ℝ) : Prop := ∃ U : MSet, E ⊆ U.1 ∧ (S.part n U).restrict f ≤ y.step θ

section
variable {S} [y.IsSelfAbsorbing] {f : Δ →+ ZMod (p ^ n)} {E E' : Set ℝ}

theorem ReadsOn.empty : ReadsOn S y θ f ∅ :=
  ⟨⊥, empty_subset _, (Indicator.gc_restrict_preimage _ f).l_le (by simp)⟩

theorem ReadsOn.mono (h : ReadsOn S y θ f E) (le : E' ⊆ E) : ReadsOn S y θ f E' :=
  h.imp fun _ h => ⟨le.trans h.1, h.2⟩

theorem ReadsOn.union : ReadsOn S y θ f E → ReadsOn S y θ f E' → ReadsOn S y θ f (E ∪ E')
  | ⟨U, s, h⟩, ⟨U', s', h'⟩ =>
    ⟨U ⊔ U', union_subset_union s s', by rw [map_sup, Indicator.restrict_sup]; exact sup_le h h'⟩

end

theorem leAlong_of_readsOn [y.IsSelfAbsorbing] (α : DigitProfile) (f : Δ →+ ZMod (p ^ n))
    (reads : ∀ θ > 0, ∀ j < n,
      ReadsOn S y θ ((nsmulAddMonoidHom (p ^ (n - 1 - j))).comp f) {μ | θ ≤ α j μ}) :
    LeAlong f (S.filtration n α) y := by
  classical
  refine leAlong_of_step fun θ pos => ?_
  rw [S.step_filtration n α pos]
  choose U cover reads using fun j : Fin n => reads θ pos j j.2
  let rect (j : Fin n) (i : ℕ) : MSet := if i ≤ j then U j else ⊥
  have key : Antitone (Finset.univ.sup rect) ∧
      (S.digitPart n (Finset.univ.sup rect)).restrict f ≤ y.step θ := by
    refine Finset.sup_induction
      (p := fun V : ℕ → MSet => Antitone V ∧ (S.digitPart n V).restrict f ≤ y.step θ) ?_ ?_ ?_
    · refine ⟨antitone_const, (Indicator.gc_restrict_preimage _ f).l_le ?_⟩
      exact (S.digitPart_le_part (V := ⊥) le_rfl).trans (by simp)
    · rintro V ⟨a, l⟩ V' ⟨a', l'⟩
      exact ⟨a.sup a', by rw [digitPart_sup S a a', Indicator.restrict_sup]; exact sup_le l l'⟩
    · intro j _
      constructor
      · intro i i' h
        by_cases c : i' ≤ j
        · simp [rect, c, h.trans c]
        · simp [rect, c]
      have r := reads j
      rw [← Indicator.restrict_restrict, S.restrict_part_pow (k := j + 1) (by omega)] at r
      refine (Indicator.restrict_mono (le_inf ?_ ?_)).trans r
      · exact S.digitPart_le_part (by simp [rect])
      · rw [Indicator.le_torsion_iff, ← le_bot_iff, ← map_bot (S.part n)]
        exact S.restrict_digitPart_le (by simp [rect])
  refine (Indicator.restrict_mono (digitPart_mono S ?_)).trans key.2
  intro i hi μ (m : θ ≤ α i μ)
  have : rect ⟨i, hi⟩ ≤ Finset.univ.sup rect := Finset.le_sup (Finset.mem_univ _)
  exact this i (by simpa [rect] using cover ⟨i, hi⟩ m)

variable {ι : Type} [Fintype ι]

def hnS {Γ : Type} [Fintype Γ] [Nonempty Γ] (ν : ι ↪ OnePoint K)
    (x : ι → CenteredFamily W.M.Filtration Γ) (t : K) : CenteredFamily W.M.Filtration Γ :=
  S.scale⁻¹ • harderNarasimhanFibre ν (fun v => S.scale • x v) t

instance (ν : ι ↪ OnePoint K) (x : ι → CenteredFamily W.M.Filtration Δ)
    [∀ v, (x v).IsSelfAbsorbing] (t : K) : (hnS S ν x t).IsSelfAbsorbing := by
  unfold hnS; infer_instance

theorem hnS_mono {Γ Θ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Θ] [Nonempty Θ]
    (ν : ι ↪ OnePoint K) (t : K) {x : ι → CenteredFamily W.M.Filtration Γ}
    {z : ι → CenteredFamily W.M.Filtration Θ} {f : Θ → Γ} (le : ∀ v, LeAlong f (x v) (z v)) :
    LeAlong f (hnS S ν x t) (hnS S ν z t) :=
  (LeAlong.harderNarasimhanFibre ν _ fun v => (le v).smul _).smul _

theorem hnS_shift (ν : ι ↪ OnePoint K) (t : K) (x : ι → CenteredFamily W.M.Filtration Δ)
    (b : ι → ℝ≥0) : hnS S ν (fun v => x v ∔ b v • 1) t = hnS S ν x t ∔ (∑ v, b v) • 1 := by
  simp only [hnS, smul_coneAdd, smul_smul]
  rw [harderNarasimhanFibre_coneAdd_smul_of_inner_le, smul_coneAdd, smul_smul, ← Finset.mul_sum,
    inv_mul_cancel_left₀ (NeZero.ne _)]
  rw [EuclideanCone.inner_comm, inner_one_harderNarasimhanFibre]
  exact (Finset.sum_congr rfl fun _ _ => EuclideanCone.inner_comm ..).le

theorem hnS_frobenius (ν : ι ↪ OnePoint K) (fixed : ∀ v, (ν v).map (· ^ p) = ν v)
    (x : ι → CenteredFamily W.M.Filtration Δ) :
    hnS S ν (fun v => (p : ℝ≥0)⁻¹ • x v) 0 = (p : ℝ≥0)⁻¹ • hnS S ν x 0 := by
  have ne : (p : ℝ≥0) ≠ 0 := NeZero.ne _
  have h := harderNarasimhanFibre_pullback (ν := ν) (fun v => S.scale • (p : ℝ≥0)⁻¹ • x v)
    ((0 : K) : OnePoint K) (RationalMap.hasFibres_pow_char (p := p) (f := 1) (ν' := ν)
      (by simpa using fixed))
  have z : (RationalMap.pow K (p ^ 1)) ((0 : K) : OnePoint K) = (0 : K) := by
    simp [RationalMap.pow, NeZero.ne p]
  rw [z] at h
  simp only [pow_one, RationalMap.pow_degree, id, smul_comm (p : ℝ≥0) S.scale,
    smul_inv_smul₀ ne] at h
  simp only [hnS]
  rw [h, smul_comm _ (p : ℝ≥0), inv_smul_smul₀ ne]

theorem interpolation [NeZero n] {σ : Type} [Fintype σ] [DecidableEq σ] (P : PolynomialCoords σ)
    {α ω : σ → DigitProfile} (il : ∀ i, Interlaced (α (P.lower i)) (α (P.upper i)))
    (gα : P.HasSmallGaps α) (gω : P.HasSmallGaps ω) (rα : ∀ x, S.IsInRange n (α x))
    (rω : ∀ x, S.IsInRange n (ω x))
    (deg : P.orbitDegreeBound α = profileInner α ω - profileInner α (ω ∘ P.rev))
    (ν : Option ι ↪ OnePoint K) (s : Option ι → OnePoint (ZMod (p ^ n))) (inf : s none = .infty)
    (nodes : ∀ v, ν v = pointModP K (s v)) :
    hnS S ν (fun v => P.familyAt S (v.elim ω fun _ => α) (s v)) 0 =
      S.piFiltration n (ω ∘ P.rev) ∔ (Fintype.card ι : ℝ≥0) • S.piFiltration n α := by
  have hs : (0 : ℝ) < S.scale := NNReal.coe_pos.2 (NeZero.pos _)
  have low := P.le_inner_familyAt_harderNarasimhanFibre (S := S) il rα nodes
    (C := fun v => v.elim ω fun _ => α) (b := fun v => profileInner α (v.elim ω fun _ => α))
    (by rintro (_ | v); exacts [gω.hasLocalParabolicDegreeGE, gα.hasLocalParabolicDegreeGE])
    (by rintro (_ | v); exacts [rω, rα]) (.some 0)
  have sm (C : σ → DigitProfile) (t : OnePoint (ZMod (p ^ n))) :
      P.familyAt S (S.scale • C) t = S.scale • P.familyAt S C t := by
    simp [PolynomialCoords.familyAt, piFiltration_smul]
  have z : pointModP K (.some (0 : ZMod (p ^ n))) = (0 : K) := by simp [pointModP]
  simp only [sm] at low
  rw [P.familyAt_zero, z, deg, Fintype.sum_option] at low
  have near := dist_harderNarasimhanFibre_elim_le (fun v : ι => S.scale • P.familyAt S α (s (some v)))
    ((0 : K) : OnePoint K) ν (S.scale • S.piFiltration n (ω ∘ P.rev))
  have e : (fun v : Option ι => v.elim (S.scale • S.piFiltration n (ω ∘ P.rev))
      fun v => S.scale • P.familyAt S α (s (some v))) =
      fun v => S.scale • P.familyAt S (v.elim ω fun _ => α) (s v) := by
    funext v
    cases v
    · simp only [Option.elim_none, inf, P.familyAt_infty]
    · rfl
  rw [e] at near
  rw [hnS, inv_smul_eq_iff₀ (NeZero.ne _), smul_coneAdd]
  set Y := harderNarasimhanFibre ν (fun v => S.scale • P.familyAt S (v.elim ω fun _ => α) (s v))
    ((0 : K) : OnePoint K)
  refine eq_coneAdd_of_dist_le (near.trans ?_) ?_
  · simp [EuclideanCone.norm_smul, PolynomialCoords.familyAt, mul_left_comm]
  · rw [← EuclideanCone.inner_self]
    simp only [EuclideanCone.inner_smul_left, EuclideanCone.inner_smul_right,
      inner_piFiltration_eq rα, NNReal.coe_natCast]
    simp only [Option.elim_none, Option.elim_some, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at low
    have := mul_le_mul_of_nonneg_left low (mul_nonneg hs.le (Nat.cast_nonneg (Fintype.card ι)))
    linarith

theorem one_reads (f : Δ → ZMod (p ^ n)) {a : DigitProfile} (le : a ≤ b • 1) :
    LeAlong f (S.filtration n a) (b • 1) := by
  refine leAlong_smul_one ?_ f
  have := S.filtration_mono (n := n) fun i _ => le i
  rwa [S.filtration_smul, S.filtration_one] at this

open Classical in
theorem lemma7 [NeZero n] (ν : ι ↪ OnePoint K) (s : ι → ZMod (p ^ n))
    (nodes : ∀ v, ν v = pointModP K (.some (s v)))
    (x : ι → CenteredFamily W.M.Filtration Δ) [∀ v, (x v).IsSelfAbsorbing]
    {μ₁ μ₂ : ℝ≥0} (pos : 0 < μ₁) (hU : U.1 ⊆ Icc (μ₁ : ℝ) μ₂)
    (range : U.1 ⊆ Ioc (1 / S.scale : ℝ) (p / S.scale)) {D : ℕ}
    (f : Δ →+ (Unit × Fin (D + 1) → ZMod (p ^ n)))
    (reads : ∀ v (i : Fin (D + 1)),
      Reads S (x v) U (τ - (i : ℕ) * μ₁ / p) fun d => jet (.some (s v)) (f d) ((), i))
    (hθ : 0 < θ) (lt : θ + D * μ₂ / p + Fintype.card ι * (n * μ₁ / p) < Fintype.card ι * τ) :
    Reads S (hnS S ν x 0) U θ fun d => f d ((), 0) := by
  have hp : (0 : ℝ≥0) < p := NeZero.pos _
  obtain ⟨R, hR, big⟩ : ∃ R : ℕ, D + n ≤ R ∧ τ ≤ R * μ₁ / p := by
    obtain ⟨R, h⟩ := exists_nat_ge (τ * p / μ₁)
    refine ⟨R + (D + n), by omega, ?_⟩
    rw [le_div_iff₀ hp, ← div_le_iff₀ pos]
    exact h.trans (by simp)
  obtain ⟨b, hb⟩ := exists_add_of_le big
  let P := stdPolynomialCoords Unit D
  obtain ⟨α, hα⟩ : ∃ α : Unit × Fin (D + 1) → DigitProfile, ∀ q j μ,
      α q j μ = if j < n ∧ μ ∈ U.1 then ((R - q.2 - j : ℕ) : ℝ≥0) * μ₁ else 0 := by
    refine ⟨fun q => ⟨fun j => flat U (if j < n then ((R - q.2 - j : ℕ) : ℝ≥0) * μ₁ else 0) 0,
      fun j j' le μ => ?_⟩, fun q j μ => ?_⟩
    · simp only [flat_apply]
      split_ifs <;> first | omega | exact zero_le | gcongr
    · refine (flat_apply U _ 0 μ).trans ?_
      split_ifs <;> tauto
  let o := onLowDigits n ((Profile.ramp μ₂).indicator U.1 U.2)
  have ho (j μ) : (o j μ : ℝ) = if j < n ∧ μ ∈ U.1 then μ else 0 := by
    by_cases h : j < n <;> by_cases m : μ ∈ U.1 <;> simp [o, h, m, Profile.ramp]
    rw [max_eq_left (μ₁.2.trans (hU m).1), min_eq_left (hU m).2]
  let ω (q : Unit × Fin (D + 1)) := (P.order (P.rev q) : ℝ≥0) • o
  have hω (q j μ) : (ω q j μ : ℝ) = P.order (P.rev q) * o j μ := by simp [ω]
  let ν' : Option ι ↪ OnePoint K := ν.optionElim .infty (by simp [nodes, pointModP])
  let s' (v : Option ι) : OnePoint (ZMod (p ^ n)) := v.elim .infty fun v => .some (s v)
  have nodes' (v) : ν' v = pointModP K (s' v) := by cases v; exacts [rfl, nodes _]
  have supp {q j μ} (ne : α q j μ ≠ 0) : j < n ∧ μ ∈ U.1 := by
    by_contra c; exact ne (by rw [hα, if_neg c])
  have fibre := interpolation S P (α := α) (ω := ω)
    (fun i => ⟨le_def.2 fun j μ => by
        simp only [hα, P, stdPolynomialCoords_lower, stdPolynomialCoords_upper, Fin.val_succ,
          Fin.val_castSucc]
        split_ifs
        exacts [mul_le_mul_left (Nat.cast_le.2 (by omega)) _, le_rfl],
      le_def.2 fun j μ => by
        simp only [drop_apply, hα, P, stdPolynomialCoords_lower, stdPolynomialCoords_upper,
          Fin.val_succ, Fin.val_castSucc]
        split_ifs with h h'
        exacts [mul_le_mul_left (Nat.cast_le.2 (by omega)) _, (h' ⟨by omega, h.2⟩).elim, zero_le,
          le_rfl]⟩)
    (fun i j μ hμ => by
      simp only [hα, P, stdPolynomialCoords_lower, stdPolynomialCoords_upper, Fin.val_succ,
        Fin.val_castSucc]
      split_ifs with h
      · have i_lt : (i.2 : ℕ) < D := i.2.2
        rw [show R - i.2 - j = R - (i.2 + 1) - j + 1 by omega]
        simp only [NNReal.coe_mul, NNReal.coe_natCast]
        rw [Nat.cast_succ]
        linarith [(hU h.2).1]
      · simpa using hμ.le)
    (fun i j μ hμ => by
      rw [hω, hω, P.order_rev_lower, ho, Nat.cast_succ]
      split_ifs <;> linarith)
    (fun q j μ ne => ⟨(supp ne).1, range (supp ne).2⟩)
    (fun q j μ ne => by
      have h : j < n ∧ μ ∈ U.1 := by
        by_contra c; exact ne (NNReal.coe_eq_zero.1 (by rw [hω, ho, if_neg c, mul_zero]))
      exact ⟨h.1, range h.2⟩)
    (by
      have e (q) : logInner (α q) o = lebesgueWeight (α q) :=
        logInner_eq_lebesgueWeight fun j μ ne => by rw [ho, if_pos (supp ne)]
      simp only [PolynomialCoords.orbitDegreeBound, profileInner, ω, comp_apply, P.rev_rev,
        logInner_smul_right, e, NNReal.coe_natCast, sub_mul, Finset.sum_sub_distrib])
    ν' s' rfl nodes'
  have frob := hnS_frobenius S ν' (fun v => by
      rw [nodes']
      cases v
      · rfl
      · exact congrArg OnePoint.some (map_natCast (frobenius K p) _))
    (fun v => P.familyAt S (v.elim ω fun _ => α) (s' v))
  have key (C : Unit × Fin (D + 1) → DigitProfile) (t) (z : CenteredFamily W.M.Filtration Δ)
      (h : ∀ q, LeAlong (fun d => P.chart t (f d) q) (S.filtration n ((p : ℝ≥0)⁻¹ • C q)) z) :
      LeAlong f ((p : ℝ≥0)⁻¹ • P.familyAt S C t) z := by
    rw [PolynomialCoords.familyAt, ← comap_smul, ← piFiltration_smul]
    exact LeAlong.comap_left (f := fun d => P.chart t (f d)) (LeAlong.pi_left h) _ _ rfl
  have mono := hnS_mono S ν' 0 (f := f)
    (x := fun v => (p : ℝ≥0)⁻¹ • P.familyAt S (v.elim ω fun _ => α) (s' v))
    (z := fun v => v.elim 0 x ∔ (v.elim (D * μ₂ / p) fun _ => b) • 1) (by
      rintro (_ | v) <;> refine key _ _ _ fun q => ?_
      · refine (one_reads S _ (le_def.2 fun j μ => ?_)).coneAdd_left _
        have h1 : P.order (P.rev q) ≤ D := by simp [P]
        have h2 : o j μ ≤ μ₂ := by
          rw [← NNReal.coe_le_coe, ho]; split_ifs with h; exacts [(hU h.2).2, μ₂.2]
        show (p : ℝ≥0)⁻¹ * (P.order (P.rev q) * o j μ) ≤ D * μ₂ / p * 1
        rw [mul_one, inv_mul_eq_div]
        gcongr
      · have h := LeAlong.leAlong_coneAdd (reads v q.2) (one_reads S _ (le_refl (b • 1)))
        rw [← S.filtration_add] at h
        refine LeAlong.of_le_left (S.filtration_mono fun j hj μ => ?_) h
        show (p : ℝ≥0)⁻¹ * α q j μ ≤ flat U _ j μ + b * 1
        rw [hα, flat_apply]
        by_cases m : μ ∈ U.1
        · simp only [m, hj, and_self, ite_true, mul_one]
          refine le_of_add_le_add_right (a := (q.2 : ℕ) * μ₁ / p) ?_
          calc _ = ((R - q.2 - j + q.2 : ℕ) : ℝ≥0) * μ₁ / p := by rw [Nat.cast_add]; ring
            _ ≤ R * μ₁ / p := by gcongr; omega
            _ ≤ _ := by rw [hb, add_right_comm]; gcongr; exact le_tsub_add
        · simp [m])
  have drop : hnS S ν' (fun v => v.elim 0 x) 0 = hnS S ν x 0 := by
    simp only [hnS, harderNarasimhanFibre]
    rw [← harderNarasimhanFiltration₂_comp_of_eq_zero ν' _ Embedding.some (by rintro (_ | v) <;> simp)]
    rfl
  rw [frob, fibre, hnS_shift, drop, smul_coneAdd, smul_smul, ← piFiltration_smul,
    ← piFiltration_smul] at mono
  let ev := Pi.evalAddMonoidHom (fun _ : Unit × Fin (D + 1) => ZMod (p ^ n)) ((), 0)
  refine reads_cancel S (θ := (p : ℝ≥0)⁻¹ * Fintype.card ι * (((R - n : ℕ) : ℝ≥0) * μ₁)) hθ
    (ev.comp f) ?_ (LeAlong.trans (g := ev) (LeAlong.coneAdd_left ?_ _) mono)
  · rw [← NNReal.coe_lt_coe] at lt ⊢
    replace hb := congrArg NNReal.toReal hb
    simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_div,
      NNReal.coe_inv, NNReal.coe_natCast] at lt hb ⊢
    rw [Nat.cast_sub (by omega)]
    linear_combination lt - (Fintype.card ι : ℝ) * hb
  · refine LeAlong.pi_right (s := ((), 0)) (f := id) (S.filtration_mono fun j hj μ => ?_)
    show flat U _ j μ ≤ (p : ℝ≥0)⁻¹ * Fintype.card ι * α ((), 0) j μ
    rw [hα, flat_apply]
    by_cases m : μ ∈ U.1
    · simp only [m, hj, and_self, ite_true, Fin.val_zero, Nat.sub_zero]
      gcongr
    · simp [m]

end FibreDescentReading

end FontaineMazurTheory.Heights
