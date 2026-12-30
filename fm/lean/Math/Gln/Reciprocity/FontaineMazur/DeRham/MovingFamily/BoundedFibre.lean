import Gln.Reciprocity.FontaineMazur.DeRham.MovingFamily.JetRanks
import Gln.Reciprocity.FontaineMazur.DeRham.MovingFamily.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Pairing.CanonicalApproximants

noncomputable section

open Real Set Filter MetricLattice RealFiltration Discrete
open scoped NNReal

namespace FontaineMazurTheory.DeRham.Moving

open Cover Fibres Registers

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {G : Ground Λ} [Registers G] {K : Type} [Group K] (ρ : K →* LocalPerm)
  {x h : RealFiltration G.Sub} {b r w δ ε : ℝ}

theorem step_perm (g : LocalPerm) (x : RealFiltration G.Sub) (a : ℝ) : (g • x).step a = (G.perm g).sub (x.step a) := rfl

theorem perm_perm (g k : LocalPerm) (Y : G.Sub) : (G.perm g).sub ((G.perm k).sub Y) = (G.perm (g * k)).sub Y := (congrArg (·.sub Y) (Ground.Perms.perm_mul g k)).symm

theorem truncate_perm (g : LocalPerm) (x : RealFiltration G.Sub) (R : ℝ≥0) : (g • x).truncate R = g • x.truncate R := by
  ext a; simp only [step_perm, step_truncate]; split_ifs <;> simp

theorem isBounded_perm {R : ℝ} (hx : x.IsBounded R) (g : LocalPerm) : (g • x).IsBounded R :=
  IsDimensionScalingReading.isBounded_filt (G.perm g).sub hx

omit [Registers G] in
theorem norm_le_one (hx : x.IsBounded 1) : ‖x‖ ≤ 1 := norm_le_of_isBounded G.dim_eq hx zero_le_one

omit [Registers G] in
theorem norm_le_add_dist (x y : RealFiltration G.Sub) : ‖x‖ ≤ dist x y + ‖y‖ := dist_triangle x y 0

theorem step_marks (x : RealFiltration G.Sub) (κ : K) (a : ℝ) :
    (marks ρ x κ).step a = if a ≤ -2 then ⊤ else if a ≤ 0 then (G.perm (ρ κ)⁻¹).sub (x.step (a + 1)) else ⊥ := by
  simp only [marks, step_translate, step_truncate, step_perm, NNReal.coe_one, sub_neg_eq_add]
  exact if_congr (by constructor <;> intro <;> linarith) rfl (if_congr (by constructor <;> intro <;> linarith) rfl rfl)

theorem marks_mem (x : RealFiltration G.Sub) (κ : K) : marks ρ x κ ∈ Icc (const (-2)) (const 0) := by
  constructor <;> intro a <;> simp only [step_marks, step_const] <;> split_ifs <;> first | simp; done | linarith

variable [Fintype K] {bad : Finset ℕ} {law : ℕ → K → ℝ} {V : PlaceDepths P bad law}

theorem carries_marking (x : RealFiltration G.Sub) (v : ℝ) :
    Carries (Primes.between (exp v) (exp (v + 1))) (marking ρ x 1) v :=
  carries_between (l := -1) (r := 0) (fun u hu => funext fun _ => if_neg (by grind)) (by simp) (by simp)

theorem isBounded_markEta (hx : x.IsBounded 1) (hb : 0 < b) {X : ℝ} (hX : 0 < X) (spread : Spread ε (log X)) :
    (markEta V ρ x 1 b X).IsBounded (1 + ε) := by
  refine ((isBounded_barycentre (R := fun _ => 1) (apart_window V hb hX 1) fun v _ => isBounded_perm hx (ρ v.2)).smul _).mono ?_
  rw [sum_size_depth_mul V _ fun _ => 1, coe_toNNReal _ (by positivity), inv_mul_cancel_left₀ (by positivity)]
  refine (placeSum_le_mul V (fun _ _ => le_rfl) zero_le_one
    (spread.sum_le (v := 1 + log X) le_rfl (by simp) fun p hp => ?_)).trans (by simp)
  obtain ⟨prime, h₁, h₂⟩ := Traces.mem_window.1 hp
  exact ⟨prime, log_le_log hX h₁, by rw [log_le_iff_le_exp (by linarith), exp_add, exp_log hX]; exact h₂.le⟩

theorem exists_agree {C : ℕ} {γ M ν : ℝ} (fibres : HasFibres V G.toBundle C γ) (hx : x.IsBounded 1) (hb : 0 < b)
    (ht : HtLE x (b * M)) (three : 3 ≤ M) (hγ : γ ≤ M) (hν : 0 < ν) (hδ : 0 < δ) (depth : δ * (C * (γ + log M)) ≤ b * ν)
    (pos : 0 < ε) (one : ε ≤ 1) (small : M⁻¹ ≤ ε ^ 2) : ∃ h : RealFiltration G.Sub, h.IsBounded 1 ∧
      ∀ᶠ p : ℕ in atTop, p.Prime → Agree V ρ p 1 δ (100 * ε) h (markEta V ρ x 1 b (p * ν)) := by
  have lg : 1 ≤ log M := (le_log_iff_exp_le (by linarith)).2 (by linarith [exp_one_lt_three])
  have size : HasSize b M (marking ρ x 1) := by
    refine ⟨fun u hu => funext fun _ => if_neg (by grind), fun u κ => ?_, fun u κ => ?_, {-1, 0}, by norm_num; linarith,
      fun u v le h => funext fun _ => if_congr (by simp at h; grind) rfl rfl⟩ <;> unfold marking <;> split_ifs
    exacts [isBounded_perm (hx.mono (by linarith)) _, 
      ⟨(const_mono (by linarith : -M ≤ 0)).trans_eq const_zero, const_zero.ge.trans (const_mono (by linarith : 0 ≤ M))⟩, ht.filt (G.perm _),
      htLE_zero.mono ht.nonneg]
  obtain ⟨κ, h, exceptions, height, -, near⟩ := fibres.near hb hγ size
    (fun u κ => by unfold marking; split_ifs; exacts [((G.perm _).mean_filt x).trans ((G.perm _).mean_filt x).symm, rfl]) (log ν)
  replace height : HtLE (ρ κ • h) _ := height.filt (G.perm _)
  generalize b * M ^ C * (1 + exp (log ν)) = A at height
  have agree : ∀ᶠ p : ℕ in atTop, p.Prime → Agree V ρ p 1 δ (ε ^ 2) (ρ κ • h) (markEta V ρ x 1 b (p * ν)) := by
    rw [← Nat.cofinite_eq_atTop]
    filter_upwards [bad.eventually_cofinite_notMem, exceptions.eventually_cofinite_notMem] with p good ok prime
    have := near prime good ok le_rfl hδ.le (by rwa [exp_log hν])
    rw [mismatch_marking V ρ x hb hν prime hδ.le, pow_one] at this
    exact Agree.mono ⟨prime, good, hδ, this⟩ small
  generalize ρ κ • h = h at height agree
  have nat := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨p, prime, a, spread, large⟩ := ((Nat.frequently_atTop_iff_infinite.2 Nat.infinite_setOf_prime).and_eventually
    (agree.and (((tendsto_log_atTop.comp (nat.atTop_mul_const hν)).eventually (eventually_spread pos)).and
      (((tendsto_log_atTop.comp nat).const_mul_atTop (r := δ * ε ^ 2) (by positivity)).eventually_gt_atTop (Fintype.card K * A))))).exists
  replace a := a prime
  have mul_pos {p : ℕ} (hp : p.Prime) : 0 < p * ν := mul_pos (mod_cast hp.pos) hν
  have bounded := isBounded_markEta (V := V) ρ hx hb (mul_pos prime) spread
  generalize markEta V ρ x 1 b (p * ν) = y at a bounded
  obtain ⟨g, -, hg⟩ : ∃ g ∈ Finset.univ, A + defect (δ • V p g) h ((ρ (g ^ 1))⁻¹ • y) < FontaineMazurTheory.size (δ • V p g) * (2 * ε ^ 2) := by
    refine Finset.exists_lt_of_sum_lt ?_
    have := (Finset.sum_le_sum fun g _ => le_add_of_nonneg_right (defect_nonneg (a.nonneg g) _ h)).trans a.le
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_size_smul V prime a.good, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    simp only [Function.comp] at large; linarith
  replace bounded := isBounded_perm bounded (ρ (g ^ 1))⁻¹
  generalize (ρ (g ^ 1))⁻¹ • y = y at hg bounded
  have d : 0 < δ • V p g := (a.nonneg g).lt_of_ne fun e => by simp [← e, defect] at hg; linarith [height.nonneg]
  generalize δ • V p g = η at hg d
  have d₁ : dist h (approximant η y) ≤ 2 * ε := by
    have : ‖approximant η y‖ ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) (norm_approximant_le d y) 2
    refine le_of_sq_le_sq (le_of_mul_le_mul_left ?_ (size_pos d)) (by positivity)
    nlinarith [approximant_minimises d y height, size_pos d]
  replace bounded := isBounded_approximant d bounded
  generalize approximant η y = u at d₁ bounded
  have e : ((1 + ε)⁻¹.toNNReal : ℝ) = (1 + ε)⁻¹ := coe_toNNReal _ (by positivity)
  have one' : ((1 + ε)⁻¹.toNNReal • u).IsBounded 1 := (bounded.smul _).mono (by rw [e, inv_mul_cancel₀ (by positivity)])
  have d₂ : dist ((1 + ε)⁻¹.toNNReal • u) u ≤ ε := by
    rw [dist_smul_self, e]
    grw [norm_le_of_isBounded G.dim_eq bounded (by positivity)]
    rw [abs_of_nonpos (sub_nonpos.2 (inv_le_one_of_one_le₀ (by linarith)))]
    apply le_of_eq; field_simp; ring
  generalize (1 + ε)⁻¹.toNNReal • u = u' at one' d₂
  have d₃ := dist_triangle_right h u' u
  refine ⟨u', one', agree.mono fun p a prime => ?_⟩
  have n : ‖markEta V ρ x 1 b (p * ν)‖ ≤ 4 := by linarith [norm_markEta_le V ρ x hb (mul_pos prime) le_rfl, norm_le_one hx]
  refine ((a prime).perturb ?_ (by linarith [norm_le_one one']) n n).mono (by rw [dist_self]; nlinarith)
  linarith [norm_le_add_dist h u', norm_le_one one']

variable (V) in
theorem dist_eta_markEta_le (x : RealFiltration G.Sub) (hb : 0 < b) {v τ : ℝ} (spread : Spread r v) (one : r ≤ 1 / 2)
    (good : ∀ p ∈ bad, log p < v) (hτ : τ ∈ Icc 0 r) :
    dist (markEta V ρ (x.truncate 1) 1 b (exp v)) ((eta V b (onUnit (marks ρ x)) (v + τ) 1).translate 1) ≤ 25 * r := by
  classical
  obtain ⟨τ₀, τ₁⟩ := hτ
  have r₀ := spread.nonneg
  let s := Primes.between (exp v) (exp (v + 3 / 2))
  have mem {p} : p ∈ s ↔ _ := Primes.mem_between_exp
  have carries {z : Marking K G.toBundle} (h : ∀ u ∉ Icc (-(3 / 2) : ℝ) 0, z u = 0) : Carries s z v :=
    carries_between h (by simp) (by simp)
  let z : Marking K G.toBundle := fun u => onUnit (fun κ => (ρ κ)⁻¹ • x.truncate 1) (u + τ)
  have c₁ : Carries s z v := carries fun u hu => if_neg (by grind)
  have n κ : ‖(ρ κ)⁻¹ • x.truncate 1‖ ≤ 1 := norm_le_one (isBounded_perm (isBounded_truncate x 1) _)
  have n₁ u κ : ‖z u κ‖ ≤ 1 := by simp only [z, onUnit]; split_ifs; exacts [n κ, by simp]
  have h₁ := dist_eta_le_of_eq V (z := marking ρ (x.truncate 1) 1) (J := {-1, 0}) spread hb
    (carries fun u hu => funext fun _ => if_neg (by grind)) c₁ (fun p hp => (mem.1 hp).2.1)
    (fun u κ => by unfold marking; split_ifs; exacts [n κ, by simp]) n₁ r₀ (fun u hu => funext fun κ => by
      simp [lt_abs] at hu
      simp only [marking, z, onUnit]; split_ifs <;> first | rfl | exfalso; grind) 1
  have e := eta_marking V ρ (x.truncate 1) (w := 1) hb (exp_pos v) 1
  rw [log_exp, map_one, inv_one, one_smul] at e
  have h₂ : dist (eta V (b * exp τ) z v 1) (eta V b z v 1) ≤ 2 * (2 * r) * (2 * 1) := by
    refine (dist_eta_scale_le V hb c₁ (exp_pos τ) 1).trans ?_
    grw [placeSum_le_mul V (w := 2) (fun _ _ => n₁ ..) zero_le_one
      ((spread.sum_le (v := v + 3 / 2) le_rfl (by linarith) fun p => mem.1).trans (by linarith)),
      abs_exp_sub_one_le (by rw [abs_of_nonneg τ₀]; linarith), abs_of_nonneg τ₀, τ₁]
  rw [eta_add, eta_translate V (by positivity) c₁ (z' := fun u => onUnit (marks ρ x) (u + τ))
    (carries fun u hu => if_neg (by grind)) (c := fun u _ => if u + τ ∈ Ico (-1) 0 then -1 else 0) fun u κ => by
      simp only [z, onUnit]; split_ifs <;> simp [marks, truncate_perm, RealFiltration.translate_zero],
    placeSum_eq V c₁.prime (fun p hp h => by linarith [good p h, (mem.1 hp).2.1]), RealFiltration.translate_translate, ← e]
  simp only [mul_ite, mul_neg_one, mul_zero, ← Finset.sum_filter, Finset.sum_neg_distrib]
  have up := spread.sum_le (s := s.filter fun p => v - log p + τ ∈ Ico (-1) 0) (u := v + τ) (v := v + τ + 1) (by linarith)
    (by linarith) fun p hp => by rw [Finset.mem_filter, mem] at hp; grind
  have down := spread.le_sum (s := s.filter fun p => v - log p + τ ∈ Ico (-1) 0) (u := v + τ) (v := v + τ + 1) (by linarith)
    (by linarith) fun p hp _ _ => by rw [Finset.mem_filter, mem]; grind
  have h₃ (y : RealFiltration G.Sub) c (hc : |c| ≤ r) : dist y (y.translate c) ≤ r := by
    simpa [dist_translate, CompleteMetricLattice.mass] using hc
  grw [dist_triangle4 _ (eta V b z v 1) (eta V (b * exp τ) z v 1), h₁, h₃ _ _ (abs_le.2 ⟨by linarith, by linarith⟩), dist_comm, h₂]
  norm_num; linarith

variable (V) in
def IsFibre (b w r δ ε : ℝ) (x h : RealFiltration G.Sub) : Prop :=
  ∀ᶠ v in atTop, ∀ p : ℕ, p.Prime → log b + v - log p ∈ Ico w (w + r) →
    Agree V ρ p 1 δ ε h ((eta V b (onUnit (marks ρ x)) v 1).translate 1)

theorem isFibre_of_agree (hb : 0 < b) (bounded : h.IsBounded 1) (pos : 0 < r) (small : r ≤ 1 / 25)
    (agree : ∀ᶠ p : ℕ in atTop, p.Prime → Agree V ρ p 1 δ (100 * r) h (markEta V ρ (x.truncate 1) 1 b (p * (exp w / b)))) :
    IsFibre ρ V b w r δ (600 * r) x h := by
  have far : Tendsto (fun p : ℕ => log p + (w - log b)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (agree.and (far.eventually
    ((eventually_spread pos).and (bad.eventually_all.2 fun p _ => eventually_gt_atTop (log p)))))
  filter_upwards [eventually_ge_atTop (N + w + r - log b)] with v hv p prime ⟨h₁, h₂⟩
  have p₀ : (0 : ℝ) < p := mod_cast prime.pos
  obtain ⟨a, spread, good⟩ := hN p (by rify; linarith [log_le_self p₀.le])
  have d := dist_eta_markEta_le ρ V x hb (τ := v - (log p + (w - log b))) spread (by linarith) good ⟨by linarith, by linarith⟩
  rw [add_sub_cancel, exp_add, exp_sub, exp_log p₀, exp_log hb] at d
  have n := norm_markEta_le V ρ (x.truncate 1) (X := p * (exp w / b)) hb (by positivity) le_rfl
  have n' := norm_le_one (isBounded_truncate x 1)
  have five : ‖h‖ ≤ 5 := by linarith [norm_le_one bounded]
  refine ((a prime).perturb five five (by linarith) ?_).mono (by rw [dist_self]; linarith)
  rw [dist_comm] at d
  linarith [norm_le_add_dist ((eta V b (onUnit (marks ρ x)) v 1).translate 1)
    (markEta V ρ (x.truncate 1) 1 b (p * (exp w / b)))]

end FontaineMazurTheory.DeRham.Moving
