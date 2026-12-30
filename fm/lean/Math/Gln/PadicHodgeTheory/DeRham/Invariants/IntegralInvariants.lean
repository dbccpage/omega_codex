import Gln.PadicHodgeTheory.DeRham.Invariants.InvariantWittVectors

noncomputable section

namespace DeRhamLocal.IntegralAux

open WittVector HilbertAux

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

def FinLevel (a : Ainf p) : Prop := ∃ T : Finset (Flat p), (∀ x ∈ T, IsIntegral (cycTilt p) x) ∧
  ∀ g : PadicAbsoluteGaloisGroup₃ p, (∀ x ∈ T, g • x = x) → WittVector.map (flatMap g) a = a

theorem near_finLevel {η : ℝ} (pos : 0 < η) (n : ℕ) :
    ∀ a : Ainf p, ∃ a', FinLevel a' ∧ ‖ainfToRobbaInterval p a - ainfToRobbaInterval p a'‖ ≤ max η (𝐪 ^ n) := by
  classical
  induction n with
  | zero =>
    intro a
    exact ⟨0, ⟨∅, by simp, fun g _ => map_zero _⟩, by
      rw [map_zero, sub_zero, pow_zero]; exact (norm_toInterval_le_one a).trans (le_max_right _ _)⟩
  | succ n ih =>
    intro a
    obtain ⟨δ, hδ, near⟩ := teich_near (p := p) pos
    obtain ⟨y, hy, hay⟩ := exists_isIntegral_near (a.coeff 0) hδ
    obtain ⟨b, hb, -⟩ := exists_eq_teichmuller_add a
    obtain ⟨s, ⟨T, hT, fix⟩, le⟩ := ih b
    refine ⟨teichmuller p y + p * s, ⟨insert y T, ?_, fun g hg => ?_⟩, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      exacts [hy, hT x hx]
    · rw [map_add, map_mul, map_natCast, fix g fun x hx => hg x (Finset.mem_insert_of_mem hx), map_teichmuller,
        ← smul_flat_def, hg y (Finset.mem_insert_self _ _)]
    · have e : ainfToRobbaInterval p a - ainfToRobbaInterval p (teichmuller p y + p * s) =
          (ainfToRobbaInterval p (teichmuller p (a.coeff 0)) - ainfToRobbaInterval p (teichmuller p y)) + p * (ainfToRobbaInterval p b - ainfToRobbaInterval p s) := by
        have := congrArg (ainfToRobbaInterval p) hb
        rw [map_add, map_mul, map_natCast] at this
        rw [map_add, map_mul, map_natCast]
        linear_combination this
      rw [e]
      exact step_le pos n (near _ _ hay) le

theorem exists_near {b : ExtendedRobbaInterval p} (h : b ∈ AI₀ p) {η : ℝ} (pos : 0 < η) :
    ∃ V ∈ Lam₀ p, ∃ a, FinLevel a ∧ ‖b - V * ainfToRobbaInterval p a‖ ≤ η := by
  obtain ⟨b', ⟨u, ne, a, e⟩, lt⟩ := Metric.mem_closure_iff.1 (mem_closure_frac h) η pos
  rw [dist_eq_norm] at lt
  obtain ⟨m, z, hz⟩ := exists_dvd_pow ne
  obtain ⟨c, hc, inv⟩ := exists_inv_pi (p := p)
  have one : ainfToRobbaInterval p (teichmuller p u) * ainfToRobbaInterval p (teichmuller p z) * c ^ m = 1 := by
    rw [← map_mul, ← map_mul, ← hz, map_pow, map_pow, ← mul_pow, inv, one_pow]
  have mem := pow_mem hc m
  generalize c ^ m = V at one mem
  have hb' : b' = V * ainfToRobbaInterval p (teichmuller p z * a) := by
    rw [map_mul, ← e]
    linear_combination (-b') * one
  have pos' : 0 < η / (‖V‖ + 1) := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pos' (q_lt_one (p := p))
  obtain ⟨a', fin, le'⟩ := near_finLevel pos' n (teichmuller p z * a)
  replace le' := le'.trans (max_le le_rfl hn.le)
  refine ⟨V, mem, a', fin, ?_⟩
  have : b - V * ainfToRobbaInterval p a' = (b - b') + V * (ainfToRobbaInterval p (teichmuller p z * a) - ainfToRobbaInterval p a') := by
    rw [mul_sub, ← hb']; ring
  rw [this]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le lt.le ((norm_mul_le _ _).trans ?_))
  rw [le_div_iff₀ (by positivity)] at le'
  nlinarith [norm_nonneg (ainfToRobbaInterval p (teichmuller p z * a) - ainfToRobbaInterval p a')]

theorem map_mul_gal (g g' : PadicAbsoluteGaloisGroup₃ p) (a : Ainf p) :
    WittVector.map (flatMap (g * g')) a = WittVector.map (flatMap g) (WittVector.map (flatMap g') a) := by
  ext1 n
  rw [map_coeff, map_coeff, map_coeff]
  exact mul_smul g g' (a.coeff n)

theorem trace_mem (J : Subgroup (chi p).ker) [Fintype ((chi p).ker ⧸ J)] {a : Ainf p}
    (h : ∀ u ∈ J, WittVector.map (flatMap (u : PadicAbsoluteGaloisGroup₃ p)) a = a) :
    ∑ x : (chi p).ker ⧸ J, WittVector.map (flatMap (x.out : PadicAbsoluteGaloisGroup₃ p)) a ∈ ainfInvariants p := by
  intro g hg
  rw [map_sum]
  refine Fintype.sum_equiv (MulAction.toPerm (⟨g, hg⟩ : (chi p).ker)) _ _ fun x => ?_
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul J ((⟨g, hg⟩ : (chi p).ker) * x.out)
  have e : MulAction.toPerm (⟨g, hg⟩ : (chi p).ker) x =
      (QuotientGroup.mk ((⟨g, hg⟩ : (chi p).ker) * x.out) : (chi p).ker ⧸ J) :=
    (MulAction.Quotient.mk_smul_out J (⟨g, hg⟩ : (chi p).ker) x).symm
  rw [e, hu, Subgroup.coe_mul, Subgroup.coe_mul, map_mul_gal, h u u.2, map_mul_gal]

theorem exists_weights {V : ExtendedRobbaInterval p} (hV : V ∈ Lam₀ p) {a : Ainf p} (fin : FinLevel a) :
    ∃ (ι : Type) (s : Finset ι) (g : ι → PadicAbsoluteGaloisGroup₃ p) (c : ι → ExtendedRobbaInterval p), (∀ i, g i ∈ (chi p).ker) ∧ (∀ i, ‖c i‖ ≤ 2) ∧
      ∑ i ∈ s, c i = 1 ∧ ∑ i ∈ s, c i * g i • (V * ainfToRobbaInterval p a) ∈ Lam₀ p := by
  obtain ⟨T, hT, fix⟩ := fin
  obtain ⟨l, -, hl⟩ := exists_level Filter.univ_mem T hT
  obtain ⟨t, v, ht, hv, tr⟩ := l.exists_trace_one (c := 3 / 2) (by norm_num)
  have := l.finiteIndex
  have : Fintype ((chi p).ker ⧸ l.J) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype] at tr
  have two : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have ft : ∀ u ∈ l.J, WittVector.map (flatMap (u : PadicAbsoluteGaloisGroup₃ p)) (teichmuller p t) = teichmuller p t := fun u hu => by
    rw [map_teichmuller]; exact congrArg _ (ht u hu)
  have e : ∀ x : (chi p).ker ⧸ l.J,
      teichmuller p (x.out • t) = WittVector.map (flatMap (x.out : PadicAbsoluteGaloisGroup₃ p)) (teichmuller p t) := fun x => by
    rw [map_teichmuller]; rfl
  simp only [e] at tr
  have hvL : v ∈ Lam₀ p := inv_mem (trace_mem l.J ft) (by rw [map_sum]; exact tr) (by linarith)
  refine ⟨(chi p).ker ⧸ l.J, Finset.univ, fun x => (x.out : PadicAbsoluteGaloisGroup₃ p),
    fun x => ainfToRobbaInterval p (WittVector.map (flatMap (x.out : PadicAbsoluteGaloisGroup₃ p)) (teichmuller p t)) * v, fun x => x.out.2,
    fun x => ?_, by rw [← Finset.sum_mul]; exact tr, ?_⟩
  · refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (norm_toInterval_le_one _)).trans ?_)
    linarith
  · have hm := ainfToInterval_mem_closure (trace_mem l.J (a := teichmuller p t * a) fun u hu => by
      rw [map_mul, ft u hu, fix u (hl u hu)])
    have := mul_mem (mul_mem hvL hV) hm
    rw [map_sum, Finset.mul_sum] at this
    convert this using 2 with x
    rw [smul_mul', smul_eq_of_mem hV x.out.2, smul_eq_robbaIntervalMap, robbaIntervalMap_toInterval, map_mul, map_mul]
    change _ * (V * ainfToRobbaInterval p (WittVector.map (flatMap _) a)) = _
    ring

theorem norm_sub_average {E : Type} [NormedCommRing E] [IsUltrametricDist E] [MulSemiringAction (PadicAbsoluteGaloisGroup₃ p) E]
    (iso : ∀ (g : PadicAbsoluteGaloisGroup₃ p) (x : E), ‖g • x‖ = ‖x‖) {ι : Type} {s : Finset ι} {g : ι → PadicAbsoluteGaloisGroup₃ p} {c : ι → E}
    (hc : ∀ i, ‖c i‖ ≤ 2) (one : ∑ i ∈ s, c i = 1) {b : E} (fix : ∀ i, g i • b = b) (b' : E) :
    ‖b - ∑ i ∈ s, c i * g i • b'‖ ≤ 2 * ‖b - b'‖ := by
  have : b - ∑ i ∈ s, c i * g i • b' = ∑ i ∈ s, c i * g i • (b - b') := by
    simp only [smul_sub, fix, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, one, one_mul]
  rw [this]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  refine (norm_mul_le _ _).trans ?_
  rw [iso]
  exact mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)

theorem mem_closure_of_integral_of_invariant {b : ExtendedRobbaInterval p} (h : b ∈ AI₀ p) (h' : b ∈ LamInf p) : b ∈ Lam₀ p := by
  refine mem_of_near isClosed_Lam fun η pos => ?_
  obtain ⟨V, hV, a, fin, le⟩ := exists_near h (half_pos pos)
  obtain ⟨ι, s, g, c, hg, hc, one, mem⟩ := exists_weights hV fin
  refine ⟨_, mem, (norm_sub_average (fun g x => norm_robbaIntervalMap _ x) hc one
    (fun i => mem_LamInf_iff.1 h' _ (hg i)) _).trans ?_⟩
  linarith

end DeRhamLocal.IntegralAux
