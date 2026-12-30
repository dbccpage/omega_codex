import Gln.PadicHodgeTheory.DeRham.Cyclotomic.Character

noncomputable section

namespace DeRhamLocal.ThetaAux

open WittVector Filter Topology

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

theorem q_pos : 0 < 𝐪 := inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)

theorem q_lt_one : 𝐪 < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem q_pow_le {m n : ℕ} (h : n ≤ m) : 𝐪 ^ m ≤ 𝐪 ^ n := pow_le_pow_of_le_one q_pos.le q_lt_one.le h

theorem norm_add_le' {x y : ℂ_[p]} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem norm_sub_le' {x y : ℂ_[p]} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]; exact norm_add_le' hx (by rwa [norm_neg])

theorem norm_sub_trans {x y z : ℂ_[p]} {r : ℝ} (hx : ‖x - y‖ ≤ r) (hy : ‖y - z‖ ≤ r) : ‖x - z‖ ≤ r := by
  simpa using norm_add_le' hx hy

theorem norm_sub_trans' {x y z : ℂ_[p]} {r : ℝ} (hx : ‖x - z‖ ≤ r) (hy : ‖y - z‖ ≤ r) : ‖x - y‖ ≤ r := by
  simpa using norm_sub_le' hx hy

theorem norm_mul_sub_mul {x y x' y' : ℂ_[p]} {r : ℝ} (hy : ‖y‖ ≤ 1) (hx' : ‖x'‖ ≤ 1)
    (h : ‖x - x'‖ ≤ r) (h' : ‖y - y'‖ ≤ r) : ‖x * y - x' * y'‖ ≤ r := by
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [e]
  refine norm_add_le' ?_ ?_ <;> rw [norm_mul]
  · exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans h
  · exact (mul_le_of_le_one_left (norm_nonneg _) hx').trans h'

theorem norm_pow_sub_pow {x y : ℂ_[p]} {r : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ ≤ r) (k : ℕ) :
    ‖x ^ k - y ^ k‖ ≤ r := by
  induction k with
  | zero => simpa using (norm_nonneg _).trans h
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact norm_mul_sub_mul hx (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy) ih h

theorem eq_of_near {c d : ℂ_[p]} (h : ∀ n : ℕ, ‖c - d‖ ≤ 𝐪 ^ (n + 1)) : c = d := by
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  exact ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one q_pos.le q_lt_one)
    fun n => (h n).trans (q_pow_le n.le_succ)

theorem exists_limit (u : ℕ → ℂ_[p]) (h : ∀ n, ‖u (n + 1) - u n‖ ≤ 𝐪 ^ (n + 1)) :
    ∃ c, ∀ n, ‖c - u n‖ ≤ 𝐪 ^ (n + 1) := by
  have H : ∀ n m, n ≤ m → ‖u m - u n‖ ≤ 𝐪 ^ (n + 1) := by
    intro n m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih => exact norm_sub_trans ((h m).trans (q_pow_le (by omega))) ih
  have hc : CauchySeq u := cauchySeq_of_le_geometric 𝐪 1 q_lt_one fun n => by
    rw [dist_comm, dist_eq_norm, one_mul]; exact (h n).trans (q_pow_le n.le_succ)
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨c, fun n => le_of_tendsto (hc.sub_const (u n)).norm ?_⟩
  exact (eventually_ge_atTop n).mono (H n)

theorem mk_pow_eq_iff {n : ℕ} {a b : PadicAlgClIntegers₃ p} :
    Ideal.Quotient.mk (Ideal.span {(p : PadicAlgClIntegers₃ p)} ^ n) a = Ideal.Quotient.mk _ b ↔
      ‖toC p a - toC p b‖ ≤ 𝐪 ^ n := by
  rw [Ideal.Quotient.eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, padicAlgInt_dvd_iff_norm_le, map_sub, map_pow,
    map_natCast, norm_pow, norm_p_C]

theorem mk_eq_iff {a b : PadicAlgClIntegers₃ p} :
    Ideal.Quotient.mk (Ideal.span {(p : PadicAlgClIntegers₃ p)}) a = Ideal.Quotient.mk _ b ↔ ‖toC p a - toC p b‖ ≤ 𝐪 := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, padicAlgInt_dvd_iff_norm_le, map_sub, map_natCast, norm_p_C]

section
variable {R : Type} [CommRing R] [Fact (¬ IsUnit (p : R))]

theorem thetaMod_teichmuller (n : ℕ) (x : PreTilt R p) (a : R)
    (h : PreTilt.coeff n x = Ideal.Quotient.mk _ a) :
    fontaineThetaModPPow R p n (teichmuller p x) = Ideal.Quotient.mk _ (a ^ p ^ n) := by
  have := ghostComponentModPPow_map_mk n (teichmuller p a)
  rw [map_teichmuller, ghostComponent_teichmuller, ← h] at this
  simpa [fontaineThetaModPPow] using this

theorem factor_thetaMod (n : ℕ) (w : WittVector p (PreTilt R p)) :
    Ideal.Quotient.factorPowSucc _ _ (fontaineThetaModPPow R p (n + 1) w) = fontaineThetaModPPow R p n w := by
  have : (Ideal.Quotient.factorPowSucc _ _).comp (fontaineThetaModPPow R p (n + 1)) =
      fontaineThetaModPPow R p n := by
    apply eq_of_apply_teichmuller_eq
    · use n + 1
      rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : R)} ^ (n + 1))), ← map_pow,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _
    · intro x
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff (n + 1) x)
      have hb : PreTilt.coeff n x = Ideal.Quotient.mk _ (a ^ p) := by
        rw [map_pow, ha, PreTilt.coeff_pow_p]
      rw [RingHom.comp_apply, thetaMod_teichmuller _ x a ha.symm, thetaMod_teichmuller _ x _ hb, ← pow_mul,
        ← pow_succ']
      rfl
  exact RingHom.congr_fun this w
end

def IsVal (w : Ainf p) (c : ℂ_[p]) : Prop :=
  ∀ (n : ℕ) (a : PadicAlgClIntegers₃ p), fontaineThetaModPPow (PadicAlgClIntegers₃ p) p n w = Ideal.Quotient.mk _ a →
    ‖c - toC p a‖ ≤ 𝐪 ^ (n + 1)

theorem isVal_of {w : Ainf p} {c : ℂ_[p]} (h : ∀ n : ℕ, ∃ a : PadicAlgClIntegers₃ p,
    fontaineThetaModPPow (PadicAlgClIntegers₃ p) p n w = Ideal.Quotient.mk _ a ∧ ‖c - toC p a‖ ≤ 𝐪 ^ (n + 1)) :
    IsVal w c := fun n b hb => by
  obtain ⟨a, ha, hc⟩ := h n
  exact norm_sub_trans hc (mk_pow_eq_iff.1 (ha.symm.trans hb))

theorem exists_lift (w : Ainf p) (n : ℕ) :
    ∃ a : PadicAlgClIntegers₃ p, fontaineThetaModPPow (PadicAlgClIntegers₃ p) p n w = Ideal.Quotient.mk _ a :=
  (Ideal.Quotient.mk_surjective _).imp fun _ => Eq.symm

theorem exists_isVal (w : Ainf p) : ∃ c, IsVal w c := by
  choose l hl using exists_lift w
  obtain ⟨c, hc⟩ := exists_limit (fun n => toC p (l n)) fun n => by
    apply mk_pow_eq_iff.1
    rw [← hl n, ← factor_thetaMod, hl]
    rfl
  exact ⟨c, isVal_of fun n => ⟨l n, hl n, hc n⟩⟩

theorem IsVal.unique {w : Ainf p} {c d : ℂ_[p]} (hc : IsVal w c) (hd : IsVal w d) : c = d :=
  eq_of_near fun n => by
    obtain ⟨a, ha⟩ := exists_lift w n
    exact norm_sub_trans' (hc n a ha) (hd n a ha)

theorem IsVal.norm_le {w : Ainf p} {c : ℂ_[p]} (hc : IsVal w c) : ‖c‖ ≤ 1 := by
  obtain ⟨a, ha⟩ := exists_lift w 0
  simpa using norm_add_le' ((hc 0 a ha).trans (pow_le_one₀ q_pos.le q_lt_one.le)) (norm_toPadicComplex_le_one a)

theorem IsVal.add {w v : Ainf p} {c d : ℂ_[p]} (hc : IsVal w c) (hd : IsVal v d) : IsVal (w + v) (c + d) :=
  isVal_of fun n => by
    obtain ⟨a, ha⟩ := exists_lift w n
    obtain ⟨b, hb⟩ := exists_lift v n
    refine ⟨a + b, by rw [map_add, map_add, ha, hb], ?_⟩
    rw [map_add, add_sub_add_comm]
    exact norm_add_le' (hc n a ha) (hd n b hb)

theorem IsVal.mul {w v : Ainf p} {c d : ℂ_[p]} (hc : IsVal w c) (hd : IsVal v d) : IsVal (w * v) (c * d) :=
  isVal_of fun n => by
    obtain ⟨a, ha⟩ := exists_lift w n
    obtain ⟨b, hb⟩ := exists_lift v n
    refine ⟨a * b, by rw [map_mul, map_mul, ha, hb], ?_⟩
    rw [map_mul]
    exact norm_mul_sub_mul hd.norm_le (norm_toPadicComplex_le_one a) (hc n a ha) (hd n b hb)

theorem isVal_one : IsVal (1 : Ainf p) 1 :=
  isVal_of fun n => ⟨1, by rw [map_one, map_one], by
    rw [map_one, sub_self, norm_zero]; exact (pow_pos q_pos _).le⟩

theorem isVal_zero_iff {w : Ainf p} : IsVal w 0 ↔ w ∈ kerTheta p := by
  simp only [kerTheta, Ideal.mem_iInf, RingHom.mem_ker]
  constructor
  · intro h n
    obtain ⟨a, ha⟩ := exists_lift w n
    have := h n a ha
    rw [← map_zero (toC p), ← mk_pow_eq_iff, map_zero] at this
    exact ha.trans this.symm
  · intro h
    exact isVal_of fun n => ⟨0, by rw [h n, map_zero], by
      rw [map_zero, sub_self, norm_zero]; exact (pow_pos q_pos _).le⟩

theorem exists_hom : ∃ θ : Ainf p →+* ℂ_[p], ∀ w, IsVal w (θ w) := by
  choose f hf using exists_isVal (p := p)
  exact ⟨{ toFun := f
           map_one' := (hf 1).unique isVal_one
           map_mul' := fun w v => (hf _).unique ((hf w).mul (hf v))
           map_zero' := (hf 0).unique (isVal_zero_iff.2 (zero_mem _))
           map_add' := fun w v => (hf _).unique ((hf w).add (hf v)) }, hf⟩

theorem hom_ext {A : Type*} [CommRing A] {f g : A →+* ℂ_[p]} (hf : ∀ a, ‖f a‖ ≤ 1) (hg : ∀ a, ‖g a‖ ≤ 1)
    (h : ∀ a : A, ∃ t b : A, a = t + p * b ∧ f t = g t) (a : A) : f a = g a := by
  have H : ∀ (n : ℕ) (a : A), ‖f a - g a‖ ≤ 𝐪 ^ n := by
    intro n
    induction n with
    | zero => exact fun a => by simpa using norm_sub_le' (hf a) (hg a)
    | succ n ih =>
      intro a
      obtain ⟨t, b, rfl, e⟩ := h a
      have : f (t + p * b) - g (t + p * b) = p * (f b - g b) := by
        simp only [map_add, map_mul, map_natCast, e]; ring
      rw [this, norm_mul, norm_p_C, pow_succ']
      exact mul_le_mul_of_nonneg_left (ih b) q_pos.le
  exact eq_of_near fun n => H _ a

end DeRhamLocal.ThetaAux
