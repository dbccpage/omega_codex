import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Ideal

noncomputable section
namespace RankTwoForms.Integers.Orbits
open GaussianFoundations Maass Planes Filter Polynomial Topology Finset
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {κ κ' κ'' α : Type} [Finite κ] [Finite κ'] [Finite κ''] {L : Lin} (𝒜 : Acts Q R L)
  {s t ε : ℝ} {k n : τ → ℕ} {S T : τ → Qbar[X] → Qbar[X]} {f g m m' : τ → Qbar[X]} {c d : τ → Qbar} [PolyClosed R]

variable (R) in
def powerSeqs : Subring (τ → Qbar[X]) where
  carrier := {g | ∀ ⦃n⦄, Short n → IsPoly R fun i => g i ^ n i}
  one_mem' _ _ := by simpa using .one
  mul_mem' h h' _ s := by simpa only [Pi.mul_apply, mul_pow] using (h s).mul (h' s)
  zero_mem' := (powerRing R).zero_mem
  add_mem' h h' n s := by
    simp only [Pi.add_apply, add_pow]
    exact .sum s fun j k => ((h k).mul (h' (s.mono (.of_forall fun _ => Nat.sub_le ..)))).mul (.choose s j)
  neg_mem' h n s := by simpa [← mul_pow] using (IsPoly.pow (neg_mem (powerRing R).one_mem) s).mul (h s)

theorem X_mem_powerSeqs : (fun _ : τ => X) ∈ powerSeqs R := fun _ => .X_pow

theorem exists_add_pow_seq (h : f ∈ powerSeqs R) (h' : g ∈ powerSeqs R) (s : Short n) (s' : Short k) :
    ∃ u v, IsPoly R u ∧ IsPoly R v ∧ ∀ i, u i * f i ^ n i + v i * g i ^ k i = (f i + g i) ^ (n i + k i) := by
  have sub {j : τ → ℕ} (h : Short j) (l : τ → ℕ) : Short fun i => j i - l i := h.mono (.of_forall fun _ => Nat.sub_le ..)
  have c (p : τ → Prop) [DecidablePred p] (j : τ → ℕ) := Planes.IsPoly.const (SumClosed.ite (P := R) (p := p) (fun _ => PolyClosed.choose (s.add s') j) fun _ => SumClosed.zero)
  refine ⟨_, _, .sum (f := fun i j => C (if n i ≤ j then ((n i + k i).choose j : Qbar) else 0) * (f i ^ (j - n i) * g i ^ (n i + k i - j))) (s.add s')
    fun j t => (c _ j).mul ((h (sub t _)).mul (h' (sub (s.add s') _))),
    .sum (f := fun i j => C (if ¬n i ≤ j then ((n i + k i).choose j : Qbar) else 0) * (f i ^ j * g i ^ (n i - j))) (s.add s')
    fun j t => (c _ j).mul ((h t).mul (h' (sub s _))), fun i => ?_⟩
  rw [add_pow, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases l : n i ≤ j
  · rw [← pow_sub_mul_pow (f i) l]; simp [l]; ring
  · rw [show n i + k i - j = n i - j + k i by omega]; simp [l]; ring

def invertibles : Submonoid (τ → Qbar) where
  carrier := {d | R d ∧ Function.Surjective (𝒜.act fun i => d i • 1)}
  one_mem' := ⟨RingClosed.one, fun y => ⟨y, by simp [𝒜.act_one]⟩⟩
  mul_mem' {c d} h h' := ⟨RingClosed.mul h.1 h'.1, by
    have := 𝒜.act_mul (.scalar h.1) (.scalar h'.1)
    simp only [smul_mul_smul_comm, mul_one] at this
    exact this ▸ h.2.comp h'.2⟩

def Coprime (f g : τ → Qbar[X]) : Prop := ∃ u v, ∃ d ∈ invertibles 𝒜, IsPoly R u ∧ IsPoly R v ∧ ∀ i, u i * f i + v i * g i = C (d i)

variable {𝒜} in
theorem Coprime.prod {s : Finset α} {m : α → τ → Qbar[X]} (p : ∀ j ∈ s, IsPoly R (m j)) (h : ∀ j ∈ s, Coprime 𝒜 f (m j)) :
    Coprime 𝒜 f fun i => ∏ j ∈ s, m j i := by
  induction s using cons_induction with
  | empty => exact ⟨_, _, 1, one_mem _, .zero, .one, by simp⟩
  | cons j s _ ih =>
    rw [forall_mem_cons] at p h
    obtain ⟨⟨u, v, d, o, a, b, e⟩, u', v', d', o', a', b', e'⟩ := And.intro h.1 (ih p.2 h.2)
    refine ⟨_, _, _, mul_mem o o', (a.mul (.const o'.1)).add ((b.mul p.1).mul a'), b.mul b', fun i => ?_⟩
    simp only [prod_cons, Pi.mul_apply, C_mul]; linear_combination C (d' i) * e i + v i * m j i * e' i

variable [Q.Linear]

theorem isMonic_pow (p : (fun i => C (c i)) ∈ powerSeqs R) (h : Q.Ratio n t) : IsMonic R Q (fun i => (X - C (c i)) ^ n i) t := by
  have o {c : τ → Qbar} (p : (fun i => C (c i)) ∈ powerSeqs R) : IsOper R fun i p => taylor (c i) p :=
    .of_monomials (fun _ => LinearMap.isLinear _) fun _ s => by simpa using add_mem X_mem_powerSeqs p s
  exact ⟨fun _ => (monic_X_sub_C _).pow _, sub_mem X_mem_powerSeqs p (Q.short_of_ratio h),
    ((o (c := fun i => -c i) (by simpa [Pi.neg_def] using neg_mem p)).comp ((IsMonic.X_pow h).quo.comp (o p))).congr fun i p => by
      simp [(taylor_div_mod ..).1, taylor_taylor],
    by simpa only [natDegree_pow, natDegree_X_sub_C, mul_one]⟩

theorem coprime_pow (p : (fun i => C (c i)) ∈ powerSeqs R) (p' : (fun i => C (d i)) ∈ powerSeqs R) (o : (fun i => (c i - d i) ^ Q i) ∈ invertibles 𝒜) (s t) :
    Coprime 𝒜 (fun i => (X - C (c i)) ^ Q.len s i) fun i => (X - C (d i)) ^ Q.len t i := by
  obtain ⟨n, l⟩ := exists_nat_ge (max s t)
  have a := sub_mem p X_mem_powerSeqs; have b := sub_mem X_mem_powerSeqs p'
  have sub (l : τ → ℕ) : Short fun i => Q.len n i - l i := (Q.short_len n).mono (.of_forall fun _ => Nat.sub_le ..)
  obtain ⟨u, v, hu, hv, e⟩ := exists_add_pow_seq a b (Q.short_len n) (Q.short_len n)
  refine ⟨_, _, _, pow_mem o (n + n), (hu.mul (a (sub (Q.len s)))).mul (.pow (neg_mem (powerRing R).one_mem) (Q.short_len s)), hv.mul (b (sub (Q.len t))), fun i => ?_⟩
  simp only [Pi.sub_apply, mul_assoc, ← mul_pow, neg_one_mul, neg_sub, pow_sub_mul_pow _ (Q.len_mono (le_of_max_le_left l) i),
    pow_sub_mul_pow _ (Q.len_mono (le_of_max_le_right l) i)] at e ⊢
  rw [e, Q.len_nat]; simp [← pow_mul, add_mul, mul_comm]

variable [Ranked L]

theorem oper_oper_rem (h : IsOper R T) (h' : IsOper R S) (q : IsMonic R Q m t) (l : t ≤ Nat.card κ') (x) :
    𝒜.oper κ' κ'' T (𝒜.oper κ κ' (fun i p => S i p %ₘ m i) x) = 𝒜.oper κ κ'' (fun i p => T i (S i p %ₘ m i)) x :=
  𝒜.oper_oper_on h (q.rem.comp h') (by simp [𝒜.polys_eq_top]) (Q.ratio_len (Nat.cast_nonneg (Nat.card κ))) q.ratio
    (.of_forall fun i _ _ => (degree_modByMonic_lt _ (q.1 i)).trans_le degree_le_natDegree) l

theorem rem_oper_rem (h : IsOper R S) (q : IsMonic R Q m s) (q' : IsMonic R Q m' t) (d : ∀ i, m i ∣ m' i) (l : t ≤ Nat.card κ') (x) :
    𝒜.rem κ' m (𝒜.oper κ κ' (fun i p => S i p %ₘ m' i) x) = 𝒜.oper κ κ' (fun i p => S i p %ₘ m i) x :=
  (oper_oper_rem 𝒜 q.rem h q' l x).trans <| DFunLike.congr_fun (𝒜.oper_congr (q.rem.comp (q'.rem.comp h))
    (.of_forall fun i _ => modByMonic_eq_of_dvd_sub (q.1 i) ((d i).trans (dvd_modByMonic_sub ..)))) x

variable {𝒜} in
theorem Coprime.ker_sup_ker (h : Coprime 𝒜 m m') (q : IsMonic R Q m s) (q' : IsMonic R Q m' t) (l : s + t ≤ Nat.card κ) :
    (𝒜.rem κ m).ker ⊔ (𝒜.rem κ m').ker = ⊤ := by
  obtain ⟨u, v, d, o, -, b, e⟩ := h
  refine top_unique fun y _ => ?_
  obtain ⟨x, rfl⟩ : ∃ x, 𝒜.oper κ κ (fun i p => C (d i) * p) x = y := by
    choose x h using fun k => o.2 fun _ => y k
    exact ⟨(x · ()), funext fun k => by rw [𝒜.oper_C_mul o.1 .id, Acts.oper_id]; exact congrFun (h k) ()⟩
  refine Lin.Sub.mem_sup.2 ⟨_, ?_, 𝒜.oper κ κ (fun i p => v i * m' i * p %ₘ (m i * m' i)) x, ?_, sub_add_cancel ..⟩ <;> rw [Lin.Map.mem_preimage, Lin.Sub.mem_bot]
  · rw [map_sub, sub_eq_zero, rem_oper_rem 𝒜 (.mul (b.mul q'.poly)) q (q.mul q') (by simp) l, Acts.rem,
      𝒜.oper_oper q.rem (.mul (.const o.1)) fun _ _ => smul_eq_C_mul (R := Qbar) _ ▸ degree_smul_le ..]
    exact DFunLike.congr_fun (𝒜.oper_congr (q.rem.comp (.mul (.const o.1))) (.of_forall fun i p =>
      modByMonic_eq_of_dvd_sub (q.1 i) ⟨u i * p, by rw [← e]; ring⟩)) x
  · rw [rem_oper_rem 𝒜 (.mul (b.mul q'.poly)) q' (q.mul q') (by simp) l]
    simp [fun i p => (modByMonic_eq_zero_iff_dvd (q'.1 i)).2 ((dvd_mul_left _ (v i)).mul_right p)]

structure Vanishes (f : τ → Qbar[X]) (t : ℝ) : Prop where
  poly : IsPoly R f
  nonneg : 0 ≤ t
  mem {κ : Type} [Finite κ] {b x} : 0 ≤ b → x ∈ 𝒜.deep κ b → 𝒜.mul κ f x ∈ 𝒜.deep κ (t + b)

theorem vanishes_pow (p : (fun i => C (c i)) ∈ powerSeqs R) (k : ∀ θ > 0, 𝒜.Kills fun i => c i ^ Q.len θ i) (z : 0 ≤ ε) :
    Vanishes 𝒜 (fun i => (X - C (c i)) ^ Q.len ε i) ε := by
  have q := (isMonic_pow p (Q.ratio_len z)).poly
  refine ⟨q, z, fun {κ} _ b x z' h => ?_⟩
  obtain rfl | pos := z.eq_or_lt
  · rw [zero_add]; exact 𝒜.times_mem_deep' q z' h
  refine Lin.Map.mem_preimage.1 (Lin.Map.image_le_iff.1 (excess_eq_zero₂.1 ((exc_nonneg ..).antisymm' ?_)) h)
  refine ge_of_tendsto (tendsto_id'.2 (nhdsWithin_le_nhds (s := .Ioi 0))) (mem_of_superset (Ioc_mem_nhdsGT pos) fun θ ⟨l, l'⟩ => ?_)
  have r := Acts.ratio_sub_len (Q := Q) l.le l'
  obtain ⟨u, v, hu, hv, e⟩ := exists_add_pow_seq X_mem_powerSeqs (neg_mem p) (Q.short_of_ratio r) (Q.short_len θ)
  rw [Acts.mul, 𝒜.oper_eq_of_kills (k θ l) (.mul (hu.mul (.X_pow (Q.short_of_ratio r)))) (.mul (hv.mul (.pow (neg_mem (powerRing R).one_mem) (Q.short_len θ))))
    (.of_forall fun i p => by
      have := e i
      rw [Nat.sub_add_cancel (Q.len_mono l' i), Pi.neg_apply, ← sub_eq_add_neg, neg_pow] at this
      rw [← this, C_pow]; ring)]
  refine (excess_mono₃ (c := 𝒜.deep κ (ε - θ + b)) (Lin.Map.image_le_iff.2 fun x h => Lin.Map.mem_preimage.2 <|
    𝒜.times_mem_deep (hu.mul (.X_pow (Q.short_of_ratio r))) r (by simp) z' h) le_rfl).trans ?_
  rw [excess_of_ge₂ (𝒜.deep_anti (by linarith)), 𝒜.rk_deep (by linarith), 𝒜.rk_deep (by linarith)]
  grind

variable {𝒜}

theorem Vanishes.prod {s : Finset α} {m : α → τ → Qbar[X]} {t : α → ℝ} (h : ∀ j ∈ s, Vanishes 𝒜 (m j) (t j)) :
    Vanishes 𝒜 (fun i => ∏ j ∈ s, m j i) (∑ j ∈ s, t j) := by
  induction s using cons_induction with
  | empty => exact ⟨.one, le_rfl, by simp⟩
  | cons j s _ ih =>
    obtain ⟨a, b⟩ := (forall_mem_cons ..).1 h |>.imp_right ih
    simp only [prod_cons, sum_cons]
    exact ⟨a.1.mul b.1, add_nonneg a.2 b.2, fun z h => by rw [← 𝒜.mul_mul a.1 b.1, add_assoc]; exact a.3 (add_nonneg b.2 z) (b.3 z h)⟩

theorem Vanishes.sub_mem (h : Vanishes 𝒜 m t) (q : IsMonic R Q m t) (o : IsOper R T) (x) :
    𝒜.oper κ κ' T x - 𝒜.oper κ κ' (fun i p => T i p %ₘ m i) x ∈ 𝒜.deep κ' t := by
  convert h.mem (x := 𝒜.oper κ κ' (fun i p => T i p /ₘ m i) x) le_rfl (by simp) using 1
  · rw [add_zero]
  rw [Acts.mul, 𝒜.oper_oper_cut (.mul q.poly) (q.quo.comp o), ← Lin.Map.sub_apply, ← 𝒜.oper_sub o (q.rem.comp o)]
  refine DFunLike.congr_fun (𝒜.oper_congr_cut (o.sub (q.rem.comp o)) (.of_forall fun i p _ => modByMonic_eq_of_dvd_sub (monic_X_pow _) ?_)) x
  rw [modByMonic_eq_sub_mul_div (T i p), sub_sub_cancel, ← mul_sub]; exact (dvd_sub_comm.1 (dvd_modByMonic_sub ..)).mul_left _

theorem Vanishes.ker_rem (h : Vanishes 𝒜 m t) (q : IsMonic R Q m t) (l : t ≤ Nat.card κ) : (𝒜.rem κ m).ker = 𝒜.deep κ t := by
  refine eq_of_le_of_rk_le (fun x k => ?_) ?_
  · simpa [show 𝒜.oper κ κ (fun i p => p %ₘ m i) x = 0 by simpa using! k] using h.sub_mem (κ' := κ) q .id x
  · rw [𝒜.rk_deep q.nonneg, min_eq_left l, ← 𝒜.rk_multiples q l le_rfl]; exact rk_mono inf_le_right

end RankTwoForms.Integers.Orbits
