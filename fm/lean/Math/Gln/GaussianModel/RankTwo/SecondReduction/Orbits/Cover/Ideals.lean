import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Cover.AllDegrees
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Defs
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Level

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Filter Polynomial Finset
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q Q' : Width τ} {R : (τ → Qbar) → Prop} {κ α : Type} [Finite κ] {L : Lin} {T : τ → Qbar[X] → Qbar[X]}
  {f g m m' : τ → Qbar[X]} {t t' v : ℝ} {k n q : τ → ℕ} [PolyClosed R]

theorem exists_add_pow_of_le (s : Short fun i => n i + k i)
    (h : ∀ j : τ → ℕ, (∀ᶠ i in τ.𝒰, j i ≤ n i + k i) → (IsPoly R fun i => f i ^ j i) ∧ IsPoly R fun i => g i ^ j i) :
    ∃ u v, IsPoly R u ∧ IsPoly R v ∧ ∀ i, u i * f i ^ n i + v i * g i ^ k i = (f i + g i) ^ (n i + k i) := by
  have c (p : τ → Prop) [DecidablePred p] (j : τ → ℕ) := IsPoly.const (SumClosed.ite (P := R) (p := p) (fun _ => PolyClosed.choose s j) fun _ => SumClosed.zero)
  refine ⟨_, _, .sum (f := fun i j => C (if n i ≤ j then ((n i + k i).choose j : Qbar) else 0) * (f i ^ (j - n i) * g i ^ (n i + k i - j))) s fun j t => ?_,
    .sum (f := fun i j => C (if ¬n i ≤ j then ((n i + k i).choose j : Qbar) else 0) * (f i ^ j * g i ^ (n i - j))) s fun j t => ?_, fun i => ?_⟩
  iterate 2 exact (τ.𝒰.em fun i => j i ≤ n i + k i).elim (fun e => (c _ j).mul ((h _ (e.mono fun _ _ => by omega)).1.mul (h _ (e.mono fun _ _ => by omega)).2))
                fun e => IsPoly.zero.congr (e.mono fun i e => by simp [Nat.choose_eq_zero_of_lt (not_le.1 e)])
  rw [add_pow, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases l : n i ≤ j
  · rw [← pow_sub_mul_pow (f i) l]; simp [l]; ring
  · rw [show n i + k i - j = n i - j + k i by omega]; simp [l]; ring

theorem IsMonic.expand_seq [Q'.Linear] (h : IsMonic R Q m t) (w : ∀ i, Q' i = q i * Q i) : IsMonic R Q' (fun i => expand _ (q i) (m i)) t := by
  have p i : 0 < q i := Nat.pos_of_mul_pos_right (w i ▸ Q'.pos i)
  have c {f} (h : IsPoly R f) : Coeffs R fun i => expand _ (q i) (f i) := fun n => by
    simpa only [coeff_expand (p _)] using SumClosed.ite (fun _ => h.coeffs _) fun _ => SumClosed.zero
  have r : Q'.Ratio (fun i => (expand _ (q i) (m i)).natDegree) t := h.ratio.congr fun i => by
    dsimp only; rw [natDegree_expand, w, mul_comm _ (q i), Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ (mod_cast (p i).ne')]
  have o i := (h.monic i).expand (p i)
  refine ⟨o, ⟨Q'.short_of_ratio r, c h.poly⟩, .of_monomials (fun i => divByMonic_linear (o i)) fun n s => ⟨s.mono (.of_forall fun i => ?_), ?_⟩, r⟩
  · simp [natDegree_divByMonic _ (o i)]
  · exact ((c (h.quo.poly (.X_pow (s.mono (.of_forall fun i => Nat.div_le_self _ (q i)))))).X_pow_mul fun i => n i % q i).congr
      (.of_forall fun i => by rw [← (expand_div_mod (Nat.mod_lt _ (p i)) (h.monic i) _).1, Nat.mod_add_div])

variable (R f g) in
def Comaximal : Prop := ∃ u v, IsPoly R u ∧ IsPoly R v ∧ ∀ᶠ i in τ.𝒰, u i * f i + v i * g i = 1

omit [PolyClosed R] in
theorem Comaximal.symm : Comaximal R f g → Comaximal R g f | ⟨u, v, a, b, e⟩ => ⟨v, u, b, a, e.mono fun _ e => (add_comm ..).trans e⟩

theorem Comaximal.prod {s : Finset α} {m : α → τ → Qbar[X]} (p : ∀ j ∈ s, IsPoly R (m j)) (h : ∀ j ∈ s, Comaximal R f (m j)) :
    Comaximal R f fun i => ∏ j ∈ s, m j i := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨_, _, .zero, .one, by simp⟩
  | cons j s _ k =>
    simp only [forall_mem_cons, prod_cons] at *
    obtain ⟨⟨_, v, a, b, e⟩, _, _, a', b', e'⟩ := And.intro h.1 (k p.2 h.2)
    exact ⟨_, _, a.add ((b.mul p.1).mul a'), b.mul b', (e.and e').mono fun i e => by linear_combination e.1 + v i * m j i * e.2⟩

namespace Acts
variable (𝒜 : Acts Q R L) [Q.Linear] [Q.Full] {y : 𝒜.Whole} {Y : L.Sub Unit} {I J : AddSubgroup 𝒜.Whole}

variable (I) in
def Closed : Prop := ∀ ⦃f⦄, IsPoly R f → ∀ ⦃y⦄, y ∈ I → 𝒜.smul f y ∈ I

theorem closed_ideal (p : IsPoly R f) : 𝒜.Closed (𝒜.ideal f) := fun _ q _ => 𝒜.smul_mem_ideal q p

variable {𝒜} in
theorem Closed.sup (h : 𝒜.Closed I) (k : 𝒜.Closed J) : 𝒜.Closed (I ⊔ J) := fun _ p _ m => by
  obtain ⟨_, a, _, b, rfl⟩ := AddSubgroup.mem_sup.1 m
  rw [map_add]; exact AddSubgroup.add_mem_sup (h p a) (k p b)

theorem exists_split (h : Comaximal R f g) (p : IsPoly R f) (p' : IsPoly R g) :
    ∃ u v, IsPoly R u ∧ IsPoly R v ∧ ∀ y, 𝒜.smul u (𝒜.smul f y) + 𝒜.smul v (𝒜.smul g y) = y :=
  have ⟨u, v, a, b, e⟩ := h
  ⟨u, v, a, b, fun y => by rw [𝒜.smul_smul a p, 𝒜.smul_smul b p', ← 𝒜.add_smul (a.mul p) (b.mul p'), 𝒜.smul_congr ((a.mul p).add (b.mul p')) e, one_smul]⟩

variable {𝒜} in
theorem Closed.mem_of_smul (c : 𝒜.Closed I) (h : Comaximal R f g) (p : IsPoly R f) (p' : IsPoly R g) (a : 𝒜.smul f y ∈ I) (b : 𝒜.smul g y ∈ I) : y ∈ I :=
  have ⟨_, _, u, v, e⟩ := 𝒜.exists_split h p p'; e y ▸ add_mem (c u a) (c v b)

theorem mem_ideal_prod {s : Finset α} {m : α → τ → Qbar[X]} (p : ∀ j ∈ s, IsPoly R (m j)) (h : (s : Set α).Pairwise fun j k => Comaximal R (m j) (m k)) :
    (y ∈ 𝒜.ideal fun i => ∏ j ∈ s, m j i) ↔ ∀ j ∈ s, y ∈ 𝒜.ideal (m j) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s n k =>
    simp only [forall_mem_cons, prod_cons] at p ⊢
    have q := IsPoly.prod p.2
    rw [← k p.2 (h.mono (by simp))]
    refine ⟨fun a => ⟨𝒜.ideal_mul_le p.1 q a, 𝒜.ideal_mul_le q p.1 (by simpa only [mul_comm] using a)⟩, fun ⟨⟨a, e⟩, b, e'⟩ => ?_⟩
    exact (𝒜.closed_ideal (p.1.mul q)).mem_of_smul (.prod p.2 fun l o => h (by simp) (by simp [o]) fun e : j = l => n (e ▸ o)) p.1 q
      ⟨b, by rw [← e', 𝒜.smul_smul p.1 q]⟩ ⟨a, by rw [← e, 𝒜.smul_comm q p.1, 𝒜.smul_smul p.1 q]⟩

variable (Y) in
def coeffsIn : AddSubgroup 𝒜.Whole := ⨅ n, (Y.pow (Fin n)).group.comap (𝒜.proj _)

theorem mem_coeffsIn : y ∈ 𝒜.coeffsIn Y ↔ ∀ n, 𝒜.proj (Fin n) y ∈ Y.pow _ := AddSubgroup.mem_iInf

variable [Ranked L]

theorem proj_run_mem (s : 𝒜.Stable Y) (h : IsOper R T) (m : y ∈ 𝒜.coeffsIn Y) : 𝒜.proj κ (𝒜.run T y) ∈ Y.pow κ := by
  obtain ⟨n, x, rfl⟩ := (𝒜.exists_emb y).exists
  rw [𝒜.proj_run h]; exact 𝒜.oper_mem h s (𝒜.proj_emb x ▸ 𝒜.mem_coeffsIn.1 m n)

theorem run_mem_coeffsIn (s : 𝒜.Stable Y) (h : IsOper R T) (m : y ∈ 𝒜.coeffsIn Y) : 𝒜.run T y ∈ 𝒜.coeffsIn Y := 𝒜.mem_coeffsIn.2 fun _ => 𝒜.proj_run_mem s h m

theorem closed_coeffsIn (s : 𝒜.Stable Y) : 𝒜.Closed (𝒜.coeffsIn Y) := fun _ p _ => 𝒜.run_mem_coeffsIn s (.mul p)

theorem mem_cond_iff (s : 𝒜.Stable Y) (q : IsMonic R Q m t) {x} : x ∈ 𝒜.cond κ m Y ↔ 𝒜.emb κ x ∈ 𝒜.ideal m ⊔ 𝒜.coeffsIn Y := by
  rw [cond, Lin.Map.mem_preimage, AddSubgroup.mem_sup]
  refine ⟨fun h => ⟨_, 𝒜.sub_rem_mem q _, _, 𝒜.mem_coeffsIn.2 fun n => ?_, sub_add_cancel ..⟩, fun ⟨y, a, z, b, e⟩ => ?_⟩
  · rw [← 𝒜.emb_oper_of_le q.rem fun _ _ => degree_modByMonic_le_left, ← 𝒜.run_id (𝒜.emb κ _), 𝒜.proj_run .id]; exact 𝒜.oper_mem .id s h
  obtain ⟨n, y, rfl⟩ := (𝒜.exists_emb y).exists
  have a : 𝒜.oper _ (Fin n) (fun i p => p %ₘ m i) y = 0 := by simpa [rem] using (𝒜.emb_mem_ideal q).1 a
  rw [rem, ← 𝒜.proj_run q.rem, ← e, map_add, ← 𝒜.emb_oper_of_le q.rem fun _ _ => degree_modByMonic_le_left, a, map_zero, zero_add]
  exact 𝒜.proj_run_mem s q.rem b

omit [Q.Full] in
theorem rk_ker_rem' (q : IsMonic R Q m t) (l : t ≤ Nat.card κ) : rk (𝒜.rem κ m).ker = Nat.card κ - t := by
  simpa [multiples, 𝒜.polys_eq_top le_rfl] using 𝒜.rk_multiples (κ := κ) q l le_rfl

theorem excess_ker_rem (q : IsMonic R Q m t) (q' : IsMonic R Q m' t') (d : ∀ i, m i ∣ m' i) (l : t ≤ Nat.card κ) (l' : t' ≤ Nat.card κ) :
    exc (𝒜.rem κ m).ker (𝒜.rem κ m').ker = t' - t := by
  rw [excess_of_ge₂ (show (𝒜.rem κ m').ker ≤ _ from fun x h => (𝒜.emb_mem_ideal q).1 (𝒜.ideal_le_of_dvd q q'.poly (.of_forall d) ((𝒜.emb_mem_ideal q').2 h))),
    𝒜.rk_ker_rem' q l, 𝒜.rk_ker_rem' q' l']; ring

theorem run_mem_of_forall (h : IsOper R T) (d : ∀ i p, (T i p).degree ≤ p.degree) (q : IsMonic R Q m t) (o : IsMonic R Q g v)
    (k : ∀ η > 0, ∃ m', ∃ t' ≤ t + η, IsMonic R Q m' t' ∧ (∀ i, m i ∣ m' i) ∧ ∀ y, 𝒜.run T (𝒜.smul m' y) ∈ 𝒜.ideal g) (a : y ∈ 𝒜.ideal m) :
    𝒜.run T y ∈ 𝒜.ideal g := by
  obtain ⟨n, ⟨x, rfl⟩, l⟩ := ((𝒜.exists_emb y).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (t + 1))).exists
  have e x : 𝒜.run T (𝒜.emb (Fin n) x) ∈ 𝒜.ideal g ↔ x ∈ (𝒜.oper _ (Fin n) T).preimage (𝒜.rem _ g).ker := by
    rw [← 𝒜.emb_oper_of_le h d, 𝒜.emb_mem_ideal o]; exact Lin.Map.mem_preimage.symm
  refine (e x).2 (SetLike.le_def.1 (excess_eq_zero₂.1 (le_antisymm (le_of_forall_pos_le_add fun η p => ?_) (exc_nonneg ..))) ((𝒜.emb_mem_ideal q).1 a))
  obtain ⟨m', t', b, q', w, k⟩ := k _ (lt_min p one_pos)
  have := min_le_left η 1; have := min_le_right η 1
  refine (excess_mono₃ le_rfl (show (𝒜.rem _ m').ker ≤ _ from fun x a => (e x).1 (have ⟨y, a⟩ := (𝒜.emb_mem_ideal q').2 a; a ▸ k y))).trans ?_
  rw [𝒜.excess_ker_rem q q' w] <;> (try rw [Nat.card_fin]) <;> linarith

end Acts
end RankTwoForms.Planes
