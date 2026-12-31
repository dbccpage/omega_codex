import Gln.GaussianModel.RankTwo.Planes.Polynomials.Level
import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.TensorOperators

noncomputable section
namespace RankTwoForms.Points.Levels
open GaussianFoundations Maass Planes Lin.Sub Filter Polynomial
open GaussianFoundations.Motives (Qbar)
open Maass.Reduction.ValuationRanks.Valuations (diag)

variable {τ : Scale} {L : Lin} {ι κ β : Type} [Finite ι] [Finite κ] [Finite β] {n n' r : ℕ}

structure Shape where
  (v ε : ℝ)
  nonneg : 0 ≤ ε
  le : ε ≤ v
  le_one : v ≤ 1

theorem Shape.le_card (s : Shape) : s.v ≤ Nat.card Unit := by simpa using s.le_one

def squeeze (n n' : ℕ) : Qbar[X] →ₗ[Qbar] Qbar[X] := lsum fun k => if k % n < n' then monomial (k % n + n' * (k / n)) else 0

theorem squeeze_monomial (k a) : squeeze n n' (monomial k a) = if k % n < n' then monomial (k % n + n' * (k / n)) a else 0 := by
  rw [squeeze, lsum_apply, sum_monomial_index _ _ (by simp)]; split <;> rfl

theorem squeeze_expand (l : r < n) (g) : squeeze n n' (X ^ r * expand _ n g) = if r < n' then X ^ r * expand _ n' g else 0 := by
  induction g using Polynomial.induction_on' with
  | add p q a b => simp only [map_add, mul_add, a, b]; split <;> simp
  | monomial k a =>
    simp [X_pow_mul_monomial, squeeze_monomial, Nat.mod_eq_of_lt l, add_comm _ r, Nat.add_mul_div_right _ _ l.pos, Nat.div_eq_of_lt l, mul_comm n']

theorem squeeze_rem (pos : 0 < n) {m : Qbar[X]} (o : m.Monic) (p) : squeeze n n' (p %ₘ expand _ n m) = squeeze n n' p %ₘ expand _ n' m := by
  induction p using Polynomial.induction_on' with
  | add p q a b => simp only [map_add, add_modByMonic, a, b]
  | monomial k a =>
    have l := Nat.mod_lt k pos
    have e := (expand_div_mod l o (k / n)).2
    rw [Nat.mod_add_div] at e
    rw [squeeze_monomial]
    simp only [← smul_X_eq_monomial, smul_modByMonic, map_smul, e, squeeze_expand l]
    split_ifs with h
    · rw [smul_modByMonic, (expand_div_mod h o _).2]
    · simp

theorem squeeze_squeeze (pos : 0 < n') (l : n' ≤ n) (p) : squeeze n n' (squeeze n' n p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q a b => simp only [map_add, a, b]
  | monomial k a =>
    have h := Nat.mod_lt k pos
    have h' := h.trans_le l
    simp [squeeze_monomial, h, h', Nat.mod_eq_of_lt h', Nat.add_mul_div_left _ _ h'.pos, Nat.div_eq_of_lt h', Nat.mod_add_div]

theorem degree_squeeze {p : Qbar[X]} {q : ℕ} (d : p.degree < (n * q : ℕ)) : (squeeze n n' p).degree < (n' * q : ℕ) := by
  rw [← mem_degreeLT, p.as_sum_support, map_sum]
  refine sum_mem fun k m => ?_
  have : k / n < q := Nat.div_lt_of_lt_mul (mod_cast (le_degree_of_mem_supp k m).trans_lt d)
  rw [squeeze_monomial]; split
  · exact mem_degreeLT.2 ((degree_monomial_le ..).trans_lt (Nat.cast_lt.2 (by nlinarith)))
  · exact zero_mem _

theorem isOper_squeeze (n n') : IsOper (Adm (τ := τ)) fun _ => squeeze n n' := .of_monomials (fun _ => LinearMap.isLinear _) fun k s => by
  simp only [← monomial_one_right_eq_X_pow, squeeze_monomial]
  rcases τ.𝒰.em fun i => k i % n < n' with h | h
  · refine (IsPoly.X_pow (n := fun i => k i % n + n' * (k i / n)) ((s.add (s.mul n')).mono (.of_forall fun i => ?_))).congr (h.mono fun i h => ?_)
    · exact add_le_add (Nat.mod_le ..) (Nat.mul_le_mul_left _ (Nat.div_le_self ..))
    · simp [h, monomial_one_right_eq_X_pow]
  · exact IsPoly.zero.congr (h.mono fun i h => by simp only [h, ↓reduceIte])

section
variable [Ranked L] {Q Q' R : Width τ} [Q.Linear] [Q'.Linear] [R.Linear] {𝒜 : Acts Q Adm L} {𝒜' : Acts Q' Adm L} {ℬ : Acts R Adm L}
  (c : 𝒜.Coarser ℬ n) (c' : 𝒜'.Coarser ℬ n') (l : n' ≤ n)
include c c' l

omit [Q.Linear] [Q'.Linear] in
theorem rk_ker_squeeze : rk (ℬ.oper Unit Unit fun _ => squeeze n n').ker ≤ 1 - n' / n := by
  have pos : (0 : ℝ) < n := mod_cast c.pos
  have r : R.Ratio (fun i => n' * Q i) (n' / n) := tendsto_const_nhds.congr' <| c.width.mono fun i e => by
    have := Q.pos i
    simp only [e, Nat.cast_mul]; field_simp
  have : ℬ.polys Unit (n' / n) ≤ (ℬ.oper Unit Unit fun _ => squeeze n n').range := fun x m => by
    refine Lin.Map.mem_image.2 ⟨ℬ.oper Unit Unit (fun _ => squeeze n' n) x, trivial, ?_⟩
    rw [ℬ.oper_oper_on (isOper_squeeze ..) (isOper_squeeze ..) m r (c.ratio Q.ratio_self) (.of_forall fun _ _ => degree_squeeze) (by simp)]
    simp [squeeze_squeeze c'.pos l]
  have h := rk_mono this
  have k := (ℬ.oper Unit Unit fun _ => squeeze n n').rk_ker_add_range
  rw [ℬ.rk_polys (by positivity) (by simpa [div_le_one pos])] at h
  simp only [Nat.card_unique, Nat.cast_one] at k; linarith

theorem excess_squeeze_le (s : Shape) (y : Qbar) :
    exc ((ℬ.oper Unit Unit fun _ => squeeze n n').image (𝒜.kernel Unit s.v y s.ε)) (𝒜'.kernel Unit s.v y s.ε) ≤ 1 - n' / n := by
  have pos : (0 : ℝ) < n := mod_cast c.pos
  have le : (n' / n : ℝ) ≤ 1 := by simpa [div_le_one pos]
  have v := s.nonneg.trans s.le
  have w := (c.width.and c'.width).mono fun i h => h.1.symm.trans h.2
  have monic {m t} (q : IsMonic Adm Q m t) : IsMonic Adm Q' m (t * (n' / n)) := ⟨q.1, q.2, q.3, (q.4.mul_const _).congr' <| w.mono fun i e => by
    have := Q.pos i; have := Q'.pos i
    have e : (n : ℝ) * Q i = n' * Q' i := mod_cast e
    field_simp; linear_combination -(m i).natDegree * e⟩
  set T := ℬ.oper Unit Unit fun _ => squeeze n n'
  have comm {m t} (q : IsMonic Adm Q m t) (x) : T (𝒜.rem Unit m x) = 𝒜'.rem Unit m (T x) := by
    rw [c.rem_eq q, c'.rem_eq (monic q), ℬ.oper_rem (isOper_squeeze ..) (c.isMonic q), Acts.rem,
      ℬ.oper_oper_on (κ := Unit) (κ' := Unit) (v := 1) (c'.isMonic (monic q)).rem (isOper_squeeze ..) (by simp [ℬ.polys_eq_top]) (c.ratio Q.ratio_self) (c.ratio Q.ratio_self)
        (.of_forall fun _ _ d => (degree_squeeze d).trans_le (Nat.cast_le.2 (Nat.mul_le_mul_right _ l))) (by simp)]
    exact ℬ.oper_ext fun i => squeeze_rem c.pos (q.monic i)
  have pw (y) : Powers (Adm (τ := τ)) y := fun _ => .pow y
  have q := IsMonic.root (Q := Q) (pw y) s.nonneg
  have q' := IsMonic.root (Q := Q') (pw y) s.nonneg
  rw [𝒜.kernel_eq (pw y) s.nonneg, 𝒜'.kernel_eq (pw y) s.nonneg]
  have a : T.image (𝒜.multiples Unit s.v (Q.root y s.ε)) ≤ 𝒜'.multiples Unit s.v (Q.root y s.ε) := Lin.Map.image_le_iff.2 fun x m => by
    have q₀ := IsMonic.root (Q := Q) (pw 0) v
    refine Lin.Map.mem_preimage.2 (mem_inf.2 ⟨?_, ?_⟩)
    · rw [← 𝒜.rem_of_mem q₀ (mem_inf.1 m).1, comm q₀]
      exact 𝒜'.polys_mono (mul_le_of_le_one_right v le) (𝒜'.rem_mem_polys (monic q₀) _)
    · have : 𝒜.rem Unit (Q.root y s.ε) x = 0 := by simpa using (mem_inf.1 m).2
      simp [← comm q, this]
  have b : 𝒜'.multiples Unit s.v (Q'.root y s.ε) ≤ 𝒜'.multiples Unit s.v (Q.root y s.ε) := inf_le_inf_left _ fun x m => by
    have : 𝒜'.rem Unit (Q'.root y s.ε) x = 0 := by simpa using m
    have d : ∀ᶠ i in τ.𝒰, Q.root y s.ε i ∣ Q'.root y s.ε i := w.mono fun i e => pow_dvd_pow _ <| Nat.floor_mono <|
      mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.le_of_mul_le_mul_left (e.trans_le (Nat.mul_le_mul_right _ l)) c.pos)) s.nonneg
    simp [← 𝒜'.rem_rem (monic q) q' d x, this]
  grw [a, excess_of_ge₂ b, 𝒜'.rk_multiples (monic q) ((mul_le_of_le_one_right s.nonneg le).trans s.le) s.le_card, 𝒜'.rk_multiples q' s.le s.le_card]
  nlinarith [s.le, s.le_one]

end

variable [World L] {W : AllFields τ L} (Λ : Planes.Levels W)

def explicit (l : ℝ) (s : Shape) (y : Qbar) : L.Sub Unit := (Λ.frame l).kernel Unit s.v y s.ε

@[simp] theorem rk_explicit (l s y) : rk (explicit Λ l s y) = s.v - s.ε := Acts.rk_kernel _ (fun _ => .pow y) s.nonneg s.le s.le_card

def coords {L : Lin} (E : ι → L.Sub Unit) : L.Sub ι := (pi E).reindex (.prodPUnit ι)

@[simp] theorem mem_coords {L : Lin} {E : ι → L.Sub Unit} {x} : x ∈ coords E ↔ ∀ i, (fun _ => x i) ∈ E i := by simp [coords]

theorem rk_inf_le_level {l l' : ℝ} (p : 0 < l) (p' : 0 < n') (le : n' ≤ n) (e : n * l = n' * l') {X : L.Sub ι} (o : On Λ.sitesᶜ X) (s : ι → Shape)
    (y : ι → Qbar) : rk ((coords fun i => explicit Λ l (s i) (y i)) ⊓ X) ≤
      rk ((coords fun i => explicit Λ l' (s i) (y i)) ⊓ X) + 2 * Nat.card ι * (1 - n' / n) := by
  have := Fintype.ofFinite ι
  have pos := p'.trans_le le
  have c := Λ.coarser p pos
  have c' := Λ.coarser (pos_of_mul_pos_right (e ▸ by positivity : 0 < n' * l') n'.cast_nonneg) p'
  rw [← e] at c'
  set T := (Λ.frame (n * l)).oper Unit Unit fun _ => squeeze n n'
  set E := coords fun i => explicit Λ l (s i) (y i)
  set E' := coords fun i => explicit Λ l' (s i) (y i)
  set E'' := coords fun i => T.image (explicit Λ l (s i) (y i))
  have dg (x i) : diag ι T x i = T (fun _ => x i) () := by simp [diag]
  have a : (diag ι T).image (E ⊓ X) ≤ E'' ⊓ X := Lin.Map.image_le_iff.2 fun x m => by
    obtain ⟨k, m⟩ := mem_inf.1 m
    have h := mem_right.1 (Acts.oper_mem_right (κ := Unit) (κ' := Unit) _ (isOper_squeeze n n')
      ((Λ.frame (n * l)).stable (Λ.sites_frame _ ▸ o)) (x := fun i => x i.2) (mem_right.2 fun _ => m)) ()
    refine Lin.Map.mem_preimage.2 (mem_inf.2 ⟨mem_coords.2 fun i => Lin.Map.mem_image.2 ⟨_, mem_coords.1 k i, by simp [dg]⟩, ?_⟩)
    convert h; simp [dg, T]
  have b : rk (E ⊓ X ⊓ (diag ι T).ker) ≤ Nat.card ι * (1 - n' / n) := by
    grw [← rk_ker_squeeze c c' le, ← rk_pow]
    exact rk_mono (inf_le_right.trans fun x m => by simpa [funext_iff, dg, Unique.forall_iff] using m)
  have k : exc E'' E' ≤ Nat.card ι * (1 - n' / n) := by
    simpa [E', E'', coords, explicit, -Finset.sum_sub_distrib] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => excess_squeeze_le c c' le (s i) (y i)
  linarith [(diag ι T).rk_exact (E ⊓ X), rk_mono a, rk_le_rk_add_excess (E'' ⊓ X) (E' ⊓ X), excess_inf_inf E'' X E' X, excess_self₃ X]

end RankTwoForms.Points.Levels
