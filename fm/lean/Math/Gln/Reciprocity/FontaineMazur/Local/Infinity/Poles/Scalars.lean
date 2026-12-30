import Gln.Reciprocity.FontaineMazur.Local.Infinity.Poles.TateTwistBoxes
import Gln.Reciprocity.FontaineMazur.Local.Transport.Shrinking

noncomputable section

open Real Filter MeasureTheory NumberField CatZeroCone EuclideanCone FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale FontaineMazurTheory.Boxes FontaineMazurTheory.Local.Lattice
open FontaineMazurTheory.Character (IsGoodFrobenius)
open FontaineMazurTheory.Traces (Points logRange)
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Infinity.Poles

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} {T : Tower K Ω G} {B : Base} {ι : Type} [Fintype ι] [DecidableEq ι] {V : Rep T B ι} {bad : Finset ℕ}

open Generation (meanScale)

variable {I : Type} {S : Scale I} {n N : I → ℕ} {r l u : I → ℝ}

variable (B) in
theorem algebraMap_injective : Function.Injective (algebraMap (𝓞 B.E) B.Adic) :=
  (injective_iff_map_eq_zero _).2 fun _ => not_imp_not.1 (Transport.algebraMap_ne_zero B)

theorem norm_emb_natCast_mul (k : ℕ) (a : 𝓞 B.E) : ‖B.emb (k * a)‖ = k * ‖B.emb a‖ := by
  rw [← nsmul_eq_mul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, _root_.norm_smul, Real.norm_natCast]

theorem exp_mul_log_two (n : ℕ) : exp (n * log 2) = (2 ^ n : ℕ) := by simp [exp_nat_mul, exp_log]

theorem val_le {n : ℕ} (k : Ball n) : (k.val : ℝ) ≤ exp (n * log 2) := by rw [exp_mul_log_two]; exact mod_cast k.val_le

theorem isAlmostHom_smul {A M : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (M i)] {f : ∀ i, A i → ℕ}
    (h : S.IsAlmostHom fun i x => (f i x : ℤ)) (b : ∀ i, M i) : S.IsAlmostHom fun i x => f i x • b i := by
  simpa only [zmultiplesHom_apply, natCast_zsmul] using (isAlmostHom fun i => zmultiplesHom _ (b i)).comp h

variable (B ι) in
def scalar (n N : ℕ) (k : Ball n) : Reg ι (Res B N) 1 := k.val • (1, 0)

variable (B ι S n N) in
theorem isAlmostHom_scalar : S.IsAlmostHom fun i => scalar B ι (n i) (N i) := isAlmostHom_smul (isAlmostHom_val _) _

theorem traceOf_scalar {n N : ℕ} (a : Matrix ι ι (Res B N)) (k : Ball n) : traceOf a (scalar B ι n N k) = k.val • (a.trace, 0) := by
  rw [scalar, map_nsmul]; simp only [traceOf_apply, mul_one]

theorem sub_mod_mul {t : B.Adic} {p : ℕ} {a : 𝓞 B.E} (h : t * p = algebraMap _ _ a) (N k : ℕ) :
    (k : Res B N) * Ideal.Quotient.mk _ t - ((k % p : ℕ) : Res B N) * Ideal.Quotient.mk _ t = residue B N ((k / p : ℕ) * a) := by
  nth_rw 1 [← Nat.div_add_mod k p]
  simp only [residue, RingHom.comp_apply, map_mul, ← h, map_natCast, Nat.cast_add, Nat.cast_mul]; ring

theorem IsTwist.exists_trace (h : IsTwist V bad) : ∃ C : ℝ, ∀ {p φ} (i : ℕ), IsGoodFrobenius bad p φ → φ ^ i ∈ V.sub → ∃ a : 𝓞 B.E,
    (V.adic (φ ^ i)).trace * p ^ i = algebraMap _ _ a ∧ ‖B.emb a‖ ≤ exp (C + |V.β + 1| * (i * log p)) := by
  refine h.traces.imp fun C h p φ i good mem => (h p φ i good mem).imp fun a => And.imp_right fun le => le.trans ?_
  rw [exp_add]; gcongr; exacts [by linarith [add_one_le_exp C], le_abs_self _]

theorem HasDenominator.mono {γ ν ν'} (h : HasDenominator V γ ν) (le : ν' ≤ ν) : HasDenominator V γ ν' :=
  fun d pos b e => (exp_le_exp.2 le).trans (h d pos b e)

theorem exists_integer {γ} {p : ℕ} {a : 𝓞 B.E} (hp : p.Prime) (eq : (V.adic γ).trace * p = algebraMap _ _ a) (h : ¬HasDenominator V γ (log p)) :
    ∃ b : 𝓞 B.E, (V.adic γ).trace = algebraMap _ _ b ∧ ‖B.emb b‖ ≤ ‖B.emb a‖ := by
  simp only [HasDenominator, exp_log (Nat.cast_pos.2 hp.pos), not_forall, not_le, Nat.cast_lt] at h
  obtain ⟨d, pos, b, e, lt⟩ := h
  obtain ⟨x, y, one⟩ := (Nat.coprime_of_lt_prime pos.ne' lt hp).cast (R := 𝓞 B.E)
  have int : (V.adic γ).trace = algebraMap _ _ (x * a + y * b) := by
    have := congrArg (algebraMap _ B.Adic) one
    simp only [map_add, map_mul, map_natCast, map_one, ← eq, ← e] at this ⊢
    linear_combination -(V.adic γ).trace * this
  refine ⟨_, int, (le_mul_of_one_le_left (_root_.norm_nonneg _) (Nat.one_le_cast.2 hp.pos)).trans_eq ?_⟩
  rw [← norm_emb_natCast_mul, algebraMap_injective B (a₁ := p * _) (a₂ := a) (by rw [map_mul, ← int, ← eq, map_natCast, mul_comm])]

variable (V) in
structure HasRoom (n N : ℕ) (r : ℝ) : Prop where
  le_radius : (3 + |V.β + 1|) * (n * log 2) ≤ r
  le_level : r + n * log 2 ≤ N * log 2
  share : 1 ≤ (1 + N * B.unit) * (exists_share T (isOpen_sub V)).choose

theorem HasRoom.mem {n N r} (h : HasRoom V n N r) : r ∈ Set.Icc 0 (N * log 2) :=
  ⟨h.le_radius.trans' (by positivity), h.le_level.trans' (le_add_of_nonneg_right (by positivity))⟩

theorem small_numerator (room : ∀ i, HasRoom V (n i) (N i) (r i)) (hl : ∀ i, l i ≤ n i * log 2) {q : I → ℝ} (near : S.Small fun i => |q i - l i|)
    (C : ℝ) : S.Small fun i => (3 * n i : ℕ) * log 2 + (C + |V.β + 1| * q i) - r i :=
  ((S.small_const C).add (near.const_mul |V.β + 1|)).mono fun i => by
    push_cast; nlinarith [(room i).le_radius, abs_nonneg (V.β + 1), le_abs_self (q i - l i), hl i]

theorem norm_mul_le_exp {n k : ℕ} (le : k ≤ 2 ^ n) {a : 𝓞 B.E} {e : ℝ} (h : ‖B.emb a‖ ≤ exp e) : ‖B.emb (k * a)‖ ≤ exp (n * log 2 + e) := by
  rw [norm_emb_natCast_mul, exp_add, exp_mul_log_two]; gcongr

theorem IsOver.bounded {P : PrimeDepths Λ} {p d} (h : IsOver P S p d u l) [len : IsLength S n] (hl : ∀ i, l i ≤ n i * log 2) : S.Bounded fun i => log (p i) :=
  (h.near.bounded.add (len.1.const_mul (log 2))).mono fun i => by linarith [hl i, le_abs_self (log (p i) - l i)]

variable [Registers G] {β : I → G.points.Pairing} [∀ i, (β i).IsLocal] [len : IsLength S n] [IsLength S N]
  (room : ∀ i, HasRoom V (n i) (N i) (r i)) (hl : ∀ i, l i ∈ Set.Icc 0 (n i * log 2))

variable (S n l) in
structure IsPole (V : Rep T B ι) (bad : Finset ℕ) (p j : I → ℕ) (φ : I → Gal(Ω/ℚ)) (ν : I → ℝ) : Prop where
  good : ∀ i, IsGoodFrobenius bad (p i) (φ i)
  pos : ∀ i, 0 < j i
  mem : ∀ i, φ i ^ j i ∈ V.sub
  near : S.Small fun i => |j i * log (p i) - l i|
  le : ∀ i, ν i ≤ n i * log 2
  denominator : ∀ i, HasDenominator V (φ i ^ j i) (ν i)

include room hl

theorem IsPole.dim_le {p j φ ν} (h : IsPole S n l V bad p j φ ν) (twist : IsTwist V bad) (E : Elements S (P := fun _ => G.points) β) :
    E.dim ((ballGroup B N r E).comap (E.inducedElementHom fun i (k : Ball (n i)) => k.val • ((reduced V (N i) (φ i ^ j i)).trace, 0))) ≤
      E.value fun i => n i * log 2 - ν i := by
  obtain ⟨C, traces⟩ := twist.exists_trace
  choose a eq size using fun i => traces (j i) (h.good i) (h.mem i)
  choose z hz ez using fun i (z : ball B (N i) (r i)) => exists_of_mem_ball z.2
  let b i : Digit (Res B (N i)) 1 := ((reduced V (N i) (φ i ^ j i)).trace, 0)
  let X i := Fin ⌈exp (ν i)⌉₊ × ball B (N i) (r i)
  have D := represents_ball G B S N r
  have ne i : Nonempty (X i) := ⟨⟨0, Nat.ceil_pos.2 (exp_pos _)⟩, (D.approx.nonempty i).to_subtype.some⟩
  have lt i (x : X i) : x.1.1 < 2 ^ n i := x.1.2.trans_le (Nat.ceil_le.2 (by rw [← exp_mul_log_two]; exact exp_le_exp.2 (h.le i)))
  let Z i (x : X i) := x.1.1 • b i + x.2
  let g i (x : X i) : 𝓞 B.E := x.1.1 * a i + (p i ^ j i : ℕ) * z i x.2
  have inj i (x y : X i) (e : g i x = g i y) : x = y := by
    have Q : ((p i ^ j i : ℕ) : 𝓞 B.E) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (h.good i).prime.ne_zero)
    have le (x y : X i) (e : g i x = g i y) : x.1.1 ≤ y.1.1 := not_lt.1 fun lt =>
      (Nat.lt_ceil.1 ((Nat.sub_le ..).trans_lt x.1.2)).not_ge <| h.denominator i _ (Nat.sub_pos_of_lt lt) (z i y.2 - z i x.2) <|
        mul_right_cancel₀ (Transport.algebraMap_ne_zero B Q) <| by
          have := congrArg (algebraMap _ B.Adic) e
          simp only [g, map_add, map_sub, map_mul, map_pow, map_natCast, ← eq, Nat.cast_sub lt.le, Nat.cast_pow] at this ⊢
          linear_combination this
    have fst := (le x y e).antisymm (le y x e.symm)
    simp only [g, fst, add_right_inj, mul_right_inj' Q] at e
    exact Prod.ext (Fin.ext fst) (Subtype.ext (by rw [ez, ez, e]))
  have res i x : residue B (N i) (g i x) = (Z i x).1 * p i ^ j i := by
    simp only [g, Z, b, ez, Prod.fst_add, Prod.smul_fst, trace_reduced, residue, RingHom.comp_apply, map_add, map_mul, ← eq]
    simp; ring
  have sized : Sized S (fun i _ => N i * log 2) fun i x => B.emb (g i x) := by
    refine ((sized_of_small (f := fun i (x : X i) => B.emb (x.1.1 * a i)) (small_numerator room (fun i => (hl i).2) h.near C) fun i x w => ?_).sub
      (sized_of_small (f := fun i (x : X i) => -B.emb ((p i ^ j i : ℕ) * z i x.2)) h.near fun i x w => ?_)).of_eq (by simp [g])
    · grw [norm_le_pi_norm, norm_mul_le_exp (n := 3 * n i) ((lt i x).le.trans (by gcongr <;> omega)) (size i), exp_le_exp]
      linarith [(room i).mem.2]
    · grw [norm_le_pi_norm, norm_neg, norm_emb_natCast_mul, hz, le_exp_log (p i ^ j i : ℕ), ← exp_add, exp_le_exp, ← le_abs_self, Nat.cast_pow, log_pow]
      linarith [(room i).le_level, (hl i).2]
  have few : S.HasSmallRange fun i x => g i x - g i ((Z i).invFun (Z i x)) := by
    refine Sized.fewValues_of_dvd (m := N) ((sized.sub (sized.comp _)).of_eq fun _ _ => (map_sub ..).symm) (fun i x => (residue_mem_power le_rfl).1 ?_)
      (isShape fun i => ⟨by positivity, le_rfl⟩).upper
    rw [map_sub, res, res, Function.invFun_eq (f := Z i) ⟨x, rfl⟩, sub_self]; exact zero_mem _
  have determines : S.Determines Z fun _ x => x := ⟨_, _, few, fun i x y e e' => inj i x y (by simpa only [e', sub_left_inj] using e)⟩
  have f := isAlmostHom_smul (S := S) (isAlmostHom_val fun i => 2 ^ n i) b
  have ψ := (f.comp isAlmostHom_fst).add isAlmostHom_snd
  have both := (represents_neg (A := fun i => Ball (n i))).sum D
  have image := (both.approx.image ψ).represents (P := fun _ => G.points)
  have := D.isCrudeSubgroup; have := image.isCrudeSubgroup
  have count := (E.value_le determines.logRange_le).trans <| (E.value_le (within_of_mem (f := Z) fun i x => by
    exact ⟨(x.1.1, x.2), ⟨trivial, x.2.2⟩, by simp only [Z, ZMod.val_cast_of_lt (lt i x)]⟩).logRange_le).trans (image.dim_group E).ge
  have low : (E.value fun i => ν i + log (ball B (N i) (r i)).ncard) ≤ E.value fun i => logRange fun x : X i => x := E.value_mono fun i => by
    have pos : (0 : ℝ) < (ball B (N i) (r i)).ncard := Nat.cast_pos.2 (D.approx.nonempty i).ncard_pos
    nth_rw 1 [← log_exp (ν i), ← log_mul (exp_ne_zero _) pos.ne']
    exact log_le_log (by positivity) (by simp [X]; gcongr; exact Nat.le_ceil _)
  set F := E.inducedElementHom fun i (k : Ball (n i)) => k.val • b i
  have sup := (low.trans count).trans <| E.dim_mono (X' := F.range ⊔ ballGroup B N r E) <| by
    rw [both.group_image E ψ image, E.group_sum]
    rintro _ ⟨x, m, rfl⟩
    rw [E.almostHomMap_add (f.comp isAlmostHom_fst) isAlmostHom_snd, ← E.inducedElementHom_comp f isAlmostHom_fst, E.almostHomMap_snd]
    exact AddSubgroup.add_mem_sup ⟨_, rfl⟩ m.2
  have rank := E.rank_add_dim_ker F
  simp only [Elements.rank, Elements.entropy, log_card_ball] at rank
  rw [E.value_add, ← D.dim_group E] at sup
  rw [E.dim_comap, E.value_sub]
  linarith [E.dim_sup_add_dim_inf F.range (ballGroup B N r E)]

namespace Settings

variable [Nonempty ι] (F : Settings V bad)

theorem ideal_le (𝔞 : Ideals G T.primes) (E : Elements S (P := fun _ => G.points) β) :
    ∀ z ∈ E.group fun i => 𝔞.ideal (3 * n i) (u i) (l i),
      E.inducedElementHom (fun i => scalar B ι (3 * n i) (N i)) z ∈ E.group fun i => F.box (N i) (r i) (u i + l i) (u i) := by
  have hl' i : l i ∈ Set.Icc 0 ((3 * n i : ℕ) * log 2) := ⟨(hl i).1, by push_cast; linarith [(hl i).1, (hl i).2]⟩
  obtain ⟨sharp, -, low⟩ := 𝔞.ideal_box (S := S) u IsLength.bounded hl'
  refine F.generate (fun i => (room i).mem) (fun i => le_add_of_nonneg_right (hl i).1) sharp low (isAlmostHom_scalar ..) (fun {J S' p v d} o place ov E z m => ?_) E
  simp only [add_sub_cancel_left] at ov
  have := o.length n; have := o.length N
  have _ j : NeZero (T.prime (v j)) := ⟨(ov.prime j).ne_zero⟩
  obtain ⟨C, traces⟩ := F.twist.exists_trace
  choose a eq size using fun j => traces 1 (place j).frobenius (by simpa using (place j).mem)
  simp only [pow_one, Nat.cast_one, one_mul, traceOf_scalar] at eq size ⊢
  refine almostHomMap_mem_of_dvd (isAlmostHom_smul (isAlmostHom_val _) _) (represents_ball ..) (ov.bounded fun j => (hl (p j)).2) (isAlmostHom_val _)
    (fun j => ((reduced V _ (T.gal (T.sheet (v j)))).trace, 0)) ?_ E (𝔞.ideal_dvd IsLength.bounded (fun j => hl' (p j)) ov E z m)
  exact (within_ball (small_numerator (fun j => room (p j)) (fun j => (hl (p j)).2) ov.near C) fun j (k : Ball (3 * n (p j))) =>
    norm_mul_le_exp ((Nat.div_le_self _ (T.prime (v j))).trans k.val_le) (size j)).of_eq fun j k => ext_fst <| by
      simpa only [Prod.fst_sub, Prod.smul_fst, nsmul_eq_mul (α := Res B _), trace_reduced] using (sub_mod_mul (eq j) _ k.val).symm

def scalars (β : G.points.Pairing) (n N : ℕ) (r u l : ℝ) : ℝ :=
  β.pair (G.points.graphOf (scalar B ι n N)) (G.points.sum (G.points.neg _) (F.box N r (u + l) u))

theorem value_scalars (E : Elements S (P := fun _ => G.points) β) : (E.value fun i => F.scalars (β i) (n i) (N i) (r i) (u i) (l i)) =
    E.dim ((E.group fun i => F.box (N i) (r i) (u i + l i) (u i)).comap (E.inducedElementHom fun i => scalar B ι (n i) (N i))) :=
  (dim_comap_almostHomMap (isAlmostHom_scalar ..) (F.sharp S (fun i => (room i).mem) fun i => le_add_of_nonneg_right (hl i).1).1 E).symm

variable (u)

theorem le_scalars (none : ∀ i v, F.IsPlace (N i) (l i) v → ¬HasDenominator V (T.gal (T.sheet v)) (log (T.prime v))) :
    S.Small fun i => n i * log 2 - F.scalars G.points.innerPairing (n i) (N i) (r i) (u i) (l i) := by
  refine small_of_elements (fun _ => G.points.innerPairing) fun E => ?_
  rw [E.value_sub, F.value_scalars room hl, (AddSubgroup.eq_top_iff' (.comap ..)).2 fun z => ?_]
  · simp only [E.dim_top, Elements.entropy, log_card_ball, sub_self, le_rfl]
  refine F.generate (fun i => (room i).mem) (fun i => le_add_of_nonneg_right (hl i).1) (sharp_neg (P := fun _ => G.points)) (isLow_of_zero fun _ => htLE_neg)
    (isAlmostHom_scalar ..) (fun {J S' p v d} o place ov E z _ => ?_) E z (E.group_neg.ge trivial)
  simp only [add_sub_cancel_left] at ov place
  have := o.length n; have := o.length N
  obtain ⟨C, traces⟩ := F.twist.exists_trace
  choose a eq size using fun j => traces 1 (place j).frobenius (by simpa using (place j).mem)
  simp only [pow_one, Nat.cast_one, one_mul, traceOf_scalar] at eq size ⊢
  choose b int le using fun j => exists_integer (ov.prime j) (eq j) (none _ _ (place j))
  refine almostHomMap_mem_of_within (isAlmostHom_smul (isAlmostHom_val _) _) (represents_ball ..) ?_ E z
  exact (within_ball (small_numerator (fun j => room (p j)) (fun j => (hl (p j)).2) ov.near C) fun j (k : Ball (n (p j))) =>
    norm_mul_le_exp (k.val_le.trans (by gcongr <;> omega)) ((le j).trans (size j))).of_eq fun j k => ext_fst <| by
      simp only [Prod.smul_fst, nsmul_eq_mul (α := Res B _), trace_reduced, int, map_mul, map_natCast]; rfl

theorem scalars_le {p j φ ν} (h : IsPole S n l V bad p j φ ν) :
    S.Small fun i => F.scalars G.points.innerPairing (n i) (N i) (r i) (u i) (l i) - (n i * log 2 - ν i) := by
  obtain ⟨c0, large⟩ := (exists_share T (isOpen_sub V)).choose_spec
  let A i := {v | T.prime v = p i ∧ ∃ γ ∈ V.sub, (F.level (N i)).res (T.gal (T.sheet v)) = (F.level (N i)).res (γ * φ i * γ⁻¹)}
  replace large i : _ ≤ volume.real (A i) := large _ (h.good i).prime (fun m => (h.good i).good (F.twist.ramified _ m)) (h.good i).isFrobenius
  have meas i : MeasurableSet (A i) := (T.measurable_prime (.singleton _)).inter <|
    measurable_res T _ (Set.toFinite {g | ∃ γ ∈ V.sub, g = (F.level (N i)).res (γ * φ i * γ⁻¹)}).measurableSet
  choose W _ C v fine fn _ total using fun i => exists_isFine (F.level (N i)) (w := (A i).indicator fun _ => exp (u i))
    (Set.indicator_nonneg fun _ _ => (exp_pos _).le) (measurable_const.indicator (meas i))
    ((integrableOn_const (ENNReal.toReal_pos_iff.1 (c0.trans_le (large i))).2.ne).integrable_indicator (meas i)) {p i}
    fun v ne => Finset.mem_singleton.2 (Set.mem_of_indicator_ne_zero ne).1
  simp only [integral_indicator_const _ (meas _), smul_eq_mul] at total
  have pos i : 0 < totalSize (C i).depth := total i ▸ mul_pos (c0.trans_le (large i)) (exp_pos _)
  have mem {i k w} (ne : (C i).fn k w ≠ 0) : w ∈ A i := Set.mem_of_indicator_ne_zero ((fn i ne).symm.trans_ne ne)
  have conj {i w} (m : w ∈ A i) : T.gal (T.sheet w) ^ j i ∈ V.sub ∧ (reduced V (N i) (T.gal (T.sheet w) ^ j i)).trace = (reduced V (N i) (φ i ^ j i)).trace := by
    obtain ⟨γ, hγ, e⟩ := m.2
    have hφ := V.sub.mul_mem hγ (h.mem i)
    refine (reduced_eq (V.sub.mul_mem hφ (inv_mem hγ)) (F.level_le (N i) ((Level.res_eq_one _).1 ?_))).imp_right fun e => ?_
    · rw [← conj_pow, map_mul, map_inv, map_pow, map_pow, e, inv_mul_cancel]
    · rw [e, reduced_mul hφ (inv_mem hγ), Matrix.trace_mul_comm, ← reduced_mul (inv_mem hγ) hφ, inv_mul_cancel_left]
  have o := liesOver_mean S (fun i => (C i).apart) pos
  have := o.length n; have := o.length N
  suffices (meanScale S (fun i => (C i).apart) pos).Small fun k =>
      F.scalars G.points.innerPairing (n k.1) (N k.1) (r k.1) (u k.1) (l k.1) - (n k.1 * log 2 - ν k.1) by
    simpa only [← Finset.sum_mul, sum_share (pos _), one_mul] using this.sum_mul
  refine small_of_elements (fun k : Σ i, W i => G.pairingAt ((1 : ℝ) • (C k.1).depth k.2)) fun E => ?_
  have := (F.sharp S (fun i => (room i).mem) fun i => le_add_of_nonneg_right (a := u i) (hl i).1).1.pull _ o.small
  have := (represents_ball G B S N r).isCrudeSubgroup.pull _ o.small
  rw [E.value_sub, sub_nonpos]
  have room' (k : Σ i, W i) := room k.1
  have hl' (k : Σ i, W i) := hl k.1
  have count := IsPole.dim_le room' hl' (p := fun k => p k.1) (j := fun k => j k.1) (φ := fun k => φ k.1) (ν := fun k => ν k.1)
    ⟨fun _ => h.good _, fun _ => h.pos _, fun _ => h.mem _, o.small h.near, fun _ => h.le _, fun _ => h.denominator _⟩ F.twist E
  have value := F.value_scalars room' hl' (u := fun k => u k.1) E
  refine le_trans ?_ (value.trans_le (le_trans ?_ count))
  · exact E.value_mono fun k => (Points.innerPairing_pair ..).trans_le (Points.Pairing.inner_le_pair ..)
  refine E.dim_mono fun z m => ?_
  rw [AddSubgroup.mem_comap] at m
  have := F.trace_mem (fun k => (room' k).mem) E <| F.congruent (x := u) (fun i => (room i).mem) (fun _ => le_rfl) (fun i => le_add_of_nonneg_right (hl i).1)
    fine h.pos (top := u) h.near (fun i k w ne => by
      rw [(mem ne).1, fn i ne, Set.indicator_of_mem (mem ne), add_sub_cancel_left]
      exact ⟨(h.good i).prime, (h.good i).good, (conj (mem ne)).1, le_rfl, le_rfl⟩) (small_of_nonpos (by simp))
    (fun i => by have := B.unit_pos; grw [total, ← large i, ← mul_assoc, ← (room i).share, one_mul]) one_pos E m
  rw [E.map_map (fun k => traceOf (reduced V _ (T.gal (T.sheet (v k.1 k.2)) ^ j k.1))) fun _ m => by simp [Matrix.trace_mul_comm m.1],
    E.map_almostHomMap (isAlmostHom_scalar ..)] at this
  simpa only [traceOf_scalar, (conj (mem ((fine _).mem _))).2, AddSubgroup.mem_comap] using this

theorem small_scalars (pole : HasPole V bad) :
    S.Small fun i => F.scalars G.points.innerPairing (n i) (N i) (r i) (u i) (l i) - (n i * log 2 - l i) := by
  have _ (q : I → Prop) := (liesOver_comap (S := S) (Subtype.val (p := q))).length n
  have _ (q : I → Prop) := (liesOver_comap (S := S) (Subtype.val (p := q))).length N
  let q i := ∃ v, F.IsPlace (N i) (l i) v ∧ HasDenominator V (T.gal (T.sheet v)) (log (T.prime v))
  refine small_of_cases q ?_ ?_
  · choose v place den using fun i : {i // q i} => i.2
    have near := ((((F.small_far S N).const_mul 3).add (S.small_const 3)).comap Subtype.val).mono fun i => (place i).near
    refine (near.add (F.scalars_le (u ·.1) (room ·.1) (hl ·.1) (j := fun _ => 1) (ν := fun i => min (log (T.prime (v i))) (l i))
      ⟨fun i => (place i).frobenius, fun _ => one_pos, fun i => by simpa using (place i).mem, by simpa using near,
        fun i => min_le_of_right_le (hl i).2, fun i => by simpa using (den i).mono (min_le_left _ (l i))⟩)).mono fun i => ?_
    grind
  obtain ⟨p, φ, c, L, good, c0, h⟩ := F.twist.exists_denominators pole
  choose j pos near mem den using fun i : {i // ¬q i} => h (l i) (hl i).1
  have c1 : 0 < min c 1 := by positivity
  have le := F.scalars_le (S := S.comap Subtype.val) (u ·.1) (room ·.1) (hl ·.1) (ν := fun i : {i // ¬q i} => min c 1 * l i - |L|)
    ⟨fun _ => good, pos, mem, (small_const _ L).mono near, fun i => by nlinarith [min_le_right c 1, abs_nonneg L, (hl i).1, (hl i).2],
      fun i => (den i).mono (by nlinarith [min_le_left c 1, le_abs_self L, (hl i).1])⟩ |>.add (small_const _ |L|)
  have ge := F.le_scalars (S := S.comap Subtype.val) (fun i : {i // ¬q i} => u i) (room ·.1) (hl ·.1) fun i v a b => i.2 ⟨v, a, b⟩
  have short : (S.comap Subtype.val).Small fun i : {i // ¬q i} => l i :=
    ((le.add ge).const_mul (min c 1)⁻¹).mono fun i => (le_inv_mul_iff₀ c1).2 (by linarith)
  exact (le.add short).mono fun i => by linarith [mul_nonneg c1.le (hl i).1]

end Settings

end FontaineMazurTheory.Local.Infinity.Poles
