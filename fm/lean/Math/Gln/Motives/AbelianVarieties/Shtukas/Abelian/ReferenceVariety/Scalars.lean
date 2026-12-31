import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Lemmas
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.GaloisLevels
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.TraceForm
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Vectors
import Gln.Motives.AbelianVarieties.Shtukas.Noise.IntegralMaps
import Gln.Motives.AbelianVarieties.Shtukas.Basic.ChangeOfIndex
import Gln.Motives.AbelianVarieties.Shtukas.FixedLattice.OrdinaryFrobenius

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Reference
open Filter Shtuka TensorProduct Speed

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {I : Index} {O : Type} [Ring O] [Algebra ℤ_[ℓ] O] {tr : O →ₗ[ℤ_[ℓ]] ℤ_[ℓ]}

theorem eq_zero_of_null {m : I → ℤ} (h : I.Moderate fun i => m i) (k : I.Null ℤ_[ℓ] fun i => (m i : ℤ_[ℓ])) :
    ∀ᶠ i in I.𝒰, m i = 0 := by
  obtain ⟨a, h⟩ := h
  have l : (1 : ℝ) < ℓ := mod_cast hℓ.out.one_lt
  filter_upwards [k _ (I.modulus_digits l (|a| + 1)),
    (I.hasSize_digits l (a := |a| + 1) (by positivity)).gt_of_sizeLE h (by linarith [le_abs_self a])] with i ⟨y, hy⟩ lt
  exact Int.eq_zero_of_abs_lt_dvd ((PadicInt.pow_p_dvd_int_iff _ _).1 ⟨y, hy.symm⟩) (mod_cast lt)

theorem isRat_of_negligible {x : ℤ_[ℓ]} (h : ∀ I : Index, ∃ d u : I → ℤ, (∀ i, 0 < d i) ∧ I.Negligible (fun i => d i) ∧
    I.Negligible (fun i => u i) ∧ I.Null ℤ_[ℓ] fun i => (d i : ℤ_[ℓ]) * x - u i) : IsRat x := by
  have l (n : ℕ) : (2 : ℤ) ^ n ≤ ℓ ^ n := mod_cast Nat.pow_le_pow_left hℓ.out.two_le n
  obtain ⟨N, k⟩ : ∃ N, ∀ n ≥ N, ∃ d u : ℤ, 0 < d ∧ 2 * (d ^ 2 + u ^ 2) < 2 ^ n ∧ (ℓ : ℤ_[ℓ]) ^ n ∣ d * x - u := by
    by_contra! no
    choose n le no using fun N => no (N + 1)
    let I : Index := .ofFilter atTop (fun i => n i) (fun i => mod_cast le_of_add_le_right (le i))
      (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono le (tendsto_add_atTop_nat 1)))
    obtain ⟨d, u, pos, hd, hu, z⟩ := h I
    obtain ⟨i, ⟨y, hy⟩, lt⟩ := ((z n ⟨1, .of_forall fun i => (one_mul _).ge⟩).and
      (((Index.SizeLE.add (hd.pow 2) (hu.pow 2)).const_mul 2).eventually_lt (Real.log_pos one_lt_two))).exists
    rw [Real.exp_mul, Real.exp_log two_pos] at lt
    exact no i (d i) (u i) (pos i) (by exact_mod_cast (lt_of_abs_lt lt).trans_eq (Real.rpow_natCast 2 (n i))) ⟨y, hy.symm⟩
  choose! d u pos lt dvd using k
  have same (n) (le : N ≤ n) : d N * u n = d n * u N := by
    induction n, le using Nat.le_induction with
    | base => rfl
    | succ n le ih =>
      have a := lt n le
      have b := (lt (n + 1) (by omega)).trans_eq (pow_succ _ _)
      have : d n * u (n + 1) - d (n + 1) * u n = 0 := by
        refine Int.eq_zero_of_abs_lt_dvd ((PadicInt.pow_p_dvd_int_iff (p := ℓ) n _).1 ?_) (lt_of_lt_of_le (abs_lt.2 ⟨?_, ?_⟩) (l n))
        · convert! ((dvd n le).mul_left (d (n + 1))).sub (((pow_dvd_pow _ n.le_succ).trans (dvd (n + 1) (by omega))).mul_left (d n)) using 1
          push_cast; ring
        · nlinarith [sq_nonneg (d n + u (n + 1)), sq_nonneg (d (n + 1) - u n), pow_pos (two_pos (α := ℤ)) n]
        · nlinarith [sq_nonneg (d n - u (n + 1)), sq_nonneg (d (n + 1) + u n), pow_pos (two_pos (α := ℤ)) n]
      exact mul_left_cancel₀ (pos n le).ne' (by linear_combination d N * this + d (n + 1) * ih)
  refine ⟨d N, u N, (pos N le_rfl).ne', sub_eq_zero.1 (by_contra fun ne => ?_)⟩
  have e := PadicInt.unitCoeff_spec ne
  generalize (d N * x - u N : ℤ_[ℓ]).valuation = k at e
  obtain ⟨n, le, big⟩ : ∃ n, N ≤ n ∧ k + k ≤ n := ⟨N + (k + k), by omega, by omega⟩
  have : (ℓ : ℤ) ^ n ≤ d n * ℓ ^ k := by
    refine Int.le_of_dvd (mul_pos (pos n le) ((pow_pos two_pos k).trans_le (l k)))
      ((PadicInt.pow_p_dvd_int_iff _ _).1 ((Units.dvd_mul_left (u := PadicInt.unitCoeff ne)).1 ?_))
    convert! (dvd n le).mul_left (d N) using 1
    have := congrArg (Int.cast : ℤ → ℤ_[ℓ]) (same n le)
    push_cast at this ⊢
    linear_combination this - d n * e
  have b : (ℓ : ℤ) ^ k * ℓ ^ k ≤ ℓ ^ n := by rw [← pow_add]; exact_mod_cast Nat.pow_le_pow_right hℓ.out.pos big
  nlinarith [lt n le, l n, sq_nonneg (d n - ℓ ^ k), sq_nonneg (u n), sq_nonneg (d n)]

theorem biTrace_galConj (V : GalRep ℤ_[ℓ] O) {σ : GalQ} (h : σ ∈ V.G) (b b' : O) :
    biTrace ℤ_[ℓ] (V.conj σ b) (V.conj σ b') = biTrace ℤ_[ℓ] b b' := by
  have : LinearMap.mulLeft ℤ_[ℓ] (V.conj σ b) * LinearMap.mulRight ℤ_[ℓ] (V.conj σ b') =
      V.conj σ * (LinearMap.mulLeft ℤ_[ℓ] b * LinearMap.mulRight ℤ_[ℓ] b') * V.conj σ⁻¹ := by ext; simp [mul_assoc]
  rw [biTrace, this, LinearMap.trace_mul_cycle, show V.conj σ⁻¹ * V.conj σ = 1 from V.conj_inv_comp h, one_mul, biTrace]

theorem galConj_pow (V : GalRep ℤ_[ℓ] O) {σ : GalQ} (h : σ ∈ V.G) (b : O) (n : ℕ) : V.conj σ b ^ n = V.conj σ (b ^ n) :=
  Units.conj_pow ⟨_, _, V.mul_inv h, V.inv_mul h⟩ b n

theorem casimir_biTrace [Module.Free ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] (t : IsTrace tr) {c : O ⊗[ℤ_[ℓ]] O} {m : ℤ}
    (h : ∀ z, contr O (formAt tr z) c = m • z) (b b' : O) (y : ℤ_[ℓ]) :
    contr ℤ_[ℓ] tr (mulL ℤ_[ℓ] O ℤ_[ℓ] ((LinearMap.mulRight ℤ_[ℓ] b).rTensor _ ((LinearMap.mulLeft ℤ_[ℓ] b').rTensor _
      (TensorProduct.assoc ℤ_[ℓ] O O ℤ_[ℓ] (c ⊗ₜ y))))) = y * (m * biTrace ℤ_[ℓ] b b') := by
  have (c : O ⊗[ℤ_[ℓ]] O) : ∃ f : Module.End ℤ_[ℓ] O, (∀ z, f z = contr O (formAt tr z) c) ∧
      contr ℤ_[ℓ] tr (mulL ℤ_[ℓ] O ℤ_[ℓ] ((LinearMap.mulRight ℤ_[ℓ] b).rTensor _ ((LinearMap.mulLeft ℤ_[ℓ] b').rTensor _
      (TensorProduct.assoc ℤ_[ℓ] O O ℤ_[ℓ] (c ⊗ₜ y))))) =
      y * LinearMap.trace _ _ (LinearMap.mulLeft ℤ_[ℓ] b * LinearMap.mulRight ℤ_[ℓ] b' * f) := by
    induction c using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp, by simp⟩
    | add c d a b =>
      obtain ⟨f, a, a'⟩ := a
      obtain ⟨g, b, b'⟩ := b
      exact ⟨f + g, by simp [a, b], by simp only [add_tmul, map_add, a', b', mul_add]⟩
    | tmul a a' =>
      refine ⟨(tr ∘ₗ .mulLeft _ a).smulRight a', fun _ => rfl, ?_⟩
      rw [show _ * _ * (tr ∘ₗ .mulLeft _ a).smulRight a' = (tr ∘ₗ .mulLeft _ a).smulRight (b * a' * b') by ext; simp [mul_assoc]]
      simp [mul_assoc, t.comm b', mul_comm y]
  obtain ⟨f, a, e⟩ := this c
  rw [e, show f = m • 1 from LinearMap.ext fun z => (a z).trans (h z), mul_smul_comm, mul_one, map_zsmul, zsmul_eq_mul, biTrace]

variable (W : HeightedPlaceSystem) {V : I → GalRep ℤ_[ℓ] O} {v : I → AlgebraicPrime}

theorem exists_place (s : Shtuka.Small V tr) (hp : ∀ i, (v i).p.Prime) (g : Good V fun i => (v i).p)
    (m : ∀ i, (v i).frob ∈ (V i).G) {P} (h : HoldsAtPlacesOverPrimeSequence W V (fun i => (v i).p) P) :
    ∃ ω, P ω ∧ ∀ᶠ i in I.𝒰, ∃ σ ∈ (V i).G, (V i).ρ (W.frob (ω i)) = (V i).conj σ ((V i).ρ (v i).frob) := by
  have o (i) : IsOpen ((V i).G : Set GalQ) := Subgroup.isOpen_of_mem_nhds _ (((V i).cont 0).mono fun _ h => h.1)
  have prob (i : I) := W.isProbability_anchored (v := .of (v i)) (o i) (.inr (hp i))
  have f : ∀ᶠ i in I.𝒰, (Spot.of (v i)).frob ∈ (V i).G := g.notMem.mono fun i n =>
    ((V i).isFrob_mem n (AlgebraicPrime.isFrob_frob (hp i)) (by
      have : (Spot.of (v i)).pri.IsFrob (Spot.of (v i)).frob := (AlgebraicPrime.isFrob_frob (by simpa using hp i)).conj _
      rwa [Spot.prime_of₂] at this)).1 (m i)
  obtain ⟨ω, p, a, -⟩ := ((HoldsAtPlacesOverPrimeSequence.anchored (v := fun i => .of (v i)) h (.of_forall o) (.of_forall fun _ => le_rfl) s.degree f).and
    (nearly_anchored (v := fun i => .of (v i)) W g (.of_forall o) (.of_forall fun _ => le_rfl) f)).exists
  refine ⟨ω, p, ?_⟩
  filter_upwards [a.mem, a.pri, g.notMem] with i x y z
  exact ⟨_, x, ((V i).anchored_frob (hp i) z x (m i) (by simpa using y)).2.2⟩

variable [W.HasShtukas] [StateTheory] [ElementFunctorNoiseTheory] [HeightAverageLaws]

omit [W.HasShtukas] [ElementFunctorNoiseTheory] in
theorem low_β : W.LowLattice (fun _ : I => W.β ℤ_[ℓ]) 1 := lowLattice_β W _ _

include W

theorem trace_pow_negligible (s : Shtuka.Small V tr) (hp : ∀ i, (v i).p.Prime) (g : Good V fun i => (v i).p)
    (m : ∀ i, (v i).frob ∈ (V i).G) {j : I → ℕ} {x : I → ℝ} {a : ℝ} (mod : I.Moderate fun i => ((v i).p : ℝ) ^ j i)
    (hx : I.Admissible x) (a0 : 0 ≤ a) (h : SmallOn V tr (fun i => ((v i).p : ℝ) ^ j i * x i) a) :
    ∃ d u : I → ℤ, (∀ i, 0 < d i) ∧ I.Negligible (fun i => d i) ∧ I.SizeLE (fun i => u i) a ∧
      I.Null ℤ_[ℓ] fun i => (d i : ℤ_[ℓ]) * tr ((V i).ρ (v i).frob ^ j i) - u i := by
  have := s.free
  have := s.finite
  have F := HeightedPlaceSystem.HasShtukas.facts s (fun _ => one_pos) (low_β W)
  have st : I.HasSize ((1 : I → ℝ) / 1) 0 := Index.HasSize.one.cast (by simp) rfl
  obtain ⟨ω, ⟨b, l⟩, e⟩ := exists_place W s hp g m ((F.form tr _ j x 1 a g mod hx a0 h st.sizeLE).and
    (.of_nearly (nearly_isLattice F.low (fun _ => one_pos) st _)))
  obtain ⟨d, u, pos, hd, hu, z⟩ := (Fibre.vec_β_iff (x := fun i => tr ((V i).ρ (W.frob (ω i)) ^ j i))).1
    ((b.comp ((W.generic_finer _).bdd F.unit) (Fibre.isLattice_β _) l (Fibre.isLattice_β _)).cast (fun _ _ => by simp [mul_comm]) (zero_add a).le)
  refine ⟨d, u, pos, (Index.HasSize.sizeLE hd).of_le (.of_forall fun _ => le_rfl), hu, fun n hn => ?_⟩
  filter_upwards [z n hn, e] with i z ⟨σ, m, e⟩
  rwa [e, galConj_pow _ m, (V i).tr_conj s.toIsTrace m] at z

theorem isRat_biTrace {V : GalRep ℤ_[ℓ] O} {v : AlgebraicPrime} (s : ∀ I : Index, Shtuka.Small (fun _ : I => V) tr)
    [Module.Free ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] (t : IsTrace tr) (hp : v.p.Prime) (hS : v.p ∉ V.S) (mem : v.frob ∈ V.G)
    (j k : ℕ) : IsRat (biTrace ℤ_[ℓ] (V.ρ v.frob ^ j) (V.ρ v.frob ^ k)) := by
  obtain ⟨c, m, m0, hc⟩ := t.exists_casimir
  suffices IsRat (m * biTrace ℤ_[ℓ] (V.ρ v.frob ^ j) (V.ρ v.frob ^ k)) from
    let ⟨a, b, a0, e⟩ := this; ⟨a * m, b, mul_ne_zero a0 m0, by rw [← e, Int.cast_mul, mul_assoc]⟩
  refine isRat_of_negligible fun I => ?_
  have F := HeightedPlaceSystem.HasShtukas.facts (s I) (fun _ => one_pos) (low_β W)
  have F' := HeightedPlaceSystem.HasShtukas.facts (s I) (fun _ => one_pos) F.low
  have st : I.HasSize ((1 : I → ℝ) / 1) 0 := Index.HasSize.one.cast (by simp) rfl
  have g : Good (fun _ : I => V) fun _ => v.p := ⟨.of_forall fun _ => hp, .of_forall fun _ => hS, .const _⟩
  obtain ⟨ω, ⟨b, l, l', all⟩, e⟩ := exists_place W (v := fun _ => v) (s I) (fun _ => hp) g (fun _ => mem)
    ((F'.frob_zero g (Index.SizeLE.const _) st.sizeLE).and (.of_nearly ((nearly_isLattice F.low (fun _ => one_pos) st _).and
      ((nearly_isLattice F'.low (fun _ => one_pos) st _).and (F'.tfae g st)))))
  have fin := W.generic_finer (W.fibre I ω 1)
  have tfae (z) (P Q) (p) (q) := all z 0 P p Q q
  have pow (n : ℕ) : (W.fibre I ω 1).Bdd _ (tensor W (fun _ => V) 1 (tensor W (fun _ => V) 1 fun _ => W.β ℤ_[ℓ]))
      (fun i => TensorProduct.mk ℤ_[ℓ] O _ (V.ρ (W.frob (ω i)) ^ n)) 0 :=
    Nat.rec ((fin.bdd F'.unit).cast (fun _ _ => by simp) le_rfl) (fun n ih =>
      (((tfae _ _ _ (.tail _ (.head _)) (.tail _ (.tail _ (.tail _ (.head _))))).2 b).comp ih l l' l').cast
        (fun _ _ => by simp [pow_succ']) (by simp)) n
  have left := (tfae _ _ _ (.head _) (.tail _ (.head _))).1 (pow k)
  have right := (tfae _ _ _ (.head _) (.tail _ (.tail _ (.head _)))).1 (pow j)
  obtain ⟨d, u, pos, hd, hu, z⟩ :=
    (Fibre.vec_β_iff (a := 0) (x := fun i => m * biTrace ℤ_[ℓ] (V.ρ (W.frob (ω i)) ^ j) (V.ρ (W.frob (ω i)) ^ k))).1
    (((fin.bdd F.trace).comp ((fin.bdd F.mulL).comp (right.comp (left.comp (fin.bdd (F.casimir c m hc)) (Fibre.isLattice_β _) l' l') (Fibre.isLattice_β _) l' l')
      (Fibre.isLattice_β _) l' l) (Fibre.isLattice_β _) l (Fibre.isLattice_β _)).cast (fun _ y => casimir_biTrace t hc _ _ y) (by simp))
  refine ⟨d, u, pos, (Index.HasSize.sizeLE hd).of_le (.of_forall fun _ => le_rfl), hu, fun n hn => ?_⟩
  filter_upwards [z n hn, e] with i z ⟨σ, m, e⟩
  rwa [e, galConj_pow _ m, galConj_pow _ m, biTrace_galConj _ m] at z

end ShtukaTheory.Abelian.Reference
