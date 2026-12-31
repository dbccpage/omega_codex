import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.TracesAndWeights
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.ReferenceVariety.Scalars

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian.Reference
open Filter Topology Matrix Polynomial Shtuka

variable {ℓ g : ℕ} [Fact ℓ.Prime]

variable (ℓ) in
structure Model {Γ : Type} [Group Γ] [TopologicalSpace Γ] (f : Γ → ℚ_[ℓ]) where
  O : Type
  [ring : Ring O]
  [algebra : Algebra ℤ_[ℓ] O]
  [free : Module.Free ℤ_[ℓ] O]
  [finite : Module.Finite ℤ_[ℓ] O]
  rep : Γ →* O
  span : Submodule.span ℤ_[ℓ] (Set.range rep) = ⊤
  isOpen (n : ℕ) : IsOpen (Galois.level rep (ℓ ^ n) : Set Γ)
  tr : O →ₗ[ℤ_[ℓ]] ℤ_[ℓ]
  isTrace : IsTrace tr
  tr_rep (γ) : tr (rep γ) = f γ

attribute [instance] Model.ring Model.algebra Model.free Model.finite

theorem exists_model {Γ ι : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [Fintype ι]
    [DecidableEq ι] {π : Γ →* Matrix ι ι ℚ_[ℓ]} (h : Continuous π) : Nonempty (Model ℓ fun γ => (π γ).trace) := by
  obtain ⟨D, tr, e⟩ := exists_trace h
  have comm (x y) : tr (x * y) = tr (y * x) := Subtype.ext (by rw [e, e, map_mul, map_mul, trace_mul_comm])
  let K : Ideal D.O :=
    { carrier := {x | ∀ y, tr (x * y) = 0}
      zero_mem' := by simp
      add_mem' a b y := by rw [add_mul, map_add, a, b, add_zero]
      smul_mem' c x a y := by rw [smul_eq_mul, mul_assoc, comm, mul_assoc, a] }
  have : K.IsTwoSided := ⟨fun b a y => by rw [mul_assoc, a]⟩
  let q := Ideal.Quotient.mkₐ ℤ_[ℓ] K
  have sur : Function.Surjective q := Ideal.Quotient.mk_surjective
  have zero (x) : q x = 0 ↔ ∀ y, tr (x * y) = 0 := Ideal.Quotient.eq_zero_iff_mem
  have : Module.Finite ℤ_[ℓ] (D.O ⧸ K) := .of_surjective q.toLinearMap sur
  have : Module.IsTorsionFree ℤ_[ℓ] (D.O ⧸ K) := .of_smul_eq_zero fun c x => by
    obtain ⟨x, rfl⟩ := sur x
    rw [← map_smul, zero, zero]
    simp [forall_or_left]
  obtain ⟨s, hs⟩ := q.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 sur)
  have k (x) : (tr ∘ₗ s) (q x) = tr x := by
    simpa [sub_eq_zero] using (zero (s (q x) - x)).1 (by rw [map_sub, sub_eq_zero]; exact LinearMap.congr_fun hs _) 1
  refine ⟨D.O ⧸ K, q.toMonoidHom.comp D.rep, ?_, fun n => Subgroup.isOpen_mono ?_ (Galois.isOpen_level D.rep n D.continuous),
    tr ∘ₗ s, ⟨sur.forall₂.2 fun x y => by rw [← map_mul, ← map_mul, k, k, comm],
      sur.forall.2 fun x h => (zero x).2 fun y => by rw [← k, map_mul, h]⟩, fun γ => ?_⟩
  · rw [← LinearMap.range_eq_top (f := q.toLinearMap) |>.2 sur, ← Submodule.map_top, ← D.span, Submodule.map_span, ← Set.range_comp]
    rfl
  · rintro γ ⟨y, hy⟩
    exact ⟨q y, (congrArg q hy).trans (by rw [map_add, map_one, map_nsmul])⟩
  · rw [← D.ι_rep γ, ← e, ← k]; rfl

theorem Model.eq_one {Γ : Type} [Group Γ] [TopologicalSpace Γ] {f : Γ → ℚ_[ℓ]} (D : Model ℓ f) {k : Γ}
    (h : ∀ γ, f (k * γ) = f γ) : D.rep k = 1 := by
  refine sub_eq_zero.1 (D.isTrace.nondeg _ (LinearMap.congr_fun (f := D.tr ∘ₗ .mulLeft _ _) (g := 0)
    (LinearMap.ext_on_range D.span fun γ => ?_)))
  change D.tr ((_ - _) * _) = 0
  rw [sub_mul, one_mul, ← map_mul, map_sub, sub_eq_zero]
  exact Subtype.ext ((D.tr_rep _).trans ((h γ).trans (D.tr_rep _).symm))

variable {V : WeightOne ℓ} {X : Family ℓ g}

theorem Point.exists_galRep (A : Point V X) {f : pairs g V → ℚ_[ℓ]} (D : Model ℓ f)
    (ker : ∀ k, V.ρ (fst k) = 1 → mat k = 1 → cyc ℓ (sym k)⁻¹ = 1 → D.rep k = 1) :
    ∃ R : GalRep ℤ_[ℓ] D.O, R.G = A.G ∧ R.S = A.S ∧ ∀ k ∈ image V A.basic A.on, R.ρ (sym k) = D.rep k := by
  choose! φ m e using fun σ (h : σ ∈ A.G) => exists_image (V := V) A.basic A.on h.1 h.2
  have inv (k) (h : k ∈ image V A.basic A.on) : φ (sym k) = k := by
    have G : sym k ∈ A.G := ⟨sym_mem k, h.1⟩
    exact Subtype.ext (Prod.ext (Subtype.ext (e _ G)) (Units.ext ((m _ G).2.symm.trans (by rw [e _ G]; exact h.2))))
  refine ⟨⟨A.G, fun σ => D.rep (φ σ), by rw [← map_one (sym (g := g) (V := V)), inv 1 (one_mem _), map_one], fun σ a τ b => ?_, fun n => ?_,
    A.S, fun v σ n i => ?_, A.galoisRepOverStabilizer.two, A.galoisRepOverStabilizer.three⟩, rfl, rfl, fun k h => congrArg D.rep (inv k h)⟩
  · rw [← map_mul, ← inv _ (mul_mem (m σ a) (m τ b)), map_mul sym, e σ a, e τ b]
  · obtain ⟨N, hN, j, h⟩ := exists_level ((D.isOpen n).mem_nhds (one_mem _))
    filter_upwards [hN, A.tateModuleGaloisRep.cont j] with σ a ⟨G, b⟩
    refine ⟨G, ?_⟩
    rw [← map_one D.rep, sub_mem_mults, inv_one, one_mul]
    exact h _ (by rwa [e σ G]) (by rwa [← (m σ G).2, e σ G])
  · obtain ⟨G, one⟩ := A.tateModuleGaloisRep.unram v σ n i
    refine ⟨G, ker _ ?_ (by rwa [← (m σ G).2, e σ G]) (by rw [e σ G]; exact cyc_inertia i.inv (V.lt_p₀.trans_le (A.large n).2.2).ne')⟩
    exact (V.ι_rep (sym_mem _)).symm.trans (by rw [e σ G, show V.rep σ = 1 from (A.galoisRepOverStabilizer.unram v σ n i).2, map_one])

variable (g V) in
def middle (n : ℕ) : pairs g V →* Matrix (Ordinary.Subsets (Fin V.d ⊕ HomologyBasisIndex g) n) (Ordinary.Subsets (Fin V.d ⊕ HomologyBasisIndex g) n) ℚ_[ℓ] where
  toFun k := (cyc ℓ (sym k)⁻¹ : ℚ_[ℓ]) • Ordinary.wedge n (fromBlocks (V.ρ (fst k)) 0 0 (PadicInt.Coe.ringHom.mapMatrix (mat k)))
  map_one' := by simp only [map_one, inv_one, fromBlocks_one, PadicInt.coe_one, one_smul]
  map_mul' a b := by
    rw [smul_mul_smul_comm, ← map_mul (Ordinary.wedge n), fromBlocks_multiply, mul_comm (cyc ℓ (sym a)⁻¹ : ℚ_[ℓ])]
    simp only [map_mul, _root_.mul_inv_rev, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, PadicInt.coe_mul]

theorem middle_apply (n : ℕ) (k) : middle g V n k =
  (cyc ℓ (sym k)⁻¹ : ℚ_[ℓ]) • Ordinary.wedge n (fromBlocks (V.ρ (fst k)) 0 0 (PadicInt.Coe.ringHom.mapMatrix (mat k))) := rfl

theorem continuous_middle (n : ℕ) : Continuous (middle g V n) := by
  have a : Continuous fun k : pairs g V => (cyc ℓ (sym k)⁻¹ : ℚ_[ℓ]) :=
    continuous_subtype_val.comp (continuous_cyc.comp continuous_sym.inv)
  have b : Continuous fun k : pairs g V => fromBlocks (V.ρ (fst k)) 0 0 (PadicInt.Coe.ringHom.mapMatrix (mat k)) :=
    .matrix_fromBlocks (V.continuous.comp continuous_fst') continuous_const continuous_const (continuous_mat.matrix_map continuous_subtype_val)
  exact a.smul ((Ordinary.continuous_wedge n).comp b)

def Point.Ord (A : Point V X) (q : ℕ) (σ : GalQ) : Prop :=
  (∃ P : ℤ[X], (V.order.ι (V.rep σ)).charpoly = P.map (Int.castRingHom _) ∧ Slopes q 1 P) ∧
    ∃ Q : ℤ[X], (X.gal σ A.x).charpoly = Q.map (Int.castRingHom _) ∧ Slopes q 1 Q

theorem slopes_mul {p f : ℕ} {P Q : ℤ[X]} : Slopes p f (P * Q) ↔ Slopes p f P ∧ Slopes p f Q := by
  simp only [Slopes, map_mul, mul_eq_zero, or_imp, forall_and]

theorem Point.trace_middle (A : Point V X) (Ar : X.Arithmetic) {n f : ℕ} (hn : V.d + (g + g) = 2 * n) (pos : 0 < f) {v : AlgebraicPrime} {k}
    (hS : v.p ∉ A.S) (hk : k ∈ image V A.basic A.on) (fr : v.IsFrob (sym k)) :
    ∃ u : ℤ, (v.p : ℚ_[ℓ]) ^ f * (middle g V n (k ^ f)).trace = u ∧ |(u : ℝ)| ≤ (v.p ^ f) ^ (4 * n) ∧
      (A.Ord v.p (sym k) → ¬ (v.p : ℤ) ∣ u) ∧ (f = 1 → ¬ (v.p : ℤ) ∣ u → A.Ord v.p (sym k)) := by
  have hp := fr.1
  have fr' : IsFrob v.abs (v.p ^ f) (sym (k ^ f)) := fun _ => by
    rw [map_pow]; exact AlgebraicPrime.abs_lt_of_pow hp (fun _ => Residue.frob_pow fr f) (pow_ne_zero _ hp.ne_zero)
  have hk' := pow_mem hk f
  obtain ⟨P, cP, wP⟩ := V.weil (σ := fst (k ^ f)) (v.isPrimeOver hp) (A.large hS).2.2 fr'
  obtain ⟨-, Q, cQ, wQ⟩ := Ar.weil (v.isPrimeOver hp) (A.large hS).1 A.on (A.integral v hp hS) fr' hk'.1
  rw [hk'.2] at cQ
  have c : (fromBlocks (V.ρ (fst (k ^ f))) 0 0 (PadicInt.Coe.ringHom.mapMatrix (mat (k ^ f)))).charpoly =
      (P * Q).map (Int.castRingHom _) := by
    rw [charpoly_fromBlocks_zero₁₂, Polynomial.map_mul, cP, ← coe_charpoly cQ]; rfl
  have card : Fintype.card (Fin V.d ⊕ HomologyBasisIndex g) = 2 * n := by simpa using hn
  have deg := (Ordinary.natDegree_of_charpoly c).trans card
  have w (z : ℂ) (h : aeval z (P * Q) = 0) : ‖z‖ ^ 2 = v.p ^ f := (mul_eq_zero.1 (map_mul (aeval z) P Q ▸ h)).elim (wP z) (wQ z)
  have iff : ¬ (v.p : ℤ) ∣ (-1) ^ n * (P * Q).coeff n ↔ Slopes v.p f P ∧ Slopes v.p f Q := by
    rw [(isUnit_neg_one.pow n).dvd_mul_left, ← slopes_mul, Ordinary.slopes_iff hp pos (Ordinary.monic_of_charpoly c) deg w]
  refine ⟨(-1) ^ n * (P * Q).coeff n, ?_, ?_, fun ⟨⟨P', a, a'⟩, Q', b, b'⟩ => iff.2 ⟨?_, ?_⟩, ?_⟩
  · have : (v.p : ℤ_[ℓ]) ^ f * cyc ℓ (sym (k ^ f))⁻¹ = 1 := by
      rw [← cyc_frob fr (V.lt_p₀.trans_le (A.large hS).2.2).ne', ← map_pow, ← map_pow, ← map_mul, mul_inv_cancel, map_one]
    have : (v.p : ℚ_[ℓ]) ^ f * cyc ℓ (sym (k ^ f))⁻¹ = 1 := congrArg Subtype.val this
    rw [middle_apply, trace_smul, smul_eq_mul, ← mul_assoc, this, one_mul, Ordinary.trace_wedge (by omega), c, coeff_map,
      show Fintype.card (Fin V.d ⊕ HomologyBasisIndex g) - n = n by omega]
    simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  · have two : 2 ≤ v.p ^ f := hp.two_le.trans (Nat.le_self_pow pos.ne' _)
    have two' : (2 : ℝ) ≤ v.p ^ f := mod_cast two
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, abs_mul, abs_neg_one_pow, one_mul]
    refine (weil_coeff (Ordinary.monic_of_charpoly c) w n).trans ?_
    rw [deg, show 4 * n = 2 * n + 2 * n by ring, pow_add]
    exact mul_le_mul ((pow_le_pow_left₀ (b := (v.p : ℝ) ^ f) (Real.sqrt_nonneg _) (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩) _).trans
      (pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)))
      (mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_left two _)) (by positivity) (by positivity)
  · rw [V.ι_rep (sym_mem k)] at a
    rw [map_pow, map_pow] at cP
    exact Ordinary.slopes_pow a cP a'
  · rw [hk.2] at b
    exact Ordinary.slopes_pow (coe_charpoly b) (by rw [← coe_charpoly cQ, map_pow, Matrix.map_pow]) b'
  · rintro rfl h
    rw [pow_one] at cP cQ
    exact ⟨⟨P, by rw [V.ι_rep (sym_mem k)]; exact cP, (iff.1 h).1⟩, Q, hk.2 ▸ cQ, (iff.1 h).2⟩

variable (V) in
theorem many_ordinary (W : HeightedPlaceSystem) [W.HasShtukas] [StateTheory] [ElementFunctorNoiseTheory] [HeightAverageLaws] (Ar : X.Arithmetic) :
    ∃ U : Subgroup (pairs g V), U.Normal ∧ IsOpen (U : Set (pairs g V)) ∧ ∀ (I : Index) (A : I → Point V X) (v : I → AlgebraicPrime) (p : ℕ),
      (∃ C : ℕ, ∀ᶠ i in I.𝒰, (A i).G.index ≤ C) → I.Poly (fun i => Galois.logSum (A i).S) → (∀ i, (A i).Dense U) → p.Prime →
      (∀ i, (v i).p = p ∧ p ∉ (A i).S ∧ (v i).frob ∈ (A i).G ∧ (A i).Ord p (v i).frob) → ∀ b > 0, ∃ x, I.HasSize x b ∧
        ¬ I.Rare x fun i => {q | ∃ v : AlgebraicPrime, v.p = q ∧ q ∉ (A i).S ∧ v.frob ∈ (A i).G ∧ (A i).Ord q v.frob} := by
  obtain ⟨n, hn⟩ := ((Ordinary.even_dim V).add (Even.add_self g)).two_dvd
  obtain ⟨D⟩ := exists_model (continuous_middle (g := g) (V := V) n)
  refine ⟨Galois.level D.rep ℓ, inferInstance, by simpa using D.isOpen 1, fun I A v p deg ram dense hp hv b b0 => ?_⟩
  choose R hG hS hR using fun i => (A i).exists_galRep D fun k x y z => D.eq_one fun γ => by
    rw [map_mul, show middle g V n k = 1 by simp only [middle_apply, x, y, z, map_one, fromBlocks_one, PadicInt.coe_one, one_smul], one_mul]
  have key (i) (v : AlgebraicPrime) (f) (h : 0 < f ∧ v.p.Prime ∧ v.p ∉ (A i).S ∧ v.frob ∈ (A i).G) :
      ∃ u : ℤ, (v.p : ℤ_[ℓ]) ^ f * D.tr ((R i).ρ v.frob ^ f) = u ∧ |(u : ℝ)| ≤ (v.p ^ f) ^ (4 * n) ∧
        ((A i).Ord v.p v.frob → ¬ (v.p : ℤ) ∣ u) ∧ (f = 1 → ¬ (v.p : ℤ) ∣ u → (A i).Ord v.p v.frob) := by
    obtain ⟨pos, hp, s, m⟩ := h
    obtain ⟨k, hk, e⟩ := exists_image (A i).basic (A i).on m.1 m.2
    obtain ⟨u, a, b⟩ := (A i).trace_middle Ar hn pos s hk (e ▸ AlgebraicPrime.isFrob_frob hp)
    rw [← e, hR i k hk, ← map_pow]
    exact ⟨u, Subtype.ext (by rw [← D.tr_rep] at a; exact a), b⟩
  choose! u eq le yes no using key
  have one : (1 : ℝ) < p := mod_cast hp.one_lt
  let j (i) := I.digits p b i + 1
  have hj : I.HasSize (fun i => ((v i).p : ℝ) ^ j i) b :=
    ((I.hasSize_digits one b0.le).const_mul (c := p) (by linarith)).cast (fun i => by rw [(hv i).1, pow_succ']) rfl
  have ok (i) : 0 < j i ∧ (v i).p.Prime ∧ (v i).p ∉ (A i).S ∧ (v i).frob ∈ (A i).G :=
    ⟨Nat.succ_pos _, (hv i).1 ▸ hp, (hv i).1 ▸ (hv i).2.1, (hv i).2.2.1⟩
  have ord (i) := yes i _ _ (ok i) ((hv i).1 ▸ (hv i).2.2.2)
  have small : Shtuka.Small R D.tr := by
    refine ⟨D.isTrace, D.free, D.finite, ?_, by simpa only [hG] using deg, ⟨0, .of_forall fun i => (dense i).frame D.span (hG i) (hR i)⟩,
      by simpa only [hS] using ram, 4 * n, .of_forall fun i w hp _ s m => ?_⟩
    · obtain ⟨i⟩ : Nonempty I := inferInstance
      refine ⟨(R i).ρ (v i).frob ^ j i, 0, fun e => ord i ?_⟩
      have := eq i _ _ (ok i)
      rw [e, map_zero, mul_zero] at this
      rw [Int.cast_eq_zero.1 this.symm]; exact dvd_zero _
    have h : 0 < 1 ∧ _ := ⟨one_pos, And.intro hp (And.intro (hS i ▸ s : w.p ∉ (A i).S) ((hG i).le m))⟩
    have := le i w 1 h
    rw [pow_one] at this
    exact ⟨w.p, u i w 1, mod_cast hp.ne_zero, by rw [Nat.abs_cast]; exact_mod_cast Nat.le_self_pow (by have := V.pos; omega) _,
      mod_cast this, by simpa using eq i w 1 h⟩
  have adm : I.Admissible fun i => Real.exp √(I.U i) :=
    ⟨I.hasSize_exp_sqrt.sizeLE, fun k => (Index.Poly.unit.pow k).le_exp_sqrt.mono fun _ => le_of_abs_le⟩
  have hx := hj.mul₀ I.hasSize_exp_sqrt
  refine ⟨_, hx, fun rare => ?_⟩
  obtain ⟨d, t, pos, hd, ht, z⟩ := trace_pow_negligible W small (fun i => (ok i).2.1)
    ⟨.of_forall fun i => (ok i).2.1, .of_forall fun i => hS i ▸ (ok i).2.2.1, by simpa only [fun i => (hv i).1] using .const _⟩
    (fun i => (hG i).ge (ok i).2.2.2) hj.moderate adm (a := (4 * n : ℕ) * b) (by positivity) ⟨_, rare, fun w hw => by
      have h : ∀ᶠ i in I.𝒰, ∃ t : ℤ, |(t : ℝ)| ≤ (Real.exp (1 / 2) * ((v i).p ^ j i * Real.exp √(I.U i))) ^ (4 * n) ∧
          D.tr ((R i).ρ (w i).frob) = t := by
        filter_upwards [hw] with i ⟨win, bad, m⟩
        obtain ⟨hp, s, -, top⟩ := Galois.mem_window.1 win
        rw [hS] at s
        have h : 0 < 1 ∧ _ := ⟨one_pos, And.intro hp (And.intro s ((hG i).le m))⟩
        obtain ⟨t, e⟩ := not_not.1 fun k => bad ⟨w i, rfl, s, h.2.2.2, no i _ 1 h rfl k⟩
        refine ⟨t, le_trans ?_ ((le i _ 1 h).trans (by rw [pow_one]; gcongr)),
          mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) (by simpa [e] using eq i _ 1 h)⟩
        rw [e, Int.cast_mul, abs_mul]
        exact le_mul_of_one_le_left (abs_nonneg _) (by simpa using hp.one_le)
      obtain ⟨t, h⟩ := I.skolem h
      exact ⟨fun _ => 1, t, Index.SizeLE.const _, ((hx.sizeLE.const_mul _).pow _).of_le (h.mono fun _ h => h.1),
        h.mono fun _ h => by simpa using h.2⟩⟩
  have zero := eq_zero_of_null (ℓ := ℓ) (m := fun i => d i * u i (v i) (j i) - (v i).p ^ j i * t i)
    (by push_cast; exact ((Index.SizeLE.moderate hd).mul ((hj.moderate.pow _).of_le (.of_forall fun i => le i _ _ (ok i)))).sub
          (hj.moderate.mul ht.moderate))
    fun n hn => (z n hn).mono fun i h => by
      convert! Submodule.smul_mem _ (((v i).p : ℤ_[ℓ]) ^ j i) h using 1
      push_cast
      rw [← eq i _ _ (ok i), smul_eq_mul]; ring
  obtain ⟨i, e, lt⟩ := (zero.and (hj.gt_of_sizeLE hd b0)).exists
  exact (pos i).ne' (Int.eq_zero_of_abs_lt_dvd ((Nat.prime_iff_prime_int.1 (ok i).2.1).pow_dvd_of_dvd_mul_right (j i) (ord i)
    ⟨_, sub_eq_zero.1 e⟩) (mod_cast lt))

end ShtukaTheory.Abelian.Reference
