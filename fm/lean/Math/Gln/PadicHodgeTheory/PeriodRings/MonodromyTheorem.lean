import Gln.PadicHodgeTheory.PeriodRings.TateCyclotomicCharacter
import Gln.PadicHodgeTheory.PeriodRings.Devissage
import Gln.PadicHodgeTheory.PeriodRings.UnramifiedHilbert90

open WittVector
noncomputable section
namespace PeriodRingTheory

variable (p : ℕ) [Fact p.Prime] (O K : Type) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]
  [CharP (IsLocalRing.ResidueField O) p] [PerfectField (IsLocalRing.ResidueField O)]

local notation "R" => AlgClosureIntegers O K
local notation "Mat" d:max B:max => Matrix (Fin d) (Fin d) B

structure Plus (B : Type) [CommRing B] [TopologicalSpace B] extends
    Per p (GalK K) B (DeRhamPeriodRingPlus₂ p R) where
  ι : Ainf p R →+* B
  q : ℚ_[p] →+* B
  t : B
  b_eq : ∀ g x, b g x = deRhamPlusAction p R g x
  isU : IsLogTeichmullerDivP p R u
  isT : IsCyclotomicPeriod₃ p R (j t)
  fil_eq : fil p R 1 = Ideal.span {j t}
  φ_t : φ t = p * t
  j_ι : ∀ x, j (ι x) = iota p R x
  φ_ι : ∀ x, φ (ι x) = ι (frobenius x)
  a_ι : ∀ g x, a g (ι x) = ι (WittVector.map (tiltGaloisAction₂ p O K g) x)
  q_coe : ∀ x : ℤ_[p], q x = ι (WittVector.map (ZMod.castHom (dvd_refl p) (PreTilt R p))
    ((WittVector.equiv p).symm x))
  cont_q : Continuous q
  j_mem : ∀ x, toB p R (j (φ x)) ∈ Bcris p R
  dvd : ∀ (h a b N : ℕ) x, 0 < h → p ^ b * φ^[h] x = p ^ a * x →
    (∀ i < h, j (φ^[i] x) ∈ fil p R N) → t ^ N ∣ x
  cont_div : Topology.IsInducing fun x => t * x
  neg : ∀ (h a b : ℕ) x, 0 < h → a < b → p ^ b * φ^[h] x = p ^ a * x → x = 0
  zero : ∀ (h : ℕ) x, 0 < h → φ^[h] x = x → ∃ k w, p ^ k * x = ι w
  zero_nhds : ∀ (h k : ℕ), 0 < h → ∀ᶠ x in nhds 0, φ^[h] x = x → ∃ w, x = p ^ k * ι w

variable {p O K} {B : Type} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsDomain B]
  (P : Plus p O K B) {d : ℕ}

structure Plus.IsEigen (M : Mat d (DeRhamPeriodRingPlus₂ p R)) (h : ℕ) (s : Fin d → ℕ) (E : Mat d B) : Prop where
  pos : 0 < h
  eigen : ∀ i k, P.φ^[h] (E i k) = p ^ s k * E i k
  inv : ∃ (N : ℕ) (E' : Mat d B), E' * E = P.t ^ N • (1 : Mat d B)
  lattice : ∀ i < h, ∃ W : Mat d (DeRhamPeriodRingPlus₂ p R), IsUnit W.det ∧
    E.map (fun x => P.j (P.φ^[i] x)) * W = M

theorem Plus.j_q (x : ℚ_[p]) : P.j (P.q x) = qp p R x := by
  refine DFunLike.congr_fun (?_ : P.j.comp P.q = qp p R) x
  refine IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) (RingHom.ext fun z => ?_)
  exact ((congrArg P.j (P.q_coe z)).trans (P.j_ι _)).trans (qp_coe_eq_zp z).symm

theorem Plus.map_q {f : B →+* B} {σ : PreTilt R p →+* PreTilt R p}
    (h : ∀ x, f (P.ι x) = P.ι (WittVector.map σ x)) (x : ℚ_[p]) : f (P.q x) = P.q x := by
  refine DFunLike.congr_fun (?_ : f.comp P.q = P.q) x
  refine IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p]) (RingHom.ext fun z => ?_)
  change f (P.q z) = P.q z
  rw [P.q_coe, h]
  congr 1
  ext n : 1
  exact DFunLike.congr_fun (RingHom.ext_zmod (σ.comp _) _) _

theorem Plus.φ_q (x : ℚ_[p]) : P.φ (P.q x) = P.q x :=
  P.map_q (fun x => by rw [P.φ_ι, frobenius_eq_map_frobenius]) x

theorem Plus.a_q (g : GalK K) (x : ℚ_[p]) : P.a g (P.q x) = P.q x := P.map_q (P.a_ι g) x

theorem Plus.exists_cocycle (ρ : GalK K →* GL (Fin d) ℚ_[p]) (hρ : Continuous ρ)
    {M : Mat d (DeRhamPeriodRingPlus₂ p R)} (hM : ∀ g, (ρ g : Mat d ℚ_[p]).map (qp p R) * M.map (deRhamPlusAction p R g) = M)
    {h : ℕ} {s : Fin d → ℕ} {E : Mat d B} (hE : P.IsEigen M h s E) :
    ∃ U : GalK K → Mat d B, (∀ g, (ρ g : Mat d ℚ_[p]).map P.q * E.map (P.a g) = E * U g) ∧
      Continuous U ∧ U 1 = 1 ∧ (∀ g g', U (g * g') = U g * (U g').map (P.a g)) ∧
      (∀ g, (U g).BlockTriangular s) ∧
      (∀ g j k, p ^ s j * P.φ^[h] (U g j k) = p ^ s k * U g j k) ∧
      ∀ i < h, ∃ W : Mat d (DeRhamPeriodRingPlus₂ p R), IsUnit W.det ∧
        ∀ g, (U g).map (fun x => P.j (P.φ^[i] x)) * W.map (P.b g) = W := by
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpB : (p : B) ≠ 0 := by simpa using (map_ne_zero P.q).2 hp
  have hpD : (p : DeRhamPeriodRingPlus₂ p R) ≠ 0 := by simpa using (map_ne_zero (qp p R)).2 hp
  have htD := P.isT.ne_zero (CompletedAlgebraicClosure O K)
  have ht : P.t ≠ 0 := fun e => htD (by rw [e, map_zero])
  obtain ⟨hh, heig, ⟨N, E', hE'⟩, hlat⟩ := hE
  simp only [← RingHom.coe_pow] at heig hlat ⊢
  have φt : ∀ i, (P.φ ^ i) P.t = p ^ i * P.t := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, RingHom.coe_mul, Function.comp_apply, P.φ_t, map_mul, map_natCast,
        ih, pow_succ', mul_assoc]
  have φq : ∀ i x, (P.φ ^ i) (P.q x) = P.q x := fun i x => by
    rw [RingHom.coe_pow, Function.iterate_fixed (P.φ_q x)]
  have φa : ∀ i g x, (P.φ ^ i) (P.a g x) = P.a g ((P.φ ^ i) x) := fun i g x => by
    rw [RingHom.coe_pow]
    exact Function.Commute.iterate_left (P.φ_a g) i x
  have reg : IsRegular E := by
    refine Matrix.isRegular_of_isLeftRegular_det (IsRegular.of_ne_zero fun e => ?_).left
    simpa [e, ht, eq_comm] using congrArg Matrix.det hE'
  have hEE' : E * E' = P.t ^ N • (1 : Mat d B) := reg.right (by
    simp only [mul_assoc, hE', Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul])
  have φs : ∀ i (A : Mat d B),
      (P.t ^ N • A).map ⇑(P.φ ^ i) = (p ^ i * P.t) ^ N • A.map ⇑(P.φ ^ i) := fun i A => by
    ext
    simp [φt, -RingHom.coe_pow]
  let D : Mat d B := Matrix.diagonal fun k => p ^ s k
  have hD : E.map ⇑(P.φ ^ h) = E * D := by ext; simp [D, heig, mul_comm, -RingHom.coe_pow]
  have hD' : D * E'.map ⇑(P.φ ^ h) = (p ^ h : B) ^ N • E' := reg.left (by
    simp only [← mul_assoc, ← hD, ← Matrix.map_mul, hEE', φs, Matrix.mul_smul, smul_smul, mul_pow]
    simp)
  let X : GalK K → Mat d B := fun g => E' * ((ρ g : Mat d ℚ_[p]).map P.q * E.map (P.a g))
  have φX : ∀ i g, (X g).map ⇑(P.φ ^ i) = E'.map ⇑(P.φ ^ i) *
      ((ρ g : Mat d ℚ_[p]).map P.q * (E.map ⇑(P.φ ^ i)).map (P.a g)) := fun i g => by
    simp only [X, Matrix.map_mul, Matrix.map_map, Function.comp_def, φq, φa]
  have eigX : ∀ g j k, p ^ s j * (P.φ ^ h) (X g j k) = p ^ (h * N + s k) * X g j k := by
    intro g j k
    have hDa : D.map (P.a g) = D := by simp [D]
    have : D * (X g).map ⇑(P.φ ^ h) = (p ^ h : B) ^ N • (X g * D) := by
      rw [φX]
      simp only [hD, Matrix.map_mul, hDa, ← mul_assoc, hD', Matrix.smul_mul, X]
    have := congrFun₂ this j k
    simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul] at this
    rw [this]
    ring
  have latX : ∀ i < h, ∃ W : Mat d (DeRhamPeriodRingPlus₂ p R), IsUnit W.det ∧ ∀ g,
      ((X g).map ⇑(P.φ ^ i)).map P.j * W.map (P.b g) = (p ^ i * P.j P.t) ^ N • W := by
    intro i hi
    obtain ⟨W, hW, e⟩ := hlat i hi
    refine ⟨W, hW, fun g => ?_⟩
    replace e : (E.map ⇑(P.φ ^ i)).map P.j * W = M := e
    have e1 : ((E.map ⇑(P.φ ^ i)).map (P.a g)).map P.j * W.map (P.b g) = M.map (deRhamPlusAction p R g) := by
      rw [← e, ← funext (P.b_eq g), Matrix.map_mul]
      simp only [Matrix.map_map, Function.comp_def, P.j_a]
    have e2 : ((ρ g : Mat d ℚ_[p]).map P.q).map P.j = (ρ g : Mat d ℚ_[p]).map (qp p R) := by
      simp only [Matrix.map_map, Function.comp_def, P.j_q]
    rw [φX, Matrix.map_mul, Matrix.map_mul, mul_assoc, mul_assoc, e1, e2, hM, ← e, ← mul_assoc,
      ← Matrix.map_mul, ← Matrix.map_mul, hE', φs]
    ext
    simp [Matrix.map_smul', -Matrix.map_map]
  have dvdX : ∀ g j k, P.t ^ N ∣ X g j k := fun g j k => by
    refine P.dvd h _ _ N _ hh (by simpa only [RingHom.coe_pow] using eigX g j k) fun i hi => ?_
    obtain ⟨W, hW, e⟩ := latX i hi
    have hW' : IsUnit (W.map (P.b g)).det := by simpa [RingHom.map_det] using hW.map (P.b g)
    have := congrFun₂ ((Matrix.mul_nonsing_inv_cancel_right _ _ hW').symm.trans
      (congrArg (· * (W.map (P.b g))⁻¹) (e g))) j k
    simp only [Matrix.smul_mul, Matrix.smul_apply, Matrix.map_apply, RingHom.coe_pow] at this
    rw [this]
    exact Ideal.mul_mem_right _ _ (pow_mem_fil (CompletedAlgebraicClosure O K) (Ideal.mul_mem_left _ _
      (P.fil_eq ▸ Ideal.mem_span_singleton_self _)) N)
  choose U hU using dvdX
  have hUX : ∀ g, X g = P.t ^ N • (Matrix.of (U g)) := fun g => by ext j k; exact hU g j k
  have hEU : ∀ g, (ρ g : Mat d ℚ_[p]).map P.q * E.map (P.a g) = E * Matrix.of (U g) := fun g =>
    smul_right_injective _ (pow_ne_zero N ht) (by
      simp only [← Matrix.mul_smul E, ← hUX, X, ← mul_assoc, hEE', Matrix.smul_mul, one_mul])
  have eigU : ∀ g j k, p ^ s j * (P.φ ^ h) (U g j k) = p ^ s k * U g j k := fun g j k => by
    have := eigX g j k
    rw [hU, map_mul, map_pow, φt] at this
    refine mul_left_cancel₀ (pow_ne_zero N (mul_ne_zero (pow_ne_zero h hpB) ht)) ?_
    linear_combination this
  refine ⟨fun g => Matrix.of (U g), hEU, ?_, reg.left ?_, fun g g' => reg.left ?_,
    fun g j k hjk => ?_, eigU, fun i hi => ?_⟩
  · have ind : ∀ n, Topology.IsInducing fun x => P.t ^ n * x := fun n => by
      induction n with
      | zero => simpa using! Topology.IsInducing.id
      | succ n ih => simpa only [pow_succ', mul_assoc] using! P.cont_div.comp ih
    have cX : Continuous X := continuous_const.mul
      (((Units.continuous_val.comp hρ).matrix_map P.cont_q).mul
        (continuous_matrix fun j k => P.cont_a _))
    refine continuous_matrix fun j k => (ind N).continuous_iff.2 ?_
    simpa only [hU] using! cX.matrix_elem j k
  · simp [← hEU]
  · have : ((ρ g' : Mat d ℚ_[p]).map P.q).map (P.a g) = (ρ g' : Mat d ℚ_[p]).map P.q := by
      simp only [Matrix.map_map, Function.comp_def, P.a_q]
    simp only [← mul_assoc, ← hEU]
    rw [mul_assoc, ← Matrix.map_mul, ← hEU, Matrix.map_mul, this, map_mul, map_mul, Units.val_mul,
      Matrix.map_mul, mul_assoc, Matrix.map_map]
    rfl
  · exact P.neg h _ _ _ hh hjk (by simpa only [RingHom.coe_pow] using! eigU g j k)
  · obtain ⟨W, hW, e⟩ := latX i hi
    refine ⟨W, hW, fun g => smul_right_injective _
      (pow_ne_zero N (mul_ne_zero (pow_ne_zero i hpD) htD)) ?_⟩
    simp only [← e g, hUX, φs, ← Matrix.smul_mul]
    congr 1
    ext
    simp [-RingHom.coe_pow]

theorem Plus.blocks_cocycle {h : ℕ} {s : Fin d → ℕ} {U : GalK K → Mat d B} (hc : Continuous U)
    (h1 : U 1 = 1) (hmul : ∀ g g', U (g * g') = U g * (U g').map (P.a g))
    (htri : ∀ g, (U g).BlockTriangular s)
    (hφ : ∀ g j k, p ^ s j * P.φ^[h] (U g j k) = p ^ s k * U g j k)
    (hdR : ∀ i < h, ∃ W : Mat d (DeRhamPeriodRingPlus₂ p R), IsUnit W.det ∧
      ∀ g, (U g).map (fun x => P.j (P.φ^[i] x)) * W.map (P.b g) = W) :
    Continuous (fun g => blocks s (U g)) ∧ blocks s (U 1) = 1 ∧
      (∀ g g', blocks s (U (g * g')) = blocks s (U g) * (blocks s (U g')).map (P.a g)) ∧
      (∀ g j k, P.φ^[h] (blocks s (U g) j k) = blocks s (U g) j k) ∧
      ∀ i < h, ∃ W : Mat d (DeRhamPeriodRingPlus₂ p R), IsUnit W.det ∧
        ∀ g, (blocks s (U g)).map (fun x => P.j (P.φ^[i] x)) * W.map (P.b g) = W := by
  have hpB : (p : B) ≠ 0 := by
    simpa using (map_ne_zero P.q).2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have one : ∀ (A : Type) [CommRing A], blocks s (1 : Mat d A) = 1 := fun A _ => by
    ext j k
    by_cases e : j = k <;> simp [blocks, e]
  have map : ∀ {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') (V : Mat d A),
      blocks s (V.map f) = (blocks s V).map f := fun f V => by
    ext j k
    simp [blocks, apply_ite f]
  refine ⟨continuous_matrix fun j k => ?_, by rw [h1, one], fun g g' => ?_, fun g j k => ?_,
    fun i hi => ?_⟩
  · simp only [blocks]
    split_ifs
    exacts [hc.matrix_elem j k, continuous_const]
  · rw [hmul, blocks_mul (htri g) ((htri g').map _), map]
  · simp only [blocks]
    split_ifs with e
    · exact mul_left_cancel₀ (pow_ne_zero _ hpB) (e ▸ hφ g j k)
    · exact Function.iterate_fixed (map_zero _) h
  · obtain ⟨W, hW, e⟩ := hdR i hi
    obtain ⟨V, hV, hu, hWV⟩ := exists_blockTriangular s W hW
    simp only [← RingHom.coe_pow] at e ⊢
    have := V.invertibleOfIsUnitDet hu
    refine ⟨blocks s V, Matrix.isUnit_det_of_right_inverse (B := blocks s V⁻¹) ?_, fun g => ?_⟩
    · rw [← blocks_mul hV (Matrix.blockTriangular_inv_of_blockTriangular hV),
        Matrix.mul_inv_of_invertible, one]
    · have tri := (htri g).map (P.j.comp (P.φ ^ i))
      have := congrArg (blocks s) (hWV _ _ tri (e g))
      rwa [blocks_mul tri (hV.map _), map, map] at this

theorem exists_primitiveRoot_tilt (h : ℕ) : ∃ β ∈ kbar p O K,
    IsPrimitiveRoot β (p ^ (h + 1) - 1) ∧
    IsPrimitiveRoot (sharp p R (CompletedAlgebraicClosure O K) β) (p ^ (h + 1) - 1) := by
  have hq : 1 ≤ p ^ (h + 1) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have hp : (p : kbar p O K) = 0 := Subtype.ext (CharP.cast_eq_zero _ p)
  have : NeZero ((p ^ (h + 1) - 1 : ℕ) : kbar p O K) := ⟨by simp [hq, hp]⟩
  obtain ⟨β, hβ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (kbar p O K) (p ^ (h + 1) - 1)
  have hβ' := hβ.map_of_injective (f := (kbar p O K).val) Subtype.val_injective
  refine ⟨β, β.2, hβ', (map_pow ..).symm.trans ((congrArg _ hβ'.pow_eq_one).trans (map_one _)),
    fun l hl => hβ'.dvd_of_pow_eq_one l (kbar_eq_of_near (pow_mem β.2 l) (one_mem _) ?_)⟩
  simp [hl]

theorem norm_le_of_sum {C : Type} [NormedField C] [IsUltrametricDist C] (hp : ‖(p : C)‖ < 1)
    {h : ℕ} {ζ : C} (hζ : IsPrimitiveRoot ζ (p ^ (h + 1) - 1)) {z : Fin (h + 1) → C} {α : ℝ}
    (hα : 0 ≤ α) (hz : ∀ e : Fin (p ^ (h + 1) - 1),
      ‖∑ i : Fin (h + 1), (ζ ^ (e : ℕ)) ^ p ^ (i : ℕ) * z i‖ ≤ α)
    (k : Fin (h + 1)) : ‖z k‖ ≤ α := by
  have hp2 := (Fact.out : p.Prime).two_le
  have hq : 1 < p ^ (h + 1) := Nat.one_lt_pow h.succ_ne_zero hp2
  have h1 := (hζ.isOfFinOrder (by omega)).norm_eq_one
  have h0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hsum (i : Fin (h + 1)) (hi : i ≠ k) :
      ∑ e : Fin (p ^ (h + 1) - 1), (ζ ^ p ^ (i : ℕ) / ζ ^ p ^ (k : ℕ)) ^ (e : ℕ) = 0 := by
    have hlt (l : Fin (h + 1)) : p ^ (l : ℕ) < p ^ (h + 1) - 1 := by
      have : p ^ (l : ℕ) ≤ p ^ h := Nat.pow_le_pow_right (by omega) (by omega)
      have : 1 < p ^ h := Nat.one_lt_pow (by omega) hp2
      have : p ^ h * 2 ≤ p ^ (h + 1) := Nat.mul_le_mul_left _ hp2
      omega
    have hne : ζ ^ p ^ (i : ℕ) / ζ ^ p ^ (k : ℕ) ≠ 1 := fun h => hi (Fin.ext
      (Nat.pow_right_injective hp2 (hζ.pow_inj (hlt i) (hlt k) (eq_of_div_eq_one h))))
    rw [Fin.sum_univ_eq_sum_range (fun e => (ζ ^ p ^ (i : ℕ) / ζ ^ p ^ (k : ℕ)) ^ e), geom_sum_eq hne,
      div_pow, pow_right_comm, pow_right_comm _ (p ^ (k : ℕ)), hζ.pow_eq_one]
    simp
  have key : ∑ e : Fin (p ^ (h + 1) - 1), ((ζ ^ (e : ℕ)) ^ p ^ (k : ℕ))⁻¹ *
      ∑ i : Fin (h + 1), (ζ ^ (e : ℕ)) ^ p ^ (i : ℕ) * z i = ((p ^ (h + 1) - 1 : ℤ) : C) * z k := by
    have (e : ℕ) (i : Fin (h + 1)) : ((ζ ^ e) ^ p ^ (k : ℕ))⁻¹ * ((ζ ^ e) ^ p ^ (i : ℕ) * z i) =
        (ζ ^ p ^ (i : ℕ) / ζ ^ p ^ (k : ℕ)) ^ e * z i := by
      rw [div_pow, pow_right_comm, pow_right_comm ζ e]
      ring
    simp_rw [Finset.mul_sum, this]
    rw [Finset.sum_comm, Finset.sum_eq_single k (fun i _ hi => by rw [← Finset.sum_mul, hsum i hi,
      zero_mul]) (by simp)]
    simp [h0, hq.le]
  have hu := norm_intCast_eq_one hp (a := p ^ (h + 1) - 1) fun hd =>
    (Nat.prime_iff_prime_int.1 Fact.out).not_dvd_one
      ((dvd_sub_right (dvd_pow_self _ h.succ_ne_zero)).1 hd)
  rw [← one_mul ‖z k‖, ← hu, ← norm_mul, ← key]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hα fun e _ => by simpa [h1] using hz e

theorem Plus.exists_ι {h : ℕ} (hh : 0 < h) {x : B} (hx : P.φ^[h] x = x) :
    ∃ k w, (p : B) ^ k ≠ 0 ∧ p ^ k * x = P.ι w ∧ ∀ n, w.coeff n ^ p ^ h = w.coeff n := by
  obtain ⟨k, w, hw⟩ := P.zero h x hh hx
  refine ⟨k, w, pow_ne_zero _ ?_, hw, fun n => ?_⟩
  · rw [← map_natCast P.q]
    exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have h1 := (Function.Semiconj.iterate_right (fun x => (P.φ_ι x).symm) h w).trans
    (congrArg P.φ^[h] hw.symm)
  rw [← RingHom.coe_pow P.φ, map_mul, map_pow, map_natCast, RingHom.coe_pow, hx, hw] at h1
  rw [← iterate_frobenius_coeff, iota_injective (CompletedAlgebraicClosure O K) (a₁ := frobenius^[h] w) (a₂ := w)
    (by rw [← P.j_ι, h1, P.j_ι])]

theorem Plus.exists_q {x : B} (hx : P.φ x = x) : ∃ c, P.q c = x := by
  obtain ⟨k, w, hk, hw, hc⟩ := P.exists_ι one_pos hx
  have (n : ℕ) : ∃ a, ZMod.castHom (dvd_refl p) (PreTilt R p) a = w.coeff n := by
    let i := algebraMap (PreTilt R p) (FractionRing (PreTilt R p))
    obtain ⟨a, ha⟩ := (bot_le : _ ≤ (i.comp (ZMod.castHom (dvd_refl p) _)).fieldRange)
      ((Subfield.mem_bot_iff_pow_eq_self _ p).2 (by simpa using congrArg i (hc n)))
    exact ⟨a, IsFractionRing.injective _ _ ha⟩
  choose a ha using this
  refine ⟨WittVector.equiv p (WittVector.mk p a) / p ^ k, mul_left_cancel₀ hk ?_⟩
  have h0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [← map_natCast P.q, ← map_pow, ← map_mul, mul_div_cancel₀ _ (pow_ne_zero _ h0), P.q_coe,
    map_pow, map_natCast, hw, RingEquiv.symm_apply_apply]
  exact congrArg _ (WittVector.ext ha)

theorem Plus.sen {h : ℕ} (hh : 0 < h) {U : GalK K → Mat d B} (hc : Continuous U) (h1 : U 1 = 1)
    (hmul : ∀ g g', U (g * g') = U g * (U g').map (P.a g))
    (hφ : ∀ g j k, P.φ^[h] (U g j k) = U g j k)
    (hdR : ∀ i < h, ∃ W : Mat d (DeRhamPeriodRingPlus₂ p R), IsUnit W.det ∧
      ∀ g, (U g).map (fun x => P.j (P.φ^[i] x)) * W.map (P.b g) = W) :
    ∃ H : Subgroup (GalK K), IsOpen (H : Set (GalK K)) ∧ ∀ g ∈ H ⊓ inertia O K, U g = 1 := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_one.2 hh
  have hq : 1 < p ^ (h + 1) := Nat.one_lt_pow h.succ_ne_zero (Fact.out : p.Prime).one_lt
  have : NeZero (p ^ (h + 1) - 1) := ⟨by omega⟩
  obtain ⟨β, hk, hβ, hζ⟩ := exists_primitiveRoot_tilt (p := p) (O := O) (K := K) h
  let H := inertia O K
  have hHβ := mem_kbar.1 hk
  have hfix (g) (hg : g ∈ H) {x : B} (hx : P.φ^[h + 1] x = x) : P.a g x = x := by
    obtain ⟨k, w, hk, hw, hc⟩ := P.exists_ι hh hx
    refine mul_left_cancel₀ hk ?_
    conv_lhs => rw [← map_natCast (P.a g), ← map_pow, ← map_mul]
    rw [hw, P.a_ι]
    refine congrArg _ (WittVector.ext fun n => ?_)
    rcases eq_or_ne (w.coeff n) 0 with h0 | h0
    · simp [h0]
    obtain ⟨i, -, hi⟩ := hβ.eq_pow_of_pow_eq_one (ξ := w.coeff n) (mul_right_cancel₀ h0 (by
      rw [← pow_succ, Nat.sub_add_cancel hq.le, hc, one_mul]))
    rw [map_coeff, ← hi, map_pow, hHβ g hg]
  let f (i : Fin (h + 1)) : B →+* CompletedAlgebraicClosure O K := ((thetaP p R _).comp P.j).comp (P.φ ^ (i : ℕ))
  have hf (i x) : f i x = thetaP p R _ (P.j (P.φ^[i] x)) := by simp [f, RingHom.coe_pow]
  have hι (i : ℕ) (w) : P.φ^[i] (P.ι w) = P.ι (frobenius^[i] w) :=
    (Function.Semiconj.iterate_right (fun x => (P.φ_ι x).symm) i w).symm
  let r : H →* Matrix (Fin d × Fin (h + 1)) (Fin d × Fin (h + 1)) (CompletedAlgebraicClosure O K) :=
    { toFun g := Matrix.blockDiagonal fun i => (U g).map (f i)
      map_one' := by simp [h1, Matrix.blockDiagonal_one, ← Pi.one_def]
      map_mul' g g' := by
        have : (U g').map (P.a g) = U g' := Matrix.ext fun a b => hfix g g.2 (hφ _ a b)
        simp [hmul, this, ← Matrix.blockDiagonal_mul] }
  have hr (g : H) (a b i i') :
      (r g - 1) (a, i) (b, i') = if i = i' then f i ((U g - 1) a b) else 0 := by
    by_cases hi : i = i' <;> simp [r, Matrix.blockDiagonal_apply, Matrix.one_apply, apply_ite (f _), hi]
  have hU (g a b) : P.φ^[h + 1] ((U g - 1) a b) = (U g - 1) a b := by
    rw [← RingHom.coe_pow, Matrix.sub_apply, map_sub, RingHom.coe_pow, hφ, ← h1, hφ]
  choose W hW hUW using fun i : Fin (h + 1) => hdR i i.2
  refine Exists.elim (sen_of_coord p (qC p R _) (fun _ => norm_padicToCompletion_le_one) H (isClosed_inertia (p := p))
    (by simp [H]) r (fun n => ?_)
    (Matrix.blockDiagonal fun i => (W i).map (thetaP p R _)) ?_ (fun g => ?_)
    (fun e : Fin (p ^ (h + 1) - 1) × Fin d × Fin d => ∑ i : Fin (h + 1),
      (AddMonoidHom.mulLeft ((sharp p R _ β ^ (e.1 : ℕ)) ^ p ^ (i : ℕ))).comp
        (Matrix.entryAddMonoidHom _ (e.2.1, i) (e.2.2, i)))
    (fun e g X => ?_) (fun e X α hα hX => ?_) (fun g α hα hb a b => ?_) fun g e => ?_)
    fun V ⟨hV, hV1⟩ => ?_
  rotate_right
  · refine ⟨V, hV, fun g hg => Matrix.ext fun a b => sub_eq_zero.1 ?_⟩
    by_contra hx
    have h0 := hr ⟨g, hg.2⟩ a b 0 0
    rw [hV1 ⟨g, hg.2⟩ hg.1 hg.2, sub_self, if_pos rfl] at h0
    obtain ⟨c, hc⟩ := P.exists_q (x := ∏ i ∈ Finset.range (h + 1), P.φ^[i] ((U g - 1) a b)) (by
      rw [map_prod, Finset.prod_range_succ, Finset.prod_range_succ']
      simp_rw [← Function.iterate_succ_apply' P.φ]
      rw [hU, Function.iterate_zero_apply])
    have h2 : qC p R (CompletedAlgebraicClosure O K) c = f 0 (P.q c) := by simp [hf, P.j_q, qC]
    rw [hc, Finset.prod_range_succ', map_mul, Function.iterate_zero_apply, ← h0] at h2
    obtain rfl : c = 0 := by simpa using h2
    obtain ⟨i, hi, h3⟩ := Finset.prod_eq_zero_iff.1 (hc.symm.trans (map_zero _))
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_range.1 hi).le
    refine hx ((hU g a b).symm.trans ?_)
    rw [hl, Function.iterate_add_apply, h3, iterate_map_zero]
  · have hw (a b) : ∀ᶠ g : H in nhds 1, ∃ w, (U g - 1) a b = p ^ n * P.ι w :=
      ((((hc.comp continuous_subtype_val).sub continuous_const).matrix_elem a b).tendsto' 1 0
        (by simp [h1])).eventually (P.zero_nhds _ n hh) |>.mono fun g hg => hg (hU g a b)
    filter_upwards [Filter.eventually_all.2 fun a => Filter.eventually_all.2 (hw a)]
      with g hg a b
    obtain ⟨w, hw⟩ := hg a.1 b.1
    rw [hr]
    split_ifs
    · rw [hw, map_mul, map_pow, map_natCast, hf, hι, P.j_ι, thetaP_iota, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) (norm_theta_le _)
    · simp
  · rw [Matrix.det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => ((thetaP p R (CompletedAlgebraicClosure O K)).map_det (W i)).symm.trans_ne
      ((hW i).map _).ne_zero
  · rw [Matrix.blockDiagonal_map _ _ (smul_zero g)]
    simp only [r, MonoidHom.coe_mk, OneHom.coe_mk, ← Matrix.blockDiagonal_mul]
    refine congrArg _ (funext fun i => ?_)
    conv_rhs => rw [← hUW i g, Matrix.map_mul]
    congr 1
    ext a b
    simp [P.b_eq, theta_deRhamPlusAction, Subgroup.smul_def]
  · simp [Finset.smul_sum, Subgroup.smul_def, ← sharp_tiltGaloisAction, hHβ g g.2]
  · rw [AddMonoidHom.finsetSum_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hα.le fun i _ => by
      simpa [(hζ.isOfFinOrder (NeZero.ne _)).norm_eq_one] using hX _ _
  · rw [hr]
    split_ifs
    · exact norm_le_of_sum (IsC.norm_p (AlgClosureIntegers O K)) hζ (z := fun i => f i ((U g - 1) a.1 b.1)) hα.le
        (fun e => by simpa [hr, -Matrix.sub_apply] using hb (e, a.1, b.1)) _
    · simpa using hα.le
  · have hβq : (β ^ (e.1 : ℕ)) ^ p ^ (h + 1) = β ^ (e.1 : ℕ) := by
      rw [pow_right_comm, ← pow_sub_one_mul (by omega : p ^ (h + 1) ≠ 0), hβ.pow_eq_one, one_mul]
    have ht (i : ℕ) (x : PreTilt R p) : frobenius^[i] (teichmuller p x) = teichmuller p (x ^ p ^ i) :=
      WittVector.ext fun n => by
        rw [iterate_frobenius_coeff]
        cases n <;> simp [teichmuller_coeff_pos, (Fact.out : p.Prime).ne_zero, -map_pow]
    have hm (i : ℕ) (x y) : P.φ^[i] (x * y) = P.φ^[i] x * P.φ^[i] y := iterate_map_mul _ _ _ _
    obtain ⟨c, hc⟩ := P.exists_q (x := ∑ i ∈ Finset.range (h + 1),
      P.φ^[i] (P.ι (teichmuller p (β ^ (e.1 : ℕ))) * (U g - 1) e.2.1 e.2.2)) (by
      rw [map_sum, Finset.sum_range_succ, Finset.sum_range_succ']
      simp_rw [← Function.iterate_succ_apply' P.φ]
      rw [hm (h + 1), hU, hι, ht, hβq, Function.iterate_zero_apply])
    refine ⟨c, ?_⟩
    rw [qC, RingHom.comp_apply, ← P.j_q, hc, Finset.sum_range]
    simp [hr, hm, hι, ht, hf, P.j_ι, ← sharp_def, -Matrix.sub_apply, -map_sub, ← pow_mul,
      mul_comm (e.1 : ℕ)]

theorem Plus.unram {h : ℕ} (hh : 0 < h) {U : GalK K → Mat d B} (hc : Continuous U) (h1 : U 1 = 1)
    (hmul : ∀ g g', U (g * g') = U g * (U g').map (P.a g))
    (hφ : ∀ g j k, P.φ^[h] (U g j k) = U g j k) {H : Subgroup (GalK K)}
    (hH : IsOpen (H : Set (GalK K))) (hI : ∀ g ∈ H ⊓ inertia O K, U g = 1) :
    ∃ H' ≤ H, IsOpen (H' : Set (GalK K)) ∧ ∃ V : Mat d B, IsUnit V.det ∧
      ∀ g ∈ H', U g * V.map (P.a g) = V := by
  have near : ∀ k : ℕ, ∀ᶠ g in nhds 1, ∃ Y : Mat d (Ainf p R),
      ((p : Ainf p R) ^ k • Y).map P.ι = U g - 1 := fun k => by
    have : ∀ᶠ g in nhds 1, ∀ i j, ∃ w, (U g - 1) i j = p ^ k * P.ι w := by
      simp only [Filter.eventually_all]
      intro i j
      have ht : Filter.Tendsto (fun g => (U g - 1) i j) (nhds 1) (nhds 0) := by
        simpa [h1] using ((hc.sub continuous_const (g := fun _ => 1)).matrix_elem i j).tendsto 1
      filter_upwards [ht.eventually (P.zero_nhds h k hh)] with g hg
      refine hg ?_
      have := hφ 1 i j
      rw [h1, ← RingHom.coe_pow] at this
      rw [← RingHom.coe_pow, Matrix.sub_apply, map_sub, this, RingHom.coe_pow, hφ]
    filter_upwards [this] with g hg
    choose w hw using hg
    exact ⟨Matrix.of w, Matrix.ext fun i j => by simpa using (hw i j).symm⟩
  have inj : Function.Injective (P.ι.mapMatrix : Mat d _ → Mat d B) :=
    Matrix.map_injective fun a b e => iota_injective (CompletedAlgebraicClosure O K) (by rw [← P.j_ι, ← P.j_ι, e])
  obtain ⟨L, _, hL⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1
    ((near 1).and (hH.mem_nhds H.one_mem))
  choose Y hY using fun g : L.fixingSubgroup => (hL g.2).1
  have hu : ∀ g, P.ι.mapMatrix ((p : Ainf p R) ^ 1 • Y g + 1) = U g := fun g => by
    rw [map_add, map_one]
    exact eq_sub_iff_add_eq.1 (hY g)
  have ha : ∀ g (X : Mat d (Ainf p R)), P.ι.mapMatrix (X.map (WittVector.map (tiltGaloisAction₂ p O K g))) =
      (P.ι.mapMatrix X).map (P.a g) := fun g X => Matrix.ext fun i j => (P.a_ι g _).symm
  obtain ⟨V, hV, h⟩ := exists_witt_fixed L.fixingSubgroup_isOpen
    (fun g => (p : Ainf p R) ^ 1 • Y g + 1)
    (fun g g' => inj (by rw [map_mul, ha, hu, hu, hu, Subgroup.coe_mul, hmul]))
    (fun g hg => inj (by rw [hu, map_one, hI g ⟨(hL g.2).2, hg⟩]))
    (fun n => ((continuous_subtype_val.tendsto 1).eventually (near n)).mono fun g hg =>
      hg.imp fun Z hZ => inj (by rw [map_sub, hu, map_one]; exact hZ))
    fun g => ⟨Y g, by simp⟩
  refine ⟨_, fun g hg => (hL hg).2, L.fixingSubgroup_isOpen, P.ι.mapMatrix V,
    RingHom.map_det P.ι V ▸ hV.map P.ι, fun g hg => ?_⟩
  rw [← hu ⟨g, hg⟩, ← ha, ← map_mul, h ⟨g, hg⟩]

theorem Plus.admissible (ρ : GalK K →* GL (Fin d) ℚ_[p]) (H : Subgroup (GalK K))
    {E E' : Mat d B} {N : ℕ} (hE : E' * E = P.t ^ N • (1 : Mat d B)) {Y : Mat d (Polynomial B)}
    (hY : IsUnit Y.det) (h : ∀ g ∈ H, ((ρ g : Mat d ℚ_[p]).map P.q * E.map (P.a g)).map
      Polynomial.C * Y.map (P.act g) = E.map Polynomial.C * Y) :
    Admissible p R (Bst p R) H ρ := by
  let f : B →+* BdR p R := (toB p R).comp (P.j.comp P.φ)
  let ψ := Polynomial.eval₂RingHom f (p * toB p R P.u)
  have cris : ∀ {x}, x ∈ Bcris p R → x ∈ Bst p R := fun hx => Subring.subset_closure (.inl hx)
  have ψC : ∀ x, ψ (Polynomial.C x) = f x := by simp [ψ]
  have mem : ∀ y, ψ y ∈ Bst p R := fun y => by
    induction y using Polynomial.induction_on' with
    | add y z hy hz => exact map_add ψ y z ▸ add_mem hy hz
    | monomial n x =>
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial]
      exact mul_mem (cris (P.j_mem x)) (pow_mem (mul_mem (natCast_mem _ _)
        (Subring.subset_closure (.inr ⟨_, P.isU, rfl⟩))) n)
  have fa : ∀ g x, f (P.a g x) = act p R g (f x) := fun g x => by
    simp [f, P.φ_a, P.j_a, P.b_eq, act_toB]
  have ψa : ∀ g, ψ.comp (P.act g) = (act p R g : BdR p R →+* BdR p R).comp ψ := fun g => by
    ext x
    · simp [Per.act, ψC, fa]
    · simp [Per.act, ψ, f, P.φ_τ, P.j_τ, P.b_eq, act_toB, mul_sub]
  obtain ⟨s, hs, hst⟩ : ∃ s ∈ Bst p R, s * f P.t = 1 := by
    have h0 : toB p R (P.j P.t) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (P.isT.ne_zero (CompletedAlgebraicClosure O K))
    refine ⟨_, cris (mul_mem (toB_qp_mem_Bcris (CompletedAlgebraicClosure O K) (p : ℚ_[p])⁻¹)
      (Subring.subset_closure (.inr ⟨_, P.isT, inv_mul_cancel₀ h0⟩))), ?_⟩
    have : toB p R (qp p R (p : ℚ_[p])⁻¹) * p = 1 := by
      rw [← map_natCast ((toB p R).comp (qp p R)), RingHom.comp_apply, ← map_mul, ← map_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero), map_one, map_one]
    simp only [f, RingHom.comp_apply, P.φ_t, map_mul, map_natCast]
    rw [mul_mul_mul_comm, this, inv_mul_cancel₀ h0, one_mul]
  refine (admissible_iff (CompletedAlgebraicClosure O K) _ _ _).2 ⟨(E.map Polynomial.C * Y).map ψ,
    s ^ N • (Y⁻¹ * E'.map Polynomial.C).map ψ, fun i j => mem _,
    fun i j => mul_mem (pow_mem hs N) (mem _), mul_eq_one_comm.1 ?_, fun g hg => ?_⟩
  · have : (P.t ^ N • (1 : Mat d B)).map Polynomial.C =
        Polynomial.C (P.t ^ N) • (1 : Mat d (Polynomial B)) := by
      ext i j : 2
      simp [Matrix.one_apply, apply_ite Polynomial.C]
    rw [Matrix.smul_mul, ← Matrix.map_mul, mul_assoc, ← mul_assoc _ _ Y, ← Matrix.map_mul, hE, this,
      Matrix.smul_mul, one_mul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hY]
    ext i j
    simp [Matrix.one_apply, apply_ite ψ, ψC, ← mul_pow, hst]
  · have e1 : ∀ Z : Mat d (Polynomial B), (Z.map ψ).map (act p R g) = (Z.map (P.act g)).map ψ :=
      fun Z => by ext i j; exact (DFunLike.congr_fun (ψa g) _).symm
    have e2 : (E.map Polynomial.C).map (P.act g) = (E.map (P.a g)).map Polynomial.C := by
      ext i j : 2
      simp [Per.act]
    have e3 : deRhamRepMatrix p R ρ g = (((ρ g : Mat d ℚ_[p]).map P.q).map Polynomial.C).map ψ := by
      ext i j
      simp [deRhamRepMatrix, ψC, f, P.φ_q, P.j_q]
    rw [e1, e3, ← Matrix.map_mul, Matrix.map_mul (f := P.act g), e2, ← mul_assoc, ← Matrix.map_mul,
      h g hg]

theorem exists_twist (ρ : GalK K →* GL (Fin d) ℚ_[p]) (hρ : Continuous ρ)
    (hdR : Admissible p R ⊤ ⊤ ρ) : ∃ (ρ' : GalK K →* GL (Fin d) ℚ_[p]) (M : Mat d (DeRhamPeriodRingPlus₂ p R)),
      Continuous ρ' ∧ M.det ≠ 0 ∧
      (∀ g, (ρ' g : Mat d ℚ_[p]).map (qp p R) * M.map (deRhamPlusAction p R g) = M) ∧
      ∀ H, Admissible p R (Bst p R) H ρ' → Admissible p R (Bst p R) H ρ := by
  obtain ⟨χ, t, hχ, ht, hfil, hgt, -⟩ := exists_chi p O K
  obtain ⟨M, N, -, -, hMN, hM⟩ := (admissible_iff (CompletedAlgebraicClosure O K) _ _ _).1 hdR
  have inj := IsFractionRing.injective (DeRhamPeriodRingPlus₂ p R) (BdR p R)
  have h0 : toB p R t ≠ 0 := (map_ne_zero_iff _ inj).2 (ht.ne_zero (CompletedAlgebraicClosure O K))
  obtain ⟨n, M', hM'⟩ : ∃ (n : ℕ) (M' : Mat d (DeRhamPeriodRingPlus₂ p R)),
      M'.map (toB p R) = toB p R t ^ n • M := by
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
      (nonZeroDivisors (DeRhamPeriodRingPlus₂ p R)) fun x : Fin d × Fin d => M x.1 x.2
    obtain ⟨n, u, e⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (nonZeroDivisors.coe_ne_zero b) (irreducible_of_fil hfil)
    choose m hm using hb
    refine ⟨n, Matrix.of fun i j => ↑u⁻¹ * m (i, j), ?_⟩
    ext i j
    rw [Matrix.map_apply, Matrix.of_apply, map_mul, hm, e, Algebra.smul_def, ← mul_assoc, ← map_mul,
      Units.inv_mul_cancel_left, map_pow]
    rfl
  let c : GalK K →* ℚ_[p]ˣ := ((Units.map (algebraMap ℤ_[p] ℚ_[p] : _ →* _)).comp χ ^ n)⁻¹
  have hc : Continuous c := ((continuous_subtype_val.units_map _ |>.comp hχ).pow n).inv
  let q := (toB p R).comp (qp p R)
  have hct : ∀ g, q (c g) * act p R g (toB p R t ^ n) = toB p R t ^ n := fun g => by
    have : q (c g) * q (χ g : ℤ_[p]) ^ n = 1 := by
      rw [← map_pow, ← map_mul, ← map_one q]
      exact congrArg q (by simp [c])
    rw [map_pow, act_toB, hgt, map_mul, mul_pow, ← mul_assoc]
    exact (congrArg (· * _) this).trans (one_mul _)
  let ρ' : GalK K →* GL (Fin d) ℚ_[p] :=
    ⟨⟨fun g => c g • ρ g, by simp⟩, fun g g' => Units.ext (by simp [smul_smul, mul_comm])⟩
  have key : ∀ g (A : Mat d (BdR p R)), deRhamRepMatrix p R ρ' g * (toB p R t ^ n • A).map (act p R g) =
      toB p R t ^ n • (deRhamRepMatrix p R ρ g * A.map (act p R g)) := fun g A => by
    have e1 : deRhamRepMatrix p R ρ' g = q (c g) • deRhamRepMatrix p R ρ g := by
      ext
      simp [deRhamRepMatrix, ρ', q, Units.smul_def]
    have e2 : (toB p R t ^ n • A).map (act p R g) =
        act p R g (toB p R t ^ n) • A.map (act p R g) := by ext; simp
    rw [e1, e2, smul_mul_smul_comm, hct]
  refine ⟨ρ', M', ?_, fun e => ?_, fun g => Matrix.map_injective inj ?_, fun H hH => ?_⟩
  · exact Units.continuous_iff.2 ⟨(Units.continuous_val.comp hc).smul
      (Units.continuous_val.comp hρ), by
        simpa only [← map_inv] using! ((Units.continuous_val.comp hc).smul
          (Units.continuous_val.comp hρ)).comp continuous_inv⟩
  · have := RingHom.map_det (toB p R) M'
    rw [e, map_zero, RingHom.mapMatrix_apply, hM', Matrix.det_smul] at this
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ h0))
      (Matrix.isUnit_det_of_right_inverse hMN).ne_zero this.symm
  · have : (M'.map (deRhamPlusAction p R g)).map (toB p R) = (M'.map (toB p R)).map (act p R g) := by
      ext
      simp [act_toB]
    simp only
    rw [Matrix.map_mul, this, Matrix.map_map, hM']
    exact (key g M).trans (congrArg _ (hM g trivial))
  · obtain ⟨A, A', hA, hA', hAA, h⟩ := (admissible_iff (CompletedAlgebraicClosure O K) _ _ _).1 hH
    have cris : ∀ {x}, x ∈ Bcris p R → x ∈ Bst p R := fun hx => Subring.subset_closure (.inl hx)
    have hn := pow_ne_zero n h0
    refine (admissible_iff (CompletedAlgebraicClosure O K) _ _ _).2 ⟨(toB p R t ^ n)⁻¹ • A, toB p R t ^ n • A',
      fun i j => mul_mem ?_ (hA i j), fun i j => mul_mem (pow_mem (cris (toB_mem_Bcris
        (ht.choose_spec.2.mem_Acris (CompletedAlgebraicClosure O K)))) n) (hA' i j), ?_,
      fun g hg => smul_right_injective _ hn ?_⟩
    · rw [← inv_pow]
      exact pow_mem (cris (Subring.subset_closure (.inr ⟨t, ht, inv_mul_cancel₀ h0⟩))) n
    · rw [smul_mul_smul_comm, inv_mul_cancel₀ hn, hAA, one_smul]
    · simp only [← key, smul_inv_smul₀ hn, h g hg]

variable (p O K) in
theorem exists_fix_roots : ∃ H : Subgroup (GalK K), IsOpen (H : Set (GalK K)) ∧
    ∀ g ∈ H, ∀ ζ : CompletedAlgebraicClosure O K, ζ ^ p ^ 2 = 1 → g • ζ = ζ := by
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K) (p ^ 2)
  refine ⟨_, stabilizer_isOpen_of_isIntegral z, fun g (hg : g z = z) ζ h => ?_⟩
  obtain ⟨i, -, rfl⟩ := (hz.map_of_injective (toC O K).injective).eq_pow_of_pow_eq_one h
  rw [smul_pow', smul_toCompletion, hg]

theorem Plus.monodromy
    (split : ∀ M : Mat d (DeRhamPeriodRingPlus₂ p R), M.det ≠ 0 → ∃ h s E, P.IsEigen M h s E)
    (ext : ∀ (H : Subgroup (GalK K)) h, IsOpen (H : Set (GalK K)) →
      (∀ g ∈ H, ∀ ζ : CompletedAlgebraicClosure O K, ζ ^ p ^ 2 = 1 → g • ζ = ζ) → 0 < h →
      P.Ext (H ⊓ inertia O K) h)
    (ρ : GalK K →* GL (Fin d) ℚ_[p]) (hρ : Continuous ρ) (hdR : Admissible p R ⊤ ⊤ ρ) :
    ∃ H : Subgroup (GalK K), IsOpen (H : Set (GalK K)) ∧ Admissible p R (Bst p R) H ρ := by
  obtain ⟨ρ', M, hρ', hM0, hM, htw⟩ := exists_twist ρ hρ hdR
  obtain ⟨h, s, E, hE⟩ := split M hM0
  obtain ⟨U, hU, hc, h1, hmul, htri, hφ, hW⟩ := P.exists_cocycle ρ' hρ' hM hE
  obtain ⟨bc, b1, bmul, bφ, bW⟩ := P.blocks_cocycle hc h1 hmul htri hφ hW
  obtain ⟨H₁, hH₁, hI₁⟩ := P.sen hE.pos bc b1 bmul bφ bW
  obtain ⟨H₂, hH₂, hμ⟩ := exists_fix_roots p O K
  let H := H₁ ⊓ H₂
  have hH : IsOpen (H : Set (GalK K)) := hH₁.inter hH₂
  have hI := fun g (hg : g ∈ H ⊓ inertia O K) => hI₁ g ⟨hg.1.1, hg.2⟩
  obtain ⟨H', hle, hH', V, hV, hUV⟩ := P.unram hE.pos bc b1 bmul bφ hH hI
  let _ : Algebra ℚ B := (P.q.comp (algebraMap ℚ ℚ_[p])).toAlgebra
  obtain ⟨Y, hY, hUY⟩ := P.devissage _ h (Fact.out : p.Prime).ne_zero hE.pos 
    (ext H h hH (fun g hg => hμ g hg.2) hE.pos)
    s U hc hmul htri hφ hI hW
  obtain ⟨N, E', hE'⟩ := hE.inv
  refine ⟨H', hH', htw _ (P.admissible ρ' H' hE' (Y := Y * V.map Polynomial.C) ?_ fun g hg => ?_)⟩
  · rw [Matrix.det_mul]
    exact hY.mul (by simpa [RingHom.map_det] using hV.map Polynomial.C)
  · have hn : ∀ x ∈ H ⊓ inertia O K, g⁻¹ * x * g ∈ H ⊓ inertia O K := fun x hx =>
      ⟨H.mul_mem (H.mul_mem (H.inv_mem (hle hg)) hx.1) (hle hg),
        (inferInstance : (inertia O K).Normal).conj_mem' x hx.2 g⟩
    have hC : (V.map Polynomial.C).map (P.act g) = (V.map (P.a g)).map Polynomial.C := by
      ext i j : 2
      simp [Per.act]
    rw [hU, Matrix.map_mul, Matrix.map_mul, hC, mul_assoc, ← mul_assoc _ (Y.map _), hUY g hn,
      mul_assoc, ← Matrix.map_mul, hUV g hg]

end PeriodRingTheory
