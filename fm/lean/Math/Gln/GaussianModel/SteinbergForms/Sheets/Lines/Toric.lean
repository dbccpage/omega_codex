import Gln.GaussianModel.SteinbergForms.Sheets.Lines.RootsOfUnityNodes
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.HarnackHolomorphic

noncomputable section
namespace SteinbergForms.Sheets.Lines
open GaussianFoundations Maass RankTwoForms Filter Topology SteinbergRankThree Polynomial Finset Matrix
open SteinbergRankThree.Half (Cl Coef)
open Fintype (card)
open scoped Kronecker

abbrev block {σ : Scale} (β : ℝ) (i : σ) : ℕ := ⌊β * σ.N i⌋₊ + 1

structure Shape where
  β : ℝ
  D : ℕ
  β_pos : 0 < β
  D_pos : 0 < D

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {R R' : Type} [CommRing R] [CommRing R']
  {ι : σ → Type} [∀ i, Fintype (ι i)] {k d q : ℕ} {ε : ℝ} {y z ζ : Cl} {𝕜 : Coef}

def Small (ε : ℝ) (A : ∀ i, Matrix (ι i) (ι i) R) : Prop := ∀ᶠ i in σ.𝒰, Nonempty (ι i) ∧ ∃ r, Thin r (A i) ∧ r ≤ ε * card (ι i)

omit [SteinbergRankThree.Datum] in
theorem Small.imp {A : ∀ i, Matrix (ι i) (ι i) R} {B : ∀ i, Matrix (ι i) (ι i) R'} (h : Small ε A) (k : ∀ i r, Thin r (A i) → Thin r (B i)) : Small ε B :=
  h.mono fun i => .imp_right (.imp fun r => .imp_left (k i r))

theorem Small.rank_le {A : ∀ i, Matrix (ι i) (ι i) Cl} (h : Small ε A) (C : Chart ι) : (ordOp K C A).rank ≤ ε :=
  (rank_ordOp_le ..).trans (ordRank_le_of_rank (h.mono fun _ => And.left) fun _ l => h.mono fun _ ⟨_, _, t, k⟩ => by grw [t.rank_le, k, l.lt])

def integers : Subring Cl :=
  { carrier := {c | ‖c‖ ≤ 1}, one_mem' := by simp, zero_mem' := by simp, neg_mem' := by simp
    mul_mem' a b := (norm_mul_le_of_le a b).trans (by simp), add_mem' := Zeros.add_le }

theorem norm_le_of_dvd {a b : integers} : a ∣ b → ‖b.1‖ ≤ ‖a.1‖ | ⟨c, e⟩ => e ▸ (norm_mul_le_of_le le_rfl c.2).trans_eq (mul_one _)

theorem exists_int (h : ‖z‖ ≤ 1) : ∃ 𝕜 : Coef, z ∈ 𝕜.int := (Coef.eventually_mem z).exists.imp fun _ m => ⟨m, h⟩

theorem exists_kills {α κ : Type} [Fintype α] [DecidableEq α] [Nonempty α] (B : κ → α → 𝕜.int) (s : Finset κ) :
    ∃ π : Matrix α α 𝕜.int, Thin #s (1 - π) ∧ ∀ a ∈ s, π *ᵥ B a = 0 := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨1, by simpa using .zero, by simp⟩
  | cons a s _ h =>
    obtain ⟨π, t, h⟩ := h
    obtain ⟨u, m⟩ := Finite.exists_max fun u => ‖((π *ᵥ B a) u).1‖₊
    have this (v) : ∃ c, c * (π *ᵥ B a) u = (π *ᵥ B a) v :=
      ⟨⟨((π *ᵥ B a) v).1 / ((π *ᵥ B a) u).1, div_mem ((π *ᵥ B a) v).2.1 ((π *ᵥ B a) u).2.1, by rw [nnnorm_div]; exact div_le_one_of_le₀ (m v) zero_le⟩,
        Subtype.ext (div_mul_cancel_of_imp fun e => by simpa [e] using m v)⟩
    choose c e using this
    let P : Matrix α α 𝕜.int := (of fun v (_ : Unit) => c v) * of fun (_ : Unit) v => if v = u then (1 : 𝕜.int) else 0
    refine ⟨(1 - P) * π, ?_, (forall_mem_cons ..).2 ⟨?_, fun b m => by rw [← mulVec_mulVec, h b m, mulVec_zero]⟩⟩
    · rw [card_cons, sub_mul, one_mul, ← sub_add]; exact t.add (.mul ⟨Unit, _, _, _, by simp, rfl⟩ _)
    · rw [← mulVec_mulVec, sub_mulVec, one_mulVec, sub_eq_zero]
      generalize π *ᵥ B a = x at e
      funext v; simp [P, mulVec, dotProduct, Matrix.mul_apply, e]

def nodes (k : ℕ) (z : R) (b : ℕ) : R := z ^ (b % ℓ ^ k)

theorem periodic_nodes (k) (z : R) : (nodes k z).Periodic (ℓ ^ k) := by simp [nodes]
theorem comp_nodes (φ : R →+* R') (k z) : φ ∘ nodes k z = nodes k (φ z) := by ext; simp [nodes]
theorem nodes_of_root {z : R} (h : z ^ d = 1) (e : d * q = ℓ ^ k) : nodes k z = (z ^ ·) := funext fun b => (pow_eq_pow_mod b (by simp [← e, pow_mul, h])).symm
theorem periodic_of_root {z : R} (h : z ^ d = 1) (e : d * q = ℓ ^ k) : (nodes k z).Periodic d := by simp [nodes_of_root h e, pow_add, h]

theorem isCyclic_nodes [IsDomain R] {z : R} (h : IsPrimitiveRoot z d) (e : d * q = ℓ ^ k) : IsCyclic (nodes k z) d :=
  have p : 0 < d := Nat.pos_of_mul_pos_right ((NeZero.pos _).trans_eq e.symm)
  ⟨p, periodic_of_root h.1 e, by simpa [nodes_of_root h.1 e, newtonBasisPolynomial₂] using (X_pow_sub_C_eq_prod h p (one_pow d)).symm⟩

def Agree (k d : ℕ) (t z y : R) : Prop := ∀ r, newtonBasisPolynomial₂ (fun b => nodes k z (d * r + b)) d - newtonBasisPolynomial₂ (nodes k y) d ∈ (Ideal.span {t}).map C

theorem agree_of_dvd {t z y : R} (p : (nodes k y).Periodic d) (h : t ∣ z - y) : Agree k d t z y := fun r => by
  rw [← Ideal.mk_ker (I := .span {t}), ← ker_mapRingHom, RingHom.sub_mem_ker_iff, coe_mapRingHom, map_newtonBasis, map_newtonBasis]
  congr 1; ext b
  simp only [Function.comp, ← p.nat_mul r b]
  simp [nodes, Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 h), mul_comm, add_comm]

namespace Shape
variable (S : Shape)

abbrev len (k : ℕ) (i : σ) : ℕ := ℓ ^ k * block S.β i
abbrev ToricModelIndex (k : ℕ) (i : σ) := Fin (S.D * S.len k i) × Fin (S.len k i)
instance : NeZero S.D := .of_pos S.D_pos

def toric (k s c : ℕ) (z : R) (i : σ) : Matrix (S.ToricModelIndex k i) (S.ToricModelIndex k i) R := model (nodes k z) _ _ (s * S.len k i) c

theorem map_toric (φ : R →+* R') (k s c z) (i : σ) : (S.toric k s c z i).map φ = S.toric k s c (φ z) i := by rw [toric, map_model, comp_nodes, toric]

theorem toric_mem {A : Subring R} {z} (h : z ∈ A) (k s c) (i : σ) (u v) : S.toric k s c z i u v ∈ A :=
  (show _ = S.toric k s c z i from S.map_toric A.subtype k s c ⟨z, h⟩ i) ▸ Subtype.property _

theorem ordinary_toric (h : ‖z‖ ≤ 1) (k s c) : Ordinary (S.toric (σ := σ) k s c z) := (exists_int h).elim fun 𝕜 m => .of_int 𝕜 (S.toric_mem m k s c)

variable (σ) in
theorem exists_congruent (s c : ℕ) (m : y ∈ 𝕜.int) (p : (nodes k y).Periodic d) (e : d * q = ℓ ^ k) (ε0 : 0 < ε) :
    ∃ π : ∀ i : σ, Matrix (S.ToricModelIndex k i) (S.ToricModelIndex k i) 𝕜.int, (Small ε fun i => 1 - (π i).map 𝕜.int.subtype) ∧
      ∀ {R : Type} [CommRing R] (φ : 𝕜.int →+* R) {t z}, Agree k d t z (φ ⟨y, m⟩) → ∀ i u v,
        t ^ ⌈ε * S.β / 64 * q * σ.N i⌉₊ ∣ ((π i).map φ * (S.toric k s c z i - S.toric k s c (φ ⟨y, m⟩) i)) u v := by
  obtain ⟨d0, q0⟩ := CanonicallyOrderedAdd.mul_pos.1 ((NeZero.pos _).trans_eq e.symm)
  have := S.β_pos
  choose κ _ B l h using fun i : σ => exists_columns (S.D * S.len k i) (S.len k i) (s * S.len k i) c ⌈ε * S.β / 64 * q * σ.N i⌉₊
    (y := nodes k (⟨y, m⟩ : 𝕜.int)) (fun b => Subtype.ext (p b)) d0
  choose π t z using fun i => exists_kills (B i)ᵀ univ
  refine ⟨π, ?_, fun φ t x a i u v => ?_⟩
  · filter_upwards [(σ.tendsto_cast.const_mul_atTop (r := ε * S.β / 64 * q) (by positivity)).eventually_ge_atTop 2] with i two
    refine ⟨inferInstance, _, by simpa [Matrix.map_sub] using ((t i).mono (l i)).map 𝕜.int.subtype, ?_⟩
    have a : (d * (⌈ε * S.β / 64 * q * σ.N i⌉₊ + 1) : ℝ) ≤ ε / 32 * S.len k i := by
      rw [len, ← e]; push_cast
      grw [Nat.ceil_lt_add_one (by positivity), ← Nat.lt_floor_add_one]; nlinarith [d.cast_nonneg (α := ℝ)]
    have b : (S.len k i : ℝ) ≤ S.D * S.len k i := mod_cast Nat.le_mul_of_pos_left _ S.D_pos
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    generalize S.len k i = L at a b
    push_cast; grw [a]; nlinarith [show 0 ≤ ε * L by positivity]
  · have := h i (π i) (Matrix.ext fun u a => congrFun (z i a (mem_univ a)) u) φ (nodes k x) (.span {t}) (by rw [comp_nodes]; exact a) u v
    rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton, comp_nodes] at this

variable (σ) in
theorem exists_norm_le (s c : ℕ) (y : integers) (p : (nodes k y.1).Periodic d) (e : d * q = ℓ ^ k) (ε0 : 0 < ε) :
    ∃ (𝕜 : Coef) (π : ∀ i : σ, Matrix (S.ToricModelIndex k i) (S.ToricModelIndex k i) Cl), y.1 ∈ 𝕜.int ∧ (∀ i u v, π i u v ∈ 𝕜.int) ∧ (Small ε fun i => 1 - π i) ∧
      ∀ {t z}, Agree k d t z y → ∀ i u v, ‖(π i * (S.toric k s c z.1 i - S.toric k s c y.1 i)) u v‖ ≤ (‖t.1‖ ^ (ε * S.β / 64 * q)) ^ σ.N i := by
  obtain ⟨𝕜, m⟩ := exists_int y.2
  obtain ⟨π, l, h⟩ := S.exists_congruent σ s c m p e ε0
  refine ⟨𝕜, _, m, fun i u v => (π i u v).2, l, fun {t z} a i u v => ?_⟩
  have le : 𝕜.int ≤ integers := fun _ h => h.2
  have := congr($(Matrix.map_mul (f := integers.subtype) (L := (π i).map (Subring.inclusion le)) (M := S.toric k s c z i - S.toric k s c y i)) u v)
  rw [Matrix.map_sub _ (map_sub _), map_toric, map_toric, map_apply] at this
  refine (congrArg norm this).ge.trans ((norm_le_of_dvd (h (Subring.inclusion le) a i u v)).trans ?_)
  · have := S.β_pos
    rw [Subring.coe_pow, norm_pow, ← Real.rpow_mul_natCast (norm_nonneg _), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) t.2 (by positivity) (Nat.le_ceil _)

theorem affine_mem (s c n : ℕ) (T : Chart (S.ToricModelIndex (σ := σ) k)) {Q B : ∀ i : σ, Matrix (S.ToricModelIndex k i) (S.ToricModelIndex k i) Cl} (hQ : ∀ i u v, Q i u v ∈ 𝕜) (hB : ∀ i u v, B i u v ∈ 𝕜)
    (h : ∀ i, ∀ z ∈ disc k, ∀ u v, ‖(Q i * (S.toric k s c (z ^ n) i - B i)) u v‖ ≤ 1) :
    (fun z => ordOp K T fun i => Q i * (S.toric k s c (z ^ n) i - B i)) ∈ holo K k := by
  let m (i) := (Q i).map C * (S.toric k s c (X ^ n : Cl[X]) i - (B i).map C)
  have ev (z i) : (m i).map (eval z) = Q i * (S.toric k s c (z ^ n) i - B i) := by
    rw [← coe_evalRingHom, Matrix.map_mul, Matrix.map_sub _ (map_sub _), map_toric]; simp [Function.comp_def]
  simp only [← ev] at h ⊢
  refine IsSlowPoly.mem_holo ⟨⟨𝕜, fun i u v j => ?_⟩, ⟨(c + 3) * (ℓ ^ k * n) * ((S.D + 1) * ℓ ^ k * (⌈S.β⌉₊ + 1)), .of_forall fun i u v => ?_⟩, .of_forall h, fun ε ε0 => ?_⟩ T
  · simp only [m, Matrix.mul_apply, finsetSum_coeff, map_apply, coeff_C_mul, Matrix.sub_apply, coeff_sub, coeff_C]
    refine sum_mem fun w _ => mul_mem (hQ ..) (sub_mem ?_ (by split; exacts [hB .., zero_mem _]))
    have := S.map_toric (mapRingHom (Int.castRingHom Cl)) k s c (X ^ n) i
    simp only [coe_mapRingHom, Polynomial.map_pow, map_X] at this
    simp [← this]
  · refine natDegree_sum_le_of_forall_le _ _ fun w _ => (natDegree_C_mul_le ..).trans (natDegree_sub_C.trans_le ?_)
    refine (natDegree_model _ _ (w := ℓ ^ k * n) (fun b => by simp [nodes]; gcongr; exact (Nat.mod_lt _ (NeZero.pos _)).le) ..).trans ?_
    have : block S.β i ≤ ⌈S.β⌉₊ * σ.N i + σ.N i := add_le_add (Nat.floor_le_of_le (by push_cast; grw [← Nat.le_ceil])) (σ.N_pos i)
    grw [len, this]; exact le_of_eq (by ring)
  have := S.β_pos
  filter_upwards [Ioo_mem_nhdsGT (show 0 < ε * S.β / 64 by positivity)] with η ⟨η0, l⟩ z hz
  obtain ⟨𝕜, mem⟩ := exists_int (integers.pow_mem (show ‖z‖ ≤ 1 by
    simpa using Zeros.add_le ((pow_le_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)).1 (hz.out.trans (Nat.cast_inv_le_one _))) norm_one.le) n)
  obtain ⟨π, small, h⟩ := S.exists_congruent σ s c mem (periodic_nodes k _) (mul_one _) ε0
  refine ordRank_le_of_rank (((σ.tendsto_cast.const_mul_atTop η0).eventually_ge_atTop 1).mono fun _ l =>
    ⟨(Zeros.jetEquiv _).symm ⟨0, Nat.floor_pos.2 l⟩, 0, 0⟩) fun ε' lt => small.mono fun i ⟨_, r, ⟨κ, _, V, V', le, e⟩, le'⟩ => ?_
  set G := S.toric k s c (X ^ n : Cl[X]) i - S.toric k s c (C (z ^ n)) i
  let J := (Zeros.jordan Cl ⌊η * σ.N i⌋₊ |> aeval).toLinearMap ∘ₗ taylor z
  have kill {f} (h : (X - C z) ^ ⌊η * σ.N i⌋₊ ∣ f) : J f = 0 := by
    have this (j : ℕ) (u v : Fin ⌊η * σ.N i⌋₊) (l : u < j) : (Zeros.jordan Cl _ ^ j) u v = 0 := by
      induction j generalizing u with
      | zero => simp at l
      | succ j h => rw [pow_succ', Matrix.mul_apply]; exact sum_eq_zero fun w _ => by simp only [Zeros.jordan, of_apply] at h ⊢; split; exacts [by rw [h w (by omega), mul_zero], zero_mul _]
    obtain ⟨g, rfl⟩ := h
    simp [J, show Zeros.jordan Cl ⌊η * σ.N i⌋₊ ^ ⌊η * σ.N i⌋₊ = 0 from Matrix.ext fun u v => this _ u v u.2]
  have fix (a b) : G.map (J · a b) = V * (V' * G.map (J · a b)) := by
    rw [← Matrix.mul_assoc, ← e, sub_mul, one_mul, eq_comm, sub_eq_self]
    ext u v
    have := kill ((pow_dvd_pow _ ((Nat.floor_le_ceil _).trans (by rw [Nat.cast_one, mul_one]; gcongr))).trans (h (C.comp 𝕜.int.subtype) (t := X - C z) (z := X ^ n)
      (agree_of_dvd (periodic_nodes _ _) (by simpa using sub_dvd_pow_sub_pow X (C z) n)) i u v))
    change J (∑ w, C (π i u w).1 * G w v) = 0 at this
    simpa [C_mul', Matrix.sum_apply, Matrix.mul_apply] using congr($this a b)
  have : onJets η z (fun y i => (m i).map (eval y) - (m i).map (eval z)) i =
      ((1 : Matrix (Jet Cl ⌊η * σ.N i⌋₊) (Jet Cl ⌊η * σ.N i⌋₊) Cl) ⊗ₖ (Q i * V)) * of fun (p : Jet Cl ⌊η * σ.N i⌋₊ × κ) (q : Jet Cl ⌊η * σ.N i⌋₊ × S.ToricModelIndex k i) =>
        (V' * G.map (J · (Zeros.jetEquiv _ p.1) (Zeros.jetEquiv _ q.1))) p.2 q.2 := by
    ext ⟨a, u⟩ ⟨b, v⟩
    have this (y) : ((m i).map (eval y) - (m i).map (eval z)) u v = (∑ w, Q i u w • G w v).eval y := by
      have : G.map (evalRingHom y) = S.toric k s c (y ^ n) i - S.toric k s c (z ^ n) i := by rw [Matrix.map_sub _ (map_sub _), map_toric, map_toric]; simp
      rw [ev, ev, ← mul_sub, sub_sub_sub_cancel_right, ← this]; simp [Matrix.mul_apply, eval_finsetSum]
    simp only [onJets, actOn, of_apply, this, Zeros.jetMul_poly]
    trans (Q i * G.map (J · (Zeros.jetEquiv _ a) (Zeros.jetEquiv _ b))) u v
    · simp [Matrix.sum_apply, Matrix.mul_apply, J]
    · rw [fix, ← Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]; simp [Fintype.sum_prod_type, Matrix.one_apply] 
  grw [this, rank_mul_le_left, rank_le_card_width, Fintype.card_prod, Fintype.card_prod _ (S.ToricModelIndex k i), Nat.cast_mul, Nat.cast_mul, le, le', lt.lt, mul_left_comm]

end Shape
end SteinbergForms.Sheets.Lines
