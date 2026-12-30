import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Twist.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Twist.Descent

noncomputable section
namespace ShtukaTheory.Abelian.Twist
open Matrix Polynomial Filter Topology
open scoped Kronecker

set_option linter.unusedSectionVars false

variable {ι ι' κ δ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype δ] [DecidableEq ι] [DecidableEq ι']
  [DecidableEq κ] [DecidableEq δ] {ℓ : ℕ} [Fact ℓ.Prime]

theorem map_smul_eq {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (c : R) (A : Matrix ι κ R) :
    (c • A).map f = f c • A.map f := by ext; simp

theorem map_ratCast_eq {R R' : Type} [Field R] [Field R'] (f : R →+* R') (A : Matrix ι κ ℚ) :
    (A.map ((↑) : ℚ → R)).map f = A.map (↑) := by ext; simp

theorem ratCast_mul (A : Matrix ι κ ℚ) (B : Matrix κ δ ℚ) :
    (A * B).map ((↑) : ℚ → ℂ) = A.map ((↑) : ℚ → ℂ) * B.map ((↑) : ℚ → ℂ) := Matrix.map_mul (f := Rat.castHom ℂ)

theorem hodgeEnd_map {R R' : Type} [Field R] [Field R'] (f : R →+* R') {μ : Matrix ι ι ℂ} {u} (h : u ∈ hodgeEnd R μ) :
    u.map f ∈ hodgeEnd R' μ := by
  induction h using Submodule.span_induction with
  | mem y h => obtain ⟨a, c, rfl⟩ := h; exact Submodule.subset_span ⟨a, c, map_ratCast_eq f a⟩
  | zero => simp
  | add x y _ _ a b => rw [Matrix.map_add _ (map_add f)]; exact add_mem a b
  | smul c y _ a => rw [map_smul_eq]; exact Submodule.smul_mem _ _ a

theorem commute_of_hodgeEnd {μ u : Matrix ι ι ℂ} (h : u ∈ hodgeEnd ℂ μ) : Commute u μ := by
  induction h using Submodule.span_induction with
  | mem y h => obtain ⟨a, c, rfl⟩ := h; exact c
  | zero => simp
  | add x y _ _ a b => exact a.add_left b
  | smul c y _ a => exact a.smul_left c

theorem exists_components {K L : Type} [Field K] [Field L] (j : K →+* L) (u : Matrix ι κ L) :
    ∃ (α : Type) (s : Finset α) (c : α → L) (w : α → Matrix ι κ K), u = ∑ a ∈ s, c a • (w a).map j ∧
      ∀ (A : Matrix ι ι K) (B : Matrix κ κ K), A.map j * u = u * B.map j → ∀ a, A * w a = w a * B := by
  classical
  let := j.toAlgebra
  let b := Module.Free.chooseBasis K L
  refine ⟨_, Finset.univ.biUnion fun x : ι × κ => (b.repr (u x.1 x.2)).support, b, fun a => u.map (b.coord a), ?_,
    fun A B h a => ?_⟩
  · ext x y
    conv_lhs => rw [← b.linearCombination_repr (u x y), Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
      (fun x : ι × κ => (b.repr (u x.1 x.2)).support) (Finset.mem_univ (x, y))) _ (by simp), Matrix.sum_apply]
    exact Finset.sum_congr rfl fun a _ => mul_comm (j _) _
  · ext x y
    have e (c : K) (z : L) : j c * z = c • z := rfl
    have := congrArg (b.coord a) (congrFun₂ h x y)
    simp only [mul_apply, map_apply, mul_comm (u _ _), e, map_sum, map_smul, smul_eq_mul] at this ⊢
    simpa only [mul_comm] using this

variable (M : Hodge ℓ) {μ : Matrix ι ι ℂ} {μ' : Matrix ι' ι' ℂ} {ρ : GalQ → Matrix ι ι ℚ_[ℓ]}
  {ρ' : GalQ → Matrix ι' ι' ℚ_[ℓ]}

theorem faltings_complex (j : ℚ_[ℓ] →+* ℂ) (m : M.IsMotive 1 μ ρ) (e : μ * μ = μ) {u}
    (h : ∀ᶠ σ in 𝓝 1, Commute ((ρ σ).map j) u) : u ∈ hodgeEnd ℂ μ := by
  obtain ⟨α, s, c, w, k, l⟩ := exists_components j u
  rw [k]
  exact sum_mem fun a _ => Submodule.smul_mem _ _ (hodgeEnd_map j (M.faltings m e (h.mono fun σ h => l _ _ h a)))

theorem exists_submotive (j : ℚ_[ℓ] →+* ℂ) (m : M.IsMotive 1 μ ρ) (I : Matrix ι κ ℂ)
    (h : ∀ τ : ℂ →+* ℂ, ∃ ν : Matrix κ κ ℂ, ν * ν = ν ∧ μ * I.map τ = I.map τ * ν) :
    ∃ (n : ℕ) (μ' : Matrix (Fin n) (Fin n) ℂ) (ρ' : GalQ → Matrix (Fin n) (Fin n) ℚ_[ℓ])
      (c : Matrix (Fin n) κ ℂ) (f : Matrix ι (Fin n) ℂ), M.IsMotive 1 μ' ρ' ∧ μ' * μ' = μ' ∧
      f * c = I ∧ ∀ᶠ σ in 𝓝 1, ∀ A : Matrix κ κ ℂ, (ρ σ).map j * I = I * A → (ρ' σ).map j * c = c * A := by
  obtain ⟨n, f, r, e, p, z⟩ := exists_rational I
  rw [ratCast_mul] at p
  have e' := congrArg (·.map ((↑) : ℚ → ℂ)) e
  simp only [ratCast_mul, Matrix.map_one _ Rat.cast_zero Rat.cast_one] at e'
  have p' (τ : ℂ →+* ℂ) := congrArg (·.map τ) p
  simp only [Matrix.map_mul, map_ratCast_eq] at p'
  have de := M.deligne (f := f) (μ' := r.map ((↑) : ℚ → ℂ) * μ * f.map ((↑) : ℚ → ℂ)) m
    fun a b k => by simpa [e] using congrArg (r *ᵥ ·) k
  have jf := map_ratCast_eq j f
  generalize f.map ((↑) : ℚ → ℂ) = F at *
  generalize r.map ((↑) : ℚ → ℂ) = R at *
  have cancel {α : Type} {A B : Matrix (Fin n) α ℂ} (k : F * A = F * B) : A = B := by
    simpa [← Matrix.mul_assoc, e'] using congrArg (R * ·) k
  have st : μ * F = F * (R * μ * F) := by
    have := z (μ - F * R * μ) fun τ => by
      obtain ⟨ν, -, k⟩ := h τ
      rw [Matrix.sub_mul, Matrix.mul_assoc _ μ, k, ← Matrix.mul_assoc, p', sub_self]
    simpa only [Matrix.sub_mul, sub_eq_zero, Matrix.mul_assoc] using this
  have sq := z (μ * μ - μ) fun τ => by
    obtain ⟨ν, l, k⟩ := h τ
    rw [Matrix.sub_mul, Matrix.mul_assoc, k, ← Matrix.mul_assoc, k, Matrix.mul_assoc, l, sub_self]
  rw [Matrix.sub_mul, sub_eq_zero] at sq
  obtain ⟨ρ', m', k⟩ := de st
  refine ⟨n, _, ρ', R * I, F, m', cancel ?_, by rw [← Matrix.mul_assoc, p], k.mono fun σ k A l => cancel ?_⟩
  · rw [← Matrix.mul_assoc, ← st, Matrix.mul_assoc, ← st, ← Matrix.mul_assoc, sq]
  · have := congrArg (·.map j) k
    simp only [Matrix.map_mul, jf] at this
    rw [← Matrix.mul_assoc, ← this, Matrix.mul_assoc, ← Matrix.mul_assoc F, p, l, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, p]

theorem IsWeil.det {D : ℕ} {q : ℝ} {A : Matrix κ κ ℂ} (h : IsWeil D q A) :
    IsIntegral ℤ A.det ∧ ‖A.det‖ ^ 2 = q ^ Fintype.card κ := by
  obtain ⟨P, m, -, e, w⟩ := h
  rw [det_eq_prod_roots_charpoly, ← charpoly_natDegree_eq_dim A, (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots]
  have : ∀ z ∈ A.charpoly.roots, aeval z P = 0 := fun _ => aeval_root e
  generalize A.charpoly.roots = s at this
  induction s using Multiset.induction with
  | empty => simp [isIntegral_one]
  | cons z s ih =>
    obtain ⟨a, b⟩ := ih fun z h => this z (by simp [h])
    have k := this z (by simp)
    rw [Multiset.prod_cons]
    exact ⟨IsIntegral.mul ⟨P, m, k⟩ a, by rw [norm_mul, mul_pow, b, w z k, Multiset.card_cons, pow_succ']⟩

theorem abs_le_one {p : ℕ} {v : AbsoluteValue Qbar ℝ} (hv : IsPrimeOver p v) {a : Qbar} (h : IsIntegral ℤ a) : v a ≤ 1 := by
  let w : Valuation Qbar NNReal := ⟨⟨⟨fun x => ⟨v x, v.nonneg x⟩, Subtype.ext v.map_zero⟩, Subtype.ext v.map_one,
    fun x y => Subtype.ext (v.map_mul x y)⟩, hv.ultra⟩
  exact (Valuation.integer.integers w).mem_of_integral h.tower_top

theorem IsWeil.slope {D p : ℕ} {A : Matrix κ κ ℂ} (h : IsWeil D p A) {v} (hv : IsPrimeOver p v) (e : Qbar →+* ℂ)
    {a : Qbar} (ha : e a = A.det) {t : ℝ} (ht : v a = (p : ℝ) ^ (-t)) : 0 ≤ t ∧ t ≤ Fintype.card κ := by
  obtain ⟨i, n⟩ := h.det
  rw [← ha] at i n
  have lt : (1 : ℝ) < p := mod_cast hv.prime.one_lt
  have pos : 0 < v a := by rw [ht]; positivity
  have le (b) (h : IsIntegral ℤ (e b)) : v b ≤ 1 := abs_le_one hv ((isIntegral_algHom_iff e.toIntAlgHom e.injective).1 h)
  have k := le a i
  have l := le (p ^ Fintype.card κ / a) <| by
    convert i.map (starRingEnd ℂ).toIntAlgHom
    rw [map_div₀, div_eq_iff (by simpa using pos)]
    simpa using ((Complex.conj_mul' (e a)).trans (by exact_mod_cast n : _ = (p : ℂ) ^ Fintype.card κ)).symm
  rw [map_div₀, div_le_one pos, map_pow, hv.apply_eq, ht, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity),
    Real.rpow_le_rpow_left_iff lt] at l
  rw [ht, ← Real.rpow_zero p, Real.rpow_le_rpow_left_iff lt] at k
  constructor <;> linarith

theorem eq_zero_of_trace {ν : Matrix κ κ ℂ} (h : ν * ν = ν) (t : ν.trace.re ≤ 0) : ν = 0 ∧ ν.trace.re = 0 := by
  have i : IsIdempotentElem (toLin' ν) := (toLin'_mul ν ν).symm.trans (congrArg _ h)
  have := (LinearMap.IsIdempotentElem.isProj_range _ i).trace
  rw [Matrix.trace_toLin'_eq] at this
  rw [this, Complex.natCast_re] at t
  have z : Module.finrank ℂ (LinearMap.range (toLin' ν)) = 0 := by exact_mod_cast t.antisymm (by positivity)
  have : ν = 0 := by simpa [LinearMap.range_eq_bot] using z
  simp [this]

theorem idempotent_shift [Nonempty κ] {ν : Matrix κ κ ℂ} (h : ν * ν = ν) {k : ℤ}
    (a : 0 ≤ Fintype.card κ * k + ν.trace.re) (b : Fintype.card κ * k + ν.trace.re ≤ Fintype.card κ) :
    (ν + (k : ℂ) • 1) * (ν + (k : ℂ) • 1) = ν + (k : ℂ) • 1 := by
  have pos : (0 : ℝ) < Fintype.card κ := by positivity
  rcases lt_trichotomy k 0 with l | rfl | l
  · have l' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    obtain ⟨e, t⟩ := eq_zero_of_trace (IsIdempotentElem.one_sub h) (by simp; nlinarith)
    obtain rfl := sub_eq_zero.1 e
    obtain rfl : k = -1 := by exact_mod_cast l'.antisymm (by simp at a; nlinarith)
    simp
  · simpa using h
  · have l' : (1 : ℝ) ≤ k := by exact_mod_cast l
    obtain ⟨rfl, t⟩ := eq_zero_of_trace h (by nlinarith)
    obtain rfl : 1 = k := by exact_mod_cast l'.antisymm (by nlinarith)
    simp

def kroneckerColumn (i : Matrix ι κ ℂ) (c : Matrix ι' Unit ℂ) : Matrix (ι × ι') κ ℂ := of fun a b => i a.1 b * c a.2 ()

theorem kronecker_mul_tensor (A : Matrix δ ι ℂ) {α : Type} (B : Matrix α ι' ℂ) (i : Matrix ι κ ℂ) (c : Matrix ι' Unit ℂ) :
    A ⊗ₖ B * kroneckerColumn i c = kroneckerColumn (A * i) (B * c) := by
  ext a b
  exact (congrFun₂ (mul_kronecker_mul A i B c) a (b, ())).symm

theorem kroneckerColumn_mul_smul (i : Matrix ι κ ℂ) (c : Matrix ι' Unit ℂ) (β : Matrix κ κ ℂ) (k : ℂ) :
    kroneckerColumn (i * β) (k • c) = kroneckerColumn i c * (k • β) := by
  ext a b
  simp only [kroneckerColumn, mul_apply, of_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

structure Twisted (j : ℚ_[ℓ] →+* ℂ) (ρ : GalQ → Matrix ι ι ℚ_[ℓ]) (μ' : Matrix ι' ι' ℂ) (ρ' : GalQ → Matrix ι' ι' ℚ_[ℓ])
    (β : GalQ → Matrix κ κ ℂ) (ϑ : GalQ → ℂ) (i : Matrix ι κ ℂ) (q : Matrix κ ι ℂ) (i' : Matrix ι' Unit ℂ)
    (q' : Matrix Unit ι' ℂ) : Prop where
  left : ∀ᶠ σ in 𝓝 1, Summand ((ρ σ).map j) (β σ) i q
  right : ∀ᶠ σ in 𝓝 1, Summand ((ρ' σ).map j) (ϑ σ • 1) i' q'
  hodge : i' * q' ∈ hodgeEnd ℂ μ'
  weil (p₀) : ∃ᶠ σ in 𝓝 1, ∃ p v D D', IsPrimeOver p v ∧ p₀ ≤ p ∧ IsFrob v p σ ∧ IsWeil D p (β σ) ∧ IsWeil D' p (ϑ σ • β σ)

variable {j : ℚ_[ℓ] →+* ℂ} {β : GalQ → Matrix κ κ ℂ} {ϑ : GalQ → ℂ} {i : Matrix ι κ ℂ} {q : Matrix κ ι ℂ}
  {i' : Matrix ι' Unit ℂ} {q' : Matrix Unit ι' ℂ} {w : ℤ}

theorem Twisted.map (h : Twisted j ρ μ' ρ' β ϑ i q i' q') (τ : ℂ →+* ℂ) :
    Twisted (τ.comp j) ρ μ' ρ' (fun σ => (β σ).map τ) (fun σ => τ (ϑ σ)) (i.map τ) (q.map τ) (i'.map τ) (q'.map τ) where
  left := h.left.mono fun _ k => k.map τ
  right := h.right.mono fun _ k => by simpa [map_smul_eq] using k.map τ
  hodge := by simpa only [Matrix.map_mul] using hodgeEnd_map τ h.hodge
  weil p₀ := (h.weil p₀).mono fun σ ⟨p, v, D, D', a, b, c, d, e⟩ =>
    ⟨p, v, D, D', a, b, c, d.map τ, map_smul_eq τ (ϑ σ) (β σ) ▸ e.map τ⟩

theorem Twisted.types [Nonempty κ] (h : Twisted j ρ μ' ρ' β ϑ i q i' q') (m : M.IsMotive 1 μ ρ) (e : μ * μ = μ)
    (m' : M.IsMotive w μ' ρ') : w = 0 ∧ ∃ ν : Matrix κ κ ℂ, ν * ν = ν ∧ (μ ⊗ₖ 1 + 1 ⊗ₖ μ') * kroneckerColumn i i' = kroneckerColumn i i' * ν := by
  have o := h.left.self_of_nhds.one
  have o' := h.right.self_of_nhds.one
  have en := faltings_complex M j m e (h.left.mono fun _ k => k.commute)
  have s := Summand.of_commute o (commute_of_hodgeEnd en).symm
  have s' := (Summand.of_commute o' (commute_of_hodgeEnd h.hodge).symm).incl
  replace s' : μ' * i' = (q' * μ' * i').trace • i' := by
    rw [s']
    generalize q' * μ' * i' = x
    ext; simp [mul_apply, trace, mul_comm]
  obtain ⟨k, hk⟩ := M.types (y := fun a => i' a ()) m'
    (fun z => by simpa [mul_apply, congrFun z] using congrFun₂ o' () ()) (funext fun a => congrFun₂ s' a ())
  obtain ⟨p₁, h₁⟩ := M.shimuraTaniyama j m o en
  obtain ⟨p₂, h₂⟩ := M.shimuraTaniyama j m' o' h.hodge
  obtain ⟨σ, ⟨p, v, D, D', hv, le, fr, w₁, w₂⟩, ⟨l, r⟩, h₁, h₂⟩ :=
    ((h.weil (p₁ + p₂)).and_eventually ((h.left.and h.right).and (h₁.and h₂))).exists
  obtain ⟨a, ea, va, -⟩ := h₁ p v hv (by omega) fr
  obtain ⟨b, eb, vb, nb⟩ := h₂ p v hv (by omega) fr
  rw [l.eq] at ea
  replace eb : M.e b = ϑ σ := by simpa [r.eq] using eb
  have lt : (1 : ℝ) < p := mod_cast hv.prime.one_lt
  constructor
  · have := w₂.det.2
    rw [det_smul, norm_mul, mul_pow, w₁.det.2, mul_eq_right₀ (by positivity), norm_pow, pow_right_comm, ← eb, nb,
      pow_eq_one_iff_of_nonneg (by positivity) Fintype.card_ne_zero, zpow_eq_one_iff_right₀ (by positivity) lt.ne'] at this
    simpa using this
  have id : q * μ * i * (q * μ * i) = q * μ * i := by rw [← (s.mul s).eq, e]
  obtain ⟨lo, hi⟩ := w₂.slope hv M.e (a := b ^ Fintype.card κ * a) (by simp [ea, eb])
    (t := Fintype.card κ * k + (q * μ * i).trace.re) <| by
      rw [map_mul, map_pow, va, vb, hk, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_add (by positivity),
        Complex.intCast_re]
      ring_nf
  refine ⟨_, idempotent_shift id lo hi, ?_⟩
  rw [Matrix.add_mul, kronecker_mul_tensor, kronecker_mul_tensor, s.incl, s', hk, Matrix.mul_add, ← kroneckerColumn_mul_smul, ← one_smul ℂ (q * μ * i), ← kroneckerColumn_mul_smul]
  simp

theorem Twisted.exists_motive [Nonempty κ] (h : Twisted j ρ μ' ρ' β ϑ i q i' q') (m : M.IsMotive 1 μ ρ) (e : μ * μ = μ)
    (m' : M.IsMotive w μ' ρ') :
    ∃ (n : ℕ) (μ : Matrix (Fin n) (Fin n) ℂ) (ρ : GalQ → Matrix (Fin n) (Fin n) ℚ_[ℓ])
      (c : Matrix (Fin n) κ ℂ), M.IsMotive 1 μ ρ ∧ μ * μ = μ ∧ (∀ y, c *ᵥ y = 0 → y = 0) ∧
      ∀ᶠ σ in 𝓝 1, (ρ σ).map j * c = c * (ϑ σ • β σ) := by
  obtain rfl := (h.types M m e m').1
  obtain ⟨n, μ₁, ρ₁, c, f, m₁, e₁, k, l⟩ := exists_submotive M j (M.tensor m m') (kroneckerColumn i i') fun τ => by
    rw [show (kroneckerColumn i i').map τ = kroneckerColumn (i.map τ) (i'.map τ) by ext; simp [kroneckerColumn]]
    exact ((h.map τ).types M m e m').2
  refine ⟨n, μ₁, ρ₁, c, m₁, e₁, fun y z => funext fun a => ?_, ?_⟩
  · have : (q ⊗ₖ q' * kroneckerColumn i i') *ᵥ y = 0 := by simp [← k, ← mulVec_mulVec, z]
    rw [kronecker_mul_tensor, h.left.self_of_nhds.one, h.right.self_of_nhds.one] at this
    simpa [kroneckerColumn, mulVec, dotProduct, one_apply] using congrFun this (a, ())
  · filter_upwards [l, h.left, h.right] with σ l a b
    refine l _ ?_
    rw [show (ρ σ ⊗ₖ ρ' σ).map j = (ρ σ).map j ⊗ₖ (ρ' σ).map j by ext; simp, kronecker_mul_tensor, a.incl, b.incl, ← kroneckerColumn_mul_smul]
    simp

theorem trace_rational {A : Matrix ι ι ℚ_[ℓ]} {P : ℤ[X]} (h : A.charpoly = P.map (Int.castRingHom _)) :
    (∃ a : ℚ, A.trace = a) ∧ ∀ B : Matrix ι ι ℚ_[ℓ], A * B = 1 → ∃ a : ℚ, B.trace = a := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨⟨0, by simp⟩, fun _ _ => ⟨0, by simp⟩⟩
  refine ⟨⟨-P.coeff (Fintype.card ι - 1), by simp [trace_eq_neg_charpoly_coeff, h]⟩, fun B e => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ, A.charpolyRev.coeff (Fintype.card ι - 1) = c := by
    rw [← reverse_charpoly, coeff_reverse, h, coeff_map]
    exact ⟨_, rfl⟩
  refine ⟨-((-1) ^ Fintype.card ι * ((-1) ^ Fintype.card ι * P.coeff 0 : ℚ)⁻¹ * c), ?_⟩
  rw [← inv_eq_right_inv e, trace_eq_neg_charpoly_coeff, charpoly_inv _ (.of_mul_eq_one _ e),
    show (-1 : ℚ_[ℓ][X]) ^ Fintype.card ι = C ((-1) ^ Fintype.card ι) by simp, ← C_mul, coeff_C_mul, hc,
    det_eq_sign_charpoly_coeff, h]
  simp

theorem exists_motive [Nonempty κ] {H : Subgroup GalQ} {S : Finset ℕ} {V : GalQ → Matrix δ δ ℚ_[ℓ]}
    {T : GalQ → Matrix ι ι ℚ_[ℓ]} (hV : IsRep H S V) (hT : IsRep H S T) {s : Matrix δ κ ℂ} {r : Matrix κ δ ℂ}
    (frob : ∀ p₀, ∃ᶠ σ in 𝓝 1, ∃ p v, IsPrimeOver p v ∧ p₀ ≤ p ∧ IsFrob v p σ)
    (m : M.IsMotive 1 μ ρ) (e : μ * μ = μ) (b : GL ι ℚ_[ℓ]) (hb : ∀ σ ∈ H, ρ σ * b = b * T σ)
    (left : ∀ σ ∈ H, Summand ((T σ).map j) (β σ) i q) (right : ∀ σ ∈ H, Summand ((V σ).map j) (ϑ σ • β σ) s r) :
    ∃ (n : ℕ) (μ : Matrix (Fin n) (Fin n) ℂ) (ρ : GalQ → Matrix (Fin n) (Fin n) ℚ_[ℓ])
      (c : Matrix (Fin n) κ ℂ), M.IsMotive 1 μ ρ ∧ μ * μ = μ ∧ (∀ y, c *ᵥ y = 0 → y = 0) ∧
      ∀ᶠ σ in 𝓝 1, (ρ σ).map j * (c * r) = c * r * (V σ).map j := by
  have near : ∀ᶠ σ in 𝓝 1, σ ∈ H := hV.isOpen.mem_nhds H.one_mem
  obtain ⟨p₀, hp⟩ : ∃ p₀, ∀ {p}, p₀ ≤ p → p ∉ S :=
    ⟨S.sup id + 1, fun le h => Nat.not_succ_le_self _ (le.trans (Finset.le_sup (f := id) h))⟩
  have inv (σ : H) : T σ * T σ.1⁻¹ = 1 := by rw [← hT.mul σ.2 (inv_mem σ.2), mul_inv_cancel, hT.one]
  let R : H →* Matrix (δ × ι) (δ × ι) ℚ_[ℓ] :=
    { toFun σ := V σ ⊗ₖ (T σ.1⁻¹)ᵀ
      map_one' := by simp [hV.one, hT.one]
      map_mul' σ τ := by
        simp only [Subgroup.coe_mul, _root_.mul_inv_rev, hV.mul σ.2 τ.2, hT.mul (inv_mem τ.2) (inv_mem σ.2), transpose_mul,
          mul_kronecker_mul] }
  have hR (σ : H) : R σ = V σ ⊗ₖ (T σ.1⁻¹)ᵀ := rfl
  obtain ⟨n, w, μ', ρ', i', q', m', k, en⟩ := M.henniart j (ρ := R) (p₀ := p₀) (y := fun a => (s * q) a.1 a.2) (ϑ := ϑ)
    hV.isOpen
    (continuous_matrix fun x y => (hV.continuous_hom.matrix_elem x.1 y.1).mul
      ((hT.continuous_hom.comp continuous_inv).matrix_elem y.2 x.2))
    (fun p v σ hv le f => by
      have := inv σ
      rw [hT.unramified hv (hp le) σ.2 f, Matrix.one_mul] at this
      simp [hR, this, hV.unramified hv (hp le) σ.2 f])
    (fun p v f σ hv le fr => by
      obtain ⟨P, a, -⟩ := hV.weil hv (hp le) σ.2 fr
      obtain ⟨Q, b, -⟩ := hT.weil hv (hp le) σ.2 fr
      obtain ⟨x, hx⟩ := (trace_rational a).1
      obtain ⟨y, hy⟩ := (trace_rational b).2 _ (inv σ)
      exact ⟨x * y, by simp [hR, trace_kronecker, hx, hy]⟩)
    (fun z => by
      have z : s * q = 0 := Matrix.ext fun x y => congrFun z (x, y)
      have : r * s * (q * i) = 0 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc s, z]; simp
      simp [(left 1 H.one_mem).one, (right 1 H.one_mem).one] at this)
    (fun σ => by
      have : (V σ).map j * (s * q) * (T σ.1⁻¹).map j = ϑ σ • (s * q) := by
        rw [← Matrix.mul_assoc, (right σ σ.2).incl, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.mul_assoc s, ← (left σ σ.2).proj, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.map_mul, inv]
        simp
      generalize s * q = y at this
      ext a
      refine Eq.trans ?_ (congrFun₂ this a.1 a.2)
      simp only [hR, mulVec, dotProduct, Fintype.sum_prod_type_right, mul_apply, map_apply,
        kroneckerMap_apply, transpose_apply, map_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have sb {σ} (h : σ ∈ H) : Summand (ρ σ) (T σ) b.1 (b⁻¹).1 :=
    ⟨b.inv_mul, hb σ h, by rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hb σ h, Units.mul_inv_cancel_right]⟩
  have tw : Twisted j ρ μ' ρ' β ϑ _ _ i' q' := ⟨near.mono fun σ h => ((sb h).map j).trans (left σ h), k, en, fun p₁ =>
    ((frob (p₀ + p₁)).and_eventually near).mono fun σ ⟨⟨p, v, hv, le, f⟩, h⟩ => ⟨p, v, _, _, hv, by omega, f,
      ((hT.isWeil hv (hp (by omega)) h f).map j).summand (left σ h),
      ((hV.isWeil hv (hp (by omega)) h f).map j).summand (right σ h)⟩⟩
  obtain ⟨n, μ₁, ρ₁, c, m₁, e₁, inj, l⟩ := tw.exists_motive M m e m'
  refine ⟨n, μ₁, ρ₁, c, m₁, e₁, inj, ?_⟩
  filter_upwards [l, near] with σ l h
  rw [← Matrix.mul_assoc, l, Matrix.mul_assoc, Matrix.mul_assoc, (right σ h).proj]

end ShtukaTheory.Abelian.Twist
