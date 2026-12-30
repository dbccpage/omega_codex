import Gln.Reciprocity.FontaineMazur.Local.Parameters.WeilDeligne.Functor
import Gln.Reciprocity.FontaineMazur.Local.Parameters.WeilDeligne.SymmetricPowers
import Gln.Reciprocity.FontaineMazur.Local.Parameters.WeilDeligne.Pure
import Gln.Reciprocity.FontaineMazur.Local.Parameters.Product
import Gln.Reciprocity.FontaineMazur.Local.Monodromy.Purity

open Filter FontaineMazurTheory.Character

namespace FontaineMazurTheory.Local.Parameters

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime] {𝔔 : ∀ p, PrimeAbove Ω p}
  {σ : PadicAlgCl ℓ →+* ℂ} {𝒮 : Set (Parameter 𝔔)} {P Q : Parameter 𝔔} {w w' j : ℕ} {τ τ' : Gal(Ω/ℚ) → PadicAlgCl ℓ}
  {p : Nat.Primes} {W : WeierstrassCurve ℤ} {ρ : Gal(Ω/ℚ) →* Matrix (Fin 2) (Fin 2) ℤ_[ℓ]}

namespace WeilDeligne

theorem setting (𝔓 : PrimeAbove Ω p) (ne : (p : ℕ) ≠ ℓ) : Monodromy.Setting ℓ p 𝔓.ideal :=
  ⟨eigenvalueBound Ω ℓ, p.2, ne, 𝔓.isMaximal, 𝔓.mem⟩

theorem det_eq (h : Periods.IsCohomologyOf W ρ) (ne : (p : ℕ) ≠ ℓ) {𝔓 : PrimeAbove Ω p} {φ : 𝔓.group} (deg : HasDegree j φ) :
    algebraMap _ (PadicAlgCl ℓ) (ρ φ).det = (p : ℕ) ^ j := by
  obtain ⟨χ, tate⟩ := exists_isTate Ω ℓ
  obtain ⟨bad, ar, frob⟩ := h.exists_bad
  have cont : Continuous (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)) := (continuous_algebraMap ℚ_[ℓ] _).comp continuous_subtype_val
  refine (congrFun (Continuous.ext_on (dense_goodFrobenius Ω bad) (cont.comp h.continuous.matrix_det) tate.isArithmetic.continuous
    fun g ⟨q, good⟩ => ?_) φ).trans (by simpa only [inv_inv] using (setting 𝔓 ne).tate_eq tate deg)
  simp [(frob good).2, tate.apply ⟨good.1, fun m => good.2 (Finset.mem_singleton.1 m ▸ ar.ell_mem), good.3⟩]

omit [IsGalois ℚ Ω] [IsAlgClosed Ω] in
theorem belongs_add (a : Belongs σ 𝒮 w τ P) (b : Belongs σ 𝒮 w τ' Q) : Belongs σ 𝒮 w (τ + τ') (P + Q) :=
  ⟨add_mem a.mem b.mem, by filter_upwards [a.traces, b.traces] with p x y j φ deg; simp [x j φ deg, y j φ deg, add_div]⟩

theorem sqrt_pow (p j : ℕ) : ((√p : ℝ) : ℂ) ^ (j * 2) = p ^ j := mul_comm 2 j ▸ sqrt_pow_two_mul p j

theorem special_one (p j : ℕ) : special p 1 j = (1 + p ^ j) / ((√p : ℝ) : ℂ) ^ j := by simp [special, add_comm]

theorem special_add_two (p : Nat.Primes) (i j : ℕ) : special p (i + 2) j = special p 1 j * special p (i + 1) j - special p i j := by
  have ne := pow_ne_zero j (sqrt_ne_zero p)
  rw [special_one]
  simp only [special, ← sqrt_pow p j, pow_mul]
  generalize ((√(p : ℕ) : ℝ) : ℂ) ^ j = x at ne
  rw [geom_sum_succ (n := i + 2), geom_sum_succ (n := i + 1)]
  field_simp
  ring

omit [IsAlgClosed Ω] in
theorem exists_belongs_tate (sys : IsSystem 𝒮) (h : Periods.IsCohomologyOf ⟨1, 0, 0, 0, (p : ℕ)⟩ ρ) :
    ∃ P, Belongs σ 𝒮 1 (fun g => algebraMap _ _ (ρ g).trace) P ∧ ∀ j φ, HasDegree j φ → P.trace p j φ = special p 1 j := by
  obtain ⟨P, mem, -, almost, steinberg⟩ := sys.curves ⟨1, 0, 0, 0, (p : ℕ)⟩ (by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    have : (0 : ℤ) < (p : ℕ) := mod_cast p.2.pos
    nlinarith)
  refine ⟨P, ⟨AddSubmonoid.subset_closure mem, ?_⟩, by simpa only [special_one] using steinberg p rfl⟩
  obtain ⟨bad, ar, frob⟩ := h.exists_bad
  filter_upwards [almost, eventually_good bad] with q ⟨α, β, prod, sum, eq⟩ good j φ deg
  obtain ⟨ψ, one⟩ := (𝔔 q).exists_degree 1
  obtain ⟨tr, det⟩ := frob (one.isGoodFrobenius good)
  have := ar.unramified _ (((one.pow j).inv_mul (j := 0) (by simpa using deg)).mem_inertiaOutside good) (ψ ^ j).val
  rw [← Subgroup.coe_mul, mul_inv_cancel_left] at this
  have power m : σ (algebraMap _ _ (ρ ψ ^ m).trace) = α ^ m + β ^ m := by
    have t : σ (algebraMap _ _ (ρ ψ).trace) = α + β := by simp [tr, sum]
    have step (B A : Matrix (Fin 2) (Fin 2) ℤ_[ℓ]) : (B * A * A).trace = A.trace * (B * A).trace - A.det * B.trace := by
      simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
    induction m using Nat.twoStepInduction with
    | zero => norm_num [map_ofNat]
    | one => simpa using t
    | more m a b =>
      rw [pow_succ, pow_succ, step, ← pow_succ]
      simp only [map_sub, map_mul, a, b, t, det, map_natCast, ← prod]; ring
  simp only [eq j φ deg, this, Subgroup.coe_pow, map_pow, power, mul_one]

end WeilDeligne

namespace LocalFunctor

open WeilDeligne

variable (F : LocalFunctor σ (𝔔 p))

variable (𝒮 w τ) in
structure Has (t t' : ℕ → (𝔔 p).group → ℂ) : Prop where
  isArithmetic : ∃ bad, IsArithmetic bad ⊤ w τ
  mem : τ ∈ F.domain
  galois : ∀ j φ, 0 < j → HasDegree j φ → normalise σ w (F.trace τ) j φ = t j φ
  parameter : ∃ P, Belongs σ 𝒮 w τ P ∧ ∀ j φ, HasDegree j φ → P.trace p j φ = t' j φ

variable (h : IsComplete σ 𝒮) {s s' t t' : ℕ → (𝔔 p).group → ℂ}
include h

variable {F} in
theorem Has.mul (a : F.Has 𝒮 w τ s s') (b : F.Has 𝒮 w' τ' t t') : F.Has 𝒮 (w + w') (τ * τ') (s * t) (s' * t') := by
  obtain ⟨_, ar⟩ := exists_isArithmetic_mul a.1 b.1
  obtain ⟨mem, eq⟩ := F.mul a.mem b.mem
  obtain ⟨P, x, hx⟩ := a.parameter
  obtain ⟨Q, y, hy⟩ := b.parameter
  obtain ⟨R, z⟩ := h.exists_belongs ar
  refine ⟨⟨_, ar⟩, mem, fun j φ pos deg => ?_, R, z, fun j φ deg => ?_⟩
  · simp only [Pi.mul_apply, ← a.galois j φ pos deg, ← b.galois j φ pos deg, normalise, eq j φ pos deg, map_mul]; ring
  · rw [h.trace_mul b.1.choose_spec x y z deg, hx j φ deg, hy j φ deg]; rfl

variable {F} in
theorem Has.sub (a : F.Has 𝒮 w τ s s') (b : F.Has 𝒮 w τ' t t') (tr : IsTrace ⊤ (τ - τ')) : F.Has 𝒮 w (τ - τ') (s - t) (s' - t') := by
  have tr' := b.1.choose_spec.isTrace
  have ar := a.1.choose_spec.of_isSummand ⟨tr, by rwa [sub_sub_cancel]⟩
  obtain ⟨mem, eq⟩ := F.add tr tr' (by simpa using a.mem)
  obtain ⟨P, x, hx⟩ := a.parameter
  obtain ⟨Q, y, hy⟩ := b.parameter
  obtain ⟨R, z⟩ := h.exists_belongs ar
  have sum := belongs_add z y
  rw [sub_add_cancel] at eq sum
  refine ⟨⟨_, ar⟩, mem, fun j φ pos deg => ?_, R, z, fun j φ deg => ?_⟩
  · simp only [Pi.sub_apply, ← a.galois j φ pos deg, ← b.galois j φ pos deg, normalise, eq j φ pos deg, map_add]; ring
  · simp [← hx j φ deg, ← hy j φ deg, h.trace_eq x sum deg]

theorem has_fixedCount {H : Subgroup Gal(Ω/ℚ)} (hH : IsOpen (H : Set Gal(Ω/ℚ))) :
    F.Has 𝒮 0 (fun g => fixedCount H g) (fun _ φ => fixedCount H φ.val) fun _ φ => fixedCount H φ.val :=
  have ⟨P, b, eq⟩ := h.exists_artin (isArtin_fixedCount ℓ hH)
  ⟨(isArtin_fixedCount ℓ hH).1, (F.permutation H hH).1, fun j φ pos deg => by simp [normalise, (F.permutation H hH).2 j φ pos deg],
    P, b, fun _ _ deg => by simp [eq deg]⟩

theorem has_one : F.Has 𝒮 0 1 1 1 := by
  have one (g : Gal(Ω/ℚ)) : fixedCount ⊤ g = 1 :=
    have := QuotientGroup.subsingleton_quotient_top (G := Gal(Ω/ℚ))
    Nat.card_of_subsingleton ⟨default, Subsingleton.elim ..⟩
  have := F.has_fixedCount h (H := ⊤) isOpen_univ
  simp only [one, Nat.cast_one] at this
  exact this

theorem exists_has_special (i : ℕ) : ∃ τ, F.Has 𝒮 i τ (fun j _ => special p i j) fun j _ => special p i j := by
  obtain ⟨ρ, curve, mem, eq⟩ := F.tate
  let t g := algebraMap _ (PadicAlgCl ℓ) (ρ g).trace
  let d g := algebraMap _ (PadicAlgCl ℓ) (ρ g).det
  have tr n : IsTrace ⊤ (Symmetric.character t d n) := by
    convert Symmetric.isTrace n ((algebraMap _ (PadicAlgCl ℓ)).mapMatrix.toMonoidHom.comp ρ) using 3 with g g
    exacts [AddMonoidHom.map_trace .., RingHom.map_det ..]
  have first : F.Has 𝒮 1 t (fun j _ => special p 1 j) fun j _ => special p 1 j :=
    ⟨curve.exists_bad.imp fun _ => (·.1), mem, fun j φ pos deg => by simp [t, normalise, (eq j φ pos deg).1, special_one],
      exists_belongs_tate h.toIsSystem curve⟩
  have det : F.Has 𝒮 2 d 1 1 := by
    have square := first.mul h first
    have sum : IsSummand ⊤ d (t * t) :=
      ⟨isTrace_monoidHom ((algebraMap _ (PadicAlgCl ℓ)).toMonoidHom.comp (Matrix.detMonoidHom.comp ρ)), by simpa [Symmetric.character] using tr 2⟩
    obtain ⟨P, b, one⟩ := h.exists_artin isArtin_one
    refine ⟨square.1.imp fun _ ar => ar.of_isSummand sum, (F.add sum.1 sum.2 (by simpa using square.mem)).1,
      fun j φ pos deg => by simp [d, normalise, (eq j φ pos deg).2, sqrt_pow, p.2.ne_zero], P, ⟨b.mem, ?_⟩, fun _ _ deg => by simp [one deg]⟩
    filter_upwards [eventually_good {ℓ}] with q good j φ deg
    simp [one deg, d, det_eq curve (by simpa using good) deg, sqrt_pow, q.2.ne_zero]
  refine ⟨Symmetric.character t d i, ?_⟩
  induction i using Nat.twoStepInduction with
  | zero => simp only [show ∀ j, special p 0 j = 1 by simp [special]]; exact F.has_one h
  | one => exact first
  | more i a b =>
    have x := first.mul h b
    have y := det.mul h a
    rw [add_comm] at x y
    rw [one_mul] at y
    simp only [special_add_two]
    exact x.sub h y (tr (i + 2))

end LocalFunctor

end FontaineMazurTheory.Local.Parameters
