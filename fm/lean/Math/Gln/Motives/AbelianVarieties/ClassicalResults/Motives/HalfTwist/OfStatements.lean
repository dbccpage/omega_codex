import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.SchemeStatements

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open Matrix NumberField
open MainClauses.AbelianCuspForms (Rep GaloisGroup part)

theorem join_range {k F : Type} [Field k] [IsAlgClosed k] [Field F] [NumberField F] (e : k →+* ℂ) (φ : F →+* ℂ) (a : F) :
    φ a ∈ e.fieldRange := by
  have : CharZero k := e.charZero
  have i : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  refine (IsAlgClosed.splits ((minpoly ℚ a).map (algebraMap ℚ k))).mem_range_of_isRoot
    (Polynomial.map_ne_zero (minpoly.ne_zero i)) (i := e) ?_
  rw [Polynomial.map_map, Subsingleton.elim (e.comp _) (algebraMap ℚ ℂ), Polynomial.IsRoot, Polynomial.eval_map_algebraMap]
  exact (Polynomial.aeval_algHom_apply φ.toRatAlgHom a _).trans (by rw [minpoly.aeval, map_zero])

theorem join_section {k F : Type} [Field k] [IsAlgClosed k] [Field F] [NumberField F] (e : k →+* ℂ) (φ : F →+* ℂ) :
    ∃ l : F →+* k, e.comp l = φ := by
  choose s hs using join_range e φ
  replace hs (a) : e (s a) = φ a := hs a
  exact ⟨{ toFun := s
           map_one' := e.injective (by simp [hs])
           map_mul' := fun a b => e.injective (by simp [hs])
           map_zero' := e.injective (by simp [hs])
           map_add' := fun a b => e.injective (by simp [hs]) }, RingHom.ext hs⟩

theorem bar_rat {m n : Type} (f : Matrix m n ℚ) : bar (rat ℚ_[2] f) = rat (PadicAlgCl 2) f :=
  Matrix.ext fun _ _ => map_ratCast (algebraMap ℚ_[2] (PadicAlgCl 2)) _

theorem bar_mul {l m n : Type} [Fintype m] (a : Matrix l m ℚ_[2]) (b : Matrix m n ℚ_[2]) : bar (a * b) = bar a * bar b :=
  Matrix.map_mul

theorem bar_one {n : Type} [DecidableEq n] : bar (1 : Matrix n n ℚ_[2]) = 1 := Matrix.map_one _ (map_zero _) (map_one _)

section
variable {F : Type} [Field F] [NumberField F] {N : ℕ} (z : F →ₐ[ℚ] SquareMatrix₁₄ N ℚ) (l : F →+* PadicAlgCl 2)

theorem join_mem (y) : y ∈ part z l ↔ ∀ a, bar (rat ℚ_[2] (z a)) *ᵥ y = l a • y := by
  simp only [part, Submodule.mem_iInf, Module.End.mem_eigenspace_iff, toLin'_apply, bar_rat]
  rfl

theorem join_scalar {ζ : SquareMatrix₁₄ N ℚ_[2]} (h : ζ ∈ Submodule.span ℚ_[2] (Set.range fun a => rat ℚ_[2] (z a))) :
    ∃ c : PadicAlgCl 2, ∀ y ∈ part z l, bar ζ *ᵥ y = c • y := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨a, rfl⟩ := h; exact ⟨l a, fun y m => (join_mem z l y).1 m a⟩
  | zero => exact ⟨0, fun y _ => by rw [bar, Matrix.map_zero _ (map_zero _), zero_mulVec, zero_smul]⟩
  | add a b _ _ h h' =>
    obtain ⟨c, h⟩ := h
    obtain ⟨c', h'⟩ := h'
    exact ⟨c + c', fun y m => by rw [bar, Matrix.map_add _ (map_add _), add_mulVec, h y m, h' y m, add_smul]⟩
  | smul s a _ h =>
    obtain ⟨c, h⟩ := h
    refine ⟨algebraMap _ _ s * c, fun y m => ?_⟩
    have : bar (s • a) = algebraMap ℚ_[2] (PadicAlgCl 2) s • bar a := 
      Matrix.ext fun i j => map_mul (algebraMap ℚ_[2] (PadicAlgCl 2)) s (a i j)
    rw [this, smul_mulVec, h y m, smul_smul]

theorem join_commute {w : SquareMatrix₁₄ N ℚ_[2]} (hw : ∀ a, Commute w (rat ℚ_[2] (z a))) {p : SquareMatrix₁₄ N (PadicAlgCl 2)}
    (h : p ∈ Submodule.span (PadicAlgCl 2) (Set.range fun a => rat (PadicAlgCl 2) (z a))) : Commute (bar w) p := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a, rfl⟩ := h
    have := congrArg bar (hw a).eq
    rwa [bar_mul, bar_mul, bar_rat] at this
  | zero => exact .zero_right _
  | add a b _ _ h h' => exact h.add_right h'
  | smul s a _ h => exact h.smul_right s

def joinConj {M : ℕ} (β : Matrix (Fin M) (Fin N) ℚ_[2]) (β' : Matrix (Fin N) (Fin M) ℚ_[2]) (h : β * β' = 1) (h' : β' * β = 1) :
    SquareMatrix₁₄ N ℚ_[2] →+* SquareMatrix₁₄ M ℚ_[2] where
  toFun a := β * a * β'
  map_one' := by rw [Matrix.mul_one, h]
  map_mul' a b := by
    rw [Matrix.mul_assoc (β * a), ← Matrix.mul_assoc β', ← Matrix.mul_assoc β', h', Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  map_zero' := by rw [Matrix.mul_zero, Matrix.zero_mul]
  map_add' a b := by rw [Matrix.mul_add, Matrix.add_mul]
end

theorem join_arith {n r r' : ℕ} {k : ℤ} (hn : 0 < n) (hr : r ≤ n) (e : (r' : ℤ) = r + n * k) (hr' : r' ≤ n) :
    k = 1 ∨ k = -1 ∨ k = 0 := by
  have h1 : k ≤ 1 := by by_contra h; nlinarith
  have h2 : -1 ≤ k := by by_contra h; nlinarith
  omega

theorem stJoin : StJoin := by
  intro input induce average twist hsig hN gal hom large key desc hopen pair falt K _ _ e Q κ l₀ n d t F _ _ le k r r' hκ con irr odd lie
  have : NumberField Q.E :=
    { to_finiteDimensional := Module.Finite.of_injective (Subfield.inclusion le).toRatAlgHom.toLinearMap
        (Subfield.inclusion le).injective }
  have hd : 0 < d := con.1
  have hn : 0 < n := con.2.1.1
  obtain ⟨l, hl⟩ := join_section κ F.subtype
  have hl₀ : l.comp (Subfield.inclusion le) = l₀ := RingHom.ext fun a => κ.injective
    ((RingHom.congr_fun hl _).trans (RingHom.congr_fun hκ a).symm)
  obtain ⟨M, y, ψ₀, j₀, T₀, v, act₀, hM, sig₀, inj, range, gal₀⟩ := input K e Q l₀ n d t con
  obtain ⟨N, z, ψ₁, j, ι, act, hι, dim, sig₁, proj⟩ := induce Q.E F (Subfield.inclusion le) M y ψ₀ j₀ act₀
  obtain ⟨p, hp, bij⟩ := proj (PadicAlgCl 2) l
  rw [hl₀, ← range] at bij
  have s (φ) : sig z j φ = d * r φ := (sig₁ φ).trans (sig₀ _ _ (lie φ).1)
  have sum (φ) : r φ + r (ComplexEmbedding.conjugate φ) = n := by
    have h := (hsig F N z ψ₁ j act).2 φ
    rw [← h, hM, s, s] at dim
    refine Nat.eq_of_mul_eq_mul_right (mul_pos (mul_pos hd (Module.finrank_pos (R := ℚ) (M := F)))
      (Module.finrank_pos (R := ℚ) (M := Q.E))) ?_
    linarith
  have zero (φ) (h : k φ = 1) : r φ = 0 ∧ r' φ = n := by
    obtain ⟨-, a, b⟩ := lie φ
    rw [h] at a
    omega
  obtain ⟨ψ, herm⟩ := average F N z ψ₁ j act
  obtain ⟨ψ', j', tw, sig'⟩ := twist F N z ψ j {φ | k φ = 1} herm fun φ h => by rw [s, (zero φ h).1, mul_zero]
  have s' (φ) : sig z j' φ = d * r' φ := by
    obtain ⟨-, a, b⟩ := lie φ
    have := sum φ
    have o := odd φ
    rcases join_arith hn (by omega) a b with h | h | h
    · rw [(sig' φ).1 (.inl h), s]; have := zero φ h; congr 1; omega
    · have h' : k (ComplexEmbedding.conjugate φ) = 1 := by omega
      rw [(sig' φ).1 (.inr h'), s]; rw [h] at a; congr 1; omega
    · rw [(sig' φ).2 (show k φ ≠ 1 by omega) (show k _ ≠ 1 by omega), s]; rw [h] at a; congr 1; omega
  have tr (a) : complexTrace₂ j' (z a) = ∑ φ : F →+* ℂ, (d * r' φ : ℕ) * φ a := by
    rw [(hsig F N z ψ' j' tw.herm'.toAction).1]; simp only [s']
  obtain ⟨T⟩ := hN.2 N ψ j herm.pol
  obtain ⟨T'⟩ := hN.2 N ψ' j' tw.herm'.pol
  obtain ⟨H, hH, scal⟩ := key F N z ψ ψ' j j' T T' tw
  obtain ⟨-, c, hc⟩ := hom _ _ j₀ j T₀ T ι hι
  obtain ⟨-, -, -, uniq, -⟩ := gal _ j' T'
  let b := Module.finBasis ℚ F
  obtain ⟨K₁, ρ, G, fin, idx, lift, model⟩ := desc K e N j' T' _ (fun i => z (b i)) _
    ((large ℂ).2.1 _ _ hH ((large ℂ).1 c)) fun i => ⟨tw.herm'.comm _, by
      rw [tr]
      exact sum_mem (S := e.fieldRange) fun φ _ => mul_mem (natCast_mem _ _) (join_range e φ _)⟩
  let v' := (p * rat (PadicAlgCl 2) ι).mulVecLin.comp v
  have ev (x) : v' x = (p * rat (PadicAlgCl 2) ι) *ᵥ v x := rfl
  have inj' : Function.Injective v' := fun a b h => inj (bij.injOn ⟨a, rfl⟩ ⟨b, rfl⟩ h)
  have range' (x) : x ∈ Set.range v' ↔ x ∈ part z l :=
    ⟨fun ⟨a, h⟩ => h ▸ bij.mapsTo ⟨a, rfl⟩, fun h => by obtain ⟨_, ⟨a, rfl⟩, h⟩ := bij.surjOn h; exact ⟨a, h⟩⟩
  obtain ⟨K', _, iso, t', χ, le', irr', tw', rep⟩ := hopen K K₁ N n d t ρ G v' fin idx hd irr inj' fun δ m => by
    obtain ⟨σ, ⟨m₁, m₂⟩, above, g⟩ := lift δ m
    obtain ⟨w, w', gw, gw', comm, ζ, hζ, rfl⟩ := scal σ m₁
    obtain ⟨w₀, g₀, e₀⟩ := gal₀ σ _ above
    obtain ⟨a, ha⟩ := join_scalar z l hζ
    have mv := congrArg bar (hc σ m₂ w₀ w g₀ gw)
    rw [bar_mul, bar_mul, bar_rat] at mv
    refine ⟨a, fun x => ?_⟩
    rw [uniq σ _ _ g gw', bar_mul, ← mulVec_mulVec, ha _ ((range' _).1 ⟨x, rfl⟩), mulVec_smul, ev, ev, e₀,
      mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, mv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (join_commute z comm hp).eq]
  obtain ⟨B, S, β, β', right, left, hρ, ends⟩ := model K' iso le'
  have back (x) : bar β' *ᵥ bar β *ᵥ x = x := by rw [mulVec_mulVec, ← bar_mul, left, bar_one, one_mulVec]
  have forth (x) : bar β *ᵥ bar β' *ᵥ x = x := by rw [mulVec_mulVec, ← bar_mul, right, bar_one, one_mulVec]
  have cj (a : SquareMatrix₁₄ N ℚ_[2]) (x) : bar (β * a * β') *ᵥ x = bar β *ᵥ bar a *ᵥ bar β' *ᵥ x := by
    rw [bar_mul, bar_mul, ← mulVec_mulVec, ← mulVec_mulVec]
  obtain ⟨Q', le'', l', d', hl', con', lie'⟩ := pair falt K' (e.comp (algebraMap K' _)) B S κ F l
    ((joinConj β β' right left).comp ((Rat.castHom ℚ_[2]).mapMatrix.comp z.toRingHom)) _ b n d t' r'
    ((bar β).mulVecLin.comp v') hl b.span_eq hd irr'
    (fun a a' h => inj' (((back _).symm.trans (congrArg (bar β' *ᵥ ·) h)).trans (back _)))
    (fun x => by
      change (∃ a, bar β *ᵥ v' a = x) ↔ ∀ a, bar (β * rat ℚ_[2] (z a) * β') *ᵥ x = l a • x
      constructor
      · rintro ⟨a, rfl⟩ f
        rw [cj, back, (join_mem z l _).1 ((range' _).1 ⟨a, rfl⟩), mulVec_smul]
      · intro h
        obtain ⟨a, ha⟩ := (range' (bar β' *ᵥ x)).2 ((join_mem z l _).2 fun f => by rw [← mulVec_smul, ← h, cj, back])
        exact ⟨a, by rw [ha, forth]⟩)
    (fun σ x => by
      obtain ⟨δ, h, h'⟩ := rep σ
      change bar β *ᵥ v' _ = _ *ᵥ bar β *ᵥ v' x
      rw [h', hρ σ δ h, cj, back])
    fun i => by
      obtain ⟨a, φ, pos, mon, ind, lt⟩ := ends i
      exact ⟨a, φ, pos, mon, ind, tr _ ▸ lt⟩
  exact ⟨K', _, iso, Q', le'', l', d', t', χ, hl', con', tw', lie'⟩

end AbelianMotives.ClassicalResults₂.HalfTwist₂
