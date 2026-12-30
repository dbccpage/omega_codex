import Gln.Reciprocity.FontaineMazur.WittVectors.Ground
import Gln.Reciprocity.FontaineMazur.WittVectors.Operators

noncomputable section

open NumberField IsDedekindDomain Function Discrete CatZeroCone EuclideanCone ModP FiltrationCone FontaineMazurTheory.Window FontaineMazurTheory.Registers
open Real (exp log)
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Witt

open FontaineMazurTheory.Fine

variable {p : ℕ} [hp : Fact p.Prime]

structure AtPlace {O : Type} [CommRing O] {k : ℕ} {P : Traces.Points} (W : ℝ → Stacks (Fin k → O) (p ^ k) P) (β : P.Pairing)
    (𝔩 : Ideal O) (J : ℝ → Ideal O) (u₀ : ℝ) : Prop where
  mem : (p : O) ∈ 𝔩
  hasIntPart : ∀ u {x : WittVector p O} {c : ℤ}, x - c ∈ inside p k 𝔩 → (W u).HasIntPart β (entries k x) c
  isInt : ∀ {u}, u₀ ≤ u → ∀ {x : WittVector p O} {c : ℤ}, Vanishes k (J (exp (u₀ - u))) (x - c : WittVector p O) →
    (W u).IsInt β (entries k x) c
  frobenius : ∀ {u}, u₀ ≤ u → ∀ x ∈ admissible p k 𝔩,
    Same β ((W (u + log p)).point (graphRow (entries k x))) ((W u).point (graphRow (entries k x.frobenius)))

section Ground
variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {F O : Type} [Field F] [NumberField F] [CommRing O] {X : FiltrationCone F}
  {P : PrimeDepths Λ} {V : FieldDepths P F} (W : ReceivesPaths X G V) {σ : O →+* 𝓞 F} (inj : Injective σ) {k : ℕ}

theorem atPlace (roots : HasRoots p k σ) (roots' : HasRoots p (k + 1) σ) {𝔓 : HeightOneSpectrum (𝓞 F)} {𝔩 : Ideal O}
    {J : ℝ → Ideal O} {e e' u₀ : ℝ} (h𝔩 : Reaches σ p 𝔩 𝔓 e') (hJ : ∀ κ ∈ Set.Ioc (0 : ℝ) 1, Reaches σ p (J κ) 𝔓 (κ * e))
    {d : Λ} (pos : 0 < d) (le : d ≤ (exp u₀ * e) • V 𝔓) : AtPlace (stacksAt W inj p k) (G.pairingAt d) 𝔩 J u₀ := by
  have reach {u} (h : u₀ ≤ u) := hJ _ ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (sub_nonpos.2 h)⟩
  have le' (u) : d ≤ (exp u * (exp (u₀ - u) * e)) • V 𝔓 := by rwa [← mul_assoc, ← Real.exp_add, add_sub_cancel]
  exact ⟨h𝔩.mem, fun _ _ _ h => hasIntPart W inj roots h𝔩 h pos le, fun hu _ _ h => isInt W inj roots (reach hu) h pos (le' _),
    fun hu _ h => same_of_congruentMod (congruentMod_frobenius W inj roots roots' (reach hu) h𝔩 h) pos (le' _)⟩

end Ground

variable (p) in
theorem exists_finset_hasRoots (k : ℕ) {K Ω : Type} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (τ : K →+* Ω) :
    ∃ S : Finset Ω, ∀ (F : Type) [Field F] [NumberField F] (ι : F →+* Ω) (σ : 𝓞 K →+* 𝓞 F), (∀ a, ι (σ a) = τ a) →
      ↑S ⊆ Set.range ι → HasRoots p k σ := by
  have : Finite (𝓞 K ⧸ Ideal.span {(p : 𝓞 K)}) := Ideal.finiteQuotientOfFreeOfNeBot _ (by simp [hp.out.ne_zero])
  obtain ⟨S, finite, h⟩ := exists_finite_hasRoots p (𝓞 K) k
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (p ^ k)
  choose r hr using fun a : 𝓞 K => IsAlgClosed.exists_pow_nat_eq (τ a) (NeZero.pos (p ^ k))
  refine ⟨((finite.image r).insert ζ).toFinset, fun F _ _ ι σ comm sub => h _ σ ?_ fun a ha => ?_⟩ <;> rw [Set.Finite.coe_toFinset] at sub
  · obtain ⟨ζ, rfl⟩ := sub (.inl rfl)
    exact ⟨_, (hζ.of_map_of_injective ι.injective).toInteger_isPrimitiveRoot⟩
  obtain ⟨s, hs⟩ := sub (.inr ⟨a, ha, rfl⟩)
  have root : s ^ p ^ k = σ a := ι.injective (by rw [map_pow, hs, hr, comm])
  exact ⟨⟨s, IsIntegral.of_pow (NeZero.pos (p ^ k)) (by rw [root]; exact (σ a).2)⟩, RingOfIntegers.ext root⟩

variable {I : Type*} {S : Scale I} {P : I → Traces.Points} {β : ∀ i, (P i).Pairing} (E : Elements S β) {k : I → ℕ} {O : I → Type}
  [∀ i, CommRing (O i)] (W : ∀ i, ℝ → Stacks (Fin (k i) → O i) (p ^ k i) (P i))

abbrev act (u : I → ℝ) (b : ∀ i, WittVector p (O i)) := op E (fun i => W i (u i)) fun i => entries (k i) (b i)

variable [∀ i, (β i).IsLocal] [S.Moderate fun i => ZMod (p ^ k i)] {W} {𝔩 : ∀ i, Ideal (O i)} {J : ∀ i, ℝ → Ideal (O i)} {u₀ u : I → ℝ}
  (h : ∀ i, AtPlace (W i) (β i) (𝔩 i) (J i) (u₀ i)) {a b : ∀ i, WittVector p (O i)} {c : I → ℤ}
  (ha : ∀ i, a i ∈ admissible p (k i) (𝔩 i)) (hb : ∀ i, b i ∈ admissible p (k i) (𝔩 i))
include h

omit [∀ i, (β i).IsLocal] in
include hb in
variable (S u) in
theorem acts : Acts S β (fun i => W i (u i)) fun i => entries (k i) (b i) :=
  acts_of_hasIntPart fun i => (h i).hasIntPart _ (mem_admissible.1 (hb i)).choose_spec

include ha hb in
theorem act_add (x) : act E W u (fun i => a i + b i) x = act E W u a x + act E W u b x := by
  have := acts S u h fun i => add_mem (ha i) (hb i)
  simp only [act, map_add] at this ⊢
  exact op_add E (acts S u h ha) (acts S u h hb) this x

include ha hb in
theorem act_mul (x) : act E W u (fun i => a i * b i) x = act E W u a (act E W u b x) := by
  have := acts S u h fun i => mul_mem (ha i) (hb i)
  simp only [act, map_mul] at this ⊢
  exact op_mul E (acts S u h ha) (acts S u h hb) this x

theorem act_intCast (le : u₀ ≤ u) (c : I → ℤ) : act E W u (fun i => c i) = mulInt E _ c :=
  op_of_isInt E fun i => (h i).isInt (le i) (vanishes_of_mem (by simp))

theorem act_eq_zero (le : u₀ ≤ u) (zero : ∀ i, Vanishes (k i) (J i (exp (u₀ i - u i))) (b i)) (x) : act E W u b x = 0 := by
  rw [act, op_of_isInt E (c := 0) fun i => (h i).isInt (le i) (by simpa using zero i), mulInt,
    E.map_congr (g := fun _ => 0) (by simp), E.zero_map]

include ha hb in
theorem act_congr (le : u₀ ≤ u) (zero : ∀ i, Vanishes (k i) (J i (exp (u₀ i - u i))) (a i - b i)) : act E W u a = act E W u b := by
  ext x
  simpa [act_eq_zero E h le zero] using act_add (u := u) E h (fun i => sub_mem (ha i) (hb i)) hb x

include hb in
theorem act_frobenius (le : u₀ ≤ u) (j : I → ℕ) :
    act E W (fun i => u i + j i * log p) b = act E W u fun i => WittVector.frobenius^[j i] (b i) := op_congr E fun i => by
  have hb := hb i
  beta_reduce
  generalize b i = x at hb ⊢
  induction j i generalizing x with
  | zero => simp [Same]
  | succ j ih =>
    rw [Nat.cast_succ, add_one_mul, ← add_assoc]
    exact ((h i).frobenius (le_add_of_le_of_nonneg (le i) (by positivity)) x hb).trans (ih _ (frobenius_mem_admissible (h i).mem hb))

include hb in
theorem act_bijective_of_loss (small : S.Small fun i => (W i (u i)).loss (β i) 1 (entries (k i) (b i))) : Bijective (act E W u b) :=
  bijective_of_injective E ((acts S u h hb).injective E (E.value_nonpos small))

theorem act_bijective_of_intPart {j : I → ℕ} (part : ∀ i, b i - p ^ j i ∈ inside p (k i) (𝔩 i)) (small : S.Small fun i => j i) :
    Bijective (act E W u b) := by
  replace part (i) : b i - (p ^ j i : ℤ) ∈ inside p (k i) (𝔩 i) := by simpa using part i
  refine act_bijective_of_loss E h (fun i => mem_admissible.2 ⟨_, part i⟩)
    (small_loss (fun i => (h i).hasIntPart _ (part i)) 1 fun _ => (small.const_mul (log p)).mono fun i => ?_)
  rw [mul_comm, ← Real.log_pow, ← Nat.cast_pow (α := ℝ)]
  refine Scale.log_natCast_mono (le_of_eq_of_le ?_ (IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod (p ^ k i)) (NeZero.pos (p ^ j i))))
  exact Nat.subtype_card _ (by simp)

end FontaineMazurTheory.Witt
