import Gln.PCurvature.GrothendieckKatz.Model.FractionField
import Gln.PCurvature.GrothendieckKatz.Model.Exists
import Gln.PCurvature.GrothendieckKatz.Galois.Contains
import Gln.PCurvature.GrothendieckKatz.Galois.Extension

noncomputable section

open scoped Matrix

namespace GrothendieckKatz

namespace ModelConverse

theorem eq_zero_of_large_prime_mul (R : Type) [CommRing R] [IsNoetherianRing R] :
    ∃ p₀ : ℕ, ∀ p ≥ p₀, p.Prime → ∀ x : R, p * x = 0 → x = 0 := by
  have mono {a b : ℕ} (h : a ∣ b) : Submodule.torsionBy R R a ≤ Submodule.torsionBy R R b :=
    Submodule.torsionBy_le_torsionBy_of_dvd _ _ (Nat.cast_dvd_cast h)
  obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian R R)
    ⟨fun m => Submodule.torsionBy R R m.factorial,
      fun _ _ h => mono (Nat.factorial_dvd_factorial h)⟩
  refine ⟨m + 1, fun p hle hp x hx => ?_⟩
  have hx' : x ∈ Submodule.torsionBy R R p.factorial := mono (Nat.dvd_factorial hp.pos le_rfl) hx
  have h : (m.factorial : R) * x = 0 := (hm p (by omega)).ge hx'
  obtain ⟨a, b, e⟩ : IsCoprime (p : R) m.factorial := (hp.coprime_factorial_of_lt hle).cast
  linear_combination a * hx + b * h - x * e

theorem large_prime_dvd_of_dvd_pow_mul {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {f : R} (hf : f ≠ 0) :
    ∃ p₀ : ℕ, ∀ p ≥ p₀, p.Prime → ∀ (m : ℕ) (x : R), (p : R) ∣ f ^ m * x → (p : R) ∣ x := by
  obtain ⟨p₀, h⟩ := eq_zero_of_large_prime_mul (R ⧸ Ideal.span {f})
  refine ⟨p₀, fun p hle hp m x hx => ?_⟩
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    obtain ⟨y, hy⟩ := hx
    obtain ⟨z, rfl⟩ : f ∣ y := by
      refine (Ideal.Quotient.eq_zero_iff_dvd f y).1 (h p hle hp _ ?_)
      rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {f})), ← map_mul,
        Ideal.Quotient.eq_zero_iff_dvd]
      exact ⟨f ^ m * x, by linear_combination -hy⟩
    exact ih ⟨z, mul_left_cancel₀ hf (by linear_combination hy)⟩

variable {k S L ι : Type} [Field k] [CommRing S] [Algebra k S] [Field L] [Algebra k L] [Fintype ι]
  {A : Derivation k S S → Matrix ι ι S} {A' : Derivation k L L → Matrix ι ι L} {p : ℕ}

theorem isNoetherianRing_model (𝓜 : Model k S) : IsNoetherianRing 𝓜.B.toSubring :=
  have := isNoetherianRing_of_fg 𝓜.fg
  have := 𝓜.smooth
  Algebra.FiniteType.isNoetherianRing 𝓜.R 𝓜.B

theorem exists_finite_contraction_mem (η : Ω[S⁄k]) : ∃ u : Set S, u.Finite ∧ ∀ B : Subring S,
    u ⊆ B → ∀ D : Derivation k S S, Set.MapsTo D B B → D.liftKaehlerDifferential η ∈ B := by
  obtain ⟨c, rfl⟩ := KaehlerDifferential.linearCombination_surjective k S η
  refine ⟨Set.range c ∪ c.support, c.finite_range.union c.support.finite_toSet,
    fun B hB D hD => ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine sum_mem fun g hg => ?_
  rw [map_smul, Derivation.liftKaehlerDifferential_comp_D]
  exact B.mul_mem (hB (.inl ⟨g, rfl⟩)) (hD (hB (.inr hg)))

theorem exists_contraction_eq [Algebra.Smooth k S] (ℓ : Derivation k S S →ₗ[S] S) :
    ∃ η : Ω[S⁄k], ∀ D : Derivation k S S, D.liftKaehlerDifferential η = ℓ D := by
  let e := KaehlerDifferential.linearMapEquivDerivation k S (M := S)
  obtain ⟨η, h⟩ := (Module.bijective_dual_eval S Ω[S⁄k]).2 (ℓ ∘ₗ e.toLinearMap)
  exact ⟨η, fun D => (LinearMap.congr_fun h (e.symm D)).trans (congrArg ℓ (e.apply_symm_apply D))⟩

theorem exists_finite_definedOver [Algebra.Smooth k S] (hA : IsConnection A) :
    ∃ u : Set S, u.Finite ∧ ∀ B : Subring S, u ⊆ B → DefinedOver A B := by
  have key (i j : ι) : ∃ η : Ω[S⁄k], ∀ D : Derivation k S S,
      D.liftKaehlerDifferential η = A D i j :=
    exists_contraction_eq (Matrix.entryLinearMap S S i j ∘ₗ IsLinearMap.mk' A ⟨hA.add, hA.smul⟩)
  choose η hη using key
  choose u hu h using fun i j => exists_finite_contraction_mem (η i j)
  refine ⟨⋃ i, ⋃ j, u i j, Set.finite_iUnion fun i => Set.finite_iUnion (hu i),
    fun B hB D hD i j => ?_⟩
  rw [← hη]
  exact h i j B ((Set.subset_iUnion₂ i j).trans hB) D hD

theorem iterMatrix_apply_mem [DecidableEq ι] {B : Subring S} {D : S → S} (hD : Set.MapsTo D B B)
    {N : Matrix ι ι S} (hN : ∀ i j, N i j ∈ B) (m : ℕ) (i j : ι) : iterMatrix D N m i j ∈ B := by
  induction m generalizing i with
  | zero =>
    rw [iterMatrix, Matrix.one_apply]
    split_ifs
    exacts [B.one_mem, B.zero_mem]
  | succ m ih => exact B.add_mem (hD (ih i)) (B.sum_mem fun l _ => B.mul_mem (hN i l) (ih l))

theorem iterate_prime_apply_mul (hp : p.Prime) {C : Subring L} {E : Derivation k L L}
    (hE : Set.MapsTo E C C) {a b : L} (ha : a ∈ C) (hb : b ∈ C) :
    ∃ c ∈ C, E^[p] (a * b) = a * E^[p] b + b * E^[p] a + p * c := by
  have e : E^[p] (a * b) = ∑ i ∈ Finset.range (p + 1), p.choose i • (E^[i] a * E^[p - i] b) :=
    iterate_smul (D := E) (θ := E.toLinearMap.toAddMonoidHom)
      (fun f v => (E.leibniz f v).trans <| (add_comm _ _).trans <|
        congrArg (· + f • E v) (mul_comm v (E f))) a b p
  have middle : ∀ i ∈ Finset.Ico 1 p, p.choose i • (E^[i] a * E^[p - i] b) =
      p * ((p.choose i / p) • (E^[i] a * E^[p - i] b)) := fun i hi => by
    rw [Finset.mem_Ico] at hi
    rw [← nsmul_eq_mul, smul_smul, Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) hi.2)]
  refine ⟨∑ i ∈ Finset.Ico 1 p, (p.choose i / p) • (E^[i] a * E^[p - i] b),
    C.sum_mem fun i _ => nsmul_mem (C.mul_mem (hE.iterate _ ha) (hE.iterate _ hb)) _, ?_⟩
  rw [e, Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ hp.pos, Finset.sum_congr rfl middle,
    ← Finset.mul_sum]
  simp only [Nat.choose_self, Nat.choose_zero_right, one_smul, Nat.sub_self, Nat.sub_zero,
    Function.iterate_zero_apply]
  ring

variable [Algebra S L] {D D' : Derivation k S S} {E E' : Derivation k L L}

theorem iterate_algebraMap (hE : Extends D E) (m : ℕ) (b : S) :
    E^[m] (algebraMap S L b) = algebraMap S L (D^[m] b) :=
  have h : Function.Semiconj (algebraMap S L) D E := fun z => (hE z).symm
  (h.iterate_right m b).symm

theorem iterMatrix_map_algebraMap [DecidableEq ι] (hE : Extends D E) (N : Matrix ι ι S) (m : ℕ) :
    iterMatrix E (N.map (algebraMap S L)) m = (iterMatrix D N m).map (algebraMap S L) := by
  induction m with
  | zero => simp [iterMatrix]
  | succ m ih =>
    ext i j
    simp [iterMatrix, ih, Matrix.mul_apply, hE _]

section Away

variable {B : Subring S} {f : B}

variable (L f) in
def away : Subring L where
  carrier := {z | ∃ m : ℕ, ∃ b ∈ B, algebraMap S L (f.1 ^ m) * z = algebraMap S L b}
  zero_mem' := ⟨0, 0, B.zero_mem, by simp⟩
  one_mem' := ⟨0, 1, B.one_mem, by simp⟩
  neg_mem' := fun ⟨m, b, hb, e⟩ => ⟨m, -b, B.neg_mem hb, by rw [mul_neg, e, map_neg]⟩
  add_mem' := fun ⟨m, b, hb, e⟩ ⟨m', b', hb', e'⟩ =>
    ⟨m + m', f.1 ^ m' * b + f.1 ^ m * b',
      B.add_mem (B.mul_mem (B.pow_mem f.2 _) hb) (B.mul_mem (B.pow_mem f.2 _) hb'), by
        rw [map_add, map_mul, map_mul, ← e, ← e', pow_add, map_mul]
        ring⟩
  mul_mem' := fun ⟨m, b, hb, e⟩ ⟨m', b', hb', e'⟩ =>
    ⟨m + m', b * b', B.mul_mem hb hb', by
      rw [map_mul, ← e, ← e', pow_add, map_mul]
      ring⟩

theorem algebraMap_mem_away {b : S} (hb : b ∈ B) : algebraMap S L b ∈ away L f :=
  ⟨0, b, hb, by simp⟩

theorem mem_away_of_pow_mul_mem (m : ℕ) {z : L} (h : algebraMap S L (f.1 ^ m) * z ∈ away L f) :
    z ∈ away L f := by
  obtain ⟨m', b, hb, e⟩ := h
  exact ⟨m' + m, b, hb, by rw [pow_add, map_mul, mul_assoc, e]⟩

theorem mapsTo_away (hE : Extends D E) (hD : Set.MapsTo D B B) :
    Set.MapsTo E (away L f) (away L f) := by
  intro z hz
  have ⟨m, b, hb, e⟩ := hz
  have leibniz := E.leibniz (algebraMap S L (f.1 ^ m)) z
  rw [e, hE, hE, smul_eq_mul, smul_eq_mul] at leibniz
  refine mem_away_of_pow_mul_mem m ?_
  rw [eq_sub_of_add_eq leibniz.symm]
  exact sub_mem (algebraMap_mem_away (hD hb))
    (mul_mem hz (algebraMap_mem_away (hD (B.pow_mem f.2 m))))

variable [IsFractionRing S L]

theorem iterate_congr_away (hp : p.Prime) (hf : f ≠ 0) (hE : Extends D E) (hE' : Extends D' E')
    (hD : Set.MapsTo D B B) (h : ∀ g ∈ B, ∃ b ∈ B, D^[p] g = D' g + p * b) (z : L)
    (hz : z ∈ away L f) : ∃ c ∈ away L f, E^[p] z = E' z + p * c := by
  have onBase (g : S) (hg : g ∈ B) :
      ∃ c ∈ away L f, E^[p] (algebraMap S L g) = E' (algebraMap S L g) + p * c := by
    obtain ⟨b, hb, e⟩ := h g hg
    exact ⟨_, algebraMap_mem_away hb, by
      rw [iterate_algebraMap hE, hE', e, map_add, map_mul, map_natCast]⟩
  have ⟨m, b, hb, e⟩ := hz
  have hne : algebraMap S L (f.1 ^ m) ≠ 0 := by simp [hf]
  obtain ⟨c₁, h₁, e₁⟩ := onBase b hb
  obtain ⟨c₂, h₂, e₂⟩ := onBase _ (B.pow_mem f.2 m)
  obtain ⟨c₃, h₃, e₃⟩ := iterate_prime_apply_mul hp (mapsTo_away hE hD)
    (algebraMap_mem_away (B.pow_mem f.2 m)) hz
  obtain ⟨c, hc⟩ := hne.isUnit.dvd (a := c₁ - z * c₂ - c₃)
  refine ⟨c, mem_away_of_pow_mul_mem m ?_, mul_left_cancel₀ hne ?_⟩
  · rw [← hc]
    exact sub_mem (sub_mem h₁ (mul_mem hz h₂)) h₃
  · rw [← e, E'.leibniz, smul_eq_mul, smul_eq_mul] at e₁
    linear_combination e₁ - z * e₂ - e₃ + p * hc

theorem exists_eq_mul_of_away (hreg : ∀ (m : ℕ) (x : B), (p : B) ∣ f ^ m * x → (p : B) ∣ x)
    {x : S} (hx : x ∈ B) {c : L} (hc : c ∈ away L f) (h : algebraMap S L x = p * c) :
    ∃ b ∈ B, x = p * b := by
  obtain ⟨m, b, hb, e⟩ := hc
  have key : f.1 ^ m * x = p * b := IsFractionRing.injective S L <| by
    rw [map_mul, map_mul, map_natCast, h, ← e, mul_left_comm]
  obtain ⟨y, hy⟩ := hreg m ⟨x, hx⟩ ⟨⟨b, hb⟩, Subtype.ext key⟩
  exact ⟨y, y.2, congrArg Subtype.val hy⟩

theorem pCurvatureMem_zero_of_away [DecidableEq ι] [IsScalarTower k S L] (hp : p.Prime)
    (hf : f ≠ 0) (hreg : ∀ (m : ℕ) (x : B), (p : B) ∣ f ^ m * x → (p : B) ∣ x)
    (hB : DefinedOver A B) (hAA' : ∀ D E, Extends D E → A' E = (A D).map (algebraMap S L))
    {𝔥 : Set (Matrix ι ι L)} (h𝔥 : ∀ N ∈ 𝔥, N = 0) (h : PCurvatureMem A' 𝔥 (away L f) p) :
    PCurvatureMem A {0} B p := by
  intro D D' hD hD' hDD'
  have : Algebra.FormallyEtale S L := .of_isLocalization (nonZeroDivisors S)
  obtain ⟨E, hE⟩ := exists_extension L D
  obtain ⟨E', hE'⟩ := exists_extension L D'
  obtain ⟨N, hN, hψ⟩ := h E E' (mapsTo_away hE hD) (mapsTo_away hE' hD')
    (iterate_congr_away hp hf hE hE' hD hDD')
  rw [h𝔥 N hN, hAA' D E hE, hAA' D' E' hE', iterMatrix_map_algebraMap hE] at hψ
  refine ⟨0, rfl, fun i j => ?_⟩
  obtain ⟨c, hc, e⟩ := hψ i j
  simpa using exists_eq_mul_of_away hreg
    (B.sub_mem (iterMatrix_apply_mem hD (hB D hD) p i j) (hB D' hD' i j)) hc (by simpa using e)

end Away

variable [IsDomain S] [Algebra.Smooth k S] [IsFractionRing S L]

omit [Algebra k L] in
theorem exists_model_subset_away (hA : IsConnection A) {u : Set L} (hu : u.Finite) :
    ∃ 𝓜 : Model k S, DefinedOver A 𝓜.B ∧ ∃ f : 𝓜.B.toSubring, f ≠ 0 ∧ u ⊆ away L f := by
  have := hu.to_subtype
  obtain ⟨v, hv, hdef⟩ := exists_finite_definedOver hA
  obtain ⟨f, hf⟩ : ∃ f : nonZeroDivisors S, ∀ z : u, ∃ g, algebraMap S L g = f.1 • z.1 :=
    IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors S) (Subtype.val : u → L)
  choose g hg using hf
  obtain ⟨𝓜, h⟩ := exists_model_of_smooth k ((hv.union (Set.finite_range g)).insert f.1)
  rw [Set.insert_subset_iff, Set.union_subset_iff, Set.range_subset_iff] at h
  refine ⟨𝓜, hdef 𝓜.B.toSubring h.2.1, ⟨f.1, h.1⟩,
    fun e => nonZeroDivisors.ne_zero f.2 (congrArg Subtype.val e),
    fun z hz => ⟨1, g ⟨z, hz⟩, h.2.2 _, ?_⟩⟩
  rw [hg, pow_one, Algebra.smul_def]

variable [CharZero k] [IsScalarTower k S L]

theorem isFundamental_genericFibre [DecidableEq ι] {M : Type} [Field M] [Algebra k M] [Algebra S M]
    [Algebra L M] [IsScalarTower S L M] {Z : Matrix ι ι M} (hZ : IsFundamental A Z)
    (hA' : IsConnection A') (hAA' : ∀ D E, Extends D E → A' E = (A D).map (algebraMap S L)) :
    IsFundamental A' Z := by
  refine ⟨hZ.1, fun E F hF => ?_⟩
  obtain ⟨f, D, hf, hD⟩ := exists_extends_smul S E
  have tower := IsScalarTower.algebraMap_apply S L M
  have hne : algebraMap S M f ≠ 0 := by
    rw [tower, map_ne_zero]
    simpa using hf
  have hext : Extends D (algebraMap S M f • F) := fun z => by
    simp only [tower, ← hD z, Derivation.smul_apply, smul_eq_mul, map_mul, hF _]
  have hmat : (A D).map (algebraMap S M) = algebraMap S M f • (A' E).map (algebraMap L M) := by
    ext i j
    have e := congrFun₂ ((hAA' _ _ hD).symm.trans (hA'.smul _ E)) i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at e ⊢
    rw [tower, tower, e, map_mul]
  have e := hZ.2 _ _ hext
  rw [hmat, Matrix.mul_smul] at e
  exact smul_right_injective (Matrix ι ι M) hne e

theorem matrixPCurvaturesIn_zero {n : ℕ} {A : Derivation k S S → Matrix (Fin n) (Fin n) S}
    {A' : Derivation k L L → Matrix (Fin n) (Fin n) L} (hA : IsConnection A) (hA' : IsConnection A')
    (hAA' : ∀ D E, Extends D E → A' E = (A D).map (algebraMap S L))
    (hLie : ∀ N ∈ galoisLie A', N = 0) : MatrixPCurvaturesIn A {0} := by
  have : Algebra.EssFiniteType S L := .of_isLocalization L (nonZeroDivisors S)
  have := Algebra.EssFiniteType.comp k S L
  obtain ⟨u, hu, hψ⟩ := pCurvatureMem_galoisLie hA'
  obtain ⟨𝓜, hdef, f, hf, hsub⟩ := exists_model_subset_away hA hu
  have := isNoetherianRing_model 𝓜
  obtain ⟨p₀, hreg⟩ := large_prime_dvd_of_dvd_pow_mul hf
  exact ⟨𝓜, hdef, p₀, fun p hle hp => pCurvatureMem_zero_of_away (B := 𝓜.B.toSubring) hp hf
    (hreg p hle hp) hdef hAA' hLie ((hψ _ hsub).2 p hp)⟩

end ModelConverse

variable {k S M : Type} [Field k] [CharZero k] [CommRing S] [IsDomain S] [Algebra k S]
  [Algebra.Smooth k S] [Field M] [Algebra k M] [Algebra S M] [IsScalarTower k S M]
  [FaithfulSMul S M] [Algebra.IsAlgebraic S M] {n : ℕ}
  {A : Derivation k S S → Matrix (Fin n) (Fin n) S} {Z : Matrix (Fin n) (Fin n) M}

theorem IsFundamental.matrixPCurvaturesIn (hZ : IsFundamental A Z) (hA : IsConnection A) :
    MatrixPCurvaturesIn A {0} := by
  let _ := FractionRing.liftAlgebra S M
  have := FractionRing.isScalarTower_liftAlgebra S M
  have : IsScalarTower k (FractionRing S) M := .to₁₃₄ k S (FractionRing S) M
  have : Algebra.IsAlgebraic (FractionRing S) M :=
    .extendScalars (IsFractionRing.injective S (FractionRing S))
  obtain ⟨A', hA', hAA'⟩ := hA.exists_genericFibre (FractionRing S)
  exact ModelConverse.matrixPCurvaturesIn_zero hA hA' hAA' fun _ =>
    (ModelConverse.isFundamental_genericFibre hZ hA' hAA').eq_zero_of_mem_galoisLie

end GrothendieckKatz
