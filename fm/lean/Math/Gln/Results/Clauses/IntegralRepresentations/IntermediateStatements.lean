import Gln.Results.Clauses.IntegralRepresentations.Statement

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open NumberField IsDedekindDomain Polynomial Filter Topology Matrix Asymptotics
open scoped Classical

abbrev Mat (n : ℕ) (k : Type) := Matrix (Fin n) (Fin n) k

section
variable {G k : Type} [Field k] {n d : ℕ}
def Stable (ρ : G → Mat n k) (V : Submodule k (Fin n → k)) : Prop := ∀ g, ∀ x ∈ V, ρ g *ᵥ x ∈ V
def Irred (ρ : G → Mat n k) : Prop := 0 < n ∧ ∀ V, Stable ρ V → V = ⊥ ∨ V = ⊤
def Iso (ρ : G → Mat n k) (ρ' : G → Mat d k) : Prop := ∃ e : (Fin n → k) ≃ₗ[k] (Fin d → k), ∀ g x, e (ρ g *ᵥ x) = ρ' g *ᵥ e x
end

def St_burnside : Prop := ∀ (G k : Type) [Group G] [Field k] [IsAlgClosed k] (n : ℕ) (ρ : G →* Mat n k), Irred ρ →
  Submodule.span k (Set.range ρ) = ⊤

def St_irred_map : Prop := ∀ (G k k' : Type) [Group G] [Field k] [IsAlgClosed k] [Field k'] (φ : k →+* k') (n : ℕ) (ρ : G →* Mat n k),
  Irred ρ → Irred fun g => (ρ g).map φ

def St_independent : Prop := ∀ (G k I : Type) [Group G] [Field k] [IsAlgClosed k] [CharZero k] [Fintype I] (d : I → ℕ)
  (T : ∀ i, G →* Mat (d i) k), (∀ i, Irred (T i)) → (∀ i j, Iso (T i) (T j) → i = j) → LinearIndependent k fun i g => (T i g).trace

def St_split_unique : Prop := ∀ (G k I J : Type) [Group G] [Field k] [IsAlgClosed k] [CharZero k] [Fintype I] [Fintype J] (d : I → ℕ)
  (d' : J → ℕ) (T : ∀ i, G →* Mat (d i) k) (T' : ∀ j, G →* Mat (d' j) k), (∀ i, Irred (T i)) → (∀ j, Irred (T' j)) →
  (∀ g, ∑ i, (T i g).trace = ∑ j, (T' j g).trace) → ∃ e : I ≃ J, ∀ i, Iso (T i) (T' (e i))

def St_iso_charpoly : Prop := ∀ (G k : Type) [Field k] (n d : ℕ) (ρ : G → Mat n k) (ρ' : G → Mat d k), Iso ρ ρ' →
  n = d ∧ (∀ g, (ρ g).charpoly = (ρ' g).charpoly ∧ (ρ g).trace = (ρ' g).trace) ∧ (Irred ρ → Irred ρ') ∧ Iso ρ' ρ ∧
    ∀ c : G → k, (∀ g, ρ g = c g • 1) → ∀ g, ρ' g = c g • 1

def St_subquotient : Prop := ∀ (G k : Type) [Group G] [Field k] (n d : ℕ) (ρ : G →* Mat n k) (U : G →* Mat d k)
  (V : Submodule k (Fin n → k)) (π : (Fin n → k) →ₗ[k] (Fin d → k)), Stable ρ V → V.map π = ⊤ →
  (∀ g, ∀ x ∈ V, π (ρ g *ᵥ x) = U g *ᵥ π x) → ∃ (e : ℕ) (B : G →* Mat e k), ∀ g, (ρ g).trace = (U g).trace + (B g).trace

def St_sub : Prop := ∀ (G k : Type) [Group G] [Field k] (n d : ℕ) (ρ : G →* Mat n k) (U : G →* Mat d k) (A : Matrix (Fin n) (Fin d) k),
  Irred U → A ≠ 0 → (∀ g, ρ g * A = A * U g) → ∃ (e : ℕ) (B : G →* Mat e k), ∀ g, (ρ g).trace = (U g).trace + (B g).trace

def St_flag_charpoly : Prop := ∀ (k : Type) [Field k] (n r : ℕ) (A : Mat n k) (V : Fin (r + 1) → Submodule k (Fin n → k)) (d : Fin r → ℕ)
  (B : ∀ i, Mat (d i) k) (π : ∀ i, (Fin n → k) →ₗ[k] (Fin (d i) → k)), V 0 = ⊥ → V (Fin.last r) = ⊤ →
  (∀ i, (∀ x ∈ V i.succ, A *ᵥ x ∈ V i.succ) ∧ (V i.succ).map (π i) = ⊤ ∧ (∀ x ∈ V i.succ, π i (A *ᵥ x) = B i *ᵥ π i x) ∧
    V i.succ ⊓ LinearMap.ker (π i) = V i.castSucc) → A.charpoly = ∏ i, (B i).charpoly ∧ A.trace = ∑ i, (B i).trace

def St_series : Prop := ∀ (G k : Type) [Group G] [Field k] (n : ℕ) (ρ : G →* Mat n k), ∃ (r : ℕ)
  (V : Fin (r + 1) → Submodule k (Fin n → k)) (d : Fin r → ℕ) (U : ∀ i, G →* Mat (d i) k) (P : ∀ i, Matrix (Fin (d i)) (Fin n) k)
  (Q : ∀ i, Matrix (Fin n) (Fin (d i)) k), V 0 = ⊥ ∧ V (Fin.last r) = ⊤ ∧ ∀ i, Irred (U i) ∧ (∀ g, U i g = P i * ρ g * Q i) ∧
    Stable ρ (V i.succ) ∧ (V i.succ).map (P i).mulVecLin = ⊤ ∧ (∀ g, ∀ x ∈ V i.succ, P i *ᵥ (ρ g *ᵥ x) = U i g *ᵥ (P i *ᵥ x)) ∧
    V i.succ ⊓ LinearMap.ker (P i).mulVecLin = V i.castSucc

def St_newton : Prop := ∀ (k : Type) [Field k] [CharZero k] (s t : Multiset k), (∀ j : ℕ, (s.map (· ^ j)).sum = (t.map (· ^ j)).sum) → s = t

def St_trace_pow : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ) (A : Mat n k) (j : ℕ),
  (A ^ j).trace = (A.charpoly.roots.map (· ^ j)).sum

def St_charpoly_of_traces : Prop := ∀ (k I J : Type) [Field k] [CharZero k] [Fintype I] [Fintype J] (d : I → ℕ) (d' : J → ℕ)
  (A : ∀ i, Mat (d i) k) (B : ∀ j, Mat (d' j) k), (∀ m : ℕ, ∑ i, (A i ^ m).trace = ∑ j, (B j ^ m).trace) →
  ∏ i, (A i).charpoly = ∏ j, (B j).charpoly

def St_int_root : Prop := ∀ (k : Type) [Field k] [CharZero k] (P : k[X]) (Q : ℤ[X]) (e : ℕ), P.Monic → 0 < e →
  P ^ e = Q.map (Int.castRingHom k) → ∃ R : ℤ[X], P = R.map (Int.castRingHom k)

def St_weight_part : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (I : Type) [Fintype I] (P : I → (PadicAlgCl ℓ)[X]) (w : I → ℕ) (Q : ℤ[X]) (q : ℕ),
  2 ≤ q → (∀ i, (P i).Monic) → ∏ i, P i = Q.map (Int.castRingHom _) → (∀ i, ∀ z ∈ (P i).roots, IsWeilInteger q (w i) z) →
  ∀ j, ∃ R : ℤ[X], ∏ i with w i = j, P i = R.map (Int.castRingHom _)

def induced {G k : Type} [Group G] [Field k] (H : Subgroup G) (f : H → k) (g : G) : k :=
  ∑ᶠ x : G ⧸ H, if h : x.out⁻¹ * g * x.out ∈ H then f ⟨_, h⟩ else 0

def St_induce : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G) [H.FiniteIndex]
  (ℓ r : ℕ) [Fact ℓ.Prime] (R : H →ₜ* Mat r ℚ_[ℓ]), IsOpen (H : Set G) → ∃ (N : ℕ) (R' : G →ₜ* Mat N ℚ_[ℓ]),
    (∀ g, (R' g).trace = induced H (fun h => (R h).trace) g) ∧ ∀ g, (∀ x : G, ∃ h : x⁻¹ * g * x ∈ H, R ⟨_, h⟩ = 1) → R' g = 1

def St_reciprocity : Prop := ∀ (G I J : Type) [Group G] [Fintype I] [Fintype J] (H : Subgroup G) [H.FiniteIndex] (d : I → ℕ) (d' : J → ℕ)
  (T : ∀ i, H →* Mat (d i) ℂ) (T' : ∀ j, G →* Mat (d' j) ℂ) (ψ : G →* ℂ), (∀ i, Irred (T i)) → (∀ j, Irred (T' j)) →
  (∀ g, ∑ j, (T' j g).trace = induced H (fun h => ∑ i, (T i h).trace) g) →
  Nat.card {j // ∀ g, T' j g = ψ g • 1} = Nat.card {i // ∀ h : H, T i h = ψ h • 1}

section
variable {P : Type} (f : P → ℂ → ℂ) (S : Set P)

structure IsPartialLForFactors (W m : ℕ) (F : ℂ → ℂ) : Prop where
  hasProd (s : ℂ) : (W : ℝ) / 2 + 1 < s.re → HasProd (fun v : (Sᶜ : Set P) => f v s) (F s / (s - (W / 2 : ℕ) - 1) ^ m)
  holomorphic : DifferentiableOn ℂ F {s | (W : ℝ) / 2 < s.re}
  riemann (s : ℂ) : (W : ℝ) / 2 < s.re → F s = 0 → s.re = ((W : ℝ) + 1) / 2
  count : ∃ C : ℝ, ∀ (t : ℝ) (T : Finset ℝ), (∀ γ ∈ T, |γ - t| ≤ 1) →
    ∑ γ ∈ T, (analyticOrderNatAt F (((W : ℂ) + 1) / 2 + γ * .I) : ℝ) ≤ C * Real.log (2 + |t|)
end

def factorOf (α : Multiset ℂ) (q : ℕ) (s : ℂ) : ℂ := (α.map fun z => 1 - z * (q : ℂ) ^ (-s)).prod⁻¹

def St_finite_change : Prop := ∀ (P : Type) (q : P → ℕ) (α : P → Multiset ℂ) (S S' : Set P) (W m : ℕ) (F), S ⊆ S' → (S' \ S).Finite →
  (∀ v ∈ S' \ S, 2 ≤ q v ∧ ∀ z ∈ α v, ‖z‖ ≤ (q v : ℝ) ^ ((W : ℝ) / 2)) → IsPartialLForFactors (fun v => factorOf (α v) (q v)) S W m F →
  ∃ F', IsPartialLForFactors (fun v => factorOf (α v) (q v)) S' W m F'

def St_shift : Prop := ∀ (P : Type) (f : P → ℂ → ℂ) (S : Set P) (w m : ℕ) (F), (Odd w → m = 0) → IsPartialLForFactors f S 0 m F →
  IsPartialLForFactors (fun v s => f v (s - w / 2)) S w m fun s => F (s - w / 2)

def St_product : Prop := ∀ (P I : Type) [Fintype I] (f : I → P → ℂ → ℂ) (S : Set P) (w m : I → ℕ) (F : I → ℂ → ℂ) (W : ℕ),
  (∀ i, w i ≤ W ∧ (Odd (w i) → m i = 0) ∧ IsPartialLForFactors (f i) S (w i) (m i) (F i)) →
  ∃ F', IsPartialLForFactors (fun v s => ∏ i, f i v s) S W (∑ i with w i = 2 * (W / 2), m i) F'

def St_any_set : Prop := ∀ (P : Type) (q : P → ℕ) (α : P → Multiset ℂ) (S S' : Set P) (W m : ℕ) (F), S ⊆ S' → (S' \ S).Finite →
  (∀ v ∈ S' \ S, 2 ≤ q v) → IsPartialLForFactors (fun v => factorOf (α v) (q v)) S' W m F →
  ∃ L : ℂ → ℂ, MeromorphicOn L {s | (W : ℝ) / 2 < s.re} ∧
    (∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ < s.re → HasProd (fun v : (Sᶜ : Set P) => factorOf (α v) (q v) s) (L s)) ∧
    ∀ s : ℂ, (W : ℝ) / 2 < s.re → 0 < meromorphicOrderAt L s → s.re = ((W : ℝ) + 1) / 2

def St_high_degree : Prop := ∀ (K : Type) [Field K] [NumberField K] (θ : ℝ), 0 ≤ θ →
  (fun x : ℝ => ∑ᶠ v ∈ {v : Place K | ¬ (norm v).Prime ∧ (norm v : ℝ) ≤ x}, (norm v : ℝ) ^ θ * Real.log (norm v))
    =O[atTop] fun x => x ^ (θ + 1 / 2) * Real.log x ^ 2

def St_frobenius : Prop := ∀ (K : Type) [Field K] [NumberField K] (v : Place K), (∃ 𝔓, IsPrimeOver 𝔓 v) ∧
  (∀ 𝔓, IsPrimeOver 𝔓 v → ∃ σ, IsFrobeniusOf 𝔓 v σ) ∧
  ∀ 𝔓 𝔓', IsPrimeOver 𝔓 v → IsPrimeOver 𝔓' v → ∃ g : Gal K, ∀ x, x ∈ 𝔓 ↔ g • x ∈ 𝔓'

def St_local : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (ρ : Rep K ℓ n) (v : Place K),
  (∃! P, ρ.IsLocalPolynomial v P) ∧ ∀ σ, IsUnramifiedAt ρ.toHom v → IsFrobenius v σ → ρ.localPolynomial v = (ρ.mat σ).charpoly

structure PlaceFacts (K : Type) [Field K] [NumberField K] : Prop where
  two_le (v : Place K) : 2 ≤ norm v
  finite_le (x : ℕ) : {v : Place K | norm v ≤ x}.Finite
  infinite : Infinite (Place K)
  prime (v : Place K) : ∃! p : ℕ, p.Prime ∧ LiesOver v p
  pow (v : Place K) (p : ℕ) : p.Prime → LiesOver v p → ∃ f, 0 < f ∧ norm v = p ^ f
  finite_over (p : ℕ) : p.Prime → {v : Place K | LiesOver v p}.Finite ∧ {v : Place K | LiesOver v p}.ncard ≤ Module.finrank ℚ K
  cofinite {s : Set (Place K)} : sᶜ.Finite → DensityOne s
  inter {s t : Set (Place K)} : DensityOne s → DensityOne t → DensityOne (s ∩ t)
  mono {s t : Set (Place K)} : s ⊆ t → DensityOne s → DensityOne t
  good (ℓ : ℕ) [Fact ℓ.Prime] {n} (ρ : Rep K ℓ n) : {v | ¬ ρ.IsGood v}.Finite

def St_places : Prop := ∀ (K : Type) [Field K] [NumberField K], PlaceFacts K

def St_embedding : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (PadicAlgCl ℓ →+* ℂ) ∧
  ∀ ι : ℚ_[ℓ] →+* ℂ, ∃ ι' : PadicAlgCl ℓ →+* ℂ, ι'.comp (algebraMap _ _) = ι

def St_cyclotomic : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime],
  (∀ (v : Place K) σ, ¬ LiesOver v ℓ → IsFrobenius v σ → cyclotomic ℓ σ = norm v) ∧
  ∀ k : ℕ, ∃ ρ : Rep K ℓ 1, (∀ σ, ρ.mat σ = cyclotomic ℓ σ ^ k • 1) ∧ ρ.HasExponent k

def Rep.hom {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] {n : ℕ} (ρ : Rep K ℓ n) : Gal K →ₜ* Mat n (PadicAlgCl ℓ) :=
  ⟨(Units.coeHom _).comp ρ.toHom.toMonoidHom, Units.continuous_val.comp ρ.toHom.continuous⟩

structure SeriesFacts (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] : Prop where
  series {n} (ρ : Rep K ℓ n) : Nonempty ρ.Series
  charpoly {n} (ρ : Rep K ℓ n) (c : ρ.Series) (σ) : (ρ.mat σ).charpoly = ∏ i, ((c.factor i).mat σ).charpoly ∧
    (ρ.mat σ).trace = ∑ i, ((c.factor i).mat σ).trace ∧ (ρ.toHom σ = 1 → ∀ i, (c.factor i).toHom σ = 1)
  constituent {n d} (ρ : Rep K ℓ n) (c : ρ.Series) (U : Rep K ℓ d) : U.IsConstituent ρ ↔ ∃ i, U.IsIso (c.factor i)
  constituent_iff {n d} (ρ : Rep K ℓ n) (U : Rep K ℓ d) : U.IsConstituent ρ ↔ U.IsIrreducible ∧
    ∃ (e : ℕ) (B : Gal K →* Mat e (PadicAlgCl ℓ)), ∀ σ, (ρ.mat σ).trace = (U.mat σ).trace + (B σ).trace
  count {n} (ρ : Rep K ℓ n) (c c' : ρ.Series) (k) : c.count k = c'.count k
  directSum {I : Type} [Finite I] {m : I → ℕ} (U : ∀ i, Rep K ℓ (m i)) : ∃ (n : ℕ) (ρ : Rep K ℓ n), ρ.IsDirectSum U
  of_directSum {I : Type} [Fintype I] {m : I → ℕ} (U : ∀ i, Rep K ℓ (m i)) {n} (ρ : Rep K ℓ n) : ρ.IsDirectSum U →
    (∀ σ, (ρ.mat σ).charpoly = ∏ i, ((U i).mat σ).charpoly ∧ (ρ.mat σ).trace = ∑ i, ((U i).mat σ).trace ∧
      ((∀ i, (U i).toHom σ = 1) → ρ.toHom σ = 1)) ∧ ∀ {d} (T : Rep K ℓ d), T.IsConstituent ρ ↔ ∃ i, T.IsConstituent (U i)

def St_series_facts : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime], SeriesFacts K ℓ

def St_countable : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ M : ℕ → IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ),
  (∀ i, FiniteDimensional ℚ_[ℓ] (M i)) ∧ ∀ s : Finset (PadicAlgCl ℓ), ∃ i, ∀ x ∈ s, x ∈ M i

def St_entries : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  (ℓ n : ℕ) [Fact ℓ.Prime] (ρ : G →ₜ* Mat n (PadicAlgCl ℓ)),
  ∃ M : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ), FiniteDimensional ℚ_[ℓ] M ∧ ∀ g i j, ρ g i j ∈ M

def St_restriction : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] (ℓ n : ℕ) [Fact ℓ.Prime] (ρ : G →ₜ* Mat n (PadicAlgCl ℓ))
  (M : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)), FiniteDimensional ℚ_[ℓ] M → (∀ g i j, ρ g i j ∈ M) →
  ∃ (r e : ℕ) (R : G →ₜ* Mat r ℚ_[ℓ]), 0 < e ∧ (∀ g, ρ g = 1 → R g = 1) ∧ ∀ g (a : ℤ), (ρ g).trace = a → (R g).trace = e * a

structure Datum where
  G : Type
  [grp : Group G]
  [top : TopologicalSpace G]
  P : Type
  norm : P → ℕ
  Frob : P → G → Prop
  Inert : P → G → Prop
  Over : P → ℕ → Prop
  Unram : ℕ → Prop
  cyc : ∀ (ℓ : ℕ) [Fact ℓ.Prime], G → ℚ_[ℓ]

attribute [instance] Datum.grp Datum.top

@[reducible] def ofField (K : Type) [Field K] [NumberField K] : Datum where
  G := Gal K
  P := Place K
  norm := norm
  Frob := IsFrobenius
  Inert v σ := ∃ 𝔓, IsPrimeOver 𝔓 v ∧ InInertiaOf 𝔓 σ
  Over := LiesOver
  Unram p := ¬ (p : ℤ) ∣ discr K
  cyc ℓ _ σ := (cyclotomicCharacter (AlgebraicClosure K) ℓ σ.toRingEquiv).1

abbrev Qbar := AlgebraicClosure ℚ
abbrev AbsoluteGaloisRat := Qbar ≃ₐ[ℚ] Qbar

def IsFrobeniusRat (p : ℕ) (σ : AbsoluteGaloisRat) : Prop := ∃ 𝔓 : Ideal (𝓞 Qbar), 𝔓.IsPrime ∧ (p : 𝓞 Qbar) ∈ 𝔓 ∧ ∀ x, σ • x - x ^ p ∈ 𝔓
def IsInertiaRat (p : ℕ) (σ : AbsoluteGaloisRat) : Prop := ∃ 𝔓 : Ideal (𝓞 Qbar), 𝔓.IsPrime ∧ (p : 𝓞 Qbar) ∈ 𝔓 ∧ ∀ x, σ • x - x ∈ 𝔓

@[reducible] def ofSub (k : IntermediateField ℚ Qbar) [NumberField k] : Datum where
  G := k.fixingSubgroup
  P := Place k
  norm := norm
  Frob v σ := ∃ 𝔓 : Ideal (𝓞 Qbar), 𝔓.IsPrime ∧ 𝔓.LiesOver v.asIdeal ∧ ∀ x, σ.1 • x - x ^ norm v ∈ 𝔓
  Inert v σ := ∃ 𝔓 : Ideal (𝓞 Qbar), 𝔓.IsPrime ∧ 𝔓.LiesOver v.asIdeal ∧ ∀ x, σ.1 • x - x ∈ 𝔓
  Over := LiesOver
  Unram p := ∀ σ, IsInertiaRat p σ → σ ∈ k.fixingSubgroup
  cyc ℓ _ σ := (cyclotomicCharacter Qbar ℓ σ.1.toRingEquiv).1

namespace Datum
variable (D : Datum) {ℓ r : ℕ} [Fact ℓ.Prime]

def DensityOne (s : Set D.P) : Prop :=
  Tendsto (fun x : ℕ => ({v ∈ s | D.norm v ≤ x}.ncard / {v : D.P | D.norm v ≤ x}.ncard : ℝ)) atTop (𝓝 1)

def Small (R : D.G →ₜ* Mat r ℚ_[ℓ]) (β : ℝ) : Prop :=
  ∃ C : ℝ, D.DensityOne {v | ∀ σ, D.Frob v σ → ∃ a : ℤ, (R σ).trace = a ∧ |(a : ℝ)| ≤ C * (D.norm v : ℝ) ^ β}

def Admissible (R : D.G →ₜ* Mat r ℚ_[ℓ]) : Prop := (∀ᶠ v in cofinite, ∀ σ, D.Inert v σ → R σ = 1) ∧ ∃ β, D.Small R β

def Good (R : D.G →ₜ* Mat r ℚ_[ℓ]) (v : D.P) : Prop :=
  ∃ p : ℕ, p.Prime ∧ D.Over v p ∧ p ≠ ℓ ∧ D.Unram p ∧ ∀ v', D.Over v' p → ∀ σ, D.Inert v' σ → R σ = 1

def Occurs (R : D.G →ₜ* Mat r ℚ_[ℓ]) (ι : ℚ_[ℓ] →+* ℂ) {d : ℕ} (T : D.G →* Mat d ℂ) : Prop :=
  Irred T ∧ ∃ (e : ℕ) (B : D.G →* Mat e ℂ), ∀ σ, ι (R σ).trace = (T σ).trace + (B σ).trace

def IntegerTraces : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (R : D.G →ₜ* Mat r ℚ_[ℓ]) (v), D.Admissible R → D.Good R v →
  ∃ Q : ℤ[X], (∀ σ, D.Frob v σ → (R σ).charpoly = Q.map (Int.castRingHom _)) ∧ ∀ β, D.Small R β → ∀ z ∈ Q.aroots ℂ, ‖z‖ ≤ (D.norm v : ℝ) ^ β

def FrobeniusEigenvaluesWeilNumbers : Prop := ∀ (ℓ r d : ℕ) [Fact ℓ.Prime] (R : D.G →ₜ* Mat r ℚ_[ℓ]) (ι) (T : D.G →* Mat d ℂ), D.Admissible R → D.Occurs R ι T →
  ∃ w : ℤ, ∀ v σ, D.Good R v → D.Frob v σ → ∀ z ∈ (T σ).charpoly.roots,
    ‖z‖ = (D.norm v : ℝ) ^ ((w : ℝ) / 2) ∧ IsIntegral ℤ z ∧ ∀ z' ∈ (minpoly ℚ z).aroots ℂ, ‖z'‖ = ‖z‖

def TraceFields : Prop := ∀ (ℓ r d : ℕ) [Fact ℓ.Prime] (R : D.G →ₜ* Mat r ℚ_[ℓ]) (ι) (T : D.G →* Mat d ℂ), D.Admissible R → D.Occurs R ι T →
  ∃ E : Subfield ℂ, NumberField E ∧ (∀ v σ, D.Good R v → D.Frob v σ → (T σ).trace ∈ E) ∧ ∀ τ : E →+* ℂ, ∃ (d' : ℕ) (T' : D.G →* Mat d' ℂ),
    D.Occurs R ι T' ∧ ∀ v σ, D.Good R v → D.Frob v σ → ∀ t : E, t = (T σ).trace → τ t = (T' σ).trace

def PolynomialFields : Prop := ∀ (ℓ r d : ℕ) [Fact ℓ.Prime] (R : D.G →ₜ* Mat r ℚ_[ℓ]) (ι) (T : D.G →* Mat d ℂ), D.Admissible R →
  D.Occurs R ι T → ∃ (E : Subfield ℂ) (P : D.P → E[X]), NumberField E ∧
    (∀ v σ, D.Good R v → D.Frob v σ → (T σ).charpoly = (P v).map E.subtype) ∧ ∀ τ : E →+* ℂ, ∃ (d' : ℕ) (T' : D.G →* Mat d' ℂ),
      D.Occurs R ι T' ∧ ∀ v σ, D.Good R v → D.Frob v σ → (T' σ).charpoly = (P v).map τ

def RiemannUnitary : Prop := ∀ (ℓ r d : ℕ) [Fact ℓ.Prime] (R : D.G →ₜ* Mat r ℚ_[ℓ]) (ι) (T : D.G →* Mat d ℂ) (S : Set D.P),
  D.Admissible R → D.Occurs R ι T → S.Finite → (∀ v ∉ S, D.Good R v) → ∃ (α : D.P → Multiset ℂ) (F : ℂ → ℂ),
    (∀ v ∉ S, ∀ σ, D.Frob v σ → α v = (T σ).charpoly.roots.map fun z : ℂ => z / (‖z‖ : ℂ)) ∧
    IsPartialLForFactors (fun v => factorOf (α v) (D.norm v)) S 0 (if ∃ j : ℤ, ∀ σ, T σ = ι (D.cyc ℓ σ) ^ j • 1 then 1 else 0) F

def PrimeSum : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (R : D.G →ₜ* Mat r ℚ_[ℓ]) (ι : ℚ_[ℓ] →+* ℂ) (θ C : ℝ) (a : D.P → ℤ) (S : Set D.P)
  (I : Type) [Fintype I] (d : I → ℕ) (T : ∀ i, D.G →* Mat (d i) ℂ), 0 ≤ θ → S.Finite →
  (∀ v ∉ S, D.Good R v ∧ (∀ σ, D.Frob v σ → (R σ).trace = a v) ∧ |(a v : ℝ)| ≤ C * (D.norm v : ℝ) ^ θ) →
  (∀ i, Irred (T i)) → (∀ σ, ι (R σ).trace = ∑ i, (T i σ).trace) →
  (fun x : ℝ => (∑ᶠ v ∈ {v | v ∉ S ∧ (D.norm v : ℝ) ≤ x}, a v * Real.log (D.norm v)) -
    Nat.card {i // ∀ σ, T i σ = ι (D.cyc ℓ σ) ^ ⌊θ⌋₊ • 1} * x ^ (⌊θ⌋₊ + 1) / (⌊θ⌋₊ + 1)) =O[atTop] fun x => x ^ (θ + 1 / 2) * Real.log x ^ 2

def Chebotarev : Prop := ∀ s, D.DensityOne s → Dense {σ | ∃ v ∈ s, (D.norm v).Prime ∧ D.Frob v σ}

structure DatumArithmeticProperties : Prop where
  integerTraces : D.IntegerTraces
  pure : D.FrobeniusEigenvaluesWeilNumbers
  polynomialFields : D.PolynomialFields
  riemannUnitary : D.RiemannUnitary
  primeSum : D.PrimeSum
  chebotarev : D.Chebotarev

structure Matches (D D' : Datum) where
  e : D.G ≃ₜ* D'.G
  b : D.P ≃ D'.P
  norm (v) : D'.norm (b v) = D.norm v
  frob (v σ) : D'.Frob (b v) (e σ) ↔ D.Frob v σ
  inert (v σ) : D'.Inert (b v) (e σ) ↔ D.Inert v σ
  lies (v p) : D'.Over (b v) p ↔ D.Over v p
  unram (p : ℕ) : p.Prime → D.Unram p → D'.Unram p
  cyc (ℓ : ℕ) [Fact ℓ.Prime] (σ) : D'.cyc ℓ (e σ) = D.cyc ℓ σ

end Datum

def St_transport : Prop := ∀ D D' : Datum, Nonempty (D.Matches D') → D'.DatumArithmeticProperties → D.DatumArithmeticProperties

def St_discr : Prop := ∀ (k : IntermediateField ℚ Qbar) [NumberField k] (p : ℕ), p.Prime → ¬ (p : ℤ) ∣ discr k → (ofSub k).Unram p

def St_matches : Prop := ∀ (K : Type) [Field K] [NumberField K],
  ∃ (k : IntermediateField ℚ Qbar) (_ : NumberField k), Nonempty ((ofField K).Matches (ofSub k))

def incl {k k' : IntermediateField ℚ Qbar} (h : k ≤ k') : k'.fixingSubgroup →ₜ* k.fixingSubgroup :=
  ⟨Subgroup.inclusion (IntermediateField.fixingSubgroup_le h), continuous_inclusion (IntermediateField.fixingSubgroup_le h)⟩

structure SubFacts (k : IntermediateField ℚ Qbar) [NumberField k] : Prop where
  frob (v : Place k) : ∃ σ, (ofSub k).Frob v σ
  good {ℓ r : ℕ} [Fact ℓ.Prime] (R : k.fixingSubgroup →ₜ* Mat r ℚ_[ℓ]) : (∀ᶠ v in cofinite, ∀ σ, (ofSub k).Inert v σ → R σ = 1) →
    {v | ¬ (ofSub k).Good R v}.Finite
  inertQ {p : ℕ} {σ : k.fixingSubgroup} : p.Prime → (IsInertiaRat p σ.1 ↔ ∃ v, LiesOver v p ∧ (ofSub k).Inert v σ)
  inert {k' : IntermediateField ℚ Qbar} [NumberField k'] (h : k ≤ k') (v' σ) : (ofSub k').Inert v' σ →
    ∃ v, (ofSub k).Inert v (incl h σ) ∧ ∀ p, LiesOver v p ↔ LiesOver v' p
  degree_one {k' : IntermediateField ℚ Qbar} [NumberField k'] (h : k ≤ k') (v' σ) : (norm v').Prime → (ofSub k').Frob v' σ →
    ∃ v, norm v = norm v' ∧ (ofSub k).Frob v (incl h σ) ∧ ∀ p, LiesOver v p ↔ LiesOver v' p

def St_sub_facts : Prop := ∀ (k : IntermediateField ℚ Qbar) [NumberField k], SubFacts k

def St_cyclotomic_place : Prop := ∀ (k : IntermediateField ℚ Qbar) [NumberField k] (v : Place k) (σ : k.fixingSubgroup) (p j : ℕ),
  p.Prime → LiesOver v p → (ofSub k).Unram p → (ofSub k).Frob v σ → 0 < j →
  ∃ (k' : IntermediateField ℚ Qbar) (_ : NumberField k') (h : k ≤ k') (v' : Place k') (σ' : k'.fixingSubgroup),
    (ofSub k').Unram p ∧ LiesOver v' p ∧ (ofSub k').Frob v' σ' ∧ incl h σ' = σ ^ j

def St_induced_frobenius : Prop := ∀ (k : IntermediateField ℚ Qbar) [NumberField k] (A : Type) [Field A] (p : ℕ) (τ : AbsoluteGaloisRat)
  (f : k.fixingSubgroup → A) (a : Place k → A), p.Prime → (ofSub k).Unram p → IsFrobeniusRat p τ →
  (∀ v σ, LiesOver v p → (ofSub k).Frob v σ → f σ = a v) → induced k.fixingSubgroup f τ = ∑ᶠ v ∈ {v : Place k | norm v = p}, a v

def IntegerTracesPurityOverSubfields : Prop := ∀ (k : IntermediateField ℚ Qbar) [NumberField k], (ofSub k).IntegerTraces ∧ (ofSub k).FrobeniusEigenvaluesWeilNumbers ∧ (ofSub k).TraceFields ∧
  (ofSub k).RiemannUnitary ∧ (ofSub k).Chebotarev ∧ ∀ (k' : IntermediateField ℚ Qbar) [NumberField k'] (h : k ≤ k') (ℓ r : ℕ) [Fact ℓ.Prime]
    (R : k.fixingSubgroup →ₜ* Mat r ℚ_[ℓ]), (ofSub k).Admissible R → (ofSub k').Admissible (R.comp (incl h))

def AdicPrimeSum : Prop := ∀ (ℓ r : ℕ) [Fact ℓ.Prime] (R : AbsoluteGaloisRat →ₜ* Mat r ℚ_[ℓ]) (ι : ℚ_[ℓ] →+* ℂ) (θ C : ℝ) (a : ℕ → ℤ) (N : ℕ)
  (I : Type) [Fintype I] (d : I → ℕ) (T : ∀ i, AbsoluteGaloisRat →* Mat (d i) ℂ), 0 ≤ θ →
  (∀ p ≥ N, p.Prime → (∀ σ, IsInertiaRat p σ → R σ = 1) ∧ (∃ σ, IsFrobeniusRat p σ) ∧ (∀ σ, IsFrobeniusRat p σ → (R σ).trace = a p) ∧ |(a p : ℝ)| ≤ C * (p : ℝ) ^ θ) →
  (∀ i, Irred (T i)) → (∀ σ, ι (R σ).trace = ∑ i, (T i σ).trace) →
  (fun x : ℝ => (∑ p ∈ Finset.Iic ⌊x⌋₊ with p.Prime ∧ N ≤ p, a p * Real.log p) -
    Nat.card {i // ∀ σ, T i σ = ι (cyclotomicCharacter Qbar ℓ σ.toRingEquiv).1 ^ ⌊θ⌋₊ • 1} * x ^ (⌊θ⌋₊ + 1) / (⌊θ⌋₊ + 1))
      =O[atTop] fun x => x ^ (θ + 1 / 2) * Real.log x ^ 2

def St_conjugate_powers : Prop := ∀ (k : IntermediateField ℚ Qbar) [NumberField k] (ℓ r d d' : ℕ) [Fact ℓ.Prime]
  (R : k.fixingSubgroup →ₜ* Mat r ℚ_[ℓ]) (ι) (T : k.fixingSubgroup →* Mat d ℂ) (T' : k.fixingSubgroup →* Mat d' ℂ)
  (τ : algebraicClosure ℚ ℂ →+* ℂ), (ofSub k).Admissible R → (ofSub k).Occurs R ι T → (ofSub k).Occurs R ι T' →
  (∀ v σ, (ofSub k).Good R v → (ofSub k).Frob v σ → ∀ t : algebraicClosure ℚ ℂ, t = (T σ).trace → τ t = (T' σ).trace) →
  ∀ v σ (j : ℕ), (ofSub k).Good R v → (ofSub k).Frob v σ → 0 < j → ∀ t : algebraicClosure ℚ ℂ, t = (T (σ ^ j)).trace → τ t = (T' (σ ^ j)).trace

def St_polynomial_fields : Prop := ∀ (k : IntermediateField ℚ Qbar) [NumberField k], (ofSub k).PolynomialFields

def St_prime_sum : Prop := ∀ (k : IntermediateField ℚ Qbar) [NumberField k], (ofSub k).PrimeSum

def NumberFieldArithmeticProperties : Prop := ∀ (K : Type) [Field K] [NumberField K], (ofField K).DatumArithmeticProperties

section
variable {K : Type} [Field K] [NumberField K] {ℓ n : ℕ} [Fact ℓ.Prime]

def Rep.complex (U : Rep K ℓ n) (ι : PadicAlgCl ℓ →+* ℂ) : Gal K →* Mat n ℂ := (ι.mapMatrix.toMonoidHom).comp U.hom.toMonoidHom

structure IsModel (ρ : Rep K ℓ n) {r : ℕ} (R : Gal K →ₜ* Mat r ℚ_[ℓ]) (e : ℕ) : Prop where
  pos : 0 < e
  admissible : (ofField K).Admissible R
  good (v) : ρ.IsGood v → (ofField K).Good R v
  trace (σ) : algebraMap _ (PadicAlgCl ℓ) (R σ).trace = e * (ρ.mat σ).trace
  charpoly (σ) : (R σ).charpoly.map (algebraMap _ (PadicAlgCl ℓ)) = (ρ.mat σ).charpoly ^ e
  small (θ) : ρ.HasExponent θ → (ofField K).Small R θ
  occurs (ι : PadicAlgCl ℓ →+* ℂ) {d} (U : Rep K ℓ d) : U.IsConstituent ρ → (ofField K).Occurs R (ι.comp (algebraMap _ _)) (U.complex ι)
  of_occurs (ι : PadicAlgCl ℓ →+* ℂ) (c : ρ.Series) {d} (T : Gal K →* Mat d ℂ) : (ofField K).Occurs R (ι.comp (algebraMap _ _)) T →
    ∃ i, Iso T ((c.factor i).complex ι)
end

def St_model : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ n : ℕ) [Fact ℓ.Prime] (ρ : Rep K ℓ n), ρ.IsIntegral →
  ∃ (r : ℕ) (R : Gal K →ₜ* Mat r ℚ_[ℓ]) (e : ℕ), IsModel ρ R e

def St_basics : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime], Basics K ℓ
def St_purity : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime], Purity K ℓ

def St_one_constituent : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ n d w : ℕ) [Fact ℓ.Prime] (ρ : Rep K ℓ n) (U : Rep K ℓ d) (ι)
  (S : Set (Place K)), ρ.IsIntegral → U.IsConstituent ρ → ρ.HasWeight U w → S.Finite → (∀ v ∉ S, ρ.IsGood v) →
  ((∀ j : ℕ, (∀ σ, U.mat σ = cyclotomic ℓ σ ^ j • 1) → w = 2 * j) ∧
    ∃ F, IsPartialLForFactors (U.eulerFactor ι) S w (if Even w ∧ ∀ σ, U.mat σ = cyclotomic ℓ σ ^ (w / 2) • 1 then 1 else 0) F)

def St_riemann : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime], Riemann K ℓ
def St_pieces : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime], RiemannForPieces K ℓ
def St_coefficients : Prop := ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime], Coefficients K ℓ

end MainClauses.IntegralRep
