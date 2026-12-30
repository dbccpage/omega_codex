import Gln.PadicHodgeTheory.DeRham.Global.CyclotomicLevels
import Gln.PadicHodgeTheory.DeRham.Global.ResidueOperators
import Gln.PadicHodgeTheory.DeRham.Global.RootsAndInequalities

noncomputable section

open MeasureTheory NumberField Filter Function FontaineMazurTheory FontaineMazurTheory.Local FontaineMazurTheory.Local.Periods FontaineMazurTheory.Fine FontaineMazurTheory.Witt
open Real (exp log)

namespace GlobalDeRham

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ} [IsAlgClosed Ω] {ℓ : ℕ} [Fact ℓ.Prime] [Registers G] (T : Tower K Ω G)
  {m n m' n' : Type} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']

section Vectors

variable {N : Level Ω} {k : ℕ}

theorem map_integers_injective :
    Injective (WittVector.map (p := ℓ) (algebraMap (𝓞 N.Fixed) (𝓞 Ω))) :=
  WittVector.map_injective _ (RingOfIntegers.algebraMap.injective _ Ω)

theorem descend_neg {b : WittVector ℓ (𝓞 Ω)} (fixed : ∀ ν ∈ N, conj ν b = b) (γ : Gal(Ω/ℚ)) :
    descend N (conj γ (-b)) = -descend N (conj γ b) := map_integers_injective (by
  rw [map_descend (b := -b) (fun ν h => by rw [map_neg, fixed ν h]), map_neg, map_neg, map_descend fixed])

theorem descend_one (γ : Gal(Ω/ℚ)) : descend N (conj γ (1 : WittVector ℓ (𝓞 Ω))) = 1 := map_integers_injective (by
  rw [map_descend (b := 1) (fun ν _ => map_one _), map_one, map_one])

theorem descend_zero (γ : Gal(Ω/ℚ)) : descend N (conj γ (0 : WittVector ℓ (𝓞 Ω))) = 0 := map_integers_injective (by
  rw [map_descend (b := 0) (fun ν _ => map_zero _), map_zero, map_zero])

abbrev rows [DecidableEq m] {O : Type} [CommRing O] (k : ℕ) (B : Matrix m n (WittVector ℓ O)) :
    Matrix m (n ⊕ m) (Fin k → O) :=
  graphRows (entries k (1 : WittVector ℓ O)) (.of fun a b => entries k (B a b))

theorem entries_one_regular {O : Type} [CommRing O] (z : Fin k → O) (h : z * entries k (1 : WittVector ℓ O) = 0) :
    z = 0 := by rwa [map_one, mul_one] at h

theorem freeRows_rows [DecidableEq m] {O : Type} [CommRing O] (B : Matrix m n (WittVector ℓ O)) : FreeRows (rows k B) :=
  freeRows_graphRows entries_one_regular _

theorem graphRows_fixed [DecidableEq m] {B : Matrix m n (WittVector ℓ (𝓞 Ω))} {ν : Gal(Ω/ℚ)}
    (fixed : ∀ a b, conj ν (B a b) = B a b) (a : m) (b : n ⊕ m) : conj ν (graphRows 1 B a b) = graphRows 1 B a b := by
  obtain b | b := b
  · show conj ν (-B a b) = -B a b
    rw [map_neg, fixed]
  · show conj ν (if a = b then 1 else 0) = if a = b then 1 else 0
    split_ifs
    exacts [map_one _, map_zero _]

theorem map_graphRows [DecidableEq m] {B : Matrix m n (WittVector ℓ (𝓞 Ω))}
    (fixed : ∀ ν ∈ N, ∀ a b, conj ν (B a b) = B a b) (γ : Gal(Ω/ℚ)) :
    ((graphRows 1 B).map fun b => entries k (descend N (conj γ b))) =
      rows k (.of fun a b => descend N (conj γ (B a b))) := by
  refine Matrix.ext fun a b => ?_
  obtain b | b := b
  · show entries k (descend N (conj γ (-B a b))) = -entries k (descend N (conj γ (B a b)))
    rw [descend_neg (fun ν h => fixed ν h a b), map_neg]
  · show entries k (descend N (conj γ (if a = b then 1 else 0))) =
      if a = b then entries k (1 : WittVector ℓ (𝓞 N.Fixed)) else 0
    split_ifs
    · rw [descend_one]
    · rw [descend_zero, map_zero]

theorem exists_descent (e : Ω →+* PadicAlgCl ℓ) (k : ℕ) {c : ℕ} (Φ : Gal(Ω/ℚ) → Matrix m n (DeRhamLocal.Ainf ℓ)) (N₀ : Level Ω)
    (index : N₀.toSubgroup.index ≤ ℓ ^ c) (level : ∀ γ, ∀ ν ∈ N₀, ∀ i j, Φ (γ * ν) i j - Φ γ i j ∈ DeRhamLocal.modulus ℓ k)
    (moves : ∀ g γ i j, Φ (Periods.restrict e g * γ) i j - DeRhamLocal.galoisAinf g (Φ γ i j) ∈ DeRhamLocal.modulus ℓ k) :
    ∃ (N : Level Ω) (B : Matrix m n (WittVector ℓ (𝓞 Ω))), IsNarrow (bound ℓ k c) N ∧ N ≤ N₀ ∧
      (∀ ν ∈ N, ∀ a b, conj ν (B a b) = B a b) ∧
      ∀ (γ : Gal(Ω/ℚ)) a b, WittVector.map (ringOfIntegersToZbar e) (conj γ (B a b)) ≡ lift k (Φ γ a b) [SMOD half ℓ k] := by
  have each (a : m) (b : n) : ∃ v : WittVector ℓ (𝓞 Ω), (∀ᶠ γ in narrow Ω (bound ℓ k c), conj γ v = v) ∧
      ∀ γ : Gal(Ω/ℚ), WittVector.map (ringOfIntegersToZbar e) (conj γ v) ≡ lift k (Φ γ a b) [SMOD half ℓ k] :=
    exists_approximation e (precision_le k) N₀ (mul_le_bound k index) (fun γ => lift k (Φ γ a b))
      (fun γ ν hν => lift_congr (level γ ν hν a b)) fun g γ => (lift_congr (moves g γ a b)).trans (lift_galoisAinf g)
  choose B fixed near using each
  obtain ⟨N, hN, mem⟩ := (eventually_all.2 fun a => eventually_all.2 (fixed a)).and
    (eventually_narrow (H := N₀.toSubgroup) N₀.isOpen (le_bound k index))
  exact ⟨N, .of B, hN, fun ν hν => (mem ν hν).2, fun ν hν => (mem ν hν).1, fun γ a b => near a b γ⟩

theorem exists_algebraic (e : Ω →+* PadicAlgCl ℓ) (k : ℕ) (X : Matrix m n (WittVector ℓ (PadicAlgClosureIntegers₄ ℓ))) :
    ∃ (N : Level Ω) (B : Matrix m n (WittVector ℓ (𝓞 Ω))), (∀ ν ∈ N, ∀ a b, conj ν (B a b) = B a b) ∧
      ∀ a b, WittVector.map (ringOfIntegersToZbar e) (B a b) ≡ X a b [SMOD half ℓ k] := by
  have : Nonempty (Level Ω) := ⟨⟨⊤, Subgroup.normal_top⟩⟩
  obtain ⟨N, h⟩ := (eventually_all.2 fun a => eventually_all.2 fun b => eventually_exists_modEq e k (X a b)).exists
  choose B near using fun a b => h a b 1
  refine ⟨N, .of fun a b => WittVector.map (algebraMap (𝓞 N.Fixed) (𝓞 Ω)) (B a b), fun ν hν a b =>
    WittVector.ext fun i => mem_range_integers.1 ⟨(B a b).coeff i, rfl⟩ ν hν, fun a b => ?_⟩
  have eq : WittVector.map (ringOfIntegersToZbar e) (WittVector.map (algebraMap (𝓞 N.Fixed) (𝓞 Ω)) (B a b)) =
      WittVector.map (ringOfIntegersToZbar (turned N.Fixed e 1)) (B a b) := WittVector.ext fun _ => rfl
  exact eq ▸ near a b

theorem exists_ringOfIntegersToZbar_root (e : Ω →+* PadicAlgCl ℓ) (i : ℕ) : ∃ a : 𝓞 Ω, ringOfIntegersToZbar e a = (DeRhamLocal.pRoots ℓ).1 i := by
  obtain ⟨a, ha⟩ := exists_root e (y := ((DeRhamLocal.pRoots ℓ).1 i).1) (pow_pos (Fact.out : ℓ.Prime).pos i) ℓ
    (congrArg Subtype.val (pRoots_pow (ℓ := ℓ) i))
  exact ⟨a, Subtype.ext ha⟩

theorem ringOfIntegersToZbar_injective {E : Type} [Field E] (j : E →+* PadicAlgCl ℓ) : Injective (ringOfIntegersToZbar j) :=
  fun _ _ eq => RingOfIntegers.ext (j.injective (congrArg Subtype.val eq))

variable {O : Type} [CommRing O] {θ : O →+* PadicAlgClosureIntegers₄ ℓ} {a : DeRhamLocal.Ainf ℓ} {b : WittVector ℓ O}

theorem mem_shown {c : ℤ} (small : DeRhamLocal.IsSmall (a - (c : DeRhamLocal.Ainf ℓ))) (h : WittVector.map θ b ≡ lift k a [SMOD half ℓ k]) :
    a ∈ shown k θ := ⟨mem_admissible.2 ⟨c, lift_sub_mem_inside small⟩, b, h⟩

theorem mem_shown_of_isSmall (small : DeRhamLocal.IsSmall a) (h : WittVector.map θ b ≡ lift k a [SMOD half ℓ k]) :
    a ∈ shown k θ := mem_shown (c := 0) (by rwa [Int.cast_zero, sub_zero]) h

theorem root_mem_shown {j : ℕ} {z : O} (h : θ z = (DeRhamLocal.pRoots ℓ).1 (k - 1 + j)) :
    WittVector.teichmuller ℓ (DeRhamLocal.rt j (DeRhamLocal.pF ℓ)) ∈ shown k θ :=
  mem_shown_of_isSmall (b := WittVector.teichmuller ℓ z) (isSmall_root j) (by
    rw [WittVector.map_teichmuller, h]
    exact ((lift_root j).mono one_le_half).symm)

theorem modulus_mem_shown (h : a ∈ DeRhamLocal.modulus ℓ k) : a ∈ shown k θ :=
  mem_shown_of_congr (zero_mem _) (by rwa [sub_zero])

theorem admissible_of_shown (mem : a ∈ shown k θ) (h : WittVector.map θ b ≡ lift k a [SMOD half ℓ k]) :
    b ∈ admissible ℓ k ((openBall ℓ).comap θ) := by
  have sum := add_mem (admissible_of_mem (half_le_inside (SModEq.sub_mem.1 h))) mem.1
  rw [sub_add_cancel] at sum
  exact map_mem_admissible.1 sum

end Vectors

theorem mem_rows [DecidableEq m] {S : Scale ℕ} {P : ℕ → Traces.Points} {β : ∀ i, ℝ → (P i).Pairing}
    [∀ i δ, (β i δ).IsLocal] {k : ℕ → ℕ} [S.Moderate fun i => ZMod (ℓ ^ k i)] {O : ℕ → Type} [∀ i, CommRing (O i)]
    {W : ∀ i, ℝ → Stacks (Fin (k i) → O i) (ℓ ^ k i) (P i)} {θ : ∀ i, O i →+* PadicAlgClosureIntegers₄ ℓ}
    (h : ∀ i, OnBand (W i) (β i) (θ i)) {δ u : ℕ → ℝ} (hu : Below δ u) (E : Elements S fun i => β i (δ i))
    (B : ∀ i, Matrix m n (WittVector ℓ (O i))) (adm : ∀ i a b, B i a b ∈ admissible ℓ (k i) ((openBall ℓ).comap (θ i)))
    (z : E.El fun i => n ⊕ m → ZMod (ℓ ^ k i)) : (z ∈ E.group fun i => (W i (u i)).solutionGroupPoint (rows (k i) (B i))) ↔
      ∀ a, E.proj (.inr a) z = ∑ b, act E W u (fun i => B i a b) (E.proj (.inl b) z) := by
  have place (i) := (h i).atPlace (hu.pos i)
  refine (mem_graphRows E (W := fun i => W i (u i)) (Q := fun i => entries (k i) (1 : WittVector ℓ (O i)))
    (Ψ := fun i => .of fun a b => entries (k i) (B i a b)) (fun _ => entries_one_regular)
    (acts S u place (b := fun _ => 1) fun _ => one_mem _) (fun a b => acts S u place (b := fun i => B i a b) fun i => adm i a b)
    fun v v' same => (act_one h hu E v).symm.trans (same.trans (act_one h hu E v'))).trans (forall_congr' fun a => ?_)
  exact (act_one h hu E _).congr_left

theorem exists_rows [DecidableEq m] [DecidableEq m'] {M : Window.Models} (windows : Window.HasWindows G T.places M)
    (e : Ω →+* PadicAlgCl ℓ) (k : ℕ) {c : ℕ} (Φ : Gal(Ω/ℚ) → Matrix m n (DeRhamLocal.Ainf ℓ)) (H : Matrix m' n' (DeRhamLocal.Ainf ℓ))
    (N₀ : Level Ω) (index : N₀.toSubgroup.index ≤ ℓ ^ c)
    (level : ∀ γ, ∀ ν ∈ N₀, ∀ i j, Φ (γ * ν) i j - Φ γ i j ∈ DeRhamLocal.modulus ℓ k)
    (moves : ∀ g γ i j, Φ (Periods.restrict e g * γ) i j - DeRhamLocal.galoisAinf g (Φ γ i j) ∈ DeRhamLocal.modulus ℓ k)
    {S : Set (DeRhamLocal.Ainf ℓ)} (finite : S.Finite) (i : ℕ) :
    ∃ (N N' N₁ : Level Ω) (W : ℝ → Stacks (Fin k → 𝓞 N₁.Fixed) (ℓ ^ k) G.points) (ι : Type) (_ : Finite ι)
      (A : ι → Set T.Place) (B : Gal(Ω/ℚ) → Matrix m n (WittVector ℓ (𝓞 N₁.Fixed)))
      (B' : Gal(Ω/ℚ) → Matrix m' n' (WittVector ℓ (𝓞 N₁.Fixed))), IsNarrow (bound ℓ k c) N ∧ N ≤ N₀ ∧
      (∀ t : ℝ, 2 ^ 20 * ((Fintype.card m + Fintype.card (n ⊕ m)) * k * ℓ + 1) ≤ t → T.IsRegular (T.gauge N 1) 1 t
        fun x => Registers.Point.filt ((W x.u).solutionGroupPoint (rows k (B (T.gal x.sheet))))) ∧
      (∀ t : ℝ, 2 ^ 20 * ((Fintype.card m' + Fintype.card (n' ⊕ m')) * k * ℓ + 1) ≤ t → T.IsRegular (T.gauge N' 1) 1 t
        fun x => Registers.Point.filt ((W x.u).solutionGroupPoint (rows k (B' (T.gal x.sheet))))) ∧
      (∀ i, MeasurableSet (A i)) ∧ (∀ᵐ v, T.prime v = ℓ → ∃ i, v ∈ A i) ∧
      ∀ V, T.IsBand ℓ V → (∃ i, V ⊆ A i) → ∃ (τ : K) (θ : 𝓞 N₁.Fixed →+* PadicAlgClosureIntegers₄ ℓ) (z : 𝓞 N₁.Fixed),
        cyclo ℓ (T.gal τ) = 1 ∧ OnBand W (fun δ => G.pairingAt (δ • T.depth V)) θ ∧
        (∀ (γ : K) a b, WittVector.map θ (B (T.gal γ) a b) ≡ lift k (Φ (T.gal (τ * γ)) a b) [SMOD half ℓ k]) ∧
        (∀ a b, WittVector.map θ (B' (T.gal τ⁻¹) a b) ≡ lift k (H a b) [SMOD half ℓ k]) ∧
        (∀ a ∈ S, ∃ b, WittVector.map θ b ≡ lift k a [SMOD half ℓ k]) ∧
        θ z = (DeRhamLocal.pRoots ℓ).1 i ∧ z ^ ℓ ^ i = ℓ := by
  obtain ⟨N, B, hN, le, fixed, near⟩ := exists_descent e k Φ N₀ index level moves
  obtain ⟨N', B', fixed', near'⟩ := exists_algebraic e k (H.map (lift k))
  obtain ⟨x, hx⟩ := exists_ringOfIntegersToZbar_root e i
  obtain ⟨N₁, W, ι, fin, A, le₁, regular, meas, cover, h⟩ :=
    exists_bands T windows e k (N ⊓ N') (finite.image (lift k)) (Set.finite_singleton x)
  have f₁ : ∀ ν ∈ N₁, ∀ a b, conj ν (B a b) = B a b := fun ν hν => fixed ν ((le₁.trans inf_le_left) hν)
  have f₁' : ∀ ν ∈ N₁, ∀ a b, conj ν (B' a b) = B' a b := fun ν hν => fixed' ν ((le₁.trans inf_le_right) hν)
  refine ⟨N, N', N₁, W, ι, fin, A, fun γ => .of fun a b => descend N₁ (conj γ (B a b)),
    fun γ => .of fun a b => descend N₁ (conj γ (B' a b)), hN, le, fun t large => ?_, fun t large => ?_, meas, cover,
    fun V band sub => ?_⟩
  · have := regular m (n ⊕ m) (graphRows 1 B) N t inf_le_left (fun ν hν => graphRows_fixed (fixed ν hν))
      (fun γ => by rw [map_graphRows f₁]; exact freeRows_rows _) large
    simp only [map_graphRows f₁] at this
    exact this
  · have := regular m' (n' ⊕ m') (graphRows 1 B') N' t inf_le_right (fun ν hν => graphRows_fixed (fixed' ν hν))
      (fun γ => by rw [map_graphRows f₁']; exact freeRows_rows _) large
    simp only [map_graphRows f₁'] at this
    exact this
  obtain ⟨τ, one, laws, inS, inZ⟩ := h V band sub
  obtain ⟨τ, rfl⟩ := T.surjective_gal τ
  obtain ⟨z, hz⟩ := inZ x rfl
  replace hz := hz.trans hx
  refine ⟨τ, _, z, one, laws, fun γ a b => ?_, fun a b => ?_, fun a ha => inS _ ⟨a, ha, rfl⟩, hz,
    ringOfIntegersToZbar_injective (turned N₁.Fixed e (T.gal τ)) ?_⟩
  · have := near (T.gal τ * T.gal γ) a b
    rw [← turned_descend e (fun ν hν => f₁ ν hν a b), ← map_mul T.gal] at this
    exact this
  · have eq := turned_descend e (fun ν hν => f₁' ν hν a b) (T.gal τ) (T.gal τ⁻¹)
    rw [← map_mul T.gal, mul_inv_cancel, map_one T.gal, conj_one] at eq
    have := near' a b
    rw [← eq] at this
    exact this
  · rw [map_pow, hz, map_natCast]
    exact pRoots_pow i

theorem exists_graphs {M : Window.Models} (windows : Window.HasWindows G T.places M) (e : Ω →+* PadicAlgCl ℓ)
    {r c : ℕ} (Φ : ℕ → Gal(Ω/ℚ) → Matrix m n (DeRhamLocal.Ainf ℓ)) (H : ℕ → Matrix m' n' (DeRhamLocal.Ainf ℓ)) (N₀ : ℕ → Level Ω)
    (index : ∀ k, (N₀ k).toSubgroup.index ≤ ℓ ^ (c * k)) (small : ∀ k γ i j, DeRhamLocal.IsSmall (Φ k γ i j))
    (small' : ∀ k i j, DeRhamLocal.IsSmall (H k i j))
    (level : ∀ k γ, ∀ ν ∈ N₀ k, ∀ i j, Φ k (γ * ν) i j - Φ k γ i j ∈ DeRhamLocal.modulus ℓ (r * k))
    (moves : ∀ k g γ i j, Φ k (Periods.restrict e g * γ) i j - DeRhamLocal.galoisAinf g (Φ k γ i j) ∈ DeRhamLocal.modulus ℓ (r * k))
    (S : ℕ → Set (DeRhamLocal.Ainf ℓ)) (finite : ∀ k, (S k).Finite) (hS : ∀ k, ∀ a ∈ S k, ∃ c : ℤ, DeRhamLocal.IsSmall (a - (c : DeRhamLocal.Ainf ℓ)))
    (j : ℕ → ℕ) :
    ∃ (N N' : ℕ → Level Ω) (y : ∀ k, Pt K → G.points.Point (n ⊕ m → ZMod (ℓ ^ (r * k))))
      (w : ∀ k, Pt K → G.points.Point (n' ⊕ m' → ZMod (ℓ ^ (r * k)))), T.IsMild ℓ N ∧ (∀ k, N k ≤ N₀ k) ∧
      T.IsRegularFamily N 1 y ∧ T.IsRegularFamily N' 1 w ∧
      (∀ (S : Scale ℕ) (x : ℕ → Pt K), (S.IsCrudeSubgroup₂ fun k => y k (x k)) ∧ S.IsCrudeSubgroup₂ fun k => w k (x k)) ∧
      ∀ᶠ s in T.generic ℓ, ∃ (τ : ℕ → K) (𝒪 : ℕ → Subring (DeRhamLocal.Ainf ℓ)) (hΦ : ∀ k γ a b, Φ k γ a b ∈ 𝒪 k)
        (hH : ∀ k a b, H k a b ∈ 𝒪 k) (root : ∀ k, WittVector.teichmuller ℓ (DeRhamLocal.rt (j k) (DeRhamLocal.pF ℓ)) ∈ 𝒪 k),
        (∀ k, cyclo ℓ (T.gal (τ k)) = 1) ∧ (∀ k, S k ⊆ 𝒪 k) ∧ (∀ k, ∀ a ∈ DeRhamLocal.modulus ℓ (r * k), a ∈ 𝒪 k) ∧
        ∀ δ u : ℕ → ℝ, Below δ u → ∀ E : Elements s.scale fun k => G.pairingAt (δ k • T.depth (s.band k)),
          ∃ 𝔬 : Ops E (fun k => r * k) 𝒪,
          (∀ (γ : ℕ → K) z, (z ∈ E.group fun k => y k ⟨u k, γ k⟩) ↔ ∀ a, E.proj (.inr a) z =
            ∑ b, 𝔬.op (fun k => ⟨_, hΦ k (T.gal (τ k * γ k)) a b⟩) (E.proj (.inl b) z)) ∧
          (∀ z, (z ∈ E.group fun k => w k ⟨u k, (τ k)⁻¹⟩) ↔ ∀ a, E.proj (.inr a) z =
            ∑ b, 𝔬.op (fun k => ⟨_, hH k a b⟩) (E.proj (.inl b) z)) ∧
          (Tendsto (fun k => exp (u k) / (δ k * ℓ ^ j k)) atTop (nhds 0) → Injective (𝔬.op fun k => ⟨_, root k⟩)) := by
  classical
  choose N N' N₁ W ι fin A B B' hN le regular regular' meas cover h using fun k =>
    exists_rows T windows e (r * k) (Φ k) (H k) (N₀ k) (index k) (level k) (moves k) (finite k) (r * k - 1 + j k)
  refine ⟨N, N', fun k x => (W k x.u).solutionGroupPoint (rows (r * k) (B k (T.gal x.sheet))),
    fun k x => (W k x.u).solutionGroupPoint (rows (r * k) (B' k (T.gal x.sheet))),
    T.isMild_of_exponent Fact.out _ 2 ((log_bound_le (ℓ := ℓ) r c).mono fun k h => (hN k).exponent_le.trans h), le,
    ⟨1, 2, (linear_le _ _ r).mono fun k h => regular k _ h⟩, ⟨1, 2, (linear_le _ _ r).mono fun k h => regular' k _ h⟩,
    fun S x => ⟨isCrudeSubgroup S (fun k => W k (x k).u) fun _ => freeRows_rows _,
      isCrudeSubgroup S (fun k => W k (x k).u) fun _ => freeRows_rows _⟩, ?_⟩
  filter_upwards [T.generic_subset ℓ A meas cover] with s sub
  choose τ θ z one band near near' inS hz using fun k => h k _ (s.isBand k) (sub k)
  have : s.scale.Moderate fun k => ZMod (ℓ ^ (r * k)) := s.moderate (r * Real.log ℓ) (log_card_le r)
  have hΦ (k) (γ : Gal(Ω/ℚ)) (a b) : Φ k γ a b ∈ shown (r * k) (θ k) := by
    obtain ⟨γ, rfl⟩ := T.surjective_gal γ
    have := near k ((τ k)⁻¹ * γ) a b
    rw [mul_inv_cancel_left] at this
    exact mem_shown_of_isSmall (small k _ a b) this
  have hH (k a b) : H k a b ∈ shown (r * k) (θ k) := mem_shown_of_isSmall (small' k a b) (near' k a b)
  refine ⟨τ, fun k => shown (r * k) (θ k), hΦ, hH, fun k => root_mem_shown (hz k).1, one,
    fun k a ha => (hS k a ha).elim fun _ hc => (inS k a ha).elim fun _ hb => mem_shown hc hb,
    fun k a ha => modulus_mem_shown ha, fun δ u hu E => ?_⟩
  obtain ⟨𝔬, eq, inj⟩ := exists_ops s (r := r) band hu E
  refine ⟨𝔬, fun γ v => ?_, fun v => ?_, inj _ j z (fun _ => rfl) hz⟩
  · refine (mem_rows (k := fun k => r * k) band hu E (fun k => B k (T.gal (γ k)))
      (fun k a b => admissible_of_shown (hΦ ..) (near k (γ k) a b)) v).trans (forall_congr' fun a => Eq.congr_right ?_)
    exact Finset.sum_congr rfl fun b _ => (eq (fun k => ⟨_, hΦ k (T.gal (τ k * γ k)) a b⟩) _ (fun k => near k (γ k) a b) _).symm
  · refine (mem_rows (k := fun k => r * k) band hu E (fun k => B' k (T.gal (τ k)⁻¹))
      (fun k a b => admissible_of_shown (hH ..) (near' k a b)) v).trans (forall_congr' fun a => Eq.congr_right ?_)
    exact Finset.sum_congr rfl fun b _ => (eq (fun k => ⟨_, hH k a b⟩) _ (fun k => near' k a b) _).symm

end GlobalDeRham
