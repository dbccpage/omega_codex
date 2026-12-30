import Gln.Reciprocity.FontaineMazur.Local.TowerMembers
import Gln.Reciprocity.FontaineMazur.Local.Towers.JointCharacters
import Gln.Reciprocity.FontaineMazur.Local.Towers.Unitary
import Gln.Reciprocity.FontaineMazur.Local.Towers.JointMarks
import Gln.Reciprocity.FontaineMazur.Local.ScalarPlaces.ArchimedeanTower

noncomputable section

open MeasureTheory Filter Function FontaineMazurTheory.Monodromy FontaineMazurTheory.Character
open scoped Matrix

namespace FontaineMazurTheory.Local

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {ℓ : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ} {σ : PadicAlgCl ℓ →+* ℂ}
  {Λ Λ' : DepthSpace} {G : Ground Λ} {G' : Ground Λ'} {φ : DepthHom Λ Λ'} {V : Places Λ}

namespace Characters

variable {J : Type} [Group J] [CompactGroup J] {b : J →* Gal(Ω/ℚ)} {law : ℕ → Measure J} (M : Characters σ b bad law)

def total (x : J) : ℂ := ∑ m, ind ((M.H m).comap b) (M.g m) x

variable (cb : Continuous b)
include cb

theorem isOpen (m) : IsOpen ((M.H m).comap b : Set J) := (M.arithmetic m).isOpen.preimage cb

theorem exists_rep : ∃ (n : ℕ) (ρ : J →* Matrix (Fin n) (Fin n) ℝ), (∀ x, ρ x⁻¹ = (ρ x)ᵀ) ∧ Continuous ρ ∧
    ∀ x, (ρ x).trace = 2 * (M.total x).re := by
  refine Unitary.exists_orthogonal ?_ (continuous_finset_sum _ fun m _ => Unitary.continuous_ind (M.isOpen cb m) (M.continuous m))
  have fin m := Unitary.finiteIndex (M.isOpen cb m)
  convert Finset.sum_induction (s := .univ) _ (IsTrace ⊤) (fun _ _ => .add) isTrace_zero fun m _ => (M.isTrace m).induce
  exact funext fun x => (Finset.sum_apply ..).symm

theorem exists_unitary {n : ℕ} {ρ : J →* Matrix (Fin n) (Fin n) ℝ} (orth : ∀ x, ρ x⁻¹ = (ρ x)ᵀ)
    (trace : ∀ x, (ρ x).trace = 2 * (M.total x).re) (m) : ∃ (r : ℕ) (U : J → Matrix (Fin r) (Fin r) ℂ),
      Unitary.IsRep ((M.H m).comap b) (M.g m) U ∧ ∀ x y i k, ‖U x i k - U y i k‖ ≤ dist (SheetGroup.vector ρ x) (SheetGroup.vector ρ y) := by
  choose r U u using fun m => Unitary.exists_isRep (M.isOpen cb m) (M.isTrace m) (M.continuous m)
  refine ⟨_, _, u m, fun x y i k => ?_⟩
  rw [SheetGroup.dist_vector ρ orth]
  refine Real.le_sqrt_of_sq_le (((u m).dist_le x y i k).trans ?_)
  have le m := (u m).le_ind (M.isOpen cb m) (M.isTrace m) (y * x⁻¹)
  have := (le m).trans (Finset.single_le_sum (fun m _ => (sub_nonneg.2 ((u m).re_le _)).trans (le m)) (Finset.mem_univ m))
  rw [Finset.sum_sub_distrib, ← Complex.re_sum, ← Complex.re_sum] at this
  change _ ≤ (M.total _).re - (M.total _).re at this
  have one : n = 2 * (M.total 1).re := by simpa using trace 1
  linarith [trace (y * x⁻¹), (u m).re_le (y * x⁻¹)]

end Characters

@[reducible] def TowerGroup.ofCompactGroup (K : Type) [Group K] [c : CompactGroup K] : TowerGroup K := { c with }

attribute [local instance 10] TowerGroup.ofCompactGroup

variable (Ω σ G V) in
structure Pretower where
  K : Type
  [group : Group K]
  [compactGroup : CompactGroup K]
  data : TowerData K G V (Boxes.toClosure Ω)
  F : Frobenius V.primes K
  galois : ∀ (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] [Algebra E Ω],
    LiesOver F (AlgEquiv.restrictNormalHom E ∘ data.gal) (V.galoisIn Ω E).toPlaces
  joint : ∀ N, LiesOver F (data.joint N).π (data.joint N).V
  isFrobenius : ∀ p, p.Prime → ∀ᵐ x ∂F.law p, Primes.IsFrobenius p (data.gal x)
  chars : Characters σ data.gal data.bad F.law
  trace_rep : ∀ x, (data.rep x).trace = 2 * (chars.total x).re

namespace Pretower

attribute [instance] group compactGroup

variable (D : Pretower Ω σ G V) {ι : Type} {H : ι → Subgroup Gal(Ω/ℚ)} {w : ι → ℕ} {τ : ι → Gal(Ω/ℚ) → PadicAlgCl ℓ}

def map (h : Reaches G G' φ) : Pretower Ω σ G' (V.map φ) where
  K := D.K
  data := { D.data with
    curves := h.hasLevelCurves D.data.curves
    joint N := { D.data.joint N with V := (D.data.joint N).V.map φ, hasCurve := h.hasCurve (D.data.joint N).hasCurve } }
  F := pushFrobenius D.F φ
  galois E _ _ _ _ := by rw [Places.galoisIn, toPlaces_map_field]; exact (D.galois E).map φ
  joint N := (D.joint N).map φ
  isFrobenius := D.isFrobenius
  chars := D.chars
  trace_rep := D.trace_rep

variable (bad H w τ) in
def Holds : Prop := bad ⊆ D.data.bad ∧ ∀ i, ∃ m, D.chars.H m = H i ∧ D.chars.w m = w i ∧ D.chars.τ m = τ i

theorem exists_tower [G.SplitPlaces] (holds : D.Holds bad H w τ) : ∃ d : ℕ → Λ, ∀ L : Lifting V.primes, (∀ n, d n ∈ L.dom) →
    ∃ T : Tower D.K Ω G, (∃ s, ∃ hs : Measurable s, ∃ M, T.toSites = L.sites hs M) ∧ T.places = V ∧ T.emb = Boxes.toClosure Ω ∧
      bad ⊆ T.bad ∧ Nonempty (T.Members σ) ∧ ∀ i, ∃ r, ∃ U : _ → Matrix (Fin r) (Fin r) ℂ, T.Realises σ (H i) (w i) (τ i) U := by
  choose s gives each using fun L : Lifting V.primes => L.exists_gives D.F fun p hp =>
    (D.isFrobenius p hp).and (eventually_imp_distrib_left.2 (D.chars.eq p hp))
  have sheet L : D.data.IsSheet L (s L) :=
    ⟨(gives L).1, fun v hp => (each L v hp).1, fun E _ _ _ _ p hp good f =>
      (gives L).chart_eq ((Joint.continuous_restrict E).comp D.data.continuous_gal).measurable (D.galois E) ⟨hp, good⟩
        (continuous_of_discreteTopology.integrable_of_hasCompactSupport (.of_compactSpace f)),
      fun N _ good _ => (gives L).chart_eq (D.data.joint N).continuous.measurable (D.joint N) good⟩
  obtain ⟨d, measures⟩ := D.data.isCofinal.exists_measures (sheet (Lifting.exists_mem _ 0).choose).fits
  refine ⟨d, fun L mem => ?_⟩
  obtain ⟨M, hM⟩ := measures L mem
  choose r U u lip using D.chars.exists_unitary D.data.continuous_gal D.data.rep_inv D.trace_rep
  have real m : ((sheet L).tower hM).Realises σ (D.chars.H m) (D.chars.w m) (D.chars.τ m) (U m) :=
    ⟨(u m).map_mul, (u m).unitary, (u m).zero, σ.injective (by rw [← D.chars.one, (u m).one, map_natCast]),
      ⟨1, fun x y i k => (lip m x y i k).trans (one_mul _).ge⟩, fun v hp good κ i => ((u m).trace _).trans ((each L v hp).2 good m κ i)⟩
  refine ⟨(sheet L).tower hM, ⟨_, _, _, rfl⟩, rfl, rfl, holds.1, ⟨⟨D.chars.ι, _, _, _, r, U, D.chars.arithmetic, real, fun k => ?_⟩⟩, fun i => ?_⟩
  · simp only [(u _).trace]; exact D.trace_rep k
  · obtain ⟨m, a, b, c⟩ := holds.2 i
    rw [← a, ← b, ← c]; exact ⟨_, _, real m⟩

variable [IsAlgClosed Ω] [Finite ι]

theorem exists_holds [Registers G] [G.SplitPlaces] (curves : G.HasGaloisCurves Ω V) (levels : HasLevelCurves G V (Boxes.toClosure Ω))
    (ell : ℓ ∈ bad) (h : ∀ i, IsArithmetic bad (H i) (w i) (τ i)) (σ) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ'), Reaches G G' φ ∧ ∃ D : Pretower Ω σ G' (V.map φ), D.Holds bad H w τ := by
  have irr : IsIrreducibleTrace ⊤ (1 : Gal(Ω/ℚ) → PadicAlgCl ℓ) := isIrreducibleTrace_of_irreducible one_pos 1
    (fun W _ => (is_simple_module_of_finrank_eq_one (K := PadicAlgCl ℓ) (by simp)).eq_bot_or_eq_top W) (by simp) (by simp)
  obtain ⟨bad', Q, _, _, q, W, list, sub, hl, chars⟩ := Characters.exists_list σ (ι := Option ι) (H := (Option.elim · ⊤ H))
    (w := (Option.elim · 0 w)) (τ := (Option.elim · 1 τ)) (Option.rec (isArithmetic_trivial ell) h) (i₀ := none) irr
  obtain ⟨_, ψ, G₁, K, _, _, F, π, f, reach, R, usually⟩ := hl.exists_reaches_readsList σ curves
  obtain ⟨J, _, _, a, b, F', j⟩ := Joint.exists_isJoint R usually
  obtain ⟨M, holds, through, faithful⟩ := chars R j
  have cb := j.continuous_right
  obtain ⟨n, ρ, orth, cont, trace⟩ := M.exists_rep cb
  have zero x : dist (SheetGroup.vector ρ 1) (SheetGroup.vector ρ x) = 0 ↔ ρ x = 1 := by
    rw [dist_comm]; simp [SheetGroup.vector, funext_iff, ← Matrix.ext_iff]
  have ker x (e : a x = 1) : ρ x = 1 := by
    have : M.total x = M.total 1 := Finset.sum_congr rfl fun m _ => finsum_congr fun c => (through _ (by simp [e]) m).trans (by simp)
    rw [← zero, SheetGroup.dist_vector ρ orth, inv_one, mul_one, trace, this, ← trace]
    simp [two_mul]
  choose L _ _ r cr onto iff using fun N : Level Ω => Unitary.exists_joint ρ orth cont (N.res.comp b) (N.continuous_res.comp cb)
  choose law Y eq lies marks using fun N : Level Ω =>
    R.cover.joint_hasMarks (bad := bad' ∪ Primes.ramified N.Fixed) (W := ((V.map ψ).galoisIn Ω N.Fixed).toPlaces) R.base
      ((reach.hasGaloisCurves curves).marks _) (j.generates hl R.cover.toGenerates) Finset.subset_union_right
      (fun p hp good => R.separates_all hl hp (Finset.notMem_union.1 good).1) a (N.res.comp b) (r N) j.continuous_left
      (N.continuous_res.comp cb) (cr N) j.onto_left (onto N) (fun x e k => (iff N x).2 ⟨k, ker x e⟩)
      (fun p hp good => j.left p hp (Finset.notMem_union.1 good).1)
      fun p hp good C => (j.right N.Fixed p ⟨hp, (Finset.notMem_union.1 good).2⟩ C (isOpen_discrete C).measurableSet).symm
  obtain ⟨_, G₂, φ, later, ex⟩ := exists_ground_forall_hasCurve R.base marks
  choose Q curve using ex
  refine ⟨_, G₂, _, reach.later later, show ∃ D : Pretower Ω σ G₂ ((V.map ψ).map φ), D.Holds bad H w τ from ⟨{
    K := J
    data := {
      curves := (reach.hasLevelCurves levels).hasLevelCurves_of_iteratedLimit later
      gal := b, continuous_gal := cb, surjective_gal := j.onto_right
      rank := n, rep := ρ, rep_inv := orth, continuous_rep := cont, bad := bad'
      faithful := fun {x} e k => faithful x e fun m κ => ?_
      joint N := ⟨L N, law N, r N, cr N, onto N, _, _, curve N⟩
      joint_bad N := (eq N).subset
      joint_ker N x := (iff N x).trans (and_congr_left' N.res_eq_one) }
    F := pushFrobenius F' φ
    galois E _ _ _ _ := by rw [Places.galoisIn, toPlaces_map_field]; exact (j.right E).map φ
    joint N := LiesOver.map (fun p good => (lies N p (eq N ▸ good.2)).2) φ
    isFrobenius _ := j.ae_isFrobenius
    chars := M
    trace_rep := trace }, sub, fun i => holds (some i)⟩⟩
  obtain ⟨_, U, u, lip⟩ := M.exists_unitary cb orth trace m
  have e := (zero (κ⁻¹ * x * κ)).2 (ρ.normal_ker.conj_mem' x k κ)
  rw [← u.trace, ← u.trace]
  exact congrArg _ (Matrix.ext fun i k => (eq_of_norm_sub_le_zero ((lip _ _ i k).trans e.le)).symm)

end Pretower

variable [IsAlgClosed Ω] {ι : Type} [Finite ι] {H : ι → Subgroup Gal(Ω/ℚ)} {w : ι → ℕ} {τ : ι → Gal(Ω/ℚ) → PadicAlgCl ℓ}

theorem exists_towers (ell : ℓ ∈ bad) (h : ∀ i, IsArithmetic bad (H i) (w i) (τ i)) (s : Finset (PadicAlgCl ℓ →+* ℂ)) :
    ∃ (Λ : DepthSpace) (G : Ground Λ) (_ : Registers G) (_ : G.SplitPlaces) (V : Places Λ) (X : Window.Models) (L : Lifting V.primes),
      Window.HasWindows G V X ∧ ∀ σ ∈ s, ∃ (K : Type) (_ : Group K) (_ : TowerGroup K) (T : Tower K Ω G), T.CarriesInfinity ∧
        (∃ s, ∃ hs : Measurable s, ∃ M, T.toSites = L.sites hs M) ∧ T.places = V ∧ T.emb = Boxes.toClosure Ω ∧ bad ⊆ T.bad ∧
        Nonempty (T.Members σ) ∧ ∀ i, ∃ r, ∃ U : K → Matrix (Fin r) (Fin r) ℂ, T.Realises σ (H i) (w i) (τ i) U := by
  classical
  obtain ⟨_, G, V, X, ⟨_, windows⟩, -, levels, pre⟩ : ∃ (Λ : DepthSpace) (G : Ground Λ) (V : Places Λ) (X : Window.Models),
      (∃ _ : Registers G, Window.HasWindows G V X) ∧ G.HasGaloisCurves Ω V ∧ HasLevelCurves G V (Boxes.toClosure Ω) ∧
      ∀ σ ∈ s, ∃ D : Pretower Ω σ G V, D.Holds bad H w τ := by
    induction s using Finset.induction with
    | empty =>
      obtain ⟨_, _, V, _, X, receives, windows⟩ := Window.exists_hasWindows
      obtain ⟨_, _, φ, l, curves⟩ := receives.exists_backports_hasGaloisCurves Ω
      obtain ⟨_, G, ψ, l', ex⟩ := exists_ground_forall_hasCurve (W := fun N : Level Ω => ((V.map φ).galoisIn Ω N.Fixed).toPlaces) curves.base
        fun N => hasMarks_of_univ (curves.marks _) _
      exact ⟨_, G, (V.map φ).map ψ, X, windows.hasWindows_of_iteratedLimit (l.trans l'), curves.hasGaloisCurves_of_isIteratedLimit l', fun N => by rw [toPlaces_map_field]; exact ex N, by simp⟩
    | insert σ s _ ih =>
      obtain ⟨_, G, V, X, ⟨_, windows⟩, curves, levels, pre⟩ := ih
      obtain ⟨_, G₁, _, e, _, -⟩ := G.exists_extension_splitPlaces
      obtain ⟨_, -⟩ := e.exists_keepsRegisters
      obtain ⟨_, G₂, _, reach, new⟩ := Pretower.exists_holds ((Reaches.of_extension e).hasGaloisCurves curves) (levels.extension e) ell h σ
      replace reach := (Reaches.of_extension e).trans reach
      exact ⟨_, G₂, _, X, reach.hasWindows windows, reach.hasGaloisCurves curves, reach.hasLevelCurves levels,
        (Finset.forall_mem_insert ..).2 ⟨new, fun σ m => (pre σ m).elim fun D k => ⟨D.map reach, k⟩⟩⟩
  obtain ⟨_, G', φ, e, split, infinity⟩ := levels.exists_extension_carriesInfinity
  obtain ⟨R, windows⟩ := (Reaches.of_extension e).hasWindows windows
  choose D holds using fun σ : s => pre σ σ.2
  choose d towers using fun σ => ((D σ).map (.of_extension e)).exists_tower (holds σ)
  obtain ⟨d', sub⟩ := Set.countable_iff_exists_subset_range.1 (Set.countable_range (uncurry d))
  obtain ⟨L, mem⟩ := Lifting.exists_mem (V.map φ).primes d'
  refine ⟨_, G', R, split, _, X, L, windows, fun σ m => ?_⟩
  obtain ⟨T, rest⟩ := towers ⟨σ, m⟩ L fun n => (Set.range_subset_iff (s := L.dom)).2 mem (sub ⟨(_, n), rfl⟩)
  exact ⟨_, _, _, T, infinity T rest.2.1, rest⟩

theorem exists_listTower (ell : ℓ ∈ bad) (h : ∀ i, IsArithmetic bad (H i) (w i) (τ i)) (σ : PadicAlgCl ℓ →+* ℂ) :
    ∃ (Λ : DepthSpace) (G : Ground Λ) (_ : Registers G) (_ : G.SplitPlaces) (K : Type) (_ : Group K) (_ : TowerGroup K) (T : Tower K Ω G)
      (X : Window.Models), Window.HasWindows G T.places X ∧ T.CarriesInfinity ∧ bad ⊆ T.bad ∧ Nonempty (T.Members σ) ∧
        ∀ i, ∃ r, ∃ U : K → Matrix (Fin r) (Fin r) ℂ, T.Realises σ (H i) (w i) (τ i) U := by
  obtain ⟨Λ, G, R, split, V, X, L, windows, towers⟩ := exists_towers ell h {σ}
  obtain ⟨K, _, _, T, infinity, -, rfl, -, rest⟩ := towers σ (Finset.mem_singleton_self σ)
  exact ⟨Λ, G, R, split, K, _, _, T, X, windows, infinity, rest⟩

end FontaineMazurTheory.Local
