import Gln.Reciprocity.AllWeights.RigidGeometry.DiscCover.RootsOfUnityBounds

noncomputable section

open DeRhamLocal Polynomial

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

open CoverAux

theorem padicComplexGalois_algebraMap (g : PadicAbsoluteGaloisGroup₃ p) (a : PadicAlgCl p) : galoisPadicComplex g (algebraMap _ ℂ_[p] a) = algebraMap _ ℂ_[p] (g a) := by
  obtain ⟨k, b, hb⟩ := PadicAlgClosureIntegers.exists_scale a
  have h : galoisPadicComplex g (algebraMap _ ℂ_[p] (b : PadicAlgCl p)) = algebraMap _ ℂ_[p] (g (b : PadicAlgCl p)) :=
    galoisPadicComplex_toPadicComplex g b
  rw [hb] at h
  simp only [map_mul, map_pow, map_natCast] at h
  exact mul_left_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) h
theorem padicComplexGalois_one (c : ℂ_[p]) : galoisPadicComplex 1 c = c :=
  ext_C (continuous_padicComplexGalois 1) continuous_id (fun a => padicComplexGalois_algebraMap 1 a) c
theorem padicComplexGalois_mul (g h : PadicAbsoluteGaloisGroup₃ p) (c : ℂ_[p]) : galoisPadicComplex (g * h) c = galoisPadicComplex g (galoisPadicComplex h c) :=
  ext_C (g := fun c => galoisPadicComplex g (galoisPadicComplex h c)) (continuous_padicComplexGalois _) ((continuous_padicComplexGalois g).comp (continuous_padicComplexGalois h))
    (fun a => by rw [padicComplexGalois_algebraMap, padicComplexGalois_algebraMap, padicComplexGalois_algebraMap, AlgEquiv.mul_apply]) c

variable (p) in
def zeta (n : ℕ) : ℂ_[p] := toC p ((eps p).1 n)

variable (p) in
structure Cover (A G : Type) [NormedCommRing A] [NormedAlgebra ℂ_[p] A] [Group G] [MulSemiringAction G A] where
  gal : G →* PadicAbsoluteGaloisGroup₃ p
  T : ℕ → A
  smul_const : ∀ (h : G) (c : ℂ_[p]), h • algebraMap ℂ_[p] A c = algebraMap ℂ_[p] A (galoisPadicComplex (gal h) c)
  norm_smul : ∀ (h : G) (f : A), ‖h • f‖ = ‖f‖
  norm_pow : ∀ (f : A) (n : ℕ), ‖f ^ n‖ = ‖f‖ ^ n
  T_pow : ∀ n, T (n + 1) ^ p = T n
  norm_T : ∀ n, ‖T n‖ = 1
  smul_T : ∀ h : G, h • T 0 = T 0
  root : ∀ f : A, ∃ v, v ^ p = f
  complete : ∀ f : A, ∃ S : Subalgebra ℂ_[p] A, f ∈ S ∧ IsComplete (S : Set A)
  finite : ∀ f : A, {v | ∃ h : G, gal h = 1 ∧ h • f = v}.Finite
  norm_point : ∀ (x : A →ₐ[ℂ_[p]] ℂ_[p]) (f : A), ‖x f‖ ≤ ‖f‖
  point : ∀ y : ℕ → ℂ_[p], ‖y 0‖ ≤ 1 → (∀ n, y (n + 1) ^ p = y n) → ∃ x : A →ₐ[ℂ_[p]] ℂ_[p], ∀ n, x (T n) = y n
  conj : ∀ (g : PadicAbsoluteGaloisGroup₃ p) (x x' : A →ₐ[ℂ_[p]] ℂ_[p]), x' (T 0) = galoisPadicComplex g (x (T 0)) → ∃ h : G, gal h = g ∧ ∀ f, x' (h • f) = galoisPadicComplex g (x f)
  near : ∀ f : A, (∀ h : G, gal h = 1 → (∀ n, h • T n = T n) → h • f = f) → ∀ η > 0,
    ∃ (n : ℕ) (P : ℂ_[p][X]), (∀ i, ‖P.coeff i‖ ≤ ‖f‖) ∧ ‖f - aeval (T n) P‖ ≤ η
  principal : ∀ w : A, w ≠ 0 → (∀ h : G, gal h = 1 → (∀ n, h • T n = T n) → h • w ^ p = w ^ p) →
    (∀ (h : G) (x : A →ₐ[ℂ_[p]] ℂ_[p]), gal h = 1 → (∀ n, h • T n = T n) → (∀ f, x (h • f) = x f) → h • w = w) →
    ∃ r v : A, w = r * v ∧ (∀ h : G, gal h = 1 → (∀ n, h • T n = T n) → h • r = r) ∧ ‖v ^ p - 1‖ < 1

variable {A G : Type} [NormedCommRing A] [IsDomain A] [NormOneClass A] [IsUltrametricDist A] [NormedAlgebra ℂ_[p] A]
  [Group G] [MulSemiringAction G A] (𝒞 : Cover p A G)

omit [NormOneClass A] [IsUltrametricDist A]

namespace Cover

def Moves (h : G) (x x' : A →ₐ[ℂ_[p]] ℂ_[p]) : Prop := ∀ f, x' (h • f) = galoisPadicComplex (𝒞.gal h) (x f)

def H : Subgroup G where
  carrier := {h | 𝒞.gal h = 1 ∧ ∀ n, h • 𝒞.T n = 𝒞.T n}
  one_mem' := ⟨map_one _, fun _ => one_smul _ _⟩
  mul_mem' {a b} ha hb := ⟨by rw [map_mul, ha.1, hb.1, mul_one], fun n => by rw [mul_smul, hb.2, ha.2]⟩
  inv_mem' {a} ha := ⟨by rw [map_inv, ha.1, inv_one], fun n => inv_smul_eq_iff.2 (ha.2 n).symm⟩

structure IsLevel (N : Subgroup 𝒞.H) : Prop where
  normal : N.Normal
  finite : N.FiniteIndex
  pow : ∀ σ : 𝒞.H, ∃ k : ℕ, σ ^ p ^ k ∈ N
  smooth : ∃ Z : Finset A, ∀ σ : 𝒞.H, (∀ z ∈ Z, σ • z = z) → σ ∈ N
  inertia : ∀ (σ : 𝒞.H) (x : A →ₐ[ℂ_[p]] ℂ_[p]), 𝒞.Moves σ x x → σ ∈ N

structure IsSystem (Γ : Subgroup (PadicAbsoluteGaloisGroup₃ p)) (n : ℕ) {d : ℕ} (ρ : G → Matrix (Fin d) (Fin d) ℚ_[p]) : Prop where
  one : ρ 1 = 1
  mul : ∀ a b, 𝒞.gal a ∈ Γ → 𝒞.gal b ∈ Γ → ρ (a * b) = ρ a * ρ b
  inertia : ∀ h x, 𝒞.gal h = 1 → 𝒞.Moves h x x → ρ h = 1
  smooth : ∀ η > 0, ∃ Z : Finset A, ∀ h, 𝒞.gal h = 1 → (∀ z ∈ Z, h • z = z) → ∀ i j, ‖(ρ h - 1) i j‖ ≤ η
  level : ∀ h, 𝒞.gal h = 1 → ∀ i j, ‖(ρ h - 1) i j‖ ≤ 𝐪 ^ n

section

omit [IsDomain A]

theorem exists_moves (h : G) (x' : A →ₐ[ℂ_[p]] ℂ_[p]) : ∃ x, 𝒞.Moves h x x' := by
  refine ⟨⟨(galoisPadicComplex (𝒞.gal h)⁻¹).comp (x'.toRingHom.comp (MulSemiringAction.toRingHom G A h)), fun c => ?_⟩,
    fun f => ?_⟩
  · change galoisPadicComplex (𝒞.gal h)⁻¹ (x' (h • algebraMap ℂ_[p] A c)) = c
    rw [𝒞.smul_const, AlgHom.commutes, Algebra.algebraMap_self_apply, ← padicComplexGalois_mul, inv_mul_cancel, padicComplexGalois_one]
  · change _ = galoisPadicComplex _ (galoisPadicComplex (𝒞.gal h)⁻¹ (x' (h • f)))
    rw [← padicComplexGalois_mul, mul_inv_cancel, padicComplexGalois_one]
theorem Moves.mul {𝒞 : Cover p A G} {h h' : G} {x x' x''} (m : 𝒞.Moves h x' x'') (m' : 𝒞.Moves h' x x') : 𝒞.Moves (h * h') x x'' :=
  fun f => by rw [mul_smul, m, m', map_mul 𝒞.gal, padicComplexGalois_mul]
theorem Moves.inv {𝒞 : Cover p A G} {h : G} {x x'} (m : 𝒞.Moves h x x') : 𝒞.Moves h⁻¹ x' x := fun f => by
  have e := m (h⁻¹ • f)
  rw [smul_inv_smul] at e
  rw [e, ← padicComplexGalois_mul, map_inv, inv_mul_cancel, padicComplexGalois_one]
theorem CovAux.smul_csmul (h : G) (c : ℂ_[p]) (f : A) : h • c • f = galoisPadicComplex (𝒞.gal h) c • h • f := by
  rw [Algebra.smul_def, Algebra.smul_def, smul_mul', 𝒞.smul_const]
theorem smul_smul_of_one {h : G} (one : 𝒞.gal h = 1) (c : ℂ_[p]) (f : A) : h • c • f = c • h • f := by
  rw [CovAux.smul_csmul 𝒞, one, padicComplexGalois_one]

namespace CovAux

theorem T_pow_pow (n : ℕ) : 𝒞.T n ^ p ^ n = 𝒞.T 0 := by
  induction n with
  | zero => rw [pow_zero, pow_one]
  | succ n ih => rw [pow_succ', pow_mul, 𝒞.T_pow, ih]

theorem T_cancel {n : ℕ} {a b : ℂ_[p]} (e : a • 𝒞.T n = b • 𝒞.T n) : a = b := by
  refine smul_left_injective ℂ_[p] (fun h : 𝒞.T n = 0 => ?_) e
  simpa [h] using 𝒞.norm_T n

theorem moves_conj {σ : G} {x} (m : 𝒞.Moves σ x x) (h : G) : ∃ x', 𝒞.Moves (h * σ * h⁻¹) x' x' := by
  obtain ⟨x', m'⟩ := 𝒞.exists_moves h⁻¹ x
  have m'' := m'.inv
  rw [inv_inv] at m''
  exact ⟨x', (m''.mul m).mul m'⟩

theorem finite_orbit (f : A) : (MulAction.orbit 𝒞.H f).Finite :=
  (𝒞.finite f).subset fun _ ⟨σ, e⟩ => ⟨σ, σ.2.1, e⟩

theorem finiteIndex {N : Subgroup 𝒞.H} (h : ∃ Z : Finset A, ∀ σ : 𝒞.H, (∀ z ∈ Z, σ • z = z) → σ ∈ N) :
    N.FiniteIndex := by
  obtain ⟨Z, h⟩ := h
  have := Subgroup.finiteIndex_iInf' (s := Z) (fun z => MulAction.stabilizer 𝒞.H z) fun z _ => ⟨by
    rw [MulAction.index_stabilizer]
    exact Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self z) (finite_orbit 𝒞 z)⟩
  refine Subgroup.finiteIndex_of_le (H := ⨅ z ∈ Z, MulAction.stabilizer 𝒞.H z) fun σ hσ => h σ fun z hz => ?_
  exact Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hσ z) hz

end CovAux

end

open CovAux

theorem exists_kummer (h : G) : ∃ κ : ℤ_[p], ∀ n, h • 𝒞.T n = zeta p n ^ κ.appr n • 𝒞.T n := by
  have hp : p.Prime := Fact.out
  choose a ha using fun n => exists_eq_smul (pow_pos hp.pos n) (prim (p := p) n) (x := h • 𝒞.T n) (y := 𝒞.T n)
    (by rw [← smul_pow', T_pow_pow, 𝒞.smul_T])
  have comp (n : ℕ) : ((eps p).1 (n + 1) ^ a (n + 1)) ^ p = (eps p).1 n ^ a n := by
    refine toPadicComplex_injective (T_cancel 𝒞 (n := n) ?_)
    rw [map_pow, map_pow, map_pow, ← ha n, ← 𝒞.T_pow n, smul_pow', ha (n + 1), _root_.smul_pow]
  have zero : (eps p).1 0 ^ a 0 = 1 := by
    have h := (eps_prim (p := p) 0).pow_eq_one
    rw [pow_zero, pow_one] at h
    rw [h, one_pow]
  obtain ⟨κ, hκ⟩ := exists_exponent (p := p) ⟨fun n => (eps p).1 n ^ a n, comp⟩ zero
  refine ⟨κ, fun n => ?_⟩
  rw [ha n, zeta, ← map_pow, ← map_pow, ← hκ n]

def kummerCocycle₅ (h : G) : ℤ_[p] := (𝒞.exists_kummer h).choose
theorem smul_T_eq (h : G) (n : ℕ) : h • 𝒞.T n = zeta p n ^ (𝒞.kummerCocycle₅ h).appr n • 𝒞.T n := (𝒞.exists_kummer h).choose_spec n
theorem CovAux.smul_root_eq_rootOfUnityPow_smul (h : G) (n : ℕ) : h • 𝒞.T n = zp n (𝒞.kummerCocycle₅ h) • 𝒞.T n := 𝒞.smul_T_eq h n
theorem kummerCocycle_mul₇ (h h' : G) : 𝒞.kummerCocycle₅ (h * h') = 𝒞.kummerCocycle₅ h + chi p (𝒞.gal h) * 𝒞.kummerCocycle₅ h' := by
  refine eq_of_rootOfUnityPow_eq fun n => T_cancel 𝒞 (n := n) ?_
  rw [← smul_root_eq_rootOfUnityPow_smul, mul_smul, smul_root_eq_rootOfUnityPow_smul 𝒞 h', smul_csmul 𝒞, smul_root_eq_rootOfUnityPow_smul 𝒞 h, padicComplexGalois_rootOfUnityPow, rootOfUnityPow_add, smul_smul, mul_comm]
theorem mem_H {h : G} : h ∈ 𝒞.H ↔ 𝒞.gal h = 1 ∧ 𝒞.kummerCocycle₅ h = 0 := by
  refine and_congr_right fun _ => ⟨fun e => eq_of_rootOfUnityPow_eq fun n => T_cancel 𝒞 (n := n) ?_, fun e n => ?_⟩
  · rw [← smul_root_eq_rootOfUnityPow_smul, e, rootOfUnityPow_zero, one_smul]
  · rw [smul_root_eq_rootOfUnityPow_smul, e, rootOfUnityPow_zero, one_smul]
theorem exists_gal_eq_one_and_kummerCocycle_eq (c : ℤ_[p]) : ∃ σ : G, 𝒞.gal σ = 1 ∧ 𝒞.kummerCocycle₅ σ = c := by
  obtain ⟨x, hx⟩ := 𝒞.point (fun n => zp n c) (by rw [rootOfUnityPow_level_zero, norm_one]) fun n => zp_succ_pow_p n c
  obtain ⟨x', hx'⟩ := 𝒞.point (fun _ => 1) norm_one.le fun _ => one_pow _
  obtain ⟨σ, one, hσ⟩ := 𝒞.conj 1 x x' (by rw [hx, hx', rootOfUnityPow_level_zero, map_one])
  refine ⟨σ, one, eq_of_rootOfUnityPow_eq fun n => ?_⟩
  have e := hσ (𝒞.T n)
  rwa [smul_root_eq_rootOfUnityPow_smul, map_smul, hx, hx', padicComplexGalois_one, smul_eq_mul, mul_one] at e
theorem kummerCocycle_eq_zero {h : G} {x} (base : ∀ n, x (𝒞.T n) = 1) (m : 𝒞.Moves h x x) : 𝒞.kummerCocycle₅ h = 0 := by
  refine eq_of_rootOfUnityPow_eq fun n => ?_
  have e := m (𝒞.T n)
  rw [smul_root_eq_rootOfUnityPow_smul, map_smul, base, map_one, smul_eq_mul, mul_one] at e
  rw [e, rootOfUnityPow_zero]
instance : 𝒞.H.Normal := ⟨fun σ hσ h =>
  ⟨by rw [map_mul, map_mul, hσ.1, mul_one, ← map_mul, mul_inv_cancel, map_one], fun n => by
    rw [mul_smul, mul_smul, smul_root_eq_rootOfUnityPow_smul 𝒞 h⁻¹, 𝒞.smul_smul_of_one hσ.1, hσ.2, ← smul_root_eq_rootOfUnityPow_smul, smul_inv_smul]⟩⟩

section

omit [IsDomain A]

theorem isLevel_top : 𝒞.IsLevel ⊤ :=
  ⟨inferInstance, inferInstance, fun _ => ⟨0, trivial⟩, ⟨∅, fun _ _ => trivial⟩, fun _ _ _ => trivial⟩
theorem IsLevel.inf {𝒞 : Cover p A G} {N N' : Subgroup 𝒞.H} (h : 𝒞.IsLevel N) (h' : 𝒞.IsLevel N') : 𝒞.IsLevel (N ⊓ N') := by
  classical
  have := h.normal
  have := h'.normal
  have := h.finite
  have := h'.finite
  obtain ⟨Z, hZ⟩ := h.smooth
  obtain ⟨Z', hZ'⟩ := h'.smooth
  refine ⟨inferInstance, inferInstance, fun σ => ?_, ⟨Z ∪ Z', fun σ e =>
    ⟨hZ σ fun z hz => e z (Finset.mem_union_left _ hz), hZ' σ fun z hz => e z (Finset.mem_union_right _ hz)⟩⟩,
    fun σ x m => ⟨h.inertia σ x m, h'.inertia σ x m⟩⟩
  obtain ⟨k, hk⟩ := h.pow σ
  obtain ⟨l, hl⟩ := h'.pow (σ ^ p ^ k)
  refine ⟨k + l, ?_⟩
  rw [pow_add, pow_mul]
  exact ⟨N.pow_mem hk _, hl⟩
theorem IsLevel.mono {𝒞 : Cover p A G} {N N' : Subgroup 𝒞.H} (h : 𝒞.IsLevel N) (le : N ≤ N') (normal : N'.Normal) : 𝒞.IsLevel N' :=
  have := h.finite
  ⟨normal, Subgroup.finiteIndex_of_le le, fun σ => (h.pow σ).imp fun _ e => le e,
    h.smooth.imp fun _ e σ hσ => le (e σ hσ), fun σ x m => le (h.inertia σ x m)⟩

def S : Subalgebra ℂ_[p] A where
  carrier := {f | ∃ N, 𝒞.IsLevel N ∧ ∀ σ ∈ N, σ • f = f}
  add_mem' := fun ⟨N, hN, e⟩ ⟨N', hN', e'⟩ =>
    ⟨N ⊓ N', hN.inf hN', fun σ hσ => by rw [smul_add, e σ hσ.1, e' σ hσ.2]⟩
  mul_mem' := fun ⟨N, hN, e⟩ ⟨N', hN', e'⟩ =>
    ⟨N ⊓ N', hN.inf hN', fun σ hσ => by rw [smul_mul', e σ hσ.1, e' σ hσ.2]⟩
  algebraMap_mem' c := ⟨⊤, 𝒞.isLevel_top, fun σ _ => by
    rw [Subgroup.smul_def, 𝒞.smul_const, σ.2.1, padicComplexGalois_one]⟩

theorem T_mem_S (n : ℕ) : 𝒞.T n ∈ 𝒞.S := ⟨⊤, 𝒞.isLevel_top, fun σ _ => σ.2.2 n⟩
theorem exists_level_fixing (Z : Finset A) (mem : ∀ z ∈ Z, z ∈ 𝒞.S) : ∃ N, 𝒞.IsLevel N ∧ ∀ σ ∈ N, ∀ z ∈ Z, σ • z = z := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact ⟨⊤, 𝒞.isLevel_top, fun _ _ _ h => absurd h (Finset.notMem_empty _)⟩
  | insert a Z _ ih =>
    obtain ⟨N, hN, e⟩ := mem a (Finset.mem_insert_self a Z)
    obtain ⟨N', hN', e'⟩ := ih fun z hz => mem z (Finset.mem_insert_of_mem hz)
    refine ⟨N ⊓ N', hN.inf hN', fun σ hσ z hz => ?_⟩
    rcases Finset.mem_insert.1 hz with rfl | hz
    exacts [e σ hσ.1, e' σ hσ.2 z hz]
theorem IsSystem.exists_level {𝒞 : Cover p A G} {Γ n d} {ρ : G → Matrix (Fin d) (Fin d) ℚ_[p]} (h : 𝒞.IsSystem Γ (n + 1) ρ) {η : ℝ} (pos : 0 < η) :
    ∃ N, 𝒞.IsLevel N ∧ ∀ σ ∈ N, ∀ i j, ‖(ρ σ - 1) i j‖ ≤ η := by
  have q0 := ChiAux.q_pos (p := p)
  have q1 := ChiAux.q_lt_one (p := p)
  let τ : 𝒞.H →* Matrix (Fin d) (Fin d) ℚ_[p] :=
    { toFun σ := ρ σ
      map_one' := h.one
      map_mul' a b := h.mul a b (a.2.1 ▸ Γ.one_mem) (b.2.1 ▸ Γ.one_mem) }
  have bq (σ : 𝒞.H) : Bd 𝐪 (τ σ - 1) :=
    Bd.mono (h.level σ σ.2.1) (pow_le_of_le_one q0.le q1.le n.succ_ne_zero)
  have b1 (σ : 𝒞.H) : Bd 1 (τ σ) := ((bq σ).mono q1.le).of_sub_one
  have side {σ : 𝒞.H} (hσ : Bd η (τ σ - 1)) (a b : 𝒞.H) : Bd η (τ (a * σ * b) - τ (a * b)) := by
    have e := ((b1 a).mul hσ).mul (b1 b)
    rwa [one_mul, mul_one, mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul] at e
  let N : Subgroup 𝒞.H :=
    { carrier := {σ | Bd η (τ σ - 1)}
      one_mem' := by
        change Bd η _
        rw [map_one, sub_self]
        exact bd_zero pos.le
      mul_mem' {a b} ha hb := by
        have e := (side ha 1 b).add hb
        rwa [one_mul, one_mul, sub_add_sub_cancel] at e
      inv_mem' {a} ha := by
        have e := (side ha 1 a⁻¹).neg
        rwa [one_mul, one_mul, mul_inv_cancel, map_one, neg_sub] at e }
  have smooth : ∃ Z : Finset A, ∀ σ : 𝒞.H, (∀ z ∈ Z, σ • z = z) → σ ∈ N :=
    (h.smooth η pos).imp fun Z e σ hσ => e σ σ.2.1 hσ
  refine ⟨N, ⟨⟨fun σ hσ a => ?_⟩, finiteIndex 𝒞 smooth, fun σ => ?_, smooth, fun σ x m => ?_⟩, fun σ hσ => hσ⟩
  · have e := side hσ a a⁻¹
    rwa [mul_inv_cancel, map_one] at e
  · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one pos q1
    refine ⟨k, ?_⟩
    change Bd η (τ _ - 1)
    rw [map_pow]
    exact ((bq σ).pow_pow k).mono ((pow_le_pow_of_le_one q0.le q1.le k.le_succ).trans hk.le)
  · change Bd η (ρ σ - 1)
    rw [h.inertia σ x σ.2.1 m, sub_self]
    exact bd_zero pos.le
theorem IsSystem.dual {𝒞 : Cover p A G} {Γ n d} {ρ : G → Matrix (Fin d) (Fin d) ℚ_[p]} (h : 𝒞.IsSystem Γ n ρ) :
    𝒞.IsSystem Γ n fun g => (ρ g⁻¹).transpose := by
  have inv {g : G} (e : 𝒞.gal g = 1) : 𝒞.gal g⁻¹ = 1 := by rw [map_inv, e, inv_one]
  have tr (M : Matrix (Fin d) (Fin d) ℚ_[p]) (i j) : (M.transpose - 1) i j = (M - 1) j i := by
    rw [← Matrix.transpose_apply (M - 1), Matrix.transpose_sub, Matrix.transpose_one]
  refine ⟨by rw [inv_one, h.one, Matrix.transpose_one], fun a b ha hb => ?_, fun g x one m => ?_,
    fun η pos => (h.smooth η pos).imp fun Z e g one hg i j => ?_, fun g one i j => ?_⟩
  · rw [mul_inv_rev, h.mul _ _ (map_inv 𝒞.gal b ▸ Γ.inv_mem hb) (map_inv 𝒞.gal a ▸ Γ.inv_mem ha),
      Matrix.transpose_mul]
  · rw [h.inertia _ x (inv one) m.inv, Matrix.transpose_one]
  · rw [tr]
    exact e _ (inv one) (fun z hz => inv_smul_eq_iff.2 (hg z hz).symm) j i
  · rw [tr]
    exact h.level _ (inv one) j i
theorem IsSystem.mono {𝒞 : Cover p A G} {Γ m n d} {ρ : G → Matrix (Fin d) (Fin d) ℚ_[p]} (h : 𝒞.IsSystem Γ n ρ) (le : m ≤ n) :
    𝒞.IsSystem Γ m ρ :=
  ⟨h.one, h.mul, h.inertia, h.smooth, fun g one i j => (h.level g one i j).trans
    (pow_le_pow_of_le_one (ChiAux.q_pos (p := p)).le (ChiAux.q_lt_one (p := p)).le le)⟩

end

theorem smul_mem_S (h : G) {f : A} (mem : f ∈ 𝒞.S) : h • f ∈ 𝒞.S := by
  classical
  obtain ⟨N, hN, e⟩ := mem
  let c : 𝒞.H →* 𝒞.H := (MulAut.conjNormal h⁻¹ : MulAut 𝒞.H).toMonoidHom
  have hc (σ : 𝒞.H) (z : A) : c σ • z = z ↔ σ • h • z = h • z := by
    change (h⁻¹ * σ * h⁻¹⁻¹) • z = z ↔ (σ : G) • h • z = h • z
    rw [inv_inv, mul_smul, mul_smul, inv_smul_eq_iff]
  have smooth : ∃ Z : Finset A, ∀ σ : 𝒞.H, (∀ z ∈ Z, σ • z = z) → σ ∈ N.comap c := by
    obtain ⟨Z, hZ⟩ := hN.smooth
    exact ⟨Z.image (h • ·), fun σ hσ => hZ (c σ) fun z hz =>
      (hc σ z).2 (hσ _ (Finset.mem_image_of_mem _ hz))⟩
  refine ⟨N.comap c, ⟨hN.normal.comap c, finiteIndex 𝒞 smooth, fun σ => ?_, smooth, fun σ x m => ?_⟩,
    fun σ hσ => (hc σ f).1 (e _ hσ)⟩
  · obtain ⟨k, hk⟩ := hN.pow (c σ)
    exact ⟨k, by rwa [Subgroup.mem_comap, map_pow]⟩
  · obtain ⟨x', m'⟩ := moves_conj 𝒞 m h⁻¹
    exact hN.inertia (c σ) x' m'
theorem root_mem_S {v : A} (mem : v ^ p ∈ 𝒞.S) (near : ‖v ^ p - 1‖ < 1) : v ∈ 𝒞.S := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨N, hN, e⟩ := mem
  have := hN.normal
  have key {σ : 𝒞.H} (hσ : σ ∈ N) : ∃ c : ℂ_[p], c ^ p = 1 ∧ (σ : G) • v = c • v := by
    have pr := prim (p := p) 1
    rw [pow_one] at pr
    obtain ⟨i, hi⟩ := exists_eq_smul hp.pos pr (x := (σ : G) • v) (y := v) (by
      rw [← smul_pow']; exact e σ hσ)
    exact ⟨_, by rw [pow_right_comm, pr.pow_eq_one, one_pow], hi⟩
  have smooth : ∃ Z : Finset A, ∀ σ : 𝒞.H, (∀ z ∈ Z, σ • z = z) →
      σ ∈ N ⊓ (MulAction.stabilizer 𝒞.H v).normalCore := by
    obtain ⟨Z, hZ⟩ := hN.smooth
    refine ⟨Z ∪ (finite_orbit 𝒞 v).toFinset, fun σ hσ =>
      ⟨hZ σ fun z hz => hσ z (Finset.mem_union_left _ hz), fun b => ?_⟩⟩
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hσ _ (Finset.mem_union_right _
      ((Set.Finite.mem_toFinset _).2 (MulAction.mem_orbit v b⁻¹))), smul_inv_smul]
  refine ⟨_, ⟨inferInstance, finiteIndex 𝒞 smooth, fun σ => ?_, smooth,
    fun σ x m => ⟨hN.inertia σ x m, fun b => ?_⟩⟩, fun σ hσ => Subgroup.normalCore_le _ hσ.2⟩
  · obtain ⟨k, hk⟩ := hN.pow σ
    refine ⟨k + 1, ?_⟩
    rw [pow_succ, pow_mul]
    refine ⟨N.pow_mem hk _, fun b => ?_⟩
    rw [← conj_pow, MulAction.mem_stabilizer_iff]
    have hτ := hN.normal.conj_mem _ hk b
    generalize b * σ ^ p ^ k * b⁻¹ = τ at hτ
    obtain ⟨c, hc, ec⟩ := key hτ
    have it (m : ℕ) : (τ : G) ^ m • v = c ^ m • v := by
      induction m with
      | zero => rw [pow_zero, pow_zero, one_smul, one_smul]
      | succ m ih => rw [pow_succ', mul_smul, ih, 𝒞.smul_smul_of_one τ.2.1, ec, smul_smul, pow_succ]
    exact (it p).trans (by rw [hc, one_smul])
  · obtain ⟨x', m'⟩ : ∃ x', 𝒞.Moves (b * σ * b⁻¹ : 𝒞.H) x' x' := moves_conj 𝒞 m b
    generalize b * σ * b⁻¹ = τ at m'
    obtain ⟨c, -, ec⟩ := key (hN.inertia τ x' m')
    have ne : x' v ≠ 0 := fun h0 => by
      have lt := (𝒞.norm_point x' _).trans_lt near
      rw [map_sub, map_pow, h0, zero_pow hp.ne_zero, map_one, zero_sub, norm_neg, norm_one] at lt
      exact lt_irrefl _ lt
    have e1 := m' v
    rw [ec, map_smul, τ.2.1, padicComplexGalois_one, smul_eq_mul, mul_eq_right₀ ne] at e1
    exact ec.trans (by rw [e1, one_smul])

end Cover

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
