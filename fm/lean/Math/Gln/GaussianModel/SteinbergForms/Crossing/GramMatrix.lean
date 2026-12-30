import Mathlib.Order.Filter.Germ.Basic
import Gln.GaussianModel.SteinbergForms.Crossing.MatrixCoefficientSpaces
import Gln.GaussianModel.SteinbergForms.Crossing.Eigenform.FiniteTestFunction
import Gln.GaussianModel.SteinbergForms.Automorphic.Coefficient

noncomputable section
namespace SteinbergForms.Crossing
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Matrix Finset
open GaussianFoundations.Ideles (Place)

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra in
theorem exists_nhds_powers {ι : Type} [Fintype ι] [DecidableEq ι] : ∃ V ∈ 𝓝 (1 : Matrix ι ι ℂ), ∀ a, (∀ j : ℕ, a ^ j ∈ V) → a = 1 := by
  refine ⟨_, Metric.closedBall_mem_nhds (1 : Matrix ι ι ℂ) one_half_pos, fun a h => ?_⟩
  simp only [mem_closedBall_iff_norm] at h
  have k (j : ℕ) : (3 / 2) ^ j * ‖a - 1‖ ≤ ‖a ^ 2 ^ j - 1‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      have l := h (2 ^ j)
      rw [pow_succ, pow_succ, pow_mul]
      generalize a ^ 2 ^ j = b at ih l
      have := (norm_sub_le (b ^ 2 - 1) ((b - 1) * (b - 1))).trans (add_le_add le_rfl (norm_mul_le ..))
      rw [show b ^ 2 - 1 - (b - 1) * (b - 1) = (2 : ℂ) • (b - 1) by rw [two_smul]; noncomm_ring, norm_smul, Complex.norm_ofNat] at this
      nlinarith [norm_nonneg (b - 1)]
  by_contra ne
  obtain ⟨j, l⟩ := pow_unbounded_of_one_lt (1 / 2 / ‖a - 1‖) (show (1 : ℝ) < 3 / 2 by norm_num)
  exact ((k j).trans (h _)).not_gt ((div_lt_iff₀ (norm_sub_pos_iff.2 ne)).1 l)

theorem exists_invariants {P ι : Type} [Group P] [TopologicalSpace P] [Fintype ι] [DecidableEq ι] (H : Subgroup P) [n : H.Normal] {ρ : P →* Matrix ι ι ℂ} (c : Continuous ρ) :
    ∃ τ : P →* Matrix ι ι ℂ, Continuous τ ∧ (∀ s ∈ H, τ s = 1) ∧ ∀ v, (∀ s ∈ H, ρ s *ᵥ v = v) → ∀ s, τ s *ᵥ v = ρ s *ᵥ v := by
  let V : Submodule ℂ (ι → ℂ) := ⨅ s ∈ H, LinearMap.eqLocus (toLin' (ρ s)) .id
  obtain ⟨g, e⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  obtain ⟨π, mem, fix⟩ : ∃ π : Matrix ι ι ℂ, (∀ v, ∀ s ∈ H, ρ s *ᵥ π *ᵥ v = π *ᵥ v) ∧ ∀ v, (∀ s ∈ H, ρ s *ᵥ v = v) → π *ᵥ v = v :=
    ⟨LinearMap.toMatrix' (V.subtype ∘ₗ g), fun v => by simpa only [V, Submodule.mem_iInf, LinearMap.toMatrix'_mulVec] using! (g v).2,
      fun v h => by simpa using congr(($e ⟨v, by simpa [V] using h⟩).1)⟩
  have k (s) : π * (ρ s * π) = ρ s * π := ext_iff_mulVec.2 fun v => by
    simpa using fix (ρ s *ᵥ π *ᵥ v) fun t m => by simpa [← mul_assoc, ← map_mul] using congr(ρ s *ᵥ $(mem v _ (n.conj_mem' t m s)))
  have i : π * π = π := by simpa using k 1
  refine ⟨⟨⟨fun s => ρ s * π + (1 - π), by simp⟩, fun s t => by simp [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, k, i]⟩,
    (c.mul continuous_const).add continuous_const, fun s m => ?_, fun v h s => by simp [add_mulVec, sub_mulVec, ← mulVec_mulVec, fix v h]⟩
  simp [show ρ s * π = π from ext_iff_mulVec.2 fun v => by simpa using mem v s m]

theorem exists_coefficient {P W ι : Type} [Group P] [TopologicalSpace P] [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [Fintype ι] [DecidableEq ι]
    {q : P →* W} (cq : Continuous q) (o : IsOpenMap q) (fin : q.range.FiniteIndex) {ρ : P →* Matrix ι ι ℂ} (c : Continuous ρ) : ∃ V ∈ 𝓝 (1 : W),
    ∀ {I : Type} (𝓕 : Filter I) [𝓕.NeBot] (R : W → ℂ → Prop), (∀ g b, R g b → ∃ (v : I → _) (l : I → (ι → ℂ) →ₗ[ℂ] ℂ), ∀ s b, R (g * q s) b →
      (∀ s ∈ q.ker, ∀ᶠ i in 𝓕, ρ s *ᵥ v i = v i) ∧ ∀ᶠ i in 𝓕, l i (ρ s *ᵥ v i) = b) →
    ∃ φ, IsCoefficient φ ∧ (∀ U : Subgroup W, ↑U ⊆ V → ∀ g, ∀ u ∈ U, φ (g * u) = φ g) ∧ ∀ g b, R g b → φ g = b := by
  obtain ⟨σ, c, ker, same⟩ := exists_invariants q.ker c
  obtain ⟨τ, e⟩ : ∃ τ : q.range →* Matrix ι ι ℂ, ∀ s, τ (q.rangeRestrict s) = σ s :=
    ⟨(Units.coeHom _).comp (q.rangeRestrict.liftOfSurjective q.rangeRestrict_surjective ⟨σ.toHomUnits, fun s k => Units.ext (ker s congr(($k).1))⟩), by simp⟩
  have ct : Continuous τ := ((o.subtype_mk _).isQuotientMap (cq.subtype_mk _) q.rangeRestrict_surjective).continuous_iff.2 (c.congr fun s => (e s).symm)
  obtain ⟨S, b, mem⟩ := exists_block τ o.isOpen_range ct
  obtain ⟨V, nhd, small⟩ := exists_nhds_powers (ι := ι)
  refine ⟨_, o.isOpen_range.isOpenMap_subtype_val.image_mem_nhds (ct.tendsto' 1 1 τ.map_one nhd), fun {I} 𝓕 _ R h => ?_⟩
  let germ : (I → ℂ) →ₗ[ℂ] 𝓕.Germ ℂ := ⟨⟨Germ.ofFun, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨π, const⟩ := (germ ∘ₗ .pi fun _ => .id).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 fun _ _ => Germ.const_inj.1)
  have k (x : W ⧸ q.range) : ∃ (g : W) (l : Matrix ι ι ℂ →ₗ[ℂ] ℂ), ∀ (u : W) b, x = u → R u b → l (extended τ (g⁻¹ * u)) = b := by
    by_cases! some : ∃ (g : W) (b : _), x = g ∧ R g b
    · obtain ⟨g, b, rfl, r⟩ := some
      obtain ⟨v, l, h⟩ := h g b r
      refine ⟨g, π ∘ₗ germ ∘ₗ .pi fun i => l i ∘ₗ .applyₗ (v i) ∘ₗ toLin'.toLinearMap, fun u b k r => ?_⟩
      obtain ⟨s, k⟩ := QuotientGroup.eq.1 k
      obtain ⟨fix, h⟩ := h s b (by simpa [k] using r)
      obtain ⟨t, le⟩ := Finset.exists_inf_le fun s : q.ker => LinearMap.eqLocus (toLin' (ρ s)) .id
      replace fix : ∀ᶠ i in 𝓕, ∀ s ∈ q.ker, ρ s *ᵥ v i = v i :=
        (t.eventually_all.2 fun s _ => fix s s.2).mono fun i h s m => le ⟨s, m⟩ (Submodule.mem_finsetInf.2 h)
      refine (congrArg π (Germ.coe_eq.2 ((fix.and h).mono fun i h => .trans ?_ h.2))).trans congr($const b)
      rw [← k, ← same _ h.1, ← e]; simp only [extended, show q s ∈ q.range from ⟨s, rfl⟩]; rfl
    · exact ⟨1, 0, fun u b k r => (some u b k r).elim⟩
  choose g l k using k
  have step (u : W) (h : q.range) : l ↑(u * h) (extended τ ((g ↑(u * h))⁻¹ * (u * h))) = l u (extended τ ((g u)⁻¹ * u) * τ h) := by
    simpa [mul_assoc] using congrArg (l u) (extended_mul τ 1 h ((g u)⁻¹ * u))
  replace mem := mem (fun u => l u (extended τ ((g u)⁻¹ * u))) fun u => ⟨l u ∘ₗ .mulLeft ℂ (extended τ ((g u)⁻¹ * u)), step u⟩
  refine ⟨_, ⟨b.continuous mem, b.exists_sum mem⟩, fun U sub g u m => ?_, fun u b => k u u b rfl⟩
  obtain ⟨u : q.range, -, rfl⟩ := sub m
  refine (step g u).trans ?_
  rw [small (τ u) fun j => ?_, mul_one]
  obtain ⟨w : q.range, m, e⟩ := sub (pow_mem m j)
  rwa [← map_pow, ← show w = u ^ j from Subtype.ext e]

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} {N p : ℕ} [Fact p.Prime] {P : SplitPrime D p} {a : Place F → ℂ}
  {φ : (Full D)ˣ → ℂ} {h h' : (Full D)ˣ} {b : ℂ}

variable (C N) in
structure Classes where
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  dot : (ι → ℂ) →ₗ⋆[ℂ] (ι → ℂ) →ₗ[ℂ] ℂ
  ρ : levelPairs C N →* Matrix ι ι ℂ
  continuous : Continuous ρ
  dot_act (s v w) : dot (ρ s *ᵥ v) (ρ s *ᵥ w) = dot v w

attribute [instance] Classes.fintype Classes.decEq

def offset (P : SplitPrime D p) (j : ℕ) : (Full D)ˣ := (P.full.gl (step p) ^ j)⁻¹

def cross (p i j : ℕ) : ℕ := ∑ k ∈ range n, (p ^ i) ^ k * (p ^ j) ^ (m - k)

theorem cross_self (p j : ℕ) : cross p j j = n * (p ^ j) ^ m :=
  (sum_congr rfl fun k l => pow_mul_pow_sub _ (mem_range_succ_iff.1 l)).trans (by simp)

namespace Smoothing
variable (e : Smoothing N φ) (f : IsForm a φ)

include f

theorem gram_steady {k} (l : k ∈ steady N) : e.gram (h * k) (h * k) = e.gram h h := by
  rw [gram, gram, eq_comm, ← (LeafGroup.measurePreserving_conj (Full.toAddr k)⁻¹⁻¹).integral_comp (𝔾c.scaling 1 (fun _ => one_pos) (Full.toAddr k)⁻¹).aut.toHomeomorph.measurableEmbedding]
  refine congrArg _ (funext (Full.isOpenQuotientMap_toGc.surjective.forall.2 fun g => ?_))
  rw [inv_inv, e.keeps _ l, ← toGc_conj, f.corrAt_toGc, f.corrAt_toGc]
  simp [corr, ← mul_assoc, e.level _ l, e.level _ (inv_mem l)]

theorem gram_det (k : CM.det h = CM.det h') : e.gram h h = e.gram h' h' := by
  obtain ⟨δ, x, rfl⟩ := exists_of_det k
  simp only [gram, corrAt, mul_assoc, f.translateMeanProduct_unitOf_mul, f.translateMeanProduct_mul_left]

theorem gram_offset (t : HasTrace P b φ) (int : P.full.Integral) :
    cross p 1 0 * e.gram (offset P 1) 1 = (√p : ℝ) ^ m * b * e.gram (offset P 1) (offset P 1) := by
  simp only [gram, ← MeasureTheory.integral_const_mul, mul_left_comm _ (e.e _ : ℂ)]
  refine congrArg _ (funext fun u => mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z => ?_))
  obtain ⟨x, l, r, rfl⟩ := e.support (Complex.ofReal_ne_zero.1 z)
  rw [f.corrAt_toGc, f.corrAt_toGc]
  have k {x} (l : x - 1 ∈ Adelic.multiples D ∅ N) : P.full.mat x ∈ integralMat _ := fun i j => by
    simpa using (IsUltrametricDist.norm_add_le_max ..).trans (max_le ((int.norm_mat_le l i j).trans (IsUltrametricDist.norm_natCast_le_one ..)) ((integralMat _).one_mem i j))
  have i : P.full.glAt (x * NormOneGroup.real D ∅ r).1 ∈ integralGL _ := by
    rw [Subgroup.coe_mul, map_mul, show P.full.glAt (NormOneGroup.real D ∅ r).1 = 1 from Units.ext (((P.isAt_split _).mat_eq_iff.2 ((G.fin_real ..).trans (map_one _).symm)).trans (map_one _)), mul_one]
    exact ⟨k l.1.2, k l.2.2⟩
  generalize x * NormOneGroup.real D ∅ r = g at i
  have c : Commute (g.1 * P.full.gl (P.full.glAt g.1)⁻¹) (P.full.gl (step p)) := P.full.commute_gl (by simp)
  have := f.translateMeanProduct_mul_step t (h := offset P 1) (h' := offset P 1 * (g * P.full.gl (P.full.glAt g.1)⁻¹)) (by simp)
  rw [mul_assoc (offset P 1), c.eq, offset, pow_one, inv_mul_cancel_left] at this
  simpa only [corr, ← mul_assoc, t.unramified _ (inv_mem i), cross, offset, pow_one, pow_zero, one_pow, mul_one, one_mul] using this

end Smoothing

variable (C N) in
structure Cosets where
  set : Set C.pairs
  finite : set.Finite
  one_mem : 1 ∈ set
  unit {s} : s ∈ set → s.1.2 ∈ CM.units
  cover (t : C.pairs) : t.1.2 ∈ CM.units → ∃ s ∈ set, ∃ u : levelPairs C N, s.1.1 * u.1.1 = t.1.1

def Cosets.Sees (T : Cosets C N) (e : Smoothing N φ) : Prop := ∀ s ∈ T.set, e.gram s.1.2 s.1.2 = 0 → ∀ x : NormOneGroup D FullAdeleRing, φ (x * s.1.2) = 0

theorem nonempty_cosets (pos : N ≠ 0) : Nonempty (Cosets C N) := by
  have := finiteIndex_of_isOpen (H := (toWeil C N).range) (SteinbergRankThree.Artin.isOpen_group _) (isOpenMap_toWeil C pos).isOpen_range
  let q (s : C.pairs) : weil C ⧸ (toWeil C N).range := QuotientGroup.mk ⟨s.1.1, (SteinbergRankThree.Artin.mem_group _).2 ⟨_, s.2⟩⟩
  obtain ⟨T, l, b⟩ := Set.exists_subset_bijOn {s : C.pairs | s.1.2 ∈ CM.units} q
  refine ⟨insert 1 T, (Set.Finite.of_finite_image (Set.toFinite _) b.injOn).insert 1, .inl rfl, fun m => m.elim (· ▸ one_mem _) (l ·), fun t m => ?_⟩
  obtain ⟨s, m, e⟩ := b.surjOn ⟨t, m, rfl⟩
  exact ⟨s, .inr m, (QuotientGroup.eq.1 e).imp fun _ e => eq_inv_mul_iff_mul_eq.1 (congrArg Subtype.val e)⟩

structure Crosses (H : Classes C N) (e : Smoothing N φ) (T : Cosets C N) (Z : C.pairs → H.ι → ℂ) (P : SplitPrime D p) (z : C.Z) where
  artin : ∃ k ∈ steady N, (z⁻¹, offset P 1 * k) ∈ C.pairs
  far : Fin 2 → H.ι → ℂ
  κ : ℂ
  κ_ne : κ ≠ 0
  gram (i j) : H.dot (far i) (far j) = κ * (cross p i j * e.gram (offset P i) (offset P j))
  known : Set (levelPairs C N)
  one_mem : 1 ∈ known
  canonical (j : Fin 2) (s : C.pairs) (u : levelPairs C N) : u ∈ known → s ∈ T.set → s.1.1 * u.1.1 = (z ^ j.1)⁻¹ → ∃ t > (0 : ℝ), H.ρ u *ᵥ far j = (t : ℂ) • Z s

theorem gl_mem_units (P : SplitPrime D p) (k) : P.full.gl k ∈ CM.units := fun v l => by
  rw [val_unitNrd, ← Addr.reducedNorm_finiteComponent, (P.isAt_split _).fin_gl _ fun e => P.ell_notMem (e ▸ mem_primesOverEll.1 l)]; simp

variable {H : Classes C N} {e : Smoothing N φ} {T : Cosets C N} {Z : C.pairs → H.ι → ℂ} {z : C.Z}

theorem Crosses.trace_eq (c : Crosses H e T Z P z) (sees : T.Sees e) (f : IsForm a φ) (ne : φ 1 ≠ 0) (t : HasTrace P b φ) (int : P.full.Integral) {s : C.pairs} {u : levelPairs C N}
    (known : u ∈ c.known)
    (un : s ∈ T.set) (eq : s.1.1 * u.1.1 = z⁻¹) :
    √(‖e.gram s.1.2 s.1.2‖ * ‖H.dot (Z 1) (Z 1)‖ / (‖e.gram 1 1‖ * ‖H.dot (Z s) (Z s)‖)) * n * e.gram 1 1 / (H.dot (Z 1) (Z 1) * e.gram s.1.2 s.1.2) *
      H.dot (Z s) (H.ρ u *ᵥ Z 1) = b := by
  obtain ⟨k, l, mem⟩ := c.artin
  have det : CM.det (s.1.2 * u.1.2) = CM.det (offset P 1 * k) := (C.W.artin _).unique (z := z⁻¹) (eq ▸ mul_mem s.2 u.2.1) mem
  have same := ((e.gram_steady f u.2.2).symm.trans (e.gram_det f det)).trans (e.gram_steady f l)
  rw [same]
  by_cases zero : e.gram (offset P 1) (offset P 1) = 0
  · suffices b = 0 by simp [zero, this]
    obtain ⟨δ, y, eq⟩ := exists_of_det det
    refine f.trace_eq_zero t ne fun x => .trans ?_ (sees s un (same.trans zero) (G.conj (Alg.unitOf FullAdeleRing δ)⁻¹ x * y))
    rw [← e.level _ l, ← e.level (_ * s.1.2) u.2.2, ← f.left δ (_ * s.1.2 * _), mul_assoc, ← pow_one (P.full.gl _), ← offset, ← eq]
    simp only [Subgroup.coe_mul, G.val_conj, MonoidHom.coe_snd]; group
  have one : e.gram 1 1 ≠ 0 := fun z => ne (by simpa using sees 1 T.one_mem z 1)
  obtain ⟨x, px, ex⟩ := c.canonical 0 1 1 c.one_mem T.one_mem (by simp)
  obtain ⟨y, py, ey⟩ := c.canonical 1 s u known un (by simpa using eq)
  rw [map_one, one_mulVec] at ex
  have o : offset P 0 = 1 := by simp [offset]
  have g₀ := c.gram 0 0
  have g₁ := (H.dot_act u ..).trans (c.gram 1 1)
  have g := (H.dot_act u ..).trans (c.gram 1 0)
  simp only [Fin.val_zero, Fin.val_one, o, e.gram_offset f t int, cross_self, ex, ey, mulVec_smul, map_smulₛₗ, LinearMap.smul_apply, Complex.conj_ofReal,
    RingHom.id_apply, smul_eq_mul, pow_zero, pow_one, one_pow, mul_one, Nat.cast_mul, Nat.cast_pow] at g₀ g₁ g
  have κ := c.κ_ne
  have pp : (0 : ℝ) < p := Nat.cast_pos.2 (NeZero.pos p)
  have nn := n_ne_zero
  generalize n = r, H.dot (Z 1) (Z 1) = A, H.dot (Z s) (Z s) = B at nn g₀ g₁ g ⊢
  have nA : A ≠ 0 := by rintro rfl; simp [κ, nn, one] at g₀
  have nB : B ≠ 0 := by rintro rfl; simp [κ, nn, zero, NeZero.ne p] at g₁
  have n₀ := congrArg norm g₀
  have n₁ := congrArg norm g₁
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg px.le, Real.norm_of_nonneg py.le, Complex.norm_natCast] at n₀ n₁
  rw [show _ / (‖e.gram 1 1‖ * ‖B‖) = (y / (x * √p ^ m)) ^ 2 by
    rw [div_pow, mul_pow, pow_right_comm, Real.sq_sqrt pp.le, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination ‖e.gram (offset P 1) (offset P 1)‖ * p ^ m * n₀ - ‖e.gram 1 1‖ * n₁, Real.sqrt_sq (by positivity)]
  have : ((√p : ℝ) : ℂ) ≠ 0 := by simp [NeZero.ne p]
  have : (x : ℂ) ≠ 0 := mod_cast px.ne'
  push_cast; field_simp
  exact mul_left_cancel₀ this (by linear_combination r * e.gram 1 1 * g - (√p : ℝ) ^ m * b * e.gram (offset P 1) (offset P 1) * g₀)

theorem Crosses.fixed (c : Crosses H e T Z P z) (sees : T.Sees e) (ne : φ 1 ≠ 0) {u} (known : u ∈ c.known) (one : u.1.1 = 1) : H.ρ u *ᵥ Z 1 = Z 1 := by
  obtain ⟨x, px, ex⟩ := c.canonical 0 1 1 c.one_mem T.one_mem (by simp)
  obtain ⟨y, py, ey⟩ := c.canonical 0 1 u known T.one_mem (by simpa)
  rw [map_one, one_mulVec] at ex
  have nz : H.dot (c.far 0) (c.far 0) ≠ 0 := by simpa [c.gram, c.κ_ne, cross_self, offset, Nat.cast_add_one_ne_zero] using fun z => ne (by simpa using sees 1 T.one_mem z 1)
  have := H.dot_act u (c.far 0) (c.far 0)
  rw [ey] at this
  simp only [ex, map_smulₛₗ, LinearMap.smul_apply, Complex.conj_ofReal, RingHom.id_apply, smul_eq_mul, ← mul_assoc] at this nz
  obtain rfl : y = x := (mul_self_inj py.le px.le).1 (Complex.ofReal_injective (by simpa using mul_right_cancel₀ (right_ne_zero_of_mul nz) this))
  exact smul_right_injective _ (Complex.ofReal_ne_zero.2 py.ne') (by simpa only [ex, mulVec_smul] using ey)

variable (H e T) in
theorem exists_coefficient_of_crosses (pos : N ≠ 0) (sees : T.Sees e) (f : IsForm a φ) (ne : φ 1 ≠ 0) : ∃ V ∈ 𝓝 (1 : weil C),
    ∀ {I : Type} (𝓕 : Filter I) [𝓕.NeBot] (Z : I → _), ∃ ψ : weil C → ℂ, IsCoefficient ψ ∧
    (∀ U : Subgroup (weil C), ↑U ⊆ V → ∀ g, ∀ u ∈ U, ψ (u * g) = ψ g) ∧
    ∀ (z : weil C) (p) [Fact p.Prime] (P : SplitPrime D p) b, HasTrace P b φ → P.full.Integral → (∀ u, ∀ᶠ i in 𝓕, ∃ c : Crosses H e T (Z i) P z, u ∈ c.known) → ψ z = b := by
  have o := isOpenMap_toWeil C pos
  obtain ⟨V, nhd, key⟩ := exists_coefficient (q := toWeil C N) (continuous_subtype_val.fst.subtype_mk _) o
    (finiteIndex_of_isOpen (SteinbergRankThree.Artin.isOpen_group _) o.isOpen_range) H.continuous
  refine ⟨V, nhd, fun 𝓕 _ Z => ?_⟩
  obtain ⟨ψ, c, inv, val⟩ := key 𝓕 (fun z b => ∃ (p : ℕ) (_ : Fact p.Prime) (P : SplitPrime D p), HasTrace P b φ ∧ P.full.Integral ∧
      ∀ u, ∀ᶠ i in 𝓕, ∃ c : Crosses H e T (Z i) P z.1⁻¹, u ∈ c.known) <| by
    rintro z - ⟨p, _, P, -, -, c⟩
    obtain ⟨_, c, -⟩ := (c 1).exists
    obtain ⟨k, l, mem⟩ := c.artin
    obtain ⟨s, hs, w, eq⟩ := T.cover ⟨_, mem⟩ (mul_mem (inv_mem (pow_mem (gl_mem_units P _) _)) l.1)
    exact ⟨(Z · 1), fun i => (√(‖e.gram s.1.2 s.1.2‖ * ‖H.dot (Z i 1) (Z i 1)‖ / (‖e.gram 1 1‖ * ‖H.dot (Z i s) (Z i s)‖)) * n * e.gram 1 1 /
      (H.dot (Z i 1) (Z i 1) * e.gram s.1.2 s.1.2)) • H.dot (Z i s) ∘ₗ toLin' (H.ρ w), fun u b ⟨_, _, _, t, int, c⟩ => 
      ⟨fun u k => (c u).mono fun _ ⟨c, m⟩ => c.fixed sees ne m congr(($k).1), (c (w * u)).mono fun i ⟨c, m⟩ =>
      (congrArg (_ * H.dot (Z i s) ·) ((mulVec_mulVec ..).trans (congrArg (· *ᵥ Z i 1) (map_mul H.ρ w u).symm))).trans (c.trace_eq sees f ne t int m hs (by simp [← mul_assoc, eq]))⟩⟩
  exact ⟨_, c.inv, fun U l g u m => by simpa using inv U l g⁻¹ _ (inv_mem m), fun z p _ P b t int c => val _ _ ⟨p, _, P, t, int, by rwa [Subgroup.coe_inv, inv_inv]⟩⟩

end SteinbergForms.Crossing
