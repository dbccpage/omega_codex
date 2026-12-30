import Gln.GaussianModel.SteinbergForms.Definite.TestFunctions.Iwahori
import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.DegreeOnePrimes
import Gln.GaussianModel.RankTwo.BaseField.Existence.Takagi.Main

noncomputable section
namespace SteinbergForms.Definite.Tests
open GaussianFoundations.Ideles Filter Topology Crossing Function
open scoped Pointwise
variable [Datum] {p N : ℕ} [Fact p.Prime] (P : SplitPrime D p) {U : Subgroup (Full D)ˣ} {J : Subgroup (GL (Fin n) ℚ_[p])} {h : (Full D)ˣ}

def rest : (Full D)ˣ →* (Full D)ˣ := .mk' (fun h => (P.full.gl (P.full.glAt h))⁻¹ * h) fun a b => by
  rw [(P.full.commute_gl (h := _ * a) (m := P.full.glAt b) (by simp)).inv_right.left_comm]; simp [mul_assoc]

theorem rest_apply (h) : rest P h = (P.full.gl (P.full.glAt h))⁻¹ * h := rfl

theorem realMat_gl_mul (k h) : realMat (P.full.gl k * h).1 = realMat h.1 := by rw [Units.val_mul, map_mul, Legs.Hecke.realMat_gl (P.isAt_split _), one_mul]

theorem exists_central (c : ℚ_[p]ˣ) : P.full.gl (c • 1) ∈ (central : FullAdeleRingˣ →* (Full D)ˣ).range := by
  have e : algebraMap FullAdeleRing _ (1 + Scal.single ∅ P.place (P.equiv.symm (c - 1)) * P.full.idem) = (P.full.gl (c • 1)).1 := by
    rw [map_add, map_one, map_mul, ← Split.single_one, ← Algebra.smul_def, Split.smul_single, P.split_val, Scal.fin_single, RingEquiv.apply_symm_apply, sub_smul, one_smul]; rfl
  have u : IsUnit (reducedNorm₂ _) := isUnit_reducedNorm₂.2 (e ▸ Units.isUnit _)
  rw [Algebra.algebraMap_eq_smul_one, reducedNorm_smul₂] at u
  exact ⟨((isUnit_pow_iff n_ne_zero).1 (isUnit_of_mul_isUnit_left u)).unit, Units.ext e⟩

theorem glAt_central (z) : P.full.glAt (central z) = Units.map P.full.val.toMonoidHom z • 1 :=
  Units.ext ((P.full.mat_algebraMap _).trans (Algebra.algebraMap_eq_smul_one _))

theorem eventually_mem_level (pos : N ≠ 0) : ∀ᶠ h in 𝓝 (1 : (Full D)ˣ), realMat h.1 = 1 → h ∈ Adelic.level D ∅ N := by
  have near : ∀ᶠ h in 𝓝 (1 : (Full D)ˣ), h.1 - 1 ∈ Adelic.multiples D ∅ N :=
    ((Addr.isOpen_multiples pos).preimage (Units.continuous_val.sub continuous_const)).mem_nhds (by simp)
  filter_upwards [near, (continuous_inv.tendsto' 1 1 inv_one).eventually near] with h a b e
  have i := congrArg realMat h.mul_inv
  rw [map_mul, e, one_mul] at i
  exact ⟨⟨realMat_eq_zero.1 (by simp [e]), a⟩, realMat_eq_zero.1 (by simp [i]), b⟩

structure Mild (U : Subgroup (Full D)ˣ) : Prop where
  centre : central.range ≤ U
  near : ∀ᶠ h in 𝓝 (1 : (Full D)ˣ), realMat h.1 = 1 → h ∈ U
  bounded : ∃ C, IsCompact C ∧ ∀ h ∈ U, ∃ z, central z * h ∈ C ∧ realMat (central z * h).1 = 1
  splits : ∀ᶠ v in cofinite, ∀ (p) [Fact p.Prime] (P : SplitPrime D p), P.place = v → P.full.Integral → ∀ h ∈ U, P.full.gl (P.full.glAt h) ∈ U

theorem central_comm (z : FullAdeleRingˣ) (h : (Full D)ˣ) : Commute (central z) h := Units.ext (Algebra.commutes z.1 h.1)

theorem mild_level : Mild (central.range ⊔ Adelic.level D ∅ 1) := by
  have : (central : FullAdeleRingˣ →* (Full D)ˣ).range.Normal := ⟨by rintro _ ⟨z, rfl⟩ g; exact ⟨z, (central_comm z g).symm.mul_inv_cancel.symm⟩⟩
  refine ⟨le_sup_left, (eventually_mem_level one_ne_zero).mono fun _ m e => Subgroup.mem_sup_right (m e), ⟨_, isCompact_level (N := 1), fun h m => ?_⟩,
    .of_forall fun _ p _ P _ i h m => ?_⟩ <;> obtain ⟨_, ⟨z, rfl⟩, k, l, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 m
  · exact ⟨z⁻¹, by rw [map_inv, inv_mul_cancel_left]; exact ⟨l, by simpa [sub_eq_zero] using realMat_eq_zero.2 l.1.1⟩⟩
  · rw [map_mul, map_mul, glAt_central]; exact Subgroup.mul_mem_sup (exists_central ..) (i.gl_glAt_mem_level l)

variable (U J) in
def graft : Subgroup (Full D)ˣ := U.comap (rest P) ⊓ J.comap P.full.glAt

theorem mem_graft : h ∈ graft P U J ↔ rest P h ∈ U ∧ P.full.glAt h ∈ J := .rfl

theorem glAt_gl_ne {q} [Fact q.Prime] {Q : SplitPrime D q} (ne : Q.place ≠ P.place) (k) : Q.full.glAt (P.full.gl k) = 1 :=
  ((Q.isAt_split _).apart (P.isAt_split _) ne).glAt_gl k

def norms (U : Subgroup (Full D)ˣ) : Subgroup (GaussianFoundations.Ideles.Class F) := (U ⊓ CM.units).map CM.det

theorem det_mem_norms (m : rest P h ∈ U) (u : h ∈ CM.units) : CM.det h ∈ norms (graft P U (broad p)) := by
  obtain ⟨j, mem, e⟩ := broad_det (P.full.glAt h).det
  obtain ⟨k, rfl⟩ := mul_left_surjective (P.full.glAt h) j
  have one : unitReducedNorm (P.full.gl k) = 1 := by
    convert MonoidHom.mem_ker.1 (P.full.gl_mem_G ⟨k, congrArg Units.val (mul_eq_left.1 ((map_mul ..).symm.trans e))⟩); exact Units.ext rfl
  exact ⟨h * P.full.gl k, ⟨(mem_graft P).2 (by rw [map_mul, rest_apply _ (P.full.gl k)]; simpa using ⟨m, mem⟩), mul_mem u (gl_mem_units P k)⟩,
    by simp only [CM.det, MonoidHom.comp_apply, map_mul unitReducedNorm, one, mul_one]⟩

theorem primeClass_mem_norms : primeClass P.place ∈ norms (graft P U (broad p)) := by
  suffices ∀ u, ∃ k, Away.idele (unitReducedNorm (P.full.gl k)) = atFin P.place u from
    let ⟨k, (e : _ = primeIdele _)⟩ := this _
    primeClass.eq_1 P.place ▸ e ▸ det_mem_norms P (by simp [rest_apply]) (gl_mem_units P k)
  intro u
  obtain ⟨k, -, e⟩ := broad_det (Units.map P.equiv.toMonoidHom u)
  obtain ⟨y, l, -⟩ := Legs.Hecke.exists_idele_reducedNorm_norm_eq_det (P.isAt_split (Finset.notMem_empty _)) k
  refine ⟨k, l.trans (congrArg _ (Units.ext (P.equiv.injective (.trans ?_ congr(($e).1)))))⟩
  rw [← SteinbergRankThree.ev_atFin y, ← l, CM.val_fullIdele, ← Away.fin_apply (Finset.notMem_empty _), ← P.split_val, val_unitNrd, ← Split.det_mat, Split.mat_gl]; rfl

namespace Mild
variable (u : Mild U)
include u

protected theorem graft (a : narrow p ≤ J) (b : J ≤ broad p) : Mild (graft P U J) where
  centre := by
    rintro _ ⟨z, rfl⟩
    rw [mem_graft, rest_apply, glAt_central]
    exact ⟨u.centre (mul_mem (inv_mem (exists_central ..)) ⟨z, rfl⟩), a ⟨_, (congrArg IsIwahori (inv_smul_smul (G := ℚ_[p]ˣ) _ 1)).mpr iwahori_one⟩⟩
  near := by
    have c : Continuous (rest P) := (P.full.continuous_gl.comp P.full.continuous_glAt).inv.mul continuous_id
    filter_upwards [(c.tendsto' 1 1 (map_one _)).eventually u.near, (P.full.continuous_glAt.tendsto' 1 1 (map_one _)).eventually eventually_iwahori] with h m i e
    exact ⟨m (by rwa [rest_apply, ← map_inv, realMat_gl_mul]), a ⟨1, by simpa using i⟩⟩
  bounded := by
    obtain ⟨⟨C, c, x⟩, K, k, y⟩ := And.intro u.bounded (broad_bounded (p := p))
    refine ⟨_, (k.image P.full.continuous_gl).mul c, fun h m => ?_⟩
    obtain ⟨⟨z, i, r⟩, t, j⟩ := And.intro (x _ m.1) (y _ (b m.2))
    obtain ⟨w, e⟩ := exists_central P t
    have : central (w * z) * h = P.full.gl (t • P.full.glAt h) * (central z * rest P h) := by
      rw [show t • P.full.glAt h = t • 1 * P.full.glAt h from Units.ext (smul_one_mul t _).symm, map_mul, map_mul, e, mul_assoc, mul_assoc, ← (central_comm z (P.full.gl (P.full.glAt h))).left_comm, rest_apply, mul_inv_cancel_left]
    exact ⟨w * z, this ▸ ⟨Set.mul_mem_mul ⟨_, j, rfl⟩ i, (realMat_gl_mul ..).trans r⟩⟩
  splits := (u.splits.and (eventually_cofinite_ne P.place)).mono fun v ⟨s, ne⟩ q _ Q e i h m => by
    simpa [mem_graft, rest_apply, glAt_gl_ne P (e ▸ ne), glAt_gl_ne Q (e ▸ ne.symm)] using s q Q e i _ m.1

theorem level : ∃ N ≠ 0, steady N ≤ U ⊓ CM.units := (exists_level_subset u.near).imp fun _ => .imp_right fun sub _ ⟨m, z, _, l, e⟩ =>
  ⟨e ▸ U.mul_mem (u.centre ⟨z, rfl⟩) (sub l (by simpa [sub_eq_zero] using realMat_eq_zero.2 l.1.1)), m⟩

theorem isOpen_norms : IsOpen (norms U : Set (GaussianFoundations.Ideles.Class F)) := let ⟨_, pos, le⟩ := u.level
  Subgroup.isOpen_of_mem_nhds _ (mem_of_superset ((isOpenMap_det pos).range_mem_nhds 1) (Set.range_subset_iff.2 fun h => ⟨h, le h.2, rfl⟩))

theorem finiteIndex (pos : N ≠ 0) : ((steady N).subgroupOf (U ⊓ CM.units)).FiniteIndex := by
  obtain ⟨⟨C, c, all⟩, W, w, mul⟩ := And.intro u.bounded (exists_nhds_one_split (eventually_mem_level pos))
  obtain ⟨t, cover⟩ := compact_covered_by_mul_left_translates c ⟨1, mem_interior_iff_mem_nhds.2 (inter_mem w (inv_mem_nhds_one _ w))⟩
  choose z mem one using fun h : ↥(U ⊓ CM.units) => all h h.2.1
  choose x i near using fun h => Set.mem_iUnion₂.1 (cover (mem h))
  suffices ∀ a b, x a = x b → a⁻¹ * b ∈ (steady N).subgroupOf _ from Subgroup.finiteIndex_iff_finite_quotient.2 <|
    .of_injective (fun q => (⟨_, i q.out⟩ : t)) fun a b e => by simpa using QuotientGroup.eq.2 (this _ _ congr(($e).1))
  refine fun a b e => ⟨(a⁻¹ * b).2.2, (z b)⁻¹ * z a, _, mul _ (near a).2 _ (near b).1 ?_, ?_⟩ <;> rw [e, mul_inv_rev, mul_assoc _⁻¹, inv_mul_cancel_left]
  · rw [Units.val_mul, map_mul, one, ← one a, ← map_mul, Units.inv_mul, one, map_one]
  · rw [map_mul, mul_assoc, (central_comm (z a) _).left_comm, mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← (central_comm (z b) _).left_comm]; simp

theorem real (m : h ∈ U) : ∀ r, LeafGroup.conj (Full.toAddr h) (realFactor.incl r) = realFactor.incl r := ArchimedeanGroup.ofD_surjective.forall.2 fun r => by
  obtain ⟨z, -, one⟩ := u.bounded.choose_spec.2 h m
  have c : Commute (central z * h) (NormOneGroup.real D ∅ r).1 := Units.ext <| Addr.ext_real
    (by simp only [Units.val_mul _ (NormOneGroup.real D ∅ r).1, Units.val_mul (NormOneGroup.real D ∅ r).1, map_mul, one, one_mul, mul_one]) fun v l => by simp [-val_central]
  rw [incl_ofD, Full.toGc_toG, ← toGc_conj]
  exact congrArg _ (Subtype.ext (by simpa using ((central_comm z _).inv_left.mul_left c).mul_inv_cancel))

theorem exists_onto : ∃ V, Mild V ∧ norms V = ⊤ ∧ ∀ h ∈ V, P.full.glAt h ∈ U.map P.full.glAt := by
  generalize e : (norms U).index = k
  induction k using Nat.strong_induction_on generalizing U with | _ k ih => ?_
  by_cases! top : ∀ c, c ∈ norms U
  · exact ⟨U, u, (Subgroup.eq_top_iff' _).2 top, fun h m => ⟨h, m, rfl⟩⟩
  obtain ⟨c, out⟩ := top
  obtain ⟨r, large⟩ := ((eventually_cofinite.1 (u.splits.and (Fibres.eventually_splitPrime.and (eventually_cofinite_ne P.place)))).image pnorm).bddAbove
  obtain ⟨⟨v, prime⟩, lt, eq⟩ := Takagi.exists_prime u.isOpen_norms c r
  obtain ⟨splits, ex, ne⟩ := not_not.1 fun bad => lt.not_ge (large ⟨v, bad, rfl⟩)
  have := Fact.mk prime
  obtain ⟨Q, place, int⟩ := ex _ rfl
  have := Takagi.finiteIndex u.isOpen_norms
  have lt : norms U < norms (graft Q U (broad _)) := lt_of_le_not_ge
    (Subgroup.map_le_iff_le_comap.2 fun h m => det_mem_norms Q (mul_mem (inv_mem (splits _ Q place int h m.1)) m.1) m.2)
    fun le => out ((mul_mem_cancel_left (inv_mem (congrArg primeClass place ▸ le (primeClass_mem_norms Q)))).1 (QuotientGroup.eq.1 eq))
  refine (ih _ (e ▸ Subgroup.index_strictAnti lt) (u.graft Q narrow_le le_rfl) rfl).imp fun V => .imp_right <| .imp_right fun le h m => ?_
  obtain ⟨g, m, e⟩ := le h m
  exact ⟨_, m.1, by simpa [rest_apply, glAt_gl_ne Q (place.symm ▸ ne.symm)]⟩

end Mild

theorem exists_mild : ∃ U, Mild U ∧ norms U = ⊤ ∧ ∀ h ∈ U, P.full.glAt h ∈ narrow p :=
  ((mild_level.graft P le_rfl narrow_le).exists_onto P).imp fun _ => .imp_right <| .imp_right fun le h m => let ⟨_, m, e⟩ := le h m; e ▸ m.2

theorem exists_wide (pos : N ≠ 0) : ∃ U : Wide, U.P.full.Integral ∧ ‖(N : ℚ_[U.p])‖ = 1 := by
  obtain ⟨r, large⟩ := ((eventually_cofinite.1 Fibres.eventually_splitPrime).image pnorm).bddAbove
  obtain ⟨⟨v, prime⟩, lt, -⟩ := Takagi.exists_prime mild_level.isOpen_norms 1 (r ⊔ N)
  have := Fact.mk prime
  obtain ⟨P, -, int⟩ := (not_not.1 fun bad => (sup_lt_iff.1 lt).1.not_ge (large ⟨v, bad, rfl⟩)) _ rfl
  obtain ⟨U, u, top, le⟩ := exists_mild P
  exact ⟨⟨U ⊓ CM.units, inf_le_right, u.level, u.finiteIndex, fun _ => top.ge trivial, fun r m => u.real m.1 r, _, P, fun m => (le _ m.1).elim fun c i => ⟨c.1, i⟩⟩,
    int, Padic.norm_natCast_eq_one_iff.2 (Nat.coprime_of_lt_prime pos (sup_lt_iff.1 lt).2 prime)⟩

end SteinbergForms.Definite.Tests
