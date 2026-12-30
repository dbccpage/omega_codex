import Gln.GaussianModel.Ramanujan.FormalSchemes.ProjectiveModel.Affine
import Gln.GaussianModel.Ramanujan.FormalSchemes.ProjectiveModel.Immersion
import Gln.GaussianModel.Ramanujan.FormalSchemes.ProjectiveModel.SectionRing
import Gln.GaussianModel.Ramanujan.FormalSchemes.ProjectiveModel.Sections
import Gln.GaussianModel.Ramanujan.FormalSchemes.ProjectiveModel.Topology
import Gln.GaussianModel.Ramanujan.Variety.Smooth.SmoothAlong
import Gln.GaussianModel.Ramanujan.Variety.Smooth.FrobeniusPowerBases

namespace RamanujanBound.Formal.Space
open TopologicalSpace Filter Variety
variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k] {𝔛 : Space k p} {x : 𝔛.Z}

namespace Premodel
variable (M : 𝔛.Premodel) {s : M.X.Form} {g : M.X.G} {a : M.X.A}

theorem eq_zero_of_taylor (h : a ∈ M.X.deg g) (e : M.taylor x a = 0) : a = 0 :=
  M.ring_injective ((𝔛.eq_zero_of_taylor x (M.ring_mem h) e).trans (map_zero _).symm)

theorem isDomain : IsDomain M.X.A := by
  let x : 𝔛.Z := Classical.arbitrary _
  have := (M.taylor x).domain_nontrivial
  have : (⊥ : Ideal M.X.A).IsPrime := isPrime_of_forms bot_ne_top fun s t (e : _ = 0) =>
    Or.imp (M.eq_zero_of_taylor (x := x) s.mem) (M.eq_zero_of_taylor (x := x) t.mem) (by rw [← mul_eq_zero, ← map_mul, e, map_zero])
  exact .of_bot_isPrime _

theorem expand_injective (h : s.val ∉ (M.pt x).ideal) : Function.Injective (M.expand h) := (injective_iff_map_eq_zero _).2 fun z e => by
  obtain ⟨n, a, ha, rfl⟩ := s.exists_frac z
  rw [M.eq_zero_of_taylor ha ((M.associated_frac h ha).eq_zero_iff.1 e), map_zero]

structure IsPower (s : M.X.Form) (F : 𝔛.Frame) (j : ℕ) : Prop extends M.IsComplete s.deg where
  large : 2 * F.m + 2 ≤ j
  weight : M.weight s.deg = j * F.e
  ring : M.ring s.val = F.s ^ j

namespace IsPower
variable {M} {F : 𝔛.Frame} {j : ℕ} (P : M.IsPower s F j) (h : s.val ∉ (M.pt x).ideal)
include P

theorem pos : 0 < M.weight s.deg := P.weight ▸ mod_cast Nat.mul_pos (Nat.zero_lt_of_lt P.large) F.pos

theorem notMem_iff : s.val ∉ (M.pt x).ideal ↔ 𝔛.ev (Opens.mem_top x) F.s ≠ 0 := by
  rw [M.mem_pt, P.ring, map_pow, pow_eq_zero_iff (Nat.ne_zero_of_lt P.large)]

theorem isChart : s.IsChart := by
  obtain ⟨a, m, e⟩ := P.onto (M.ring_mem s.mem)
  refine ⟨M.ring_injective e ▸ m, fun g => ?_⟩
  obtain ⟨n, rfl⟩ := P.generates g
  refine ⟨(-n).toNat, s.val ^ n.toNat, ?_, _, dvd_rfl⟩
  rw [← natCast_zsmul, ← add_smul, show n + (-n).toNat = n.toNat by omega, natCast_zsmul]
  exact M.X.pow_mem s.mem _

theorem range_expand : (M.expand h).range = F.affine x := by
  refine le_antisymm ?_ (F.affine_le (P.notMem_iff.1 h) ((F.part_mono x P.large).trans fun φ m => ?_))
  · rintro _ ⟨z, rfl⟩
    obtain ⟨n, a, ha, rfl⟩ := s.exists_frac z
    exact ⟨n * j, M.ring a, by simpa [P.weight, mul_assoc] using M.ring_mem ha, by simpa [P.ring, pow_mul'] using (M.expand_frac h ha).symm⟩
  · obtain ⟨f, hf, e⟩ := (F.mem_part x).1 m
    rw [← P.weight] at hf
    obtain ⟨a, -, rfl⟩ := P.onto hf
    refine ⟨s.frac 1 a, (M.isUnit_taylor h).mul_left_cancel ?_⟩
    simpa only [pow_one, AlgHom.comp_apply, e, P.ring, map_pow] using! M.expand_frac (n := 1) (a := a) h (by simpa using P.mem hf)

include h

theorem exists_isPBasis : ∃ y : Fin 𝔛.d → s.Chart, IsPBasis p y :=
  let ⟨_, b⟩ := F.exists_isPBasis (P.notMem_iff.1 h)
  ⟨_, b.map ((AlgEquiv.ofInjective _ (M.expand_injective h)).trans (Subalgebra.equivOfEq _ _ (P.range_expand h))).symm.toRingEquiv⟩

theorem isTaylor : IsTaylor (M.expand h) := (P.exists_isPBasis h).choose_spec.isTaylor fun φ N => by
  obtain ⟨ψ, m, e⟩ := F.dense (P.notMem_iff.1 h) φ N
  obtain ⟨z, rfl⟩ := (P.range_expand h).ge m
  exact ⟨z, Ideal.pow_le_pow_right N.le_succ e⟩

theorem eventually_form {f : 𝔛.O ⊤} (hf : f ∈ 𝔛.deg ⊤ (M.weight g)) : ∀ᶠ m : ℕ in atTop, ∃ a ∈ M.X.deg (m • s.deg + g), M.ring a = M.ring s.val ^ m * f := by
  have mem (m : ℕ) := SetLike.mul_mem_graded (SetLike.pow_mem_graded m (M.ring_mem s.mem)) hf
  suffices ∃ m a, M.ring a = M.ring s.val ^ m * f by
    obtain ⟨m, a, e⟩ := this
    refine (eventually_ge_atTop m).mono fun n l => ?_
    have e : M.ring (s.val ^ (n - m) * a) = M.ring s.val ^ n * f := by rw [map_mul, map_pow, e, ← mul_assoc, pow_sub_mul_pow _ l]
    exact ⟨_, P.mem (by rw [e, map_add, map_nsmul]; exact mem n), e⟩
  obtain ⟨n, rfl⟩ := P.generates g
  obtain ⟨u, v, rfl⟩ : ∃ u v : ℕ, n = u - v := ⟨n.toNat, (-n).toNat, by omega⟩
  obtain ⟨φ, e⟩ := ((M.isUnit_taylor h).pow u).dvd (a := 𝔛.taylor x (M.ring s.val ^ v * f))
  obtain ⟨z, rfl⟩ := (P.range_expand h).ge (x := φ)
    ⟨u * j, M.ring s.val ^ v * f, by convert mem v using 2; simp [P.weight]; ring, e.trans (by simp [P.ring, pow_mul'])⟩
  obtain ⟨l, a, ha, rfl⟩ := s.exists_frac z
  refine ⟨l + v, s.val ^ u * a, sub_eq_zero.1 (𝔛.eq_zero_of_taylor x (sub_mem ?_ (mem _)) ?_)⟩
  · convert M.ring_mem (M.X.mul_mem (M.X.pow_mem s.mem u) ha rfl) using 2
    simp; ring
  · have := M.expand_frac h ha
    simp only [map_mul, map_pow, map_sub, AlgHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at e this ⊢
    linear_combination -𝔛.taylor x (M.ring s.val) ^ u * this - 𝔛.taylor x (M.ring s.val) ^ l * e

end IsPower
end Premodel

variable [IsLocallyFinite k p]

theorem Full.exists_premodel (h : 𝔛.Full) : ∃ M : 𝔛.Premodel, ∀ x, ∃ s F j, M.IsPower s F j ∧ s.val ∉ (M.pt x).ideal := by
  choose F hF using h.exists_frame
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x => (𝔛.basic (F x).s).1) fun x =>
    (𝔛.basic _).2.mem_nhds ((𝔛.mem_basic (F x).s_mem).2 ⟨_, hF x⟩)
  let K := ∏ x ∈ t, (2 * (F x).m + 2) * (F x).e
  have pos : 0 < K := Finset.prod_pos fun x _ => Nat.mul_pos (by omega) (F x).pos
  have (x : 𝔛.Z) : ∃ (F : 𝔛.Frame) (j : ℕ), 2 * F.m + 2 ≤ j ∧ (K : ℤ) = j * F.e ∧ 𝔛.ev (Opens.mem_top x) F.s ≠ 0 := by
    obtain ⟨y, a, b⟩ := Set.mem_iUnion₂.1 (ht.ge (Set.mem_univ x))
    obtain ⟨c, e⟩ : _ ∣ K := Finset.dvd_prod_of_mem _ a
    exact ⟨F y, _ * c, Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left (e ▸ pos)), by rw [e]; push_cast; ring, ((𝔛.mem_basic (F y).s_mem).1 b).2⟩
  choose F j large e n using this
  obtain ⟨M, g, w, C⟩ := Space.exists_premodel (𝔛 := 𝔛) (K := K) (mod_cast pos) ((Submodule.fg_iff_finiteDimensional _).2 inferInstance) fun x =>
    ⟨_, e x ▸ (F x).pow_mem (j x), by simp [n x]⟩
  refine ⟨M, fun x => ?_⟩
  have m := w.trans (e x) ▸ (F x).pow_mem (j x)
  obtain ⟨a, -, r⟩ := C.onto m
  have P : M.IsPower ⟨g, a, C.mem (r ▸ m)⟩ (F x) (j x) := ⟨C, large x, w.trans (e x), r⟩
  exact ⟨_, _, _, P, P.notMem_iff.2 (n x)⟩

theorem Full.nonempty_goodModel (h : 𝔛.Full) : Nonempty 𝔛.GoodModel := by
  obtain ⟨M, H⟩ := h.exists_premodel
  choose s F j P n using H
  have E : M.IsEtale := fun x => ⟨s x, n x, (P x).pos, (P x).isTaylor _⟩
  have inj : M.pt.Injective := fun x y e => by_contra fun ne => by
    obtain ⟨l, f, hf, a, b⟩ := h.separates ne
    obtain ⟨w, ew⟩ := Int.eq_succ_of_zero_lt (P x).pos
    obtain ⟨m, c, hc, r⟩ := ((P x).eventually_form (n x) (g := l • (s x).deg) (f := f ^ (w + 1))
      (by simpa [ew, mul_comm] using SetLike.pow_mem_graded (w + 1) hf)).exists
    have := (M.mem_pt_iff (x := x) hc).1 (e ▸ (M.mem_pt_iff hc).2 (by simp [r, b]))
    simp [r, a, mt (M.mem_pt _ x).2 (n x)] at this
  let N := E.model inj
  let x : 𝔛.Z := Classical.arbitrary _
  have := M.isDomain
  have : M.X.Integral := .of_point (M.pt x)
  refine ⟨⟨N, fun ξ z => ?_, (P x).isChart.dim_eq (p := p) (n x) ((P x).exists_isPBasis (n x)).choose_spec, ⟨_, N.pt_mem x⟩, fun g ξ z => ?_⟩⟩
  all_goals obtain ⟨x, l⟩ := N.exists_le_pt z
  · exact (P x).isChart.smooth_iff.1 ⟨((P x).exists_isPBasis (n x)).choose_spec.formallySmooth k, inferInstance⟩ ξ fun m => n x (l m)
  obtain ⟨m, H⟩ := N.exists_pow_smul (g := g) (s := s x) ((Submodule.fg_iff_finiteDimensional _).2 inferInstance) fun _ => (P x).eventually_form (n x)
  exact ⟨s x ^ m, fun h => n x (l (ξ.isPrime.mem_of_pow_mem m h)), H⟩

end RamanujanBound.Formal.Space
