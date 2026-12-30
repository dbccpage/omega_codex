import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.ModelExistence
import Gln.GaussianModel.SteinbergForms.Crossing.Vectors.MiddleFibreExistence
import Gln.GaussianModel.SteinbergForms.Crossing.Vectors.Main

noncomputable section
namespace SteinbergForms.Crossing
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Descent Fibres
open SteinbergRankThree.Datum (ℓ)

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E'] [Complete E']
  [IsRich E'] [Tensor Fn] [Complete Fn] [IsRich Fn] {𝔰 : Scope C E} {𝓜₀ : Model 𝔰} [𝓜₀.S.Smooth] {N : ℕ} {a : Ideles.Place F → ℂ} {φ : (Full D)ˣ → ℂ} {e : Smoothing N φ}
  {B : Basis 𝓜₀ e.e} {𝓕 : Functions 𝔾c 𝔰.Sym E' Fn} {𝓜 : 𝓕.Framed} [𝓜.S.Smooth] [𝓜.S.Generating] {X : Canonical.Base 𝓜₀ 𝓜 B.toTower} {q : Quot C} {U : Set Site}

variable (X q U) in
structure Port where
  [datum : SteinbergRankThree.Datum]
  {S : O.Stretch}
  {𝔊 : GroundField S (hyperfilter ℕ)}
  G : AtPrime B.toTower q 𝔊
  γ : C.Z
  {z : (Full D)ˣ}
  weil : γ ∈ weil C
  mem : (γ⁻¹, z) ∈ CM.conjugations C
  {H : Harbour 𝔰 G U}
  stop : Fibres.Stop γ 0 H
  hyperfilterRoute (j : Fin 2) : SmallFibreConnection (hyperfilter ℕ) stop j
  tubular : Cover.Points.Tubular (stop.station X mem).Y {0, 1}
  large : CM.torusBound < ℓ
  {b : ℂ}
  trace : HasTrace G.c.𝔭 b φ

namespace Port
variable (P : Port X q U) (f : IsForm a φ) {ρ} (rep : B.Represents (toSym 𝔰 N) ρ)

abbrev frob : C.Z := letI := P.datum; P.γ * P.G.z * P.γ⁻¹
abbrev prime : ℕ := P.datum.ℓ
instance : Fact P.prime.Prime := letI := P.datum; inferInstanceAs (Fact (Nat.Prime ℓ))
abbrev 𝔭 : SplitPrime D P.prime := letI := P.datum; P.G.c.𝔭
abbrev width : Width →L[ℝ] Width := letI := P.datum; P.stop.width X P.mem
def twist (j : Fin 2) (w : Width) : Width := P.width (TrueCover.Triple.scale (C := C) ((1, (P.frob ^ j.1)⁻¹), 1) * w)
def Null (s : Level) : Prop := letI := P.datum; ∀ j, Cover.Points.haar P.G.c.𝔭 (frontier (labels P.G.c.𝔭 φ j s)) = 0

include f in
theorem isOpen (j s) : letI := P.datum; IsOpen (labels P.G.c.𝔭 φ j s) := have := f.continuous; isOpen_lt continuous_const (by fun_prop)

abbrev track (j : Fin 2) {s} (null : P.Null s) : Track 𝓜 n U := letI := P.datum; (P.hyperfilterRoute j).track X P.mem (P.isOpen f j s) (f.ofLabels P.trace) (null j)

theorem tendsto_twist (j) : Tendsto (P.twist j) atTop atTop := by
  let := P.datum
  let := (((P.hyperfilterRoute j).stop none).station X P.mem).cover.action
  obtain ⟨F, h⟩ := ((P.hyperfilterRoute j).pulls X P.mem none).framed
  obtain ⟨σ, c, p, e⟩ := F.diagonal
  refine tendsto_atTop.2 fun b => eventually_all.2 (σ.surjective.forall.2 fun k => ?_)
  have pos : 0 < TrueCover.Triple.scale (C := C) ((1, (P.frob ^ j.1)⁻¹), 1) k := by fin_cases k <;> simp [Real.exp_pos]
  refine (eventually_ge_atTop fun _ => c k * b (σ k) / _).mono fun w l => le_of_mul_le_mul_left (((div_le_iff₀' pos).1 (l k)).trans_eq ?_) (p k)
  exact congrFun ((h (_ * w)).symm.trans (e _)) k

def Gives (b : ℝ) (far : Width → Fin 2 → Fin B.r → ℂ) : Prop := ∃ ξ : Fin 2 → Level → Width → _ × ℝ, ∀ j size, ∀ᶠ w in atTop,
  (∀ᶠ s in levels, ∃ null : P.Null s, (P.track f j null).Wide (Cyc.size 𝔾c Unit size) (P.twist j w) ∧ X.spread.Linear (P.track f j null) size (P.twist j w) (ξ j s w)) ∧
    (∃ b, ∀ᶠ s in levels, ‖(ξ j s w).1‖ ≤ b) ∧ ∃ c > 0, far w j = ((c * Canonical.sign P.width : ℝ) : ℂ) • layer b fun s k => ((ξ j s w).1 k : ℂ)

omit [Datum] in
theorem sign_mul_self [Datum] (f) : Canonical.sign f * Canonical.sign f = 1 := by unfold Canonical.sign; split <;> simp [← mul_pow]

theorem exists_classes (holds : X.spread.Holds U) {b} (bound : ∀ (j : Fin 2) (x : NormOneGroup D FullAdeleRing), ‖φ (x * offset P.𝔭 j)‖ ≤ b) :
    ∃ A : FarClasses (classes rep) e P.𝔭 P.frob, P.Gives f b A.far := by
  let := P.datum
  have := hasRationals P.stop.root
  have null : ∀ᶠ s in levels, P.Null s := f.eventually_null _
  obtain ⟨ξ, counts, gram⟩ := ((P.stop.station X P.mem).middle (W := X.spread) rfl P.tubular).exists_vectors rep holds (Set.disjoint_union_right.1 P.H.off).2.subset_compl_right
    f P.trace P.G.c.integral (Z := fun j s y => Filling.Stokes.sideOf j (Cover.Points.colour j (labels P.G.c.𝔭 φ j s)) (P.stop.built.place y)) fun j => null.mono fun s h =>
      ⟨(P.hyperfilterRoute j).hasScheme X P.mem (P.isOpen f j s) (f.ofLabels P.trace) (h j) none,
        (P.hyperfilterRoute j).side X P.mem (P.isOpen f j s) (f.ofLabels P.trace) (h j) none P.tubular (by fin_cases j <;> simp)⟩
  replace gram := (tendsto_atTop.2 fun b => eventually_all.2 fun j => (P.tendsto_twist j).eventually_ge_atTop (b j) :
    Tendsto (fun w j => P.twist j w) atTop atTop).eventually gram
  obtain ⟨κ, k⟩ := (gram.mono fun _ => And.right).choice
  obtain ⟨c, h⟩ := (k.mono fun _ => And.right).choice
  refine ⟨⟨by simpa only [pow_one] using P.G.artin_conj P.weil 1,
    fun w j => (((c w j)⁻¹ * Canonical.sign P.width : ℝ) : ℂ) • layer b fun s k => ((ξ j s (P.twist j w)).1 k : ℂ), ?_⟩, fun j s w => ξ j s (P.twist j w), fun j size => ?_⟩
  · filter_upwards [k, h] with w k h
    refine ⟨κ w, Complex.ofReal_ne_zero.2 k.1, fun i j => ?_⟩
    rw [map_smulₛₗ, map_smulₛₗ, LinearMap.smul_apply, h.2 b bound i j, Complex.conj_ofReal, RingHom.id_apply, smul_smul, smul_eq_mul, ← mul_assoc]
    have := h.1 i; have := h.1 j
    congr 1; norm_cast; field_simp; rw [sq, sign_mul_self, one_mul]
  filter_upwards [(P.tendsto_twist j).eventually (counts size), (P.tendsto_twist j).eventually_ge_atTop (n ^ 3 • reach (Cyc.size 𝔾c Unit size) n (P.width 1 ⊔ 1)), gram, h]
    with w counts wide gram h
  exact ⟨(null.and (counts j)).mono fun s k => ⟨k.1, ⟨three_le_n, wide⟩, Spread.Counts.linear (P.track f j k.1)
    (Canonical.FilledFibreOverMultiple.map_middle (W := X.spread) _ rfl P.tubular ▸ k.2 :) ⟨three_le_n, wide⟩⟩, gram.1 j, _, inv_pos.2 (h.1 j), rfl⟩

end Port
end SteinbergForms.Crossing
