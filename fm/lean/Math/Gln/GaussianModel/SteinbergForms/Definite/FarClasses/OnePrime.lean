import Gln.GaussianModel.SteinbergForms.Definite.FarClasses.FarVectors
import Gln.GaussianModel.SteinbergForms.Crossing.FarClassesAtPrime

noncomputable section
namespace SteinbergForms.Definite.Far
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Descent Crossing Crossing.Fibres
open SteinbergRankThree.Datum (ℓ)

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E'] [Complete E']
  [IsRich E'] [Tensor Fn] [Complete Fn] [IsRich Fn] {𝔰 : Scope C E} {𝓜₀ : Model 𝔰} [𝓜₀.S.Smooth] {N : Wide} {𝓘 : Pool N} {e : LeafGroup → ℝ}
  {B : Basis 𝓜₀ e} {𝓕 : Functions 𝔾c 𝔰.Sym E' Fn} {𝓜 : 𝓕.Framed} [𝓜.S.Smooth] [𝓜.S.Generating] {X : Canonical.Base 𝓜₀ 𝓜 B.toTower} {q : Quot C} {U : Set Site}

variable (𝓘 X q U) in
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
  hyperfilterRoute₂ (j : Fin 2) : SmallFibreConnection (hyperfilter ℕ) stop j
  tubular : Cover.Points.Tubular (stop.station X mem).Y {0, 1}
  large : CM.torusBound < ℓ
  {b : 𝓘.I → ℂ}
  trace (x) : HasTrace G.c.𝔭 (b x) (𝓘.φ x)
  support (g : NormOneGroup D FullAdeleRing) : e (Full.toGc g) ≠ 0 → G.c.𝔭.full.glAt g ∈ integralGL ℚ_[ℓ]

namespace Port
variable (P : Port 𝓘 X q U) (x : 𝓘.I) {ρ} (rep : B.Represents (toSym 𝔰 N) ρ)

abbrev frob : C.Z := letI := P.datum; P.γ * P.G.z * P.γ⁻¹
abbrev prime : ℕ := P.datum.ℓ
instance : Fact P.prime.Prime := letI := P.datum; inferInstanceAs (Fact (Nat.Prime ℓ))
abbrev 𝔭 : SplitPrime D P.prime := letI := P.datum; P.G.c.𝔭
abbrev width : Width →L[ℝ] Width := letI := P.datum; P.stop.width X P.mem
def twist (j : Fin 2) (w : Width) : Width := P.width (TrueCover.Triple.scale (C := C) ((1, (P.frob ^ j.1)⁻¹), 1) * w)
def Null (s : Level) : Prop := letI := P.datum; ∀ j, Cover.Points.haar P.G.c.𝔭 (frontier (labels P.G.c.𝔭 (𝓘.φ x) j s)) = 0

theorem isOpen (j s) : letI := P.datum; IsOpen (labels P.G.c.𝔭 (𝓘.φ x) j s) := have := (𝓘.isForm x).continuous; isOpen_lt continuous_const (by fun_prop)

abbrev track (j : Fin 2) {s} (null : P.Null x s) : Track 𝓜 n U := letI := P.datum; (P.hyperfilterRoute₂ j).track X P.mem (P.isOpen x j s) ((𝓘.isForm x).ofLabels (P.trace x)) (null j)

theorem tendsto_twist (j) : Tendsto (P.twist j) atTop atTop := by
  let := P.datum
  let := (((P.hyperfilterRoute₂ j).stop none).station X P.mem).cover.action
  obtain ⟨F, h⟩ := ((P.hyperfilterRoute₂ j).pulls X P.mem none).framed
  obtain ⟨σ, c, p, e⟩ := F.diagonal
  refine tendsto_atTop.2 fun b => eventually_all.2 (σ.surjective.forall.2 fun k => ?_)
  have pos : 0 < TrueCover.Triple.scale (C := C) ((1, (P.frob ^ j.1)⁻¹), 1) k := by fin_cases k <;> simp [Real.exp_pos]
  refine (eventually_ge_atTop fun _ => c k * b (σ k) / _).mono fun w l => le_of_mul_le_mul_left (((div_le_iff₀' pos).1 (l k)).trans_eq ?_) (p k)
  exact congrFun ((h (_ * w)).symm.trans (e _)) k

def Gives (b : ℝ) (far : Width → Fin 2 → 𝓘.I → Fin B.r → ℂ) : Prop := ∀ j x, ∃ ξ : Level → Width → _ × ℝ, ∀ size, ∀ᶠ w in atTop,
  (∀ᶠ s in levels, ∃ null : P.Null x s, (P.track x j null).Wide (Cyc.size 𝔾c Unit size) (P.twist j w) ∧ X.spread.Linear (P.track x j null) size (P.twist j w) (ξ s w)) ∧
    (∃ b, ∀ᶠ s in levels, ‖(ξ s w).1‖ ≤ b) ∧ far w j x = (Canonical.sign P.width : ℂ) • layer b fun s k => ((ξ s w).1 k : ℂ)

theorem exists_classes (test : IsTest N e) {c : NNReal} (pos : c ≠ 0) (map : MeasureTheory.volume.map Full.toGc = c • MeasureTheory.volume) (holds : X.spread.Holds U) {b}
    (bound : ∀ x g, ‖𝓘.φ x g‖ ≤ b) : ∃ A : FarClasses (classes rep) 𝓘 e P.𝔭 P.frob, P.Gives b A.far := by
  let := P.datum
  have := hasRationals P.stop.root
  have null (x) : ∀ᶠ s in levels, P.Null x s := (𝓘.isForm x).eventually_null _
  obtain ⟨ξ, counts, κ, ne, gram⟩ := exists_far rep ((P.stop.station X P.mem).middle (W := X.spread) rfl P.tubular) test P.support 𝓘 P.trace pos map holds
    (Set.disjoint_union_right.1 P.H.off).2.subset_compl_right
    (Z := fun j s y => Filling.Stokes.sideOf j.1 (Cover.Points.colour j.1 (labels P.G.c.𝔭 (𝓘.φ j.2) j.1 s)) (P.stop.built.place y)) (fun (j, x) => (null x).mono fun s h =>
      ⟨(P.hyperfilterRoute₂ j).hasScheme X P.mem (P.isOpen x j s) ((𝓘.isForm x).ofLabels (P.trace x)) (h j) none,
        (P.hyperfilterRoute₂ j).side X P.mem (P.isOpen x j s) ((𝓘.isForm x).ofLabels (P.trace x)) (h j) none P.tubular (by fin_cases j <;> simp)⟩) bound
  replace gram := (tendsto_atTop.2 fun b => eventually_all.2 fun j => (P.tendsto_twist j).eventually_ge_atTop (b j) :
    Tendsto (fun w j => P.twist j w) atTop atTop).eventually gram
  refine ⟨⟨by simpa only [pow_one] using P.G.artin_conj P.weil 1,
    fun w j x => (Canonical.sign P.width : ℂ) • layer b fun s k => ((ξ (j, x) s (P.twist j w)).1 k : ℂ), κ, ne, gram.mono fun w h i j x y => ?_⟩,
    fun j x => ⟨fun s w => ξ (j, x) s (P.twist j w), fun size => ?_⟩⟩
  · rw [map_smulₛₗ, map_smulₛₗ, LinearMap.smul_apply, h.2 (i, x) (j, y), Complex.conj_ofReal, RingHom.id_apply, smul_smul, ← Complex.ofReal_mul, Crossing.Port.sign_mul_self]
    exact one_smul ℂ _
  filter_upwards [(P.tendsto_twist j).eventually (counts size), (P.tendsto_twist j).eventually_ge_atTop (n ^ 3 • reach (Cyc.size 𝔾c Unit size) n (P.width 1 ⊔ 1)), gram]
    with w counts wide gram
  exact ⟨((null x).and (counts (j, x))).mono fun s k => ⟨k.1, ⟨three_le_n, wide⟩, Spread.Counts.linear (P.track x j k.1)
    (Canonical.FilledFibreOverMultiple.map_middle (W := X.spread) _ rfl P.tubular ▸ k.2 :) ⟨three_le_n, wide⟩⟩, gram.1 (j, x), rfl⟩

end Port
end SteinbergForms.Definite.Far
