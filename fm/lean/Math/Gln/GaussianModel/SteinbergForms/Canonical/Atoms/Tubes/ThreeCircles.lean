import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.Tubes.Polydisc
import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.Defs

namespace SteinbergForms.Canonical.Graph
open GaussianFoundations Maass RankTwoForms Filter Topology Set Filling SteinbergForms.Atom
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt)
open scoped MatrixGroups NNReal Pointwise

variable [SteinbergRankThree.Datum] {m r : ℕ} {K : Lin} [Tensor K] [ValuedField K] {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I}
  {Γ : Subgroup (G × SL(m + 1, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O} {b : O → Leaf.Roots SteinbergRankThree.Half.Cl} {Y : Filled Γ V out b} {o : ℝ≥0}
  (C : Centre m r 𝒰 out o Y.disc) {Ω : Set (G × SL(m + 1, ℚ_[ℓ]))} {y : Y.Pt}

namespace Centre

variable (Ω y) in
def tile (s : ℝ) (i : I) : Set (G × Pt (m + 1)) := {x | ∃ u ∈ Ω, x.1 = (Y.pt y i).1 * u.1 ∧ x.2 ∈ C.tube i u.2 s}

variable (Ω y) in
def tubes (s : ℝ) : Set Y.Pt := {x | ∀ᶠ i in 𝒰, Y.pt x i ∈ C.tile Ω y s i}

theorem tubes_anti : Antitone (C.tubes Ω y) := fun _ _ l _ h => Eventually.mono h fun _ ⟨u, a, b, c⟩ => ⟨u, a, b, C.tube_anti l c⟩

variable [IsTopologicalGroup G] (calm : HasGaussianSequences Y (C.ball · 10⁻¹)) (ty : Tidy Y y) (cpt : IsCompact Ω)
include calm ty cpt

theorem tidy_tubes {x s} (h : x ∈ C.tubes Ω y s) : Tidy Y x :=
  have ⟨_, c, leaf⟩ := ty.compact
  ⟨calm.gaussian _ (Eventually.mono h fun _ ⟨_, _, _, h⟩ => h.1), _, c.mul (cpt.image continuous_fst),
    (leaf.and h).mono fun _ ⟨l, u, a, e, _⟩ => ⟨_, l, _, ⟨u, a, rfl⟩, e.symm⟩⟩

theorem circles [IsScaled V] [Unbounded (𝒰 : Filter I)] (P : Potentials Y) (S : Y.Stationary) (slim : ∀ u ∈ Ω, IsCongruentToOne₂ 3 u.2.1 ∧ IsCongruentToOne₂ 3 u.2⁻¹.1) {v d} (hv : v ∈ integralFormColengthConeCost Y.toFibre)
    (hd : d ∈ defects Y.toFibre) {α θ Θ s : ℝ} {c : ℕ} (θ0 : 0 < θ) (s0 : 0 < s) (sc : s ≤ c) (le : θ * c ≤ Θ * s)
    (h : ∀ᶠ x in Y.large, x ∈ C.tubes Ω y c → Θ * (α - d x) ≤ v Θ x) : ∀ᶠ x in Y.large, x ∈ C.tubes Ω y s → θ * (α - d x) ≤ v θ x := by
  obtain ⟨⟨𝒜, ch⟩, B, bd, inB⟩ := And.intro P.exists_charts C.bounded
  obtain ⟨⟨M, M0, chamber⟩, L, cL, leaf⟩ := And.intro (exists_chamber (ch.mem B bd)) ty.compact
  have c0 := s0.trans_le sc; have Θ0 := pos_of_mul_pos_left ((mul_pos θ0 c0).trans_le le) s0.le
  have tidy {x s} := C.tidy_tubes calm ty cpt (x := x) (s := s)
  have core {v} (test : IsTestFunctionOnLargeSet Y 𝒜 v) (h : ∀ᶠ x in Y.large, x ∈ C.tubes Ω y c → Θ * α ≤ v Θ x) {ε : ℝ} (e : 0 < ε) :
      ∀ᶠ x in Y.large, x ∈ C.tubes Ω y s → θ * α ≤ v θ x + (M + 1) * ε := by
    obtain ⟨f, u, test, eq⟩ := test
    obtain ⟨f', u', test', zero, huge⟩ := ch.saturate S (A := fun i => {z ∈ C.tile Ω y c i | f Θ i z + ε ≤ Θ * α}) (fun _ k => tidy (k.mono fun _ => And.left)) Θ0 (by
      filter_upwards [h, eq] with x h eq
      refine Ultrafilter.eventually_not.2 fun k => ?_
      have t := k.mono fun _ => And.left
      linarith [h t, eq (tidy t) Θ Θ0.le, le_of_tendsto ((test.tendsto Θ (tidy t)).add_const ε) (k.mono fun _ => And.right)]) (Θ * α)
    have both := test.add test'
    replace huge : ∀ᶠ i in 𝒰, ∀ z ∈ C.tile Ω y c i, Θ * α ≤ (f + f') Θ i z + ε := huge.mono fun i huge z k => by
      simp only [Pi.add_apply]; by_contra! lt
      linarith [test.nonneg Θ0.le i z, huge z ⟨k, by linarith [test'.nonneg Θ0.le i z]⟩]
    generalize f + f' = F at both huge
    filter_upwards [eq, zero] with x eq zero meets
    rw [← eq (tidy meets) θ θ0.le, ← add_zero (u θ x), ← zero (tidy meets) θ θ0.le]
    refine ge_of_tendsto ((both.tendsto θ (tidy meets)).add_const _) ?_
    filter_upwards [both.sub Θ calm (cL.mul (cpt.image continuous_fst)) ε e, huge, leaf, meets, inB, C.region_tube] with i sub huge leaf ⟨g, mem, pos, tube⟩ inB R
    obtain ⟨U, l, -, w, logs, low, bd, H⟩ := chamber (t := (2 + c) / 10) (R g.2 (slim g mem).1 (slim g mem).2) (fun z h => inB z h.1.1 h.1.2.1) (C.tube_anti s0.le tube) tube.2.2
      (by push_cast; linarith) (by push_cast; linarith)
    push_cast at bd H
    obtain ⟨k, k0, rfl⟩ : ∃ k ≥ 0, k * c = Θ := ⟨Θ / c, by positivity, by field_simp⟩
    replace bd (z) (h : z ∈ U) : k * (10 * w z - 2) ∈ Icc 0 (k * c) := ⟨mul_nonneg k0 (by linarith [(bd z h).1]), by gcongr; linarith [(bd z h).2]⟩
    obtain ⟨z, hz, edge, top⟩ := H (fun z => -F (k * (10 * w z - 2)) i ((Y.pt x i).1, z) + α * (k * (10 * w z - 2))) ε e
      ⟨0 + |α| * (k * c), forall_mem_image.2 fun z h => add_le_add (neg_nonpos.2 (both.nonneg (bd z h).1 ..)) (mul_le_mul (le_abs_self _) (bd z h).2 (bd z h).1 (abs_nonneg _))⟩
      fun W o chart aff =>
        have logs : (fun z => k * (10 * w z - 2)) ∈ Schwarz.logs W := Submodule.smul_mem _ k (sub_mem (Submodule.smul_mem _ (10 : ℝ) (logs W o)) (Schwarz.const_mem_logs 2))
        (sub W chart aff (fun z h => (l (o h)).1) _ ⟨_, leaf, _, ⟨g, mem, rfl⟩, pos.symm⟩ _ logs fun z h => bd z (o h)).add_logs
          (g := fun z => α * (k * (10 * w z - 2))) (Submodule.smul_mem _ α logs)
    have big : θ ≤ k * (10 * w (Y.pt x i).2 - 2) := le_of_mul_le_mul_right (le.trans (by rw [mul_right_comm]; gcongr; linarith)) c0
    generalize k * (10 * w (Y.pt x i).2 - 2) = t at top big
    replace top : t * α ≤ F t i (Y.pt x i) + (M + 1) * ε := by
      obtain ⟨⟨⟩⟩ | h | ⟨h, q⟩ := edge
      · rw [show 10 * w z - 2 = 0 by linarith, mul_zero, both.at_zero] at top; linarith
      rw [show 10 * w z - 2 = c by linarith] at top; linarith [huge (_, z) ⟨g, mem, pos, (l hz).1, (l hz).2.1, q⟩]
    have := mul_le_mul_of_nonneg_left big (show 0 ≤ (M + 1) * ε by positivity)
    exact le_of_mul_le_mul_left (by linear_combination θ * top + both.anti i (Y.pt x i) θ0.le big + this) (θ0.trans_le big)
  obtain ⟨w, test, lim⟩ := ch.defect S hd
  filter_upwards [lim, eventually_countable_forall.2 fun k : ℕ => core ((ch.isTestFunctionOnLargeSet_of_mem S hv).add ((test.scale k.cast_add_one_pos).const_mul (inv_nonneg.2 k.cast_add_one_pos.le))) (by
    filter_upwards [h, lim] with x h lim m
    grw [Pi.add_apply, Pi.add_apply, ← h m, ← (lim (tidy m)).1 _ (by positivity)]; apply le_of_eq; field_simp; ring) (Nat.one_div_pos_of_nat (n := k))] with x lim H m
  have T := (lim (tidy m)).2.comp ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).atTop_mul_const θ0)
  have := ge_of_tendsto' (((T.const_mul θ).const_add (v θ x)).add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (M + 1))) fun j =>
    (H j m).trans_eq (by simp only [Pi.add_apply, Function.comp]; field_simp)
  linarith

end Centre
end SteinbergForms.Canonical.Graph
