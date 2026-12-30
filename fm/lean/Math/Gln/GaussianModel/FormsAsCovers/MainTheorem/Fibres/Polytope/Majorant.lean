import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Polytope.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Walls.Grids
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.GenericPlaces

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Polytope
open Filter NumberField
open Grand.Limit (Divisors IsConvex majorant)
open Grand (HasField Fld Arith Chain)
open FormsAsCovers.Graph (Pair IsGauss)
open FormsAsCovers.Summit.Robustness.Polytopes (Thetas legs legs_nonneg)
open FormsAsCovers.Near.Line (pt)

section
variable {P : Type} [Divisors P] {d r : ℕ} {X : Summit.Model P d} {f U Q Z v : P → ℝ} {s : Fin r → P → ℝ}

theorem negligible_of {c : ℝ} (z : 0 ≤ Z) (h : X.Effective (c • Z - v)) : X.Negligible Z v := fun _ big =>
  (eventually_ge_atTop c).mono fun _ l => h.mono (sub_le_sub_right (le_add_of_nonneg_of_le big.nonneg (smul_le_smul_of_nonneg_right l z)) _)

theorem Exceeds.line (h : Exceeds X (f + ∑ j, s j) majorant U Q) (grid : X.IsGrid f s) :
    Exceeds X.line (f ∘ Prod.fst + ∑ j, Total.withLine s j) majorant (U ∘ Prod.fst) (Q ∘ Prod.fst) := by
  have z : 0 ≤ f + ∑ j, s j := add_nonneg grid.first.nonneg (Finset.sum_nonneg fun j _ => (grid.segment j).nonneg)
  rw [show f ∘ Prod.fst + ∑ j, Total.withLine s j = (f + ∑ j, s j) ∘ Prod.fst + pt by ext; simp [Fin.sum_univ_succ]; ring]
  generalize f + ∑ j, s j = Z at h z
  have pos : (0 : P × ℝ → ℝ) ≤ pt := fun _ => le_max_right ..
  have z' : 0 ≤ Z ∘ Prod.fst + pt := add_nonneg (z ·.1) pos
  refine ((h.pull X.toLine).base (negligible_of (c := 1) z' (.of_nonneg fun x => by simpa using pos x)) (z ·.1) z').mono
    (negligible_of (c := 2) z' (.mono (v := Prod.snd) (.of_convex (.of_unit (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))) fun x => ?_))
  change x.2 ≤ 2 * (Z x.1 + max x.2 0) - max (majorant x.1 + |x.2| - majorant x.1) 0
  have : 0 ≤ Z x.1 := z x.1
  grind

end

variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Total.Surface L n} (T : Total 𝓖 𝓗 S)

local notation "𝔠" => fun p => Pair.chain (Prod.fst (Total.place T p))
local notation "𝔷" => fun p => Chain.z (Pair.det (Prod.fst (Total.place T p)))
local notation "𝔷′" => fun p => Chain.z (Chain.mirror (Pair.det (Prod.fst (Total.place T p))))

theorem legs_eq : legs 𝔠 = 𝔷 + ∑ j, ![𝔷′] j := funext fun p => by simp [legs, FormsAsCovers.Infinity.Pole.legs_det]

theorem true_exceeds (A : T.counted.Atlas) (Θ : Thetas n) : ∃ U, IsConvex U ∧ ∃ r > (0 : ℝ), ∀ᶠ j in atTop, letI Q := r • Θ.Q 𝔠 j
    Exceeds A.model (𝔷 + ∑ j, ![𝔷′] j) majorant U Q ∧ ∀ {h : T.HasSquare} {B} (k : h.Above A B),
      Exceeds k.model (𝔷 ∘ Twin.π 0 + ∑ j, ![𝔷′ ∘ Twin.π 0] j) majorant (U ∘ Twin.π 0 + U ∘ Twin.π 1) (Q ∘ Twin.π 0 + Q ∘ Twin.π 1) := by
  obtain ⟨⟨r, p, main⟩, H, mem⟩ := And.intro (exists_exceeds (T.isShtukas A) Θ (A := majorant) Divisors.majorant_mem) (eventually_countable_forall.2 fun x : ℕ × ℕ =>
    polars_mem (u := Θ.div 𝔠 x.1 x.2 ⊔ 0) (Tests.Space.sup_div (Tests.Space.mem_div (Θ.isHull T.isUnits_chain x.1).convex) (zero_mem _))).exists
  refine ⟨H, H.2, r, p, main.mono fun j main => ?_⟩
  replace main := main H fun k => let ⟨m, c⟩ := (Tests.Space.eventually_convex (-⟨_, mem (j, k)⟩ : Deg H)).exists
    ⟨m, m.cast_nonneg, IsConvex.congr (u := m • H.1 + -(Θ.div 𝔠 j k ⊔ 0)) c fun _ => by simp [sub_eq_add_neg]⟩
  generalize r • Θ.Q 𝔠 j = Q at main
  refine ⟨legs_eq T ▸ main, fun {h B} k => ?_⟩
  have each (i) : Exceeds k.model (𝔷 ∘ Twin.π 0 + ∑ j, ![𝔷′ ∘ Twin.π 0] j) (majorant ∘ Twin.π i) (H.1 ∘ Twin.π i) (Q ∘ Twin.π i) := by
    convert main.pull (k.over.hom i) using 1
    rw [legs_eq]; ext x
    simpa using! congrArg (fun b => b.1.z + b.1.mirror.z) (x.base 0 i)
  have c (i) := (k.over.hom i).isPull.convex H.2
  rw [show (majorant : Twin T.under → ℝ) = majorant ∘ Twin.π 0 + majorant ∘ Twin.π 1 from funext fun x => Fin.sum_univ_two fun i => majorant (Twin.π i x)]
  exact ((each 0).more zero_le_one ((c 1).congr (by simp))).add ((each 1).more zero_le_one ((c 0).congr (by simp)))

end FormsAsCovers.Summit.Fibres.Polytope
