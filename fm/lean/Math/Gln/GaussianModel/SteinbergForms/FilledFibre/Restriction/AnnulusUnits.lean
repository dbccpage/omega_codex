import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.AnnulusCuts
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.FibreData
import Gln.GaussianModel.SteinbergForms.Crossing.Stokes.GridMonomials

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms ValuedField MeasureTheory Filter Topology Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt)
open Maass.Reduction.ValuationRanks.Valuations (diag)
variable [SteinbergRankThree.Datum] {σ : Scale} {K K' : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Tensor K'] [ValuedField K'] {m j : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} [m.AtLeastTwo] {X : Region L} {S : Set Site} {lab : Set (Fin (m + 1) → ℚ_[ℓ]) → Set G}

open Classical in
variable (lab j) in
def sideOf (x : Ultrafilter (G × Pt (m + 1))) : Bool := ∀ᶠ y : G × Pt (m + 1) in x, y.1 ∈ lab (y.2.lattice j)

theorem side_mem (x : Ultrafilter (G × Pt (m + 1))) : side lab j (sideOf j lab x) ∈ x := by
  obtain h | h := em (∀ᶠ y : G × Pt (m + 1) in x, y.1 ∈ lab (y.2.lattice j))
  exacts [h.mono (by simp [sideOf, h]), (Ultrafilter.eventually_not.2 h).mono (by simp only [sideOf, h]; simp)]

namespace Region.Restriction
variable {Y : Fibre (m + 1) K'} (ρ : X.Restriction Y) (pt : Y.Pt → Ultrafilter (G × Pt (m + 1)))

structure Bounds : Prop where
  sec {S : Set Site} {c : S.Countable} {E b} : E ∈ poles (coords m) → b ∈ X.ge c (low ·.2 E) → ↑(ρ.res b) ∈ Y.sec (Y.sites ∪ S) E
  germs {S : Set Site} {c : S.Countable} {φ b} : b ∈ X.ge c φ → ↑(ρ.res b) ∈ Y.germs (Y.sites ∪ S)
  deep {S : Set Site} {c : S.Countable} {φ b} : b ∈ X.ge c φ → ∀ᶠ y in Y.gauss.mean.ae, ∀ t, (∀ᶠ x in pt y, t ≤ φ x) → Deep t (ρ.res b y)
  wall (k) : ∀ᶠ y in Y.gauss.mean.ae, Tendsto (·.2.wall k (Pi.single 0 1)) (pt y).1 (𝓝 1)

variable {ρ pt} (h : ρ.Bounds pt) {c : S.Countable} {b : X.B}
include h

theorem Bounds.mem_sec {E} (p : E ∈ poles (coords m)) (g : b ∈ X.ge c (low ·.2 E)) : ↑(ρ.res b) ∈ Y.sec S E :=
  (h.sec p g).imp fun _ ⟨i, o, e⟩ => ⟨i, o.mono subset_union_right, e⟩

theorem Bounds.low {Z : Y.Pt → Bool} (z : ∀ᶠ y in Y.gauss.mean.ae, side lab j (Z y) ∈ pt y) {w p} {δ : ℝ} (o : 0 ≤ δ)
    (g : b ∈ X.ge c fun y => Stokes.low y.2 (.std _ w) + δ * (side lab j p).indicator 1 y) : Y.Low (if Z · = p then δ else 0) (ρ.res b) := by
  refine ⟨_, rfl, ?_⟩
  filter_upwards [z, h.deep g, eventually_all.2 h.wall] with y z deep wall
  have k (k) := ((NNReal.tendsto_coe.2 (wall k)).logb (b := ℓ) (by simp)).const_mul (w k)
  replace k : Tendsto (Stokes.low ·.2 (.std _ w)) (pt y).1 (𝓝 0) := by
    simpa [Stokes.low, Divisor.std_apply, Leaf.Potential.lg, Wall.coord] using (k 0).add (k 1)
  refine ge_of_tendsto (x := 𝓝[<] if Z y = p then δ else 0) ((Real.continuous_const_rpow Leaf.ell_gt_zero.ne').comp continuous_neg).continuousWithinAt
    (eventually_nhdsWithin_of_forall fun t l => deep t ?_)
  filter_upwards [z, k.eventually_const_lt (sub_neg.2 l)] with x i l
  split_ifs at l with e
  · rw [← e, indicator_of_mem i, Pi.one_apply]; linarith
  · linarith [mul_nonneg o (indicator_nonneg (s := side lab j p) (f := 1) (fun _ _ => zero_le_one) x)]

end Region.Restriction

namespace Region
variable {k : Fin 2 → Lin} [∀ i, Tensor (k i)] [∀ i, ValuedField (k i)] {Y : ∀ i, Fibre (m + 1) (k i)} {ρ : ∀ i, X.Restriction (Y i)}
  {pt : ∀ i, (Y i).Pt → Ultrafilter (G × Pt (m + 1))} (h : ∀ i, (ρ i).Bounds (pt i))
include h

theorem annulus_rich : (X.annulus ρ).Rich := ⟨fun {_ D} c s z =>
  have p : D ∈ poles (coords m) := Finsupp.supported_mono (by rintro _ ⟨k, i, rfl⟩; simp [coords, Wall.coord]) s
  let ⟨u, a, b⟩ := X.exists_unit c p z
  ⟨u.1, mem_sec p a, u⁻¹.1, mem_sec (neg_mem p) b, u.inv_mul, fun i => (h i).mem_sec p a⟩⟩

theorem cuts (big : (10 * (m + 1)) ^ 6 ≤ ℓ) (kind : ∀ y ∈ X.A.set 0, Cover.Points.HasKind j y) (col : Colouring L lab) {Z : ∀ i, (Y i).Pt → Bool}
    (z : ∀ i, ∀ᶠ y in (Y i).gauss.mean.ae, side lab j (Z i y) ∈ pt i y) : (X.annulus ρ).Cuts Z (ℓ ^ j) := by
  intro f S cf cS le
  choose T cT comm using exists_commute (X := X)
  have c := cS.union (cf.biUnion fun a _ => cT a)
  obtain ⟨B, γ, φ, δ, pδ, pw, part, ideal, mono⟩ := X.exists_cut c big kind col
  have less {ψ} : X.ge c ψ ≤ X.ge cS ψ := ge_mono subset_union_left fun _ _ _ _ => le_rfl
  have sec {a s} (i : s ∈ B.nets.sec a) : φ s ∈ X.ge c (low ·.2 (.hodge _ a)) := by simpa [Divisor.hodge] using ideal true 0 _ s ((γ.ideal_zero ..).ge i)
  refine ⟨B.nets, γ.parts, γ.number, φ, fun i => ⟨le i, ((X.annulus ρ).germ i).comp φ, fun s => ?_, fun s => (h i).mem_sec (std_mem _) (less (sec s)), fun k l => ?_,
    δ, pδ, ⟨(Bop.power _ δ).1, by simp, (congrArg ((X.annulus ρ).germ i) pw).trans (Germ.coe_eq.2 ((ρ i).res_power δ)), fun ι _ M => ?_⟩,
    fun s => (h i).low (z i) pδ.le (by simpa only [NNRat.cast_one, one_mul] using ideal _ 1 _ _ s)⟩, γ.isLong_number, fun _ _ => rfl, ⟨δ, pδ, pw⟩,
    fun a s i => ⟨mem_sec (std_mem _) (sec i), fun b l => comm b _ (subset_union_of_subset_right (subset_biUnion_of_mem l) _) c _ _ (sec i)⟩⟩
  · exact union_eq_right.2 (le i) ▸ (h i).germs (less (part s).choose_spec)
  · obtain ⟨u, e, a, b⟩ := mono (Lifting.Scheme.coord k l)
    rw [show (fun a b => (Lifting.Scheme.coord k l a b : ℚ)) = Poles.axis k l by ext a b; by_cases x : a = k <;> by_cases y : b = l <;> simp [Lifting.Scheme.coord, x, y]] at a b
    exact ⟨u.map ((X.annulus ρ).germ i).toMonoidHom, congrArg ((X.annulus ρ).germ i) e, (h i).mem_sec (gap_mem _) (less a), (h i).mem_sec (neg_mem (gap_mem _)) (less b)⟩
  · exact (Bop.on_power ∅ δ).act_diag_le (by simp) (Bop.norm_power δ).le

end Region
end SteinbergForms.Filling.Stokes
