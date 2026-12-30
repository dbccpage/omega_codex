import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.RelationTransfer
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.Layers
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Graded.ReductionToConstants

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Layer
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand Diagonal Image Square
open QuaternionForms hiding red ulim
open Grand.Variety (ev od late)
open GaussianFoundations.TestsBoundedBy (even odd)
open FormsAsCovers.Blur.True (HodgeModel HodgeSquare thetas ground termwise termwise_const)
open scoped ENNReal NNReal FormsAsCovers.Blur.True

variable {ι κ α : Type}

section
variable {R : Type} [Sections R] (Y : Space R) (b τ : ℚ) (𝓣 : Finset ℚ) (ζ : ℝ≥0∞)

structure Fills (d : ℚ) (σ : α → R) : Prop where
  mem (l : α) : σ l ∈ Blur.sec R d
  onto : ∀ t ∈ 𝓣, Y.G (Y.Γ t) (idealInDegree Y (.range fun l => (d, σ l)) t) ≤ ζ

structure IsSlim (e : ℚ) : Prop where
  low : e ∈ Set.Icc 0 b
  onto : ∀ t ∈ Set.Icc 0 τ, ∀ N ∈ Blur.sec R e, IsUnit N → Y.G (Y.Γ t) (Y.im N (t - e)) ≤ ζ

variable (α) in
structure Denom (D e : ι → ℚ) where
  N : ι → R
  σ : ι → α → R
  mem (r : ι) : N r ∈ Blur.sec R (e r)
  unit (r : ι) : IsUnit (N r)
  fills (r : ι) : Fills Y 𝓣 ζ (D r + e r) (σ r)

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A₀ : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} (Q : HodgeSquare M)
  [NeZero (2 * frank n - 2)] {γ : ℕ → V} (mem : ∀ i, (γ i).1 ∈ thetas n) {b : ℚ} {𝓣 : Finset ℚ} {ζ : ℝ≥0∞} {D e : ι → ℚ}
local notation "𝕊" => Q.square mem
local notation "𝕐" => M.X.geometry.toSpace
set_option maxHeartbeats 800000

variable (γ) in
def AreFixed (δ : ℝ) (D : ι → ℚ) (q : ι → κ → M.X.Lim) : Prop := ∀ r, ∃ w : ℚ, 0 ≤ w ∧ w ≤ δ ∧ ∃ σ ∈ Blur.sec M.X.Lim w, IsUnit σ ∧
  ∀ i, ∃ a : M.X.Lim, a ∈ Set.range Q.pair.fam ∧ ‖HodgeSquare.theta M γ (D r - w) * ev a * od σ - q r i‖ ≤ δ

variable (M α 𝓣 ζ D e) in
structure Move extends Denom α 𝕐 𝓣 ζ D e where
  g : 𝔾
  θ : (consts M.X.Lim)ˣ

namespace Move
variable (X : Move α M 𝓣 ζ D e) (Y : Denom α M.X.geometry.toSpace 𝓣 ζ D e) (q : ι → κ → M.X.Lim)

def row (r : ι) (i : κ) : M.X.Lim := od X.θ.1.1 * shift M X.g (q r i) * od (X.N r)

def eqn (z : ι × α × κ) : (𝕊).R :=
  (𝕊).fst (X.row q z.1 z.2.2) * (𝕊).snd (od (Y.σ z.1 z.2.1) : M.X.Lim) - (𝕊).snd (q z.1 z.2.2) * od ((𝕊).snd (Y.N z.1) * (𝕊).fst (X.σ z.1 z.2.1))

variable {q} (mq : ∀ r i, q r i ∈ Blur.sec M.X.Lim (D r))
include mq

theorem row_mem (r i) : X.row q r i ∈ Blur.sec M.X.Lim (D r + e r : ℚ) :=
  (sections M.X.Lim).mul_mem (const_mul_mem (moveConsts odd X.θ.1).2 (shift_mem _ (mq r i))) (Image.move_mem odd (X.mem r))

theorem eqn_mem (z) : X.eqn Q mem Y q z ∈ (𝕊).graded.sec (D z.1 + e z.1, D z.1 + e z.1) := by
  have a := (𝕊).graded.mul_mem (fst_mem (X.row_mem mq z.1 z.2.2)) (snd_mem (Image.move_mem odd ((Y.fills z.1).mem z.2.1)))
  have b := (𝕊).graded.mul_mem (snd_mem (mq z.1 z.2.2)) (graded_move odd ((𝕊).graded.mul_mem (snd_mem (Y.mem z.1)) (fst_mem ((X.fills z.1).mem z.2.1))))
  simp only [Prod.mk_add_mk, zero_add, add_zero] at a b
  exact sub_mem a b

end Move

omit [NeZero (2 * frank n - 2)] in
theorem shift_id (s : M.X.Lim) : shift M 1 s = s := by obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s; simp only [UltraPower.map_mk, M.acts.one]

theorem shift_const (g) (c : consts M.X.Lim) : shift M g c.1 = c.1 := (termwise_const (M.acts.hom g) c.1).symm.trans ((M.X.symmetric 𝔾 (A := M.acts)).1.const (fun _ => g) c.2)

theorem Fills.shift {d} {σ : α → M.X.Lim} (h : Fills 𝕐 𝓣 ζ d σ) (g) : Fills 𝕐 𝓣 ζ d (shift M g <| σ ·) := by
  refine ⟨fun l => shift_mem g (h.mem l), fun t m => le_trans (le_of_eq ?_) (h.onto t m)⟩
  have e (s : M.X.Lim) : (fun _ : ℕ => g) • s = Layer.shift M g s := termwise_const ..
  have := excess_idealInDegree_smul (M.X.symmetric 𝔾 (A := M.acts)).1 (M.X.symmetric 𝔾 (A := M.acts)).2 (T := t) (𝔞 := {(0, 1)}) (𝔟 := .range fun l => (d, σ l)) (fun _ => g)
    (fun _ e => e ▸ (sections M.X.Lim).one_mem) (Set.forall_mem_range.2 h.mem)
  simp only [moved, Set.image_singleton, ← Set.range_comp, Function.comp_def, Prod.map, smul_one, id] at this
  simpa only [e, idealInDegree.eq_1 _ {_}, iSup_singleton, sub_zero, Rat.cast_zero, Space.im, Space.times_one] using this

variable (M) in
theorem exists_fills (pb : 0 < b) (lt : ∀ t ∈ 𝓣, b < t) (p : 0 < ζ) : ∃ (α : Type) (_ : Fintype α) (u : α → V), (∀ l, (u l).1 ∈ thetas n) ∧
    ∀ᶠ ε : ℝ in 𝓝 0, ∀ D ∈ Set.Icc 0 b, ∀ e : ℚ, e ≤ ε + ε → ∀ τ : α → M.X.Lim, (∀ l, τ l ∈ Blur.sec M.X.Lim e ∧ 1 - ε ≤ ‖τ l‖) →
      Fills 𝕐 𝓣 ζ (D + e) fun l => Diagonal.mono M (D • u l) * τ l := by
  choose α _ u mu onto using fun t : 𝓣 => exists_scalars M pb (sub_pos.2 (lt t t.2)) p
  refine ⟨Σ t, α t, inferInstance, fun l => u l.1 l.2, fun _ => mu .., (eventually_all.2 onto).mono fun ε onto D mD e le τ h =>
    ⟨fun l => (sections M.X.Lim).mul_mem (mono_sec mD.1 (mu ..)) (h l).1, fun t mt => ?_⟩⟩
  have := onto ⟨t, mt⟩ D mD e le (τ ⟨_, ·⟩) fun _ => h _
  rw [add_sub_cancel] at this
  exact le_trans ((𝕐).G.anti_right (generatedSubmodule_mono (Set.range_subset_iff.2 fun l => ⟨⟨_, l⟩, rfl⟩))) this

variable (ι κ) in
theorem exists_denom [Finite ι] [Finite κ] (le : 𝔾 ≤ Label n) (settles : NearlyContainsFixedTheta γ) (pb : 0 < b) (lt : ∀ t ∈ 𝓣, b < t) (p : 0 < ζ) (τ : ℚ) {Z : Set (Label n)} (compact : IsCompact Z)
    {β} (o : IsOpen β) (sub : ∀ x ∈ Z, x.1 ∈ β ∩ closure 𝔾) : ∃ (α : Type) (_ : Fintype α), ∀ ε > 0, ∃ δ > 0, ∀ {D : ι → ℚ} {q : ι → κ → M.X.Lim},
    (∀ r, D r ∈ Set.Icc 0 b) → AreFixed Q γ δ D q → ∃ (e : ι → ℚ) (Y : Denom α 𝕐 𝓣 ζ D e), (∀ r, IsSlim 𝕐 b τ ζ (e r)) ∧ ∃ η > 0, ∃ O ∈ 𝓝 1, ∀ x ∈ Z,
      ∃ U : Set (Label n), (∃ X : Move α M 𝓣 ζ D e, X.g.1 ∈ β ∧ ∀ z, (𝕊).Nearly U η ε (X.eqn Q mem Y q z)) ∧ ∀ a ∈ O, ∀ b ∈ O, x * (a * b) ∈ U := by
  obtain ⟨α, _, u, mu, onto⟩ := exists_fills M pb lt p
  refine ⟨α, ‹_›, fun ε pε => ?_⟩
  obtain ⟨δ, pδ, onto, slim, fine, narrow⟩ := (onto.and ((eventually_nearly_surjective M (isCompact_Icc (a := 0) (b := (τ : ℝ))) p).and
    ((eventually_le_nhds (div_pos pε (show (0 : ℝ) < 8 by simp))).and (eventually_le_nhds (half_pos (Rat.cast_pos (K := ℝ) |>.2 pb)))))).exists_gt
  refine ⟨δ, pδ, fun {D q} mD fixed => ?_⟩
  choose w pw lw σ mσ uσ fixed using fixed
  choose e s pe low ms N mN uN z moves using fun r => exists_moved Q mem le settles mu (g₀ := 1) (q := q r) (mD r).1 (pw r) pδ (mσ r) (uσ r) (by rw [shift_id]; exact fixed r)
  replace low (r) : e r ≤ δ + δ := by linarith [low r, lw r]
  obtain ⟨c, apart⟩ := exists_apart_copy z z
  obtain ⟨η, pη, moves⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 moves)).exists
  refine ⟨e, ⟨N, _, mN, uN, fun r => onto _ (mD r) _ (low r) _ (ms r)⟩, fun r => ⟨⟨pe r, Rat.cast_le (K := ℝ) |>.1 (by linarith [low r])⟩, fun t mt N m k =>
    slim t ⟨Rat.cast_nonneg.2 mt.1, Rat.cast_le.2 mt.2⟩ _ (low r) N m (by linarith [isUnit_iff_rank.1 k])⟩, η, pη, exists_lebesgue compact fun x m => ?_⟩
  obtain ⟨U, nhds, moves⟩ := (eventually_all.2 (moves · x)).exists_mem_of_smallSets
  obtain ⟨O, near, inside⟩ := (mem_nhds_subtype ..).1 nhds
  obtain ⟨g, ⟨a, b⟩, mg⟩ := mem_closure_iff_nhds.1 (sub x m).2 _ (inter_mem near (o.mem_nhds (sub x m).1))
  lift g to 𝔾 using mg
  obtain ⟨θ, swap⟩ := exists_swap_const c fun x : ι × Option α => shift M g (z x.1 x.2)
  choose θ' near using fun r => moves r g (inside a) c θ ((apart.apply r).symm.apply r).symm fun i => swap (r, i)
  refine ⟨U, nhds, ⟨⟨fun r => shift M g (N r) * θ⁻¹.1.1, fun r l => (θ' r l).1.1 * shift M g (Diagonal.mono M (D r • u l) * s r l) * (θ' r l)⁻¹.1.1,
    fun r => mul_const_mem (shift_mem _ (mN r)) θ⁻¹.1.2, fun r => ((uN r).map _).mul (θ⁻¹.isUnit.map (consts M.X.Lim).subtype), fun r => ?_⟩, g, θ⟩, b,
      fun z => (near z.1 z.2.1 z.2.2).mono le_rfl (by linarith)⟩
  have unit (θ : (consts M.X.Lim)ˣ) : IsUnit θ.1.1 := θ.isUnit.map (consts M.X.Lim).subtype
  have := (onto _ (mD r) _ (low r) (fun l => (θ' r l).1.1 * s r l * (θ' r l)⁻¹.1.1) fun l => ⟨mul_const_mem (const_mul_mem (θ' r l).1.2 (ms r l).1) (θ' r l)⁻¹.1.2,
    by rw [rank_mul_unit (unit _), rank_unit_mul (unit _)]; exact (ms r l).2⟩).shift g
  simpa only [mul_assoc, ((isScalar_mono (M := M) _).commute (θ' r _).1.1).left_comm, map_mul (shift M g), shift_const] using this

end FormsAsCovers.Blur.ModuleRanks.Layer
