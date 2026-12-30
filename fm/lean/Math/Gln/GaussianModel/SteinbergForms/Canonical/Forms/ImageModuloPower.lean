import Gln.GaussianModel.SteinbergForms.Canonical.Forms.LangtonFibres

noncomputable section
namespace SteinbergForms.Canonical.Forms
open GaussianFoundations RankTwoForms Filter Topology Finset Filling Lifting
open ValuedField hiding Lies Apart vol
open GaussianFoundations.Laurent (Lies lies_pi)
open Divisor (std hodge)

variable {m n W : ℕ}

section
variable {K : Lin} [Tensor K] [ValuedField K] {A : Nets (Fin 2) n} {S : Unit → A.Parts} {M N : Piece K S} (φ : M.Hom N)

theorem gap_eq {ι : Type} [Finite ι] (X Y : K.Mod ι) : Subquot.Measured.gap X Y = len X Y := rfl

def slice (θ : ℝ) : (N.R.map sub).Pair :=
  haveI s := M.lattice.stable.image (R' := N.R.map sub) (φ := (sub.onMap <| φ.app ·)) fun _ _ _ _ m h => φ.comm.map sub m h.1
  ⟨fun a => (φ.app a).act (lat (M.V a)) ⊓ lat (φ.image.V a), _, s.inf φ.image.lattice.stable, s.inf (φ.image.lattice.stable.twist |θ|),
    fun _ => inf_le_inf_left _ (twist_le _ (abs_nonneg _)), fun _ => Within.inf_inf .rfl (within_twist ..)⟩

variable {φ} (int : ∀ a, (φ.app a).act (lat (M.V a)) ≤ lat (φ.image.V a))
include int

theorem ranks_slice {θ} (p : 0 ≤ θ) (m : A.degrees.Block) : letI := m.left; letI := m.right; (slice φ θ).mod.ranks m =
    len ((blockMap fun i j => (N.R.act (m.src i) (m.tgt j) (m.entry i j)).comp (φ.app _)).act (.sigma fun i => lat (M.V (m.src i)))) (ball θ) := by
  let := m.left; let := m.right
  have top a : (slice φ θ).top a = _ := inf_of_le_left (int a)
  have le := Rep.Lattice.image_le (slice φ θ).upper m
  rw [Rep.Lattice.ranks_eq]
  refine (len_congr_right (Z := ball θ) (SetLike.ext fun z => and_congr_right fun h => ?_)).trans (congrArg (len · _) ?_)
  · rw [← sigma_ball]
    refine Lin.Sub.mem_sigma.trans (.trans (forall_congr' fun j => ?_) Lin.Sub.mem_sigma.symm)
    have k := Lin.Sub.mem_sigma.1 (le h) j
    exact (and_iff_right k.1).trans (by rw [abs_of_nonneg p]; dsimp only; rw [lat, Hom.map_inf, twist_sub, twist_ball, add_zero]; exact and_iff_right k.2.1)
  ext z; simp only [mem_act, Lin.Sub.mem_sigma, top]
  refine ⟨fun ⟨x, h, e⟩ => ?_, fun ⟨x, h, e⟩ => ⟨Sigma.uncurry fun i => sub.onMap (φ.app _) fun k => x ⟨i, k⟩, fun i => ⟨_, h i, rfl⟩,
    e ▸ by ext ⟨_, _⟩; simp [onMap_blockMap, Sigma.uncurry]⟩⟩
  choose y h k using h
  exact ⟨Sigma.uncurry y, h, e ▸ by ext ⟨_, _⟩; simp [onMap_blockMap, Sigma.uncurry, k]⟩

end

theorem exists_slices (n W U : ℕ) : ∃ V : ℕ, ∀ {K : Lin} [Tensor K] [ValuedField K] {A : Nets (Fin 2) n} {S : Unit → A.Parts} {ν} {F : Nets.Functional S ν W} {M N : Piece K S}
    {φ : M.Hom N} {ε}, F.IsLong → (∀ a, (φ.app a).act (lat (M.V a)) ≤ lat (φ.image.V a)) → V * φ.image.defect V < ε →
      ∀ᶠ θ in atTop, |F (slice φ θ).mod.ranks / θ - φ.image.number F| + A.defect U (slice φ θ).mod / θ < ε := by
  obtain ⟨V, iso⟩ := Nets.Adds.nearIso Unit (Fin 2) n (W ⊔ U)
  refine ⟨V + W, fun {K _ _ A S ν F M N φ ε} long int l => ?_⟩
  let L := φ.image.lattice
  have s θ := Rep.Pair.sends_one (P := slice φ θ) (Q := L.cut θ) (fun _ => inf_le_right) fun _ => inf_le_right
  have error a : Tendsto (fun θ => RamanujanBound.isoError ((s θ).hom.app a) / θ) atTop (𝓝 0) := by
    have := (L.tends.len a).sub (tendsto_len_twist (int a) (by within))
    rw [span_act, span_lat] at this
    convert this.congr' ((eventually_ge_atTop 0).mono fun θ p => ?_) using 2; simp [gap_eq]
    have top : (slice φ θ).top a = _ := inf_of_le_left (int a)
    have e : RamanujanBound.len ((slice φ θ).mod.obj a) = len ((slice φ θ).top a) (twist |θ| (lat (φ.image.V a))) := 
      len_congr_right (SetLike.ext fun _ => and_congr_right fun h => and_iff_right h.1)
    dsimp only; rw [RamanujanBound.isoError, RamanujanBound.len_kernel, RamanujanBound.len_cokernel, e, Rep.Pair.Sends.rank_hom, top]; simp [gap_eq, abs_of_nonneg p, sub_div]
  have t := (((L.tends.defect V).add (tendsto_finsetSum (Nets.window _ V) fun a _ => error a)).const_mul (V : ℝ)).add ((L.tends.defect W).const_mul (W : ℝ))
  filter_upwards [eventually_gt_atTop 0, t.eventually_lt_const (l.trans_le' (by
    rw [sum_const_zero, add_zero, Nat.cast_add, add_mul]; gcongr <;> exact Nets.defect_mono _ _ (by simp)))] with θ p k
  have i := div_le_div_of_nonneg_right (iso (F.valid.1.mono le_sup_left) (s θ).hom (N.adic.1.tors (θ := |θ|) fun _ =>
    (Hom.map_inf ..).trans_le (inf_le_inf_right _ (twist_le _ (abs_nonneg _)))) (N.adic.1.tors fun _ => le_rfl)) p.le
  grw [← show A.defect U _ ≤ A.defect (W ⊔ U) (slice φ θ).mod from Nets.defect_mono _ _ le_sup_right, add_div, mul_div_assoc, add_div, sum_div] at i
  grw [abs_sub_le _ (F (L.cut θ).mod.ranks / θ), abs_sub_comm _ (φ.image.number F), φ.image.abs_number_sub_le long p, ← sub_div, abs_div, abs_of_pos p]
  dsimp only [id] at k; linarith

namespace ChartWithDepth
variable [NeZero m] {τ} (C : ChartWithDepth m τ) {a b : Type} [Fintype a] [Fintype b]

theorem len_block {v : b → Width} {u : a → Width} {f : Matrix a b C.strict} (h : ∀ i j, C.IsForm (u i - v j) (f i j)) : letI := C.datum; ∀ {D : b → _} {E : a → _},
    (∀ j, D j = std _ (C.scaled (v j))) → (∀ i, E i = std _ (C.scaled (u i))) →
      len ((blockMap fun j i => C.Y.act (D j) (E i) (f i j)).act (.sigma fun j => lat (C.Y.frame (D j)))) (ball C.θ) = C.unit * C.strictLen.len v f := by
  let := C.datum
  intro D E d e; obtain rfl := funext d; obtain rfl := funext e
  obtain ⟨T, l⟩ := Finite.exists_le u
  have t {T} i j (l : u i ≤ T) := C.takes (v := v j) (u := T) (h i j).1 (lies_sub.1 (C.lies_strict.2 (h i j).2)) (by simpa)
  refine (Frames.len_targets (u := (C.scaled <| v ·)) (T := (C.scaled <| u ·)) (f := f.map Subtype.val) (.refl _) (t · · le_rfl) (C.scaled_mono <| l ·) fun z => ?_).symm.trans
    ((Frames.len_jets (f := f.map Subtype.val) (fun i j => t i j (l i)) le_rfl).trans (C.depth_eq (f := f) (v := v) fun i j => t i j (l i)))
  simp only [mem_act, Lin.Sub.mem_sigma, Frames.sections, C.Y.gauss_lattice, onMap_blockMap, funext_iff, Sigma.forall, blockMap_apply, Finset.sum_apply]
  exact ⟨fun ⟨_, h, e⟩ => ⟨_, h, (e · · |>.symm)⟩, fun ⟨x, h, e⟩ => ⟨Sigma.uncurry x, h, (e · · |>.symm)⟩⟩

variable [letI := C.datum; HasRationals C.K] {Z : C.Pt → Bool} {S : Set Site} {v w : Width}

theorem ranks_image : letI := C.datum; ∀ (G : Gauge C.Y Z S) (b : C.Y.Arrow S) (h : b.form ∈ C.integral w), b.source = C.div v → b.target = C.div (v + w) →
    (∀ a, (b.map a).act (lat (C.Y.frame _)) ≤ lat ((G.image b).V a)) ∧ ∀ x : G.A.degrees.Block, letI := x.left; letI := x.right
      Lies Sᶜ (fun i j => C.ofGerm (G.φ (x.entry i j))) ∧ (slice (G.hom b) C.θ).mod.ranks x =
        C.unit * C.formLen.len (fun i => v + C.steps.d (x.src i)) (.of fun j i => C.ofGerm (G.φ (x.entry i j)) * C.ofStrict ⟨_, _, h⟩) := by
  let := C.datum
  intro G b h source target
  have div v a : C.div v + hodge _ a = C.div (v + C.real (a ·)) := by
    change std _ (C.scaled v) + _ = std _ (C.scaled _); simp [hodge]
  have int a : (b.map a).act (lat (C.Y.frame _)) ≤ lat ((G.image b).V a) := le_inf ((act_mono _ inf_le_left).trans (act_sub ..).le) <| by
    have := C.Y.gauss.act_le (Fibre.integral_iff.2 <| show C.Y.Integral (b.target + hodge _ a - (b.source + hodge _ a)) b.form by
      rw [source, target, add_sub_add_right_eq_sub]; change C.Y.Integral (std _ (C.scaled _) - std _ (C.scaled _)) _; simpa using! h).vanishes b.off
    simp only [C.Y.gauss_lattice, twist_zero] at this; exact this.trans inf_le_right
  refine ⟨int, fun x => ?_⟩
  let := x.left; let := x.right
  choose f mem off e using fun i j => C.of_sec (S := S) (g := G.φ (x.entry i j)) (w := (fun k => (x.tgt j k : ℝ)) - fun k => (x.src i k : ℝ)) (by simpa [hodge] using G.mem_hom 0 (x.mem i j))
  have form j i : C.IsForm (v + w + C.real (x.tgt j ·) - (v + C.real (x.src i ·))) (f i j * ⟨_, _, h⟩).1 :=
    ⟨mul_form (mem i j) (y := ⟨_, _, h⟩) h (by rw [map_sub]; apply le_of_eq; abel), ((off i j).mono G.le).mul b.off⟩
  simp only [e, ofGerm_coe, ← C.ofStrict.map_mul]
  refine ⟨lies_pi.2 fun i => lies_pi.2 fun j => (lies_sub.1 (C.lies_strict.2 (off i j))).of fun _ e => congrArg C.ofStrict e, (ranks_slice int C.pos.le x).trans <| .trans ?_ <|
    (C.len_block (f := .of fun j i => f i j * ⟨_, _, h⟩) form (fun i => (congrArg (· + _) source).trans (div v (x.src i)))
      fun j => (congrArg (· + _) target).trans (div _ (x.tgt j))).trans (congrArg _ (C.len_ofStrict ..).symm)⟩
  congr 3; funext i j
  have k : C.Y.Acts (b.target + hodge _ (x.src i)) (b.target + hodge _ (x.tgt j)) (f i j) := ⟨by simpa [hodge] using (mem i j).1, (off i j).mono G.le⟩
  exact .trans (by rw [← Fibre.actGerm_coe k, ← e]) (k.act_mul (b.acts _)).symm

end ChartWithDepth
end SteinbergForms.Canonical.Forms
