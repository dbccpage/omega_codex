import Gln.GaussianModel.SteinbergRankThree.Line.Dilation.Embeddings
import Gln.GaussianModel.SteinbergRankThree.Line.Dilation.FrameLimits

noncomputable section
namespace SteinbergRankThree.Line.Stretch
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Motives Maass Maass.Legs Maass.Legs.Exact Filter Topology Finset

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L L' : Lin} [World L] [World L'] {𝒯 : Ultrafilter ℕ} {e : ℕ → ℕ+}
  (Λ : ModelUltralimit 𝒯 (fun _ => L) (fun t => e t) L') (W : AllFields τ L) (j : F →+* Qbar) (u : Dial L) (X : Marked F L) {s D D' : ℝ} {a : F} {R : Set Site}

local notation "𝓜" => Wide.toMatrices (AllFields.wide W j)
local notation "𝓜'" => Wide.toMatrices (AllFields.wide (AllFields.stretch Λ fun _ => W) j)

@[simps] def marked : Marked F L' := ⟨fun a => const Λ (X a), by simpa using X.finite, fun a => neutral_const Λ (X.neutral a)⟩

@[simp] theorem support_marked : (marked Λ X).support = X.support := by ext; simp
@[simp] theorem mean_marked : (marked Λ X).mean = X.mean := by simp [Marked.mean]

@[simps sites] def dial : Dial L' :=
  ⟨u.image (const Λ).toEmb, u.uniform, fun V => neutral_const Λ (u.neutral V), u.sites, u.countable, fun V => (const Λ).on (u.on V)⟩

theorem exists_sols (s) {w : ℝ} (p : 0 < w) (c : R.Countable) (o : ∀ b, On R (X b)) : ∃ (T' : Polys 𝓜') (T : ℕ → Polys 𝓜), T'.width = w ∧ Disjoint R T'.sites ∧
    (∀ t, (T t).width = e t * w) ∧ (∀ t, Disjoint R (T t).sites) ∧ ∀ D, Λ.To (fun t => (T t).low (e t * D)) (T'.low D) ∧
      Λ.To (fun t => (T t).sols X (e t * s) ⊓ (T t).low (e t * D)) (T'.sols (marked Λ X) s ⊓ T'.low D) ∧
      ∀ a η, Λ.To (fun t => (T t).jets X (e t * s) a (e t * η) (e t * D)) (T'.jets (marked Λ X) s a η D) := by
  obtain ⟨T', T, w', d', width, d, cut⟩ := exists_frames Λ W j p c
  have image a η {Y Y'} (h : Λ.To Y Y') : Λ.To (fun t => ((T t).cut a (e t * η)).image (Y t)) ((T'.cut a η).image Y') :=
    ((h.comap _).inf (cut a η)).map _
  have ker a : Λ.To (fun t => ((T t).cut a (e t * s)).ker) (T'.cut a s).ker := ((Λ.to_bot.comap _).inf (cut a s)).map _
  have low D : Λ.To (fun t => (T t).low (e t * D)) (T'.low D) := image 0 D Λ.to_top
  have whole : Λ.To (fun t => (T t).whole) T'.whole := by simpa only [← Polys.low_width, width, w'] using low w
  have sols : Λ.To (fun t => (T t).sols X (e t * s)) (T'.sols (marked Λ X) s) := by
    simp only [Polys.sols, Polys.K_zero, Polys.K_single, support_marked]
    exact whole.inf (.finsetInf fun a _ => (whole.inf (ker a)).sup (to_const ..))
  exact ⟨T', T, w', d', width, d, fun D => ⟨low D, sols.inf (low D), fun a η => image a η (sols.inf (low D))⟩⟩

theorem tendsto_count (s D : ℝ) : Tendsto (fun t => count 𝓜 X (e t * s) (e t * D) / e t) 𝒯 (𝓝 (count 𝓜' (marked Λ X) s D)) := by
  have q t : (0 : ℝ) < e t := mod_cast (e t).2
  obtain p | p := le_or_gt D 0
  · simp only [count_of_nonpos p, count_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (q _).le p), zero_div, tendsto_const_nhds]
  obtain ⟨R, -, c, o⟩ := X.exists_on (R := .univ) (by simp)
  obtain ⟨T', T, w', d', w, d, h⟩ := exists_sols Λ W j X s p c o
  convert ((h D).2.1.tendsto_rk.div (h D).1.tendsto_rk (by rw [T'.rk_low p.le w'.ge]; exact (mul_pos T'.unit_pos p).ne')).mul_const D using 2 with t
  · have := (T t).unit_pos; have := q t
    rw [Pi.div_apply, rk_sols_low _ (fun b => On.compl (o b) (d t).symm) (by positivity) (w t).ge, (T t).rk_low (by positivity) (w t).ge]; field_simp
  · have := T'.unit_pos
    rw [rk_sols_low _ (fun b => (const Λ).on (On.compl (o b) d'.symm)) p.le w'.ge, T'.rk_low p.le w'.ge]; field_simp

theorem exists_le_step (s) (top : X a = ⊤) (p : 0 ≤ D) (l : D < D') :
    ∃ Y, Λ.To Y (step 𝓜' (marked Λ X) s a D) ∧ ∀ t, Y t ≤ step 𝓜 X (e t * s) a (e t * D') := by
  obtain ⟨Y, S, lim, c', o'⟩ := Λ.exists_to_on (step 𝓜' (marked Λ X) s a D)
  obtain ⟨R, -, c, o⟩ := X.exists_on (R := .univ) (by simp)
  replace o b : On (R ∪ S) (X b) := On.mono (o b) Set.subset_union_left
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt (sub_pos.2 l) (2 * #X.support + 2)
  set E := D + (#X.support + 2) * η with hE
  have n := mul_nonneg (#X.support).cast_nonneg pη.le
  obtain ⟨T', T, w', d', w, d, h⟩ := exists_sols Λ W j X s (w := E) (by positivity) (c.union c') o
  have pos : 0 < rk (T'.low η) := by rw [T'.rk_low pη.le (by linarith)]; exact mul_pos T'.unit_pos pη
  have key := (((lim.inf (h η).1).le_iff ((h E).2.2 a η)).1
    (step_le_jets T' (fun b => (const Λ).on (On.compl (o b) d'.symm)) (by simpa) pη.le (by rw [support_marked]; linarith) w'.ge)).div (h η).1.tendsto_rk pos.ne'
  refine ⟨fun t => Y t ⊓ step 𝓜 X (e t * s) a (e t * D'), lim.congr_dist ?_, fun _ => inf_le_right⟩
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) (((h η).1.tendsto_rk.eventually_const_lt pos).mono fun t pos => ?_) (zero_div (G₀ := ℝ) _ ▸ key)
  have q : (0 : ℝ) < e t := mod_cast (e t).2
  have off {Z : L.Sub Unit} (o : On (R ∪ S) Z) : Indep Z ((T t).low (e t * η)) := (On.indep_compl ((T t).on_low _) (On.compl o (d t).symm)).symm
  have := excess_inf_pow₃ (off (On.mono (o' t) Set.subset_union_right)) (off (Z := step 𝓜 X (e t * s) a (e t * D')) (Exact.on_step o))
  rw [Pi.div_apply, le_div_iff₀ pos, dist_eq_excess_add_excess, excess_eq_zero₂.2 inf_le_left, zero_add, excess_eq_rank_sub_rank_inf₂, inf_left_idem, ← excess_eq_rank_sub_rank_inf₂, ← this]
  simp only [Lin.Sub.pow_unit]; gcongr exc _ ?_
  exact le_inf (jets_le_step _ (fun b => On.compl (o b) (d t).symm) top (by positivity) (by positivity) (by nlinarith)) (jets_le_low _)

theorem tendsto_excess_stack {A : ℕ → ℝ → L.Sub Unit} {B : ℝ → L'.Sub Unit} {V Y : ℕ → L.Sub Unit} {V'} (h : ∀ t, u.HasIntegral (A t) (V t))
    (h' : (dial Λ u).HasIntegral B V') (a : ∀ t, Monotone (A t)) (b : Monotone B) (l : ∀ x y, 0 ≤ x → x < y → ∃ Y, Λ.To Y (B x) ∧ ∀ t, Y t ≤ A t y)
    (lim : Λ.To Y V') : Tendsto (fun t => exc (Y t) (V t)) 𝒯 (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ n => .of_forall fun _ => n.trans_le (exc_nonneg ..), fun ε p => ?_⟩
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt p 3
  choose Z near' le using fun k : ℕ => l (k * η) (k * η + η) (by positivity) (by linarith)
  have stair {K : Lin} [World K] (v : Dial K) {C : ℝ → K.Sub Unit} {S} (h : v.HasIntegral C S) (y : ℝ) :
      v.HasIntegral (fun x => if y < x then C x else ⊥) (S ⊓ v.event (.Ioi y)) := by
    convert h.inf (v.hasIntegral_event (V := .Ioi y) measurableSet_Ioi) using 2 with x
    exacts [by by_cases l : y < x <;> simp [l], by simp]
  have near := (dial Λ u).uniform.excess_le_of_shift_of_monotone (ε := 3 * η) h'
    (.finsetSup (s := Iic ⌈1 / η⌉₊) (A := fun x k => if k * η + η < x then B (k * η) else ⊥) fun k _ => stair _ (Label.hasIntegral_const (h'.apart _)) _)
    (fun x y l => sup_mono_fun fun k _ => by split_ifs <;> first | linarith | simp) (by positivity) le_rfl fun x z one => by
      refine (excess_eq_zero₂.2 (le_sup_of_le (b := ⌈x / η⌉₊) (mem_Iic.2 (by gcongr; linarith)) ?_)).le
      have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_pos z p).le) p
      rw [add_mul, div_mul_cancel₀ _ p.ne'] at this
      rw [ite_eq_left (by linarith)]; exact b ((div_le_iff₀ p).1 (Nat.le_ceil _))
  refine ((lim.tendsto_excess₂ (.finsetSup fun k _ => (near' k).inf (to_const Λ (u.event (.Ioi (k * η + η)))))).eventually_lt_const
    (near.trans_lt (c := ε) (by simpa))).mono fun t => lt_of_le_of_lt ?_
  gcongr exc _ ?_
  refine Finset.sup_le fun k _ => (inf_le_inf_right _ (le k t)).trans ((stair u (Label.hasIntegral_const ((h t).apart _)) _).le (h t) fun x => ?_)
  split_ifs with l; exacts [a t l.le, bot_le]

theorem to_value (p : 0 < s) (top : X a = ⊤) (o : ∀ b, On u.sitesᶜ (X b)) :
    Λ.To (fun t => value 𝓜 u X (e t * s) a) (value 𝓜' (dial Λ u) (marked Λ X) s a) := by
  have q t : (0 : ℝ) < e t := mod_cast (e t).2
  have o' b : On (dial Λ u).sitesᶜ (marked Λ X b) := (const Λ).on (o b)
  obtain ⟨Y, lim⟩ := Λ.exists_to (value 𝓜' (dial Λ u) (marked Λ X) s a)
  have small := tendsto_excess_stack Λ u (fun t => hasIntegral_value 𝓜 u a o (mul_pos (q t) p)) (hasIntegral_value 𝓜' _ a o' p)
    (fun t _ _ l => step_mono (by have := q t; gcongr)) (fun _ _ l => step_mono (by gcongr)) (fun x y z l => by
      obtain n | n := (#X.support).eq_zero_or_pos
      · exact ⟨_, by simpa [n, step_of_nonpos] using Λ.to_bot, fun _ => bot_le⟩
      exact (exists_le_step Λ W j X s (D' := y * (s * #X.support)) (D := x * (s * #(marked Λ X).support)) top (by positivity)
        (by rw [support_marked]; gcongr)).imp fun _ h =>
        ⟨h.1, fun t => (h.2 t).trans (step_mono (by linarith))⟩) lim
  have ranks := lim.tendsto_rk
  rw [rk_value _ o' p (by simpa), mean_marked] at ranks
  refine lim.congr_dist ?_
  convert (small.const_mul 2).add (ranks.const_sub X.mean) using 2 with t
  · rw [dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm, rk_value u o (mul_pos (q t) p) top]; ring
  · simp

end SteinbergRankThree.Line.Stretch
