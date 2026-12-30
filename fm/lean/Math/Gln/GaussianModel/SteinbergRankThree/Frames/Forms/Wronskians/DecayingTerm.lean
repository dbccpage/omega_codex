import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Wronskians.Kernel
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Wronskians.Surjectivity
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Extension.ExtensionTheorem
import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.FundamentalSet

noncomputable section

namespace SteinbergRankThree.Lam.Wronskian
open GaussianFoundations Maass RankTwoForms Half Filter Finset Extension
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {J : Type} [Fintype J] {t q h u w : ℝ} {Δ : Set (GL (Fin 3) ℚ_[ℓ])}

def rootPeak₂ (q : ℝ) (i : σ) (z : Option J → Hs) : Cl := decayingWeightFunction (z none) ^ (6 * expo q i)

theorem isMult_damper (q) : IsMult (rootPeak₂ (σ := σ) (J := J) q) := by unfold rootPeak₂; ordinary

theorem isMult_inv_damper (q) : IsMult (rootPeak₂ (σ := σ) (J := J) q)⁻¹ := by 
  change IsMult fun i z => (rootPeak₂ q i z)⁻¹
  simp only [rootPeak₂, ← inv_pow]
  exact ((show IsFn ⊥ fun z => (decayingWeightFunction z)⁻¹ by is_fn).isMult_pow ((IsCount.expo q).const_mul 6)).comp (isFn_apply (𝕜 := ⊥) none)

theorem height_le_star (z : Option J → Hs) : height z ≤ height (z none) * ∏ j : J, spread (z none) (z j) := by
  have l : 1 ≤ ∏ j : J, spread (z none) (z j) := one_le_prod fun _ _ => one_le_spread ..
  refine height_pi_le.2 ⟨one_le_mul (one_le_height _) l, Option.rec (le_mul_of_one_le_right' l) fun j => ?_⟩
  grw [height_le_spread (z none) (z j), mul_comm, ← single_le_prod (f := fun j : J => spread (z none) (z j)) (fun _ _ => one_le_spread ..) (mem_univ j)]

def termWeight (Δ : Set (GL (Fin 3) ℚ_[ℓ])) (c t q u w : ℝ) (i : σ) (z : Option J → Hs) : ℝ≥0 :=
  size c i * ‖rootPeak₂ q i z‖₊ * moved 1 Δ none (univ.map .some) (2 * t) u (fun _ => w + t / 3) i z *
    growth (expo (t / 3) i) (expo q i) (z none) fun j : J => z j

theorem isNef_rootPeak₂ (q) : IsNef fun (i : σ) (_ : Option J → G) (z : Option J → Hs) => ‖rootPeak₂ q i z‖₊ := by simp only [rootPeak₂, nnnorm_pow]; ordinary

theorem decays_termWeight (c) (T : 0 < t) (p : 0 < q) (U : 0 ≤ u) (W : 0 ≤ w) :
    (bundle fun a : Option J => a.elim (u + 12 * q) fun _ => w).Decays fun (i : σ) (_ : Option J → G) => termWeight Δ c t q u w i := by
  refine decays_bundle ((((IsMetric.size c).1.mul (isNef_rootPeak₂ q).1).mul (isWeight_moved ..)).mul (isWeight_growth ..)) (lt_min p T)
    (c + ∑ _ : J, extensionWidthCost 1 * (2 * t)) ?_
  filter_upwards [scaledExponent_mono (min_le_left q t), scaledExponent_mono (min_le_right q t), scaledExponent_add U (t := 12 * q) (by positivity), eventually_exponent_nat_mul 12 q, eventually_exponent_nat_mul 2 t,
    scaledExponent_add W (t := t / 3) (by positivity), eventually_exponent_eq_three_mul t] with i l l' e₁ e₂ e₃ e₄ e₅ z
  push_cast at e₂ e₃
  have H : height z ^ expo (min q t) i ≤ height (z none) ^ expo q i * ∏ j : J, spread (z none) (z j) ^ expo t i := by
    grw [height_le_star z, mul_pow, ← prod_pow]; gcongr <;> simp
  have B (x y : Hs) : size (extensionWidthCost 1 * (2 * t)) i * canon y ^ expo (w + t / 3) i * (otherGap Δ x y / spread x y ^ 1) ^ expo (2 * t) i *
      (spread x y ^ 3 / canon y) ^ expo (t / 3) i * spread x y ^ expo t i ≤ size (extensionWidthCost 1 * (2 * t)) i * canon y ^ expo w i := by
    have := canon_pos y; have := spread_pos x y
    grw [otherGap_le_one]; apply le_of_eq
    simp only [e₃, e₄, e₅, div_pow]; field_simp; ring
  have := mul_le_mul_right (mul_le_mul' (spike_mul_height (z none) (m := 6 * expo q i) (n := 2 * expo q i) (by omega))
    (prod_le_prod (s := univ) fun (j : J) _ => B (z none) (z j))) (size c i * canon (z none) ^ expo u i)
  grw [H]
  refine le_trans (le_of_eq ?_) (this.trans_eq ?_)
  · simp only [termWeight, moved, growth, rootPeak₂, nnnorm_pow, prod_map, prod_mul_distrib, Function.Embedding.some_apply]; ring
  · simp only [size_add, size_sum, Fintype.prod_option, Option.elim, e₁, e₂, prod_mul_distrib]; ring

variable [DecidableEq J] {L : Label K (Option J → Hs) (Option J → Γ) (Option J → G)} {s F : L.Fun}

theorem lifts_of_le {c} (D : Distant Δ) (f : L.Le F fun i _ => termWeight Δ c t q u w i)
    (e : ((univ.map .some).toList.map fun b => L.along b (· none) (2 * t)).prod (F - s) = 0) : Lifts Δ t s F where
  same {τ} y i := by
    rw [← sub_eq_zero, ← map_sub, ← mul_prod_eq (x := box L.toCuts _ τ) (f := fun b => L.along b (· none) (2 * t)) (l := (univ.map .some).toList),
      Module.End.mul_apply, e, map_zero]
    intro b m
    simpa only [one_smul] using box_mul_graph (L := L.toCuts) (y := fun _ => y) (a := none) (b := b) (by rintro rfl; simp at m) (one_smul ..)
      (fun a => (i a).1) (u := 2 * t) (by linarith [(i none).2, (i b).2])
  other j i m e := by
    have := D.along_eq_zero (Option.some_ne_none j).symm (mem_map_of_mem .some (mem_univ j)) m
      (((IsMetric.size c).1.mul (isNef_rootPeak₂ q).1).mul (isWeight_growth (t / 3) q)) (f.mono fun _ => .of_forall fun _ _ _ _ _ => (mul_right_comm ..).le)
    rw [← box_mul_graph (Option.some_ne_none j).symm e (fun a => (i a).1) (u := 2 * t) (by linarith [(i none).2, (i j).2]), Module.End.mul_apply, this, map_zero]

theorem Slow.exists_term (S : Slow σ J t q h) (p : 0 < q) (D : Distant Δ) (hu : Fintype.card J * (extensionWidthCost 1 * (2 * t)) ≤ u) (hw : extensionWidthCost 1 * (2 * t) ≤ w)
    (m : s ∈ L.sections (bundle (·.elim (u + ∑ _ : J, (w + t / 3)) fun _ => w))) :
    ∃ F, L.Decays (bundle (·.elim (u + 12 * q) fun _ => w)) F ∧ Lifts Δ t (L.app S.op (L.mul (rootPeak₂ q) s)) F := by
  have T := S.pos
  have M := IsMetric.pi (P := fun _ => Hs) fun a : Option J => isMetric_metric (σ := σ) (a.elim (u + ∑ _ : J, (w + t / 3)) fun _ => w)
  obtain ⟨a, l⟩ := L.exists_le_of_mem m M (.pi fun _ => keeps_metric _)
  replace M := ((IsMetric.size a).mul M).1
  obtain ⟨b, k⟩ := S.op_mem
  obtain ⟨c, o⟩ := exists_int_ge (b + a)
  have V := decays_termWeight (σ := σ) (J := J) (Δ := Δ) c T p (hu.trans' (by positivity)) (hw.trans' (by positivity))
  have E := ((IsNef.size c).mul (isNef_rootPeak₂ (σ := σ) (J := J) q)).eventually_seq.mono fun 𝕜 n =>
    extends_star (k := 1) (a := none) (B := univ.map .some) (t := 2 * t) (u := u) (v := fun _ => w + t / 3) D (by simp) (by positivity) (by simpa)
      (fun _ _ => by linarith) (n · 1)
  conv at E => enter [1, 𝕜, 3]; rw [← toList_toFinset (univ.map _)]
  have := exists_labelled_mul (L := L.toCuts) (μ := fun i z => growth (expo (t / 3) i) (expo q i) (z none) fun j : J => z j)
    (ρ' := fun i z => ‖rootPeak₂ q i z‖₊ * (size a i * ∏ b : Option J, canon (z b) ^ expo (b.elim (u + ∑ _ : J, (w + t / 3)) fun _ => w) i)) (by simp) E
    ((isNef_rootPeak₂ q).1.mul M) V.1 (l.mul M (isMult_damper q)) S.isOper
  refine (this ?_).imp fun F h => ⟨L.decays_of_le h.1 V, lifts_of_le D h.1 h.2⟩
  refine (eventually_ge_atTop S.𝕜).mono fun 𝕜 l R => ⟨R, k.mono fun i k f m => ?_⟩
  have := k 𝕜 l R (fun z => ‖decayingWeightFunction z ^ (6 * expo q i)‖₊ * (size a i * canon z ^ expo (u + ∑ _ : J, (w + t / 3)) i)) f m.1 fun z r o => (m.2 z r).trans_eq (by
    simp only [Fintype.prod_option, Option.elim, canon_of_mem_region (o _), one_pow, prod_const_one, mul_one, rootPeak₂])
  refine SetLike.le_def.1 (mul_le_mul_left (Sec_mono le_rfl fun z _ => ?_) _) this
  grw [← o, size_add, sum_map, rootPeak₂]; exact le_of_eq (by ring)

end SteinbergRankThree.Lam.Wronskian
