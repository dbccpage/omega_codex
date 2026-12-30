import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Wronskians.Monomials
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Wronskians.BoxJets

noncomputable section

namespace SteinbergRankThree.Lam.Wronskian
open Maass Half Finset Filter Topology Function
open scoped NNReal

variable [Datum] {σ : Scale} {J : Type} [Fintype J] [DecidableEq J] {𝕜 : Coef} {y : Hs} {n : ℕ}

def reading (y : Hs) (e : J → Jet Hs n) : Option J → (Hs → Cl) → Hs → Cl
  | none, g => g
  | some j, g => fun _ => jetOf n y g (e j)

def subst (y : Hs) (Q : (J → Jet Hs n) → (J → Hs) → Cl) (f : (Option J → Hs) → Cl) : (Option J → Hs) → Cl :=
  ∑ e, onFactors (reading y e) f * fun z => Q e fun j => z j

omit [Fintype J] [DecidableEq J] in
theorem isLinear_reading_of_ge (k : 𝕜.Has y) (e : J → Jet Hs n) (a) (𝕜' : Coef) (l : 𝕜' ≥ 𝕜) : IsLinear 𝕜' (reading y e a) := by
  cases a
  · exact .id
  refine ⟨fun h => isFn_const (h.coeff_mem (fun v => l (k v)) _), fun a b => ?_, fun {c f} m h => ?_⟩ <;> ext
  · simp [reading, jetOf, a.taylor_add b]
  · simp [reading, jetOf, show c • f = (fun _ => c) * f from rfl, (isFn_const m).taylor_mul h]

theorem isLinear_onFactors_reading (k : 𝕜.Has y) (e : J → Jet Hs n) : IsLinear 𝕜 (onFactors (reading y e)) := by
  unfold onFactors
  induction univ.toList (α := Option J) with
  | nil => exact .id
  | cons a l h => exact (isLinear_onFactor (P := fun _ => Hs) (isLinear_reading_of_ge k e a) le_rfl).comp h

theorem subst_outer (Q : (J → Jet Hs n) → _) {f : Option J → Hs → Cl} (h : ∀ a, IsFn 𝕜 (f a)) :
    subst y Q (outer f) = fun z => (∑ e, (∏ j : J, jetOf n y (f j) (e j)) * Q e fun j => z j) * f none (z none) := by
  obtain ⟨𝕜, k⟩ := (Coef.eventually_has y).exists
  ext z
  simp only [subst, onFactors_outer (isLinear_reading_of_ge k _) h, Finset.sum_apply, sum_mul]
  congr! 1; simp [outer, reading]; ring

theorem nnnorm_onFactors_reading_le (m : y ∈ region Hs 0) (e : J → Jet Hs n) {f : (Option J → Hs) → Cl} (h : IsFn 𝕜 f) {B} (z : Option J → Hs)
    (l : ∀ x : Option J → Hs, x none = z none → (∀ j : J, x j ∈ region Hs 0) → ‖f x‖₊ ≤ B) :
    ‖onFactors (reading y e) f z‖₊ ≤ (ℓ ^ Fintype.card (Option J)) ^ (n + 1) * B := by
  obtain ⟨𝕜, k⟩ := (Coef.eventually_has y).exists
  refine (onFactors_le (isLinear_reading_of_ge k e) (Y := (·.elim {z none} fun _ => region Hs 0)) (Z := fun a => {z a}) (C := fun _ => ℓ ^ n) ?_
    ⟨h, fun x m => l x (m none trivial) fun j => m j trivial⟩ fun _ => rfl).trans_eq (by rw [prod_const, card_univ]; ring)
  rintro (_ | j) 𝕜 f b x r
  · exact (b.2 x r).trans (one_le_pow₀ one_lt_ell.le)
  have l : (ℓ : ℝ≥0)⁻¹ * height y < 1 := mul_height_lt m (by simpa using inv_lt_one_of_one_lt₀ one_lt_ell)
  have c := (b.1.cauchy l (B := 1)).1 (fun y k => b.2 y (disc_subset_region m l k)) (e j).1
  rw [inv_pow, mul_inv_le_iff₀ (pow_pos ell_pos _), one_mul] at c
  exact c.trans (pow_le_pow_right₀ one_lt_ell.le (e j).2.le)

variable (σ J) in
structure Slow (t q h : ℝ) where
  pos : 0 < t
  y : Hs
  mem : y ∈ region Hs 0
  𝕜 : Coef
  has : 𝕜.Has y
  Q (i : σ) : (J → Jet Hs (expo t i)) → (J → Hs) → Cl
  rows : ∀ᶠ i in σ.𝒰, Rows 𝕜 y (expo (t / 3) i) (expo q i) h (Q i)

variable {t q h : ℝ}

omit [Datum] in
theorem eventually_exponent_eq_three_mul (t : ℝ) : ∀ᶠ i : σ in σ.𝒰, expo t i = 3 * expo (t / 3) i := by simpa [mul_div_cancel₀] using eventually_exponent_nat_mul (σ := σ) 3 (t / 3)

variable (σ) in
theorem eventually_slow (H : Casimir.HasRows) (p : 0 < h) : ∀ᶠ m : ℕ in atTop, ∀ t > 0, Nonempty (Slow σ (Fin m) t (h * m * t) h) := by
  obtain ⟨M, H⟩ := H h p
  obtain ⟨y, r⟩ := exists_vertex
  obtain ⟨𝕜, k⟩ := (Coef.eventually_has y).exists
  filter_upwards [eventually_ge_atTop M, eventually_gt_atTop 0] with m l o t u
  have v : 0 < h * m * t := by positivity
  suffices _ from let ⟨Q, e⟩ := Filter.skolem.1 this; ⟨u, y, r, 𝕜, k, Q, e⟩
  filter_upwards [((tendsto_exponent_div u.le).const_mul (h * m)).eventually_lt ((tendsto_exponent_div v.le).const_mul 3) (by linarith), eventually_exponent_eq_three_mul t] with i a e
  obtain ⟨A, c, s⟩ := H (Fin m) (by simpa) (expo t i) _ fun _ => le_rfl
  rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff_of_pos_right (mod_cast σ.N_pos i)] at a
  exact exists_rows p.le c s (by simpa using a.le) e r k

omit [DecidableEq J] in
theorem isWeight_growth {H : Type} [TopologicalSpace H] [MeasurableSpace H] (r q) :
    IsWeight fun (i : σ) (_ : H) (z : Option J → Hs) => growth (expo r i) (expo q i) (z none) fun j : J => z j := by
  have b {R} {z : Option J → Hs} (m : z ∈ region _ R) (a) := mem_region_iff_height.1 (mem_region_pi.1 m a)
  refine .mul (.power (.of_bounded fun R => ⟨_, fun z m => b m _⟩) (.expo q)) <| .prod fun j _ =>
    .power (.of_bounded fun R => ⟨((ℓ ^ R * ℓ ^ R) ^ 2) ^ 3 * (ℓ ^ R) ^ 3, fun z m => ?_⟩) (.expo r)
  grw [div_eq_mul_inv, inv_canon_le, spread_le_height, b m none, b m j]

namespace Slow
variable (S : Slow σ J t q h)

def op (i : σ) := subst S.y (S.Q i)

theorem op_mem : ∃ c, ∀ᶠ i in σ.𝒰, ∀ 𝕜 ≥ S.𝕜, ∀ R (ρ : Hs → ℝ≥0) (f : (Option J → Hs) → Cl), IsFn 𝕜 f →
    (∀ z ∈ region (Option J → Hs) R, (∀ j : J, z j ∈ region Hs 0) → ‖f z‖₊ ≤ ρ (z none)) → S.op i f ∈
      (Sec 𝕜 (region _ R) fun z => size c i * ρ (z none)) *
        Sec 𝕜 (region _ R) fun z : Option J → Hs => growth (expo (t / 3) i) (expo q i) (z none) fun j : J => z j := by
  refine (((IsCount.expo (σ := σ) t).add (.const 1)).pow_le_size (ℓ ^ Fintype.card (Option J))).imp fun c l => ?_
  filter_upwards [l, S.rows] with i l r 𝕜 k R ρ f a b
  refine sum_mem fun e _ => Submodule.mul_mem_mul ⟨(isLinear_onFactors_reading (fun v => k (S.has v)) e).isFn a, fun z m => ?_⟩
    ⟨((r.mem e S.y).1.mono k).comp (isFn_pi fun _ => isFn_apply _), fun z _ => (r.mem e _).2 _ trivial⟩
  refine (nnnorm_onFactors_reading_le S.mem e a z fun x e o => e ▸ b x (mem_region_pi.2 ?_) o).trans (mul_le_mul_left l _)
  exact Option.rec (e ▸ mem_region_pi.1 m _) fun j => region_mono R.zero_le (o j)

theorem isOper : IsOper S.op where
  linear := ⟨S.𝕜, S.rows.mono fun i r 𝕜 k => by
    have l := isLinear_onFactors_reading (J := J) (n := expo t i) fun v => k (S.has v)
    refine ⟨fun a => ?_, fun a b => by simp [op, subst, (l _).add a b, add_mul, sum_add_distrib], fun a b => by simp [op, subst, (l _).smul a b, smul_sum]⟩
    rw [op, subst, sum_fn]
    exact .sum fun e _ => ((l e).isFn a).mul (((r.mem e S.y).1.mono k).comp (isFn_pi fun _ => isFn_apply _))⟩
  le R := by
    obtain ⟨c, k⟩ := S.op_mem
    obtain ⟨u, l⟩ := (isWeight_growth (σ := σ) (J := J) (t / 3) q).le R ()
    refine ⟨R, c + u, ?_⟩
    filter_upwards [k, l] with i k l 𝕜 f a z m
    grw [(Submodule.mul_le.2 (fun _ a _ b => mul_mem_Sec a b) (k (𝕜 ⊔ S.𝕜) le_sup_right R 1 f (a.1.mono le_sup_left) fun z m _ => a.2 z m)).2 z m,
      Pi.mul_apply, l z m]
    simp [size_add]

theorem rankLe {s : ℝ} (p : 0 ≤ s) :
    RankLe (fun i f => taylorBox (fun _ => S.y) (·.elim s fun _ => t) i (f - S.op i f)) (s ^ 2 / 2 * (h * (t ^ 2 / 2) ^ Fintype.card J)) := by
  classical
  intro r l
  obtain ⟨_, U, _, b, c, u⟩ := (isProjection_hs (σ := σ) p S.y).basis
  have d := tendsto_card_jet (σ := σ) (P := Hs) (n := fun i => expo t i + 1)
    (by simpa [add_div] using (tendsto_exponent_div S.pos.le).add (tendsto_inv_atTop_nhds_zero_nat.comp σ.tendsto_N)) S.pos
  filter_upwards [eventually_ge_atTop S.𝕜, S.isOper.eventually, (isOper_taylorBox (σ := σ) (fun _ : Option J => S.y) (·.elim s fun _ => t)).eventually]
    with 𝕜 k o T
  filter_upwards [S.rows, o.1, T.1, u, taylorBox_outer (fun _ : Option J => S.y) (·.elim s fun _ => t),
    (c.mul ((d.pow (Fintype.card J)).const_mul h)).eventually_le_const (u := r) (by simpa using l)] with i r o T u E l
  obtain ⟨B, c, fn, m⟩ := r.bad
  let C : Finset ((Option J → Hs) → Cl) := (univ ×ˢ B).image fun (p : U i × (J → Hs → Cl)) (z : Option J → Hs) => b i p.1 (z none) * ∏ j : J, taylorPoly (expo t i) S.y (p.2 j) (z j)
  refine ⟨C, ?_, fun f a => ?_⟩
  · have : (0 : ℝ) < σ.N i := mod_cast σ.N_pos i
    grw [card_image_le, ← l, card_product, Nat.cast_mul, c]
    simp [Var, div_pow]; field_simp; ring_nf; rfl
  generalize taylorBox (fun _ : Option J => S.y) _ i = X at T E ⊢
  let P (f) := IsFn 𝕜 f ∧ X f ∈ Submodule.span Cl (C : Set ((Option J → Hs) → Cl))
  have zero : P 0 := ⟨isFn_zero, by simp [T.zero]⟩
  have add (f g) (a : P f) (b : P g) : P (f + g) := ⟨a.1.add b.1, T.add a.1 b.1 ▸ add_mem a.2 b.2⟩
  have smul {c f} (m : c ∈ 𝕜) (a : P f) : P (c • f) := ⟨(isFn_const m).mul a.1, T.smul m a.1 ▸ Submodule.smul_mem _ _ a.2⟩
  suffices P (f - S.op i f) from this.2
  refine outer_induction (f := f) a (fun c n f a => ?_) fun f g a b p q => by rw [o.add a b, add_sub_add_comm]; exact add _ _ p q
  replace a (j) := (a j).mono (bot_le (a := 𝕜))
  rw [o.smul n (isFn_outer a), ← smul_sub]
  have bad (w) (m : w ∈ Submodule.span S.𝕜.int (outer '' (B : Set (J → Hs → Cl)))) : P fun z => f none (z none) * w fun j => z j := by
    induction m using Submodule.span_induction with
    | zero => simpa using! zero
    | add _ _ _ _ p q => simpa [mul_add] using! add _ _ p q
    | smul c _ _ p => simpa [Subring.smul_def, mul_left_comm _ c.1] using! smul (k c.2.1) p
    | mem _ m =>
      obtain ⟨w, m, rfl⟩ := m
      have a : ∀ a : Option J, IsFn 𝕜 (a.elim (f none) w) := Option.rec (a _) fun j => (fn w m j).mono bot_le
      convert_to P (outer fun a : Option J => a.elim (f none) w)
      · ext; simp [outer]
      obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (u.2.2 _ (f none) (a none))
      refine ⟨isFn_outer a, ?_⟩
      convert sum_mem (t := univ) fun v _ => (Submodule.span Cl (C : Set ((Option J → Hs) → Cl))).smul_mem (c v) (Submodule.subset_span (mem_image_of_mem _ (mk_mem_product (mem_univ v) m)))
      ext; simp [E _ _ a, outer, ← e, sum_mul, mul_assoc]
  let g (a : Option J) := a.elim (f none) fun j => taylorPoly (expo t i) S.y (f j)
  have y : 𝕜.Has S.y := fun v => k (S.has v)
  have a' : ∀ a, IsFn 𝕜 (g a) := Option.rec (a _) fun j => (isLinear_taylorPoly y _).isFn (a _)
  have tail : P (outer f - outer g) := ⟨(isFn_outer a).sub (isFn_outer a'), by
    convert zero_mem (Submodule.span Cl (C : Set ((Option J → Hs) → Cl)))
    ext; simp [T.sub (isFn_outer a) (isFn_outer a'), E _ _ a, E _ _ a', outer, g]⟩
  convert smul n (add _ _ tail (sum_induction (s := univ) _ P add zero fun e _ => smul (prod_mem (t := univ) fun (j : J) _ => (a j).coeff_mem y (e j).1) (bad _ (m e)))) using 2
  ext z
  simp only [op, subst_outer _ a]
  simp [outer, g, taylorPoly, prod_univ_sum, prod_mul_distrib, mul_sub, mul_left_comm _ (f none _), ← mul_sum, jetOf, mul_comm _ (f none _)]

end Slow
end SteinbergRankThree.Lam.Wronskian
