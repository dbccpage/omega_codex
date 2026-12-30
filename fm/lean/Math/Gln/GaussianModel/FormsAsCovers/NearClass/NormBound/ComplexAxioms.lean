import Gln.GaussianModel.FormsAsCovers.NearClass.NormBound.Tame
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Main

noncomputable section
namespace FormsAsCovers.Near
open Tests Finset

open Sheaves in
theorem exists_lipschitz (C : ℕ) : ∃ A ≥ 0, ∀ {P} {T : Sheaves P} {u c χ} {n : ℕ}, T.C = C → T.Dom 1 u → 0 < n → T.IsTest (fun _ => True) c χ →
    ∀ M, n * |χ M - χ (T.twist ((n : ℝ)⁻¹ • u) M)| ≤ A * c * T.mass M := by
  obtain ⟨e, h⟩ := exists_power (∑ i ∈ range (2 * C), .X ^ i)
  refine ⟨(1 + 2 ^ C) ^ (e + 1), by positivity, fun {P T u c χ n} const d pos t M => ?_⟩
  have du : (n : ℝ)⁻¹ • u ∈ T.Div := T.Div.smul_mem _ d.div
  obtain ⟨s, hs⟩ : ∃ s, s = T.shift ((n : ℝ)⁻¹ • u) := ⟨_, rfl⟩
  have pow (j : ℕ) : s ^ j = T.shift ((j : ℝ) • (n : ℝ)⁻¹ • u) := by
    induction j with
    | zero => simp [shift_zero]
    | succ j i => rw [pow_succ, i, hs, ← shift_add (T.Div.smul_mem _ du) du]; simp [add_smul]
  have norm (j) (l : j ≤ n) : T.NormLE (1 - s ^ j) (1 + 2 ^ C) := by
    have := (normLE_const (T := T) 1).add ((normLE_const (-1)).mul
      (normLE_shift le_rfl (dom_smul (c := j * (n : ℝ)⁻¹) d (by positivity) (mul_inv_le_one_of_le₀ (mod_cast l) (by simp)))))
    rwa [map_neg, map_one, neg_one_mul, ← sub_eq_add_neg, mul_smul, ← pow, abs_neg, abs_one, one_mul, Objects.cost, mul_one, const] at this
  have sum (k) (l : k ≤ n) : T.NormLE (∑ j ∈ range k, (1 - s ^ j)) (k * (1 + 2 ^ C)) := by
    induction k with
    | zero => simpa using normLE_const (T := T) 0
    | succ k i => rw [sum_range_succ]; exact ((i (by omega)).add (norm k (by omega))).mono (by push_cast; linarith)
  obtain ⟨r, hr⟩ : ∃ r, r = algebraMap ℝ T.Ring (n : ℝ)⁻¹ := ⟨_, rfl⟩
  have inv : r * n = 1 := by rw [hr, ← map_natCast (algebraMap ℝ T.Ring), ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  have nr : T.NormLE r (n : ℝ)⁻¹ := hr ▸ (normLE_const _).mono (by simp)
  obtain ⟨m, hm⟩ : ∃ m, m = r * ∑ j ∈ range n, (1 - s ^ j) := ⟨_, rfl⟩
  have nm := h (x := m) (a := 1 + 2 ^ C) (by linarith [one_le_pow₀ (M₀ := ℝ) one_le_two (n := C)]) (hm ▸ (nr.mul (sum n le_rfl)).mono (le_of_eq (by field_simp)))
  simp only [map_sum, map_pow, Polynomial.aeval_X] at nm
  have nil : (1 - s) * m ^ (2 * C) ∈ T.triv := Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _
    (pow_dvd_pow_of_dvd (hm ▸ (dvd_sum fun j _ => one_sub_dvd_one_sub_pow s j).mul_left r) _) (hs ▸ const ▸ pow_mem_triv _))
  have key : 1 - s = r * ((∑ i ∈ range (2 * C), m ^ i) * (1 - s ^ n)) + (1 - s) * m ^ (2 * C) := by
    have : (1 - s) * (1 - m) = r * (1 - s ^ n) := by
      rw [hm, sum_sub_distrib, sum_const, card_range, nsmul_one]; linear_combination r * mul_neg_geom_sum s n - (1 - s) * inv
    linear_combination (∑ i ∈ range (2 * C), m ^ i) * this - (1 - s) * mul_neg_geom_sum m (2 * C)
  have x := congr(T.act $key χ M)
  rw [map_add, LinearMap.add_apply, Pi.add_apply, thick_top.act_triv nil t.additive trivial, add_zero, map_sub, map_one, LinearMap.sub_apply, Pi.sub_apply] at x
  grw [← act_shift (χ := χ) du, ← hs, show χ M - _ = _ from x, ((nr.mul (nm.mul (norm n le_rfl))) thick_top t).le trivial]
  apply le_of_eq; field_simp; ring

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Mods Cox Real
open RamanujanBound.Descent (cone toCone tri_cone ext_cone)
open scoped ZeroObject
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {X M : 𝔸.Mod R} {σ : Stability (𝔸.Mod R)} {θ : ℝ} {y : Form 𝒜} {Z : Set (Form 𝒜)}

theorem norm_le_cone (k : Kills y (𝟙 M.obj)) : ‖M‖ ≤ ‖(tw (-y.g)).obj (res y M)‖ := by
  rw [← FinPart.isNorm.iso (twAdd M rfl ≪≫ twZero M (add_neg_cancel y.g))]
  have t := (tri_cone (M.obj.times y.cen y.g)).map (𝔸.twist R (-y.g))
  obtain ⟨_, t'⟩ := t.rot
  have le a j : ((tw (-y.g)).obj ((tw y.g).obj M)).obj.hl a j ≤ ((tw (-y.g)).obj (res y M)).obj.hl a j :=
    (cohomologyLength_eq_hrank_add t a j).trans_le (le_of_le_of_eq (by
      rw [show hrank ((𝔸.twist R (-y.g)).map (M.obj.times y.cen y.g)) a j = 0 by simp [kills_id.1 k], zero_add]; exact le_self_add) (cohomologyLength_eq_hrank_add t' a j).symm)
  exact ENNReal.toReal_mono (ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun _ _ => (esum_cohomologyLength_lt_top ((tw _).obj (res y M)).property _).ne) (esize_le _))
    (by rw [esize_eq_esum_first, esize_eq_esum_first]; exact finiteSupportSum_mono fun j => by simpa [first] using sum_le_sum (s := range (r + 1)) fun n _ => le (n • 𝔸.h) j)

theorem exists_image (h : Respects σ 1 Z) (q : Mods.Within 1 Z X) (b : σ.Between θ (θ + π / 4) X) (a : σ.above θ ((tw y.g).obj X)) (sy : Slight σ 1 y.g) :
    ∃ L I Q, IsExt L X I ∧ IsExt I ((tw y.g).obj X) Q ∧ σ.mass (res y X) = σ.mass L + σ.mass Q ∧ σ.above (θ - π / 2) Q ∧
      (Mods.Within 1 Z L ∧ Kills y (𝟙 L.obj) ∧ σ.Between θ (θ + π / 2) L) ∧ Mods.Within 1 Z I ∧ σ.Between θ (θ + π / 4) I ∧
      ∀ e, Slight σ 1 e → σ.above θ ((tw (y.g + e)).obj X) → σ.above θ ((tw e).obj I) := by
  let f : X ⟶ (tw y.g).obj X := ObjectProperty.homMk (X.obj.times y.cen y.g)
  have t : IsTri f (ObjectProperty.homMk (toCone (X.obj.times y.cen y.g)) : _ ⟶ res y X) := FinPart.isTri_iff.2 (tri_cone _)
  obtain ⟨I, p, i, e, m, ti, _, tp⟩ := Slicing.exists_image (θ := θ - π / 2) t b.below.mono a.mono
  obtain ⟨j, tk⟩ := tp.inv
  have lo := (σ.below_lo (θ - π / 2) (res y X)).shift (θ := θ + π / 2) (-1)
  have hi := σ.above_hi (θ - π / 2) (res y X)
  have ai : σ.above θ I := ti.isExt.above₁ a hi
  replace e : p.hom ≫ i.hom = X.obj.times y.cen y.g := congr(($e).hom)
  refine ⟨_, I, _, tk.isExt, ti.isExt, by simpa using σ.mass_cuts (σ.cuts (θ - π / 2) (res y X)), hi,
    ⟨⟨avoids_one _, fun w m => kills_sub tk lo (h.slight w m (avoids_one _) ai) (q.2 w m).tgt⟩, kills_sub tk lo (sy (avoids_one _) ai) ?_, tk.isExt.above₁ b.above ai, lo⟩,
    ⟨avoids_one _, fun w m => kills_quot tk lo (h.slight w m (avoids_one _) ai) (q.2 w m).src⟩, ⟨ai, tp.isExt.below₂ b.below (σ.below_lo ..).mono⟩,
    fun e s a => (ti.isExt.map (tw e)).above₁ (a.of_iso (twAdd X rfl).symm) (s (avoids_one _) hi)⟩
  rw [Kills, ← e, (FinPart.isTri_iff.1 tk).zero_assoc, zero_comp]

theorem cos_wide : 0 < cos (7 * π / 16) := cos_pos_of_mem_Ioo ⟨by angles, by angles⟩

theorem abs_le_of_images (h : Respects σ 1 Z) {t : 𝔸.Mod R → ℝ} (add : TriAdditive t) {a c β ε m : ℝ} (pa : 0 ≤ a) (pc : 0 ≤ c) (pε : 0 ≤ ε)
    (raise : σ.Raises σ.toSlicing (tw y.g).obj (π / 8)) (lip : ∀ φ N, σ.proj φ ((tw y.g).obj N) - σ.proj φ N ≤ ε * σ.mass N)
    (on : ∀ N, Mods.Within 1 Z N → Kills y (𝟙 N.obj) → |t N| ≤ a * σ.mass N) (off : ∀ N, Mods.Within 1 Z N → |t N| ≤ a * σ.mass N + c * σ.mass (res y N))
    {k : ℕ} (s : ∀ j ≤ k, Slight σ 1 (j • y.g)) (q : Mods.Within 1 Z X) (b : σ.Between θ (θ + π / 4) X) (up : ∀ j ≤ k, σ.above θ ((tw (j • y.g)).obj X))
    (lt : 2 * σ.proj (θ + π / 4) X < k * β) (le : 2 * σ.proj (θ + π / 4) X ≤ m) :
    |t X| ≤ a * (2 * σ.proj (θ + π / 4) X) + c * (β + (ε * m + β) / cos (7 * π / 16)) := by
  have mass {L} (b : σ.Between θ (θ + π / 2) L) : σ.mass L ≤ 2 * σ.proj (θ + π / 4) L := by
    have := σ.mass_mul_cos_le' (θ := θ + π / 4) (w := π / 3) ⟨b.above.mono, b.below.mono⟩ (by angles) (by angles)
    rw [cos_pi_div_three] at this; linarith
  induction k generalizing X with
  | zero => have := mass ⟨b.above, b.below.mono⟩; simp only [Nat.cast_zero] at lt; linarith [σ.mass_nonneg X]
  | succ k ih =>
    have mX := mass ⟨b.above, b.below.mono⟩
    obtain ⟨L, I, Q, e, e', sum, hi, ⟨ql, kl, bl⟩, qi, bi, ai⟩ := exists_image h q b (one_nsmul y.g ▸ up 1 (by simp)) (one_nsmul y.g ▸ s 1 (by simp))
    have split := σ.proj_additive (θ + π / 4) e
    have mL := mass bl
    obtain big | small := le_total β (σ.mass L)
    · have := ih (fun j _ => s j (by omega)) qi bi (fun j _ => ai _ (s j (by omega)) (succ_nsmul' y.g j ▸ up _ (by omega))) (by push_cast at lt; linarith)
        (by linarith [σ.mass_nonneg L])
      grw [add e, abs_add_le, this, on L ql kl, mL, split]; apply le_of_eq; ring
    have lo : σ.below (θ + 3 * π / 8) Q := e'.rot.below₂ (raise b.below).mono (bi.below.shift 1)
    have x := σ.mass_mul_cos_le' (θ := θ - π / 16) (w := 7 * π / 16) ⟨hi.mono, lo.mono⟩ (by angles) (by angles)
    have : σ.mass Q ≤ (ε * m + β) / cos (7 * π / 16) := (le_div_iff₀ cos_wide).2 (by
      linarith [σ.proj_additive (θ - π / 16) e, σ.proj_additive (θ - π / 16) e', lip (θ - π / 16) X, σ.proj_le (θ - π / 16) L, σ.norm_Z_le L,
        mul_le_mul_of_nonneg_left (mX.trans le) pε])
    grw [off X q, sum, this, small, mX]

theorem abs_le_of_even (h : Respects σ 1 Z) {t : 𝔸.Mod R → ℝ} (add : TriAdditive t) {a A : ℝ} {n : ℕ} (pa : 0 ≤ a) (pA : 0 ≤ A) (pn : 0 < n)
    (raise : σ.Raises σ.toSlicing (tw y.g).obj (π / 8)) (lip : ∀ φ N, σ.proj φ ((tw y.g).obj N) - σ.proj φ N ≤ A / n * σ.mass N)
    (on : ∀ N, Mods.Within 1 Z N → Kills y (𝟙 N.obj) → |t N| ≤ a * σ.mass N) (off : ∀ N, Mods.Within 1 Z N → |t N| ≤ a * σ.mass N + a * n * σ.mass (res y N))
    (s : ∀ j ≤ n, Slight σ 1 (j • y.g)) (X) : Mods.Within 1 Z X → |t X| ≤ (5 + (2 * A + 3) / cos (7 * π / 16)) * a * σ.mass X := by
  have := cos_wide
  induction X using σ.thin_induction (w := π / 8) (by positivity) with
  | thin θ X b =>
    intro q
    obtain e | pos := (σ.mass_nonneg X).eq_or_lt
    · simpa [← e] using on X q ((FinPart.isZero_iff.1 (σ.mass_eq_zero.1 e.symm)).eq_of_src ..)
    have le := (σ.proj_le (θ - π / 8 + π / 4) X).trans (σ.norm_Z_le X)
    grw [abs_le_of_images h add (θ := θ - π / 8) (β := 3 * σ.mass X / n) (m := 2 * σ.mass X) pa (by positivity) (by positivity) raise lip on off s q
      ⟨b.above.mono, b.below.mono⟩ (fun j l => s j l q.1 b.above) (by rw [mul_div_cancel₀ _ (by positivity)]; linarith) (by linarith), le]
    apply le_of_eq; field_simp; ring
  | cut θ X Y W c x y => intro q; grw [add c.isExt, abs_add_le, x (h.within c q).1, y (h.within c q).2, σ.mass_cuts c, mul_add]

variable [NeZero r] [Module ℝ G] [Algebra ℚ R] {P : Type} (K : Cox 𝔸 P) {n₀ : ℕ} (reg : RegularFrom 𝔸 n₀)

def annihilatingForms₂ (M : 𝔸.Mod R) : Set (Form 𝒜) := {y | 𝔸.h - y.g ∈ K.nef ∧ Kills y (𝟙 M.obj)}

omit [NeZero r] [Algebra ℚ R] in
theorem respects (m : IsMild σ) (M : 𝔸.Mod R) : Respects σ 1 (annihilatingForms₂ K M) := ⟨fun _ _ => ⟨avoids_one _, avoids_one _⟩, fun _ h _ _ _ a => K.lowers m h.1 a⟩

theorem nef_of_dom {u} (d : (K.sheaves reg R).Dom 1 u) : 𝔸.h - K.deg u ∈ K.nef := by simpa [sheaves] using K.deg_mem d.2

theorem inherits (q : Mods.Within 1 (annihilatingForms₂ K M) X) : Inherits (K.sheaves reg R) (ob M) (ob X) := fun D p d k => by
  obtain ⟨g, p, rfl⟩ := K.of_eff ⟨d.div, p⟩
  exact (K.killed_ord p).2 (q.2 _ ⟨by simpa using nef_of_dom K reg d, (K.killed_ord p).1 k⟩)

theorem built_inherits {ι : Type} [Fintype ι] {D : ι → P → ℝ} (p : ∀ i, 0 ≤ D i) (d : ∀ s : Finset ι, (K.sheaves reg R).Dom 2⁻¹ (∑ i ∈ s, D i))
    (k : K.Killed (∑ i, D i) (ob M)) :
    (K.sheaves reg R).Built (fun N => Inherits (K.sheaves reg R) (ob M) N ∧ ∃ i, K.Killed (D i) N) (2 * cutGrowthConstantCost r n₀ ^ 2 * ‖M‖) (ob M) := by
  classical
  choose g pos e using fun i => K.of_eff (D := D i) ⟨sum_singleton D i ▸ (d {i}).div, p i⟩
  let f := Fintype.equivFin ι
  let s (n : ℕ) := ∑ i with f i < n, g i
  have ps (t : Finset ι) : 0 ≤ K.ord (∑ i ∈ t, g i) := by rw [map_sum]; exact sum_nonneg fun i _ => pos i
  have succ n (l : n < Fintype.card ι) : s (n + 1) = s n + g (f.symm ⟨n, l⟩) := by
    rw [add_comm (s n), ← sum_insert (by simp)]
    exact sum_congr (by ext i; simp [f.eq_symm_apply, Fin.ext_iff]; omega) fun _ _ => rfl
  have prod n (l : n ≤ Fintype.card ι) : ∏ j ∈ range n, K.form (s (j + 1) - s j) = K.form (s n) := by
    induction n with
    | zero => simp [s, form_zero]
    | succ n i => rw [prod_range_succ, i (by omega), succ n l, add_sub_cancel_left, K.form_add (ps _) (pos _)]
  simp only [← e, ← map_sum, K.killed_ord (ps _)] at k d
  refine K.built (pieces_of_mild reg zero_le_two fun σ m => (respects K m M).cut (y := fun j => K.form (s (j + 1) - s j)) (d := s) (k := Fintype.card ι) (fun _ => rfl)
    (fun i j _ _ _ _ _ a => K.lowers m ?_ a) M ⟨avoids_one _, fun _ => And.right⟩ (by rw [prod _ le_rfl]; simpa [s] using k)) fun N ⟨q, n, l, k⟩ =>
      ⟨inherits K reg q, f.symm ⟨n, l⟩, by rwa [succ n l, add_sub_cancel_left, ← K.killed_ord (pos _), e] at k⟩
  simpa only [map_add, map_neg, deg_ord, ← sub_eq_add_neg, map_sub] using nef_of_dom K reg (((d {x | f x < j}).add (d {x | f x < i}).neg).mono (by norm_num))

omit K reg

theorem exists_rules (r n₀ : ℕ) [NeZero r] : ∃ L, ∀ {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S}
    [GradedRing 𝒜] {𝔸 : Axes 𝒜 r} [Module ℝ G] {P : Type} (K : Cox 𝔸 P) (reg : RegularFrom 𝔸 n₀) (R : Type) [Ring R] [Algebra ℚ R] [BigLength R],
    Rules (K.sheaves reg R) (const r n₀) L := by
  obtain ⟨c, pc, mild⟩ := exists_mild r n₀
  obtain ⟨A, pA, lip⟩ := exists_lipschitz (const r n₀)
  have ge (x : ℝ) := Filter.eventually_ge_atTop x
  obtain ⟨L, one, l₁, l₂, l₃, l₄⟩ := ((ge 1).and ((ge (r * (r + 2) : ℕ)).and ((ge ((r + 1) ^ 3 * segreCostConstant r)).and ((ge (2 * cutGrowthConstantCost r n₀ ^ 2)).and
    (ge ((5 + (2 * (A * c * c) + 3) / cos (7 * π / 16)) * 2 ^ const r n₀ * c * c)))))).exists
  refine ⟨L, fun {G B S _ _ _ _ _ 𝒜 _ 𝔸 _ P} K reg R _ _ _ => ⟨rfl, one, fun {u v M x} hu hv le => ?_, fun {D M} e k => ?_, fun {ι _ D M} p d k => ?_,
    fun {Z t M a n} p d pn pa add on off => ?_⟩⟩ <;> induction M using IsomorphismClass.ind with | _ M => ?_
  · replace le (n) (l : n ≤ r * (r + 2)) : ‖(tw (n • (K.deg u + K.deg v))).obj M‖ ≤ x := by
      have : ((ob M).twist (K.deg _)).mass ≤ x := le n (le_trans (mod_cast l) l₁)
      rwa [twist_isoClass, mass_isoClass, map_smul, map_add, Nat.cast_smul_eq_nsmul] at this
    have px := (FinPart.norm_nonneg _).trans (le 0 (by simp))
    change ((ob M).twist _).mass ≤ _
    grw [twist_isoClass, mass_isoClass, ← l₂]
    refine (norm_le_rows _ (c := segreCostConstant r * ((r + 1) ^ 2 * x)) fun n l => ?_).trans_eq (by ring)
    rw [row_tw, add_comm, ← row_tw]
    exact row_le_sum K.toAmple (K.deg_mem hu) (K.deg_mem hv) fun j s => by rw [row_tw, add_comm, ← row_tw]; exact (row_le_norm l).trans (le j s)
  · obtain ⟨g, p, rfl⟩ := K.of_eff e
    change (ob M).mass ≤ ((ob M).cone _).mass
    rw [cone_isoClass, twist_isoClass, mass_isoClass, mass_isoClass, deg_ord]; exact norm_le_cone ((K.killed_ord p).1 k)
  · have z : (ob (0 : 𝔸.Mod R)).mass = 0 := mass_isoClass.trans (FinPart.isNorm.zero (isZero_zero _))
    exact .ext (((K.sheaves reg R).ext_zero z).2 rfl) (built_inherits K reg p d k) (.zero z le_rfl)
      (by change _ ≤ L * (ob M).mass; rw [mass_isoClass, add_zero]; exact mul_le_mul_of_nonneg_right l₃ (by simp))
  obtain ⟨σ, m, comp⟩ := mild reg R
  obtain ⟨g, p, rfl⟩ := K.of_eff ⟨d.div, p⟩
  have small : (K.sheaves reg R).Dom 1 ((n : ℝ)⁻¹ • K.ord g) := dom_smul d (by positivity) (inv_le_one_of_one_le₀ (mod_cast pn))
  have two : (1 : ℝ) ≤ 2 ^ const r n₀ := one_le_pow₀ one_le_two
  have mass (N : 𝔸.Mod R) : (K.sheaves reg R).mass (ob N) ≤ c * σ.mass N := mass_isoClass.trans_le (comp N).2
  have := abs_le_of_even (y := K.form ((n : ℝ)⁻¹ • g)) (respects K m M) (t := fun N => t (ob N)) (fun _ _ _ e => add (ext_ob_iff_isExt.2 e) trivial trivial trivial)
    (a := a * 2 ^ const r n₀ * c) (A := A * c * c) (by positivity) (by positivity) pn
    (fun _ N b => (m (K.below m (nef_of_dom K reg small.neg) b)).of_iso (twAdd N (by simp))) (fun φ N => ?_) (fun N q k => ?_) (fun N q => ?_)
    (fun j l _ _ _ x => K.lowers m ?_ x) M ⟨avoids_one _, fun _ => And.right⟩
  · have := cos_wide; have := FinPart.norm_nonneg M
    change _ ≤ L * a * (ob M).mass
    grw [‹|t (ob M)| ≤ _›, (comp M).1, mass_isoClass, ← l₄]; apply le_of_eq; ring
  · have x := lip (T := K.sheaves reg R) (χ := fun N => σ.proj φ (IsomorphismClass.out N)) rfl d pn
      ⟨fun _ _ _ e _ _ _ => σ.proj_additive φ e, pc, fun _ => (σ.abs_proj_le ..).trans ((σ.norm_Z_le _).trans (comp _).1)⟩ (ob N)
    have iso (N : 𝔸.Mod R) : σ.proj φ (ob N).out = σ.proj φ N := (σ.proj_additive φ).iso (outIso N)
    change _ * |_ - σ.proj φ ((ob N).twist _).out| ≤ _ at x
    grw [twist_isoClass, iso, iso, map_smul, deg_ord, abs_sub_comm, ← le_abs_self, mass] at x
    rw [form_g, div_mul_eq_mul_div, le_div_iff₀' (by positivity)]; linarith
  · have k := (K.killed_ord (by rw [map_smul]; exact smul_nonneg (by positivity) p)).2 k
    rw [map_smul] at k
    have := σ.mass_nonneg N
    grw [on _ (inherits K reg q) (Objects.Kills.liesOn (T := K.sheaves reg R) k).of_smul, mass, ← two]; apply le_of_eq; ring
  · have e : (K.sheaves reg R).cone ((n : ℝ)⁻¹ • K.ord g) (ob N) = (K.sheaves reg R).twist (-((n : ℝ)⁻¹ • K.ord g)) (ob (res (K.form ((n : ℝ)⁻¹ • g)) N)) := by
      change (ob N).cone _ = IsomorphismClass.twist _ _
      rw [map_neg, map_smul, deg_ord, cone_isoClass]; rfl
    have := mul_le_mul_of_nonneg_left two (mul_nonneg pa (mul_nonneg pc (σ.mass_nonneg N)))
    grw [off _ (inherits K reg q), e, small.neg.mass_le le_rfl (ob _), show (K.sheaves reg R).cost 1 = 2 ^ const r n₀ by simp [Objects.cost, sheaves], mass, mass]
    linarith
  · rw [form_g, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← K.deg_ord g, ← map_smul]
    exact nef_of_dom K reg (dom_smul (c := j * (n : ℝ)⁻¹) d (by positivity) (mul_inv_le_one_of_le₀ (mod_cast l) (by simp)))

end FormsAsCovers.Near
