import Gln.GaussianModel.FormsAsCovers.NearClass.Thick.Images

noncomputable section

namespace FormsAsCovers.Near

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Tests Mods Cox Real Finset Filter Topology
open Infinity.Thickness (Thick isTriClass_thick ext_of cos_maximalWidth mass_res_le subtheory)
open scoped ZeroObject

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {X : 𝔸.Mod R} {σ : Stability (𝔸.Mod R)} {θ a b c ε : ℝ} {Z : Set (Form 𝒜)}
  {Q : 𝔸.Mod R → Prop} {t : 𝔸.Mod R → ℝ} [NeZero r] [Module ℝ G] [Algebra ℚ R] {P : Type} (K : Cox 𝔸 P) {n₀ : ℕ} (reg : RegularFrom 𝔸 n₀) {g g' z γ : G}

variable (R) in
def Dominated (a : ℝ) (g : G) : Prop := (K.sheaves reg R).Dom a (K.ord g)

variable {K reg}

namespace Dominated

theorem add (h : Dominated R K reg a g) (k : Dominated R K reg b g') (l : a + b ≤ c := by norm_num) : Dominated R K reg c (g + g') := by
  rw [Dominated, map_add]; exact (Objects.Dom.add h k).mono l

theorem neg (h : Dominated R K reg a g) : Dominated R K reg a (-g) := by rw [Dominated, map_neg]; exact Objects.Dom.neg h

theorem part (h : Dominated R K reg a g) {j n : ℕ} (l : j ≤ n) : Dominated R K reg a (j • (n : ℝ)⁻¹ • g) := by
  rw [Dominated, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, map_smul, ← one_mul a]
  exact Objects.Dom.smul h ((abs_of_nonneg (by positivity)).trans_le (mul_inv_le_one_of_le₀ (mod_cast l) (by simp)))

theorem inv (h : Dominated R K reg a g) {n : ℕ} (l : 0 < n) : Dominated R K reg a ((n : ℝ)⁻¹ • g) := by simpa using h.part l

theorem nef (h : Dominated R K reg 1 g) : 𝔸.h - g ∈ K.nef := by simpa using nef_of_dom K reg h

theorem slight (h : Dominated R K reg 1 g) (m : IsMild σ) : Slight σ 1 g := fun _ _ _ a => K.lowers m h.nef a

theorem raises (h : Dominated R K reg 1 g) (m : IsMild σ) : σ.Raises σ.toSlicing (tw g).obj (π / 8) := fun _ N b =>
  (m (K.below m h.neg.nef b)).of_iso (twAdd N (by simp))

end Dominated

theorem eventually_dom_inv {T : Sheaves P} {u} (p : 0 < a) (d : u ∈ T.Div) : ∀ᶠ n : ℕ in atTop, 0 < n ∧ T.Dom a ((n : ℝ)⁻¹ • u) := by
  obtain ⟨x, -, d⟩ := Sheaves.exists_dom d
  filter_upwards [eventually_gt_atTop 0, (tendsto_inv_atTop_nhds_zero_nat.mul_const x).eventually_le_const (u := a) (by simpa)] with n p l
  exact ⟨p, (d.smul (by simp)).mono l⟩

variable (R K reg) in
theorem eventually_small (p : 0 < a) (g : G) : ∀ᶠ n : ℕ in atTop, 0 < n ∧ Dominated R K reg a ((n : ℝ)⁻¹ • g) := by
  simpa only [Dominated, map_smul] using eventually_dom_inv (T := K.sheaves reg R) p (K.mem_div.2 ⟨g, rfl⟩)

theorem exists_proj_res_le (r n₀ : ℕ) [NeZero r] (pc : 0 ≤ c) : ∃ A ≥ 0, ∀ {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B]
    {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r} [Module ℝ G] {P : Type} {K : Cox 𝔸 P} {reg : RegularFrom 𝔸 n₀} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R]
    {σ : Stability (𝔸.Mod R)}, (∀ M, σ.mass M ≤ c * ‖M‖ ∧ ‖M‖ ≤ c * σ.mass M) → ∀ {g} {n : ℕ}, Dominated R K reg 1 g → 0 < n → ∀ φ N,
      σ.proj φ (res (K.form ((n : ℝ)⁻¹ • g)) N) ≤ A / n * σ.mass N := by
  obtain ⟨A, pA, lip⟩ := exists_lipschitz (const r n₀)
  refine ⟨A * c * c, by positivity, fun {G B S _ _ _ _ _ 𝒜 _ 𝔸 _ P K reg R _ _ _ σ} comp g n d pn φ N => ?_⟩
  have x := lip (T := K.sheaves reg R) (χ := fun N => σ.proj φ (IsomorphismClass.out N)) rfl d pn
    ⟨fun _ _ _ e _ _ _ => σ.proj_additive φ e, pc, fun _ => (σ.abs_proj_le ..).trans ((σ.norm_Z_le _).trans (comp _).1)⟩ (ob N)
  have iso (N : 𝔸.Mod R) : σ.proj φ (ob N).out = σ.proj φ N := (σ.proj_additive φ).iso (outIso N)
  change _ * |_ - σ.proj φ ((ob N).twist _).out| ≤ _ * (ob N).mass at x
  grw [twist_isoClass, iso, iso, map_smul, deg_ord, abs_sub_comm, ← le_abs_self, mass_isoClass, (comp N).2] at x
  rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity), ← sub_eq_of_eq_add' (σ.proj_additive φ (ext_res _ N)), form_g]; linarith

theorem AddsOn.layers (on : AddsOn σ Q t) (m : IsMild σ) (h : Respects σ 1 Z) (pa : 0 ≤ a) (pb : 0 ≤ b) (pε : 0 ≤ ε) {u v w : G} {k : ℕ}
    (pv : 0 ≤ K.ord v) (lu : K.ord v ≤ K.ord u) (lw : K.ord v ≤ K.ord w) (du : ∀ j ≤ k, Dominated R K reg 4⁻¹ (j • u)) (dv : Dominated R K reg 4⁻¹ v)
    (dw : Dominated R K reg 1 w) (lip : ∀ φ N, σ.proj φ (res (K.form w) N) ≤ ε * σ.mass N) (le : ∀ N, Q N → |t N| ≤ b * σ.mass N)
    (near : ∀ N, Q N → Mods.Within 1 Z N → Kills (K.form (u - v)) (𝟙 N.obj) → |t N| ≤ a * σ.mass N) (x : Q X) (q : Mods.Within 1 Z X)
    (bx : σ.Between θ (θ + π / 4) X) (up : ∀ g, Dominated R K reg 2⁻¹ g → σ.above θ ((tw g).obj X)) (n : Kills (K.form (k • u)) (𝟙 X.obj)) :
    |t X| ≤ a * (2 * σ.mass X) + (2 * k : ℕ) * (b * (imageCostMassFactor * (imageCostMassFactor * (σ.mass (res (K.form w) X) + ε * σ.mass X)))) := by
  let d (i : ℕ) := (i / 2) • u + (i % 2) • v
  have small i (l : i ≤ 2 * k) : Dominated R K reg 2⁻¹ (d i) := (du _ (by omega)).add (b := 4⁻¹) (by simpa using dv.part (j := i % 2) (n := 1) (by omega))
  have step i : d (i + 1) - d i = v ∨ d (i + 1) - d i = u - v := by
    obtain e | e := Nat.mod_two_eq_zero_or_one i
    · left; simp [d, e, show (i + 1) / 2 = i / 2 by omega, show (i + 1) % 2 = 1 by omega]
    · right; simp [d, e, show (i + 1) / 2 = i / 2 + 1 by omega, show (i + 1) % 2 = 0 by omega, add_smul]
  have prod i : 0 ≤ K.ord (d i) ∧ ∏ j ∈ range i, K.form (d (j + 1) - d j) = K.form (d i) := by
    induction i with
    | zero => simp [d, form_zero]
    | succ i ih =>
      have l : K.ord (d i) ≤ K.ord (d (i + 1)) := by rw [← sub_nonneg, ← map_sub]; obtain e | e := step i <;> simpa [e]
      exact ⟨ih.1.trans l, by rw [prod_range_succ, ih.2, K.form_sub ih.1 l]⟩
  have cone {L X I} (s : IsImage σ θ L X I) := s.res_le (y := K.form w) K.toAmple m ⟨dw.nef, dw.neg.nef⟩ pε lip
  have := imageCostMassFactor_pos; have := σ.mass_nonneg X; have := σ.mass_nonneg (res (K.form w) X)
  refine (abs_le_of_steps (Q := fun I => Q I ∧ ∃ L, IsImage σ θ L X I) (y := fun j => K.form (d (j + 1) - d j)) (d := d) h pa on.eq_zero
    (fun s ⟨x, _, i⟩ => ⟨(on.image s x).2.1, (i.trans s).imp fun _ => And.right⟩) (fun _ => rfl)
    (fun i p j q => sub_eq_add_neg (d j) _ ▸ ((small j q).add (small i p).neg).slight m) (fun j L I J s ⟨x, _, i⟩ q n => ?_) ⟨x, _, .refl bx⟩ q bx
    (fun j l => up _ (by simpa [d] using small j l)) (by rw [(prod _).2]; simpa [d] using n)).trans (add_le_add (by grw [σ.proj_le, σ.norm_Z_le]) le_rfl)
  obtain ⟨l, -, e⟩ := on.image s x
  rw [e, add_sub_cancel_right]
  obtain e | e := step j <;> rw [e] at n
  · refine le_add_of_nonneg_of_le (mul_nonneg pa (σ.mass_nonneg L)) ?_
    grw [le L l, mass_le_res (n.of_dvd ⟨_, (K.form_sub pv lw).symm⟩), (cone s).1, (cone i).2]
  · exact le_add_of_le_of_nonneg (near L l q n) (by positivity)

theorem AddsOn.deep (on : AddsOn σ (Thick fun δ => K.form (δ • γ)) t) (m : IsMild σ) (h : Respects σ 1 Z) (pa : 0 ≤ a) (pb : 0 ≤ b) (pc : 0 ≤ c)
    (comp : ∀ M, σ.mass M ≤ c * ‖M‖ ∧ ‖M‖ ≤ c * σ.mass M) (pγ : 0 ≤ K.ord γ) (dz : Dominated R K reg 4⁻¹ z) (mem : K.form z ∈ Z)
    (le : ∀ N, Thick (fun δ => K.form (δ • γ)) N → |t N| ≤ b * σ.mass N)
    (near : ∀ l : ℕ, ∃ v, 0 ≤ K.ord v ∧ K.ord v ≤ K.ord z ∧ (l : ℝ) • K.ord v ≤ K.ord γ ∧ ∀ᶠ k : ℕ in atTop, ∀ N, Thick (fun δ => K.form (δ • γ)) N →
      Mods.Within 1 Z N → Kills (K.form ((k : ℝ)⁻¹ • (z - v))) (𝟙 N.obj) → |t N| ≤ a * σ.mass N) :
    ∀ X, Thick (fun δ => K.form (δ • γ)) X → Mods.Within 1 Z X → |t X| ≤ 4 * a * σ.mass X := on.abs_le h fun θ X bx up x q => by
  obtain ⟨A, pA, lip⟩ := exists_proj_res_le r n₀ pc
  obtain ⟨n, pn, de⟩ := (eventually_small R K reg (a := 2⁻¹) (by simp) γ).exists
  have one : Dominated R K reg 1 ((n : ℝ)⁻¹ • γ) := Objects.Dom.mono de (by norm_num)
  have := imageCostMassFactor_pos; have := cos_wide; have pX := σ.mass_nonneg X
  let C := 2 * b * imageCostMassFactor ^ 2 * (2 * σ.mass X + 1 + (2 * A * σ.mass X + (2 * σ.mass X + 1)) / cos (7 * π / 16) + 2 * A * σ.mass X) + b * imageCostMassFactor * A * σ.mass X
  have inv := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have lim := (((Tendsto.comp x (f := fun p : ℕ => (p : ℝ)⁻¹ * (n : ℝ)⁻¹) (x := atTop) (tendsto_nhdsWithin_iff.2 ⟨by simpa using inv.mul_const _,
    (eventually_gt_atTop 0).mono fun p _ => Set.mem_Ioi.2 (by positivity)⟩)).const_mul (b * imageCostMassFactor * c)).add (inv.const_mul C)).const_add (4 * a * σ.mass X)
  simp only [mul_zero, add_zero, Function.comp, mul_smul] at lim
  refine ge_of_tendsto lim ((eventually_gt_atTop 0).mono fun p pp => ?_)
  obtain ⟨v, pv, lz, lγ, near⟩ := near (p * p * n)
  obtain ⟨k, near, pk, dv⟩ := (near.and (eventually_small R K reg (a := 4⁻¹) (by simp) v)).exists
  have pos : 0 < p * (p * k) := by positivity
  have few : p * k ≤ p * (p * k) := Nat.le_mul_of_pos_left _ pp
  have lip' φ N : _ ≤ A / (p * k : ℕ) * σ.mass N := (lip comp one pos φ N).trans (by have := σ.mass_nonneg N; gcongr _ / Nat.cast ?_ * _)
  have proj := (σ.proj_le (θ + π / 4) X).trans (σ.norm_Z_le X)
  have both {g} (s : Dominated R K reg 1 g) := And.intro (s.slight m) (up _ (s.slight m))
  obtain ⟨L, I, i, kl, quiet, high⟩ := exists_image_small_cone h (k := p * k) (β := (2 * σ.mass X + 1) / (p * k : ℕ)) (m := 2 * σ.mass X) (by positivity)
    (by exact (one.inv pos).raises m) lip' (fun j l => both (one.part (l.trans few))) q bx (by rw [mul_div_cancel₀ _ (by positivity)]; linarith) (by linarith)
  obtain ⟨l, y, e⟩ := on.image i x
  have qi := (i.within h q).2
  have rest := on.layers (u := (k : ℝ)⁻¹ • z) m h pa pb (by positivity) (by rw [map_smul]; exact smul_nonneg (by positivity) pv)
    (by simp only [map_smul]; gcongr) (by simp only [map_smul]; grw [← lγ]; simp only [smul_smul]; refine le_of_eq (congrArg (· • _) ?_); push_cast; field_simp)
    (fun j => dz.part) dv (one.inv pos) lip' le (by simpa only [smul_sub] using near) y qi i.quot
    (fun g s => high g fun j l => both ((de.part (l.trans few)).add s)) (by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by positivity)]; exact qi.2 _ mem)
  rw [← K.form_smul (by simp only [map_smul]; exact smul_nonneg (by positivity) (smul_nonneg (by positivity) pγ)), smul_smul,
    show ((p * k : ℕ) : ℝ) * ((p * (p * k) : ℕ) : ℝ)⁻¹ = (p : ℝ)⁻¹ by push_cast; field_simp] at kl
  grw [e, abs_add_le, rest, quiet, (le_add_of_nonneg_left (σ.mass_nonneg L)).trans i.mass_le, le L l, mass_le_res kl,
    (i.res_le (y := K.form _) K.toAmple m ⟨(one.inv pp).nef, (one.inv pp).neg.nef⟩ (by positivity) (lip comp one pp)).1, (comp (res _ X)).1]
  apply le_of_eq; simp only [C]; push_cast; field_simp; ring

end FormsAsCovers.Near
