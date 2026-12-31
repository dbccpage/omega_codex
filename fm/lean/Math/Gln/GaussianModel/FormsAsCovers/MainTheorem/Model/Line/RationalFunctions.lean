import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.ConstantExtension
import Gln.GaussianModel.FormsAsCovers.Cover.Model.SectionAlgebra.Scalars
import Gln.GaussianModel.QuaternionForms.Specialisation.Subfield.GeneratedField

noncomputable section
namespace FormsAsCovers.Summit.Line
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Function Filter Topology Finset MulOpposite
open Submodule (span subset_span span_le)

variable (K F E : Type) [OpField K] [OpField F] [Consts K F] [Algebra ℚ K] [AddCommGroup E] [Module ℚ E] [Countable E]

theorem exists_chi : ∃ χ : ℕ → E → ℚ, (∀ φ ψ, ∀ᶠ i in hyperfilter ℕ, χ i (φ + ψ) = χ i φ * χ i ψ) ∧ (∀ i, χ i 0 = 1) ∧
    ∀ (S : Finset E) (c : S → ℚ), (∀ᶠ i in hyperfilter ℕ, ∑ k, χ i k.1 * c k = 0) → c = 0 := by
  classical
  let b := Module.Free.chooseBasis ℚ E
  obtain ⟨f, h⟩ := exists_injective_nat E
  obtain ⟨P, inj⟩ : ∃ P : E →ₗ[ℚ] Polynomial ℚ, Injective P :=
    ⟨_, b.injective_constr_of_linearIndependent (R₂ := ℚ) ((Polynomial.basisMonomials ℚ).linearIndependent.comp _ (h.comp b.injective))⟩
  let n (i : ℕ) φ := ⌊i.factorial * (P φ).eval (i : ℚ)⌋
  have int φ : ∀ᶠ i : ℕ in hyperfilter ℕ, n i φ = i.factorial * (P φ).eval (i : ℚ) := by
    suffices ∀ᶠ i : ℕ in atTop, ∃ m : ℤ, i.factorial * (P φ).eval (i : ℚ) = m from Nat.hyperfilter_le_atTop (this.mono fun i ⟨m, e⟩ => by simp [n, e])
    induction P φ using Polynomial.induction_on' with
    | add _ _ h k => exact (h.and k).mono fun i ⟨⟨a, h⟩, b, k⟩ => ⟨a + b, by simp [mul_add, h, k]⟩
    | monomial k q => exact (eventually_ge_atTop q.den).mono fun i l => let ⟨c, e⟩ := Nat.dvd_factorial q.pos l; ⟨q.num * c * i ^ k, by
        push_cast [e, ← Rat.mul_den_eq_num, Polynomial.eval_monomial]; ring⟩
  have pos : ∀ᶠ i : ℕ in hyperfilter ℕ, (i : ℚ) ≠ 0 := Nat.hyperfilter_le_atTop ((eventually_ne_atTop 0).mono (by simp))
  refine ⟨fun i φ => (i : ℚ) ^ n i φ, fun φ ψ => ?_, by simp [n], fun S c h => by_contra fun z => ?_⟩
  · filter_upwards [int φ, int ψ, int (φ + ψ), pos] with i a b c p
    rw [← zpow_add₀ p]; congr 1; qify; simp [a, b, c, mul_add]
  obtain ⟨k, max⟩ := (Ultrafilter.eventually_exists_iff (f := hyperfilter ℕ)).1 <| .of_forall fun i =>
    Set.exists_max_image {k | c k ≠ 0} (n i ·) (Set.toFinite _) (ne_iff.1 z)
  have t (l : S) : Tendsto (fun i : ℕ => (i : ℚ) ^ (n i l - n i k) * c l) (hyperfilter ℕ) (𝓝 (if l = k then c l else 0)) := by
    obtain rfl | ne := eq_or_ne l k
    · simp
    by_cases e : c l = 0
    · simp [e]
    have u := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℚ)).mono_left Nat.hyperfilter_le_atTop
    suffices ∀ᶠ i : ℕ in hyperfilter ℕ, (i : ℚ) ^ (n i l - n i k) ≤ (i : ℚ)⁻¹ by
      simpa [ne] using (tendsto_const_nhds.squeeze' u (.of_forall fun _ => by positivity) this).mul_const (c l)
    filter_upwards [max, int l, int k, pos, ((Polynomial.finite_setOfPred_isRoot (sub_ne_zero.2 (inj.ne (Subtype.val_injective.ne ne)))).preimage
      Nat.cast_injective.injOn).compl_mem_hyperfilter] with i m a b p r
    have : n i l ≠ n i k := by qify; simpa [a, b, i.factorial_ne_zero, sub_eq_zero] using r
    exact (zpow_le_zpow_right₀ (by simpa [Nat.one_le_iff_ne_zero] using p) (by have := m.2 l e; omega)).trans_eq (zpow_neg_one _)
  refine max.exists.choose_spec.1 ?_
  simpa using tendsto_nhds_unique_of_eventuallyEq (tendsto_finsetSum .univ fun l _ => t l) (tendsto_const_nhds (x := 0)) <|
    (h.and pos).mono fun i ⟨e, p⟩ => by simp only [zpow_sub₀ p, div_mul_eq_mul_div, ← Finset.sum_div, e, zero_div]

variable {E} in
def chi : ℕ → E → ℚ := (exists_chi E).choose

variable {E} in
theorem chi_add (a b : E) : ∀ᶠ ω in late, chi ω (a + b) = chi ω a * chi ω b := (exists_chi E).choose_spec.1 a b

def rat : ℚ →+* F := (emb K F).toRingHom.comp (algebraMap ℚ K)

structure Rational where
  G : Type
  [field : OpField G]
  [old : Consts F G]
  [serves : Serves F G]
  [consts : Consts K G]
  [points : HasPoints K G]
  const (a) : emb F G (emb K F a) = emb K G a
  x : AddChar E G
  fixed (g : 𝔖) (q) : g • x q = x q
  lim : G →ₒ UltraPower F late
  limEmb₂ (s) : lim (emb F G s) = UltraPower.mk late fun _ => s
  lim_x (q) : lim (x q) = UltraPower.mk late fun ω => rat K F (chi ω q)
  induction {p : G → Prop} : (∀ q, p (x q)) → (∀ s, p (emb F G s)) → (∀ a b, p a → p b → p (a + b)) → (∀ a b, p a → p b → p (a * b)) →
    (∀ a : Gˣ, p a → p ↑a⁻¹) → IsClosed {a | p a} → ∀ a, p a

attribute [instance] Rational.field Rational.old Rational.serves Rational.consts Rational.points

instance [HasPoints K F] : Nonempty (Rational K F E) := by
  let y : AddChar E (UltraPower F late) := ⟨fun q => UltraPower.mk late fun ω => rat K F (chi ω q),
    .trans (congrArg _ (funext fun ω => (congrArg _ ((exists_chi E).choose_spec.2.1 ω)).trans (map_one _))) (map_one (UltraPower.mk (F := F) late)),
    fun a b => .trans (UltraPower.mk_congr _ ((chi_add a b).mono fun _ e => by simp [e])) (map_mul ..)⟩
  have fix (g : 𝔖) q : g • y q = y q := (UltraPower.smul_mk ..).trans <| congrArg _ <| funext fun _ =>
    RingHom.congr_fun (Subsingleton.elim ((MulSemiringAction.toRingHom 𝔖 F g).comp (rat K F)) (rat K F)) _
  obtain ⟨G, _, j, const, mem, top⟩ := ConstSubfield.exists_generated (UltraPower.diag (F := F) late) (s := .range y) (Set.forall_mem_range.2 fun q g => ⟨1, by simp [fix]⟩)
  obtain ⟨i, old⟩ := exists_lift j (UltraPower.diag late) fun s => Set.image_subset_range _ _ (const.ge ⟨s, rfl⟩)
  choose x new using fun q => mem ⟨q, rfl⟩
  choose r e using fun a => UltraPower.mk_surjective late (j a)
  let _ : Consts F G := ⟨i⟩
  let _ : Consts K G := ⟨i.comp (emb K F)⟩
  replace old s : j (emb F G s) = UltraPower.mk late fun _ => s := old s
  replace fix (g : 𝔖) q : g • x q = x q := j.injective (by simp [new, fix])
  have serves : Serves K G := ⟨fun g T z c f => (Serves.out (K := K) g T (fun n => r (z n.unpair.1) n.unpair.2) c f).imp fun θ => .imp_right <| .imp_right fun h n =>
    j.injective <| show j (emb F G (emb K F θ) * _) = j (_ * emb F G (emb K F θ)) by
      rw [map_mul, map_mul, map_smul, old, ← e, UltraPower.smul_mk, ← map_mul, ← map_mul]
      exact congrArg _ (funext fun ω => by simpa using! h (n.pair ω))⟩
  have : Serves F G := ⟨fun g T z c f => let ⟨θ, u, l, h⟩ := serves.out g T z c f; ⟨emb K F θ, u.map _, by simpa, h⟩⟩
  have eq {a b : ℕ → F} (h : UltraPower.mk late a = UltraPower.mk late b) : Tendsto (a - b) late (𝓝 0) := (UltraPower.mk_eq_zero _).1 (by rw [map_sub, h, sub_self])
  have : HasPoints F G := ⟨ℕ, late, fun ω a => r a ω, fun a => eq ((e _).trans (old a)), fun a b => eq (b := r a + r b) (by simp [e]),
    fun a b => eq (b := r a * r b) (by simp [e]), fun g a => eq (by rw [← UltraPower.smul_mk, e, e, map_smul]), fun _ => lies_pi.2 fun _ => Nominal.lies _⟩
  have : HasPoints K G := Powers.hasPoints_trans (F := F) fun _ => rfl
  refine ⟨G, fun _ => rfl, ⟨x, j.injective (by simp [new]), fun a b => j.injective (by simp [new, y.map_add_eq_mul])⟩, fix, j, old, new, fun {p} a b add mul inv cl z =>
    ConstSubfield.adjoin_induction ?_ (fun c m => ?_) add mul ?_ cl (top.ge ConstSubfield.mem_top)⟩
  · rintro z ⟨q, k⟩ g; rw [← j.injective ((new q).trans k), fix]; exact a q
  · obtain ⟨s, k⟩ := const.le ⟨c, m, rfl⟩; exact j.injective ((old s).trans k) ▸ b s
  · rintro _ ⟨z, rfl⟩; simpa using inv z

open scoped Classical

variable {K F E} {ε r : ℝ} {S T : Finset E}

theorem commute_rat (q) (s : F) : Commute (rat K F q) s := letI := algebraAlong ℚ (emb K F); Algebra.commutes q s

variable (K) in
def eval (S : Finset E) (ω : ℕ) : (S → F) →ₗ[Fᵐᵒᵖ] F := comb F fun k : S => rat K F (chi ω k.1)

theorem eval_apply (ω) (c : S → F) : eval K S ω c = ∑ k : S, rat K F (chi ω k.1) * c k := by simp [eval]

variable (K F) in
theorem exists_points (S : Finset E) {p : ℕ → Prop} (h : ∀ᶠ ω in late, p ω) : ∃ β : Finset ℕ, (∀ ω ∈ β, p ω) ∧ #β ≤ #S ∧
    ∀ {ι : Type} [Fintype ι] (e : ι → S) (v : ι → F), (∀ ω ∈ β, ∑ i, rat K F (chi ω (e i).1) * v i = 0) → ∀ f : S → ℚ, ∑ i, rat K F (f (e i)) * v i = 0 := by
  let _ := algebraAlong ℚ (emb K F)
  obtain ⟨β, ω, -, sp, li⟩ := exists_linearIndependent' ℚ fun (ω : Subtype p) (k : S) => chi ω k.1
  have := li.finite
  have := Fintype.ofFinite β
  have top : span ℚ (.range fun (ω : Subtype p) (k : S) => chi ω k.1) = ⊤ := by_contra fun n => by
    obtain ⟨u, n, k⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have := (exists_chi E).choose_spec.2.2 S (fun k => u fun l => if k = l then 1 else 0)
      (h.mono fun ω m => (u.pi_apply_eq_sum_univ _).symm.trans (k (subset_span ⟨⟨ω, m⟩, rfl⟩)))
    exact n (LinearMap.ext fun v => by simp [u.pi_apply_eq_sum_univ v, congrFun this])
  refine ⟨univ.image (ω · |>.1), by simpa using (ω · |>.2), card_image_le.trans (by simpa using li.fintype_card_le_finrank), fun e v z f => ?_⟩
  exact (span_le (p := (Fintype.linearCombination ℚ v ∘ₗ .funLeft ℚ ℚ e).ker)).2 (Set.range_subset_iff.2 fun b => z (ω b) (by simp)) ((sp.trans top).ge (x := f) trivial)

namespace Rational
variable (R : Rational K F E) {a b q : R.G}

theorem commute (q) (s : R.G) : Commute (R.x q) s := Apart.commute (.of_fixed (R.fixed · q))

def poly (S : Finset E) : (S → F) →ₗ[Fᵐᵒᵖ] R.G := comb F fun k : S => R.x k

theorem poly_apply (c : S → F) : R.poly S c = ∑ k : S, R.x k * emb F R.G (c k) := by simp [poly]

theorem lim_poly (c : S → F) : R.lim (R.poly S c) = UltraPower.mk late (eval K S · c) := by
  simp only [poly_apply, eval_apply, map_sum, map_mul, lim_x, limEmb₂]; exact Pads.sum_mk ..

theorem Rk_le {Z : Submodule Fᵐᵒᵖ (S → F)} (h : ∀ v ∈ Z, ‖R.poly S v‖ ≤ r) : Rk Z ⊥ ≤ #S * .ofReal r := Rk.le_of_fg fun Z l g => by
  obtain ⟨m, c, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 g
  obtain ⟨z, mem, d⟩ := exists_sample F ((Set.finite_range c).image (R.poly S))
  obtain ⟨v, k, rfl⟩ := (Submodule.span_image _).le mem
  obtain ⟨y, e⟩ := UltraPower.mk_surjective late (R.lim (R.poly S v))
  have this b : ∃ w : ℕ → F, Tendsto ((eval K S · (c b)) - y * w) late (𝓝 0) := by
    simpa only [← UltraPower.mk_eq_zero, map_sub, map_mul, sub_eq_zero, e, ← R.lim_poly] using
      (UltraPower.mk_surjective late).exists.1 (map_dvd R.lim (d _ ⟨_, ⟨b, rfl⟩, rfl⟩))
  choose w small using this
  refine ge_of_tendsto (x := 𝓝[>] r) (ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal nhdsWithin_le_nhds) (by simp)) (eventually_mem_nhdsWithin.mono fun t lt => ?_)
  obtain ⟨β, good, card, zero⟩ := exists_points K F S (p := fun ω => ∃ z, ‖z‖ ≤ t ∧ ∀ b, z ∣ eval K S ω (c b)) <| by
    filter_upwards [((UltraPower.tendsto_rank late y).add (tendsto_finsetSum univ fun b _ => (small b).norm)).eventually_le_const (u := t)
      (by simpa [e] using (h v (l k)).trans_lt lt)] with ω n
    obtain ⟨z, d, l⟩ := exists_dvd_all univ (Option.elim · (y ω) fun b => eval K S ω (c b) - y ω * w b ω)
    exact ⟨z, l.trans (by simpa using n), fun b => (dvd_sub_left ((d none (mem_univ _)).mul_right _)).1 (d (some b) (mem_univ _))⟩
  choose z n d using good
  have inj : (LinearMap.pi fun ω : β => eval (F := F) K S ω).ker = ⊥ := LinearMap.ker_eq_bot'.2 fun v e => funext fun k => by
    simpa [Pi.single_apply] using zero id v (fun ω m => (eval_apply ..).symm.trans (congrFun e ⟨ω, m⟩)) (Pi.single k 1)
  rw [← inj, ← Rk.map_bot]
  refine (Rk.mono_left (X' := .pi .univ fun ω : β => img (z ω ω.2)) ((Submodule.map_span_le ..).2 (Set.forall_mem_range.2 fun j ω _ => mem_img.2 (d _ ω.2 j)))).trans ?_
  grw [Mx.Rk_pi_bot, sum_le_card_nsmul _ _ (.ofReal t) fun b _ => (Rk_img _).trans_le (ENNReal.ofReal_le_ofReal (n ..)), nsmul_eq_mul]
  exact mul_le_mul' (by simpa using card) le_rfl

theorem card_le {Z : Submodule Fᵐᵒᵖ (S → F)} (h : ∀ v ∈ Z, ‖R.poly S v‖ ≤ r) {c} (p : 0 ≤ c) (l : Rk ⊤ Z ≤ .ofReal c) : #S ≤ c + #S * r := by
  have z := (norm_nonneg _).trans (h 0 (zero_mem _))
  have := add_le_add l (R.Rk_le h)
  rw [Rk.add_of_le le_top bot_le, Rk_top_pi] at this
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_add p (by positivity)]
  simpa [ENNReal.ofReal_mul] using this

theorem isFree : Powers.IsFree F R.x := fun S a y => by
  refine le_trans (by simp [Mx.Rk_pi_bot, ENNReal.ofReal_sum_of_nonneg, S.sum_attach fun k => ‖a k‖ₑ]) <|
    (Rk.triangle (.pi .univ fun k : S => img (a k)) ((ideal F y).comap (R.poly S)) ⊥).trans (add_le_add ?_ (R.Rk_le fun _ ⟨_, e⟩ => e ▸ rank_mul_le_left ..))
  rw [← Rk.map_left, ← Submodule.iSup_map_single]
  exact Rk.mono_left (Submodule.map_le_iff_le_comap.2 (iSup_le fun k => Submodule.map_le_iff_le_comap.2
    (img_le.2 (Submodule.mem_comap.2 (Submodule.mem_comap.2 (subset_span ⟨k, k.2, by simp [poly_apply, Pi.single_apply, apply_ite]⟩))))))

theorem range_poly : (R.poly S).range = span Fᵐᵒᵖ (R.x '' S) := le_antisymm
  (by rintro _ ⟨c, rfl⟩; rw [poly_apply]; exact sum_mem fun k _ => Submodule.smul_mem _ (op (c k)) (subset_span (Set.mem_image_of_mem R.x k.2)))
  (span_le.2 (Set.image_subset_iff.2 fun k m => ⟨Pi.single ⟨k, m⟩ 1, by simp [poly_apply, Pi.single_apply, apply_ite]⟩))

variable {R} in
theorem mul_mem {A B C : Set E} (h : ∀ k ∈ A, ∀ l ∈ B, k + l ∈ C) (m : a ∈ span Fᵐᵒᵖ (R.x '' A)) (n : b ∈ span Fᵐᵒᵖ (R.x '' B)) : a * b ∈ span Fᵐᵒᵖ (R.x '' C) := by
  refine (span_le (p := (span _ _).comap (lmul F a))).2 (Set.image_subset_iff.2 fun l j => show a * R.x l ∈ span _ _ from ?_) n
  rw [← R.commute]
  exact (span_le (s := R.x '' A) (p := (span Fᵐᵒᵖ (R.x '' C)).comap (lmul F (R.x l)))).2
    (Set.image_subset_iff.2 fun k i => Submodule.mem_comap.2 (subset_span ⟨_, h k i l j, by rw [add_comm]; exact R.x.map_add_eq_mul ..⟩)) m

abbrev polys : Submodule Fᵐᵒᵖ R.G := span Fᵐᵒᵖ (R.x '' .univ)

theorem emb_mem_polys (s) : emb F R.G s ∈ R.polys := by simpa using R.polys.smul_mem (op s) (subset_span (Set.mem_image_of_mem R.x (Set.mem_univ 0)))

def IsFraction (a : R.G) : Prop := ∀ ε > 0, ∃ q ∈ R.polys, IsUnit q ∧ ∃ p ∈ R.polys, ‖a * q - p‖ ≤ ε

variable {R}

theorem exists_support (m : a ∈ R.polys) (n : b ∈ R.polys) : ∃ S : Finset E, a ∈ span Fᵐᵒᵖ (R.x '' S) ∧ b ∈ span Fᵐᵒᵖ (R.x '' S) := by
  have {a} (m : a ∈ R.polys) : ∀ᶠ S : Finset E in atTop, a ∈ span Fᵐᵒᵖ (R.x '' S) := Submodule.span_induction
    (fun _ ⟨k, _, e⟩ => (eventually_ge_atTop {k}).mono fun _ l => subset_span ⟨k, by simpa using l, e⟩) (by simp)
    (fun _ _ _ _ a b => (a.and b).mono fun _ h => add_mem h.1 h.2) (fun c _ _ a => a.mono fun _ => Submodule.smul_mem _ c) m
  exact ((this m).and (this n)).exists

theorem ore {q : R.Gˣ} (m : ↑q ∈ R.polys) (n : a ∈ R.polys) : R.IsFraction (↑q⁻¹ * a) := fun ε p => by
  obtain ⟨A, m, n⟩ := exists_support m n
  obtain ⟨T, S, pos, card, add⟩ := Cover.Model.exists_folner A (lt_add_of_pos_right 1 (half_pos p))
  have dim (S : Finset E) : Rk (R.poly S).range ⊥ = #S := by
    have k : Rk (R.poly S).ker ⊥ = 0 := by simpa using R.Rk_le (r := 0) (Z := (R.poly S).ker) (by simp)
    simpa [k, Rk_top_pi] using Rk.range_add_ker (R.poly S)
  have sub {a} (m : a ∈ span Fᵐᵒᵖ (R.x '' A)) : (R.poly T).range.map (lmul F a) ≤ (R.poly S).range := by
    rw [range_poly, range_poly]; rintro _ ⟨b, n, rfl⟩; exact mul_mem add m n
  have mem v : R.poly T v ∈ R.polys := Submodule.span_mono (Set.image_mono (Set.subset_univ _)) (R.range_poly.le ⟨v, rfl⟩)
  obtain ⟨v, ⟨_, ⟨w, rfl⟩, e⟩, big⟩ : ∃ v ∈ (((R.poly T).range.map (lmul F q.1)).comap (lmul F a)).comap (R.poly T), 1 - ε < ‖R.poly T v‖ := by
    by_contra! h
    refine absurd (R.card_le h (c := ε / 2 * #T) (by positivity) ?_) (by nlinarith)
    grw [← Rk.range_left, ← Rk.map_left, sub n]
    have := Rk.add_of_le (sub m) bot_le
    rw [Rk.map_bot, LinearMap.ker_eq_bot.2 q.isUnit.mul_right_injective, dim, dim] at this
    refine ENNReal.le_of_add_le_add_right (by simp) (this.trans_le ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add (by positivity) pos.le]; exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨c, l, u⟩ := exists_isUnit_add F (R.poly T v)
  refine ⟨_, add_mem (mem v) (R.emb_mem_polys c), u, _, mem w, ?_⟩
  grw [mul_add, mul_assoc, ← show q * R.poly T w = a * _ from e, q.inv_mul_cancel_left, add_sub_cancel_left, rank_mul_le_right, OpHom.rank_map]; linarith

theorem isFraction (a : R.G) : R.IsFraction a := by
  have mul {a b} : a ∈ R.polys → b ∈ R.polys → a * b ∈ R.polys := mul_mem (by simp)
  have one : 1 ∈ R.polys := by simpa using R.emb_mem_polys 1
  have poly {a} (m : a ∈ R.polys) : R.IsFraction a := fun ε p => ⟨1, one, isUnit_one, a, m, by simp [p.le]⟩
  have near {a} (h : ∀ ε > 0, ∃ q ∈ R.polys, IsUnit q ∧ ∃ b, R.IsFraction b ∧ ‖a * q - b‖ ≤ ε) : R.IsFraction a := fun ε p => by
    obtain ⟨q, m, u, b, f, l⟩ := h _ (half_pos p)
    obtain ⟨q', n, v, c, k, e⟩ := f _ (half_pos p)
    exact ⟨_, mul m n, u.mul v, c, k, by grw [norm_sub_le_norm_sub_add_norm_sub _ (b * q'), e, ← mul_assoc, ← sub_mul, rank_mul_le_left, l, add_halves]⟩
  refine mul_one a ▸ R.induction (p := fun a => ∀ b ∈ R.polys, R.IsFraction (a * b)) (fun q b m => poly (mul (subset_span (by simp)) m))
    (fun s b m => poly (mul (R.emb_mem_polys s) m)) (fun a a' h k b m => near fun ε p => ?_) (fun a a' h k b m => near fun ε p => ?_) (fun a h b m => near fun ε p => ?_)
    (isClosed_of_closure_subset fun a h b m => near fun ε p => ?_) a 1 one
  · obtain ⟨q, i, u, c, j, l⟩ := h b m ε p
    exact ⟨q, i, u, c + a' * (b * q), fun δ z => let ⟨q', i', u', c', j', l'⟩ := k _ (mul m i) δ z
      ⟨q', i', u', _, add_mem (mul j i') j', by rwa [add_mul, add_sub_add_left_eq_sub]⟩, by simpa [add_mul, mul_assoc] using l⟩
  · obtain ⟨q, i, u, c, j, l⟩ := k b m ε p
    exact ⟨q, i, u, _, h c j, by grw [mul_assoc a, mul_assoc a, ← mul_sub, rank_mul_le_right, l]⟩
  · obtain ⟨q, i, u, c, j, l⟩ := h 1 one _ (half_pos p)
    obtain ⟨e, n, v, eq⟩ := exists_isUnit_add F c
    rw [mul_one] at l
    refine ⟨1, one, isUnit_one, q * (↑v⁻¹ * b), fun δ z => let ⟨q', i', u', c', j', l'⟩ := ore (eq ▸ add_mem j (R.emb_mem_polys e)) m δ z
      ⟨q', i', u', _, mul i j', by grw [mul_assoc q, ← mul_sub, rank_mul_le_right, l']⟩, ?_⟩
    grw [show ↑a⁻¹ * b * 1 - q * (↑v⁻¹ * b) = ↑a⁻¹ * (v - a * q) * (↑v⁻¹ * b) by simp [mul_sub, sub_mul, mul_assoc], rank_mul_le_mid,
      norm_sub_rev, eq, ← sub_sub, norm_sub_le, OpHom.rank_map]
    linarith [norm_sub_norm_le (a * q) c, isUnit_iff_rank.1 (a.isUnit.mul u)]
  · obtain ⟨c, k, l⟩ := Metric.mem_closure_iff.1 h ε p
    exact ⟨1, one, isUnit_one, _, k b m, by grw [mul_one, ← sub_mul, rank_mul_le_left, ← dist_eq_norm, l]⟩

theorem exists_bound {y : ℕ → F} (e : UltraPower.mk late y = R.lim a) {Ω : ℕ → Prop} (h : ∀ᶠ ω in late, Ω ω) (pos : 0 < ε) :
    ∃ β : Finset ℕ, (∀ ω ∈ β, Ω ω) ∧ ∀ b, ∀ r ≥ 0, (∀ ω ∈ β, ‖y ω * b‖ ≤ r) → ‖a * emb F R.G b‖ ≤ r + 3 * ε := by
  obtain ⟨q, m, unit, p, n, near⟩ := isFraction a _ (half_pos pos)
  obtain ⟨A, m⟩ := exists_support m n
  obtain ⟨⟨q, rfl⟩, p, rfl⟩ := R.range_poly ▸ m
  obtain ⟨T, S, big, card, add⟩ := Cover.Model.exists_folner A (lt_add_of_pos_right 1 pos)
  have hom := eventually_all.2 fun i : A × T => chi_add i.1.1 i.2.1
  obtain ⟨β, good, few, zero⟩ := exists_points K F S <| h.and <| hom.and <|
    (UltraPower.tendsto_rank late (y * (eval K A · q) - (eval K A · p))).eventually_le_const (u := ε) <| by
      rw [map_sub, map_mul, e, ← R.lim_poly, ← R.lim_poly, ← map_mul, ← map_sub, OpHom.rank_map]; linarith
  replace zero f v (z : ∀ ω ∈ β, eval K A ω f * eval K T ω v = 0) : R.poly A f * R.poly T v = 0 := by
    have k {ω} (h : ∀ i : A × T, chi ω (i.1.1 + i.2.1) = chi ω i.1.1 * chi ω i.2.1) : eval K A ω f * eval K T ω v = ∑ i : A × T, rat K F (chi ω (i.1.1 + i.2.1)) * (f i.1 * v i.2) := by
      simp only [eval_apply, sum_mul_sum, h, Fintype.sum_prod_type, map_mul, (commute_rat ..).symm.mul_mul_mul_comm (rat K F _) (v _)]
    refine R.lim.injective ?_
    rw [map_mul, lim_poly, lim_poly, ← map_mul, map_zero, ← map_zero (UltraPower.mk late)]
    exact UltraPower.mk_congr _ (hom.mono fun ω h => (k h).trans <|
      zero (fun i : A × T => ⟨_, add _ i.1.2 _ i.2.2⟩) _ (fun ω m => (k (good ω m).2.1).symm.trans (z ω m)) (chi ω ·.1))
  refine ⟨β, fun ω m => (good ω m).1, fun b r r0 small => ?_⟩
  obtain ⟨c, reg⟩ := OpField.regular b
  have this (ω : β) : ∃ w : F, ‖w‖ ≤ min 1 (1 - ‖b‖ + r + ε) ∧ ∀ z, w * z = 0 → (1 - b * c) * eval K A ω q * z = 0 ∧ eval K A ω p * z = 0 := by
    obtain ⟨w, k, l⟩ := exists_fix_all univ ![(1 - b * c) * eval K A ω q, y ω * b * (c * eval K A ω q), y ω * eval K A ω q - eval K A ω p]
    refine ⟨w, le_min (rank_le_one _) (l.trans ((Fin.sum_univ_three _).trans_le (add_le_add_three ((rank_mul_le_left ..).trans_eq ?_)
      ((rank_mul_le_left ..).trans (small ω ω.2)) (good ω ω.2).2.2))), fun z e => ?_⟩
    · rw [rank_one_sub (by rw [← mul_assoc, reg]), rank_mul_quasi reg]
    replace k i := (congrArg (· * z) (k i (mem_univ _))).symm.trans ((mul_assoc ..).trans (mul_eq_zero_of_right _ e))
    exact ⟨k 0, by linear_combination (norm := (simp; noncomm_ring)) y ω * k 0 + k 1 - k 2⟩
  choose w n k using this
  have one := sub_nonneg.2 (rank_le_one b)
  have := R.card_le (Z := ⨅ ω : β, (LinearMap.mulLeft Fᵐᵒᵖ (w ω) ∘ₗ eval K T ω).ker) (r := ‖b‖ + ε - ‖a * emb F R.G b‖) (c := #β * min 1 (1 - ‖b‖ + r + ε))
    (fun v m => ?_) (by positivity) ?_
  · grw [few, card] at this
    exact le_of_mul_le_mul_left (by nlinarith [min_le_left 1 (1 - ‖b‖ + r + ε), min_le_right 1 (1 - ‖b‖ + r + ε), mul_pos pos big]) big
  · replace k (ω : β) := k ω _ ((Submodule.mem_iInf _).1 m ω)
    have x := zero (fun i => (1 - b * c) * q i) v fun ω m => .trans (by simp only [eval_apply (S := A), mul_sum, (commute_rat (K := K) _ (1 - b * c)).left_comm]) (k ⟨ω, m⟩).1
    replace x : emb F R.G b * (emb F R.G c * (R.poly A q * R.poly T v)) = R.poly A q * R.poly T v := by
      rw [show (R.poly A fun i => (1 - b * c) * q i) = emb F R.G (1 - b * c) * R.poly A q by simp only [poly_apply, map_mul, (R.commute ..).left_comm, mul_sum]] at x
      exact .symm (by simpa [sub_mul, mul_assoc, sub_eq_zero] using x)
    have f := rank_frobenius a (emb F R.G b) (emb F R.G c * (R.poly A q * R.poly T v))
    have g := (rank_mul_le_left _ (R.poly T v)).trans near
    rw [mul_assoc a, x, rank_unit_mul unit, OpHom.rank_map] at f
    rw [sub_mul, zero p v fun ω m => (k ⟨ω, m⟩).2, sub_zero, mul_assoc] at g
    linarith
  · grw [Rk.iInf_le_sum, ENNReal.ofReal_mul (by simp), sum_le_card_nsmul _ _ (.ofReal (min 1 (1 - ‖b‖ + r + ε))) fun ω _ => ?_]
    · simp
    grw [← Rk.map_bot, ← n ω]
    exact (Rk.mono_left (by rintro _ ⟨v, -, rfl⟩; exact mem_img.2 (dvd_mul_right ..))).trans_eq (Rk_img _)

variable {K' F' : Type} [OpField K'] [OpField F'] [Consts K' F'] [Algebra ℚ K'] (R) (R' : Rational K' F' E) (c : Change K F K' F')

theorem mem_range {L M : Type} [OpField L] [OpField M] (φ : R.G →ₒ L) (ψ : M →ₒ L) (new : ∀ q, φ (R.x q) ∈ Set.range ψ) (old : ∀ s, φ (emb F R.G s) ∈ Set.range ψ) :
    ∀ a, φ a ∈ Set.range ψ :=
  R.induction new old (fun _ _ ⟨a, x⟩ ⟨b, y⟩ => ⟨a + b, by simp [x, y]⟩) (fun _ _ ⟨a, x⟩ ⟨b, y⟩ => ⟨a * b, by simp [x, y]⟩) (fun a ⟨b, e⟩ => by
      obtain ⟨b, rfl⟩ : IsUnit b := isUnit_iff_rank.2 (by rw [← ψ.rank_map, e, φ.rank_map, isUnit_iff_rank.1 a.isUnit])
      exact ⟨↑b⁻¹, (a.isUnit.map φ).mul_left_cancel (by rw [← map_mul, ← e, ← map_mul]; simp)⟩)
    (ψ.isometry.isClosedEmbedding.isClosed_range.preimage φ.continuous)

theorem exists_lift : ∃ e : Change K R.G K' R'.G, e.j = c.j ∧ (∀ q, e.hom (R.x q) = R'.x q) ∧ ∀ s, e.hom (emb F R.G s) = emb F' R'.G (c.hom s) := by
  let φ := (UltraPower.map late c.hom).comp R.lim
  have new q : R'.lim (R'.x q) = φ (R.x q) := by
    simp only [φ, OpHom.comp_apply, lim_x, UltraPower.map_mk, Subsingleton.elim (rat K' F') (c.hom.toRingHom.comp (rat K F))]; rfl
  have old s : R'.lim (emb F' R'.G (c.hom s)) = φ (emb F R.G s) := by simp [φ, limEmb₂]
  obtain ⟨i, e⟩ := Variety.exists_lift R'.lim φ (R.mem_range _ _ (fun q => ⟨_, new q⟩) fun s => ⟨_, old s⟩)
  replace old s : i (emb F R.G s) = emb F' R'.G (c.hom s) := R'.lim.injective (by rw [e, old])
  refine ⟨⟨c.j, i, by simp [← R.const, ← R'.const, old, c.const], fun a s ε p => ?_⟩, rfl, fun q => R'.lim.injective (by rw [new, ← e]), old⟩
  have z := div_pos p (by simp : (0 : ℝ) < 5)
  choose y rep using fun x => UltraPower.mk_surjective late (R.lim x)
  choose β good le using fun x => exists_bound (rep x) ((UltraPower.tendsto_rank late ((c.hom <| y x ·) * fun _ => emb K' F' a)).eventually_le_const
    (u := ‖i x * emb K' R'.G a‖ + ε / 5) (by rw [← R'.lim.rank_map, map_mul, map_mul, e, ← R'.const, limEmb₂]; simpa [φ, ← rep] using p)) z
  classical
  obtain ⟨b, l, h⟩ := c.shadow a (s.biUnion fun x => (β x).image (y x)) _ z
  refine ⟨b, by linarith, fun x m => R.const b ▸ (le x _ (‖i x * emb K' R'.G a‖ + ε / 5 + ε / 5) (by positivity) fun ω k => ?_).trans (by linarith)⟩
  exact (h _ (mem_biUnion.2 ⟨x, m, mem_image_of_mem _ k⟩)).trans (add_le_add (good x ω k) le_rfl)

def lift : Change K R.G K' R'.G := (R.exists_lift R' c).choose

@[simp] theorem lift_j : (R.lift R' c).j = c.j := (R.exists_lift R' c).choose_spec.1

@[simp] theorem lift_x (q) : (R.lift R' c).hom (R.x q) = R'.x q := (R.exists_lift R' c).choose_spec.2.1 q

@[simp] theorem lift_hom_emb (s) : (R.lift R' c).hom (emb F R.G s) = emb F' R'.G (c.hom s) := (R.exists_lift R' c).choose_spec.2.2 s

abbrev change : Change K F K R.G := .same (emb F R.G) R.const

end Rational

variable (K F E) in
irreducible_def rational [HasPoints K F] : Rational K F E := Classical.arbitrary _

end FormsAsCovers.Summit.Line
