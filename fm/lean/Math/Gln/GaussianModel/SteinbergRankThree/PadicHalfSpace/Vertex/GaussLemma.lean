import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Vertex.ResiduePlane

noncomputable section
namespace SteinbergRankThree.Half.Vertex
open scoped NNReal
open Function MvPolynomial
open Submodule (span subset_span span_le)

variable [Datum] {𝕜 : Coef} {f g : Hs → Cl} {r : ℝ≥0}

def bar : MvPolynomial (Fin 2) 𝕜.int →+* Plane := (aeval xy).toRingHom.comp (map (resHom 𝕜))

theorem bar_apply (P) : bar P = aeval xy (map (resHom 𝕜) P) := rfl
theorem aeval_le (z : region Hs 0) (P : MvPolynomial _ 𝕜.int) : ‖aeval (coord z.1) P‖₊ ≤ 1 := (res_aeval (coord_le z.2) P).1
theorem ev_bar (z) (P : MvPolynomial _ 𝕜.int) : ev z (bar P) = res (aeval (coord z.1) P) := (ev_aeval ..).trans (res_aeval (coord_le z.2) P).2.symm

theorem nnnorm_aeval (z : region Hs 0) {Q : MvPolynomial _ 𝕜.int} (u : IsUnit (bar Q)) : ‖aeval (coord z.1) Q‖₊ = 1 :=
  res_ne_zero.1 (ev_bar z Q ▸ (u.map _).ne_zero)

theorem exists_content (P : MvPolynomial (Fin 2) 𝕜.field) : ∃ c ∈ 𝕜, ∃ Q : MvPolynomial _ 𝕜.int, bar Q ≠ 0 ∧ ∀ x, aeval x P = c * aeval x Q := by
  obtain rfl | n := eq_or_ne P 0
  · exact ⟨0, by simp, 1, by simp⟩
  obtain ⟨α, m, l⟩ := P.support.exists_max_image (fun α => ‖(P.coeff α).1‖₊) (by simpa)
  have n : (P.coeff α).1 ≠ 0 := by simpa using m
  obtain ⟨Q, e⟩ : C (P.coeff α).1⁻¹ * map (algebraMap _ Cl) P ∈ Set.range (map (algebraMap 𝕜.int Cl)) := by
    refine mem_range_map_iff_coeffs_subset.2 fun _ h => ?_
    obtain ⟨β, -, rfl⟩ := mem_coeffs_iff.1 h
    rw [coeff_C_mul, coeff_map]
    refine ⟨⟨_, mul_mem (by simp) (by simp), ?_⟩, rfl⟩
    by_cases k : P.coeff β = 0
    · simp [k]
    · rw [nnnorm_mul, nnnorm_inv]; exact inv_mul_le_one_of_le₀ (l β (by simpa)) zero_le
  refine ⟨_, (P.coeff α).2, Q, fun z => ?_, fun x => by rw [← aeval_map_algebraMap Cl x Q, e, map_mul, aeval_map_algebraMap]; simp [n]⟩
  have o : Q.coeff α = 1 := FaithfulSMul.algebraMap_injective _ Cl (by rw [← coeff_map, e]; simp [coeff_map, n])
  simpa [coeff_map, o] using congr(($(chart.indep.eq_zero_of_aeval_eq_zero _ z)).coeff α)

theorem exists_frac (h : IsFn 𝕜 f) : ∃ (P : MvPolynomial (Fin 2) 𝕜.field) (Q : MvPolynomial _ 𝕜.int),
    IsUnit (bar Q) ∧ ∀ z, aeval (coord z) P = f z * aeval (coord z) Q := by
  induction h using IsFn.induction with
  | const c h => exact ⟨C ⟨c, h⟩, 1, by simp⟩
  | coord i => exact ⟨X i, 1, by simp⟩
  | wall _ h =>
    have n := wall_ne_zero h
    obtain ⟨a, h, rfl⟩ := h
    obtain ⟨Q, p, q⟩ := exists_wall 𝕜 h
    exact ⟨1, Q, by rw [bar_apply, p]; exact isUnit_line h, fun z => by rw [q, inv_mul_cancel₀ (n z), map_one]⟩
  | add _ _ _ _ a b =>
    obtain ⟨⟨P, Q, u, a⟩, R, S, v, b⟩ := And.intro a b
    let i : 𝕜.int →+* 𝕜.field := 𝕜.int.subtype.codRestrict _ fun c => c.2.1
    have k (x : Fin 2 → Cl) (Q) : aeval x (map i Q) = aeval x Q := eval₂_map ..
    exact ⟨P * map i S + R * map i Q, Q * S, by simp [u, v], fun z => by simp only [map_add, map_mul, a, b, k]; ring⟩
  | mul _ _ _ _ a b =>
    obtain ⟨⟨P, Q, u, a⟩, R, S, v, b⟩ := And.intro a b
    exact ⟨P * R, Q * S, by simp [u, v], fun z => by simp only [map_mul, a, b]; ring⟩

theorem gauss (h : f ∈ Sec 𝕜 (region Hs 0) 1) : ∃ (c : 𝕜.int) (P Q : MvPolynomial _ 𝕜.int), IsUnit (bar Q) ∧
    (∀ z, f z * aeval (coord z) Q = aeval (coord z) P) ∧ (∀ z : region Hs 0, ‖f z‖₊ ≤ ‖c.1‖₊) ∧ ∃ z : region Hs 0, ‖f z‖₊ = ‖c.1‖₊ := by
  obtain ⟨P, Q, u, e⟩ := exists_frac h.1
  obtain ⟨c, m, R, n, k⟩ := exists_content P
  have l (z : region Hs 0) : ‖f z‖₊ = ‖c‖₊ * ‖aeval (coord z.1) R‖₊ := by rw [← nnnorm_mul, ← k, e, nnnorm_mul, nnnorm_aeval z u, mul_one]
  obtain ⟨z, n⟩ := not_forall.1 (mt plane_ext n)
  rw [map_zero, ev_bar] at n
  have n : ‖f z‖₊ = ‖c‖₊ := by rw [l, res_ne_zero.1 n, mul_one]
  let c : 𝕜.int := ⟨c, m, n ▸ h.2 z z.2⟩
  exact ⟨c, c • R, Q, u, fun z => by rw [← e, k, map_smul]; rfl, fun z => (l z).trans_le (mul_le_of_le_one_right' (aeval_le z R)), z, n⟩

def red (f : Hs → Cl) : Plane := Classical.epsilon fun φ => ∀ z, ev z φ = res (f z)

theorem ev_red (h : f ∈ Sec 𝕜 (region Hs 0) 1) : ∀ z, ev z (red f) = res (f z) := by
  obtain ⟨-, P, Q, u, e, -⟩ := gauss h
  obtain ⟨φ, k⟩ := u.dvd (a := bar P)
  refine Classical.epsilon_spec (p := fun φ => ∀ z, ev z φ = res (f z)) ⟨φ, fun z => (u.map (ev z)).mul_left_cancel ?_⟩
  rw [← map_mul, ← k, ev_bar, ev_bar, ← e, res_mul (h.2 z z.2) (aeval_le z Q), mul_comm]

theorem red_eq {φ} (h : f ∈ Sec 𝕜 (region Hs 0) 1) (k : ∀ z : region Hs 0, res (f z) = ev z φ) : red f = φ :=
  plane_ext fun z => (ev_red h z).trans (k z)

@[simp] theorem red_zero : red 0 = 0 := red_eq (𝕜 := ⊥) (zero_mem _) (by simp)
@[simp] theorem red_one : red 1 = 1 := red_eq (Integral ⊥ _).one_mem (by simp)

theorem red_add (a : f ∈ Sec 𝕜 (region Hs 0) 1) (b : g ∈ Sec 𝕜 (region Hs 0) 1) : red (f + g) = red f + red g :=
  red_eq (add_mem a b) fun z => by rw [map_add, ev_red a, ev_red b]; exact res_add (a.2 z z.2) (b.2 z z.2)

theorem red_mul (a : f ∈ Sec 𝕜 (region Hs 0) 1) (b : g ∈ Sec 𝕜 (region Hs 0) 1) : red (f * g) = red f * red g :=
  red_eq ((Integral 𝕜 _).mul_mem a b) fun z => by rw [map_mul, ev_red a, ev_red b]; exact res_mul (a.2 z z.2) (b.2 z z.2)

theorem red_smul (c : 𝕜.int) (a : f ∈ Sec 𝕜 (region Hs 0) 1) : red (c • f) = resHom 𝕜 c • red f :=
  red_eq (Submodule.smul_mem _ c a) fun z => by rw [map_smul, ev_red a]; exact res_mul c.2.2 (a.2 z z.2)

theorem red_frac (h : f ∈ Sec 𝕜 (region Hs 0) 1) :
    ∃ P Q : MvPolynomial _ 𝕜.int, IsUnit (bar Q) ∧ red f * bar Q = bar P ∧ ∀ z, f z * aeval (coord z) Q = aeval (coord z) P := by
  obtain ⟨-, P, Q, u, e, -⟩ := gauss h
  exact ⟨P, Q, u, plane_ext fun z => by rw [map_mul, ev_red h, ev_bar, ev_bar, ← e, res_mul (h.2 z z.2) (aeval_le z Q)], e⟩

def Red (M : Submodule 𝕜.int (Hs → Cl)) : Submodule κ Plane := span κ (red '' M)

variable {M N : Submodule 𝕜.int (Hs → Cl)} {H : Submodule κ Plane}

theorem Red_le : Red M ≤ H ↔ ∀ f ∈ M, red f ∈ H := span_le.trans Set.image_subset_iff
theorem red_mem (h : f ∈ M) : red f ∈ Red M := Red_le.1 le_rfl f h
theorem Red_mono (l : M ≤ N) : Red M ≤ Red N := Red_le.2 fun _ h => red_mem (l h)

theorem Red_span {s : Set (Hs → Cl)} (h : s ⊆ Sec 𝕜 (region Hs 0) 1) : Red (span 𝕜.int s) = span κ (red '' s) := by
  refine le_antisymm (Red_le.2 fun f m => ?_) (Submodule.span_mono (Set.image_mono subset_span))
  induction m using Submodule.span_induction with
  | mem f m => exact subset_span ⟨f, m, rfl⟩
  | zero => simp
  | add _ _ a b p q => rw [red_add (span_le.2 h a) (span_le.2 h b)]; exact add_mem p q
  | smul c _ a p => rw [red_smul c (span_le.2 h a)]; exact Submodule.smul_mem _ _ p

variable (M H) in
structure HasRed : Prop where
  le : M ≤ Sec 𝕜 (region Hs 0) 1
  eq : Red M = H

namespace HasRed

theorem one : HasRed (𝕜 := 𝕜) 1 1 := ⟨Submodule.one_le.2 (Integral 𝕜 _).one_mem, by
  rw [Submodule.one_eq_span, Red_span (Set.singleton_subset_iff.2 (Integral 𝕜 _).one_mem)]; simp [Submodule.one_eq_span]⟩

theorem mul {G} (a : HasRed M H) (b : HasRed N G) : HasRed (M * N) (H * G) := by
  have l : M * N ≤ Sec 𝕜 (region Hs 0) 1 := Submodule.mul_le.2 fun _ p _ q => (Integral 𝕜 _).mul_mem (a.le p) (b.le q)
  refine ⟨l, ?_⟩
  rw [Submodule.mul_def] at l
  rw [Submodule.mul_def, Red_span (span_le.1 l), ← a.eq, ← b.eq, Red, Red, Submodule.span_mul_span, ← Set.image2_mul, ← Set.image2_mul,
    Set.image_image2, Set.image2_image_left, Set.image2_image_right]
  exact congrArg _ (Set.image2_congr fun _ p _ q => red_mul (a.le p) (b.le q))

theorem pow (a : HasRed M H) (n : ℕ) : HasRed (M ^ n) (H ^ n) := n.rec one fun _ h => h.mul a

theorem prod {ι : Type} {s : Finset ι} {M : ι → Submodule 𝕜.int (Hs → Cl)} {H : ι → _} (h : ∀ i, HasRed (M i) (H i)) :
    HasRed (∏ i ∈ s, M i) (∏ i ∈ s, H i) := Finset.prod_hom_rel one fun i _ _ => (h i).mul

end HasRed

theorem Red_le_of_small (h : N ≤ Sec 𝕜 (region Hs 0) 1) (l : r < 1) (k : M ≤ N ⊔ Sec 𝕜 (region Hs 0) fun _ => r) : Red M ≤ Red N := by
  refine Red_le.2 fun _ m => ?_
  obtain ⟨f, a, g, b, rfl⟩ := Submodule.mem_sup.1 (k m)
  have c : g ∈ Sec 𝕜 (region Hs 0) 1 := Sec_mono .rfl (fun _ _ => l.le) b
  rw [red_add (h a) c, red_eq (φ := 0) c fun z => by rw [map_zero, res_eq_zero (c.2 z z.2)]; exact (b.2 z z.2).trans_lt l, add_zero]
  exact red_mem a

theorem exists_red_eq (l : N ≤ Sec 𝕜 (region Hs 0) 1) (h : f ∈ Sec 𝕜 (region Hs 0) 1) (m : red f ∈ Red N) : ∃ g ∈ N, red g = red f := by
  let k : Subfield κ := { (resHom 𝕜).range with
    inv_mem' := by
      rintro _ ⟨c, rfl⟩
      by_cases z : resHom 𝕜 c = 0
      · exact ⟨0, by simp [z]⟩
      have n := res_ne_zero.1 z
      refine ⟨⟨c.1⁻¹, by simp, by simp [n]⟩, eq_inv_of_mul_eq_one_right ?_⟩
      rw [← map_mul]; exact (congrArg res (mul_inv_cancel₀ (nnnorm_ne_zero_iff.1 (by simp [n])))).trans res_one }
  obtain ⟨π, o⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero (α := κ))
  obtain ⟨s, t, a, e⟩ := (Submodule.mem_span_image_iff_exists_fun κ).1 m
  choose b c using fun i => (π (a i)).2
  choose P Q u p _ using fun i : s => red_frac (l (t i.2))
  obtain ⟨R, S, v, q, -⟩ := red_frac h
  choose T d using fun i => (Finset.dvd_prod_of_mem Q (Finset.mem_univ i)).mul_left S
  have j (a : s → κ) : ∑ i, a i • red i = red f ↔ ∑ i, a i • map (resHom 𝕜) (P i * T i) = map (resHom 𝕜) (R * ∏ i, Q i) := by
    have w : IsUnit (bar (S * ∏ i, Q i)) := by simp [u, v]
    rw [← w.mul_left_inj, ← Injective.eq_iff chart.indep, Finset.sum_mul, map_sum]
    refine Eq.congr (Finset.sum_congr rfl fun i _ => ?_) (by rw [← bar_apply, map_mul, map_mul, ← q, mul_assoc])
    rw [d i, map_smul, ← bar_apply, map_mul, map_mul, ← p, smul_mul_assoc, mul_assoc]
  have n (i : s) := N.smul_mem (b i) (t i.2)
  refine ⟨∑ i, b i • i.1, sum_mem fun i _ => n i, .trans ?_ ((j fun i => resHom 𝕜 (b i)).2 (ext _ _ fun α => ?_))⟩
  · exact (Finset.sum_hom_rel (r := fun g φ => g ∈ N ∧ red g = φ) (by simp) fun i _ _ h =>
      ⟨add_mem (n i) h.1, by rw [red_add (l (n i)) (l h.1), h.2, red_smul _ (l (t i.2))]⟩).2
  have w (x c) : (π (x * resHom 𝕜 c) : κ) = π x * resHom 𝕜 c := by
    rw [mul_comm x, mul_comm (π x).1]; exact congrArg Subtype.val (π.map_smul ⟨_, c, rfl⟩ x)
  have w' (c) : (π (resHom 𝕜 c) : κ) = resHom 𝕜 c := by simpa [o] using w 1 c
  simpa only [coeff_sum, coeff_smul, coeff_map, smul_eq_mul, map_sum, AddSubmonoidClass.coe_finsetSum, w, w', c] using congr((π (($((j a).1 e)).coeff α)).1)

theorem exists_uniformizer (𝕜 : Coef) : ∃ π : 𝕜.int, ‖π.1‖₊ < 1 ∧ ∀ c ∈ 𝕜, ‖c‖₊ < 1 → ‖c‖₊ ≤ ‖π.1‖₊ := by
  have := FiniteDimensional.proper ℚ_[ℓ] 𝕜.field
  obtain ⟨π, m, h⟩ := (Metric.isCompact_of_isClosed_isBounded (IsUltrametricDist.isClosed_ball (0 : 𝕜.field) 1) Metric.isBounded_ball).exists_isMaxOn
    ⟨0, by simp⟩ continuous_norm.continuousOn
  have m : ‖π.1‖₊ < 1 := mem_ball_zero_iff.1 m
  exact ⟨⟨π, π.2, m.le⟩, m, fun c k l => h (a := ⟨c, k⟩) (mem_ball_zero_iff.2 l)⟩

theorem exists_generators (l : M ≤ Sec 𝕜 (region Hs 0) 1) [Module.Finite κ H] (p : 0 < r)
    (h : ∀ c : 𝕜.int, r < ‖c.1‖₊ → ∀ f ∈ Sec 𝕜 (region Hs 0) 1, c • f ∈ M → red f ∈ H) :
    ∃ t : Finset (Hs → Cl), (∀ g ∈ t, g ∈ M) ∧ t.card ≤ Module.finrank κ H ∧ M ≤ span 𝕜.int t ⊔ Sec 𝕜 (region Hs 0) fun _ => r := by
  classical
  obtain ⟨π, o, u⟩ := exists_uniformizer 𝕜
  let Q (j : ℕ) (t : Finset (Hs → Cl)) := Sec 𝕜 (region Hs 0) 1 ⊓ (span 𝕜.int (t : Set (Hs → Cl))).comap (LinearMap.lsmul _ _ (π ^ j))
  let G (j : ℕ) (t : Finset (Hs → Cl)) :=
    (∀ g ∈ t, g ∈ M) ∧ t.card ≤ Module.finrank κ ↥(H ⊓ Red (Q j t)) ∧ M ≤ span 𝕜.int t ⊔ Sec 𝕜 (region Hs 0) fun _ => ‖π.1‖₊ ^ j
  have b {j t} (g : G j t) := g.2.1.trans (Submodule.finrank_mono inf_le_left)
  by_contra no
  have big {j t} (g : G j t) : r < ‖π.1‖₊ ^ j := lt_of_not_ge fun k => no ⟨t, g.1, b g, g.2.2.trans (sup_le_sup_left (Sec_mono .rfl fun _ _ => k) _)⟩
  suffices ∀ j, ∃ t, G j t from let ⟨j, k⟩ := NNReal.exists_pow_lt_of_lt_one p o; (this j).elim fun _ g => (big g).asymm k
  refine Nat.rec ⟨∅, by simp, by simp, le_sup_of_le_right (by simpa only [pow_zero, Pi.one_def] using l)⟩ fun j e => ?_
  obtain ⟨t, g : G j t, m⟩ := (measure fun t : Finset (Hs → Cl) => Module.finrank κ H - t.card).wf.has_min {t | G j t} e
  refine ⟨t, g.1, g.2.1.trans (Submodule.finrank_mono (inf_le_inf_left _ (Red_mono fun f k => ⟨k.1, ?_⟩))), fun f k => ?_⟩
  · exact Set.mem_of_eq_of_mem (x := π ^ (j + 1) • f) (by rw [pow_succ', mul_smul]; rfl) ((span 𝕜.int (t : Set (Hs → Cl))).smul_mem π k.2)
  obtain ⟨f, a, f', c, rfl⟩ := Submodule.mem_sup.1 (g.2.2 k)
  refine add_mem (Submodule.mem_sup_left a) ?_
  replace k := (M.add_mem_iff_right (span_le.2 g.1 a)).1 k
  obtain ⟨f, i, rfl⟩ : ∃ f ∈ Sec 𝕜 (region Hs 0) 1, π ^ j • f = f' :=
    ⟨fun z => (π.1 ^ j)⁻¹ * f' z, ⟨(isFn_const (inv_mem (π ^ j).2.1)).mul c.1, fun z m => by simpa using inv_mul_le_one_of_le₀ (c.2 z m) zero_le⟩,
      funext fun z => mul_inv_cancel_left₀ (a := π.1 ^ j) (nnnorm_pos.1 (nnnorm_pow π.1 j ▸ p.trans (big g))) _⟩
  obtain ⟨f', q, e⟩ := exists_red_eq (N := Q j t) inf_le_left i <| by_contra fun n => by
    have s : span 𝕜.int (t : Set (Hs → Cl)) ≤ span 𝕜.int (insert (π ^ j • f) t : Finset _) := Submodule.span_mono (by simp)
    have c := Finset.card_insert_of_notMem (s := t) (a := π ^ j • f) fun k => n (red_mem ⟨i, subset_span k⟩)
    have g : G j (insert (π ^ j • f) t) := by
      refine ⟨Finset.forall_mem_insert .. |>.2 ⟨k, g.1⟩, c.trans_le (g.2.1.trans_lt (Submodule.finrank_lt_finrank_of_lt ?_)), g.2.2.trans (sup_le_sup_right s _)⟩
      exact lt_of_le_not_ge (inf_le_inf_left _ (Red_mono fun _ k => ⟨k.1, s k.2⟩)) fun l =>
        n (l (Submodule.mem_inf.2 ⟨h (π ^ j) (by simpa using big g) f i k, red_mem ⟨i, subset_span (Finset.mem_insert_self ..)⟩⟩)).2
    exact m _ g (show Module.finrank κ H - _ < _ - _ by have := b g; omega)
  rw [← add_sub_cancel f' f, smul_add]
  have d := sub_mem i q.1
  refine Submodule.add_mem_sup q.2 ⟨(Submodule.smul_mem _ _ d).1, fun z m => ?_⟩
  obtain ⟨c, -, -, -, -, v, y, w⟩ := gauss d
  have : red (f - f') = 0 := by simpa [e] using red_add d q.1
  have := (v ⟨z, m⟩).trans (u c c.2.1 (by rw [← w, ← res_eq_zero (d.2 y y.2), ← ev_red d, this, map_zero]))
  exact (nnnorm_mul (π.1 ^ j) ((f - f') z)).trans_le (mul_le_mul' (nnnorm_pow ..).le this)

end SteinbergRankThree.Half.Vertex
