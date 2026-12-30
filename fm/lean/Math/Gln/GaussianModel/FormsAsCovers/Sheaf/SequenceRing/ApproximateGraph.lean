import Gln.GaussianModel.FormsAsCovers.Sheaf.SequenceRing.LineSpan
import Gln.GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.Defs

noncomputable section

namespace FormsAsCovers.Sheaf.Ring

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Function Polynomial Filter Topology
open Grand.Toric (seg)
open scoped ENNReal

section
variable {A : Type} [Ring A] {Λ x : A} {p : A[X]}

def scale (Λ : A) (p : A[X]) : A[X] := p.comp (monomial 1 Λ)

theorem scale_monomial (n a) : scale Λ (monomial n a) = monomial n (a * Λ ^ n) := by simp [scale, monomial_pow]
theorem scale_add (p q) : scale Λ (p + q) = scale Λ p + scale Λ q := add_comp

theorem coeff_scale (j) : (scale Λ p).coeff j = p.coeff j * Λ ^ j := by
  induction p using Polynomial.induction_on' with
  | add p q a b => simp [scale_add, a, b, add_mul]
  | monomial n a => by_cases e : n = j <;> simp [scale_monomial, coeff_monomial, e]

theorem eval_scale (c : Commute Λ x) : (scale Λ p).eval x = p.eval (Λ * x) := by
  induction p using Polynomial.induction_on' with
  | add p q a b => simp [scale_add, a, b]
  | monomial n a => simp [scale_monomial, c.mul_pow, mul_assoc]

theorem natDegree_scale : (scale Λ p).natDegree ≤ p.natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun _ l => by simp [coeff_scale, coeff_eq_zero_of_natDegree_lt l]

end

variable {K E κ : Type} [OpField K] [AddCommGroup E] [Module ℚ E] [Fintype κ] {d J Z n : ℕ} {Y : Variety K E d} {A D W h h' : Val E → ℝ} {ε : ℚ} {ψ : E}

theorem exists_polynomial (p : IsPolytope D) {s} (m : s ∈ Y.𝒜 (D + (J + 1 : ℝ) • seg ψ)) :
    ∃ p : Y.Lim[X], p.natDegree ≤ J ∧ (∀ j, p.coeff j ∈ Y.𝒜 (D + seg ψ)) ∧ p.eval (Y.unit ψ) = s := by
  induction J generalizing s with
  | zero => exact ⟨C s, by simp, fun j => by cases j <;> simp_all, eval_C⟩
  | succ J ih =>
    obtain ⟨a, x, b, y, rfl⟩ := AddSubgroup.mem_sup.1 <| (Y.𝒜_exact (D := D + (J : ℝ) • seg ψ + Toric.lin ψ) (by fun_prop) ψ).2.ge <|
      Y.𝒜_mono (fun G => by simp [seg, add_mul]; grind) m
    obtain ⟨p, l, c, e⟩ := ih (mul_mem_𝒜 x (Y.unit_mem (φ := -ψ) fun _ => le_rfl) fun G => by simp [seg, add_mul]; grind)
    obtain ⟨q, l', c', rfl⟩ := ih (Y.𝒜_mono (fun G => by simp [seg, add_mul]; grind) y)
    refine ⟨p * X + q, natDegree_add_le_of_degree_le (natDegree_mul_le_of_le l natDegree_X_le) (by omega), fun j => ?_, by simp [e, mul_assoc, ← AddChar.map_add_eq_mul]⟩
    cases j <;> simp [c, c', add_mem]

theorem exists_monomial (p : IsPolytope D) {φ : E} (m : ∀ G : Val E, G φ ≤ D G + (J + 1) * seg ψ G) : ∃ j ≤ J, ∀ G : Val E, G (φ - j • ψ) ≤ D G + seg ψ G := by
  induction J generalizing φ with
  | zero => simpa using m
  | succ J ih =>
    obtain l | l := le_half (D := D + (J : ℝ) • seg ψ + Toric.lin ψ) (φ := ψ) (ψ := φ) (by fun_prop) fun G => (m G).trans (by simp [seg, add_mul]; grind)
    · obtain ⟨j, a, b⟩ := ih (φ := φ - ψ) fun G => by grw [map_sub, l G]; simp [seg, add_mul]; grind
      exact ⟨j + 1, by omega, by rwa [succ_nsmul', ← sub_sub]⟩
    · exact (ih fun G => (l G).trans (by simp [seg, add_mul]; grind)).imp fun _ => .imp_left Nat.le_succ_of_le

namespace Line

variable (S : Line κ J Z Y h ε)

def columns (θ : Bool → Y.Lim) (n : ℕ) : Submodule (UltraPower K late)ᵐᵒᵖ (Bool → Y.Lim) where
  carrier := {g | ∀ ξ ∈ Y.Γ ((n : ℝ) • h), ∃ v ∈ box J Y h (2 * n + 3), ∀ b, value (Values K)ᵐᵒᵖ _ (θ b) (S.mul b v) = g b • ξ}
  zero_mem' _ _ := ⟨0, by simp⟩
  add_mem' a b ξ m := let ⟨u, x, e⟩ := a ξ m; let ⟨v, y, f⟩ := b ξ m; ⟨u + v, add_mem x y, by simp [e, f, add_smul]⟩
  smul_mem' c _ a ξ m := by simpa [mul_smul] using a _ (smul_mem_Γ (Y.const_mem c.unop) m (by simp))

theorem Rk_columns {Λ : Bool → Y.Limˣ} (a : ∀ b, (Λ b).1 ∈ Y.𝒜 0 ∧ (Λ b)⁻¹.1 ∈ Y.𝒜 0) (u : seg ψ ≤ h) (j1 : 1 ≤ J) {k : ℕ} (k0 : k ≠ 0) {η t : ℝ}
    (k1 : k * (ε : ℝ) ≤ 1) (kη : k * (ε : ℝ) + ε ≤ η) (pA : IsPolytope A) (pW : IsPolytope W) (t0 : 0 < t) (lA : A ≤ (n : ℝ) • h + (J : ℝ) • seg ψ)
    (lW : W + t • Y.H ≤ (n : ℝ) • h) {B : Subring Y.Lim} (inB : ∀ b, (Λ b).1 ∈ B ∧ (Λ b)⁻¹.1 ∈ B) (ψB : Y.unit ψ ∈ B) (AB : ∀ φ ∈ Toric.points A, Y.unit φ ∈ B)
    (ψB' : Y.unit (-ψ) ∈ B) (h1 : ∀ G, 0 ≤ h' G) (σB : ∀ b j, (S.σ b).coeff j ∈ Y.𝒜 ((ε : ℝ) • h') ∧ (S.σ b).coeff j ∈ B)
    {𝒦 : Submodule (UltraPower K late)ᵐᵒᵖ (Bool → Y.Lim)}
    (all : ∀ g ∈ S.columns (fun b => (Λ b)⁻¹.1 * Y.unit ψ) n, (∀ b, g b ∈ B ∧ g b ∈ Y.𝒜 (A + η • (h' + (J : ℝ) • seg ψ))) → g ∈ 𝒦) (b) :
    Rk (Y.Γ (A + W)) (gen Y (W + t • Y.H) (𝒦.map (.proj b))) ≤
      .ofReal (((k : ℝ)⁻¹ + ε) * ((2 * n + 3 : ℕ) ^ (d + 1) * (J * Y.vol h))) := by
  have e0 : (0 : ℝ) ≤ ε := mod_cast S.pos
  have h0 G : 0 ≤ h G := S.nonneg G
  have s0 G : 0 ≤ seg ψ G := Toric.seg_nonneg ψ G
  have v0 := vol_nonneg Y h
  let T (i : ℕ) : Set Y.Lim[X] := {p | (p.natDegree : ℝ) ≤ (1 + i * ε) * J ∧ ∀ j, p.coeff j ∈ Y.𝒜 (fun G => (n + 1 + i * ε) * h G) ∧
    p.coeff j ∈ Y.𝒜 (fun G => A G + i * ε * (h' G + J * seg ψ G) - j * G ψ) ∧ p.coeff j ∈ B}
  have mono : Monotone T := fun i i' l p m => ⟨m.1.trans (by gcongr), fun j => (m.2 j).imp (Y.𝒜_mono (fun G => by have := h0 G; dsimp only; gcongr) ·)
    (.imp_left (Y.𝒜_mono (fun G => by have := h1 G; have := s0 G; dsimp only; gcongr) ·))⟩
  have deg : ((S.σ b).natDegree : ℝ) ≤ ε * J := (Nat.le_floor_iff (by positivity)).1 (S.deg b)
  have step {i p} (m : p ∈ T i) : S.σ b * p ∈ T (i + 1) := by
    refine ⟨by grw [natDegree_mul_le]; push_cast; linarith [m.1], fun j => ?_⟩
    rw [coeff_mul]
    refine ⟨sum_mem fun x _ => mul_mem_𝒜 (S.mem b x.1) (m.2 x.2).1 fun G => by simp; linarith, sum_mem fun x e => ?_,
      sum_mem fun x _ => B.mul_mem (σB b _).2 (m.2 _).2.2⟩
    by_cases z : (S.σ b).coeff x.1 = 0
    · simp [z]
    refine mul_mem_𝒜 (σB b x.1).1 (m.2 x.2).2.1 fun G => ?_
    have : x.1 * G ψ ≤ ε * J * seg ψ G := by have := s0 G; grw [show G ψ ≤ seg ψ G from le_max_left .., le_natDegree_of_ne_zero z, deg]
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 e]; simp; linarith
  have small {p ξ} (m : p ∈ T k) (x : ξ ∈ Y.Γ ((n : ℝ) • h)) : times (Values K)ᵐᵒᵖ _ p (.single 0 ξ) ∈ box J Y h (2 * n + 3) := by
    have : p.natDegree ≤ 2 * J := by exact_mod_cast (m.1.trans (by grw [k1]; norm_num) : (p.natDegree : ℝ) ≤ 2 * J)
    exact times_mem (single_mem one_pos x) (by nlinarith) fun j _ x => smul_mem_Γ (m.2 j).1 x fun G => by simp; nlinarith [h0 G]
  let V i := ⨆ p ∈ T i, (Y.Γ (W + t • Y.H)).map (times (Values K)ᵐᵒᵖ _ p ∘ₗ Finsupp.lsingle 0)
  have iff {i N} : V i ≤ N ↔ ∀ p ∈ T i, ∀ ξ ∈ Y.Γ (W + t • Y.H), times (Values K)ᵐᵒᵖ _ p (.single 0 ξ) ∈ N :=
    iSup₂_le_iff.trans (forall₂_congr fun _ _ => Submodule.map_le_iff_le_comap)
  have up : Monotone V := fun _ _ l => biSup_mono (mono l)
  have top : V k ≤ box J Y h (2 * n + 3) := iff.2 fun _ m _ x => small m (Y.Γ_mono lW x)
  obtain ⟨i, lt, short⟩ := exists_step Rk up k0 (c := .ofReal ((k : ℝ)⁻¹ * ((2 * n + 3 : ℕ) ^ (d + 1) * (J * Y.vol h)))) <| by
    grw [top, Rk_box S.polytope, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by simp), mul_inv_cancel_left₀ (by simpa)]
  have into : (V i).map (S.mul b) ≤ V (i + 1) := Submodule.map_le_iff_le_comap.2 (iff.2 fun p m ξ x => by simpa using iff.1 le_rfl _ (step m) ξ x)
  have near : Rk (V (i + 1)) ((V i).map (S.mul b)) ≤ Rk (V (i + 1)) (V i) + Rk (V i ⊓ LinearMap.ker (S.mul b)) ⊥ := by
    refine ENNReal.le_of_add_le_add_right (a := Rk ((V i).map (S.mul b)) ⊥)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by grw [gauge_map_le, up lt.le, top, Rk_box S.polytope])) ?_
    rw [Rk.add_of_le into bot_le, add_right_comm, add_assoc, Rk.map_add_ker, Rk.add_of_le (up i.le_succ) bot_le]
  grw [short, Rk.mono_left (inf_le_inf_right _ ((up lt.le).trans top)), S.Rk_ker, ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul] at near
  have pow b (j : ℕ) : ((Λ b)⁻¹.1 * Y.unit ψ) ^ j = (Λ b)⁻¹.1 ^ j * Y.unit (j • ψ) := by rw [(Y.commute_unit ..).symm.mul_pow, AddChar.map_nsmul_eq_pow]
  have mem {s} (m : s ∈ Y.𝒜 0) (j : ℕ) : s ^ j ∈ Y.𝒜 0 := by
    induction j with
    | zero => simpa using Y.const_mem 1
    | succ j ih => simpa [pow_succ] using Y.mul_mem ih m
  refine le_trans (Rk.mono ?_ ?_) ((Rk.map_le (value _ _ ((Λ b)⁻¹.1 * Y.unit ψ)) ..).trans near)
  · obtain ⟨M, sub, cover⟩ := exists_units Y pA pW t0
    refine cover.trans (Finset.sup_le fun φ m => Submodule.map_le_iff_le_comap.2 fun ξ x => ?_)
    obtain ⟨j, l, c⟩ := exists_monomial (J := J) (ψ := ψ) (φ := φ) (S.polytope.natCast_smul n) fun G => ((sub m G).trans (lA G)).trans (by simp [add_mul, s0])
    refine ⟨_, iff.1 le_rfl (monomial j ((Λ b).1 ^ j * Y.unit (φ - j • ψ))) (mono (i + 1).zero_le ⟨by simpa using (natDegree_monomial_le _).trans l, fun j' => ?_⟩) ξ x, ?_⟩
    · obtain rfl | e := eq_or_ne j j'
      · rw [coeff_monomial_same]
        exact ⟨mul_mem_𝒜 (mem (a b).1 j) (Y.unit_mem c) fun G => by simp [add_mul, u G], mul_mem_𝒜 (mem (a b).1 j) (Y.unit_mem fun _ => le_rfl) fun G => by simpa using sub m G,
          B.mul_mem (pow_mem (inB b).1 _) (by rw [sub_eq_add_neg, ← neg_nsmul, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow]; exact B.mul_mem (AB φ (sub m)) (pow_mem ψB' _))⟩
      · simp [coeff_monomial, e]
    · rw [times_monomial, value_single, zero_add, pow, ← mul_smul, (Y.commute_unit ..).mul_mul_mul_comm, ← AddChar.map_add_eq_mul, ← (Commute.refl _).units_inv_left.mul_pow]; simp
  rw [← Submodule.map_comp, Submodule.map_le_iff_le_comap]
  refine iff.2 fun p m ξ x => ?_
  let g c := ∑ j ∈ p.support, ∑ l ∈ (S.σ c).support, ((Λ c)⁻¹.1 * Y.unit ψ) ^ (j + l) * ((S.σ c).coeff l * p.coeff j)
  have e c ξ : value (Values K)ᵐᵒᵖ _ ((Λ c)⁻¹.1 * Y.unit ψ) (S.mul c (times (Values K)ᵐᵒᵖ _ p (.single 0 ξ))) = g c • ξ := by
    simp only [g, times_single, map_sum, value_single, Finset.sum_smul, mul_smul, zero_add]
  rw [Submodule.mem_comap, LinearMap.comp_apply, e]
  refine mem_gen ⟨g, all g (fun ξ x => ⟨_, small (mono lt.le m) x, (e · ξ)⟩) fun c => ⟨sum_mem fun j _ => sum_mem fun l _ =>
    B.mul_mem (pow_mem (B.mul_mem (inB c).2 ψB) _) (B.mul_mem (σB c l).2 (m.2 j).2.2), sum_mem fun j _ => sum_mem fun l s => ?_⟩, rfl⟩ x
  rw [pow]
  refine mul_mem_𝒜 (Y.mul_mem (mem (a c).2 _) (Y.unit_mem fun _ => le_rfl)) (Y.mul_mem (σB c l).1 ((mono lt.le m).2 j).2.1) fun G => ?_
  have := s0 G; have := h1 G
  have : l * G ψ ≤ ε * J * seg ψ G := by grw [show G ψ ≤ seg ψ G from le_max_left .., le_natDegree_of_mem_supp l s, S.deg c, Nat.floor_le (by positivity)]
  have : (k * ε + ε) * (h' G + J * seg ψ G) ≤ η * (h' G + J * seg ψ G) := by gcongr
  simp; linarith

end Line

structure Matched [Algebra ℚ K] {β : Type} [Fintype β] (B : Subalgebra ℚ Y.Lim) (h h' : Val E → ℝ) (ψ : E) (s : β → Y.Lim) (n J R Z : ℕ) (ε : ℝ) where
  q : β → Y.Lim[X]
  deg (i) : (q i).natDegree ≤ J
  coef (i j) : (q i).coeff j ∈ Y.𝒜 (((n + 1 : ℕ) : ℝ) • h)
  val (i) : (q i).eval (Y.unit ψ) = s i
  M : Matching R ε (Z * J) fun i : Option β => i.elim (X - C (Y.unit ψ)) q
  small (b) : M.Λ b ∈ Y.𝒜 0 ∧ (M.σ b).natDegree ≤ ε * J ∧ ∀ j, (M.σ b).coeff j ∈ Y.𝒜 (ε • h')
  base (b) : M.Λ b ∈ B ∧ ∀ j, (M.σ b).coeff j ∈ B

structure IsGraph {β : Type} (B : Set Y.Lim) (h h' : Val E → ℝ) (ψ : E) (s : β → Y.Lim) (n J : ℕ) (η : ℝ) (Λ : Bool → Y.Lim)
    (𝒢 : Submodule (UltraPower K late)ᵐᵒᵖ (Bool → Y.Lim)) : Prop where
  axis : ∀ m ≤ J, ∃ Z : Submodule (Values K)ᵐᵒᵖ (Bool → Y.Amb), Rk (Z ⊓ (LinearMap.proj true).ker) ⊥ ≤ .ofReal (η * (J * Y.vol h)) ∧
    ∀ g ∈ 𝒢, ∀ i, ∀ j ≤ m, ∀ ξ ∈ Y.Γ ((n : ℝ) • h), (fun b => (Λ b ^ (m - j) * Y.unit ψ ^ j * (s i * g b)) • ξ) ∈ Z
  onto {A W : Val E → ℝ} {t : ℝ} {𝒦 : Submodule (UltraPower K late)ᵐᵒᵖ (Bool → Y.Lim)} : IsPolytope A → IsPolytope W → 0 < t →
    A ≤ (n : ℝ) • h + (J : ℝ) • seg ψ → W + t • Y.H ≤ (n : ℝ) • h → (∀ φ ∈ Toric.points A, Y.unit φ ∈ B) →
    (∀ g ∈ 𝒢, (∀ b, g b ∈ B ∧ g b ∈ Y.𝒜 (A + η • (h' + (J : ℝ) • seg ψ))) → g ∈ 𝒦) →
    ∀ b, Rk (Y.Γ (A + W)) (gen Y (W + t • Y.H) (𝒦.map (.proj b))) ≤ .ofReal (η * (J * Y.vol h))

theorem exists_graph (d n : ℕ) {η : ℝ} (pos : 0 < η) : ∃ ε > 0,
    ∀ {K E β : Type} [OpField K] [Algebra ℚ K] [AddCommGroup E] [Module ℚ E] [Fintype β] {Y : Variety K E d} {B : Subalgebra ℚ Y.Lim} {h h' : Val E → ℝ} {ψ : E}
    {J R : ℕ} {s : β → Y.Lim} (M : Matched B h h' ψ s n J R (3 * n + 9) ε), IsPolytope h → seg ψ ≤ h → 0 ≤ h' → h' ≤ h → 0 < J → Y.unit ψ ∈ B → Y.unit (-ψ) ∈ B →
    (∀ b i, Commute (M.M.Λ b) (s i)) ∧ ∃ 𝒢, IsGraph (B : Set Y.Lim) h h' ψ s n J η M.M.Λ 𝒢 := by
  classical
  obtain ⟨k, k0, lt⟩ := ((eventually_ne_atTop 0).and ((tendsto_inv_atTop_nhds_zero_nat.mul_const ((2 * n + 3 : ℕ) ^ (d + 1) : ℝ)).eventually_lt_const (u := η) (by simpa))).exists
  have near {f : ℝ → ℝ} {c} (l : f 0 < c) (h : Continuous f := by first | fun_prop | unfold err; fun_prop) : ∀ᶠ ε : ℚ in 𝓝[>] 0, f ε ≤ c :=
    nhdsWithin_le_nhds (((h.comp Rat.continuous_coe_real).tendsto 0).eventually_le_const (by simpa))
  obtain ⟨ε, e0 : 0 < ε, e1, k1, kη, one, two⟩ := (eventually_mem_nhdsWithin.and <| (near (f := id) (c := 1) one_pos).and <| (near (f := (k * ·)) (c := 1) (by simp)).and <|
    (near (f := fun ε => k * ε + ε) (c := η) (by simpa)).and <| (near (f := fun ε => ((k : ℝ)⁻¹ + ε) * (2 * n + 3 : ℕ) ^ (d + 1)) (c := η) (by simpa using lt)).and <|
    near (f := fun ε => err d (3 * n + 6) ε + err d (3 * n + 6 + 2) ε) (c := η) (by simpa [err])).exists
  have r0 : (0 : ℝ) < ε := mod_cast e0
  refine ⟨ε, r0, ?_⟩
  rintro K E β _ _ _ _ _ Y B₀ h h' ψ J R s ⟨q, deg, coef, val, M, hM, base⟩ p u h1 h2 big ψB ψB'
  have h0 := (Toric.seg_nonneg ψ).trans u
  have v0 := vol_nonneg Y h
  have this b : ∃ Λ : Y.Limˣ, Λ = M.Λ b ∧ (Λ.1 ∈ Y.𝒜 0 ∧ Λ.1 ∈ B₀) ∧ Λ⁻¹.1 ∈ Y.𝒜 0 ∧ Λ⁻¹.1 ∈ B₀ := by
    let B : Subalgebra ℚ Y.Lim := (Y.sec 0).toSubalgebra (by simpa using! Y.const_mem 1) (fun _ _ a b => by simpa using! Y.mul_mem a b) ⊓ B₀
    have root : (∏ t ∈ M.T b, (X - (t : ℚ[X]))).aeval (M.Λ b) = 0 := by simpa [← aeval_map_algebraMap ℚ, Polynomial.map_prod] using M.root b
    have z : (∏ t ∈ M.T b, (X - (t : ℚ[X]))).coeff 0 ≠ 0 := by simpa [coeff_zero_prod, Finset.prod_eq_zero_iff] using @M.subset b 0
    generalize ∏ t ∈ M.T b, (X - (t : ℚ[X])) = r at root z
    have e : M.Λ b * (-(r.coeff 0)⁻¹ • r.divX.aeval (M.Λ b)) = 1 := by
      rw [← X_mul_divX_add r, map_add, map_mul, aeval_X, aeval_C, add_eq_zero_iff_eq_neg] at root
      simp [root, Algebra.algebraMap_eq_smul_one, z]
    have c : Commute (M.Λ b) (r.divX.aeval (M.Λ b)) := by simpa using (commute_X r.divX).map (aeval (M.Λ b))
    exact ⟨⟨_, _, e, (c.smul_right (-(r.coeff 0)⁻¹)).eq.symm.trans e⟩, rfl, ⟨(hM b).1, (base b).1⟩,
      B.smul_mem (Algebra.adjoin_singleton_le (S := B) ⟨(hM b).1, (base b).1⟩ (aeval_mem_adjoin_singleton ℚ _)) _⟩
  choose Λ eq a using this
  have inB b := And.intro (a b).1.2 (a b).2.2
  replace a b := And.intro (a b).1.1 (a b).2.1
  let S : Line (Option (Option β)) J (3 * n + 9) Y h ε := ⟨p, h0, e0.le, by simp only [id] at e1; exact_mod_cast e1, M.σ,
    fun b i => scale (M.Λ b) (i.elim 1 fun i => i.elim (X - C (Y.unit ψ)) q), fun b => Nat.le_floor (hM b).2.1, fun b j => Y.𝒜_mono (by gcongr) ((hM b).2.2 j),
    fun b => M.onto.imp fun _ h => h b, fun l => by simpa only [eval_scale (Nat.commute_cast ..)] using M.rank l⟩
  have comm b i : Commute (M.Λ b) (s i) := by
    rw [← val, eval_eq_sum]; exact .sum_right _ _ _ fun j _ => (M.comm b (some i) j).mul_right ((Y.commute_unit ..).symm.pow_right _)
  refine ⟨comm, S.columns (fun b => (Λ b)⁻¹.1 * Y.unit ψ) n, fun m le => ?_, fun pA pW t0 lA lW AB all b =>
    (S.Rk_columns a u big k0 k1 kη pA pW t0 lA lW (B := B₀.toSubring) inB ψB AB ψB' h1 (fun b j => ⟨(hM b).2.2 j, (base b).2 j⟩) all b).trans (by grw [← mul_assoc, one])⟩
  let f : (Bool → Y.Amb) →ₗ[(Values K)ᵐᵒᵖ] _ := .pi fun b => Y.act (M.Λ b ^ m) ∘ₗ .proj b
  refine ⟨((S.graph (3 * n + 6)).map (values fun b => (Λ b)⁻¹.1 * Y.unit ψ)).map f, ?_, fun g col i j l ξ x => ?_⟩
  · have z n : 0 ≤ err d n ε := sub_nonneg.2 (by gcongr <;> linarith)
    refine le_trans (Rk.mono_left ?_) ((gauge_map_le _ f _).trans ((S.Rk_values (n := 3 * n + 6) a (i := none) (k := some none) (by simp [S, scale])
      (by simp [S, scale, eq, C_mul_X_eq_monomial]) ((Toric.lin_le_seg ψ).trans u) (by omega) le_rfl).trans ?_))
    · rintro _ ⟨⟨v, m', rfl⟩, z⟩; exact ⟨v, ⟨m', ((eq true ▸ (Λ true).isUnit).pow m).smul_eq_zero.1 z⟩, rfl⟩
    · grw [← ENNReal.ofReal_add (mul_nonneg (z _) (by positivity)) (mul_nonneg (z _) (by positivity)), ← add_mul, two]
  obtain ⟨v, box, e⟩ := col ξ x
  have box' := times_box (p := X ^ j) (a := 1) h0 box (by simpa using l.trans le) (fun t => by
    rw [coeff_X_pow]; split_ifs; exacts [by simpa using Y.𝒜_mono h0 (Y.const_mem 1), zero_mem _]) le_rfl
  refine ⟨_, ⟨_, S.mem_graph (some (some i)) _ fun b => times_box (a := n + 1) h0 (S.wide_le (S.mul_mem b box'))
    (natDegree_scale.trans ((deg i).trans (by nlinarith))) (fun t => ?_) (by omega), rfl⟩, funext fun b => ?_⟩
  · have (l : ℕ) : (q i).coeff t * M.Λ b ^ l ∈ Y.𝒜 (((n + 1 : ℕ) : ℝ) • h) := by
      induction l with
      | zero => simpa using coef i t
      | succ l ih => simpa [pow_succ, mul_assoc] using Y.mul_mem ih (hM b).1
    exact Set.mem_of_eq_of_mem (coeff_scale (Λ := M.Λ b) (p := q i) t) (this t)
  have c {x} (h : Commute (M.Λ b) x) : Commute ((Λ b)⁻¹.1 * Y.unit ψ) x := .mul_left (Commute.units_inv_left (eq b ▸ h)) (Y.commute_unit ..)
  have unit : M.Λ b * ((Λ b)⁻¹.1 * Y.unit ψ) = Y.unit ψ := by simp [← eq]
  change M.Λ b ^ m • value (Values K)ᵐᵒᵖ Y.Amb ((Λ b)⁻¹.1 * Y.unit ψ) (times (Values K)ᵐᵒᵖ Y.Amb (scale (M.Λ b) (q i)) ((S.mul b * times (Values K)ᵐᵒᵖ Y.Amb (X ^ j : Y.Lim[X])) v)) = _
  rw [value_times fun t => c (by rw [coeff_scale]; exact (M.comm b (some i) t).mul_right (.self_pow ..)), ← ((commute_X_pow _ j).map (times (Values K)ᵐᵒᵖ Y.Amb)).eq, Module.End.mul_apply,
    value_times fun t => by rw [coeff_X_pow]; split_ifs <;> simp, e, eval_scale (c (.refl _)).symm, unit, val, eval_X_pow]
  simp only [← mul_smul]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [← ((c (comm b i)).pow_left j).left_comm, ← mul_assoc, add_comm j, pow_add, mul_assoc (_ ^ r), ← (c (.refl _)).symm.mul_pow, unit]
  simp

end FormsAsCovers.Sheaf.Ring
