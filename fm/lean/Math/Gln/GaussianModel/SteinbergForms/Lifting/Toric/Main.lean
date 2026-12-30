import Gln.GaussianModel.SteinbergForms.Lifting.Toric.StrataInduction
import Gln.GaussianModel.SteinbergForms.Lifting.Toric.NilpotentIdealPowers
import Gln.GaussianModel.SteinbergForms.Lifting.Koszul.ApproximateExactness

namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound Finset Degrees Exp Scheme Filter Toric
open scoped NNRat

theorem Toric.exists_exact (n W : ℕ) [NeZero n] : ∃ V : ℕ, ∀ {Y : Scheme n} {C : LenCat ℚ} (N : Y.forms.Mod C),
    (∀ a : Weight, a ≤ V → ∀ k, N.homology (fun j => a + weight (Pi.single k j)) (Y.nets.x k) = 0) → Exact W N := by
  choose V h using fun r => Grid.homology_le.{0, 0} (Fin 2) n r W
  refine ⟨W + W * W + (Iic W).sup V, fun {Y C} N reg r y a d l mem comm le gen => ?_⟩
  have chain := isChain_of (A := Y.forms) mem comm a
  let g := Y.forms.grid weight Y.nets.x Y.nets.x_mem Y.nets.x_comm
  refine (N.homology_nonneg chain).antisymm' ((h r g N ⟨chain, fun i => ?_⟩).trans_eq
    (mul_eq_zero_of_right _ (sum_eq_zero fun j m => sum_eq_zero fun b w => sum_eq_zero fun k _ => ?_)))
  · obtain ⟨k, e, eq, rfl, p⟩ := gen (i 0) (i 1); obtain ⟨f, p⟩ := exists_add_of_le p
    have : g.pure W i = Y.mono (e + f) := by
      rw [← p, Grid.pure_two]; simp only [Toric.pure, Pi.natCast_apply, Nat.cast_smul_eq_nsmul, ← smul_add, mono_nsmul, Y.mono_add]; rfl
    refine ⟨fun l => if l = k then Y.mono f else 0, by simp [this, eq, Y.mono_add], fun _ _ => (comm ..).symm,
      fun l j _ => ite_mem.2 ⟨fun _ => Forms.mem_hom (Y.mono_sec f) ?_, fun _ => zero_mem _⟩⟩
    rw [succ_nsmul, ← add_assoc, add_assoc, ← deg_add, ← p, deg_pure]; rfl
  · simp only [g, map_add, ← add_assoc]
    refine reg _ ?_ k; rw [Nat.cast_add]
    exact add_le_add (le_trans (by gcongr; exact mem_range_succ_iff.1 m) le) ((Toric.mem_window.1 w).trans (cast_le (le_sup (mem_Iic.2 l))))

theorem Toric.exists_nilpotent {n q : ℕ} [NeZero n] [NeZero q] {Y : Scheme n} (γ : Y.Cut q) : ∃ κ, ∀ᶠ ε in nhdsWithin 0 (.Ioi 0),
    ∃ (z : Fin n → Y.B) (w : Weight) (L : ℕ), L ≠ 0 ∧ L • w ≤ (8 : ℕ) ∧ (∀ i, z i ∈ (inner Y).sec w) ∧
      (∀ {d s}, Power (Y := inner Y) z w L d s → s ∈ ⨆ p, γ.ideal p 1 d) ∧
      ∀ {C : LenCat ℚ} (N : (inner Y).forms.Mod C), (∀ i, z i ∈ ann N w) → Stratum N q κ (fun _ => univ) ε := by
  obtain ⟨κ, inc⟩ := γ.incidence
  refine ⟨2 * n * (κ + 1 + 1), ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_small (fun _ => q * (κ + 1)) (u := 1) fun _ => one_pos] with ε ε₀ tiny
  obtain ⟨δ, δ₀, δε, inc⟩ := inc ε ε₀; choose c form deep using inc
  have q₁ : (1 : ℚ≥0) ≤ q := Nat.one_le_cast.2 NeZero.one_le
  let z i := Y.mono (δ • term q i) * (Y.mono (((κ + 1) * δ) • term q i) - ∑ k ∈ {i}ᶜ, Y.mono (δ • term q k) * c i k)
  let w : Weight := ((κ + 1 + 1) * δ) • ![(q : ℚ≥0), 1]
  have hz i : z i ∈ ⨆ p, γ.ideal p (q * (κ + 1) * δ) w := by
    refine (iSup_le fun p s m => ?_ : _ ≤ (⨆ p, γ.ideal p (q * (κ + 1) * δ) w).comap (.mulLeft ℚ (Y.mono (δ • term q i)))) (deep i)
    refine Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem p ?_)
    convert! (γ.isIdeal p _).mul_left (Y.mono_sec (δ • term q i)) m using 2; simp only [w, deg_smul, deg_term]; module
  have ne {t : ℚ≥0} (p : 0 < t) k : (t • ![(q : ℚ≥0), 1]) k ≠ 0 := by fin_cases k <;> simp [p.ne', NeZero.ne q]
  have mem i : z i ∈ (inner Y).sec w := mem_inner (ne (by positivity)) (iSup_le (fun p => (γ.isIdeal p _).le w) (hz i))
  obtain ⟨L, lo, hi⟩ : ∃ L : ℕ, 1 ≤ L * (q * (κ + 1) * δ) ∧ L * (q * (κ + 1) * δ) ≤ 2 := by
    have p : 0 < q * (κ + 1) * δ := by positivity
    refine ⟨⌈1 / (q * (κ + 1) * δ)⌉₊, (div_le_iff₀ p).1 (Nat.le_ceil _), ?_⟩
    grw [Nat.ceil_lt_add_one zero_le, add_mul, div_mul_cancel₀ _ p.ne', one_mul, ← one_add_one_eq_two, δε, mul_comm]; exact add_le_add le_rfl (tiny 0)
  have size : (2 * L) • w ≤ (8 : ℕ) := fun k => calc
    _ = 2 * L * (κ + 1 + 1) * δ * ![(q : ℚ≥0), 1] k := by simp only [w, Pi.smul_apply]; simp only [smul_eq_mul]; ring
    _ ≤ 2 * L * (κ + 1 + (κ + 1)) * δ * q := by gcongr; exacts [le_add_self, by fin_cases k <;> simp [q₁]]
    _ = 4 * (L * (q * (κ + 1) * δ)) := by ring
    _ ≤ _ := by grw [hi]; norm_num
  refine ⟨z, w, 2 * L, mul_ne_zero two_ne_zero (by rintro rfl; simp at lo), size, mem, fun m => m.deep γ hz lo, fun N kills =>
    ⟨fun l => Incident.mono (fun i => ⟨_, sum_mem fun (k : {k // k ≠ i}) (_ : k ∈ univ) =>
      mul_mem_multiples (s := Y.mono (δ • term q i) * c i k) k ?_, ?_⟩) δ₀ (δε.le.trans l), by simp⟩⟩
  · have : c i k ∈ rees Y ((κ * δ) • terms n q) := by
      rw [rees_eq Y (signed.map_smul ..), ← deg_term q i]
      refine Y.form_anti _ (fun v => Real.toNNReal_le_iff_le_coe.2 ?_) (form i k)
      simp [coe_order, terms, NNRat.smul_def, Real.mul_iInf_of_nonneg (show (0 : ℝ) ≤ κ * δ by positivity)]
    have := rees_congr (g' := ((κ + 1 : ℕ) * δ) • terms n q) (rees_mul (term_rees (q := q) δ i) this)
    rw [rees_eq _ (signed.map_smul ..)] at this ⊢; exact mem_inner (ne (by positivity)) this
  · convert kills i using 1; · simp only [w, deg_smul, deg_term, Nat.cast_succ]
    simp only [z, mul_sub, mul_sum, sum_subtype (p := (· ≠ i)) {i}ᶜ (by simp), ← Y.mono_add, (Y.mono_comm (δ • term q i) _).left_comm]
    congr 2; push_cast; module

theorem Toric.homology_comap {B J J' : Type} [Ring B] [Algebra ℚ B] {A : Degrees B J} {C : LenCat ℚ} (N : A.Mod C) (A' : Degrees B J') (e h a) {r}
    (x : Fin r → B) : (N.comap A' (.id B) e h).homology a x = N.homology (fun j => e (a j)) x := rfl

theorem Scheme.beta_eq_zero (n q : ℕ) [NeZero n] [NeZero q] : ∃ W : ℕ, ∀ {Y : Scheme n} (γ : Y.Cut q) {C : LenCat ℚ} (N : Y.forms.Mod C),
    (∀ a : Weight, (∀ k, a k ≤ W) → ∀ k, N.homology (fun j => a + weight (Pi.single k j)) (Y.nets.x k) = 0) →
      (∀ p, N.Kills (γ.ideal p 1)) → beta n q (fun a => len (N.obj (weight a))) = 0 := by
  obtain ⟨W, nW, small⟩ := ((eventually_ge_atTop n).and (small q fun _ => (univ : Finset (Fin n)))).exists
  obtain ⟨W', U, K, unit, -, pieces⟩ := exists_pieces n W (8 + 1) nW
  obtain ⟨V, exact⟩ := exists_exact n (W' + n)
  refine ⟨V, fun {Y} γ C N reg kills => ?_⟩
  obtain ⟨D, _, ⟨F⟩⟩ := exists_complete C
  obtain ⟨M, exact, same, kills⟩ : ∃ M : (inner Y).forms.Mod D, Exact (W' + n) M ∧ (∀ a, len (M.obj a) = len (N.obj a)) ∧
      M.Kills fun d => ⨆ p, γ.ideal p 1 d := by
    refine ⟨(N.map F.toFunctor).comap _ (.id _) id fun m => ?_, exact _ fun a l k => ?_, fun a => (len_obj F.toFunctor _).trans (one_mul _), fun a d s m => ?_⟩
    · obtain rfl | ⟨_, e, m⟩ := Forms.hom_cases m; exacts [zero_mem _, Forms.mem_hom (A := Y.forms) m.1 e]
    · rw [homology_comap, N.homology_map]; exact mul_eq_zero_of_right _ (reg a l k)
    · have : s ∈ ann N d := iSup_le (a := ann N d) (fun p s m => ⟨(γ.isIdeal p 1).le d m, (kills p · d s m)⟩) m
      exact (congrArg F.map (this.2 a)).trans (F.map_zero ..)
  obtain ⟨χ, regular⟩ := exact.regular le_add_self
  suffices χ (β n q) = 0 by
    rw [← this, beta_eq, apply_eq]; congr! 2 with a; exact (same _).symm.trans (regular.len (le_trans (node_le a) (cast_le le_add_self)))
  obtain ⟨r, inv⟩ := unit.exists_right_inv
  refine abs_nonpos_iff.1 (le_of_forall_gt fun η pos => ?_)
  obtain ⟨θ, θ₀, lt⟩ := exists_pos_mul_lt pos (χ (U * total n)); obtain ⟨κ, inc⟩ := exists_nilpotent γ
  obtain ⟨ε, small, z, w, L, ne, size, mem, deep, stratum⟩ := ((small κ r θ θ₀).and inc).exists
  obtain ⟨X, first, last⟩ := (steps mem L).exists_chain M
  obtain ⟨P⟩ := pieces X L (by rw [Nat.cast_succ]; exact tame_steps mem (fun _ => tame_inner Y) size)
    (last _ fun a d s m => kills a d s (deep (Power.mono m (by omega)))) (Segre.mono regular.segre le_self_add)
  have top : P.μ = 0 := functional_ext fun a l => by
    have l : a ≤ W := le_trans l (cast_le nW)
    refine (P.top.len l).symm.trans ((len_nonneg _).antisymm' ?_)
    simpa using P.coker (c := 0) (zero_mem _) (add_zero a) l fun _ _ => by simp [first]
  have each j := small (tame_inner Y one_pos) (P.regular j) (stratum _ fun i => P.kills j w ((Power.gen (Y := inner Y) (z := z) i).mono (by omega)))
  refine lt.trans_le' ?_
  rw [← one_mul (β n q), ← inv, mul_assoc, P.sum regular.mono, P.sum regular.mono, mul_comm _ θ]
  simpa [top, mul_sum] using (abs_sum_le_sum_abs ..).trans (sum_le_sum (s := range L) fun j _ => each j)

end SteinbergForms.Lifting
