import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.GenericMargin

noncomputable section
namespace SteinbergForms.Leaf.Potential
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter Set
open MvPolynomial (aeval eval)
open scoped NNReal MatrixGroups Topology
variable [SteinbergRankThree.Datum] {n : ℕ} {ι : Type} [Fintype ι] {U V W : Set (Pt n)} {t : ι → Pt n → Cl} {x y : Cl} {j : ℕ} {r : ℝ≥0} {φ : Pt n → ℝ}

namespace Balls
attribute [local instance 2000] Ring.toIntAlgebra

theorem frob_add (a : ‖x‖₊ ≤ 1) (b : ‖y‖₊ ≤ 1) (j : ℕ) : ‖(x + y) ^ ℓ ^ j - x ^ ℓ ^ j - y ^ ℓ ^ j‖₊ ≤ pw 1 * ‖y‖₊ := by
  obtain ⟨r, h⟩ := exists_add_pow_prime_pow_eq ell_prime (⟨x, a⟩ : IntegralSubring₂) ⟨y, b⟩ j
  have : (x + y) ^ ℓ ^ j = x ^ ℓ ^ j + y ^ ℓ ^ j + ℓ * x * y * r := congrArg Subtype.val h
  rw [this, sub_sub, add_sub_cancel_left]
  simpa using nnnorm_mul_le_of_le (nnnorm_mul_le_of_le (nnnorm_mul_le_of_le (show ‖(ℓ : Cl)‖₊ ≤ pw 1 by rw [negPower_one]; exact (Roots.norm_ell (K := Cl)).le) a) (le_refl ‖y‖₊)) r.2

omit [Fintype ι] in
theorem frob_aeval {s : ι → Cl} (h : ∀ i, ‖s i‖₊ ≤ 1 ∧ ‖s i ^ ℓ ^ j - s i‖₊ ≤ pw 1) (F : MvPolynomial ι ℤ) : ‖aeval s F ^ ℓ ^ j - aeval s F‖₊ ≤ pw 1 := by
  let R : Subring Cl :=
    { carrier := {x | ‖x‖₊ ≤ 1 ∧ ‖x ^ ℓ ^ j - x‖₊ ≤ pw 1}
      zero_mem' := by simp
      one_mem' := by simp
      mul_mem' {x y} a b := ⟨by simpa using mul_le_one' a.1 b.1, by
        simpa [mul_pow] using nn_mul_sub_le (q := pw 1) (by simp) ((nnnorm_pow x (ℓ ^ j)).trans_le (pow_le_one' a.1 _)) ((nnnorm_pow y (ℓ ^ j)).trans_le (pow_le_one' b.1 _))
          (a.2.trans (mul_one _).ge) (b.2.trans (mul_one _).ge)⟩
      add_mem' a b := ⟨nn_add_le a.1 b.1, by convert nn_add_le ((frob_add a.1 b.1 j).trans (mul_le_of_le_one_right' b.1)) (nn_add_le a.2 b.2) using 2; ring⟩
      neg_mem' {x} a := ⟨by simpa using a.1, by
        rw [← nnnorm_neg]; convert nn_add_le ((frob_add ((nnnorm_neg x).trans_le a.1) a.1 j).trans (mul_le_of_le_one_right' a.1)) a.2 using 2; simp; ring⟩ }
  exact (MvPolynomial.eval₂_mem (s := R) (fun _ _ => by simp) h).2

theorem le_frob (o : j ≠ 0) (a : ‖x‖₊ ≤ 1) (b : ‖y‖₊ < 1) : ‖y‖₊ ≤ ‖(x + y) ^ ℓ ^ j - (x + y) - (x ^ ℓ ^ j - x)‖₊ := le_of_not_gt fun l =>
  (nn_sub_lt (nn_add_lt ((frob_add a b.le j).trans_lt (mul_lt_of_lt_one_left l.pos (by simp)))
    ((nnnorm_pow y _).trans_lt (pow_lt_self_of_lt_one₀ l.pos b (Nat.one_lt_pow o ell_prime.one_lt)))) l).ne (by congr 1; ring)

theorem le_of_frob (o : j ≠ 0) (l : 1 ≤ r) (h : ‖x ^ ℓ ^ j - x‖₊ ≤ r ^ ℓ ^ j) : ‖x‖₊ ≤ r := le_of_not_gt fun k =>
  (nn_add_lt (h.trans_lt (pow_lt_pow_left₀ k zero_le (by simp))) (lt_self_pow₀ (l.trans_lt k) (Nat.one_lt_pow o ell_prime.one_lt))).ne (by simp)

theorem near_root {𝒰 : Ultrafilter (Pt n)} {g : Pt n → Cl} (P : Polynomial Cl) (h : ∀ᶠ z in 𝒰, ‖P.eval (g z)‖₊ < ‖P.leadingCoeff‖₊ * r ^ P.natDegree) :
    ∃ c, ∀ᶠ z in 𝒰, ‖g z - c‖₊ < r := by
  refine ((𝒰.eventually_exists_mem_iff P.roots.finite_toSet).1 (h.mono fun z h => ?_)).imp fun _ => And.right
  contrapose! h
  rw [(IsAlgClosed.splits P).eval_eq_prod_roots, nnnorm_mul, (IsAlgClosed.splits P).natDegree_eq_card_roots]; gcongr
  exact le_trans (by simpa using Multiset.pow_card_le_prod (s := P.roots.map (‖g z - ·‖₊)) (Multiset.forall_mem_map_iff.2 h)) (map_multiset_prod (nnnormHom (α := Cl)) _).ge

omit [Fintype ι] in
theorem of_free {P : Pt n → Prop} (h : ∀ 𝒰 : Ultrafilter (Pt n), Free 𝒰.1 t → ∀ᶠ z in 𝒰, P z) : ∃ F, Prim F ∧ ∀ z, (∀ i, ‖t i z‖₊ ≤ 1) → 1 ≤ ‖aeval (t · z) F‖₊ → P z := by
  by_contra! k
  obtain ⟨𝒰, m, f⟩ := exists_free (t := t) (P := {z | (∀ i, ‖t i z‖₊ ≤ 1) ∧ ¬P z}) (fun _ => And.left) fun F p => (k F p).imp fun z h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩
  obtain ⟨z, a, b⟩ := ((h 𝒰 f).and m).exists; exact b.2 a

theorem exists_cluster {g : Pt n → Cl} {Q : MvPolynomial (Option ι) Cl} (o : Q ≠ 0) (e : ∀ z ∈ W, ‖g z‖₊ ≤ 1 ∧ eval (·.elim (g z) (t · z)) Q = 0) :
    ∃ S : Set (Pt n), (∀ 𝒰 : Ultrafilter (Pt n), Free 𝒰.1 t → S ∈ 𝒰) ∧ ∀ᶠ r in 𝓝[>] 0, ∀ o ∈ S, (∀ i, ‖t i o‖₊ ≤ 1) → ∀ 𝒰 : Ultrafilter (Pt n),
      (∀ᶠ z in 𝒰, z ∈ W ∧ (∀ i, ‖t i z‖₊ ≤ 1) ∧ ∀ i, ‖t i z - t i o‖₊ ≤ r) → ∃ c, ∀ᶠ z in 𝒰, ‖g z - c‖₊ < pw 1 := by
  let P := MvPolynomial.optionEquivLeft Cl ι Q
  obtain ⟨d, m⟩ := MvPolynomial.support_nonempty.2 (show P.leadingCoeff ≠ 0 by simpa [P])
  have p := nnnorm_pos.2 (MvPolynomial.mem_support_iff.1 m)
  refine ⟨{z | ‖P.leadingCoeff.coeff d‖₊ ≤ ‖eval (t · z) P.leadingCoeff‖₊}, fun 𝒰 f => (f.nnnorm_eval P.leadingCoeff).mono fun z h => (Finset.le_sup_of_le m le_rfl).trans h.ge, ?_⟩
  filter_upwards [nhdsWithin_le_nhds ((tendsto_id.const_mul (Q.support.sup (‖Q.coeff ·‖₊))).eventually_lt_const ((mul_zero _).trans_lt (mul_pos p (pow_pos (negPower_pos 1) P.natDegree))))]
    with r l o h a 𝒰 k
  have c := nnnorm_pos.1 (p.trans_le h)
  refine near_root (P.map (eval (t · o))) (k.mono fun z ⟨m, b, k⟩ => ?_)
  grw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ c, Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ c, ← h, ← MvPolynomial.optionEquivLeft_elim_eval]
  refine lt_of_le_of_lt ?_ l
  simpa [(e z m).2] using (eval_le (ψ := .id Cl) (F := Q) (C := Q.support.sup (‖Q.coeff ·‖₊)) (q := r) (s := (·.elim (g z) (t · z))) (t := (·.elim (g z) (t · o)))
    (fun c => by by_cases h : Q.coeff c = 0; exacts [by simp [h], Finset.le_sup_of_le (b := c) (by simpa) le_rfl]) (Option.rec (e z m).1 b) (Option.rec (e z m).1 a)
    (Option.rec (by simp) k)).2

theorem exists_net {S : Set (Pt n)} {R : Pt n → Pt n → Prop} (h : ∀ 𝒰 : Ultrafilter (Pt n), S ∈ 𝒰 → ∃ o ∈ S, ∀ᶠ z in 𝒰, R z o) :
    ∃ s : Finset (Pt n), ↑s ⊆ S ∧ ∀ z ∈ S, ∃ o ∈ s, R z o := by
  classical
  by_contra! k; choose z m k using fun s : Finset (Pt n) => k {z ∈ s | z ∈ S} (by grind)
  obtain ⟨o, x, e⟩ := h ((Ultrafilter.of atTop).map z) (Eventually.of_forall (f := (Ultrafilter.of atTop).1) m)
  obtain ⟨s, a, b⟩ := ((eventually_map.1 e).and (Ultrafilter.of_le _ (eventually_ge_atTop {o}))).exists
  exact k s o (by simp_all) a

variable [NeZero n]

theorem exists_tubes (b : Bounded W) (c : Fintype.card ι = 2 * n - 1) (a : ∀ i, Analytic W (t i)) {δ : ℝ≥0} (p : 0 < δ) :
    ∃ u : ι → Pt n → Cl, (∀ i, Analytic W (u i) ∧ ∀ z ∈ W, ‖t i z - u i z‖₊ < 1) ∧ ∃ S : Set (Pt n), (∀ 𝒰 : Ultrafilter (Pt n), Free 𝒰.1 u → S ∈ 𝒰) ∧
      ∃ q ≥ (1 : ℚ), ∀ j ≠ 0, ∀ T ⊆ S ∩ W, (∀ z ∈ T, ∀ i, ‖u i z ^ ℓ ^ j - u i z‖₊ ≤ pw q) → ∃ s : Finset (Pt n), ↑s ⊆ T ∧ ∀ z ∈ T, ∃ o ∈ s, ‖z.entry - o.entry‖₊ ≤ δ := by
  obtain ⟨k, l⟩ := exists_level p
  have E {f} : Analytic W f → ∀ᶠ s : Stage in atTop, s.Analytic W f := fun ⟨s, a⟩ => (eventually_ge_atTop s).mono fun _ => a.mono
  obtain ⟨s, x, y⟩ := ((eventually_all.2 fun i => E (a i)).and (eventually_all.2 fun p => E (f := zeta k p) (analytic_entry ..))).exists
  obtain ⟨B, A, D, R⟩ := b.exists_algebraic s
  choose u U x using fun i => D _ (x i) _ (negPower_pos 1)
  choose g G y using fun i => D _ (y i) _ (negPower_pos 1)
  choose Q o e using fun p => R (Option ι) (·.elim (g p) u) (by simp [c]; omega) (Option.rec (G p) U)
  choose S F H using fun p => exists_cluster (W := W) (g := g p) (t := u) (o p) fun z m =>
    ⟨(nn_le_iff ((y p z m).trans (by simp))).1 (Roots.norm_apply ..).le, by convert e p z m with i; cases i <;> rfl⟩
  obtain ⟨r, p, H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_all.2 H)
  obtain ⟨q, -, o⟩ := exists_btwn (lt_min p (negPower_pos 1))
  rw [lt_min_iff] at o
  refine ⟨u, fun i => ⟨⟨s, A _ (U i)⟩, fun z m => (x i z m).trans_lt (by simp)⟩, ⋂ p, S p, fun 𝒰 f => iInter_mem.2 (F · 𝒰 f), q, mod_cast (powNeg_lt_powNeg_iff.1 o.2).le,
    fun j J T L P => exists_net fun 𝒰 m => ?_⟩
  have lt (z m i) := (P z m i).trans_lt (o.2.trans (powNeg_lt_one_iff.2 one_pos))
  have le (z m i) := le_of_frob J le_rfl ((lt z m i).le.trans (one_pow _).ge)
  have d := Nat.one_lt_pow J ell_prime.one_lt
  choose c C using fun i => near_root (𝒰 := 𝒰) (g := u i) (r := 1) (.X ^ ℓ ^ j - .X) <| mem_of_superset m fun z m => by
    simpa [(Polynomial.monic_X_pow_sub (R := Cl) (n := ℓ ^ j) (p := .X) (by rw [Polynomial.degree_X]; exact_mod_cast d)).leadingCoeff] using lt z m i
  obtain ⟨w, M, N⟩ := (Eventually.and m (eventually_all.2 C)).exists
  choose c C using fun p => H ⟨negPower_pos q, o.1⟩ p w (mem_iInter.1 (L M).1 p) (le w M) 𝒰 <| by
    filter_upwards [m, eventually_all.2 C] with z m C
    exact ⟨(L m).2, le z m, fun i => (le_frob J (le w M i) (by simpa using nn_sub_lt (C i) (N i))).trans (by rw [add_sub_cancel]; exact nn_sub_le (P z m i) (P w M i))⟩
  replace C : ∀ᶠ z in 𝒰, z ∈ T ∧ ∀ p, ‖zeta k p z - c p‖₊ ≤ pw 1 := by
    filter_upwards [m, eventually_all.2 C] with z m C using ⟨m, fun p => by simpa using nn_add_le (y p z (L m).2) (C p).le⟩
  obtain ⟨w, M, N⟩ := C.exists
  refine ⟨w, M, C.mono fun z h => pi_nnnorm_le_iff.2 fun a => pi_nnnorm_le_iff.2 fun b => (le_max_right δ _).trans ?_⟩
  rw [← Roots.nnnorm_up, ← Roots.max_level _ k l, nnnorm_pow]; refine max_le le_rfl (le_trans ?_ l); gcongr
  refine le_trans ?_ ((nn_sub_le (h.2 (a, b)) (N (a, b))).trans (by norm_num))
  rw [sub_sub_sub_cancel_right, Roots.up_apply, ← map_one (toC (K := Cl)), ← map_sub, nnnorm_toC]; exact (Roots.norm_sub_apply ..).le

theorem exists_jump (b : Bounded W) (c : Fintype.card ι = 2 * n - 1) (a : ∀ i, Analytic W (t i)) {g} (k : Analytic W g) :
    ∃ q > 1, ∀ 𝒰 : Ultrafilter (Pt n), Free 𝒰.1 t → ∀ᶠ z in 𝒰, z ∈ W → ‖g z‖₊ < q → ‖g z‖₊ ≤ 1 := by
  obtain ⟨q, l, s⟩ := spanned_range fun i => .of_analytic (a i)
  obtain ⟨N, κ, l, h⟩ := s.exists_finset_approx_log_norm l b c k one_pos
  obtain ⟨H, s, g, -, h⟩ := h t mem_range_self
  obtain ⟨μ, p, e⟩ := (s.eventually_all.2 fun v _ => eventually_imp_distrib_left.2 (eventually_lt_nhds (a := 0) (b := v))).exists_gt
  refine ⟨pw (-μ), negPower_zero ▸ powNeg_lt_powNeg_iff.2 (by simpa), fun 𝒰 f => ?_⟩
  filter_upwards [g.big (c := 1) f le_rfl (by simp), eventually_all.2 f.eventually_norm] with z x y m u
  simp at x; refine le_of_not_gt fun o => ?_
  obtain ⟨v, m, d⟩ := h z m (y · |>.le) (l.trans_le x) o
  rw [x.antisymm' (g.le (y · |>.le)), log_one₂, neg_zero, abs_nonpos_iff, sub_eq_zero] at d
  exact (e v m (d ▸ Real.logb_pos ell_gt o)).not_ge (d ▸ (log_le_iff_le_powNeg o.pos.ne').2 u.le)

theorem peak {F : MvPolynomial ι ℤ} {μ q : ℚ} {a b ε : ℝ} {f} (c : Fintype.card ι = 2 * n - 1) (J : j ≠ 0) (p : 0 < (μ : ℝ)) (o : 0 < (q : ℝ)) (l : a ≤ b) (e : 0 < ε)
    (big : (1 + 1 / μ : ℝ) ≤ ε / q * (μ * ℓ ^ j)) (E : Edge {z | (∀ i, ‖t i z‖₊ ≤ pw (-μ)) ∧ pw μ ≤ ‖aeval (t · z) F‖₊} V ∅) (T : ∀ i, Analytic V (t i))
    (A : Analytic V f) (up : ∀ z, (∀ i, ‖t i z‖₊ ≤ pw (-μ)) → ‖aeval (t · z) F‖₊ ≤ pw (-1)) (B : ∀ z ∈ V, ‖f z‖₊ ≤ pw (-b))
    (low : ∀ z ∈ V, pw μ ≤ ‖aeval (t · z) F‖₊ → (∀ i, ‖t i z ^ ℓ ^ j - t i z‖₊ ≤ pw q) → ‖aeval (t · z) F‖₊ = 1 ∧ ‖f z‖₊ ≤ pw (-a))
    {x} (m : x ∈ V) (u : ‖aeval (t · x) F‖₊ = 1) (w : ∀ i, ‖t i x ^ ℓ ^ j - t i x‖₊ = 1) : ‖f x‖₊ ≤ pw (-(a + ε * (b - a))) := by
  classical
  obtain ⟨k⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by have := NeZero.pos n; omega)
  have P (i) : Analytic V fun z => t i z ^ ℓ ^ j - t i z := (analytic V).sub_mem (pow_mem (T i) _) (T i)
  have H : Analytic V fun z => aeval (t · z) F := by simpa [MvPolynomial.aeval_def] using analytic_mvPolynomial_eval T (F.map (algebraMap ..))
  have W : Walled _ V {z | ‖aeval (t · z) F‖₊ = pw μ ∨ ‖t k z ^ ℓ ^ j - t k z‖₊ = pw q ∨ ‖t k z ^ ℓ ^ j - t k z‖₊ = pw (-μ * ℓ ^ j : ℚ)} := ⟨∅, E, by simp⟩
  have W := ((W.ge (fun _ : Unit => μ) (fun _ => .of_analytic H) fun _ _ _ => .inl).ge (fun _ : Unit => q) (fun _ => (Modulus.of_analytic (P k)).subset fun _ => And.left)
    fun _ _ _ h => .inr (.inl h)).all (fun _ : Unit => ⟨(Modulus.of_analytic (P k)).subset fun _ m => m.1.1, .pw (-μ * ℓ ^ j), .const (negPower_pos _)⟩) fun _ _ _ _ h => .inr (.inr h)
  obtain ⟨Y, y⟩ : ∃ Y : Set (Pt n), ∀ z, z ∈ Y ↔ z ∈ V ∧ pw μ ≤ ‖aeval (t · z) F‖₊ ∧ pw q ≤ ‖t k z ^ ℓ ^ j - t k z‖₊ ∧ ‖t k z ^ ℓ ^ j - t k z‖₊ ≤ pw (-μ * ℓ ^ j : ℚ) ∧
    ∀ i, ‖t i z ^ ℓ ^ j - t i z‖₊ ≤ ‖t k z ^ ℓ ^ j - t k z‖₊ := ⟨{_z | _}, fun _ => .rfl⟩
  have S {z} (m : z ∈ Y) (i) : ‖t i z‖₊ ≤ pw (-μ) := let ⟨_, _, _, a, b⟩ := (y z).1 m; le_of_frob J (negPower_zero ▸ negPower_anti (by linarith)) ((b i).trans (a.trans (by simp [negPower_pow])))
  have Z := (W.peak (V := Y) (κ := {i // i ≠ k}) (fun i => ⟨(Modulus.of_analytic (P i)).subset fun _ m => m.1.1.1, (Modulus.of_analytic (P k)).subset fun _ m => m.1.1.1,
    _, negPower_pos _, fun _ m => m.1.2 ()⟩) (by ext z; simp only [y, mem_ofPred_eq, Subtype.forall, forall_const]; grind) fun z m => ⟨S m, ((y z).1 m).2.1⟩).2
  have s : Y ⊆ V := fun z m => ((y z).1 m).1
  have d := sub_nonneg.2 l
  refine (le_of_peak (B := {_z | _}) Z (((Harmonic.const a).add (((Harmonic.of_analytic (analytic_mono₂ (P k) s) ⟨_, negPower_pos _, fun z m => ((y z).1 m).2.2.1⟩).add (.const q)).const_mul
    (ε / q * (b - a)))).sub ((Harmonic.of_analytic (analytic_mono₂ H s) ⟨_, negPower_pos _, fun z m => ((y z).1 m).2.1⟩).const_mul ((b - a) / μ))) (analytic_mono₂ A s) (fun z m h => ?_)
    ((y x).2 (by simp only [u, w, ← negPower_zero, negPower_le_negPower]; simp [m, p.le, o.le]; positivity))).trans (negPower_anti ?_)
  swap; · simp [u, w, mul_right_comm _ (b - a), o.ne']
  obtain ⟨v, x, u, -, w⟩ := (y z).1 m
  obtain h | h | h := h.resolve_right fun h => by grw [ncard_le_card] at h; have := NeZero.pos n; simp [c] at h; omega
  · grw [B z v, negPower_le_negPower, h, ← neg_le_log₂ u]; simp [p.ne']
  · obtain ⟨e, l⟩ := low z v x (h ▸ w); simpa [e, h]
  · grw [B z v, negPower_le_negPower, h, (log_le_iff_le_powNeg ((negPower_pos _).trans_le x).ne').2 (up z (S m)), log_negPower]; push_cast
    linear_combination (b - a) * big + (by positivity : 0 ≤ ε / q * (b - a) * q)

theorem at_vertex {κ : Type} [Finite κ] {g : κ → Pt n → Cl} (h : Bounded W) (k : W ∈ around U) (G : ∀ i, Analytic W (g i)) (out : ∀ z ∈ W, z ∈ U ↔ ∀ i, ‖g i z‖₊ ≤ 1)
    (c : Fintype.card ι = 2 * n - 1) (T : ∀ i, Analytic W (t i)) {δ : ℝ≥0} {ε : ℝ} (p : 0 < δ) (e : 0 < ε) : ∃ s : Finset (Pt n), ↑s ⊆ U ∧ ∀ f, Analytic W f → ∀ a b : ℝ,
    a ≤ b → (∀ o ∈ s, ∀ z ∈ U, ‖z.entry - o.entry‖₊ ≤ δ → ‖f z‖₊ ≤ pw (-a)) → (∀ z ∈ W, ‖f z‖₊ ≤ pw (-b)) →
      ∀ 𝒰 : Ultrafilter (Pt n), U ∈ 𝒰 → Free 𝒰.1 t → ∀ᶠ z in 𝒰, ‖f z‖₊ ≤ pw (-(a + ε * (b - a))) := by
  obtain ⟨u, A, S, gen, q, q1, net⟩ := exists_tubes h c T p
  have sub := subset_of_around k
  choose r r1 jump using fun i => exists_jump h c (A · |>.1) (G i)
  obtain ⟨F, p, P⟩ := of_free fun 𝒰 f => Eventually.and (gen 𝒰 f) (eventually_all.2 (jump · 𝒰 f))
  obtain ⟨F', p', H⟩ := exists_splits (h.subset sub) c ((fine_subset k).mono fun _ l i => .of_analytic (analytic_mono₂ (A i).1 l))
    (fine_subset (Eventually.and k (eventually_all.2 fun i => (Slow.analytic k (G i)).lt (fun z m => (out z (sub m)).1 m i) (r1 i))))
  obtain ⟨μ, ⟨v, -, cov, H⟩, ⟨μ0, μ1⟩, up⟩ := (Tendsto.eventually (l₁ := 𝓝[>] (0 : ℚ)) ((Rat.continuous_coe_real.tendsto' 0 0 (by simp)).inf (by simp)) <|
    (H (F * F') (by simp)).and <| .and (Ioo_mem_nhdsGT one_pos) <|
      eval_margin (algebraMap ℤ Cl) (F * F') (D := pw (-1)) (fun _ => IsUltrametricDist.nnnorm_intCast_le_one ..) (negPower_zero ▸ powNeg_lt_powNeg_iff.2 (by simp))).exists
  rify at q1
  obtain ⟨j, J, big⟩ := ((eventually_ne_atTop 0).and (eventually_le_pow ((1 + 1 / μ) / (ε / q * μ)))).exists
  rw [div_le_iff₀' (by positivity), mul_assoc] at big
  obtain ⟨s, l, net⟩ := net j J {z ∈ U | z ∈ S ∧ ∀ i, ‖u i z ^ ℓ ^ j - u i z‖₊ ≤ pw q} (fun z m => ⟨m.2.1, sub m.1⟩) fun _ m => m.2.2
  refine ⟨s, fun _ m => (l m).1, fun f an a b l low B 𝒰 m o => ?_⟩
  replace o := o.of_near fun i => mem_of_superset m fun z m => (A i).2 z (sub m)
  have X (i : ι) : Prim (.X i ^ ℓ ^ j - .X i) := by
    rw [Prim, map_sub, map_pow, MvPolynomial.map_X, sub_ne_zero]; exact ne_of_apply_ne MvPolynomial.totalDegree (by simp [J, ell_prime.ne_one])
  filter_upwards [m, o _ (Prim.mul p p'), eventually_all.2 fun i => o _ (X i)] with z m x y
  obtain ⟨V, m, Z⟩ := cov m
  obtain ⟨L, E⟩ := H V m
  have w : V ⊆ W := fun _ m => (L m).1
  refine peak c J μ0 (by linarith) l e big E (fun i => analytic_mono₂ (A i).1 w) (analytic_mono₂ an w) (fun z h => (up _ h).1) (fun z m => B z (w m))
    (fun z m x y => ?_) Z x (by simpa using y)
  have le (i) := le_of_frob J le_rfl ((y i).trans ((negPower_le_one.2 (zero_le_one.trans q1)).trans (one_pow _).ge))
  have one : 1 ≤ ‖aeval (u · z) (F * F')‖₊ := le_of_not_gt fun l => μ1.not_ge <| negPower_le_negPower.1 <| x.trans <| (le_frob (x := 0) J (by simp) l).trans <| by
    simpa using frob_aeval (fun i => ⟨le i, (y i).trans (negPower_anti q1)⟩) (F * F')
  obtain ⟨s, r⟩ := P z le (one.trans (le_of_dvd (dvd_mul_right F F') le))
  have I := (out z (w m)).2 fun i => r i (w m) ((L m).2 i)
  obtain ⟨o, m, d⟩ := net z ⟨I, s, y⟩
  exact ⟨one.antisymm' (aeval_le (F * F') le), low o m z I d⟩
end Balls

variable [NeZero n]

theorem exists_balls (h : Affinoid U) (k : V ∈ around U) {δ ε : ℝ} (p : 0 < δ) (e : 0 < ε) : ∃ s : Finset (Pt n), ↑s ⊆ U ∧ ∀ f, Analytic V f → ∀ a b : ℝ, a ≤ b →
    (∀ o ∈ s, ∀ z ∈ U, ‖z.entry - o.entry‖ ≤ δ → ‖f z‖ ≤ (ℓ : ℝ) ^ a) → (∀ z ∈ V, ‖f z‖ ≤ (ℓ : ℝ) ^ b) → ∀ z ∈ U, ‖f z‖ ≤ (ℓ : ℝ) ^ (a + ε * (b - a)) := by
  classical
  obtain ⟨s, d, D, t, T, E⟩ := h.2
  let g (i : Option t) : Pt n → Cl := i.elim 1 (↑)
  have G (Y i) : Analytic Y (g i) := ⟨s, .of_polys (i.rec (one_mem _) fun i => T i i.2)⟩
  replace E (z) : z ∈ U ↔ ∀ i, ‖g i z‖₊ ≤ ‖d z‖₊ := by simp [E, Option.forall, g]
  obtain ⟨W, m, b⟩ := around_bounded h.1
  have A (i) : Analytic (W ∩ V ∩ {z | 2⁻¹ < ‖d z‖₊}) fun z => g i z / d z := analytic_mul₂ (G _ i) (analytic_inv₂ ⟨s, .of_polys D⟩ ⟨2⁻¹, by simp, fun _ m => m.2.le⟩)
  choose S l H using fun u : Fin (2 * n - 1) → Option t => Balls.at_vertex (b.1.subset fun _ m => m.1.1)
    (inter_mem (inter_mem m k) ((Slow.poly D).gt (fun z m => nnnorm_one.ge.trans ((E z).1 m none)) (a := 2⁻¹) (by norm_num))) A
    (fun z m => by simp [E, div_le_one (show 2⁻¹ < ‖d z‖₊ from m.2).pos]) (by simp) (A <| u ·) (δ := ⟨δ, p.le⟩) p e
  simp only [le_rpow_iff]
  refine ⟨Finset.univ.biUnion S, by simpa, fun f an a b le low B z m => ?_⟩
  obtain ⟨Y, R, y, sub, P, lt⟩ := h.1.exists_proper
  have P := P.sep y ⟨s, .of_polys D⟩ (G Y) one_pos fun z _ h => nnnorm_one.ge.trans (h none)
  rw [show {z ∈ Y | ∀ i, ‖g i z‖₊ ≤ ‖d z‖₊} = U by simpa [← E]] at P
  obtain ⟨𝒰, t, M, F, X⟩ := P.shilov_exists_max_at_free_vertex h (analytic_mono₂ an (subset_of_around k)) ⟨z, m⟩
  choose u e using fun i => (M i).resolve_left fun m => let ⟨z, a, b⟩ := (X.and (F.eventually_norm i)).exists; (lt _ m z a.1).ne b
  obtain ⟨x, a, b⟩ := (X.and (H u f (analytic_mono₂ an fun _ m => m.1.2) a b le (fun o m => low o (Finset.mem_biUnion.2 ⟨u, by simpa⟩)) (fun z m => B z m.1.2) 𝒰
    (X.mono fun _ => And.left) (by rwa [← funext e] at F))).exists
  exact (a.2 z m).trans b

theorem Psh.of_balls (k : V ∈ around U) {C : ℝ} (h : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ U, ∀ s : Finset (Pt n), ↑s ⊆ U → ∃ f, Analytic V f ∧ ∃ k > (0 : ℝ),
    (∀ z ∈ V, ‖f z‖ ≤ (ℓ : ℝ) ^ (C * k)) ∧ (∀ o ∈ s, ∀ z ∈ U, ‖z.entry - o.entry‖ ≤ δ → ‖f z‖ ≤ (ℓ : ℝ) ^ ((φ o + ε) * k)) ∧ (ℓ : ℝ) ^ ((φ x - ε) * k) ≤ ‖f x‖) : Psh U φ := by
  classical
  intro x m ε e ι _ W c H
  have := Fintype.ofFinite ι
  obtain ⟨δ, p, h⟩ := h _ (half_pos e)
  choose s l B using fun i => exists_balls (H i).1 (map_mono (close_mono (H i).2.1) k) p (ε := ε / 2 / (|C - c i| + 1)) (by positivity)
  obtain ⟨f, a, r, p, b, low, X⟩ := h x m (Finset.univ.biUnion s) (by simpa using fun i => (l i).trans (H i).2.1)
  have L := ell_gt.le
  refine ⟨f, analytic_mono₂ a (subset_of_around k), r, p, (Real.rpow_le_rpow_of_exponent_le L (mul_le_mul_of_nonneg_right (by linarith) p.le)).trans X, fun i z m => (B i f a ((c i + ε / 2) * r) ((c i + ε / 2 + (|C - c i| + 1)) * r)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) p.le) (fun o y z m d => (low o (Finset.mem_biUnion.2 ⟨i, by simpa⟩) z ((H i).2.1 m) d).trans 
      (Real.rpow_le_rpow_of_exponent_le L (mul_le_mul_of_nonneg_right (by linarith [(H i).2.2 o (l i y)]) p.le)))
    (fun z m => (b z m).trans (Real.rpow_le_rpow_of_exponent_le L (mul_le_mul_of_nonneg_right (by linarith [le_abs_self (C - c i)]) p.le))) z m).trans_eq (congrArg _ (by field_simp; ring))⟩

end SteinbergForms.Leaf.Potential
