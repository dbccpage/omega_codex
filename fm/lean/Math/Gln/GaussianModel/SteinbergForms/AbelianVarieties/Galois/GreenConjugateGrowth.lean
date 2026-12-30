import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Galois.EntireConjugates
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Galois.Endomorphisms

noncomputable section
namespace SteinbergForms.Abelian
open Matrix Module Asymptotics Filter Topology
open scoped ComplexOrder ComplexConjugate Real
set_option linter.unusedSectionVars false

namespace Galois
open Torus

variable {V W ι κ : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [Fintype κ] {σ : ℂ ≃+* ℂ} {A : Torus V ι} {Λ : Submodule ℤ V}
  {H H' : Matrix ι ι ℂ} {f g : (ι → ℂ) → ℂ}

theorem nonpos_of_double {X : Type*} {q : X → ℝ} (d : X → X) (h : ∀ x, q (d x) = 4 * q x) {c} (b : ∀ x, q x ≤ c) (x) : q x ≤ 0 := by
  have : Nonempty X := ⟨x⟩
  have l (x) := le_ciSup (f := q) ⟨c, Set.forall_mem_range.2 b⟩ x
  have : ⨆ x, q x ≤ (⨆ x, q x) / 4 := ciSup_le fun x => by linarith [l (d x), h x]
  linarith [l x]

theorem exists_quadratic {h : (ι → ℂ) → ℝ} (t : Continuous h) {c} (b : ∀ x y, |h (x + y) + h (x - y) - 2 * (h x + h y)| ≤ c) :
    ∃ B : LinearMap.BilinForm ℝ (ι → ℂ), (∀ x y, B x y = B y x) ∧ ∃ c, ∀ x, |h x - B x x| ≤ c := by
  obtain ⟨G, t, d, e, l⟩ : ∃ G, Continuous G ∧ (∀ x, G (2 • x) = 4 * G x) ∧ ∃ c, ∀ x, |h x - G x| ≤ c := by
    let u (n : ℕ) (x : ι → ℂ) := (h (2 • 2 ^ n • x) - 4 * h (2 ^ n • x)) / 4 * 4⁻¹ ^ n
    have l (n x) : ‖u n x‖ ≤ (c + |h 0|) / 4 * 4⁻¹ ^ n := by
      refine norm_mul_le_of_le ?_ (by simp)
      have := abs_le.1 (b (2 ^ n • x) (2 ^ n • x)); rw [sub_self, ← two_nsmul] at this
      exact abs_le.2 ⟨by linarith [le_abs_self (h 0)], by linarith [neg_abs_le (h 0)]⟩
    have s := (summable_geometric_of_lt_one (r := 4⁻¹) (by simp) (by norm_num)).mul_left ((c + |h 0|) / 4)
    refine ⟨fun x => h x + ∑' n, u n x, t.add (continuous_tsum (fun n => by fun_prop) s l), fun x => ?_, _, fun x => by simpa using tsum_of_norm_bounded s.hasSum (l · x)⟩
    have e (n) : u n (2 • x) = 4 * u (n + 1) x := by simp only [u, pow_succ, mul_smul]; ring
    simp only [e, tsum_mul_left, (s.of_norm_bounded (l · x)).tsum_eq_zero_add]
    have : u 0 x = (h (2 • x) - 4 * h x) / 4 := by simp only [u, pow_zero, one_smul, mul_one]
    linarith
  have p (x y) : G (x + y) + G (x - y) - 2 * (G x + G y) = 0 := abs_nonpos_iff.1 <|
    nonpos_of_double (q := fun x : _ × _ => |G (x.1 + x.2) + G (x.1 - x.2) - 2 * (G x.1 + G x.2)|) (2 • ·) (c := c + 6 * e)
      (fun x => by
        rw [← abs_of_pos (four_pos (α := ℝ)), ← abs_mul]; simp only [Prod.smul_fst, Prod.smul_snd, ← smul_add, ← smul_sub, d]; ring_nf)
      (fun ⟨x, y⟩ => by simp only [abs_le] at b l ⊢; constructor <;> linarith [b x y, l x, l y, l (x + y), l (x - y)]) (x, y)
  have z : G 0 = 0 := by have := d 0; rw [smul_zero] at this; linarith
  have n (x y) : G (x - y) = G (y - x) := by linarith [p x y, add_comm y x ▸ p y x]
  let B (x y) := (G (x + y) - G (x - y)) / 4
  have s (x y) : B x y = B y x := by simp only [B, n x y, add_comm x y]
  have a (x y z) : B (x + y) z = B x z + B y z := by
    have a := p (x + z) y; have b := p (x - z) y; have c := p (y + z) x; have d := p (y - z) x
    rw [n] at c d; simp only [B]; ring_nf at a b c d ⊢; linarith
  have m (c : ℝ) (x y) : B (c • x) y = c • B x y := map_real_smul (AddMonoidHom.mk' (B · y) (a · · y)) (show Continuous (B · y) by fun_prop) c x
  exact ⟨.mk₂ ℝ B a m (fun x _ _ => by simp only [s x, a]) fun _ x _ => by simp only [s x, m], s, e, fun x => by
    simpa only [LinearMap.mk₂_apply, B, ← two_nsmul, d, sub_self, z, sub_zero, mul_div_cancel_left₀ _ (four_ne_zero (α := ℝ))] using l x⟩

theorem exists_hermitian {B : LinearMap.BilinForm ℝ (ι → ℂ)} (s : ∀ x y, B x y = B y x) (h : ∀ x, B x (Complex.I • x) = 0) :
    ∃ H : Matrix ι ι ℂ, H.IsHermitian ∧ ∀ x, B x x = (herm H x x).re := by
  classical
  have k (x y) : B (Complex.I • x) y = -B x (Complex.I • y) := by have := h (x + y); simp only [smul_add, map_add, LinearMap.add_apply, h] at this; linarith [s y (Complex.I • x)]
  let H : Matrix ι ι ℂ := of fun i j => ⟨B (Pi.single j 1) (Pi.single i 1), B (Pi.single j 1) (Complex.I • Pi.single i 1)⟩
  have e : imForm H = B.compl₂ (Complex.I • .id) := LinearMap.BilinForm.ext_basis (Complex.basisOneI.smulTower (Pi.basisFun ℂ ι)) <| by
    have this (i j) : herm H (Pi.single j 1) (Pi.single i 1) = H i j := by simp [herm]
    simp [Fin.forall_fin_two, this, k, smul_smul]; simp [H]
  refine ⟨H, .ext fun i j => Complex.ext (s ..) ((k ..).symm.trans (s ..)), fun x => ?_⟩
  simpa [k, smul_smul] using congr($e (Complex.I • x) x).symm

theorem form_ext (h : ∀ a b, A.form H a b = A.form H' a b) : H = H' := by
  have := A.finite
  have : imForm H = imForm H' := LinearMap.BilinForm.ext_basis (A.realBasis (finBasis ℚ V)) fun i j => by simpa [form] using h ..
  exact herm_ext fun x y => congr($this x y)

theorem exists_log_le {X : Type*} {u v : X → ℝ} (h : u =O[⊤] v) (a : ∀ x, u x ≠ 0) (b : ∀ x, v x ≠ 0) : ∃ c, ∀ x, (u x).log ≤ c + (v x).log := by
  obtain ⟨c, p, l⟩ := h.exists_pos
  exact ⟨c.log, fun x => by simpa [Real.log_mul, p.ne', b] using Real.log_le_log (norm_pos_iff.2 (a x)) (isBigOWith_top.1 l x)⟩

variable (A Λ H) in
def gens : Finset ((ι → ℂ) → ℂ) := Classical.epsilon fun s : Finset _ => .span ℂ s = A.theta Λ H

variable (σ A Λ H) in
def size (P : V × (ι → ℂ)) : ℝ := ∑ f ∈ gens A Λ H, ‖ev H σ A f P‖

theorem size_nonneg (P) : 0 ≤ size σ A Λ H P := by unfold size; positivity

variable [Λ.IsLattice ℚ]

theorem exists_linear {E : Type*} [AddCommGroup E] [Module ℝ E] (φ : Matrix ι ι ℂ → E) (h : ∀ H H', A.Ample Λ H → A.Ample Λ H' → φ (H + H') = φ H + φ H') :
    ∃ T : Matrix ι ι ℂ →ₗ[ℝ] E, ∀ H, A.Ample Λ H → T H = φ H := by
  obtain ⟨s, l, e, i⟩ := exists_linearIndependent ℝ {H | A.Ample Λ H}
  obtain ⟨T, t⟩ := ((Basis.span i).constr ℝ (φ ·)).exists_extend
  replace t (H) (m : H ∈ s) : T H = φ H := by
    simpa [Basis.span_apply] using congr($t (Basis.span i ⟨H, m⟩)).trans ((Basis.span i).constr_basis ..)
  refine ⟨T, fun H a => ?_⟩
  let ψ (H) := φ H - T H
  have add {H H'} (a : A.Ample Λ H) (b : A.Ample Λ H') : ψ (H + H') = ψ H + ψ H' := by simp only [ψ, h _ _ a b, map_add]; abel
  let G : AddSubgroup (Matrix ι ι ℂ × E) :=
    { carrier := {x | ∃ P Q, A.Ample Λ P ∧ A.Ample Λ Q ∧ x = (P - Q, ψ P - ψ Q)}
      zero_mem' := ⟨H, H, a, a, by simp [Prod.ext_iff]⟩
      neg_mem' := fun ⟨P, Q, a, b, e⟩ => ⟨Q, P, b, a, by simp [e]⟩
      add_mem' := fun ⟨_, _, a, b, e⟩ ⟨_, _, c, d, f⟩ => ⟨_, _, a.add c, b.add d, by simp [e, f, add a c, add b d, sub_add_sub_comm]⟩ }
  obtain ⟨n, c, K, e⟩ := Submodule.mem_span_set'.1 (e.ge (Submodule.subset_span a))
  obtain ⟨r, o⟩ := Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℝ))
  obtain ⟨⟨k, z⟩, u⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun i => r (c i)
  choose j u using u
  have v : k • H = ∑ i, j i • (K i).1 := form_ext (A := A) fun x y => by
    let F : Matrix ι ι ℂ →ₗ[ℝ] ℝ := ⟨⟨(A.form · x y), by simp⟩, by simp⟩
    have R {H} (a : A.Ample Λ H) (c : ℝ) : r (c * F H) = r c * F H := by
      obtain ⟨q, e : F H = q⟩ := a.rational.2 x y; rw [e, mul_comm, ← Rat.smul_def, map_smul]; simp [mul_comm]
    have w := R a 1
    change F _ = F _
    rw [o, one_mul, Rat.cast_one, one_mul] at w
    rw [map_zsmul, ← w, ← e]; simp only [map_sum, map_zsmul, map_smul, smul_eq_mul, Rat.cast_sum, R (l (K _).2), Finset.smul_sum]
    congr! 1 with i; simpa [mul_assoc] using congr((($(u i) : ℚ) : ℝ) * F (K i)).symm
  have m {P} (b : A.Ample Λ P) : (P, ψ P) ∈ G := ⟨_, _, b.add a, a, by simp [add b a]⟩
  obtain ⟨P, Q, -, -, w⟩ := G.sub_mem (zsmul_mem (m a) k) (G.sum_mem (t := .univ) fun i _ => zsmul_mem (m (l (K i).2)) (j i))
  simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, v, sub_self] at w
  rw [sub_eq_zero.1 w.1.symm] at w
  simpa [ψ, t _ (K _).2, ← Int.cast_smul_eq_zsmul ℝ, nonZeroDivisors.ne_zero z, sub_eq_zero, eq_comm (a := φ H)] using w.2

section
variable {X : Type} {p q : X → V × (ι → ℂ)} {w : X → ℝ} (a : A.Ample Λ H)
include a

theorem span_gens : .span ℂ (gens A Λ H) = A.theta Λ H := Classical.epsilon_spec (fg_theta a)
theorem mem_of_gens (m : f ∈ gens A Λ H) : f ∈ A.theta Λ H := (span_gens a).le (Submodule.subset_span m)

theorem isBigO_span {s} (h : ∀ f ∈ s, f ∈ A.theta Λ H ∧ (fun x => ev H σ A f (p x)) =O[⊤] w) (m : f ∈ Submodule.span ℂ s) : (fun x => ev H σ A f (p x)) =O[⊤] w := by
  have l := Submodule.span_le.2 fun f m => (h f m).1
  induction m using Submodule.span_induction with
  | mem f m => exact (h f m).2
  | zero => simpa only [ev_zero] using isBigO_zero ..
  | add _ _ m n u v => simpa only [ev_add a (l m) (l n)] using u.add v
  | smul c _ m u => simpa only [ev_smul a (l m)] using u.const_mul_left _

theorem ev_isBigO (m : f ∈ A.theta Λ H) : (fun x => ev H σ A f (p x)) =O[⊤] fun x => size σ A Λ H (p x) :=
  isBigO_span a (fun f m => ⟨mem_of_gens a m, .of_norm_le fun x => Finset.single_le_sum (f := (‖ev H σ A · (p x)‖)) (by simp) m⟩) ((span_gens a).ge m)

theorem size_mul_isBigO (b : A.Ample Λ H') (h : ∀ f ∈ A.theta Λ H, ∀ g ∈ A.theta Λ H', (fun x => ev H σ A f (p x) * ev H' σ A g (q x)) =O[⊤] w) :
    (fun x => size σ A Λ H (p x) * size σ A Λ H' (q x)) =O[⊤] w := by
  simp only [size, Finset.sum_mul_sum, ← norm_mul]
  exact .fun_sum fun f m => .fun_sum fun g n => (h f (mem_of_gens a m) g (mem_of_gens b n)).norm_left

theorem ev_isBigO_mul (b : A.Ample Λ H') (m : f ∈ A.theta Λ H * A.theta Λ H') :
    (fun x => ev (H + H') σ A f (p x)) =O[⊤] fun x => size σ A Λ H (p x) * size σ A Λ H' (p x) := by
  refine isBigO_span (a.add b) ?_ ((Submodule.mul_eq_span_mul_set ..).le m)
  rintro _ ⟨f, m, g, n, rfl⟩
  exact ⟨mul_mem_theta m n, by simpa only [ev_mul a b m n] using (ev_isBigO a m).mul (ev_isBigO b n)⟩

theorem ev_isBigO_sq (m : f ∈ A.theta Λ (2 • H)) : (fun x => ev (2 • H) σ A f (p x)) =O[⊤] fun x => size σ A Λ H (p x) ^ 2 := by
  simpa only [two_nsmul, sq] using ev_isBigO_mul a a (a.theta_sq.ge m)

theorem size_add_sub : (fun x => size σ A Λ H (p x + q x) * size σ A Λ H (p x - q x)) =O[⊤] fun x => (size σ A Λ H (p x) * size σ A Λ H (q x)) ^ 2 :=
  size_mul_isBigO a a fun f m g n => by
    obtain ⟨r, u, v, h⟩ := ev_addition (σ := σ) a m n
    simp only [h, mul_pow]; exact .fun_sum fun i _ => (ev_isBigO_sq a (u i).2).mul (ev_isBigO_sq a (v i).2)

theorem size_double : (fun x => (size σ A Λ H (p x) * size σ A Λ H (p x)) ^ 2) =O[⊤] fun x => size σ A Λ H (2 • p x) := by
  refine ((size_mul_isBigO (w := fun x => √(size σ A Λ H (2 • p x))) a a fun f m g n => ?_).pow 2).congr_right fun _ => Real.sq_sqrt (size_nonneg _)
  simp only [← ev_two a m n]
  refine isBigO_span (a.nsmul two_pos) ?_ (a.le_span_split (two_nsmul H ▸ mul_mem_theta m n))
  rintro f ⟨m, ⟨u, n, e⟩, -⟩
  refine ⟨m, .of_pow two_ne_zero ((ev_isBigO (σ := σ) (p := (2 • p ·)) a n).congr (fun x => ?_) fun _ => (Real.sq_sqrt (size_nonneg _)).symm)⟩
  rw [← ev_double a n, ← funext e, Pi.pow_apply, sq, ← ev_two (a.nsmul two_pos) m m]; rfl

theorem size_le_add_sub : (fun x => (size σ A Λ H (p x) * size σ A Λ H (q x)) ^ 2) =O[⊤] fun x => size σ A Λ H (p x + q x) * size σ A Λ H (p x - q x) :=
  .of_pow two_ne_zero <| .trans (((size_double (σ := σ) (p := p) a).mul (size_double (σ := σ) (p := q) a)).congr (fun _ => by simp only [Pi.pow_apply]; ring)
    fun _ => by congr 2 <;> abel) (size_add_sub (p := fun x => p x + q x) (q := fun x => p x - q x) a)

theorem size_ne_iff {P} : size σ A Λ H P ≠ 0 ↔ ∃ f ∈ A.theta Λ H, ev H σ A f P ≠ 0 :=
  ⟨fun n => let ⟨f, m, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero n; ⟨f, mem_of_gens a m, by simpa using n⟩,
    fun ⟨_, m, n⟩ e => n ((ev_isBigO (p := id) a m).eq_zero_imp P e)⟩

theorem continuous_size : Continuous fun z => size σ A Λ H (0, z) := continuous_finsetSum _ fun _ m => (conj_ev a (mem_of_gens a m) 0).right.continuous.norm

theorem size_ne (P) : size σ A Λ H P ≠ 0 := by
  have v (b) : size σ A Λ H (b, 0) ≠ 0 := (size_ne_iff a).2 <|
    (exists_theta_ne a.1 a.even (A.emb b)).imp fun f ⟨m, n⟩ => ⟨m, (conj_ev a m b).value.trans_ne (by simpa using n)⟩
  let S : AddSubmonoid (V × (ι → ℂ)) := ⟨⟨{P | size σ A Λ H P ≠ 0}, fun {P Q} m n e => pow_ne_zero 2 (mul_ne_zero m n) <|
    (size_le_add_sub (p := id) (q := fun _ => Q) a).eq_zero_imp P (mul_eq_zero_of_left e _)⟩, v 0⟩
  obtain ⟨k, n, p⟩ := ((((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).zero_smul_const P.2).eventually ((continuous_size a).continuousAt.eventually_ne (v 0))).and
    (eventually_ne_atTop 0)).exists
  have := S.add_mem (v P.1) (S.nsmul_mem n k)
  rwa [Prod.smul_mk, smul_zero, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by positivity), Prod.mk_add_mk, add_zero, zero_add] at this

theorem exists_ev_ne (σ P) : ∃ f ∈ A.theta Λ H, ev H σ A f P ≠ 0 := (size_ne_iff a).1 (size_ne a P)

end

theorem exists_green [A.HasCM] (σ) (a : A.Ample Λ H) :
    ∃ K : Matrix ι ι ℂ, K.IsHermitian ∧ (H.IsDiag → K.IsDiag) ∧ ∃ c, ∀ z, |(size σ A Λ H (0, z) * weight K z).log| ≤ c := by
  classical
  let h (H z) := (size σ A Λ H (0, z)).log
  have k (H) (a : A.Ample Λ H) : ∃ B : LinearMap.BilinForm ℝ (ι → ℂ), (∀ x y, B x y = B y x) ∧ ∃ c, ∀ x, |h H x - B x x| ≤ c := by
    have n := size_ne (σ := σ) a
    obtain ⟨c, u⟩ := exists_log_le (size_add_sub (σ := σ) (p := Prod.fst) (q := Prod.snd) a) (by simp [n]) (by simp [n])
    obtain ⟨d, v⟩ := exists_log_le (size_le_add_sub (σ := σ) (p := Prod.fst) (q := Prod.snd) a) (by simp [n]) (by simp [n])
    refine exists_quadratic (c := max c d) ((continuous_size a).log fun _ => n _) fun x y => ?_
    have u := u ((0, x), 0, y); have v := v ((0, x), 0, y)
    simp [Real.log_mul, n] at u v
    exact abs_le.2 ⟨by linarith [le_max_right c d], by linarith [le_max_left c d]⟩
  choose! B s c b using k
  simp only [abs_le] at b
  have pull {H H'} (a : A.Ample Λ H) (a' : A.Ample Λ H') {M : Matrix ι ι ℂ} {u : V → V} (e : ∀ a, A.emb (u a) = M *ᵥ A.emb a) (l : ∀ a ∈ Λ, u a ∈ Λ) :
      ∀ z, B H z z + B H' (M.map σ *ᵥ z) (M.map σ *ᵥ z) - B (H + Mᴴ * H' * M) z z ≤ 0 := by
    have t := a.add_pull a' e l
    obtain ⟨d, k⟩ := exists_log_le (size_mul_isBigO (σ := σ) (p := ((0, ·))) (q := ((0, M.map σ *ᵥ ·))) a a' fun f m g n =>
      (ev_isBigO (σ := σ) (p := ((0, ·))) t (mul_mem_theta m (linear_mem_theta (fun a h => ⟨_, l a h, e a⟩) n))).congr_left fun z => by
        rw [ev_pull_mul e a a' m n, show u 0 = 0 from A.emb_injective (by simp [e])]) (by simp [size_ne a, size_ne a']) fun _ => size_ne t _
    refine nonpos_of_double (2 • ·) (c := d + c H + c H' + c (H + Mᴴ * H' * M)) (fun z => by simp only [two_nsmul, mulVec_add, map_add, LinearMap.add_apply]; ring) fun z => ?_
    have := k z; rw [Real.log_mul (size_ne a _) (size_ne a' _)] at this
    linarith [b _ a z, b _ a' (M.map σ *ᵥ z), b _ t z]
  obtain ⟨T, t⟩ := exists_linear (A := A) (Λ := Λ) (fun H z => B H z z) <| by
    have k {H H'} (a : A.Ample Λ H) (a' : A.Ample Λ H') (p : (H' - H).PosDef) (z) : B (H + H') z z = B H z z + B H' z z := by
      obtain ⟨d, k⟩ := exists_log_le (u := fun z => size σ A Λ (H + H') (0, z)) (.fun_sum fun f m =>
        (ev_isBigO_mul a a' ((a.theta_mul a' p).ge (mem_of_gens (a.add a') m))).norm_left) (fun _ => size_ne (a.add a') _) (by simp [size_ne a, size_ne a'])
      refine le_antisymm (sub_nonpos.1 ?_) (by simpa using pull a a' (M := 1) (u := id) (by simp) (by simp) z)
      revert z
      refine nonpos_of_double (2 • ·) (c := d + c H + c H' + c (H + H')) (fun z => by simp only [two_nsmul, map_add, LinearMap.add_apply]; ring) fun z => ?_
      have := k z; rw [Real.log_mul (size_ne a _) (size_ne a' _)] at this
      linarith [b _ a z, b _ a' z, b _ (a.add a') z]
    intro H H' a a'; ext z
    have n := (a.add a').add a
    have u := k (a.add a') n (by simpa using a.1) z
    rw [add_assoc H H', k a (a'.add n) (by convert (a'.add (a.add a')).1; abel), k a' n (by convert (a.add a).1 using 1; abel)] at u
    simp only [Pi.add_apply]; linarith
  have end' {H} (a : A.Ample Λ H) {M} (m : M ∈ ends A) (z) : T (Mᴴ * H + H * M) z = 2 * B H z (M.map σ *ᵥ z) := by
    obtain ⟨u, e⟩ := exists_map m
    obtain ⟨n, p, l⟩ := exists_nsmul_map Λ Λ u
    have k (k : ℤ) : k * (n * (2 * B H z (M.map σ *ᵥ z) - T (Mᴴ * H + H * M) z)) ≤ n ^ 2 * (T (Mᴴ * H * M) z - B H (M.map σ *ᵥ z) (M.map σ *ᵥ z)) := by
      have e (a) : A.emb (k • a + n • u a) = ((k : ℝ) • 1 + (n : ℝ) • M) *ᵥ A.emb a := by
        simp only [add_mulVec, smul_mulVec, map_add, map_zsmul, map_nsmul, e, one_mulVec]; module
      have l (a) (m : a ∈ Λ) := add_mem (zsmul_mem m k) (l a m)
      have := pull a a e l z
      rw [← congrFun (t _ (a.add_pull a e l)) z, show ((k : ℝ) • 1 + (n : ℝ) • M).map σ = (k : ℝ) • 1 + (n : ℝ) • M.map σ by ext; simp [one_apply, apply_ite σ]] at this
      simp [add_mulVec, smul_mulVec, add_mul, mul_add, t H a, s H a _ z] at this ⊢
      linarith
    by_contra h
    have q := mul_ne_zero (Nat.cast_ne_zero.2 p.ne') (sub_ne_zero.2 (Ne.symm h))
    obtain ⟨j, l⟩ := exists_lt_nsmul (abs_pos.2 q) (n ^ 2 * (T (Mᴴ * H * M) z - B H (M.map σ *ᵥ z) (M.map σ *ᵥ z)))
    obtain q | q := q.lt_or_gt
    · exact (k (-j)).not_gt (by rw [abs_of_neg q] at l; simpa using l)
    · exact (k j).not_gt (by rw [abs_of_pos q] at l; simpa using l)
  have diag {H} (a : A.Ample Λ H) (d : H.IsDiag) (w z : ι → ℂ) : B H z ((w - star w) * z) = 0 := by
    obtain ⟨χ, m, i⟩ := exists_cm A
    induction mem_span_pow (injective_conj σ m i) w using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ u v => rw [star_add, add_sub_add_comm, add_mul, map_add, u, v, add_zero]
    | smul _ _ _ u => simp [← smul_sub, u]
    | mem _ h =>
      obtain ⟨k, rfl⟩ := h
      have := end' a (sub_mem (pow_mem m k) (pow_mem (star_mem_ends m) k)) z
      rw [diagonal_pow, diagonal_pow, diagonal_sub, show _ * H + H * _ = 0 by
        ext i j; obtain rfl | n := eq_or_ne i j
        · simp; ring
        · simp [d n]] at this
      convert (mul_eq_zero_iff_left two_ne_zero).1 (this.symm.trans (by simp)) using 2
      ext; simp [mulVec_diagonal, conj_comm σ m]
  obtain ⟨K, k, e⟩ := exists_hermitian (s H a) fun z => by
    obtain ⟨G, d, p, r⟩ := HasCM.exists_class (A := A)
    obtain ⟨G, g, d⟩ : ∃ G, A.Ample Λ G ∧ G.IsDiag :=
      let ⟨k, q, v⟩ := r.exists_divisible Λ 24 (by decide)
      ⟨k • G, ⟨by rw [← Nat.cast_smul_eq_nsmul ℝ]; exact p.smul (Nat.cast_pos.2 q), v⟩, d.smul k⟩
    obtain ⟨K, k, e⟩ := exists_hermitian (s G g) fun z => by convert diag g d (fun _ => .I / 2) z; ext; simp [map_ofNat]; ring_nf; simp
    obtain ⟨M, o⟩ : G ∣ H := g.1.isUnit.dvd
    have v (z) : B H z z = (herm K z (M.map σ *ᵥ z)).re := by
      have u := end' g (mem_ends (M := M) g.1 g.rational (by simpa [herm, form, o] using a.rational.2)) z
      have v := e (z + M.map σ *ᵥ z)
      rw [show Mᴴ * G = H by rw [← a.1.1.eq, o, conjTranspose_mul, g.1.1.eq], ← o] at u
      simp [t H a, e, s G g _ z, re_herm_comm k _ z] at u v; linarith
    have := v (z + Complex.I • z); have u := v (z - Complex.I • z)
    simp [mulVec_add, mulVec_sub, mulVec_smul, s H a _ z] at this u; linarith
  refine ⟨(2 / π) • K, k.smul (.all _), fun d => .smul _ fun i j n => ?_, c H, fun z => ?_⟩
  · have u := diag a d (Pi.single i .I) (Pi.single i 1 + Pi.single j (.I * conj (K i j)))
    have v (x y) : B H x y = (herm K x y).re := by have := e (x + y); simp [e, s H a y x, re_herm_comm k y x] at this; linarith
    rw [v, show (_ * _ : ι → ℂ) = Pi.single i (2 * .I) by ext l; by_cases e : l = i <;> simp [e, n, two_mul]] at u
    have := Complex.conj_eq_iff_im.1 (k.apply i i)
    simp [herm, mulVec_add, this] at u
    exact Complex.normSq_eq_zero.1 (by rw [Complex.normSq_apply]; linarith)
  · rw [Real.log_mul (size_ne a _) weight_ne, weight, Real.log_exp, real_herm, Complex.re_ofReal_mul, ← e]
    convert abs_le.2 (b H a z) using 2; field_simp; ring

end Galois
end SteinbergForms.Abelian
