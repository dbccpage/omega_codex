import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.Square.Converse
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.LongProducts
namespace FormsAsCovers.Blur.Equation
open Grand GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Filter Topology MeasureTheory Diagonal Skoda
open QuaternionForms hiding red ulim
open Grand.Variety (late Consts)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {S : Square L n} {𝓖 : Setting L n} {K : Type} [OpField K] [Consts K S.F]
  {A : Set (Label n)} {D D' : ℝ × ℝ} {a b : S.R} {θ r : ℝ}

variable (S) in
def Deg (D : ℝ × ℝ) (a : S.R) : Prop := S.theta D * a ∈ S.sec D

theorem theta_poly (D) : S.theta D ∈ S.poly := mul_mem (Pair.fst_mem _) (Pair.snd_mem _)

namespace Deg

theorem of_sec (m : a ∈ S.sec 0) : Deg S 0 a := by simpa [Deg]
theorem isFunction (h : Deg S D a) : IsFunction S a := (isFiltration_sec S).isFunction (θ := 0) h
theorem mono (h : Deg S D a) (l : D ≤ D') : Deg S D' a := (isFiltration_sec S).has_mono (θ := 0) h le_rfl l
protected theorem mul (h : Deg S D a) (k : Deg S D' b) : Deg S (D + D') (a * b) := (isFiltration_sec S).has_mul (θ := 0) (θ' := 0) h k
theorem mul_left (h : Deg S D a) (k : Deg S 0 b) : Deg S D (b * a) := by simpa using k.mul h
theorem mul_right (h : Deg S D a) (k : Deg S 0 b) : Deg S D (a * b) := by simpa using h.mul k
protected theorem add (h : Deg S D a) (k : Deg S D b) : Deg S D (a + b) := by rw [Deg, mul_add]; exact add_mem h k
theorem poly (h : Deg S D a) : a ∈ S.poly := by simpa using mul_mem (theta_poly (-D)) (S.poly_mem h)

theorem ae_int (h : Deg S 0 a) (P : Places S 𝓖) : ∀ᵐ x ∂P.μ, 0 ≤ v (P.val x a) := by
  obtain ⟨C, -, k⟩ := P.moderate
  simpa [Prod.mk_zero_zero] using (k 0 le_rfl _ h).1

end Deg

variable (S A) in
theorem isFiltration_eqns {c : ℝ} (p : 0 ≤ c) : IsFiltration S fun θ => S.eqns A (θ * c) where
  le _ _ _ := And.left
  zero _ _ m := ⟨m, by simpa using Pair.Nearly.of_poly (S.poly_mem m)⟩
  anti _ l _ m := ⟨m.1, m.2.mono (by gcongr) le_rfl⟩
  mul a b := ⟨S.mul_mem a.1 b.1, by simpa [add_mul] using a.2.mul b.2⟩
  root z m := ⟨S.root_mem z m.1, (Square.nearly_root m.2 z).mono (by apply le_of_eq; ring) le_rfl⟩

variable (S) in
def HasFlows : Prop := ∀ k : ℕ, k ≠ 0 → ∃ φ, S.Lifts φ (Sht.flow _ n (Real.log k)) (Sht.flow _ n (Real.log k)) ∧
  ∀ D, ∀ f ∈ S.sec D, UltraPower.map late φ f ∈ S.sec ((k : ℝ) • D) ∧ UltraPower.map late (S.root k) (UltraPower.map late φ f) = f

variable (S A θ r D b) in
structure IsEqn : Prop where
  deg : Deg S D b
  unit : IsUnit b
  near : S.Nearly A θ (1 - r) b

variable (A θ r D) in
def Under (P : Places S 𝓖) (w : P.Index → Set ℝ) : Prop := ∀ b, IsEqn S A D b θ r → ∀ᵐ x ∂P.μ, ∀ η ∈ w x, η ≤ QuaternionForms.mean (P.val x b)

variable (h : Facts S 𝓖 K) {P : Places S 𝓖} (pr : 0 < r)
include h pr

theorem IsEqn.ae_le_mean (flows : HasFlows S) {w : P.Index → ℝ} (mw : Measurable w) (pθ : 0 < θ) (low : P.Below w (S.eqns A) ((θ * r)⁻¹ • D)) (e : IsEqn S A D b θ r) :
    ∀ᵐ x ∂P.μ, θ * r * w x ≤ QuaternionForms.mean (P.val x b) := by
  obtain ⟨deg, u, near⟩ := e
  have pos := mul_pos pθ pr
  have key := h.converse _ (isFiltration_eqns S A pos.le) (fun k z θ D f m => by
    obtain ⟨φ, l, e⟩ := flows k z
    exact ⟨_, ⟨(e D f m.1).1, by simpa only [Real.exp_log (show (0 : ℝ) < k by positivity), mul_assoc] using m.2.flow l⟩, (e D f m.1).2⟩)
    D _ deg ((isUnit_theta D).mul u) default (by
      filter_upwards [Square.long_mem deg default 1, Square.nearly_long (near.mul_left (theta_poly D)) (S.poly_mem deg) pθ.le (by linarith) default 1] with κ a b
      exact ⟨by simpa using a, by simpa using b⟩)
    P _ (mw.const_mul (θ * r)) fun s p f m => by
      have k := low (s * (θ * r)) (by positivity) f
      rw [smul_smul, mul_inv_cancel_right₀ pos.ne'] at k; simpa only [mul_assoc] using k m
  simpa using key

variable {w : P.Index → Set ℝ} (pD : 0 ≤ D) (half : 2 * r ≤ 1) (low : Under A D θ r P w)
include pD half low

theorem ae_rks_lt (deg : Deg S D b) (near : S.Nearly A θ r b) : ∀ᵐ x ∂P.μ, ∀ τ ∈ w x, ∀ η ∈ Set.Ico 0 τ, rks η (P.val x b) < 2 * r := by
  obtain ⟨e, de, df, idem, rank⟩ : ∃ e, Deg S 0 e ∧ Deg S 0 (1 - e) ∧ e * e = e ∧ ‖e‖ = 2 * r := by
    let _ := h.field
    obtain ⟨e, i, k⟩ := exists_idempotent (R := Const S.R) (by positivity) half
    exact ⟨e, .of_sec (h.const_sec e.2), .of_sec (sub_mem S.one_mem (h.const_sec e.2)), congrArg (Const.incl S.R) i, k⟩
  obtain ⟨γ, m, gen⟩ := P.generic de.isFunction deg.isFunction
  replace m := Deg.of_sec m
  have d₁ := deg.mul_left (de.mul_right m)
  obtain ⟨γ', m', gen'⟩ := P.generic d₁.isFunction de.isFunction
  replace m' := Deg.of_sec m'
  have d₂ := (d₁.mul_right m').mul_right de
  have d₃ := d₂.add (df.mono pD)
  have key : ∀ᵐ x ∂P.μ, ∀ η, rks η (P.val x (e * γ * b * γ' * e + (1 - e))) = 1 → ∀ τ ∈ w x, τ ≤ η := by
    by_cases u : IsUnit (e * γ * b * γ' * e + (1 - e))
    swap; exact (P.rank_le d₃.isFunction).mono fun x l η k => (u (isUnit_iff_rank.2 ((Laurent.rank_le_one _).antisymm (k.ge.trans ((rks_le_rank ..).trans l))))).elim
    obtain ⟨C, -, mod⟩ := P.moderate
    filter_upwards [low _ ⟨d₃, u, ((((near.mul_left (de.mul m).poly).mul_right m'.poly).mul_right de.poly).add
      (.of_norm (rank_one_sub idem).le)).mono le_rfl (by linarith)⟩,
      (mod ‖D‖ (norm_nonneg _) _ (d₃.mono (D' := (‖D‖, ‖D‖)) ⟨(le_abs_self _).trans (norm_fst_le D), (le_abs_self _).trans (norm_snd_le D)⟩)).1] with x l pole η k
    rw [theta_mul, neg_add_cancel, theta_zero, one_mul] at pole
    exact fun τ m => (l τ m).trans (within_iff_rks.2 ⟨pole, k⟩).mean_mem.2
  have mul {D D' a b} (x : Deg S D a) (y : Deg S D' b) := P.mul x.isFunction y.isFunction
  filter_upwards [key, gen, gen', mul de m, mul (de.mul m) deg, mul d₁ m', mul (d₁.mul m') de, mul de de, P.add d₂.isFunction df.isFunction, P.add df.isFunction de.isFunction,
    de.ae_int P, P.rank_le de.isFunction] with x key ⟨g, eg, gen⟩ ⟨g', eg', gen'⟩ e₁ e₂ e₃ e₄ e₅ e₆ e₇ int le τ mem η m
  by_contra! big
  refine m.2.not_ge (key η ?_ τ mem)
  rw [idem, eq_comm] at e₅
  rw [sub_add_cancel, P.one, ← sub_eq_iff_eq_add] at e₇
  have i : (1 - P.val x e) * (1 - P.val x e) = 1 - P.val x e := IsIdempotentElem.one_sub e₅
  rw [e₆, ← e₇, rks_add_of_blocks int int (by simp only [e₄, e₃, e₂, e₁, ← mul_assoc, e₅]) (by simp [mul_sub, e₅]) (by rw [e₄, mul_assoc _ (P.val x e), e₅]) (by simp [sub_mul, e₅]),
    e₄, e₃, eg', gen'.rks_mul_idem e₅ int, e₂, e₁, eg, gen.rks_idem_mul e₅ int, rks_of_regular (b := 1) (a := 1 - P.val x e) (by simp) (by simpa using i) m.1, rank_one_sub e₅]
  simp [(le.trans rank.le).trans big]

theorem ae_column {ι : Type} [Fintype ι] {M : ι → S.R} (deg : ∀ i, Deg S D (M i)) (near : ∀ c : ι → S.R, (∀ i, c i ∈ S.poly) → S.Nearly A θ r (∑ i, c i * M i)) :
    ∀ᵐ x ∂P.μ, ∀ τ ∈ w x, ∀ η ∈ Set.Ico 0 τ, ∀ c : ι → P.Field x, (∀ i, 0 ≤ v (c i)) → rks η (∑ i, c i * P.val x (M i)) ≤ 2 * r := by
  classical
  have all (s : Finset ι) : ∃ c : ι → S.R, (∀ i, c i ∈ S.poly) ∧ Deg S D (∑ i, c i * M i) ∧ ∀ᵐ x ∂P.μ, ∀ i ∈ s, ∃ y, 0 ≤ v y ∧ P.val x (M i) = y * P.val x (∑ i, c i * M i) := by
    induction s using Finset.induction with
    | empty => exact ⟨0, by simp, by simp [Deg], by simp⟩
    | insert j s _ ih =>
      obtain ⟨c, poly, d, ih⟩ := ih
      obtain ⟨γ, m, gen⟩ := P.generic d.isFunction (deg j).isFunction
      replace m := Deg.of_sec m
      refine ⟨fun i => c i + if i = j then γ else 0, fun i => add_mem (poly i) (by split <;> simp [m.poly]), ?_⟩
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      refine ⟨d.add ((deg j).mul_left m), ?_⟩
      filter_upwards [ih, gen, P.add d.isFunction (m.mul (deg j)).isFunction, P.mul m.isFunction (deg j).isFunction] with x ih ⟨g, eg, gen⟩ e₁ e₂
      obtain ⟨y, z, iy, iz, ey, ez⟩ := gen.column_int
      rw [e₁, e₂, eg, Finset.forall_mem_insert]
      exact ⟨⟨z, iz, ez⟩, fun i m => have ⟨u, iu, e⟩ := ih i m; ⟨u * y, v_mul_nonneg iu iy, by rwa [mul_assoc, ← ey]⟩⟩
  obtain ⟨c, poly, d, column⟩ := all .univ
  filter_upwards [column, ae_rks_lt h pr pD half low d (near c poly)] with x column l τ mem η m u int
  choose y iy e using fun i => column i (Finset.mem_univ i)
  simp only [e, ← mul_assoc, ← Finset.sum_mul]
  exact (rks_int_mul_le (le_v_sum fun i _ => v_mul_nonneg (int i) (iy i)) ..).trans (l τ mem η m).le

end FormsAsCovers.Blur.Equation
