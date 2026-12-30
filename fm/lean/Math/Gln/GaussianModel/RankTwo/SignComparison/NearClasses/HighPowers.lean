import Gln.GaussianModel.RankTwo.Points.Values.Products
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.LawOfLargeNumbers
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Reduction

noncomputable section
namespace RankTwoForms.Same.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Points Points.Stable ValuedField MeasureTheory Real

variable {Ω K : Lin} [Tensor Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {n n' : ℕ} {θ m v m' v' : ℝ}

theorem concentrated_product {X : K.Mod ι} {Y : K.Mod κ} {A B} (e : ι × κ ≃ μ) (x : span X = ⊤) (y : span Y = ⊤) (h : Apart (X.prod (sub A)) (Y.prod (sub B)))
    (c : Concentrated (ball 0 ⊔ sub A) (X ⊔ sub A) m v) (d : Concentrated (ball 0 ⊔ sub B) (Y ⊔ sub B) m' v') :
    letI C := (A.tens ⊤ ⊔ tens ⊤ B).reindex e
    Concentrated (ball 0 ⊔ sub C) ((X ⊡ Y).reindex e ⊔ sub C) (m + m') (v + v') := by
  have k {X : K.Mod ι} {Y : K.Mod κ} (x : span X = ⊤) (y : span Y = ⊤) (h : Apart (X.prod (sub A)) (Y.prod (sub B))) :
      (X ⊡ Y).reindex e ⊔ sub ((A.tens ⊤ ⊔ tens ⊤ B).reindex e) = ((X ⊔ sub A) ⊡ (Y ⊔ sub B)).reindex e := by
    rw [sup_product, product_sup, Lax.map_reindex, ← reindex_sup]; simp [x, y, sup_assoc, sup_comm, sup_left_comm]
  have b := k (X := ball 0) (Y := ball 0) (by simp) (by simp) (by sites)
  rw [show ((ball 0 : K.Mod ι) ⊡ (ball 0 : K.Mod κ)).reindex e = ball 0 by simp] at b
  have w : (ball 0 ⊔ sub A) ⊡ (ball 0 ⊔ sub B) ≋ (X ⊔ sub A) ⊡ (Y ⊔ sub B) := ⟨c.comm.1.product d.comm.1, c.comm.2.product d.comm.2⟩
  have law := expLaw_product c.comm.2 d.comm.2
  rw [k x y h, b]
  refine ⟨⟨w.1.imp fun _ h => by simpa, w.2.imp fun _ h => by simpa⟩, fun l => ?_⟩
  rw [expLaw_reindex, law, integral_conv (law ▸ integrable_expLaw _ _ (by fun_prop) w.2 w.1)]
  simp only [add_sub_add_comm, mul_add, add_mul, add_div, exp_add, integral_const_mul, integral_mul_const]
  gcongr
  exacts [c.mgf l, d.mgf l]

structure Word (n : ℕ) where
  α : Type
  [fintype : Fintype α]
  [nonempty : Nonempty α]
  u : α → Fin n → Member

attribute [instance] Word.fintype Word.nonempty

namespace Word
variable (w : Word n) (p : w.α → Equiv.Perm Site)

def ker (x : Pt K S) : K.Sub (Σ _ : w.α, Unit) := .sigma fun a => perm (p a) (x.ker (w.u a))

def rank : ℝ := Fintype.card w.α * (1 / 2) ^ n

theorem rank_pos : 0 < w.rank := by unfold rank; positivity

def share (X : (K.Red θ).Sub (Σ _ : w.α, Unit)) (x : Pt K S) : ℝ := exc X (redMod θ (w.ker p x)) / w.rank

omit [ValuedField K] in
theorem rk_ker (x : Pt K S) : rk (w.ker p x) = Fintype.card w.α - w.rank := by simp [ker, rank, rk_sigma, Pt.rk_ker, mul_sub]

@[simp] theorem share_top (x : Pt K S) : w.share (θ := θ) p ⊤ x = 1 := by simp [share, excess_of_ge₂, rk_ker, w.rank_pos.ne']

theorem share_mem (X : (K.Red θ).Sub _) (x : Pt K S) : w.share p X x ∈ Set.Icc 0 1 :=
  ⟨div_nonneg (exc_nonneg ..) w.rank_pos.le, (div_le_div_of_nonneg_right (excess_mono₃ le_top le_rfl) w.rank_pos.le).trans (w.share_top p x).le⟩

@[fun_prop] theorem bdd_share (X : (K.Red θ).Sub _) : Bdd (w.share (S := S) p X) := .of_mem (w.share_mem p X)

abbrev mul (w' : Word n') : Word (n + n') := ⟨w.α × w'.α, fun a => Fin.append (w.u a.1) (w'.u a.2)⟩

def pow : ∀ k, Word (n * k)
  | 0 => ⟨Unit, fun _ => Fin.elim0⟩
  | k + 1 => (pow k).mul w

theorem pow_mem : ∀ k a b, ∃ c : _ × _, w.u c.1 c.2 = (w.pow k).u a b
  | k + 1, a, b => Fin.addCases (motive := fun b => ∃ c : _ × _, w.u c.1 c.2 = ((w.pow k).mul w).u a b) (by simpa using pow_mem k a.1)
    (fun b => ⟨(a.2, b), by simp⟩) b

instance (u : Fin n → Member) : HasLim fun x : Pt K S => x.ker u := by unfold Pt.ker prodKer; infer_instance

theorem exists_mul (w' : Word n') (p') {X Y : K.Mod _} (x : span X = ⊤ ∧ X ≤ ball 0) (y : span Y = ⊤ ∧ Y ≤ ball 0) : ∃ q Z, (span Z = ⊤ ∧ Z ≤ ball 0) ∧
    ∀ (z : Pt K S) {m v m' v'}, Concentrated (ball 0 ⊔ sub (w.ker p z)) (X ⊔ sub (w.ker p z)) m v →
      Concentrated (ball 0 ⊔ sub (w'.ker p' z)) (Y ⊔ sub (w'.ker p' z)) m' v' →
        Concentrated (ball 0 ⊔ sub ((w.mul w').ker q z)) (Z ⊔ sub ((w.mul w').ker q z)) (m + m') (v + v') := by
  have sites {n} (w : Word n) (p : w.α → Equiv.Perm Site) (X : K.Mod (Σ _ : w.α, Unit)) :
      ∃ T : Set Site, T.Countable ∧ Lies T X ∧ ∀ a (z : Pt K S), On T (perm (p a) (z.ker (w.u a))) := by
    choose T c o using fun a => HasLim.exists_on fun z : Pt K S => perm (p a) (z.ker (w.u a))
    obtain ⟨U, u, l⟩ := exists_lies X
    exact ⟨_, u.union (Set.countable_iUnion c), Lies.mono l (by simp), fun a z => On.inr (On.mono (o a z) (Set.subset_iUnion ..))⟩
  obtain ⟨⟨T, c, oX, o⟩, T', c', oY, o'⟩ := And.intro (sites w p X) (sites w' p' Y)
  obtain ⟨g, d⟩ := Site.exists_disjoint c' c
  replace o' a z := On.compl (On.image (o' a z) g) d
  replace oY : Lies Tᶜ (ValuedField.move g Y) := Lies.mono (Lies.image oY g) d.subset_compl_left
  choose q _ e using fun a : w.α × w'.α => sample_eq_iff.1 <| show (sampledSystem₂ ⊤ fun z : Pt K S => z.ker ((w.mul w').u a)) =
      sampledSystem₂ (⊤ ⊓ ⊤) fun z => perm (p a.1) (z.ker (w.u a.1)) ⊔ perm g (perm (p' a.2) (z.ker (w'.u a.2))) by
    have (g) (A : Pt K S → K.Sub Unit) [HasLim A] : (sampledSystem₂ ⊤ fun z => perm g (A z)) = sampledSystem₂ ⊤ A := by simpa using sampled_perm g ⊤ A
    rw [← sampledSystem_mul (Class.top _) (o _) (Class.top _) (o' _), this, this, this]
    simp [Pt.ker, sample_values_lemma2 S _ Pt.on_value, Fin.prod_univ_add]
  let i : (Σ _ : w.α, Unit) × (Σ _ : w'.α, Unit) ≃ Σ _ : w.α × w'.α, Unit := { toFun a := ⟨(a.1.1, a.2.1), ()⟩, invFun a := (⟨a.1.1, ()⟩, ⟨a.1.2, ()⟩) }
  refine ⟨q, (X ⊡ ValuedField.move g Y).reindex i, ⟨by simp [x, y], ?_⟩, fun z _ _ _ _ h k => ?_⟩
  · rw [← ball_reindex i]; gcongr
    exact (product_mono x.2 (Z' := ball 0) (by simpa using y.2)).trans (by simp)
  have a : On T (w.ker p z) := Class.sigma _ (o · z)
  have b : On Tᶜ (perm g (w'.ker p' z)) := by rw [ker, Lax.map_sigma]; exact Class.sigma _ (o' · z)
  convert concentrated_product (Y := ValuedField.move g Y) (B := perm g (w'.ker p' z)) i x.1 (by simp [y]) (by sites) h (by simpa using k.move g) <;>
  · simp only [top_inf_eq] at e
    simp only [ker, e, sigma_sup, reindex_sup, Lax.map_sigma]
    congr 1 <;> ext <;> simp [i, Sigma.forall, Unique.forall_iff] <;> tauto

theorem exists_pow {X : K.Mod _} (l : X ≤ ball 0) (b : ball θ ≤ X) (k : ℕ) : ∃ q Z, (span Z = ⊤ ∧ Z ≤ ball 0) ∧ ∀ z : Pt K S,
    Concentrated (ball 0 ⊔ sub ((w.pow k).ker q z)) (Z ⊔ sub ((w.pow k).ker q z)) (k * expMean (ball 0 ⊔ sub (w.ker p z)) (X ⊔ sub (w.ker p z))) (k * (θ ^ 2 / 4)) := by
  induction k with
  | zero => exact ⟨1, ball 0, by simp, fun z => by
    simpa [expMean] using concentrated_of_le (a := 0) (b := 0) (Y := ball 0 ⊔ sub ((w.pow 0).ker 1 z)) (M := ball 0 ⊔ sub ((w.pow 0).ker 1 z)) (by simp) (by simp)⟩
  | succ k h =>
    obtain ⟨q, Z, z, h⟩ := h
    obtain ⟨q, Z, z, c⟩ := (w.pow k).exists_mul (S := S) q w p z ⟨top_unique (by grw [← b, span_ball]), l⟩
    refine ⟨q, Z, z, fun z => ?_⟩
    simpa only [Nat.cast_succ, add_one_mul, sub_zero] using!
      c z (h z) (concentrated_of_le (a := 0) (b := θ) (by grw [l]; simp) (by grw [← b]; simp))

theorem exists_share (X : (K.Red θ).Sub _) (o : 0 < θ) {k : ℕ} (pos : 0 < k) {t : ℝ} (t0 : 0 < t) : ∃ (q : _) (Z : (K.Red (k * θ * t)).Sub _), ∀ z : Pt K S,
    |t * (w.pow k).share q Z z - (t - (1 - w.share p X z))⁺| ≤ (√k)⁻¹ ∧
      ∀ a ≥ 0, t + a ≤ 1 - w.share p X z → t * (w.pow k).share q Z z ≤ exp (-(2 * a ^ 2) * k) := by
  have l := raiseMod_le_ball X; have b := ball_le_raiseMod X
  obtain ⟨q, Z, ⟨-, le⟩, h⟩ := w.exists_pow (S := S) p l b k
  refine ⟨q, fibMod _ Z, fun z => ?_⟩
  have rank {n} (w : Word n) (p) : frk (ball 0 ⊔ sub (w.ker p z)) = w.rank := by rw [← lat_top, lat_sup_sub]; simp [excess_of_ge₂, rk_ker]
  have len' {n} (w : Word n) (p) {θ} (o : 0 < θ) {Z} (l : Z ≤ ball 0) :
      len (Z ⊔ sub (w.ker p z)) (twist θ (ball 0 ⊔ sub (w.ker p z))) = w.share p (fibMod θ Z) z * θ * w.rank := by
    have := w.rank_pos
    rw [share, ← fibMod_sub, excess_fibMod, inf_of_le_left l, len_sup_of_le (by simp)]; simp [sup_comm]; field
  have r0 := w.rank_pos; have r1 := (w.pow k).rank_pos
  have mean : expMean (ball 0 ⊔ sub (w.ker p z)) (raiseMod X ⊔ sub (w.ker p z)) = θ * (1 - w.share p X z) := by
    have := len_add (show twist θ (ball 0 ⊔ sub (w.ker p z)) ≤ raiseMod X ⊔ sub (w.ker p z) by grw [← b]; simp) (sup_le_sup_right l (sub (w.ker p z))) (by within)
    rw [len' w p o l, len_twist_eq_fibreRank _ o.le, rank, fibMod_raiseMod] at this
    rw [expMean, ValuedField.vol, len_of_le (sup_le_sup_right l _), rank, div_eq_iff r0.ne']; linarith
  replace h := mean ▸ h z
  replace len' := len' (w.pow k) q (θ := k * θ * t) (by positivity) le
  replace rank := rank (w.pow k) q
  generalize ball 0 ⊔ sub ((w.pow k).ker q z) = M, Z ⊔ sub ((w.pow k).ker q z) = Y, 1 - w.share p X z = d, (w.pow k).share q _ z = s at *
  have c := h.comm
  have root : √(k * (θ ^ 2 / 4)) ≤ k * θ * (√k)⁻¹ := (sqrt_le_left (by positivity)).2 (by simp [mul_pow]; field_simp; norm_num)
  have unit : 0 < k * θ * (w.pow k).rank := by positivity
  refine ⟨le_of_mul_le_mul_left ?_ unit, fun a a0 far => le_of_mul_le_mul_left ?_ unit⟩
  · have e : len (twist (k * (θ * d)) M) (twist (k * θ * t) M) = k * θ * (w.pow k).rank * (t - d)⁺ := by
      obtain l | l := le_total t d
      · rw [len_of_le (by rw [← mul_assoc]; gcongr)]; simp [l]
      have := len_twist_eq_fibreRank (twist (k * (θ * d)) M) (mul_nonneg (mul_nonneg k.cast_nonneg o.le) (sub_nonneg.2 l))
      simp [l, rank] at this ⊢; convert this using 1 <;> ring_nf
    have x := len_triangle Y (twist (k * (θ * d)) M) (twist (k * θ * t) M)
    have y := len_triangle (twist (k * (θ * d)) M) Y (twist (k * θ * t) M)
    grw [h.len_twist_le, rank, root] at x; grw [h.twist_len_le, rank, root] at y
    rcases abs_cases (t * s - (t - d)⁺) with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a] <;> linarith
  have x := (len_mono_right Y (show twist (k * (θ * d) - k * θ * a) M ≤ twist (k * θ * t) M by gcongr; grw [← far]; linarith)).trans
    (h.len_twist_sub_le (by positivity))
  grw [rank, root, inv_le_one_of_one_le₀ (one_le_sqrt.2 (mod_cast pos)), show -(k * θ * a) ^ 2 / (2 * (k * (θ ^ 2 / 4))) = -(2 * a ^ 2) * k by field] at x
  linarith

end Word
end RankTwoForms.Same.Near
