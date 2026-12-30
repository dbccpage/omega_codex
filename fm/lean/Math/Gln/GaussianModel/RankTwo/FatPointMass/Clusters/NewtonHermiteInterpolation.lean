import Gln.GaussianModel.RankTwo.FatPointMass.Clusters.BubbleCoordinate

noncomputable section
namespace RankTwoForms.Mass.Discs
open GaussianFoundations GaussianFoundations.Motives Maass Planes Points Rows Filter Polynomial Finset Lin.Sub
variable {τ : Scale} {Q : Width τ} {α β κ : Type} [Finite κ] {t ε v r : ℝ} {s : Finset α} {c : α → Qbar}

section
variable {R : (τ → Qbar) → Prop} [PolyClosed R] {p : ℕ} {k n : τ → ℕ} {m f g : τ → Qbar[X]} {z z' : Qbar}

variable (R p) in
def Contains (n : τ → ℕ) (m f : τ → Qbar[X]) : Prop := ∃ u v, IsPoly R u ∧ IsPoly R v ∧ ∀ i, u i * m i + v i * f i = C ((p : Qbar) ^ n i)

namespace Contains

theorem mono (s : Short n) (l : k ≤ n) : Contains R p k m f → Contains R p n m f
  | ⟨_, _, a, b, e⟩ =>
    have c := Planes.IsPoly.const (Powers.nat (R := R) p (s.mono (.of_forall fun i => Nat.sub_le _ (k i))))
    ⟨_, _, c.mul a, c.mul b, fun i => by rw [← pow_sub_mul_pow _ (l i), C_mul, ← e]; ring⟩

theorem mul (h : IsPoly R f) (s : Short n) : Contains R p k m f → Contains R p n m g → Contains R p (fun i => k i + n i) m fun i => f i * g i
  | ⟨_, v, a, b, e⟩, ⟨_, _, a', b', e'⟩ => ⟨_, _, ((Planes.IsPoly.const (Powers.nat p s)).mul a).add ((b.mul h).mul a'), b.mul b', fun i => by
    rw [pow_add, C_mul]; linear_combination C ((p : Qbar) ^ n i) * e i + v i * f i * e' i⟩

variable [Q.Linear]

theorem root (h : Powers R z) (h' : Powers R z') {e : ℕ} : (∃ u, Powers R u ∧ u * (z' - z) = p ^ e) →
    Contains R p (fun i => 2 * e * Q.len ε i) (Q.root z ε) (Q.root z' ε) := by
  rintro ⟨u, o, q⟩
  have s := Q.short_len ε
  obtain ⟨a, b, x, y, k⟩ := exists_add_pow (mul_mem o.mem (sub_mem X_mem_powerRing h.mem)) (mul_mem o.neg.mem (sub_mem X_mem_powerRing h'.mem)) s s
  refine ⟨_, _, x.mul (.pow o.mem s), y.mul (.pow o.neg.mem s), fun i => ?_⟩
  convert k i using 1
  · simp only [Width.root, mul_pow, mul_assoc]
  · dsimp only; rw [mul_comm 2, mul_assoc, pow_mul, ← q, two_mul, C_pow]; congr 1; simp; ring

theorem equation (h : Powers R z) (h' : ∀ j ∈ s, Powers R (c j)) {e : α → ℕ} (k : ∀ j ∈ s, ∃ u, Powers R u ∧ u * (c j - z) = p ^ e j) :
    Contains R p (fun i => 2 * (∑ j ∈ s, e j) * Q.len ε i) (Q.root z ε) (Q.equation s c fun _ => ε) := by
  unfold Width.equation
  induction s using cons_induction with
  | empty => exact ⟨_, _, .zero, .one, by simp⟩
  | cons j s _ ih =>
    rw [forall_mem_cons] at h' k
    simpa only [sum_cons, prod_cons, mul_add, add_mul] using (root h h'.1 k.1).mul (.root h'.1) ((Q.short_len ε).mul _) (ih h'.2 k.2)

theorem mem (h : Contains R p n (Q.root z ε) f) (s : Short n) (o : Powers R z) (e : 0 ≤ ε) (q : IsMonic R Q f t) (l : ε + t ≤ Nat.card κ)
    {L : Lin} [Ranked L] {𝒜 : Acts Q R L} {Y : L.Sub Unit} (y : 𝒜.Stable Y) {x} (m : x ∈ 𝒜.polys κ ε) (k : 𝒜.jet κ z ε (𝒜.mul κ f x) ∈ Y.pow κ) :
    x ∈ ((𝒜.act fun i => (p : Qbar) ^ n i • 1).preimage Y).pow κ := by
  obtain ⟨u, w, -, b, h⟩ := h
  have r := IsMonic.root (Q := Q) o e
  have a := r.rem.comp (.mul b)
  have k := 𝒜.oper_mem (κ' := κ) a y ((𝒜.jet_mem_iff o e y).1 k)
  rw [𝒜.oper_rem a r, 𝒜.oper_mul (a.comp r.rem) q.poly q.degLe m e l, 𝒜.oper_ext (S := fun i g => C ((p : Qbar) ^ n i) * (g %ₘ Q.root z ε i))] at k
  · rw [← 𝒜.rem_of_mem r m]
    simpa only [Lin.Sub.mem_pow, 𝒜.oper_C_mul (Powers.nat p s) r.rem, Lin.Map.mem_preimage] using! k
  · intro i g
    rw [← smul_eq_C_mul, ← smul_modByMonic, smul_eq_C_mul]
    exact modByMonic_eq_of_dvd_sub (r.1 i) ⟨-(u i * g + w i * (f i * g /ₘ Q.root z ε i)), by rw [modByMonic_eq_sub_mul_div]; linear_combination g * h i⟩

end Contains

variable (R p) in
structure Apart (s : Finset α) (c : α → Qbar) (E : ℕ) : Prop where
  powers : ∀ j ∈ s, Powers R (c j)
  sub : ∀ j ∈ s, ∃ e : α → ℕ, ∑ k ∈ s, e k ≤ E ∧ ∀ k ∈ s, k ≠ j → ∃ u, Powers R u ∧ u * (c k - c j) = p ^ e k

end

variable {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (D : Depth W) (Φ : Frame W Q) [Q.Linear] {E : ℕ} {J Y : D.lin.Sub Unit}

theorem excess_polys_inf_pow_eq_mul (j : On Φ.sitesᶜ J) (y : On Φ.sitesᶜ Y) (e : 0 ≤ ε) (l : ε ≤ Nat.card κ) : exc ((D.acts Φ).polys κ ε ⊓ J.pow κ) (Y.pow κ) = ε * exc J Y := by
  have : J.pow κ ⊓ Y.pow κ = (J ⊓ Y).pow κ := by ext; simp [forall_and]
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_assoc, this, D.rk_polys_inf Φ j e l, D.rk_polys_inf Φ (Class.inf _ j y) e l, mul_sub]

theorem Apart.newton_mul_sum_le_excess_polys (h : Apart (IntegralAtPrime W D.p) D.p s c E) {A : α → D.lin.Sub Unit} (o : On Φ.sitesᶜ J) (a : ∀ j, On Φ.sitesᶜ (A j)) (e : 0 ≤ ε)
    (l : #s * ε ≤ v) (l' : v ≤ Nat.card κ) :
    ε * ∑ j ∈ s, exc ((D.scalar Φ (2 * E * ε)).image J) (A j) ≤ exc ((D.acts Φ).polys κ v ⊓ J.pow κ) (zeros κ (D.acts Φ) ε s c A) := by
  classical
  have p j k (m : k ∈ s.erase j) := h.1 k (mem_of_mem_erase m)
  have q j := IsMonic.equation (Q := Q) (p j) fun _ _ => e
  have b j (m : j ∈ s) : ε + ∑ _k ∈ s.erase j, ε ≤ v := by rw [add_sum_erase s (fun _ => ε) m]; simpa
  refine le_trans ?_ (sum_exc_le_exc_inf (Y := fun j => ((D.acts Φ).mul κ (Q.equation (s.erase j) c fun _ => ε)).image ((D.acts Φ).polys κ ε ⊓ J.pow κ)) fun j m y i => ?_)
  · rw [mul_sum]; refine sum_le_sum fun j m => ?_
    obtain ⟨n, le, k⟩ := h.2 j m
    have k := (Contains.equation (Q := Q) (ε := ε) (h.1 j m) (p j) fun i m => k i (mem_of_mem_erase m) (ne_of_mem_erase m)).mono (Q.short_len (2 * E * ε))
      fun i => Nat.le_floor (by
        rw [Nat.cast_mul, Nat.cast_mul, mul_assoc _ ε, Nat.cast_two]; gcongr
        exacts [(sum_le_sum_of_subset (erase_subset ..)).trans le, Nat.floor_le (by positivity)])
    rw [excess_image₄, excess_image₄, ← excess_polys_inf_pow_eq_mul (κ := κ) (Y := (D.scalar Φ _).preimage _) D Φ o (Class.relPreimage _ (D.on_scalar ..) (a j)) e
      ((le_add_of_nonneg_right (q j).nonneg).trans ((b j m).trans l')), excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
    exact sub_le_sub_left (rk_mono fun x n => ⟨n.1, k.mem (Q.short_len _) (h.1 j m) e (q j) ((b j m).trans l') (D.stable Φ (a j)) n.1.1
      (Lin.Map.mem_preimage.1 (Lin.Map.mem_preimage.1 n.2))⟩) _
  · obtain ⟨x, n, rfl⟩ := Lin.Map.mem_image.1 i
    refine ⟨_, ⟨(D.acts Φ).polys_mono (b j m) ((D.acts Φ).mul_mem_polys (q j).poly (q j).degLe n.1 e), (D.acts Φ).mul_mem (q j).poly (D.stable Φ o) n.2⟩,
      by rw [sub_self]; exact zero_mem _, fun k i d => ?_⟩
    rw [Lin.Map.mem_preimage, (D.acts Φ).jet_mul_equation (ε := fun _ => ε) (p j) (fun _ _ => e) (mem_erase.2 ⟨d, i⟩) n.1 e ((b j m).trans l')]
    exact zero_mem _

theorem Apart.compare (h : Apart (IntegralAtPrime W D.p) D.p s c E) {s' : Finset β} {c'} (h' : Apart (IntegralAtPrime W D.p) D.p s' c' 0) {A : α → L.Sub Unit} {A' : β → D.lin.Sub Unit}
    (σ : Q.scale = 1) (o : On Φ.sitesᶜ J) (a : ∀ j, On Φ.sitesᶜ (A j)) (a' : ∀ j, On Φ.sitesᶜ (A' j)) (k : ∀ j, rk (A j) = 1 - r) (e : 0 ≤ ε)
    (l : #s * ε = v) (l' : #s' * ε = v) (b : v ≤ Nat.card κ) (ht : 0 ≤ t) (le : J ≤ D.ball t) (d : 2 * E * ε + t ≤ D.Θ) :
    ε * ∑ j ∈ s', exc J (A' j) + v * r * (1 - (2 * E * ε + t) / D.Θ) ≤ ε * ∑ j ∈ s, exc J (D.red (A j)) +
      exc ((D.acts Φ).polys κ v ⊓ (D.ball t).pow κ) (zeros κ (D.acts Φ) ε s c (fun j => D.red (A j)) ⊓ zeros κ (D.acts Φ) ε s' c' A') := by
  have x := h.newton_mul_sum_le_excess_polys D Φ (D.on_ball (t := t) _) (fun j => on_redAt (a j)) e l.le b
  have y := h'.newton_mul_sum_le_excess_polys D Φ o a' e l'.le b
  have q j : exc ((D.scalar Φ (2 * E * ε)).image (D.ball t)) (D.red (A j)) = r * (1 - (2 * E * ε + t) / D.Θ) := by
    rw [image_ball D Φ σ (by positivity) ht, ← D.rk_ball (by positivity) d, excess_eq_rank_sub_rank_inf₂, Depth.ball, rk_twistAt_inf_redAt, k]; ring
  simp only [q] at x
  rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm ε, l] at x
  rw [show D.scalar Φ (2 * (0 : ℕ) * ε) = 1 by simp [Depth.scalar, Acts.act_one]] at y
  simp only [Lin.Map.image_one] at y
  set Z := zeros κ (D.acts Φ) ε s c fun j => D.red (A j)
  set Z' := zeros κ (D.acts Φ) ε s' c' A'
  set P := (D.acts Φ).polys κ v
  have z : exc (P ⊓ J.pow κ) Z ≤ ε * ∑ j ∈ s, exc J (D.red (A j)) := by
    rw [mul_sum]; refine (excess_mono₃ inf_le_right le_rfl).trans ((exc_inf_le_sum₂ ..).trans (sum_le_sum fun j m => ?_))
    have : (1 : ℝ) ≤ #s := mod_cast card_pos.2 ⟨j, m⟩
    rw [← excess_image₄, image_jet (h.1 j m) e (D.stable Φ o), excess_polys_inf_pow_eq_mul D Φ o (on_redAt (a j)) e (by nlinarith)]
  have u : exc (P ⊓ J.pow κ) Z' ≤ exc (P ⊓ J.pow κ) Z + exc (P ⊓ (D.ball t).pow κ ⊓ Z) Z' :=
    (excess_mono₃ le_rfl (inf_le_right (a := Z))).trans (by rw [excess_inf_eq]; gcongr)
  rw [excess_inf_eq]; linarith

end RankTwoForms.Mass.Discs
