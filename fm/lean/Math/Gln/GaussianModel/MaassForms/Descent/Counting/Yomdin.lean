import Gln.GaussianModel.MaassForms.Descent.Counting.Hull
import Gln.GaussianModel.MaassForms.Descent.Counting.Block
import Gln.GaussianModel.MaassForms.Descent.Counting.Multiplicities

noncomputable section
namespace Maass.Descent
open GaussianFoundations Lin.Sub Real

variable {Ω : Lin} [World Ω] {A B I K X : Ω.Sub Unit} {t D Λ ν u v γ : ℝ}

theorem IsMinimiser.add_le (k : IsMinimiser A Λ K) (p : 0 ≤ u) (l : u ≤ v) (l' : v ≤ Λ) : hull A u + exc K A * (v - u) ≤ hull A v := by
  rcases l'.eq_or_lt with rfl | l'
  · linarith [k.hull_le p]
  obtain ⟨K', k'⟩ := exists_minimiser A (p.trans l)
  nlinarith [k'.hull_le p, excess_mono₃ (k'.anti k l') (le_refl A)]

namespace Counting

theorem target_pos {L : Lin} [Ranked L] {A : L.Sub Unit} : 0 < 1 - rk A ↔ A ≠ ⊤ :=
  ⟨by rintro h rfl; simp at h, fun h => by simpa using rk_strictMono h.lt_top⟩

theorem target_sup {L : Lin} [Tensor L] {A B : L.Sub Unit} (i : Indep A B) : 1 - rk (A ⊔ B) = (1 - rk A) * (1 - rk B) := by
  rw [i.rk_sup]; ring

theorem sup_ne_top {L : Lin} [Tensor L] {A B : L.Sub Unit} (i : Indep A B) (a : A ≠ ⊤) (b : B ≠ ⊤) : A ⊔ B ≠ ⊤ :=
  target_pos.1 (target_sup i ▸ mul_pos (target_pos.2 a) (target_pos.2 b))

def profile (A : Ω.Sub Unit) (u : ℝ) : ℝ := hull A u / (1 - rk A)

def entropy (A : Ω.Sub Unit) : ℝ := area (profile A) - 1

@[simp] theorem profile_perm (g : Equiv.Perm Site) (A : Ω.Sub Unit) : profile (perm g A) = profile A := by ext; simp [profile]

@[simp] theorem entropy_perm (g : Equiv.Perm Site) (A : Ω.Sub Unit) : entropy (perm g A) = entropy A := by simp [entropy]

theorem mul_profile (A : Ω.Sub Unit) (p : 0 ≤ u) : (1 - rk A) * profile A u = hull A u :=
  mul_div_cancel_of_imp' fun e => le_antisymm (by simpa [e] using hull_le_mul A p) (hull_nonneg A p)

theorem profile_profile (A : Ω.Sub Unit) : Profile (profile A) :=
  have e := sub_nonneg.2 (rk_le_one A)
  ⟨fun p l => div_le_div_of_nonneg_right (hull_mono A p l) e, fun p => div_nonneg (hull_nonneg A p) e,
    fun p => div_le_of_le_mul₀ e p (hull_le_mul A p), _, fun _ p => div_le_div_of_nonneg_right (hull_le_one A p) e⟩

theorem entropy_le {n ε : ℝ} (a : A ≠ ⊤) (k : Neutral K) (hn : 1 ≤ n) (hε : 0 < ε) (ε1 : ε ≤ 1) (c : 1 - rk K ≤ n * (1 - rk A))
    (s : exc K A ≤ ε * (1 - rk A)) : entropy A ≤ 1 + log n - ε * log (1 - rk A) := by
  have e := target_pos.2 a
  have m : 1 ≤ (ε * (1 - rk A))⁻¹ := (one_le_inv₀ (by positivity)).2 (by nlinarith [rk_nonneg A])
  have := area_linear (profile_profile A) (profile_min (zero_le_one.trans hn)) (profile_min (zero_le_one.trans m)) 1 1 ε fun u hu => by
    have p : 0 ≤ u := by linarith
    rcases le_total u n with l | l
    · rw [min_eq_right l]; exact le_add_of_le_of_nonneg (by simpa using (profile_profile A).le_self p) (by positivity)
    rw [min_eq_left l, one_mul, one_mul, profile, div_le_iff₀ e]
    rcases min_choice (ε * (1 - rk A))⁻¹ u with h | h <;> rw [h]
    · exact (hull_le_one A p).trans (by field_simp; nlinarith)
    · exact (cost_hull_le_hullFunctional A p k).trans (by unfold cost; nlinarith)
  rw [area_min hn, area_min m, log_inv, log_mul hε.ne' e.ne'] at this
  have l := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hε) hε.le
  unfold entropy; linarith [mul_inv_cancel₀ hε.ne']

def Above (ν : ℝ) (A : Ω.Sub Unit) : Prop := ∀ K, Neutral K → ν * (1 - rk (K ⊔ A)) ≤ 1 - rk K

theorem above_one (A : Ω.Sub Unit) : Above 1 A := fun K _ => by linarith [rk_mono (le_sup_left : K ≤ K ⊔ A)]

namespace Above
variable (h : Above ν A)
include h

theorem mono (p : 0 ≤ ν) (l : A ≤ B) : Above ν B := fun K k => le_trans (by gcongr) (h K k)

theorem hull_eq (p : 0 ≤ u) (l : u ≤ ν) : hull A u = u * (1 - rk A) :=
  (hull_le_mul A p).antisymm (le_hull fun K k => by unfold cost exc; nlinarith [h K k, rk_le_one (K ⊔ A)])

theorem profile_eq (a : A ≠ ⊤) (p : 0 ≤ u) (l : u ≤ ν) : profile A u = u := by
  rw [profile, h.hull_eq p l, mul_div_cancel_right₀ _ (target_pos.2 a).ne']

theorem le_entropy (a : A ≠ ⊤) (hν : 1 ≤ ν) : log ν ≤ entropy A := by
  have p := profile_profile A
  have := area_linear (profile_min (zero_le_one.trans hν)) p p 1 1 0 fun u hu => by
    have l : 0 ≤ min ν u := le_min (by linarith) (by linarith)
    simpa [h.profile_eq a l (min_le_left ..)] using p.mono l (min_le_right ..)
  rw [area_min hν] at this; unfold entropy; linarith

end Above

def potential (t : ℝ) (A X : Ω.Sub Unit) : ℝ := ht A - ht (X ⊔ A) + t * exc X A

theorem potential_nonneg (b : Bdl A) (x : Neutral X) (p : 0 ≤ t) : 0 ≤ potential t A X :=
  add_nonneg (sub_nonneg.2 (sup_comm A X ▸ ht_sup_neutral b x)) (mul_nonneg p (exc_nonneg ..))

theorem potential_inf (b : Bdl A) (x : Neutral X) (k : Neutral K) (b' : Bdl I) (i : Indep A I) (i' : Indep X I)
    (s : SlopesGe 0 ⊥ I (-t)) (p : 0 ≤ t) (hD : 0 ≤ D) :
    potential t A (X ⊓ K) + D * exc X (K ⊔ (A ⊔ I)) ≤ potential t A X + (1 - rk A) * h1 I ⊤ (-D) := by
  have bX := x.1
  have bK := k.1
  have q : IsSubbundlePair A (X ⊔ A) := ⟨b, Bdl.sup bX b, le_sup_right⟩
  have g := (slopesGe_neutral x ⊥).of_sup (subbundle bX) b bot_le rfl
  have a := adds_inf q (subbundle b')
  have a' := adds_pow_quot q b'
  rw [show I.pow Unit = I by simp] at a'
  set M := A ⊔ (X ⊔ A) ⊓ I with hM
  set Z := X ⊓ K ⊔ A with hZ
  have bM : Bdl M := a'.isSubbundlePair_tensor.1
  have bZ : Bdl Z := Bdl.sup (Bdl.inf bX bK) b
  have le : Z ⊔ M ≤ X ⊔ A := by order
  have g' := slopesGe_zero.1 ((a.ge g s).of_sup a.isSubbundlePair_tensor b (by simp) (sup_comm ..)) (Z ⊓ M) (Bdl.inf bZ bM)
    (le_inf le_sup_right le_sup_left) inf_le_right
  have u : h1 M (X ⊔ A) (-D) ≤ (rk (X ⊔ A) - rk A) * h1 I ⊤ (-D) := by
    have r := rk_sup_inf_pow (i'.sup_left i) i le_sup_right
    have l := a'.h0_le_add 0 (-D)
    have e := h0_sub_h1 I ⊤ (-D)
    have f := a'.ht_eq
    rw [show I.pow Unit = I by simp, ← hM] at r
    rw [g.h0_eq q (by simp), zero_add] at l
    simp only [rk_top, Nat.card_unique, Nat.cast_one] at l e f
    linear_combination l - h0_sub_h1 M (X ⊔ A) (-D) + (rk (X ⊔ A) - rk A) * e - f - D * r
  have v := le_h1 a'.isSubbundlePair_tensor (Bdl.sup bZ bM) le_sup_right le (-D)
  have w : exc X (K ⊔ (A ⊔ I)) ≤ rk (X ⊔ A) - rk (Z ⊔ M) := excess_of_ge₂ le ▸ excess_mono₃ le_sup_left (by order)
  rw [← hM] at g'
  rw [potential, potential, exc, exc.eq_def X A, ← hZ]
  linear_combination u + v + g' + ht_sup_add_inf bZ bM - t * rk_sup_add_inf Z M + mul_le_mul_of_nonneg_left w hD +
    mul_le_mul_of_nonneg_left (rk_mono le) p + mul_le_mul_of_nonneg_right (rk_le_one (X ⊔ A)) (h1_nonneg (quotient b') (-D))

theorem exists_cut (b : Bdl A) (h : IsBlock t D I) (i : Indep A I) (p : 0 < t) (hD : 0 ≤ D) (k : IsMinimiser (A ⊔ I) Λ K) (x : Neutral X) :
    ∃ Y r, Neutral Y ∧ exc X A * (1 - rk I) - exc K (A ⊔ I) ≤ r ∧ rk X - rk Y ≤ Λ * r ∧
      potential t A Y + D * r ≤ potential t A X + t * (1 - rk (A ⊔ I)) := by
  obtain ⟨S, T, s, c, d, oA, oI⟩ := i.exists_countable
  obtain ⟨U, u, oX⟩ := exists_on X
  obtain ⟨g, f, d'⟩ := exists_copy s c u d
  have e : perm g (A ⊔ I) = A ⊔ perm g I := by simp [On.fixed oA f]
  have iA : Indep A (perm g I) := On.fixed oA f ▸ i.perm g
  have iX : Indep X (perm g I) := On.indep oX (On.image oI g) d'
  have k' := e ▸ k.perm g
  obtain ⟨I', q, o, s, l⟩ := h.perm g
  refine ⟨X ⊓ perm g K, exc X (perm g K ⊔ (A ⊔ perm g I)), Neutral.inf x k'.neutral, ?_, excess_eq_rank_sub_rank_inf₂ X _ ▸ k'.excess_le_mul_excess_sup x, ?_⟩
  · have a : rk (X ⊔ A ⊔ perm g I) ≤ rk (X ⊔ (perm g K ⊔ (A ⊔ perm g I))) := rk_mono (by order)
    rw [← (perm g).excess_hom_eq K, e, ← (perm g).rk_eq I]
    simp only [exc]; linarith [(iX.sup_left iA).rk_sup, iA.rk_sup]
  · have a := potential_inf b x k'.neutral q.1 (indep_of_on iA o) (indep_of_on iX o) s p.le hD
    have r : exc X (perm g K ⊔ (A ⊔ perm g I)) ≤ exc X (perm g K ⊔ (A ⊔ I')) := by gcongr; exact q.3
    rw [(perm g).rk_eq] at l
    rw [target_sup i]
    linarith [mul_le_mul_of_nonneg_left r hD, mul_le_mul_of_nonneg_left (h1_le_of_laplace q.1 p l) (sub_nonneg.2 (rk_le_one A))]

theorem exists_cuts {σ : ℝ} (b : Bdl A) (h : IsBlock t (D + t / σ) I) (i : Indep A I) (n : A ⊔ I ≠ ⊤) (p : 0 < t) (hD : 0 < D) (hσ : 0 < σ)
    (k : IsMinimiser (A ⊔ I) Λ K) (x : Neutral X) : ∃ Y, Neutral Y ∧ D * (rk X - rk Y) ≤ Λ * (potential t A X - potential t A Y) ∧
      exc Y A * (1 - rk I) ≤ exc K (A ⊔ I) + σ * (1 - rk (A ⊔ I)) := by
  have e := target_pos.2 n
  obtain ⟨j, hj⟩ := exists_nat_gt (potential t A X / (D * (σ * (1 - rk (A ⊔ I)))))
  rw [div_lt_iff₀ (by positivity)] at hj
  induction j generalizing X with
  | zero => exact absurd (potential_nonneg b x p.le) (by simpa using hj)
  | succ j ih =>
    obtain ⟨Y, r, y, l₁, l₂, l₃⟩ := exists_cut b h i p (by positivity) k x
    rcases le_total r (σ * (1 - rk (A ⊔ I))) with l | l
    · exact ⟨X, x, by simp, by linarith⟩
    have a : t * (1 - rk (A ⊔ I)) ≤ t / σ * r := by field_simp; linarith
    have d : D * r ≤ potential t A X - potential t A Y := by linarith
    obtain ⟨Z, z, l₄, l₅⟩ := ih y (by push_cast at hj; linarith [mul_le_mul_of_nonneg_left l hD.le])
    exact ⟨Z, z, by linarith [mul_le_mul_of_nonneg_left l₂ hD.le, mul_le_mul_of_nonneg_left d k.nonneg], l₅⟩

theorem yomdin (b : Bdl A) (h : IsBlock t ((1 + γ) * D) I) (i : Indep A I) (nA : A ≠ ⊤) (nI : I ≠ ⊤) (p : 0 < t) (hD : 0 < D) (hγ : 0 < γ)
    (hν : 1 ≤ ν) (a : Above ν A) : harm (profile (A ⊔ I)) ≤ (degree A + (t + t / γ)) / (ν * D) := by
  have n := sup_ne_top i nA nI
  have e := target_pos.2 nA
  have v := target_pos.2 nI
  have ν0 : 0 < ν := by linarith
  obtain ⟨σ, eσ⟩ : ∃ σ, σ = t / (γ * D) := ⟨_, rfl⟩
  have hσ : 0 < σ := by rw [eσ]; positivity
  rw [show (1 + γ) * D = D + t / σ by rw [eσ]; field_simp] at h
  refine ((profile_profile _).harm_le (P := fun X : Ω.Sub Unit => Neutral X) (φ := fun X => potential t A X / (D * ν * (1 - rk A)))
    (c := fun X => (1 - rk X) / (ν * (1 - rk A))) hν hσ.le (fun u => (a.mono ν0.le le_sup_left).profile_eq n)
    (fun X x => ⟨div_nonneg (potential_nonneg b x p.le) (by positivity), div_nonneg (sub_nonneg.2 (rk_le_one X)) (by positivity)⟩)
    (fun X x Λ hΛ => ?_) Neutral.top).trans_eq (by simp [potential, exc, degree, eσ]; field_simp; ring)
  obtain ⟨K, k⟩ := exists_minimiser (A ⊔ I) hΛ.le
  obtain ⟨Y, y, l₁, l₂⟩ := exists_cuts b h i n p hD hσ k x
  refine ⟨Y, y, by field_simp; linarith, fun u w hu l l' => ?_⟩
  have s : 1 - (σ + (1 - rk Y) / (ν * (1 - rk A))) ≤ exc K (A ⊔ I) / (1 - rk (A ⊔ I)) := by
    rw [target_sup i] at l₂ ⊢
    rw [exc] at l₂
    field_simp
    linarith [mul_le_mul_of_nonneg_left l₂ ν0.le, mul_le_mul_of_nonneg_left (a Y y) v.le]
  unfold profile
  linear_combination div_le_div_of_nonneg_right (k.add_le hu l l') (target_pos.2 n).le + mul_le_mul_of_nonneg_right s (sub_nonneg.2 l)

end Counting
end Maass.Descent
