import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.SmoothedDilation.GradedOperators

noncomputable section
namespace RankTwoForms.Integers.Series.Smooth
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Polynomial Gauss Finset
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q Q' : Width τ} {R : (τ → Qbar) → Prop} {L : Lin} (κ : Type) [Finite κ] (𝒜 : Acts Q R L) {ℬ : Acts Q' R L} (𝒥 : Acts (Q.mul Q') R L)

def slide (e : τ → ℕ → ℕ) : L.Map Unit κ := graded Unit κ 𝒥 fun i l p => X ^ e i l * p

def unslide (e : τ → ℕ → ℕ) : L.Map κ Unit := graded κ Unit 𝒥 fun i l p => p /ₘ X ^ e i l

def times (f : τ → ℕ → Qbar[X]) : L.Map Unit Unit := graded Unit Unit 𝒥 fun i l p => f i l * p

def jetAt : L.Map κ Unit := 𝒜.oper κ Unit fun _ p => taylor 1 p

variable (Q Q') in
structure Fits (e : τ → ℕ → ℕ) : Prop where
  short (l) : Short l → Short fun i => e i (l i)
  le : ∀ᶠ i in τ.𝒰, ∀ l < Q' i, e i l + Q i ≤ Nat.card κ * Q i

variable (R) in
def IsPolys (f : τ → ℕ → Qbar[X]) : Prop := ∀ l, Short l → IsPoly R fun i => f i (l i)

variable {κ 𝒜 𝒥} {e : τ → ℕ → ℕ} {f g : τ → ℕ → Qbar[X]} {t : τ → Qbar} {s : ℝ}

theorem Fits.zero (h : Fits Q Q' κ e) : Fits Q Q' κ 0 := ⟨fun _ _ => .const 0, h.le.mono fun _ h l m => le_trans (by simp) (h l m)⟩

theorem mul_cut (f p : Qbar[X]) (n : ℕ) : f * (p %ₘ X ^ n) %ₘ X ^ n = f * p %ₘ X ^ n :=
  modByMonic_eq_of_dvd_sub (monic_X_pow n) (mul_sub f .. ▸ (dvd_modByMonic_sub ..).mul_left f)

theorem cut_of_lt {p : Qbar[X]} {n : ℕ} (h : p.natDegree < n) : p %ₘ X ^ n = p := cut_eq_self (degree_le_natDegree.trans_lt (mod_cast h))

variable [PolyClosed R]

theorem IsPolys.graded (h : IsPolys R f) : IsGraded R fun i l p => f i l * p := fun l s => .mul (h l s)

theorem Fits.pow (h : Fits Q Q' κ e) {g} (m : g ∈ powerRing R) : IsPolys R fun i l => g ^ e i l := fun l s => .pow m (h.short l s)

theorem Fits.stretch (h : Fits Q Q' κ e) : IsPolys R fun i l => (X + 1) ^ e i l := h.pow (add_mem X_mem_powerRing (one_mem _))

variable [Q.Linear]

theorem Fits.div (h : Fits Q Q' κ e) : IsGraded R fun i l p => p /ₘ X ^ e i l := fun l s => (IsMonic.X_pow (h.short l s).exists_ratio.choose_spec).quo

variable (R) in
theorem Fits.exists_inverse (h : Fits Q Q' κ e) : ∃ g, IsPolys R g ∧ ∀ᶠ i in τ.𝒰, ∀ l < Q' i, X ^ Q i ∣ 1 - g i l * (X + 1) ^ e i l := by
  have s := (Width.Linear.short (Q := Q)).mul (Nat.card κ)
  obtain ⟨u, v, p, -, k⟩ := Planes.Bezout.pow (R := R) (c := -1) (c' := 0) Powers.one.neg .zero ⟨by simp, by simpa using Powers.one.neg⟩ s (Width.Linear.short (Q := Q))
  refine ⟨fun i l => u i * (X + 1) ^ (Nat.card κ * Q i - e i l), fun _ _ => p.mul (.pow (add_mem X_mem_powerRing (one_mem _)) (s.mono (by simp))), ?_⟩
  filter_upwards [h.le] with i le l m
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by have := le l m; omega)]
  exact ⟨v i, by have := k i; simp at this; linear_combination -this⟩

theorem jetAt_unit : jetAt Unit 𝒜 = 𝒜.affine Unit 1 1 := by simp [jetAt, Acts.affine, taylor_apply]

theorem mem_ker {ι : Type} [Finite ι] {f : L.Map κ ι} {x} : x ∈ f.ker ↔ f x = 0 := by simp

theorem mem_kernelAt [Ranked L] (z : 0 ≤ s) {x} : x ∈ kernelAt κ 𝒜 (fun _ => 1) s ↔ 𝒜.jet κ 1 s x = 0 := by
  have := 𝒜.jet_mem_iff (x := x) (Y := ⊥) Powers.one z (Class.bot _)
  rw [Acts.mem_bot_pow, Acts.mem_bot_pow] at this; exact mem_ker.trans this.symm

theorem ker_jetAt [Ranked L] [Nonempty κ] : (jetAt κ 𝒜).ker = kernelAt κ 𝒜 (fun _ => 1) 1 := by
  have l (i) : Q i ≤ Nat.card κ * Q i := Nat.le_mul_of_pos_left _ Nat.card_pos
  have a (x) : 𝒜.oper Unit κ (fun _ p => p) (jetAt κ 𝒜 x) = 𝒜.jet κ 1 1 x := by
    simp [jetAt, Acts.jet, 𝒜.oper_oper_cut .id (.taylor .one), Width.len]
  have b (x) : jetAt κ 𝒜 x = 𝒜.oper κ Unit (fun _ p => p) (𝒜.jet κ 1 1 x) := by
    rw [𝒜.oper_jet .id .one]
    exact DFunLike.congr_fun (𝒜.oper_congr_cut (.taylor .one) (by simp [cut_cut_eq, Width.len])) x
  ext x; rw [mem_kernelAt zero_le_one, mem_ker]
  exact ⟨fun h => by rw [← a, h, map_zero], fun h => by rw [b, h, map_zero]⟩

variable [Q'.Linear]

theorem times_mul {u} (a : IsPolys R f) (b : IsPolys R g) (c : IsPolys R u) (d : ∀ᶠ i in τ.𝒰, ∀ l < Q' i, X ^ Q i ∣ u i l - f i l * g i l) :
    times 𝒥 f * times 𝒥 g = times 𝒥 u := Lin.Map.ext <| graded_comp a.graded b.graded c.graded <| d.mono fun i d l m v _ => by
  rw [mul_cut]; exact modByMonic_eq_of_dvd_sub (monic_X_pow _) (by simpa [sub_mul, mul_assoc] using (d l m).mul_right (X ^ v))

variable (j : Kron 𝒜 ℬ 𝒥)
include j

theorem cut_times (a : IsPolys R f) (s) : 𝒜.cut Unit s * times 𝒥 f * 𝒜.cut Unit s = 𝒜.cut Unit s * times 𝒥 f := by
  have c : IsGraded R fun i _ p => p %ₘ X ^ Q.len s i := fun _ _ => .cut _
  have u : IsGraded R fun i l p => f i l * p %ₘ X ^ Q.len s i := fun l s => (c l s).comp (a.graded l s)
  have k (x) := graded_comp (𝒥 := 𝒥) (κ := Unit) (κ' := Unit) (κ'' := Unit) c a.graded u (by simp [cut_cut_eq, min_comm, min_left_comm]) x
  ext1 x
  simp only [Lin.Map.mul_apply, 𝒜.cut_eq, Acts.rem, graded_const j (.cut _), times, k]
  exact graded_comp u c u (.of_forall fun i l _ v m => by rw [cut_cut_eq (X ^ v), min_comm, ← cut_cut_eq, cut_of_lt (p := X ^ v) (by simpa using m), mul_cut]) x

variable [Ranked L]

theorem times_one : times 𝒥 (fun _ _ => 1) = 1 := by simp only [times, one_mul, ← graded_const j .id, Acts.oper_id]

theorem times_inverse (h : Fits Q Q' κ e) (a : IsPolys R g) (d : ∀ᶠ i in τ.𝒰, ∀ l < Q' i, X ^ Q i ∣ 1 - g i l * (X + 1) ^ e i l) :
    times 𝒥 g * times 𝒥 (fun i l => (X + 1) ^ e i l) = 1 := (times_mul a h.stretch (fun _ _ => .one) d).trans (times_one j)

namespace Fits
variable (h : Fits Q Q' κ e)
include h

theorem unslide_slide (x) : unslide κ 𝒥 e (slide κ 𝒥 e x) = x := by
  refine (graded_comp (U := fun _ _ p => p) h.div (h.pow X_mem_powerRing).graded (fun _ _ => .id) (h.le.mono fun i le l m v n => ?_) x).trans ?_
  · rw [cut_of_lt (p := _ * _) (by have := le l m; simp [← pow_add] at n ⊢; omega), mul_divByMonic_cancel_left _ (monic_X_pow _)]
  · rw [← graded_const j .id, Acts.oper_id]; rfl

omit j [Ranked L] in
theorem slide_unslide (x) : slide κ 𝒥 e (unslide κ 𝒥 e x) =
    ((Gauss.diag κ 𝒥 fun i u l => if u < Q i + e i l then 1 else 0) - Gauss.diag κ 𝒥 fun i u l => if u < e i l then 1 else 0) x := by
  have c (v n : ℕ) : (X ^ v %ₘ X ^ n : Qbar[X]) = if v < n then X ^ v else 0 := by
    split; exacts [cut_of_lt (by simpa), (modByMonic_eq_zero_iff_dvd (monic_X_pow _)).2 (pow_dvd_pow _ (by omega))]
  refine (graded_comp (U := fun i l p => p %ₘ X ^ (Q i + e i l) - p %ₘ X ^ e i l) (h.pow X_mem_powerRing).graded h.div
    (fun _ _ => (IsOper.cut _).sub (.cut _)) (.of_forall fun i l _ v _ => congrArg (· %ₘ _) ?_) x).trans (DFunLike.congr_fun ?_ x)
  · obtain n | n := lt_or_ge v (e i l)
    · rw [(divByMonic_eq_zero_iff (monic_X_pow _)).2 (by simpa)]; simp [c, n, n.trans_le]
    · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le n
      rw [c, c, pow_add, mul_divByMonic_cancel_left _ (monic_X_pow _)]; simp [c, add_comm (Q i)]
  · rw [graded_eq_diag (w := fun i u l => (if u < Q i + e i l then 1 else 0) - if u < e i l then 1 else 0) fun _ _ _ _ => by
      simp only [coeff_sub, coeff_modByMonic_X_pow, coeff_X_pow]; grind]
    simp only [Gauss.diag, ← Matrix.diagonal_sub]; exact 𝒥.op_sub _ _ (entries_indicator _) (entries_indicator _)

omit [Ranked L] in
theorem jetAt_slide (x) : jetAt κ 𝒜 (slide κ 𝒥 e x) = times 𝒥 (fun i l => (X + 1) ^ e i l) (jetAt Unit 𝒜 x) := by
  have t : IsGraded R fun _ _ p => taylor 1 p := fun _ _ => .taylor .one
  have u : IsGraded R fun i l p => (X + 1) ^ e i l * taylor 1 p := fun l s => (h.stretch.graded l s).comp (t l s)
  simp only [jetAt, graded_const j (.taylor .one)]
  refine (graded_comp t (h.pow X_mem_powerRing).graded u (h.le.mono fun i le l m v n => ?_) x).trans (graded_comp h.stretch.graded t u (by simp only [mul_cut]; simp) x).symm
  rw [cut_of_lt (p := X ^ _ * _) (by have := le l m; simp [← pow_add] at n ⊢; omega)]; simp

omit j [Ranked L] [Q.Linear] in
theorem entries (m : t ∈ integralFunctions₂ R) : Entries R fun i => Matrix.diagonal fun l : Fin (Q' i) => t i ^ e i l :=
  entries_diagonal (fun _ => Fin.val) (w := fun i l => t i ^ e i l) fun l k =>
    mem_integers_iff_forall_short_pow.1 m (h.short l ((Width.Linear.short (Q := Q')).mono (k.mono fun _ ⟨v, k⟩ => k ▸ v.2.le)))

theorem dilate_slide (m : t ∈ integralFunctions₂ R) (x) :
    dilate κ 𝒜 t (slide κ 𝒥 e x) = slide κ 𝒥 e (dilate Unit 𝒜 t (weight ℬ (fun i l => t i ^ e i l) x)) := by
  have d : IsGraded R fun i _ p => p.comp (C (t i) * X) := fun _ _ => isOper_dilate m
  have s := (h.pow (R := R) X_mem_powerRing).graded
  have k : graded Unit Unit 𝒥 (fun i l p => C (t i ^ e i l) * p.comp (C (t i) * X)) = dilate Unit 𝒜 t * weight ℬ fun i l => t i ^ e i l := by
    rw [weight, ← ℬ.op_block, ← each_unit (ℬ.op ..), dilate, Acts.oper, ← j.op _ _ (isOper_dilate m).block (h.entries m), graded]
    refine congrArg (𝒥.op (plane Q Q' Unit) (plane Q Q' Unit)) ?_
    ext i ⟨u, l⟩ ⟨v, l'⟩
    simp only [Matrix.blockDiagonal_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, operMatrix, Matrix.of_apply, coeff_C_mul]; grind
  refine .trans ?_ (congrArg (slide κ 𝒥 e) (DFunLike.congr_fun k x))
  rw [dilate, graded_const j (isOper_dilate m)]
  have u : IsGraded R fun i l p => (X ^ e i l * p).comp (C (t i) * X) := fun l k => (d l k).comp (s l k)
  refine (graded_comp d s u (h.le.mono fun i le l m v n => ?_) x).trans
    (graded_comp s (fun l k => (IsOper.mul (.const (mem_integers_iff_forall_short_pow.1 m (h.short l k)))).comp (d l k)) u (.of_forall fun i l _ v n => ?_) x).symm
  · rw [cut_of_lt (p := X ^ _ * _) (by have := le l m; simp [← pow_add] at n ⊢; omega)]
  · simp only [mul_comp, X_pow_comp, mul_pow, ← map_pow]
    rw [cut_of_lt (p := C _ * _) (((natDegree_C_mul_le ..).trans (natDegree_C_mul_X_pow_le ..)).trans_lt n)]; congr 1; ring

end Fits
end RankTwoForms.Integers.Series.Smooth
