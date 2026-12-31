import Gln.GaussianModel.RankTwo.Planes.Polynomials.Jets
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Support
import Mathlib.RingTheory.Polynomial.GaussNorm

noncomputable section
namespace RankTwoForms.Integers.Jensen
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Finset Filter Topology Polynomial
open GaussianFoundations.Motives (Qbar)

section
variable {abs : AbsoluteValue Qbar ℝ} (u : IsNonarchimedean abs) (a : Qbar) {r x : ℝ} (pos : 0 < r) {f g : Qbar[X]} {b c : Qbar} {e : ℕ}

def gauss : AbsoluteValue Qbar[X] ℝ :=
  have := gaussNorm_isAbsoluteValue u pos
  (IsAbsoluteValue.toAbsoluteValue (gaussNorm abs r)).comp (f := (taylorAlgHom a).toRingHom) (taylor_injective a)

theorem gauss_eq : gauss u a pos f = (taylor a f).gaussNorm abs r := rfl

theorem gauss_le_iff : gauss u a pos f ≤ x ↔ ∀ n, abs ((taylor a f).coeff n) * r ^ n ≤ x :=
  ⟨fun h n => (le_gaussNorm abs _ pos.le n).trans h, fun h => let ⟨n, e⟩ := exists_eq_gaussNorm abs r (taylor a f); e.trans_le (h n)⟩

@[simp] theorem gauss_C : gauss u a pos (C c) = abs c := by simp [gauss_eq]

theorem gauss_ultra : IsNonarchimedean (gauss u a pos) := fun f g => by simpa [gauss_eq] using isNonarchimedean_gaussNorm abs u pos.le _ _

@[simp] theorem gauss_root : gauss u a pos (X - C b) = max (abs (a - b)) r := eq_of_forall_ge_iff fun x => by
  rw [gauss_le_iff, max_le_iff]
  refine ⟨fun h => ⟨by simpa using h 0, by simpa using h 1⟩, ?_⟩
  rintro h (_ | _ | n) <;> simp [h.1, h.2, coeff_X, pos.le.trans h.2]

theorem gauss_rem_le : gauss u a pos (f %ₘ (X - C a) ^ e) ≤ gauss u a pos f := (gauss_le_iff ..).2 fun n => by
  rw [← (taylor_div_mod ..).2, coeff_modByMonic_X_pow]; split
  exacts [(gauss_le_iff u a pos).1 le_rfl n, by simp]

theorem gauss_le_gauss (h : abs a ≤ 1) (h' : abs c ≤ 1) (l : r ≤ 1) : gauss u c pos f ≤ gauss u a one_pos f := by
  conv_lhs => rw [← sum_taylor_eq f a]
  refine sum_induction _ (gauss u c pos · ≤ _) (fun _ _ h h' => (gauss_ultra u c pos ..).trans (max_le h h')) (by simp) fun n _ => ?_
  refine le_trans ?_ ((gauss_le_iff u a one_pos).1 le_rfl n)
  simp only [map_mul, map_pow, gauss_C, gauss_root]; gcongr
  exact max_le (sub_eq_add_neg c a ▸ (u ..).trans (by simp [*])) l

theorem gauss_rem_le_div (h : abs a ≤ 1) (h' : abs c ≤ 1) (l : r ≤ 1) (o : 0 < x) (l' : x ≤ 1) :
    gauss u c o (f %ₘ (X - C a) ^ e) ≤ gauss u a pos (f %ₘ (X - C a) ^ e) / r ^ e :=
  (gauss_le_gauss u a o h h' l').trans <| (gauss_le_iff ..).2 fun n => by
    rw [one_pow, mul_one, le_div_iff₀ (by positivity)]
    refine le_trans ?_ ((gauss_le_iff u a pos).1 le_rfl n)
    rw [← (taylor_div_mod ..).2, coeff_modByMonic_X_pow]; split
    exacts [mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pos.le l (by omega)) (by simp), by simp]

theorem gauss_mul_rem_le {α : Type} {s : Finset α} {b : α → Qbar} (n : α → ℕ) (far : ∀ k ∈ s, r < abs (a - b k)) :
    gauss u a pos (∏ k ∈ s, (X - C (b k)) ^ n k) * gauss u a pos (f %ₘ (X - C a) ^ e) ≤
      gauss u a pos ((∏ k ∈ s, (X - C (b k)) ^ n k) * f %ₘ (X - C a) ^ e) := by
  let M : Submonoid Qbar[X] := ⟨⟨{g | ∀ f, gauss u a pos g * gauss u a pos (f %ₘ (X - C a) ^ e) ≤ gauss u a pos (g * f %ₘ (X - C a) ^ e)},
    fun h h' f => by grw [map_mul, mul_assoc, h' f, h _, mul_assoc]⟩, by simp⟩
  refine M.prod_mem (fun k m => pow_mem (fun f => ?_) _) f
  have le : gauss u a pos ((X - C a) * f %ₘ (X - C a) ^ e) ≤ r * gauss u a pos (f %ₘ (X - C a) ^ e) := by
    rw [mul_modByMonic]; refine (gauss_rem_le ..).trans ?_
    rw [map_mul]; gcongr; exact (gauss_rem_le ..).trans (by simp [pos.le])
  have := gauss_ultra u a pos ((X - C (b k)) * f %ₘ (X - C a) ^ e) (-((X - C a) * f %ₘ (X - C a) ^ e))
  rw [← sub_eq_add_neg, ← sub_modByMonic, ← sub_mul, sub_sub_sub_cancel_left, ← C_sub, C_mul', smul_modByMonic, ← C_mul', map_mul, gauss_C,
    map_neg_eq_map, le_max_iff] at this
  rw [gauss_root, max_eq_left (far k m).le]
  refine this.elim id fun h => ?_
  have : gauss u a pos (f %ₘ (X - C a) ^ e) ≤ 0 := by nlinarith [far k m]
  grw [this]; simp

theorem coeff_hermite_le {α : Type} {s : Finset α} {b : α → Qbar} {n : α → ℕ} (far : ∀ k ∈ s, r < abs (a - b k)) (h : abs a ≤ 1) (h' : abs c ≤ 1) (l : r ≤ 1)
    (eq : f = ∏ k ∈ s, (X - C (b k)) ^ n k) (inv : f * g %ₘ (X - C a) ^ e = 1 %ₘ (X - C a) ^ e) (i k : ℕ) :
    abs ((f * (g %ₘ (X - C a) ^ e) * (X ^ i %ₘ (X - C a) ^ e) %ₘ (X - C c) ^ e).coeff k) ≤ gauss u c pos f / gauss u a pos f / r ^ (2 * e) := by
  have small : gauss u a pos (g %ₘ (X - C a) ^ e) ≤ 1 / gauss u a pos f := by
    rw [le_div_iff₀' (AbsoluteValue.pos _ (by simp [eq, prod_eq_zero_iff, X_sub_C_ne_zero]))]
    grw [eq, gauss_mul_rem_le u a pos _ far, ← eq, inv, gauss_rem_le, _root_.map_one]
  have mono : gauss u c pos (X ^ i %ₘ (X - C a) ^ e) ≤ 1 := by
    grw [gauss_le_gauss u a pos h h' l, gauss_rem_le, map_pow, ← sub_zero X, ← C_0, gauss_root]; simp [h]
  have coeff (g : Qbar[X]) : abs (g.coeff k) ≤ gauss u 0 one_pos g := by simpa using (gauss_le_iff u 0 one_pos (f := g)).1 le_rfl k
  grw [coeff, gauss_rem_le_div u c pos h' (c := 0) (by simp) l one_pos le_rfl, gauss_rem_le, map_mul, map_mul, mono, gauss_rem_le_div u a pos h h' l pos l, small]
  apply le_of_eq; ring

end

variable {τ : Scale} {Q : Width τ} {K : Lin} [Tensor K] [ValuedField K] (𝒜 : Acts Q Adm K) (p : ℕ) (abs : AbsoluteValue Qbar ℝ) (S : Set Site)

structure IsAdic : Prop where
  ultra : IsNonarchimedean abs
  abs_p : abs p = (p : ℝ)⁻¹
  on {a} : Entries Adm a → On S (𝒜.act a).graph
  integral {a} {t : ℝ} : Entries Adm a → (∀ᶠ i in τ.𝒰, ∀ u v, abs (a i u v) ≤ (p : ℝ) ^ (-(t * τ.N i))) →
    (sub (𝒜.act a).graph).relImage (ball 0) ≤ ball t

namespace IsAdic
variable {𝒜 p abs S} (h : IsAdic 𝒜 p abs S) [Q.Linear] {κ : Type} [Finite κ] {T : τ → Qbar[X] → Qbar[X]} {t : ℝ}
include h

theorem on_oper (o : IsOper Adm T) : (On S).HasMap (𝒜.oper κ κ T) := 𝒜.hasMap_op _ _ fun _ _ => h.on (o.block.part ..)

theorem on_polys (v) : On S (𝒜.polys κ v) := Class.relImage _ (h.on_oper (.jet (by simp) _)) (Class.top _)

theorem on_kernel (v c ε) : On S (𝒜.kernel κ v c ε) := Class.inf _ (h.on_polys v) (Class.relPreimage _ (h.on_oper (.jet (by simp) _)) (Class.bot _))

theorem image_le (o : IsOper Adm T) (b : ∀ᶠ i in τ.𝒰, ∀ n k, abs ((T i (X ^ n)).coeff k) ≤ (p : ℝ) ^ (-(t * τ.N i))) :
    (sub.onMap (𝒜.oper κ κ T)).image (ball 0) ≤ ball t := by
  have := Fintype.ofFinite κ
  refine Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (mem_ball_iff.2 fun k => ?_)
  rw [Acts.oper, ← Acts.map_op, Acts.op_apply]
  change (fun u : Unit => ∑ l, (_ : Unit → _) u) ∈ _
  rw [← Finset.sum_fn]
  refine sum_mem fun l _ => h.integral (o.block.part (.monomials Q κ) (.monomials Q κ) k l) (b.mono fun i b u v => ?_) ?_
  · have sum {α} (s : Finset α) (f) := sum_induction (s := s) f (abs · ≤ (p : ℝ) ^ (-(t * τ.N i))) (fun _ _ a b => (h.ultra ..).trans (max_le a b)) (by simp; positivity)
    simp only [Space.part, Matrix.of_apply]
    refine sum _ _ fun _ _ => sum _ _ fun _ _ => ?_
    split; exacts [b .., by simp; positivity]
  · rw [Hom.map_graph]; exact Lin.Map.mem_image.2 ⟨_, mem_ball_iff.1 m l, rfl⟩

theorem exists_multiples {f a} {ε w v : ℝ} (ε0 : 0 ≤ ε) (isPoly : IsPoly Adm f) (degLe : Q.DegLe f w) (deg : ε + w ≤ v) (fit : v ≤ Nat.card κ)
    (one : ∀ i, Q.root a ε i ∣ f i - 1) :
    ∃ H, Lies S H ∧ H ≤ sub (𝒜.polys κ v) ∧ (∀ b, (∀ i, Q.root b ε i ∣ f i) → H ≤ sub (𝒜.kernel κ (Nat.card κ) b ε)) ∧
      ball 0 ≤ H ⊔ sub (𝒜.kernel κ (Nat.card κ) a ε) ∧ ∀ c (t : ℝ), (∀ᶠ i in τ.𝒰, ∀ n k : ℕ,
        abs ((f i * (X ^ n %ₘ Q.root a ε i) %ₘ Q.root c ε i).coeff k) ≤ (p : ℝ) ^ (-(t * τ.N i))) → H ≤ ball t ⊔ sub (𝒜.kernel κ (Nat.card κ) c ε) := by
  have root (c) : IsMonic Adm Q (Q.root c ε) ε := .root (by simp) ε0
  have op (c) : IsOper Adm fun i g => f i * (g %ₘ Q.root a ε i) %ₘ Q.root c ε i := ((root c).rem.comp (.mul isPoly)).comp (root a).rem
  obtain ⟨T, on, range, comp⟩ : ∃ T : K.Map κ κ, (On S).HasMap T ∧ T.range ≤ 𝒜.polys κ v ∧
      ∀ c, (𝒜.rem κ (Q.root c ε)).comp T = 𝒜.oper κ κ fun i g => f i * (g %ₘ Q.root a ε i) %ₘ Q.root c ε i := by
    refine ⟨(𝒜.mul κ f).comp (𝒜.rem κ (Q.root a ε)), (h.on_oper (.mul isPoly)).comp (h.on_oper (root a).rem), Lin.Map.image_le_iff.2 fun x _ => ?_,
      fun c => DFunLike.ext _ _ fun x => ?_⟩
    · simpa using 𝒜.polys_mono deg (𝒜.mul_mem_polys isPoly degLe (𝒜.rem_mem_polys (root a) x) ε0)
    · rw [← 𝒜.oper_rem ((root c).rem.comp (.mul isPoly)) (root a) x, ← 𝒜.oper_mul (root c).rem isPoly degLe (𝒜.rem_mem_polys (root a) x) ε0 (by linarith)]
      simp [Acts.rem]
  have iff (c) (Y Z : K.Mod κ) : Y ≤ Z ⊔ sub (𝒜.kernel κ (Nat.card κ) c ε) ↔
      (sub.onMap (𝒜.rem κ (Q.root c ε))).image Y ≤ (sub.onMap (𝒜.rem κ (Q.root c ε))).image Z := by
    rw [𝒜.kernel_eq (by simp) ε0, Acts.multiples, 𝒜.polys_eq_top le_rfl, top_inf_eq, Lin.Map.image_le_iff, Lin.Map.preimage_image]; simp
  refine ⟨(sub.onMap T).image (ball 0), ?_, ?_, fun b d => ?_, ?_, fun c t small => ?_⟩
  · rw [Lin.Map.image, ← Hom.map_graph]; exact Class.relImage _ (lies_sub.2 on) (by simp)
  · grw [← range, Hom.map_image]; exact Lin.Map.image_mono _ (by simp)
  · rw [← bot_sup_eq (sub _), iff, ← Lin.Map.image_comp, ← Hom.onMap_comp, comp,
      𝒜.oper_congr (op _) (S := fun _ _ => 0) (.of_forall fun i g => (modByMonic_eq_zero_iff_dvd ((root _).monic i)).2 ((d i).mul_right _))]; simp
  · rw [iff, ← Lin.Map.image_comp, ← Hom.onMap_comp, comp, Acts.rem, 𝒜.oper_congr (op _) (S := fun i g => g %ₘ Q.root a ε i) (.of_forall fun i g => ?_)]
    refine modByMonic_eq_of_dvd_sub ((root a).monic i) ?_
    simpa using dvd_mul_sub_mul (one i) (dvd_modByMonic_sub g _)
  have idem : (𝒜.rem κ (Q.root c ε)).comp (𝒜.rem κ (Q.root c ε)) = 𝒜.rem κ (Q.root c ε) :=
    DFunLike.ext _ _ (by simpa using 𝒜.rem_rem (root c) (root c) (by simp))
  grw [iff, ← h.image_le (op c) small, ← comp]; conv_lhs => rw [← idem]
  simp only [Hom.onMap_comp, Lin.Map.image_comp, le_refl]

theorem exists_hermite (one : 1 < p) {α : Type} {s : Finset α} {b : α → Qbar} {μ : α → ℝ} {a : Qbar} {j ε v : ℝ} (j0 : 0 ≤ j) (ε0 : 0 ≤ ε) (int : abs a ≤ 1)
    (μ0 : ∀ k ∈ s, 0 ≤ μ k) (far : ∀ k ∈ s, (p : ℝ) ^ (-j) < abs (a - b k)) (deg : ∑ k ∈ s, μ k + 2 * ε ≤ v) (fit : v ≤ Nat.card κ) :
    ∃ H, Lies S H ∧ H ≤ sub (𝒜.polys κ v) ∧ (∀ k ∈ s, ε ≤ μ k → H ≤ sub (𝒜.kernel κ (Nat.card κ) (b k) ε)) ∧ ball 0 ≤ H ⊔ sub (𝒜.kernel κ (Nat.card κ) a ε) ∧
      ∀ c t, abs c ≤ 1 → t < (∑ k ∈ s, μ k * (Real.logb p (max (abs (a - b k)) (p ^ (-j))) - Real.logb p (max (abs (c - b k)) (p ^ (-j)))) - 2 * ε * j) * Q.scale →
        H ≤ ball t ⊔ sub (𝒜.kernel κ (Nat.card κ) c ε) := by
  have root (c) : IsMonic Adm Q (Q.root c ε) ε := .root (by simp) ε0
  have eq : IsMonic Adm Q (Q.equation s b μ) _ := .equation (by simp) μ0
  rify at one
  have pos : 0 < (p : ℝ) ^ (-j) := by positivity
  obtain ⟨u', u, -, poly, bez⟩ := Bezout.root_equation (R := Adm) (Q := Q) (a := a) (t := ε) (s := s) (c := b) (ε := μ) (by simp) (by simp)
    fun k m => by simpa [sub_eq_zero] using pos.trans (far k m)
  have inv (i) : Q.equation s b μ i * u i %ₘ Q.root a ε i = 1 %ₘ Q.root a ε i := modByMonic_eq_of_dvd_sub ((root a).monic i) ⟨-u' i, by linear_combination bez i⟩
  obtain ⟨H, lies, le, zero, onto, small⟩ := h.exists_multiples (f := fun i => Q.equation s b μ i * (u i %ₘ Q.root a ε i)) (a := a) ε0
    (eq.poly.mul ((root a).rem.poly poly)) (eq.degLe.mul ⟨_, (root a).ratio, .of_forall fun i => natDegree_modByMonic_le _ ((root a).monic i)⟩) (by linarith) fit
    fun i => ⟨-u' i - Q.equation s b μ i * (u i /ₘ Q.root a ε i), by rw [modByMonic_eq_sub_mul_div]; linear_combination bez i⟩
  refine ⟨H, lies, le, fun k m l => zero _ fun i => .mul_right ?_ _, onto, fun c t int' lt => small c t ?_⟩
  · exact (pow_dvd_pow _ (Q.len_mono l i)).trans (dvd_prod_of_mem (fun k => Q.root (b k) (μ k) i) m)
  have lim := (tendsto_finsetSum s fun k m => (Q.ratio_N (Q.ratio_len (μ0 k m))).mul_const
    (Real.logb p (max (abs (a - b k)) (p ^ (-j))) - Real.logb p (max (abs (c - b k)) (p ^ (-j))))).sub ((Q.ratio_N (Q.ratio_len ε0)).mul_const (2 * j))
  refine ((lim.eventually_const_le (lt.trans_eq (by simp only [mul_right_comm _ Q.scale, ← sum_mul]; ring))).mono fun i le n k => ?_)
  have r1 : (p : ℝ) ^ (-j) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one.le (by simpa)
  have val (c) : gauss h.ultra c pos (Q.equation s b μ i) = (p : ℝ) ^ ∑ k ∈ s, Q.len (μ k) i * Real.logb p (max (abs (c - b k)) (p ^ (-j))) := by
    rw [Width.equation, map_prod, Real.rpow_sum_of_pos (by positivity)]; congr! 1 with k
    rw [mul_comm, Real.rpow_mul_natCast (by positivity), Real.rpow_logb (by positivity) one.ne' (by positivity)]; simp [Width.root]
  refine (coeff_hermite_le h.ultra a pos far int int' r1 (f := Q.equation s b μ i) rfl (inv i) n k).trans ?_
  simp (disch := positivity) only [val, ← Real.rpow_mul_natCast, ← Real.rpow_sub]
  simp only [div_mul_eq_mul_div, ← sum_div, ← sub_div, Width.N_val] at le
  rw [le_div_iff₀ (Nat.cast_pos.2 (τ.N_pos i))] at le
  simp only [mul_sub, sum_sub_distrib] at le
  exact Real.rpow_le_rpow_of_exponent_le one.le (by push_cast; linarith)

end IsAdic
end RankTwoForms.Integers.Jensen
