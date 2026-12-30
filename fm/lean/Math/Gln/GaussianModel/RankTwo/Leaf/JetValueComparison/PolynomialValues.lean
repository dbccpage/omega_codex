import Gln.GaussianModel.RankTwo.Leaf.JetValueComparison.PolynomialProducts
import Gln.GaussianModel.RankTwo.Leaf.JetValueComparison.LengthInequalities
import Gln.GaussianModel.RankTwo.Leaf.Jensen.ThinJets
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Metric

noncomputable section
namespace RankTwoForms.Leaf.JetValueComparison
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Polynomial ValuedField Integers.Jensen
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} (V : Place 𝓕 K) {m v : ℕ} {x : Qbar} {a o s t : ℝ}
  {ε : ℚ} {f : Qbar[X]}

local notation "Q" => Width.N τ
local notation "size" => gauss V.ultra 0 one_pos

theorem map_oper {L L' : Lin} (P : Acts Q Adm L) (φ : Hom L L') (T) : (P.map φ).oper (Fin m) (Fin v) T = φ.onMap (P.oper _ _ T) := Acts.map_op ..

theorem size_X : size X = 1 := by simpa using gauss_root V.ultra 0 one_pos (b := 0)

theorem size_cut (f : Qbar[X]) (n : ℕ) : size (f %ₘ X ^ n) ≤ size f := by simpa using gauss_rem_le V.ultra 0 one_pos

theorem lowers_oper {T} {a : τ → ℝ} (h : IsOper Adm T) (b : ∀ i n, size (T i (X ^ n)) ≤ V.radius (a i)) (r : Tendsto (fun i => a i / τ.N i) τ.𝒰 (𝓝 t)) :
    Lowers (V.polys.oper (Fin m) (Fin v) T) t := by
  have c : Continuous fun s => (ball s : K.Mod (Fin v)) := by unfold ball; fun_prop
  refine ge_of_tendsto ((c.tendsto t).mono_left (nhdsWithin_le_nhds (s := .Iio t))) (eventually_nhdsWithin_of_forall fun s l => ?_)
  refine Lin.Map.image_le_iff.2 fun y k => Lin.Map.mem_preimage.2 (mem_ball_iff.2 fun j => ?_)
  rw [← map_oper, Acts.oper, Acts.op_apply]
  change (fun u : Unit => ∑ l, (_ : Unit → _) u) ∈ _
  rw [← Finset.sum_fn]
  have e : Entries Adm (operMatrix (fun i => Nat.card (Fin v) * Q i) (fun i => Nat.card (Fin m) * Q i) T) := h.block
  refine sum_mem fun n _ => V.integral (e.part (.monomials Q _) (.monomials Q _) j n) ((r.eventually_const_lt l).mono fun i l u w => ?_) ?_
  · have (u w : ℕ) : V.abs ((T i (X ^ w)).coeff u) ≤ V.radius (s * τ.N i) :=
      ((Jensen.coeff_le_gauss V.ultra ..).trans (b ..)).trans (V.radius_le_radius.2 ((le_div_iff₀ (mod_cast τ.N_pos i)).1 l.le))
    have sum {α} (I : Finset α) (f) := I.sum_induction f (V.abs · ≤ V.radius (s * τ.N i)) (fun _ _ a b => (V.ultra ..).trans (max_le a b))
      (by simp [(V.radius_pos _).le])
    simp only [Space.part, Matrix.of_apply]
    refine sum _ _ fun _ _ => sum _ _ fun _ _ => ?_
    split; exacts [this .., by simp [(V.radius_pos _).le]]
  · rw [Hom.map_graph]; exact Lin.Map.mem_image.2 ⟨_, mem_ball_iff.1 k n, rfl⟩

theorem integral_oper {T} (h : IsOper Adm T) (b : ∀ i n, size (T i (X ^ n)) ≤ 1) : Lowers (V.polys.oper (Fin m) (Fin v) T) 0 :=
  lowers_oper V (a := 0) h (by simpa) (by simp)

theorem mem_zeros (p : 0 ≤ a) {y} : y ∈ V.emb (𝒜.zeros v x a) ↔ V.polys.rem _ (Width.root Q x a) y = 0 := by
  simp [V.models.zeros, Acts.kernel_eq _ (.adm _) p, Acts.multiples, Acts.polys_eq_top]

theorem sub_rem_mem (p : 0 ≤ a) (y) : y - V.polys.rem _ (Width.root Q x a) y ∈ V.emb (𝒜.zeros v x a) := by
  rw [mem_zeros V p, map_sub, Acts.rem_rem _ (.root (.adm _) p) (.root (.adm _) p) (by simp), sub_self]

theorem len_incl_le (h : V.abs x ≤ 1) (p : 0 ≤ a) (l : m ≤ v) {A : F.Sub Unit} (o : On 𝒜.sitesᶜ A) {Δ Γ} (k : (𝒜.mulBy m v 0 0).image Δ ≤ Γ) :
    len (lat (V.emb Δ)) (ball s ⊔ sub (V.emb (𝒜.zeros m x a ⊔ A.pow _))) ≤ len (lat (V.emb Γ)) (ball s ⊔ sub (V.emb (𝒜.zeros v x a ⊔ A.pow _))) := by
  have q : IsMonic Adm Q _ _ := .root (.adm x) p
  refine len_compare (integral_oper V .id (by simp [size_X])) (integral_oper V q.rem fun i n => ?_) (by simpa [onMap_mulBy V.models] using V.emb.mono k) ?_
    fun y => by rw [oper_incl _ q.rem l]; exact V.emb.mono le_sup_left (sub_rem_mem V p y)
  · exact (gauss_le_gauss _ x _ h (by simp) le_rfl).trans <| (gauss_rem_le ..).trans <| (gauss_le_gauss _ 0 _ (by simp) h le_rfl).trans (by simp [size_X])
  · simp only [Hom.map_sup, Lax.map_pow, Lin.Map.image_sup]
    refine sup_le_sup ?_ ?_ <;> refine Lin.Map.image_le_iff.2 fun y k => Lin.Map.mem_preimage.2 ?_
    · have := V.polys.oper_rem (κ' := Fin m) q.rem q y
      simp only [(mem_zeros V p).1 k, map_zero, fun i p => (modByMonic_eq_self_iff (q.monic i)).2 (degree_modByMonic_lt p (q.monic i))] at this
      exact this ▸ zero_mem _
    · exact Acts.oper_mem _ q.rem (V.polys.stable (V.models.sites ▸ V.emb.on o)) k

variable (e : V.abs x = V.radius t) (pos : 0 < t)
include e pos

theorem abs_le_one : V.abs x ≤ 1 := by rw [e, ← V.radius_zero]; exact V.radius_le_radius.2 pos.le

theorem size_tail (h : size f ≤ 1) (n k : ℕ) : size ((f - f %ₘ X ^ n) %ₘ (X - C x) ^ k) ≤ V.radius ((n - k) * t) := by
  have l := abs_le_one V e pos
  have d : f - f %ₘ X ^ n = X ^ n * (f /ₘ X ^ n) := by rw [modByMonic_eq_sub_mul_div]; ring
  have b : size (f - f %ₘ X ^ n) ≤ 1 := sub_eq_add_neg f _ ▸ (gauss_ultra ..).trans (max_le h (by simpa using (size_cut ..).trans h))
  rw [d, map_mul, map_pow, size_X, one_pow, one_mul] at b
  have r : gauss V.ultra x (V.radius_pos t) X = V.radius t := by simpa [e] using gauss_root V.ultra x (V.radius_pos t) (b := 0)
  have := V.radius_pos t
  grw [gauss_rem_le_div _ x this l (by simp) (e ▸ l) _ le_rfl, gauss_rem_le, d, map_mul, map_pow, r, gauss_le_gauss _ 0 _ (by simp) l (e ▸ l), b]
  rw [mul_one, V.radius_pow, V.radius_pow, div_eq_mul_inv, ← V.radius_neg, ← V.radius_add, V.radius_le_radius]; linarith

theorem size_root (k n : ℕ) : size ((X - C x) ^ k * X ^ n) = 1 := by simp [size_X, abs_le_one V e pos]

omit e pos in
theorem tendsto_tail (p : 0 ≤ a) (q : 0 ≤ s) : Tendsto (fun i => (Width.len Q a i - Width.len Q s i) * t / τ.N i) τ.𝒰 (𝓝 ((a - s) * t)) :=
  (((Width.ratio_len Q p).sub (Width.ratio_len Q q)).mul_const t).congr fun i => by simp; ring

theorem lat_zeros_le (p : 0 ≤ a) (q : 0 ≤ s) : lat (V.emb (𝒜.zeros v 0 a)) ≤ ball ((a - s) * t) ⊔ sub (V.emb (𝒜.zeros v x s)) := by
  have r : IsMonic Adm Q _ _ := .root (.adm x) q
  have o := IsOper.sub (R := Adm) .id (.cut (Width.len Q a))
  have h := le_image_sup (f := V.polys.rem (Fin v) _) (sub_rem_mem V (x := x) q) (lat (V.emb (𝒜.zeros v 0 a)))
  refine h.trans (sup_le_sup_right (le_trans ?_ (lowers_oper V (m := v) (r.rem.comp o) (fun i n => size_tail V e pos (by simp [size_X]) ..) (tendsto_tail p q))) _)
  refine Lin.Map.image_le_iff.2 fun y ⟨z, b⟩ => Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨y, b, ?_⟩)
  change y ∈ sub _ at z
  rw [V.models.zeros, Polys.kernel_eq_ker, ← Acts.cut, Acts.cut_eq, Hom.map_preimage, Lin.Map.mem_preimage, Lax.map_bot, Lin.Sub.mem_bot, Acts.rem, ← map_oper] at z
  simp only [Acts.rem, ← map_oper, sub_modByMonic]
  rw [Acts.oper_sub _ r.rem (r.rem.comp (.cut _)), Lin.Map.sub_apply, ← Acts.oper_rem_X_pow _ r.rem, Acts.rem, z]; simp

theorem exists_inverse {n} (h : Width.Ratio Q n a) : ∃ g : K.Map (Fin v) (Fin v), Lowers g (-((a + 2 * v) * t)) ∧
    (V.polys.mul _ fun i => (X - C x) ^ n i) * g = 1 ∧ g * (V.polys.mul _ fun i => (X - C x) ^ n i) = 1 := by
  have q : IsPoly Adm _ := (IsMonic.pow (.adm x) h).poly
  have r := V.radius_pos (2 * t)
  have l : V.radius (2 * t) < V.abs x := by simp [e, pos]
  obtain ⟨u, w, o, -, b⟩ := Bezout.pow (R := Adm) (.adm x) (.adm 0) (distinct_adm.2 (V.abs.pos_iff.1 (r.trans l))) (Width.short_of_ratio _ h) (Width.short_len Q v)
  have c (i p) : (X - C x) ^ n i * (u i * p) %ₘ X ^ (v * τ.N i) = p %ₘ X ^ (v * τ.N i) := modByMonic_eq_of_dvd_sub (monic_X_pow _) ⟨-w i * p, by
    have := b i; simp [Width.len_nat] at this; linear_combination p * this⟩
  have one : (V.polys.mul (Fin v) fun i => (X - C x) ^ n i * u i) = 1 :=
    (Acts.oper_congr_cut _ (.mul (q.mul o)) (.of_forall fun i p _ => by simpa [mul_assoc] using c i p)).trans (Acts.oper_id _)
  refine ⟨V.polys.mul _ u, ?_, Lin.Map.ext fun y => by simp [Acts.mul_mul _ q o, one], Lin.Map.ext fun y => by simp [Acts.mul_mul _ o q, mul_comm (u _), one]⟩
  rw [Acts.mul, Acts.oper_congr_cut _ (S := fun i p => u i * p %ₘ X ^ (v * τ.N i)) (.mul o) (by simp [cut_cut_eq])]
  refine lowers_oper V (a := fun i => -(t * n i) + -(2 * t * (v * τ.N i : ℕ))) ((IsOper.cut _).comp (.mul o)) (fun i k => ?_)
    (((h.add_const _).mul_const t).neg.congr fun i => by have := (τ.N_pos i).ne'; simp; field_simp; ring)
  have l₁ := l.le.trans (abs_le_one V e pos)
  have h₁ := gauss_mul_rem_le V.ultra 0 r (s := {()}) (b := fun _ => x) (f := u i * X ^ k) (e := v * τ.N i) (fun _ => n i) (by simpa)
  have h₂ := gauss_rem_le_div V.ultra 0 r (c := 0) (f := u i * X ^ k) (e := v * τ.N i) (by simp) (by simp) l₁ one_pos le_rfl
  have h₃ := (gauss_rem_le V.ultra 0 r (f := X ^ k) (e := v * τ.N i)).trans (gauss_le_gauss _ 0 _ (by simp) (by simp) l₁)
  simp only [map_zero, sub_zero, Finset.prod_singleton, c, map_pow, size_X, one_pow, gauss_root, zero_sub, V.abs.map_neg, max_eq_left l.le] at h₁ h₂ h₃
  rw [V.radius_add, V.radius_neg, V.radius_neg, ← V.radius_pow, ← V.radius_pow, ← div_eq_mul_inv]
  exact h₂.trans (by gcongr; rw [← one_div, le_div_iff₀' (pow_pos (V.radius_pos t) _), ← e]; linarith)

theorem mul_ball_le (p : 0 ≤ a) : (sub.onMap (V.polys.mul (Fin v) (Width.root Q x a))).image (ball 0) ≤ ball ((v - a) * t) ⊔ sub (V.emb (𝒜.zeros v x a)) := by
  have q : IsMonic Adm Q _ _ := .root (.adm x) p
  have small : Lowers ((V.polys.rem (Fin v) (Width.root Q x a)).comp (V.polys.mul _ (Width.root Q x a))) ((v - a) * t) := by
    have := lowers_oper V (m := v) (v := v) (q.rem.comp ((IsOper.cut (Width.len Q v)).comp (.mul q.poly))) (fun i n => by
      have := size_tail V e pos (size_root V e pos (Width.len Q a i) n).le (Width.len Q v i) (Width.len Q a i)
      rwa [sub_modByMonic, self_mul_modByMonic ((monic_X_sub_C x).pow _), zero_sub, AbsoluteValue.map_neg] at this) (tendsto_tail (t := t) v.cast_nonneg p)
    refine Eq.subst (motive := (Lowers · _)) (Lin.Map.ext fun y => ?_) this
    rw [Lin.Map.comp_apply, Acts.rem, Acts.mul, Acts.oper_oper_cut _ q.rem (.mul q.poly)]; simp only [Width.len_nat, Nat.card_fin]
  rw [Lowers, Hom.onMap_comp, Lin.Map.image_comp] at small
  exact (le_image_sup (sub_rem_mem V p) _).trans (sup_le_sup_right small _)

theorem mul_len_ideal (p : 0 ≤ ε) (l : o + ε ≤ v) {k : ℕ} {Γ Γ' Δ Z : F.Sub (Fin v)} (h : IsIdeal 𝒜 Γ) (z : 𝒜.zeros v x ε ≤ Z)
    (d : ∀ j ≤ k, (𝒜.mulBy v v x ε ^ j).image Γ' ≤ Δ) : k * len (lat (V.emb Γ)) (ball (o * t) ⊔ sub (V.emb Z)) ≤
      k * len (lat (V.emb Δ)) (ball (o * t) ⊔ sub (V.emb Z)) + (k * ε + 2 * v) * t * exc Γ Γ' := by
  have p : (0 : ℝ) ≤ ε := mod_cast p
  have q : IsMonic Adm Q _ _ := .root (.adm x) p
  let S := V.polys.mul (Fin v) (Width.root Q x ε)
  have r (j : ℕ) : Width.Ratio Q (fun i => j * Width.len Q ε i) (j * ε) := ((Width.ratio_len Q p).const_mul _).congr (by simp [mul_div_assoc])
  have pow (j : ℕ) : S ^ j = V.polys.mul _ fun i => (X - C x) ^ (j * Width.len Q ε i) := by
    induction j with
    | zero => simp
    | succ j h => ext1; rw [pow_succ, h, Lin.Map.mul_apply, Acts.mul_mul _ (IsMonic.pow (.adm x) (r j)).poly q.poly]; simp [add_mul, pow_add, Width.root]
  have inv (j) := pow j ▸ exists_inverse V (v := v) e pos (r j)
  obtain ⟨g, b, i, -⟩ := inv k
  obtain ⟨g', -, -, i'⟩ := inv 1
  have int : Lowers S 0 := integral_oper V (.mul q.poly) fun _ _ => (size_root V e pos ..).le
  have em : V.emb.toHom.onMap (𝒜.mulBy v v x ε) = S := onMap_mulBy V.models ..
  have main := mul_len_le (M := ball (o * t) ⊔ sub (V.emb Z)) (f := S) (k := k) (c := (k * ε + 2 * v) * t) (X := V.emb Γ) (Y := V.emb Γ') (Z := V.emb Δ)
    (Function.LeftInverse.injective (g := g') fun y => by simpa using congr($i' y)) int (by positivity)
    (by rw [← add_neg_cancel ((k * ε + 2 * v : ℝ) * t)]; grw [← b.le, ← Lin.Map.image_comp, ← Hom.onMap_comp, show (S ^ k).comp g = 1 from i]; simp)
    (by simpa only [Hom.map_image, em] using V.emb.mono (h x ε))
    fun j l => by have := V.emb.mono (d j l); rwa [Hom.map_image, ← Hom.onEnd_apply, map_pow, Hom.onEnd_apply, em] at this
  rw [← V.emb.excess_hom_eq]
  refine main ((Lin.Map.image_mono _ (lat_le_ball _)).trans ((mul_ball_le V e pos p).trans (sup_le_sup (ball_le_ball ?_) (sub.mono (V.emb.mono z)))))
    ((ball_within_ball _ _).trans_le le_sup_left)
  nlinarith

end RankTwoForms.Leaf.JetValueComparison
