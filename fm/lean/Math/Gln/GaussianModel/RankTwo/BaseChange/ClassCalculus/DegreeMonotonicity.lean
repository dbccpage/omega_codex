import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.HeightUniqueness
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.NefClasses
import Gln.GaussianModel.MaassForms.Variety.Cut.PoissonTaylor

noncomputable section
namespace RankTwoForms.Surf
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {X Z : Sys (Fun k)} {a d : Fin 2 → ℝ} {Λ v : ℝ}

private theorem hull_le_degrees (x : S.Fixed X) (h : (S.cls X).1 ≤ d) (p : ∀ i, 0 < a i) (l : ∏ i, a i ≤ Λ) :
    S.V.hull X a Λ ≤ ∏ i, a i + Λ / (∏ i, a i) * (∏ i, (a i + d i) - ∏ i, a i) := by
  obtain ⟨B, b⟩ := S.V.family.exists_box fun i => (p i).le
  have r := b.even.rational.mul x
  have q := Finset.prod_pos (s := .univ) fun i _ => p i
  have z := q.le.trans l
  rw [← S.V.hullAt_family, (Variety.modest x.isOver).hullAt_eq b p z, ← sub_le_iff_le_add']
  refine (Varieties.hull_sub_le r q l ((Varieties.price_hull_le_parameter₂ r.over q.le).antisymm ?_)).trans ?_
  · simpa only [b.hull_eq q.le, min_self] using (Varieties.covers_mul b.even.over x.over).hull_le r.over b.even.over q.le
  grw [Varieties.volume_eq_vol (.cls _), Cycles.vol_cls_le r]
  gcongr with i
  · exact fun _ _ => Varieties.deg_nonneg ..
  · rw [Varieties.deg_mul b.even.rational x, b.even.deg_eq, ← x.cls_fst]; exact add_le_add le_rfl (h i)

private theorem fixed_of_hull (x : X.Over S.V.const S.V.field)
    (h : ∀ a Λ, (∀ i, 0 < a i) → ∏ i, a i ≤ Λ → S.V.hull X a Λ ≤ ∏ i, a i + Λ / (∏ i, a i) * (∏ i, (a i + d i) - ∏ i, a i)) : S.Fixed X ∧ (S.cls X).1 ≤ d := by
  suffices ∀ i (Λ : ℕ), S.V.family.tilt (fun _ => X) i Λ ≤ d i from
    have ⟨r, l⟩ := (Variety.modest x).over.rational this; ⟨r, fun i => (Fixed.cls_fst r i).trans_le (l i)⟩
  intro i Λ
  have l := Λ.cast_nonneg (α := ℝ)
  refine ge_of_tendsto (f := fun u : ℝ => (1 + Λ / u) * d i) (by simpa using ((tendsto_id.const_div_atTop (Λ : ℝ)).const_add 1).mul_const (d i)) <|
    (eventually_gt_atTop (Λ : ℝ)).mono fun u big => ?_
  have p := l.trans_lt big
  have y := Norms.over_fill S.V.le S.rich x
  have le {a Λ} := (Change.refl S.V).hull_le_hull (a := a) (Λ := Λ) (.refl _) x y fun P o Λ l => by simpa using (Cut.hull_fill S.rich x.source o.source 1 l).le
  rw [Change.tilt_family, ← Norms.skew_self]
  refine (Norms.skew_mono _ _ l l le_rfl big.le).trans ?_
  rw [← Norms.skew_fill _ S.rich x l p.le]
  obtain ⟨A, e⟩ : ∃ A, X.fill S.V.const = sys ⊤ A := ⟨_, rfl⟩
  rw [e] at y le ⊢
  obtain ⟨-, f, r⟩ := Sys.over_sys.1 y
  rw [Norms.skew_sys _ S.V.field.top f, PHom.map_top, top_inf_eq, div_le_iff₀' r]
  refine le_of_tendsto_of_tendsto (g := fun b => exc ⊤ A * ((1 + Λ / u) * ((u + d i) * (1 + d (i + 1) / b) - u))) (S.tendsto_hull i f p l)
    (by simpa using (((((tendsto_id.const_div_atTop (d (i + 1))).const_add 1).const_mul (u + d i)).sub_const u).const_mul (1 + Λ / u)).const_mul (exc ⊤ A)) <|
    (eventually_gt_atTop 0).mono fun b z => ?_
  have w j : 0 < Function.update (fun _ => b) i u j := by rw [Function.update_apply]; positivity
  have e (d : Fin 2 → ℝ) : ∏ j, (Function.update (fun _ => b) i u j + d j) = (u + d i) * (b + d (i + 1)) := by fin_cases i <;> simp [mul_comm]
  have e' := e 0
  simp only [Pi.zero_apply, add_zero] at e'
  dsimp only
  grw [show 1 - rk A = exc ⊤ A by simp [excess_eq_rank_sub_rank_inf₂], le w (by positivity), h _ _ w (by rw [e']; gcongr; simp), e, e']
  exact le_of_eq (by field_simp; ring)

private theorem hull_le_dot {η : ℝ} (x : S.Fixed X) (p : 0 < η) (l : 0 ≤ Λ) :
    S.V.hull X (fun _ => η) Λ ≤ (dot (S.cls X) (S.cls X) / 2 + η * ((S.cls X).1 0 + (S.cls X).1 1) + η ^ 2 + Λ) / 2 := by
  obtain ⟨B, b⟩ := S.V.family.exists_box fun _ => p.le
  have h := Varieties.hull_pow_le (b.even.rational.mul x) l
  have z := (Varieties.Nef.cls (𝓕 := S.V.family) (B * fun _ => X)).vol_nonneg
  rw [← S.V.hullAt_family, (Variety.modest x.isOver).hullAt_eq b (fun _ => p) l, show _ + η ^ 2 = S.V.family.vol (S.V.family.cls (B * fun _ => X)) from ?_]
  · simp only [Fintype.card_fin, Nat.add_one_sub_one, pow_one, Varieties.volume_eq_vol (.cls _)] at h
    exact le_of_sq_le_sq (by linarith [sq_nonneg (S.V.family.vol (S.V.family.cls (B * fun _ => X)) - Λ)]) (by positivity)
  rw [dot_cls, Varieties.cls_mul b.even.rational x, b.cls_eq, Varieties.vol_eq_dot, ← Varieties.dot_apply]
  simp [Varieties.dot_comm (S.V.family.cls _) (S.V.family.ruling _), Varieties.dot_ruling, Varieties.degree_ruling, cls, degrees]; ring

variable {J : Type*} {K : J → Lin} [∀ j, Tensor (K j)] [∀ j, Complete (K j)] {𝒰 : Ultrafilter J} {T : ∀ j, Surf (K j)} {Y W : ∀ j, Sys (Fun (K j))}

variable (S T 𝒰 X Y) in
structure Below : Prop where
  isOver : X.Over S.V.const S.V.field
  fixed : ∀ᶠ j in 𝒰, (T j).Fixed (Y j)
  le {a : Fin 2 → ℝ} {Λ c : ℝ} : (∀ i, 0 < a i) → 0 ≤ Λ → (∀ᶠ j in 𝒰, (T j).V.hull (Y j) a Λ ≤ c) → S.V.hull X a Λ ≤ c

namespace Below

theorem degrees_le (h : S.Below X 𝒰 T Y) (b : ∀ᶠ j in 𝒰, ((T j).cls (Y j)).1 ≤ d) : S.Fixed X ∧ (S.cls X).1 ≤ d := fixed_of_hull h.isOver fun _ _ p l =>
  h.le p ((Finset.prod_nonneg fun i _ => (p i).le).trans l) ((h.fixed.and b).mono fun _ h => hull_le_degrees h.1 h.2 p l)

theorem degrees_le_lim (h : S.Below X 𝒰 T Y) (t : Tendsto (fun j => ((T j).cls (Y j)).1) 𝒰 (𝓝 d)) : S.Fixed X ∧ (S.cls X).1 ≤ d :=
  have k ε (e : 0 < ε) := h.degrees_le (d := fun i => d i + ε) (eventually_all.2 fun i => (tendsto_pi_nhds.1 t i).eventually_le_const (lt_add_of_pos_right _ e))
  ⟨(k 1 one_pos).1, fun i => le_of_forall_pos_le_add fun ε e => (k ε e).2 i⟩

theorem sq_le (h : ∀ m : ℕ, S.Below (X ^ m) 𝒰 T (Y ^ m)) (b : ∀ᶠ j in 𝒰, ((T j).cls (Y j)).1 ≤ d) (l : ∀ᶠ j in 𝒰, dot ((T j).cls (Y j)) ((T j).cls (Y j)) ≤ v) :
    dot (S.cls X) (S.cls X) ≤ v := le_of_forall_pos_le_add fun ε e => by
  have z := div_nonneg ((nef_cls (S := S) X).dot_nonneg (nef_cls X)) zero_le_two
  have vol : S.V.family.HasVolume (fun _ => X) (dot (S.cls X) (S.cls X) / 2) := by simpa [dot_cls, sq] using S.V.family.isInter.volume (degrees_le (X := X) (by simpa using h 1) b).1
  obtain ⟨η, k, p : 0 < η, small⟩ := ((vol _ z (ε / 8) (by positivity)).and (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds
    ((Continuous.tendsto' (f := fun η : ℝ => η * (d 0 + d 1) + η ^ 2) (by fun_prop) 0 0 (by simp)).eventually_le_const (u := ε / 4) (by positivity))))).exists
  obtain ⟨m, k, m0⟩ := (k.and (eventually_gt_atTop 0)).exists
  rw [Pi.pow_def, S.V.hullAt_family, Fintype.card_fin, min_self] at k
  generalize dot (S.cls X) (S.cls X) = w at z k
  have := (h m).le (a := fun _ => η * m) (Λ := w / 2 * m ^ 2) (c := (v / 2 + ε / 4 + w / 2) / 2 * m ^ 2) (fun _ => by positivity) (by positivity) <| by
    filter_upwards [(h 1).fixed, b, l] with j y b l
    rw [pow_one] at y
    refine (hull_le_dot (y.pow m) (by positivity) (by positivity)).trans ?_
    simp only [cls_pow y, dot_smul_left, dot_smul_right, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    grw [l, b 0, b 1, ← small]; linarith
  linarith [(abs_le.1 k).1, (div_le_iff₀ (by positivity)).2 this]

theorem add_sq_le (h : ∀ m : ℕ, S.Below (X ^ m) 𝒰 T (Y ^ m)) (p : 0 ≤ a) (b : ∀ᶠ j in 𝒰, ((T j).cls (Y j)).1 ≤ d)
    (l : ∀ᶠ j in 𝒰, letI ξ : (T j).SystemClass₂ := (a, 0) + (T j).cls (Y j); dot ξ ξ ≤ v) : letI ξ : S.SystemClass₂ := (a, 0) + S.cls X; dot ξ ξ ≤ v := by
  obtain ⟨c, -, t⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝒰.map fun j => ((T j).cls (Y j)).1) (b.mono fun j b => show _ ∈ Set.Icc 0 d from ⟨(nef_cls _).fst_nonneg, b⟩)
  have k := (degrees_le_lim (X := X) (by simpa using h 1) t).2
  replace t i := (tendsto_pi_nhds.1 t i).const_mul (a (i + 1))
  simp only [dot_add_left, dot_add_right, dot_rulings_left, dot_rulings_right] at l ⊢
  refine le_of_forall_pos_le_add fun ε e => ?_
  have := sq_le (v := v - 2 * (a 0 * a 1 + a 0 * c 1 + a 1 * c 0) + ε) h b <| by
    filter_upwards [l, ((t 0).add (t 1)).eventually_const_le (sub_lt_self _ (half_pos e))] with j l k
    simp at k l; linarith
  simp; linarith [mul_le_mul_of_nonneg_left (k 0) (p 1), mul_le_mul_of_nonneg_left (k 1) (p 0)]

theorem sum_sq_le {α : Type} [Fintype α] {X : α → Sys (Fun k)} {Y : α → ∀ j, Sys (Fun (K j))} {c : α → ℝ} (M : Submonoid (Sys (Fun k) × ∀ j, Sys (Fun (K j))))
    (h : ∀ p ∈ M, S.Below p.1 𝒰 T p.2) (mem : ∀ i, (X i, Y i) ∈ M) (c0 : 0 ≤ c) (p : 0 ≤ a) (b : ∀ i, ∀ᶠ j in 𝒰, ((T j).cls (Y i j)).1 ≤ d)
    (l : ∀ᶠ j in 𝒰, letI ξ : (T j).SystemClass₂ := (a, 0) + ∑ i, c i • (T j).cls (Y i j); dot ξ ξ ≤ v) : letI ξ : S.SystemClass₂ := (a, 0) + ∑ i, c i • S.cls (X i); dot ξ ξ ≤ v := by
  have t := (tendsto_finsetSum .univ fun i _ => (tendsto_nat_floor_mul_div_atTop (c0 i)).smul_const (S.cls (X i))).const_add (a, 0)
  refine le_of_tendsto (t.dot t) ((eventually_gt_atTop 0).mono fun u z => ?_)
  have x i : S.Fixed (X i) := ((h _ (mem i)).degrees_le (b i)).1
  have y : ∀ᶠ j in 𝒰, ∀ i, (T j).Fixed (Y i j) := eventually_all.2 fun i => (h _ (mem i)).fixed
  have e {k : Lin} [Tensor k] [Complete k] {S : Surf k} {X : α → _} (x : ∀ i, S.Fixed (X i)) : S.cls (∏ i, X i ^ ⌊c i * u⌋₊) = ∑ i, (⌊c i * u⌋₊ : ℝ) • S.cls (X i) := by
    simp only [cls_prod fun i _ => (x i).pow _, cls_pow (x _)]
  have f {k : Lin} [Tensor k] [Complete k] {S : Surf k} {X : α → _} (x : ∀ i, S.Fixed (X i)) :
      (u • a, 0) + S.cls (∏ i, X i ^ ⌊c i * u⌋₊) = u • ((a, 0) + ∑ i, (⌊c i * u⌋₊ / u) • S.cls (X i)) := by
    simp [e x, Finset.smul_sum, smul_smul, mul_div_cancel₀ _ z.ne']
  have := add_sq_le (S := S) (𝒰 := 𝒰) (T := T) (X := ∏ i, X i ^ ⌊c i * u⌋₊) (Y := fun j => ∏ i, Y i j ^ ⌊c i * u⌋₊) (d := ∑ i, (⌊c i * u⌋₊ : ℝ) • d) (v := u * (u * v))
    (fun m => by simpa [Prod.fst_prod, Prod.snd_prod, Finset.prod_fn] using h _ (pow_mem (prod_mem (t := .univ) fun i _ => pow_mem (mem i) ⌊c i * u⌋₊) m))
    (smul_nonneg z.le p) ?_ ?_
  · simpa only [f x, dot_smul_left, dot_smul_right, mul_le_mul_iff_right₀ z]
  · filter_upwards [y, eventually_all.2 b] with j y b
    rw [e y, Prod.fst_sum]
    exact Finset.sum_le_sum fun i _ => smul_le_smul_of_nonneg_left (b i) (Nat.cast_nonneg _)
  filter_upwards [y, l] with j y l
  simp only [f y, dot_smul_left, dot_smul_right, mul_le_mul_iff_right₀ z]
  have n : Nef (∑ i, (⌊c i * u⌋₊ / u) • (T j).cls (Y i j)) := .sum fun i _ => (nef_cls _).smul (by positivity)
  have n' : Nef (∑ i, (c i - ⌊c i * u⌋₊ / u) • (T j).cls (Y i j)) :=
    .sum fun i _ => (nef_cls _).smul (sub_nonneg.2 ((div_le_iff₀ z).2 (Nat.floor_le (mul_nonneg (c0 i) z.le))))
  simp only [sub_smul, Finset.sum_sub_distrib] at n'
  generalize ∑ i, (⌊c i * u⌋₊ / u) • (T j).cls (Y i j) = β, ∑ i, c i • (T j).cls (Y i j) = γ at n n' l
  have h₁ := ((n.add n).add n').dot_nonneg n'
  have h₂ := add_nonneg (mul_nonneg (p 0) (n'.fst_nonneg 1)) (mul_nonneg (p 1) (n'.fst_nonneg 0))
  simp [dot_comm γ β] at h₁ h₂ l ⊢; linarith

theorem dot_le (M : Submonoid (Sys (Fun k) × ∀ j, Sys (Fun (K j)))) (h : ∀ p ∈ M, S.Below p.1 𝒰 T p.2) (x : (X, Y) ∈ M) (z : (Z, W) ∈ M)
    (b : ∀ᶠ j in 𝒰, ((T j).cls (Y j)).1 ≤ d) (w : ∀ᶠ j in 𝒰, ((T j).cls (W j)).1 ≤ a ∧ dot ((T j).cls (W j)) ((T j).cls (W j)) ≤ dot (S.cls Z) (S.cls Z))
    (l : ∀ᶠ j in 𝒰, dot ((T j).cls (W j)) ((T j).cls (Y j)) ≤ v) : dot (S.cls Z) (S.cls X) ≤ v := Degree.le_of_small (fun t => v + t * (d 0 * d 1)) fun t p => by
  have := sum_sq_le (X := ![Z, X]) (Y := ![W, Y]) (c := ![1, t]) (d := a ⊔ d) (v := dot (S.cls Z) (S.cls Z) + 2 * t * (v + t * (d 0 * d 1))) M h (by simp [x, z])
    (by simp [Pi.le_def, p.le]) le_rfl (Fin.forall_fin_two.2 ⟨w.mono fun _ h => le_sup_of_le_left h.1, b.mono fun _ => le_sup_of_le_right⟩) ?_
  · simp [dot_comm (S.cls X) (S.cls Z)] at this
    exact le_of_mul_le_mul_left (by linarith [mul_nonneg (sq_nonneg t) ((nef_cls (S := S) X).dot_nonneg (nef_cls X))]) p
  filter_upwards [b, w, l] with j b w l
  have n := nef_cls (S := T j) (Y j)
  have : dot ((T j).cls (Y j)) ((T j).cls (Y j)) ≤ 2 * (d 0 * d 1) := by
    linarith [dot_self ((T j).cls (Y j)), sq_nonneg ‖((T j).cls (Y j)).2‖, mul_le_mul (b 0) (b 1) (n.fst_nonneg 1) ((n.fst_nonneg 0).trans (b 0))]
  simp [dot_comm ((T j).cls (Y j)) ((T j).cls (W j))]
  linarith [w.2, mul_le_mul_of_nonneg_left l p.le, mul_le_mul_of_nonneg_left this (sq_nonneg t)]

end Below
end RankTwoForms.Surf
