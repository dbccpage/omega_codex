import Gln.GaussianModel.SteinbergForms.Canonical.Langton.VandermondeCode
import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.InfiniteComplexes
import Mathlib.Algebra.Group.ForwardDiff

noncomputable section
namespace SteinbergForms.Canonical.Langton
open CategoryTheory Round Cx Theory Filter Topology Finset
open scoped NNReal Nat

variable {σ : Type} {𝔅 : Bundles σ} {F G : Cx 𝔅} {K : Theory 𝔅} {w t μ : ℝ} {N : ℝ≥0} {z : Sec 𝔅 1 1} {e : ℕ}

def cuts (K : Theory 𝔅) (s : Sec 𝔅 w N) : ℕ → Theory 𝔅
  | 0 => K
  | r + 1 => (cuts K s r).cut s

theorem cuts_tensor (s : Sec 𝔅 w N) (Z r) : cuts (K.tensor Z) s r = (cuts K s r).tensor Z := by induction r <;> simp [cuts, *]
@[simp] theorem cuts_tw (s : Sec 𝔅 w N) (j t r) : cuts (K.tw j t) s r = (cuts K s r).tw j t := cuts_tensor ..

theorem cuts_cut {w' N'} (s : Sec 𝔅 w N) (t : Sec 𝔅 w' N') : ∀ r, cuts (K.cut t) s r = (cuts K s r).cut t
  | 0 => rfl
  | r + 1 => by rw [cuts, cuts_cut, cut_comm, cuts]

def Up (K : Theory 𝔅) (F : Cx 𝔅) : Prop := ∀ j > 0, ∀ t ≥ 0, (K.tw j t).h F ≤ 0

theorem Up.mono {j u} (h : Up (K.tw j t) F) (l : t ≤ u) : Up (K.tw j u) F := fun k a v b => by simpa using h k a (u + v - t) (by linarith)

theorem Up.cuts (h : Up K F) (s : Sec 𝔅 w 1) (p : 0 ≤ w) : ∀ r, Up (cuts K s r) F
  | 0 => h
  | r + 1 => fun _ a _ b => (h_cut_le ..).trans (add_nonpos (h.cuts s p r _ (by omega) _ b) (h.cuts s p r _ a _ (add_nonneg b p)))

theorem Up.cone (h : Up K F) (f : F ⟶ G) : K.h (cone f) ≤ K.ρ (toMappingCone f) := (h_cone_le K f).trans (add_le_of_nonpos_right (h 1 one_pos 0 le_rfl))

theorem choose_le (g : F ⟶ G) (u : Up K F) (a : ∀ t : ℕ, ((cuts K z (e + 1)).tw 0 t).h F ≤ 0) (b : ∀ t : ℕ, μ ≤ ((cuts K z e).tw 0 t).ρ g) (t k : ℕ) :
    t.choose e * μ ≤ (K.tw 0 t).rank g (z.pow k) := by
  induction e generalizing K t k with
  | zero =>
    have := (K.tw 0 t).corank_pow g z le_rfl le_rfl k fun j _ => by
      grw [← Category.id_comp g, corank_comp, ← a (t + j), cuts, ← tw_cut, h_cut, ← nullity_nonneg]; simp [cuts]
    simpa using (b (t + k)).trans (by simpa [corank, cuts] using this)
  | succ e r =>
    replace r := @r (K.cut z) (u.cuts z zero_le_one 1) (by simpa only [cuts_cut, cuts] using a) (by simpa only [cuts_cut, cuts] using b)
    induction t generalizing k with
    | zero => simpa using rank_nonneg ..
    | succ t s =>
      have x := (K.tw 0 t).cut_comp (𝟙 _) (g ⊡ (z.pow k).x) z
      have y : (K.tw 1 t).ρ (𝟙 F) = 0 := (u 1 one_pos t t.cast_nonneg).antisymm (by simp)
      grw [nullity, ← rank_nonneg, Category.id_comp, ← tensor_id, ρ_source] at x
      grw [Nat.choose_succ_succ', Nat.cast_add, add_mul, r t k, s (k + 1), Sec.pow_succ, rank_mul, Theory.rank, ← tw_cut, x]
      simp [y, corank, ← add_div, Theory.rank.eq_1 _ g]

theorem tendsto_choose {n : ℕ → ℕ} (h : Tendsto (fun T => (n T / T : ℝ)) atTop (𝓝 t)) : ∀ j, Tendsto (fun T => ((n T).choose j / T ^ j : ℝ)) atTop (𝓝 (t ^ j / j !))
  | 0 => by simp
  | j + 1 => by
    convert ((tendsto_choose h j).mul (h.sub (tendsto_const_div_atTop_nhds_zero_nat (j : ℝ)))).div_const (j + 1) using 2 with T
    · have := Nat.add_one_mul_choose_eq (n T) j
      rw [Nat.choose_succ_succ'] at this; rify at this
      rw [eq_div_iff (by positivity)]; linear_combination -this / T ^ (j + 1)
    · simp [Nat.factorial_succ, pow_succ]; field_simp

theorem tendsto_lower {j} (l : j < e) {f : ℕ → ℝ} (h : Tendsto (fun T => f T / T ^ j) atTop (𝓝 t)) : Tendsto (fun T => f T / T ^ e) atTop (𝓝 0) :=
  (h.div_atTop ((tendsto_pow_atTop (n := e - j) (by omega)).comp tendsto_natCast_atTop_atTop)).congr (by simp [div_div, ← pow_add, l.le])

theorem tendsto_scale (k a : ℕ) : Tendsto (fun T => ((k * T - a : ℕ) / T : ℝ)) atTop (𝓝 k) := by
  obtain rfl | p := k.eq_zero_or_pos; simp
  refine (sub_zero (k : ℝ) ▸ (tendsto_const_div_atTop_nhds_zero_nat (a : ℝ)).const_sub (k : ℝ) : Tendsto _ _ (𝓝 (k : ℝ))).congr' ((eventually_gt_atTop a).mono fun T l => ?_)
  simp [show a ≤ k * T by nlinarith, sub_div, l.ne_bot, show T ≠ 0 by omega]

theorem dimension_le (n : Nil z (e + 2) K) (u : Up K F) {C} (h : ∀ t : ℕ, (K.tw 0 t).h F ≤ C * (t + 1) ^ e) (s : ℕ) : ((cuts K z (e + 1)).tw 0 s).h F ≤ 0 := by
  have o : ∀ r {K}, Nil z r K → Nil z 0 (cuts K z r) := Nat.rec id fun r h K n => by simpa only [cuts_cut, cuts] using h (K := K.cut z) n
  replace o (j t) := (o _ n).tw j t F
  have := choose_le (z := z) (e := e + 1) (μ := ((cuts K z (e + 1)).tw 0 s).h F) (𝟙 F) (Up.mono (j := 0) (by simpa using u) s.cast_nonneg) (by simpa using fun _ => o ..) fun t => by
    induction t with
    | zero => simp
    | succ t r => have := (((cuts K z (e + 1)).tw 0 (s + t)).tri_cut z).fst.ρ_le (𝟙 F); have y := o (-1) (s + t); rw [cuts] at y; simp [add_assoc] at this r ⊢; linarith
  have c : 0 ≤ C := by simpa using (nonneg ..).trans (h 0)
  refine nonpos_of_mul_nonpos_right (le_of_tendsto_of_tendsto ((tendsto_choose (tendsto_scale 1 0) (e + 1)).mul_const _)
    (tendsto_const_div_atTop_nhds_zero_nat (C * 2 ^ e)) ((eventually_gt_atTop s).mono fun t l => ?_)) (by positivity)
  have p : (s + 1 : ℝ) ≤ t := mod_cast l
  have q : (0 : ℝ) < t := by linarith
  dsimp only; grw [one_mul, Nat.sub_zero, div_mul_eq_mul_div, this t 0, rank_pow_zero, tw_tw, ← Nat.cast_add, add_zero, ← Theory.h, h,
    show ((s + t : ℕ) + 1 : ℝ) ≤ 2 * t by push_cast; linarith, mul_pow, pow_succ]; field_simp; rfl

variable (z) in
def Majorant (K : Theory 𝔅) (F : Cx 𝔅) (a : ℕ) (p : ℕ → ℕ → ℝ) : Prop := (∀ r t, p r (t + 1) = p r t + p (r + 1) t) ∧ ∀ t ≥ a, ∀ r, ((cuts K z r).tw 0 t).h F ≤ p r t

variable (z) in
abbrev power (T : ℕ) : Sec 𝔅 T 1 := ⟨(z.pow T).x, (z.pow T).source, by simpa using (z.pow T).target, by simpa using (z.pow T).ratio⟩

theorem Majorant.cut {a p} (h : Majorant z K F a p) (T : ℕ) : Majorant z (K.cut (z.pow T)) F a fun r t => p r (t + T) - p r t := by
  refine ⟨fun r t => by simp only [add_right_comm t 1, h.1]; ring, fun t l r => ?_⟩
  rw [cuts_cut, ← tw_cut]
  induction T with
  | zero => rw [h_cut, corank_pow_zero, nullity_pow_zero]; simp
  | succ T s => grw [Sec.pow_succ, h_cut_mul, s]; simpa [← add_assoc, h.1, add_sub_right_comm, cuts] using h.2 (t + T) (by omega) (r + 1)

theorem exists_majorant {a : ℕ} (h : ∀ r > e, ((cuts K z r).tw 0 a).h F = 0) (r : ℕ) : ∃ p : ℕ → _, (∀ T, Majorant z (cuts K (power z T) r) F a (p T)) ∧
    ∀ k : ℕ, Tendsto (fun T => p T 0 (k * T) / T ^ e) atTop (𝓝 (((cuts K z e).tw 0 a).h F / e ! * (fwdDiff 1)^[r] (· ^ e) (k : ℝ))) := by
  induction r with
  | succ r s =>
    obtain ⟨p, x, y⟩ := s
    exact ⟨_, fun T => (x T).cut T, fun k => by simpa [Function.iterate_succ_apply', -Function.iterate_succ, fwdDiff, mul_sub, sub_div, add_mul] using (y (k + 1)).sub (y k)⟩
  | zero =>
    let p r (t : ℕ) := ∑ j ∈ range (e + 1), ((cuts K z (r + j)).tw 0 a).h F * t.choose j
    have d r t : p r (t + 1) = p r t + p (r + 1) t := by
      dsimp only [p]; rw [sum_range_succ', sum_range_succ', sum_range_succ, h (r + 1 + e) (by omega)]
      simp [Nat.choose_succ_succ', mul_add, sum_add_distrib, add_assoc, add_comm 1]; ring
    have m (t) (l : a ≤ t) (r) : ((cuts K z r).tw 0 t).h F ≤ p r t := by
      induction t, l using Nat.le_induction generalizing r with
      | base => dsimp only [p]; grw [← single_le_sum (a := 0) (fun _ _ => mul_nonneg (by simp) (by simp)) (by simp)]; simp
      | succ t _ s => grw [d, ← s, ← s]; simpa [cuts, add_comm] using (((cuts K z r).tw 0 t).tri_cut z).snd.ρ_le (𝟙 F)
    refine ⟨fun _ => p, fun _ => ⟨d, m⟩, fun k => ?_⟩
    have c := tendsto_choose (tendsto_scale k 0)
    convert (tendsto_finsetSum _ fun j m => (tendsto_lower (mem_range.1 m) (c j)).const_mul (((cuts K z j).tw 0 a).h F)).add ((c e).const_mul (((cuts K z e).tw 0 a).h F)) using 2
    · simp [p, sum_range_succ, add_div, sum_div, mul_div_assoc]; rfl
    · simp; ring

theorem exists_growth {S : Set (Part F)} (ne : S.Nonempty) {a : ℕ} (u : Up (K.tw 0 a) F) (dim : ∀ t ≥ a, ((cuts K z (e + 1)).tw 0 t).h F ≤ 0)
    (born : ∀ p ∈ S, ∃ t : ℕ, Up (K.tw 0 t) p.X) {c : ℝ} (pos : 0 < c) (big : ∀ p ∈ S, ∃ᶠ t : ℕ in atTop, c ≤ (K.tw 0 t).ρ (toMappingCone p.b) / t ^ e) :
    ∃ μ > 0, ∀ (n : ℕ), ∀ ε > 0, ∃ p ∈ S, ∀ᶠ T : ℕ in atTop, ∀ x ∈ Icc 1 n ×ˢ Iic n, ∀ q ∈ S, p ≤ q → μ * x.1 ^ e - ε ≤ (K.tw 0 (x.1 * T)).ρ (toMappingCone q.b) / T ^ e ∧
      ((cuts K (power z T) x.2).tw 0 (x.1 * T)).ρ (toMappingCone q.b) / T ^ e ≤ μ * (fwdDiff 1)^[x.2] (· ^ e) (x.1 : ℝ) + ε := by
  let m (p : Part F) (t : ℕ) := ((cuts K z e).tw 0 (a + t)).ρ (toMappingCone p.b)
  have anti p : Antitone (m p) := antitone_nat_of_succ_le fun t => by
    have := dim (a + t) (by omega)
    grw [cuts, ← tw_cut, h_cut, ← nullity_nonneg, ← corank_comp _ _ (toMappingCone p.b), corank, rank_le_source] at this; simpa [m, add_assoc] using this
  have all : ∀ r > e, ∀ t ≥ a, ((cuts K z r).tw 0 t).h F ≤ 0 := Nat.le_induction dim fun r _ h t l => (h_cut_le ..).trans
    (add_nonpos (by simpa using (u.mono (Nat.cast_le.2 l)).cuts z zero_le_one r 1 one_pos 0 le_rfl) (by simpa using h (t + 1) (by omega)))
  have := ne.to_subtype
  obtain ⟨μ, lb, inf⟩ : ∃ μ, (∀ p ∈ S, ∀ t, μ ≤ m p t) ∧ ∀ ν > μ, ∃ x : S × ℕ, m x.1 x.2 < ν :=
    ⟨⨅ x : S × ℕ, m x.1 x.2, fun p h t => ciInf_le (f := fun x : S × ℕ => m x.1 x.2) ⟨0, by simp [m, mem_lowerBounds]; grind [nonneg]⟩ (⟨p, h⟩, t), fun _ => exists_lt_of_ciInf_lt⟩
  have up {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝 (μ / e !), P x) : ∃ p ∈ S, ∃ ν, P ν ∧ ∀ r, ∀ k : ℕ, 0 < k → ∀ y > ν * (fwdDiff 1)^[r] (· ^ e) (k : ℝ),
      ∀ᶠ T : ℕ in atTop, ((cuts K (power z T) r).tw 0 (k * T)).ρ (toMappingCone p.b) / T ^ e < y := by
    obtain ⟨ν, l, h⟩ := exists_Ico_subset_of_mem_nhds ((tendsto_id.div_const _).eventually h) (exists_gt _)
    obtain ⟨⟨⟨p, s⟩, t⟩, l⟩ := inf ν l
    obtain ⟨b, v⟩ := born p s
    have eq r : ((cuts K z r).tw 0 (a + (t + b) : ℕ)).h (cone p.b) = _ := le_antisymm
      (Up.cone (cuts_tw z .. ▸ (v.mono (by gcongr; omega)).cuts z zero_le_one r) _) (le_target ..)
    refine ⟨p, s, _, h ⟨lb p s (t + b), (anti p le_self_add).trans_lt l⟩, fun r k o y w => ?_⟩
    obtain ⟨q, x, lim⟩ := exists_majorant (fun r l => (eq r).trans (((le_source ..).trans (all r l _ (by omega))).antisymm (by simp))) r
    rw [eq, Nat.cast_add] at lim
    filter_upwards [(lim k).eventually_lt_const w, eventually_ge_atTop (a + (t + b))] with T f g
    refine lt_of_le_of_lt ?_ f
    grw [← (x T).2 _ (by nlinarith), le_target]; simp [cuts]
  refine ⟨μ / e !, pos.trans_le (le_of_not_gt fun l => ?_), fun n ε o => ?_⟩
  · obtain ⟨p, s, ν, l, h⟩ := up (eventually_lt_nhds l)
    exact big p s (by simpa only [cuts, Nat.cast_one, one_mul, not_le] using h 0 1 one_pos c (by simpa))
  obtain ⟨p, s, ν, l, h⟩ := up ((Icc 1 n ×ˢ Iic n).eventually_all.2 fun x _ =>
    (tendsto_id.mul_const ((fwdDiff 1)^[x.2] (· ^ e) (x.1 : ℝ))).eventually_lt_const (lt_add_of_pos_right _ o))
  refine ⟨p, s, (Finset.eventually_all _).2 fun x w => ?_⟩
  have k := (mem_Icc.1 (mem_product.1 w).1).1
  filter_upwards [h _ _ k _ (l x w), eventually_ge_atTop a, ((tendsto_choose (tendsto_scale x.1 a) e).mul_const μ).eventually_const_le (sub_lt_self _ o)] with T f g i q s le
  constructor
  · have := choose_le (z := z) (e := e) (μ := μ) (toMappingCone q.b) u (fun t => by simpa using dim (a + t)) (by simpa using lb q s) (x.1 * T - a) 0
    grw [div_mul_comm, i, div_mul_eq_mul_div, this]; simp [show a ≤ x.1 * T by nlinarith]
  · grw [← f]; gcongr
    generalize tw _ _ _ = L; linarith [L.exact (exact_cokernel₂ p.b), L.exact (exact_cokernel₂ q.b), Part.ρ_le le L]

theorem exists_row (s : Sec 𝔅 w 1) : ∀ r : ℕ, ∃ (X Y : Cx 𝔅) (u : X ⟶ Y), X.Pure (fun _ => r * w - w) 0 ∧ Y.Pure (fun _ => r * w) 0 ∧ 0 < Fintype.card Y.ι ∧
    Fintype.card X.ι = r * Fintype.card Y.ι ∧ ∀ {K m}, Nil s r K → 0 ≤ m → (∀ j < r, ∀ k < r, ((cuts K s j).tw 1 (k * w)).nullity (𝟙 𝔅.unit) s ≤ m) →
      K.ρ (toMappingCone u) ≤ Fintype.card Y.ι * (r ^ 2 * m)
  | 0 => ⟨_, 𝔅.unit, 0, pure_free _ Empty 0, by simpa using! pure_unit, by simp, by simp, fun n _ _ => by simpa using (le_source ..).trans (n _)⟩
  | r + 1 => by
    obtain ⟨X, Y, u, pX, pY, cY, cX, h⟩ := exists_row s r
    have x : Pure _ (fun _ => (r + 1 : ℕ) * w - w) 0 := s.target.tensor pX (by ext; simp; ring)
    have y : Pure _ (fun _ => (r + 1 : ℕ) * w - w) 0 := s.source.tensor pY (by ext; simp; ring)
    refine ⟨_, _, desc (𝟙 s.B ⊡ u) (s.x ⊡ 𝟙 Y), ⟨Sum.rec x.1 y.1, Sum.rec x.2 y.2⟩, s.target.tensor pY (by ext; simp; ring), by simp [cY, Fintype.card_pos],
      by simp [show Fintype.card s.A.ι = Fintype.card s.B.ι by simpa using s.ratio, cX]; ring, fun {K m} n p b => ?_⟩
    have v := null_desc (exact_cokernel₂ (desc (𝟙 s.B ⊡ u) (s.x ⊡ 𝟙 Y))).null
    have a := K.snake ((exact_cokernel₂ s.x).tensor Y) (𝟙 _ ⊡ u) (𝟙 _) (toMappingCone (desc (𝟙 s.B ⊡ u) (s.x ⊡ 𝟙 Y)))
    have c := sylvester K (toMappingCone s.x ⊡ 𝟙 X) (𝟙 _ ⊡ u)
    have d := h (Cuts.refl n) p fun j _ k _ => cuts_cut s s j ▸ b (j + 1) (by omega) k (by omega)
    have e := (K.tensor (cone s.x)).exact (exact_cokernel₂ u)
    have f : (K.tensor X).h (cone s.x) - (K.tensor X).ρ (toMappingCone s.x) ≤ Fintype.card X.ι * (Fintype.card s.B.ι * m) := by
      obtain _ | r := r; simp [K.tensor_pure pX, cX]
      have (L : Theory 𝔅) : L.h (cone s.x) - L.ρ (toMappingCone s.x) = Fintype.card s.B.ι * (L.tw 1 0).nullity (𝟙 𝔅.unit) s := by
        rw [nullity, mul_sub, ← ρ_source, ← ρ_sec, h_cone, ← L.exact (exact_cokernel₂ s.x)]; simp only [Theory.comm _ (𝟙 𝔅.unit), Theory.unit]; ring
      grw [K.tensor_time pX, Theory.h, smul_ρ, smul_ρ, ← mul_sub, this, ← b 0 (by simp) r (by omega)]; simp [cuts, add_mul]
    have t := K.le_target (toMappingCone s.x ⊡ 𝟙 Y)
    rw [Theory.cut, smul_ρ, NNReal.coe_inv, inv_mul_le_iff₀ (by simp [Fintype.card_pos])] at d
    simp only [Category.id_comp, Category.comp_id, K.of_null v.1, K.of_null v.2, tensor_comp, Theory.h, tensor_ρ, K.comm _ (𝟙 (cone s.x)), cX] at a c d e f t
    push_cast [tensor_id, Fintype.card_prod] at d e f ⊢
    linarith only [a, c, d, e, f, t, show 0 ≤ Fintype.card s.B.ι * (Fintype.card Y.ι * ((r + 1) * m)) by positivity]

theorem ρ_le_earlier {s : Sec 𝔅 w 1} {r m} (n : Nil s (r + 1) K) (p : 0 ≤ m) (h : ∀ j ≤ r, ∀ k ≤ r, ((cuts K s j).tw 1 (k * w)).nullity (𝟙 F) s ≤ m) (g : F ⟶ G) :
    (K.tw 0 (r * w + w)).ρ g ≤ (r + 1) * (K.tw 0 (r * w)).ρ g + (r + 1) ^ 2 * m := by
  obtain ⟨X, Y, u, pX, pY, cY, cX, b⟩ := exists_row s (r + 1)
  replace b := b (n.tensor F) p fun j _ k _ => le_of_eq_of_le (by
    rw [cuts_tensor, ← tw_tensor]; simp only [nullity, Theory.rank, Theory.comm _ (𝟙 𝔅.unit) s.x, Theory.unit]
    rw [tensor_ρ, tensor_ρ, Theory.comm, Theory.unit, Theory.comm]) (h j (by omega) k (by omega))
  have a := sylvester K (𝟙 F ⊡ u) (g ⊡ 𝟙 Y)
  have c := (K.tensor F).exact (exact_cokernel₂ u)
  rw [Theory.h, tensor_ρ _ _ u, tensor_ρ _ _ (𝟙 Y), K.comm u, K.comm (𝟙 Y), tensor_id] at c
  grw [tensor_comp, Category.id_comp, le_tensor_source _ g (_ ≫ _), ← tensor_ρ _ Y, K.tensor_time pX, K.tensor_time pY] at a
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 cY)
  simp [cX, add_mul] at a b; linarith

end SteinbergForms.Canonical.Langton
