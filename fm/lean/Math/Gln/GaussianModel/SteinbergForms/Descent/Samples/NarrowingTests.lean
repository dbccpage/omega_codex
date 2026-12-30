import Gln.GaussianModel.SteinbergForms.Descent.Samples.NarrowComplex
import Gln.GaussianModel.SteinbergForms.Descent.Samples.FactorTest

noncomputable section

namespace SteinbergForms.Descent.Sample
open GaussianFoundations GaussianFoundations.Galois Maass SteinbergRankThree.Picard.Slices Angles Angle Angle.Form Filter Topology Real Finset MeasureTheory

variable {Ω : Lin} [Tensor Ω] {I : Type} [DecidableEq I] [Fintype I] {ν : Type*} {l : Filter ν} {c η : ν → ℝ}

theorem hasSum_deg {X : Type*} [Triangles X] (σ : Angles X) (E) : HasSum (fun m : ℤ => (-1) ^ m * deg σ E m) (σ.Z E).re := by
  have lo : Tendsto (fun m : ℤ => m * π - π / 2) atBot atBot := ((tendsto_intCast_atBot_iff.2 tendsto_id).atBot_mul_const pi_pos).atBot_add tendsto_const_nhds
  have hi : Tendsto (fun m : ℤ => m * π - π / 2) atTop atTop := (tendsto_intCast_atTop_atTop.atTop_mul_const pi_pos).atTop_add tendsto_const_nhds
  obtain ⟨a, ha⟩ := eventually_atBot.1 (lo.eventually ((σ.h_atBot E).and (σ.χ_atBot E)))
  obtain ⟨b, hb⟩ := eventually_atTop.1 ((eventually_ge_atTop a).and (hi.eventually ((σ.h_atTop E).and (σ.χ_atTop E))))
  have key (b) (l : a ≤ b) : ∑ m ∈ Ico a b, (-1) ^ m * deg σ E m = -((-1) ^ b * σ.χ (b * π - π / 2) E) := by
    induction b, l using Int.leInduction with
    | base => simp [(ha a le_rfl).2]
    | succ b l ih => rw [← insert_Ico_right_eq_Ico_add_one l, sum_insert (by simp), ih, deg, Angles.h, zpow_add_one₀ (by simp)]; push_cast; ring_nf
  convert hasSum_sum_of_ne_finset_zero (L := .unconditional _) (f := fun m : ℤ => (-1) ^ m * deg σ E m) (s := Ico a b) fun m n => mul_eq_zero_of_right _ ?_
  · rw [key b (hb b le_rfl).1, (hb b le_rfl).2.2]; simp [sin_sub, cos_sub, cos_int_mul_pi, ← mul_assoc, ← mul_zpow]
  obtain l | l : m ≤ a ∨ b ≤ m := by grind
  exacts [(ha m l).1, (hb m l).2.1]

theorem abs_euler_le {X : Type*} [Triangles X] {J : Type} [Preorder J] (σ : Angles X) (E) (G : Cx Ω J) (j) (u : ℝ) :
    |G.euler j / u - (σ.Z E).re| ≤ ∑ᶠ m, |G.h m j / u - deg σ E m| :=
  le_of_tendsto' (Tendsto.abs (((hasSum_euler G j).div_const u).sub (hasSum_deg σ E))) fun s =>
    (abs_sum_le_sum_abs ..).trans (by simpa [mul_div_assoc, ← mul_sub] using sum_le_error σ E G j u s)

theorem tendsto_of_nil {f g : ν → ℝ} {z : ℝ} (p : ∀ x, 0 < c x) (t : Tendsto (fun x => g x / c x) l (𝓝 z)) (n : Nil l c fun x => |f x - g x|) :
    Tendsto (fun x => f x / c x) l (𝓝 z) := (nil_iff p).1 ((n.add ((nil_iff p).2 t)).mono fun _ => abs_sub_le ..)

variable [Complete Ω] [IsRich Ω]

section
variable {C : CoinSiteAssignment Ω I} {V : ν → Cx Ω (Finset I)} {F U u W : Angle.Form I} {e : Finset I → ℝ} {S : Finset I}

theorem deg_single {G : Cx Ω _} (g : G.In C.cls) (S) : deg ((cond C).σ (.single S)) (obj C G) 0 = G.h 0 S / C.unit S := by
  have k (n) := CoinSiteAssignment.χ_single g S n (t := π / 2) ⟨pi_div_two_pos.le, half_le_self pi_pos.le⟩
  rw [deg, Angles.h, cond, C.conditions_χ _ (.single S) (in_top g), C.conditions_χ _ (.single S) (in_top g)]
  convert congrArg₂ (· + ·) (k (-1)) (k 0) using 1; push_cast; ring_nf
  rw [G.below_succ 0]; simp; ring

theorem tendsto_single (g : ∀ x, (V x).In C.cls) {z : ℝ} : Tendsto (fun x => ((cond C).σ (.single S)).Z (obj C (V x)) / c x) l (𝓝 z) ↔
    Tendsto (fun x => (V x).euler S / C.unit S / c x) l (𝓝 z) := by simp only [Z_single (g _), ← Complex.ofReal_div, tendsto_ofReal_iff]

theorem Pure.size (H : Pure (cond C) F e l c fun x => obj C (V x)) (h : F.IsBlockProduct) (g : ∀ x, (V x).In C.cls)
    (o : ∀ x n S, (V x).sub n S = (V x).sub n (S ∩ F.coins)) : Bdd l c fun x => C.size (V x) := by
  obtain ⟨M, p, le⟩ := exists_size_le (Ω := Ω) h
  refine .sum fun S _ => (((H.bdd h.stable).mul p.le).mul (inv_pos.2 (C.unit_pos S)).le).mono fun x => ?_
  have := C.unit_pos S
  grw [← le C _ (g x) (S ∩ _) inter_subset_right, ← le_div_self (Cx.size_nonneg ..) (C.unit_pos (S ∩ _)) unit_le_one, div_eq_inv_mul]
  simp only [Cx.size, Cx.h, Cx.cycles, Cx.bounds, ← o, le_rfl]

theorem Pure.act (H : Pure (cond C) (U + W) e l c fun x => obj C (V x)) (hU : U.IsBlockProduct) (hW : W.IsBlockProduct) (d : Disjoint U.coins W.coins) {a b : Finset I → ℝ}
    (m : ∀ S ⊆ U.coins, ∀ T ⊆ W.coins, e (S ∪ T) = a S * b T) (z : (eulerCentralCharge W b).im = 0) (hu : u.IsBlockProduct) (sub : u.coins ⊆ U.coins) (s : S ⊆ U.coins)
    (mv : Moves ((cond C).at (U + W) ∅) ((cond C).at (u + W) S) (-1) 1) {T : ν → Test Ω I} {Z : ν → Set Site} (coins : ∀ x, (T x).coins = U.coins)
    (t : ∀ x, (T x).Correct C (u.on S) (Z x) (η x)) (g : ∀ x, (V x).In (C.within (On (Z x)ᶜ))) (size : Nil l c fun x => η x * C.size (V x)) :
    Pure (cond (C.drop U.coins)) W (fun R => (∑ X ∈ U.coins.powerset, (u.on S).val X * a X).re * b R) l c fun x => obj _ ((T x).act (V x)) := by
  have i (x) := coins x ▸ (t x).isIn (in_cls (g x))
  have su := stable_on hu.stable S
  refine ⟨H.pos, fun R r => (tendsto_single i).2 <| tendsto_of_nil (g := fun x => (((cond C).σ ((u.on S).mul (.single R) U.coins)).Z (obj C (V x))).re) H.pos ?_ <|
    size.mono fun x => (abs_euler_le ..).trans ?_,
    ((H.real hU hW d m z hu sub s mv).add (((size.mul (weight_nonneg hW.stable)).mul pi_pos.le).mul zero_le_two)).mono fun x => ?_⟩
  · have := (Complex.continuous_re.tendsto _).comp <| tendsto_finsetSum U.coins.powerset fun X k =>
      (m X (mem_powerset.1 k) R r ▸ H.charge (X ∪ R) (union_subset_union (mem_powerset.1 k) r)).const_mul ((u.on S).val X)
    simp only [Complex.ofReal_mul, ← mul_assoc, ← sum_mul, Complex.re_mul_ofReal, ← mul_div_assoc, ← sum_div, Function.comp_def, Complex.div_ofReal_re] at this
    refine this.congr fun x => ?_
    have k := disjoint_left.1 (d.mono_right r)
    rw [Conditions.Z_eq _ _ (su.mul _ (.single R)), ← sum_filter_of_ne (s := univ) (p := (· \ U.coins = R)) fun X _ => by
      contrapose; simp +contextual [Weight.val, Weight.mul, Weight.single]]
    congr 2; refine sum_nbij' (· ∪ R) (· ∩ U.coins) (by simp; grind) (by simp) (by grind) (by simp; grind) fun X x => ?_
    simp [Weight.val, Weight.mul, Weight.single, show (X ∪ R) ∩ U.coins = X by grind, show (X ∪ R) \ U.coins = R by grind]
  · simpa only [deg, h_cond (in_cls (g x)) (su.mul _ (.single R)), coins, unit_drop] using (t x).h_act (g x) (S₀ := R) (coins x ▸ (d.mono_right r).symm)
  have st := (tendsto_integral_real (cond C) su hW.stable U.coins).1
  have := (t x).integral_act (g x) hW.stable fun R n => ite_eq_right fun r => n (coins x ▸ (d.mono_right r).symm)
  simp only [coins, ← h_cond (i x) hW.stable, ← h_cond (in_cls (g x)) st] at this
  have key {f g : ℝ → ℝ} (a : Integrable f) (b : Integrable g) (A) : ∫ θ in A, f θ ≤ (∫ θ in A, g θ) + ∫ θ, |f θ - g θ| := by
    rw [← sub_le_iff_le_add', ← integral_sub a.integrableOn b.integrableOn]
    exact (le_of_abs_le abs_integral_le_integral_abs).trans (setIntegral_le_integral (a.sub b).abs (.of_forall fun _ => abs_nonneg _))
  have k := key (((cond (C.drop U.coins)).σ W.weight).integrable_h (obj _ ((T x).act (V x)))) (((cond C).σ ((u.on S).real.mul W.weight U.coins)).integrable_h (obj C (V x)))
  simp only [dev, above, below, Conditions.at, on_empty]; linarith [k (.Ioi 0), k (.Iio (0 - π))]
end

variable {h n s d : ℕ} {γ θ μ : ℝ} {C : CoinSiteAssignment Ω (Coin h n s)} {e : Finset (Coin h n s) → ℝ}

variable (γ θ) in
abbrev turned (c : Coin h n s ↪ I) : Angle.Form I := factor c γ + const (-θ * Complex.I)

variable (γ μ) in
abbrev scaled (c : Coin h n s ↪ I) (v : Vertex h n s) : Angle.Form I := vertex c γ (unselectedIndices v.1) v.2.toRight + const (Real.log (μ ^ #(low v)))

variable (γ μ e) in
def rate (v : Vertex h n s) : ℝ := (∑ R, ((scaled γ μ (.refl _) v).on (low v)).val R * e R).re

theorem isHeavy_vertex_add_const (p : 0 < γ) (c : Coin h n s ↪ I) (P T z) : (vertex c γ P T + const z).IsBlockProduct := (isHeavy_vertex_of_pos c P T p).add (.const z) (by simp)

theorem CubeSample.correct {η Z B} {ω : Oper Ω B _ _} (H : CubeSample γ η Z C ω) (m : C.μ = fun _ => μ) (v) :
    (ω.test v).Correct C ((scaled γ μ (.refl _) v).on (low v)) Z η := by
  have st := (isHeavy_vertex_add_const H.pos (.refl _) (unselectedIndices (s := s) v.1) v.2.toRight (Real.log (μ ^ #(low v)))).stable
  refine ⟨stable_on st _, H.countable, H.disjoint, fun S => ?_, fun {Ω'} _ _ _ j G S g d => ?_⟩
  · refine (congrArg (On _).Mem (part_eq ω v S)).mpr (Class.inf _ (On.mono (H.on_slice v S) ?_) (Class.comap _ (Class.bot _)))
    exact Set.union_subset_union_right _ (Set.biUnion_subset_biUnion_left (sdiff_subset_sdiff (subset_univ _) le_rfl))
  obtain rfl : S = ∅ := disjoint_top.1 d
  simp only [compl_univ, drop_empty] at g ⊢
  have k (m) : (((ω.test v).map j.toHom).act G).h m ∅ = ((ω.map j.toHom).act G).h m v := by
    simp only [Cx.h, Cx.cycles, Cx.bounds, empty_sdiff, empty_union]; rfl
  have p := C.unit_pos (low v)
  have := ((H.map j).near H.disjoint g v agree_self).trans' (mul_le_of_le_one_left (finsum_nonneg (by simp)) (unit_le_one (C := C) (S := low v)))
  rw [mul_finsum] at this
  refine (finsum_congr fun i => ?_).trans_le (this.trans_eq (by simp [CoinSiteAssignment.size]))
  rw [k, ← on_zero, on_empty, on_mul (subset_univ _) (subset_univ _) (by simp), add_zero, ← h_at (in_cls g) st, at_add_const _ (isHeavy_vertex_of_pos _ _ _ H.pos).stable,
    ← unit_eq m, ← abs_of_pos p, ← abs_mul, abs_of_pos p]
  simp [exp_log p, deg, mul_sub, mul_div_cancel₀ _ p.ne']

variable {G : ν → Cx Ω (Finset (Coin h n s))}

theorem dev_turned_eq_dev_base (p : 0 < γ) (E) : dev ((cond C).at (turned γ θ (.refl _)) ∅) 0 E = dev (base γ C) θ E := by
  simp [at_add_const _ (isHeavy_vertex_of_pos _ _ _ p).stable, dev]

theorem exists_pure (p : 0 < γ) (l : Ultrafilter ν) (g : ∀ x, (G x).In C.cls) {θ : ν → ℝ} (small : ∀ x, |θ x| ≤ 1 / 2)
    (pos : ∀ x, 0 < (base γ C).mass (obj C (G x))) (nil : Nil l (fun x => (base γ C).mass (obj C (G x))) fun x => dev (base γ C) (θ x) (obj C (G x))) :
    ∃ θ e, |θ| ≤ 1 / 2 ∧ (eulerCentralCharge (turned γ θ (.refl _)) e).im = 0 ∧
      Pure (cond C) (turned γ θ (.refl _)) e l (fun x => (base γ C).mass (obj C (G x))) fun x => obj C (G x) := by
  have lim {f : ν → ℝ} {M} (b : ∀ x, |f x| ≤ M) : ∃ z, |z| ≤ M ∧ Tendsto f l (𝓝 z) :=
    ((isCompact_Icc (a := -M) (b := M)).ultrafilter_le_nhds' (l.map f) (univ_mem' (f := (l : Filter ν)) fun x => abs_le.1 (b x))).imp fun _ => .imp_left abs_le.2
  have H := isHeavy_vertex_of_pos (.refl (Coin h n s)) univ univ p
  obtain ⟨M, _, size⟩ := exists_size_le (Ω := Ω) H
  obtain ⟨t, u, T⟩ := lim small
  choose e _ E using fun S => lim (f := fun x => (G x).euler S / C.unit S / (base γ C).mass (obj C (G x))) (M := M) fun x => by
    have := C.unit_pos S
    grw [abs_div, abs_div, abs_of_pos (pos x), abs_of_pos this, div_le_iff₀ (pos x), ← size C _ (g x) S (by simp)]; gcongr
    have := abs_le.1 (abs_euler_sub_le (G x) S); rw [off] at this; exact abs_le.2 (by constructor <;> linarith [(G x).h_nonneg 0 S])
  have P : Pure (cond C) (turned γ t (.refl _)) e l (fun x => (base γ C).mass (obj C (G x))) fun x => obj C (G x) :=
    ⟨pos, fun S _ => (tendsto_single g).2 (E S), (nil.add (Bdd.self.small (f := (|t - θ ·|)) (fun x => (pos x).le) (by simpa using (T.const_sub t).abs))).mono
      fun x => (dev_turned_eq_dev_base p _).trans_le (deviation_le_add₂ ..)⟩
  refine ⟨t, e, u, ?_, P⟩
  rw [tendsto_nhds_unique (P.tendsto (isHeavy_vertex_add_const p ..).stable le_rfl) ((nil_iff (z := 1) pos).1 (Bdd.self.nil fun ε q => ?_)), Complex.one_im]
  obtain ⟨N, pN, le⟩ := exists_norm_sub_le ((cond C).at (turned γ t (.refl _)) ∅) q
  exact ⟨_, P.narrow.mul pN, fun x => by simpa [show seen 0 = 1 by simp [seen, Complex.ext_iff], at_add_const _ H.stable] using le 0 (obj C (G x))⟩

theorem Pure.rates (H : Pure (cond C) (turned γ θ (.refl _)) e l (fun x => (base γ C).mass (obj C (G x))) fun x => obj C (G x)) [l.NeBot] (S : Slow γ h s d)
    (m : C.μ = fun _ => μ) (small : |θ| ≤ 1 / 2) {Z : ν → _} {B : ν → _} {ω : ∀ x, Oper Ω (B x) _ _} (o : ∀ x, CubeSample γ (η x) (Z x) C (ω x))
    (g : ∀ x, (G x).In (C.within (On (Z x)ᶜ))) (t : Tendsto η l (𝓝 0)) (q : Fin h → Fin n) :
    (∀ v, Tendsto (fun x => ((ω x).act (G x)).h 0 v / (base γ C).mass (obj C (G x))) l (𝓝 (rate γ μ e v))) ∧ 0 < ∑ v, rate γ μ e v := by
  obtain ⟨_, b⟩ := S.exists_bound C
  have size := ((Bdd.self.mul b.pos.le).mono fun x => b.size (in_cls (g x))).small (fun _ => C.size_nonneg _) t
  have use {f : Trial γ C → ℝ} : Bdd ⊤ Trial.err f → Nil l _ fun x => f ⟨o x, g x, small⟩ := fun ⟨M, p, u⟩ =>
    ((H.narrow.add size).mul p.le).mono fun x => (eventually_top.1 u _).trans_eq (by rw [Trial.abs_err, dev_turned_eq_dev_base S.pos]; rfl)
  have key (v) : Tendsto (fun x => ((ω x).act (G x)).h 0 v / (base γ C).mass (obj C (G x))) l (𝓝 (rate γ μ e v)) := by
    have := (Complex.continuous_re.tendsto _).comp <| tendsto_finsetSum univ fun R _ => (H.charge R (by simp)).const_mul (((scaled γ μ (.refl _) v).on (low v)).val R)
    simp only [← mul_div_assoc, ← sum_div, Function.comp_def, Complex.div_ofReal_re, ← Conditions.Z_eq _ _ (stable_on (isHeavy_vertex_add_const S.pos ..).stable _)] at this
    refine tendsto_of_nil H.pos this (((use (Trial.bdd_off S v)).add size).mono fun x => ?_)
    have p := C.unit_pos (low v)
    grw [abs_sub_le _ (((ω x).act (G x)).euler v), abs_sub_comm, abs_euler_sub_le, ← (o x).near (o x).disjoint (g x) v agree_self, ← abs_euler_le]; gcongr _ + ?_
    refine le_trans (le_of_eq ?_) (mul_le_of_le_one_left (abs_nonneg _) (unit_le_one (C := C) (S := low v)))
    rw [← Conditions.at, at_add_const _ (isHeavy_vertex_of_pos _ _ _ S.pos).stable, ← unit_eq m, ← abs_of_pos p, ← abs_mul, abs_of_pos p, rot_Z, ← Complex.ofReal_exp, exp_log p,
      Complex.re_ofReal_mul, mul_sub, mul_div_cancel₀ _ p.ne']
  refine ⟨key, lt_of_not_ge fun z => ?_⟩
  have nn (v) (_ : v ∈ univ) := ge_of_tendsto' (key v) fun x => div_nonneg (Cx.h_nonneg ..) (H.pos x).le
  replace z := (sum_eq_zero_iff_of_nonneg nn).1 (z.antisymm (sum_nonneg nn))
  obtain ⟨M, p, le⟩ := S.exists_mass_le
  obtain ⟨x, k⟩ := ((use (le C q)).add ((Nil.sum (s := univ) fun R _ => .sum (s := univ) fun T _ => ((nil_iff H.pos).2 (key ⟨q, disjSum R T⟩)).mul
    (inv_pos.2 (C.unit_pos (R.map (picked q)))).le).mul p.le) _ one_half_pos).exists
  simp only [z _ (mem_univ _), zero_mul, sub_zero, norm_of_nonneg (Cx.h_nonneg ..), inv_mul_eq_div, abs_of_pos (H.pos x)] at k; linarith [H.pos x]

end SteinbergForms.Descent.Sample
