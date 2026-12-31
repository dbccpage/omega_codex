import Gln.GaussianModel.RankTwo.SignComparison.Cuts.NumericalEquivalence
import Gln.GaussianModel.RankTwo.SignComparison.Cuts.Defs

noncomputable section
namespace RankTwoForms.Same.Cuts
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology Descent
variable {k : Lin} [Tensor k] [Complete k] {T : Surf k} {X Y F : ℕ → Sys (Fun k)} {α : T.SystemClass₂} {ν : T.Prim} {b : Fin 2 → ℝ} {a c d δ ε : ℝ}

variable (T) in
def pairs : Varieties (fun _ : ℕ × ℕ => Fun k) (Fin 2) where
  𝒰 := (hyperfilter ℕ).bind fun m => (hyperfilter ℕ).map (m, ·)
  unbounded := ⟨Prod.snd, tendsto_atTop.2 fun b => show ∀ᶠ _ : ℕ in hyperfilter ℕ, ∀ᶠ n in hyperfilter ℕ, b ≤ n from .of_forall fun _ => Nat.hyperfilter_le_atTop (mem_atTop b)⟩
  term _ := T.V
  unit _ := 1
  unit_pos _ := one_pos

theorem tendsto_fst : Tendsto Prod.fst (pairs T).𝒰.toFilter (hyperfilter ℕ).toFilter := fun s h =>
  show ∀ᶠ m in hyperfilter ℕ, ∀ᶠ _ : ℕ in hyperfilter ℕ, m ∈ s by simpa using h

theorem tendsto_snd : Tendsto Prod.snd (pairs T).𝒰.toFilter (hyperfilter ℕ).toFilter := fun s h =>
  show ∀ᶠ _ : ℕ in hyperfilter ℕ, ∀ᶠ n in hyperfilter ℕ, n ∈ s from .of_forall fun _ => h

theorem roots_comp {π} (x : Growth.HasRoots T.V.family X b) (t : Tendsto π (pairs T).𝒰.toFilter (hyperfilter ℕ).toFilter) : Growth.HasRoots (pairs T) (X ∘ π) b := fun l p => by
  have even {X b} (x : T.V.family.Even X b) : (pairs T).Even (X ∘ π) b := ⟨t.eventually x.over, fun i ε e => t.eventually (x.even i ε e)⟩
  obtain ⟨V, E, v, e, rfl⟩ := x l p
  exact ⟨_, _, even v, even e, rfl⟩

theorem square_pairs {π : ℕ × ℕ → ℕ} (t : Tendsto π (pairs T).𝒰.toFilter (hyperfilter ℕ).toFilter) (r : Growth.HasRoots T.V.family X fun _ => a) (r' : Growth.HasRoots T.V.family Y fun _ => c)
    (x : T.Approaches X (fun _ => a, ν)) (y : T.Approaches Y (fun _ => c, -ν)) : Square (pairs T) (X ∘ π * Y ∘ Prod.snd) (a + c) := by
  replace r := (roots_comp r t).mul (roots_comp r' tendsto_snd)
  generalize e : (X ∘ π * Y ∘ Prod.snd : ℕ × ℕ → Sys (Fun k)) = Z at r ⊢
  replace e (n) : X (π n) * Y n.2 = Z n := congrFun e n
  have fixed (n) : T.Fixed (Z n) := e n ▸ (x.fixed _).mul (y.fixed _)
  have lim : Tendsto (fun n => T.cls (Z n)) (pairs T).𝒰 (𝓝 ((fun _ => a, ν) + (fun _ => c, -ν))) :=
    ((x.tendsto.comp t).add (y.tendsto.comp tendsto_snd)).congr fun n => by rw [← e, Surf.cls_mul (x.fixed _) (y.fixed _)]; rfl
  have z := r.even.rational
  have conv : (pairs T).Converges Z := ⟨z, .of_forall fixed, fun i => r.even.deg_eq ▸
    (tendsto_pi_nhds.1 lim.fst_nhds i).congr fun n => ((fixed n).cls_fst i).trans (div_one _).symm⟩
  have vol := tendsto_nhds_unique conv.tendsto_vol (((lim.dot lim).div_const 2).congr fun n => by
    rw [Surf.dot_cls, ← dot_apply, ← vol_eq_dot]; exact show _ = _ / (1 : ℝ) ^ 2 by rw [one_pow, div_one]; rfl)
  refine ⟨r.line, fun ξ => (dot_eq_of_length (η := c • (pairs T).rulings + a • (pairs T).rulings) (sq_eq_zero_iff.1 ?_) ξ).trans (by simp; ring)⟩
  simp [length_sq, vol_eq_dot, Surf.dot_self, dot_comm ((pairs T).cls Z) (pairs T).rulings, dot_rulings_cls z, r.even.deg_eq] at vol ⊢
  linarith

theorem eventually_passes₂ (r : Growth.HasRoots T.V.family X fun _ => a) (x : T.Approaches X (fun _ => a, ν)) (h : HasLines T (fun _ => c, -ν)) (f : T.V.family.Box F fun _ => d)
    (l : d < δ) (e : 0 < ε) : ∀ᶠ m in hyperfilter ℕ, ∀ᶠ n in hyperfilter ℕ, ∀ᶠ p in T.V.pads (δ * 1), Passes T.V.const ε (F m * X m) (X n * p.1) :=
  let ⟨_, r', y⟩ := h
  passes_of_squares (𝓕 := pairs T) (T := F ∘ Prod.fst) (roots_comp r tendsto_fst).even.rational (roots_comp r tendsto_snd).line ((roots_comp r tendsto_fst).mul (roots_comp r' tendsto_snd))
    (square_pairs tendsto_fst r r' x y) (square_pairs tendsto_snd r r' x y) (fun ε e => tendsto_fst.eventually (f ε e)) l e

theorem even_moves (m : Moves X Y) (x : T.V.family.Even X b) (y : T.V.family.Over Y) : T.V.family.Even Y b := by
  obtain ⟨N, A, B, le, rfl, rfl, lim⟩ := m
  refine ⟨y, fun i ε e => ?_⟩
  have p : 0 < ε / 4 := by positivity
  filter_upwards [x.over, y, x.even i _ p, lim.eventually_le_const p, lim.eventually_le_const one_half_pos] with n x y even d half
  obtain ⟨c, a, pos⟩ := Sys.over_sys.1 x
  obtain ⟨-, b, pos'⟩ := Sys.over_sys.1 y
  rw [div_le_iff₀ pos] at d half
  have r : exc (N n) (A n) ≤ 2 * exc (N n) (B n) := by linarith [excess_triangle₄ (N n) (B n) (N n ⊓ A n), Hulls.excess_self_inf₃ (N n) (A n), excess_le_dist₂ (B n) (N n ⊓ A n)]
  generalize (T.V.family.term n).height i = h at even ⊢
  have f := h.le c
  rw [h.even_sys c ‹_›] at even ⊢
  obtain ⟨C, bdl, l, near, slopes, few⟩ := even
  rw [← inf_eq_right.2 (le n), ← h.emb.dist_eq (Class.inf _ f b) (Class.inf _ f a), h.emb.map_inf f a, h.emb.map_inf f b] at d
  rw [h.emb.exc_apply_apply f a] at near few
  simp only [Variety.family_unit, mul_one] at slopes few ⊢
  refine ⟨C, bdl, l, ((dist_triangle_right ..).trans (add_le_add near d)).trans ?_, slopes.mono (by linarith), few.trans ?_⟩ <;> rw [h.emb.exc_apply_apply f b] <;> nlinarith

theorem exists_approaches (x : T.V.family.Converges X) (t : Tendsto (fun n => T.cls (X n)) (hyperfilter ℕ) (𝓝 α)) : ∃ Y, (∀ᶠ n in hyperfilter ℕ, X n = Y n) ∧ T.Approaches Y α := by
  classical
  have e : ∀ᶠ n in hyperfilter ℕ, X n = if T.Fixed (X n) then X n else 1 := x.term.mono fun _ h => (ite_eq_left h).symm
  refine ⟨_, e, fun n => by split_ifs <;> simp [*], t.congr' (e.mono fun _ => congrArg _), fun ε p => ?_⟩
  obtain ⟨Λ, l, h⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun i => (x.rational.tendsto_deg i).eventually_const_lt (sub_lt_self _ p))).exists
  refine ⟨Λ, l, eventually_all.2 fun i => ?_⟩
  filter_upwards [e, x.term, ((x.tendsto i).sub_const ε).eventually_lt (x.rational.over.tendsto_tilt i l) (h i)] with n e (f : T.Fixed _) h
  rw [← e, f.cls_fst]; simpa using! h.le

theorem exists_mul_axis {i} (l : T.V.family.Line X) (x : T.Approaches X α) (f : T.V.family.Box F (Pi.single i d)) :
    ∃ Y, T.V.family.Line Y ∧ T.Approaches Y (α + (Pi.single i d, 0)) ∧ T.V.family.Incl (X * F) Y := by
  obtain ⟨G, m, c⟩ := Surf.exists_moves f.even.rational
  have g := even_moves m f.even c.rational.over
  have deg : Tendsto (fun n => (T.cls (G n)).1) (hyperfilter ℕ) (𝓝 (Pi.single i d)) := by
    convert Surf.tendsto_fst_proj c; ext; simp [degree_cls c.rational, g.deg_eq]
  have prim : Tendsto (fun n => (T.cls (G n)).2) (hyperfilter ℕ) (𝓝 0) := squeeze_zero_norm (fun n => Real.le_sqrt_of_sq_le (Surf.nef_cls (G n)).norm_snd_sq_le) <| by
    convert ((tendsto_pi_nhds.1 deg 0).mul (tendsto_pi_nhds.1 deg 1)).sqrt; fin_cases i <;> simp
  obtain ⟨Y, e, y⟩ := exists_approaches (x.converges.mul c) ((x.tendsto.add (deg.prodMk_nhds prim)).congr' (c.term.mono fun n h => (Surf.cls_mul (x.fixed n) h).symm))
  refine ⟨Y, (l.mul (g.box (i := i) fun _ n => by simp [n]).line).congr e, y, fun ε p => ?_⟩
  filter_upwards [e, (m.incl f.even.over).1.mul_left l.over ε p] with n e h using e ▸ h

theorem exists_mul_box (l : T.V.family.Line X) (x : T.Approaches X (fun _ => a - d, ν)) (f : T.V.family.Box F fun _ => d) :
    ∃ Y, T.V.family.Line Y ∧ T.Approaches Y (fun _ => a, ν) ∧ T.V.family.Incl (X * F) Y := by
  obtain ⟨G, H, g, h, e⟩ := f.exists_axes
  obtain ⟨Y, l, y, i⟩ := exists_mul_axis l x g
  obtain ⟨Z, l, z, j⟩ := exists_mul_axis l y h
  refine ⟨Z, l, by convert z using 1; exact Prod.ext (funext fun i => by fin_cases i <;> simp) (by simp), fun ε p => ?_⟩
  filter_upwards [e, (i.mul_right h.even.over).comp j ε p] with n e h
  simpa only [Pi.mul_apply, mul_assoc, e] using h

variable (T) in
structure Blade (α : T.SystemClass₂) (ε : ℝ) where
  (σ η e Λ : ℝ)
  K : (Fun k).Sub Unit
  (L P P' : Sys (Fun k))
  pos : 0 < σ ∧ 0 < e
  small : 1000 * e ≤ η ∧ 1000 * e ≤ ε * σ
  price : ε⁻¹ ≤ Λ
  field : T.V.field K
  proper : rk K < 1
  fixed : T.Fixed L
  near : dist (T.cls L) α ≤ 2 * ε
  tail (i) : (T.cls L).1 i - ε ≤ (T.V.height i).tilt L 1
  low : Low T.V 1 Λ 1 L ∧ Low T.V 1 Λ ε P ∧ Low T.V 1 Λ ε P'
  own : HasSol T.V.const K σ η (P * L)
  solutionsNearlyGenerate₂ {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω _} {φ} : Keeps T.V V φ → SolutionsNearlyGenerate V 1 ε σ η Λ (φ K) (φ.sysMap L) (φ.sysMap P')
  late : ∃ Y, T.V.family.Line Y ∧ T.Approaches Y α ∧ ∀ᶠ n in hyperfilter ℕ, HasSol T.V.const K σ e (Y n)

theorem nonempty_blade (h : HasLines T (fun _ => a - ε, ν)) (h' : HasLines T (fun _ => c, -ν)) (a1 : a ≤ 1) (e0 : 0 < ε) (e1 : ε ≤ 1) : Nonempty (Blade T (fun _ => a, ν) ε) := by
  obtain ⟨X, r, x⟩ := h
  obtain ⟨σ, σ0, η, η0, Λ, price, P, P', p, p', small, solutionsNearlyGenerate₂⟩ := exists_solutionsNearlyGenerate r e0 e1
  obtain ⟨e, pos : 0 < e, e₁, e₂⟩ := (eventually_mem_nhdsWithin.and <| (near (f := (1000 * ·)) (g := fun _ => η) (by simpa)).and
    (near (f := (1000 * ·)) (g := fun _ => ε * σ) (by simp [e0, σ0]))).exists
  have l : 0 ≤ Λ := le_trans (by positivity) price
  have q : 0 < e / 5 := by positivity
  obtain ⟨m, ⟨K, f, proper, sol, solutionsNearlyGenerate₂⟩, pass, l₁, l₂, l₃, near, tail⟩ := ((solutionsNearlyGenerate₂ _ q).and <| (eventually_passes₂ (δ := ε) r x h' p (by linarith) q).and <|
    (eventually_low (d := 1) r.even.rational l fun _ => by rw [r.even.deg_eq]; dsimp only; linarith).and <|
    (eventually_low (d := ε) p.even.rational l fun _ => by rw [p.even.deg_eq]; dsimp only; linarith).and <| (eventually_low p' l small).and <|
    ((x.tendsto.dist (tendsto_const_nhds (x := (fun _ => a, ν)))).eventually_le_const (u := 2 * ε) (by simp [abs_of_pos e0, e0])).and <|
    eventually_all.2 fun i => ((tendsto_pi_nhds.1 x.tendsto.fst_nhds i).sub_const ε).eventually_lt (r.even.over.tendsto_tilt i zero_le_one)
      (by have := r.even.rational.sub_le_upper_add_lower i zero_le_one
          rw [r.even.upper_eq i zero_le_one, r.even.lower_eq i one_pos, r.even.deg_eq, max_eq_right (by dsimp only; linarith)] at this; linarith)).exists
  refine ⟨σ, η, e, Λ, K, X m, P m, P' m, ⟨σ0, pos⟩, ⟨e₁.le, e₂.le⟩, price, f, proper, x.fixed m, near, fun i => by simpa using! (tail i).le, ⟨l₁, l₂, l₃⟩,
    sol.mono (by linarith) (by linarith), solutionsNearlyGenerate₂, ?_⟩
  obtain ⟨late, ev, pad⟩ := exists_auxiliarySystem_of_terms (𝓕 := T.V.family) (X := fun _ : Unit => 1) (fun _ => .one) e0
  have := T.V.pads_neBot (mul_pos e0 one_pos)
  choose O o passes using fun n => (Eventually.and (f := T.V.pads (ε * 1)) (ev n) (eventually_imp_distrib_left.2 (id (α := ∀ᶠ p in T.V.pads (ε * 1), Passes T.V.const (e / 5) (P m * X m) (X n * p.1))))).exists
  have box := (pad (fun n => (O n).1) (fun n => (O n).2) o).1.box
  obtain ⟨Y, line, y, incl⟩ := exists_mul_box r.line x box
  refine ⟨Y, line, y, ?_⟩
  filter_upwards [pass, incl _ q, r.even.over.mul box.even.over] with n h i o
  exact (passes_of_embeds i.embeds T.rich o.pos q.le (passes n h sol)).mono (by linarith) (by linarith)

end RankTwoForms.Same.Cuts
