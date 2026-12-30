import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.LinkedQuotient

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Matrix
open Summit.Near (EvenSiteBaseChange)
open Weak (Degrees Rows ample)
open Products.Rough (ex dm Finite' ex_map ex_eq ex_of_le ex_mono dim_submodule_mono dim_map_eq_sub_dim_inf_ker ex_triangle ex_nonneg ex_map_le ex_comap_le)
open CategoryTheory
open RamanujanBound (GrMod Axes)
open Products.Rough (HasLengths submoduleKoszulLength)

variable {P K L : Type} [Divisors P] [OpField K] [OpField L] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {a b c e h : Deg H}

local notation "𝐡" => Tests.Space.polar H

instance hasLengths_free {r : ℝ} {pos : 0 < r} : HasLengths (Free.module Y pos H) := fun a => ⟨(Free.sheaf Y pos H).finite a⟩

theorem Space.Roof.exists_sub [Fact (X.IsBig H)] {A : Space H 𝕋} {r : ℝ} {pos : 0 < r} (ρ : A.Roof pos) {V} (k : A.rows.Keeps V) (e : Deg H) :
    ∃ S : Products.GradedSubmodules (Free.module 𝕋.base pos H), ∀ {a c}, ample H a → a + e = c → ∀ x : Free.rows 𝕋.base pos c, x ∈ S.1 c ↔ x.1 ∈ bwd (ρ.row a) (V a) := by
  refine ⟨⟨fun c => ⨅ (b) (_ : ample H b) (s) (_ : s ∈ 𝕋.base.flat.all.sec ↑(b + e - c)), (bwd (ρ.row b) (V b)).comap (Free.times pos (𝕋.base.flat.fn s) ∘ₗ Submodule.subtype _),
    fun a b x v h => ?_⟩, fun {a c} g eq x => ?_⟩
  · obtain ⟨s, m, e⟩ := Summit.Model.exists_part a b x
    simp only [Submodule.mem_comap, Submodule.mem_iInf] at h ⊢
    refine fun c g t n => Set.mem_of_eq_of_mem ?_ (h c g _ (𝕋.base.flat.all.mul_mem_sub m n))
    exact (congrArg (𝕋.base.flat.fn t • ·) ((congrArg (fun u : (Free.module 𝕋.base pos H).obj a ⟶ (Free.module 𝕋.base pos H).obj b => (u v).1) (e _)).trans (Free.mul_module m v))).trans ((mul_smul ..).symm.trans (congrArg (· • v.1) (_root_.map_mul ..).symm))
  subst eq
  simp only [Submodule.mem_comap, Submodule.mem_iInf, add_sub_add_right_eq_sub]
  refine ⟨fun h => Set.mem_of_eq_of_mem ((congrArg (· • x.1) (map_one 𝕋.base.flat.fn)).trans (one_smul ..)).symm (h a g 1 (A.rows.one a)), fun h b q s m => ?_⟩
  obtain ⟨w, i, r⟩ := mem_relationPreimage_iff.1 h
  exact mem_relationPreimage_iff.2 ⟨_, k.mem (Weak.isConvex_of_ample g) (Weak.isConvex_of_ample q) m i, ρ.mem q m r⟩

structure IsRay {M : GrMod (Y.all.deg H) (ModuleCat.{0} Lᵐᵒᵖ)} (I : Products.GradedSubmodules M) (p : Deg H) (K N : ℕ) (η : ℝ) (e h : Deg H) : Prop where
  ample : ample H h
  start : IsConvex (e - p).1
  flaw : ∃ 𝔸 : Axes (Y.all.deg H) d, 𝔸.h = h ∧ ∀ n ∈ Set.Icc 1 N, submoduleKoszulLength 𝔸.cen h (⊤ : Products.GradedSubmodules (M.twist e)) (n • h) ≤ η
  rows : ∀ n ∈ Set.Icc 1 N, ex ⊤ (I.1 (n • h + e)) ≤ η ∧ IsConvex (K • p - (n • h + e)).1

section
variable {M : GrMod (Y.all.deg H) (ModuleCat.{0} Lᵐᵒᵖ)} {I : Products.GradedSubmodules M} {p : Deg H} {k N : ℕ} {η : ℝ} (ray : IsRay I p k N η e h)
include ray

theorem IsRay.far (n : ℕ) : IsConvex (n • h + e - p).1 := add_sub_assoc _ e p ▸ Divisors.add_mem (convex_nsmul (Weak.isConvex_of_ample ray.ample) n) ray.start

theorem IsRay.above (am : Weak.ample H p) (n : ℕ) : Weak.ample H (n • h + e) := add_sub_cancel p (n • h + e) ▸ (Weak.ample H).add am (ray.far n)

end

structure Space.Roof.Fits [Fact (X.IsBig H)] {A : Space H 𝕋} {r : ℝ} {pos : 0 < r} (ρ : A.Roof pos) (t : Deg H) (η : ℝ) (a : Deg H) : Prop where
  total : Free.rows 𝕋.base pos ↑(a + t) ≤ bwd (ρ.row a) ⊤
  single : fwd (ρ.row a) ⊥ = ⊥
  onto : ex (Mx.img (A.rows.act a a 1)) (fwd (ρ.row a) (Free.rows 𝕋.base pos ↑(a + t))) ≤ η

set_option maxHeartbeats 800000 in
theorem exists_fits (d K : ℕ) [NeZero d] (B : ℝ) {η : ℝ} (pos : 0 < η) : ∃ ω > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ m > 0,
    ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {𝕋 : EvenSiteBaseChange Y} [Fact (X.IsBig H.1)] {A : Space H 𝕋} {p : Deg H} {D}, Generated A.R → ample H p →
    (∃ δ > (0 : ℝ), δ • H.1 ≤ p.1) → (∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, A.R.dim (x • p) ≤ B ∧ A.R.Kernels (x • p) (θ • p) ω) → D ∈ Set.Icc 0 B → Gen A.R ((1 - θ) • p) p (ω + ω) D →
    ∀ S : Finset (Deg H), ∃ (r : ℝ) (pos : 0 < r) (ρ : A.Roof pos), r * X.vol p = m ∧ ∀ a ∈ S, IsConvex (a - p).1 → IsConvex (K • p - a).1 → ρ.Fits ((θ / 2) • p - p) η a := by
  obtain ⟨k, many⟩ := exists_gt (d * (d + 2) * K)
  obtain ⟨ω, ω0, small⟩ := exists_pos_mul_lt pos ((d + 1) ^ k * (2 * d + 5))
  obtain ⟨j, large⟩ := exists_lt_nsmul ω0 (max B 0)
  rw [nsmul_eq_mul, max_lt_iff] at large
  have j0 : (0 : ℝ) < j := pos_of_mul_pos_left large.2 ω0.le
  have k0 : (0 : ℝ) < k := mod_cast many.pos
  refine ⟨ω, ω0, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 2 / ((d + 1) * j + 1) by positivity)] with θ ⟨θ0, θ1⟩
  rw [le_div_iff₀ (by positivity)] at θ1
  have dθ : 0 ≤ θ * (d * j) := by positivity
  have jθ := mul_pos θ0 j0
  refine ⟨(B ^ 2 + 1) / ω / (θ / 2) ^ d, by positivity, fun {P _ X Y H 𝕋} big A p D gen am ⟨δ, δ0, eff⟩ hall top seed S => ?_⟩
  have cp := Weak.isConvex_of_ample am
  have amp {x : ℝ} (z : 0 < x) : ample H (x • p) := Transport.IsAmple.smul (A := Y.all.rich H) am z
  have cθ : IsConvex (θ • p).1 := Divisors.smul_mem θ0.le cp
  have vol : 0 < X.vol p := (big.out.smul δ0).pos.trans_le (Free.vol_mono X (big.out.smul δ0).convex cp eff)
  have vu : X.vol ↑((θ / 2) • p) = (θ / 2) ^ d * X.vol p := X.vol_smul cp (by positivity)
  obtain ⟨low, -⟩ := hall (1 - θ) ⟨by linarith only [θ1, dθ, jθ], by linarith only [θ0]⟩
  have sum : (1 - θ) • p + θ • p = p := by module
  have growth := gen.growth (b := (1 - θ) • p) (k := j) (ω := ω) cθ (by convert amp (x := 1 - θ * ((d + 1) * j + 1)) (by linarith only [θ1]) using 1; module) fun i l => by
    have := mul_le_mul_of_nonneg_left (show (i + 1 : ℝ) ≤ j from mod_cast l) θ0.le
    convert (hall (1 - θ - θ * (i + 1)) ⟨by linarith only [θ1, dθ, this], by linarith only [θ0, mul_nonneg θ0.le i.cast_nonneg]⟩).2 using 1; module
  grw [sum, show A.R.dim ((1 - θ) • p) + j * ω ≤ j * (2 * ω) by linarith only [low, large.1], mul_left_comm, mul_le_mul_iff_right₀ j0] at growth
  obtain ⟨r, r0, rank⟩ : ∃ r > 0, r * X.vol ↑((θ / 2) • p) = (B ^ 2 + 1) / ω := ⟨_, by rw [vu]; positivity, div_mul_cancel₀ _ (by rw [vu]; positivity)⟩
  obtain ⟨ρ, map, onto⟩ := Space.exists_nearly_surjective_free_cover (u := (θ / 2) • p) (amp (by linarith only [θ1, dθ, jθ])) seed sum cθ (Divisors.smul_mem (by positivity) cp)
    ⟨θ / 2 * δ, by positivity, fun x => by have := mul_le_mul_of_nonneg_left (eff x) θ0.le; simp at this ⊢; linarith only [this]⟩ (by rw [vu]; positivity) r0 S
  refine ⟨r, r0, ρ, by rw [← rank, vu]; field_simp, fun a mem far near => ⟨(map a mem far).1, (map a mem far).2, ?_⟩⟩
  let V a := fwd (ρ.row a) (Free.rows 𝕋.base r0 ↑(a + ((θ / 2) • p - p)))
  have keeps : A.rows.Keeps V := ⟨fun _ m => (mem_fwd.1 m).elim fun _ h => ρ.one h.2, fun {a b s v} _ _ m n => by
    by_cases g : ample H b; swap; simp [A.rows.off s (g ·.2)]
    obtain ⟨v, i, r⟩ := mem_fwd.1 n
    exact mem_fwd.2 ⟨_, by convert Free.smul_mem_rows m i using 2; push_cast; abel, ρ.mem g m r⟩⟩
  have first : ex (Mx.img (A.rows.act p p 1)) (V p) ≤ (2 * d + 5) * ω := by
    rw [ex_of_le (show V p ≤ Mx.img (A.rows.act p p 1) from fun v m => ⟨v, keeps.one cp m⟩), ← Space.grow_whole, dim_grow_of_fg _ (Mx.fg_img _)]
    have : A.R.dim ((1 - θ) • p) * (D / ((B ^ 2 + 1) / ω)) ≤ ω := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_div_cancel₀ _ ω0.ne']
      linarith only [mul_le_mul low top.2 top.1 ((A.R.dim_nonneg _).trans low)]
    rw [rank] at onto
    simp only [V, add_sub_cancel]
    change A.R.dim p - _ ≤ _
    linarith only [this, onto, growth]
  have coker := Space.coker_le (a := p) (b := a) (g := (k : ℝ)⁻¹ • (a - p)) gen keeps (Divisors.smul_mem (by positivity) far) (by
    have lt : (d * (d + 2) / k * K : ℝ) < 1 := by rw [div_mul_eq_mul_div, div_lt_one k0]; exact_mod_cast many
    have z : (0 : ℝ) ≤ d * (d + 2) / k := by positivity
    convert (ample H).add (v := (d * (d + 2) / k : ℝ) • (K • p - a)) (amp (x := 1 - d * (d + 2) / k * (K - 1)) (by linarith only [lt, z]))
      (Divisors.smul_mem z near) using 1; module) k (by rw [← Nat.cast_smul_eq_nsmul ℝ k, smul_inv_smul₀ k0.ne', add_sub_cancel])
  grw [first, ← mul_assoc, small] at coker
  exact coker.le

set_option maxHeartbeats 800000 in
theorem Space.Roof.converts [NeZero d] [Fact (X.IsBig H)] {A : Space H 𝕋} {r η : ℝ} {N} {r0 : 0 < r} (ρ : A.Roof r0) {t : Deg H} {M : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} [HasLengths M]
    {Z : Rel M A.R} (gen : Generated A.R) (k : Z.IsMap) {S : Products.GradedSubmodules (Free.module 𝕋.base r0 H)}
    (sub : ∀ {a c}, ample H a → a + t = c → ∀ x : Free.rows 𝕋.base r0 c, x ∈ S.1 c ↔ x.1 ∈ bwd (ρ.row a) (A.cl (Z.image ⊥) a)) (ce : IsConvex e.1) (𝔸 : Axes (Y.all.deg H) d)
    (am : ample H 𝔸.h) (pos : 0 ≤ η) (l : ∀ n ∈ Set.Icc 1 (N + margin d), (submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : Products.GradedSubmodules (M.twist e)) (n • 𝔸.h) ≤ η ∧ ex ⊤ (bwd (Z.row (n • 𝔸.h + e)) ⊤) ≤ η) ∧
      ρ.Fits t η (n • 𝔸.h + e)) : letI S := Products.Rough.twist S (e + t)
    Converts 𝔸.h N (2 * η) (M.twist e) S ∧ ((∀ ⦃a v : Deg H⦄, ample H a → IsConvex v.1 → A.R.Kernels a v 0) → LinksFreely 𝔸.h N (2 * η) (M.twist e) S) := by
  have up {a} (g : ample H a) := (ample H).add g ce
  obtain ⟨Z', ez⟩ := Rel.exists_eq (R := (A.twist ce).R) (M := M.twist e) (fun a => Z.row (a + e)) (fun g r => A.twist_act ce g g 1 ▸ Z.one r) fun p q m r => by
    have := Z.mem (up p) (up q) (mem_shift m e) r
    rwa [add_sub_add_right_eq_sub, ← A.twist_act ce p q] at this
  obtain ⟨R, er⟩ := Rel.exists_eq (R := (A.twist ce).rows) (M := (Free.module 𝕋.base r0 H).twist (e + t))
    (fun a => (ρ.row (a + e)).comap (.prodMap (Submodule.subtype _) .id)) (fun g r => A.rows_twist ce g g (A.rows.one _) ▸ ρ.one r) fun {a b s v w} p q m r => by
      have := Free.mul_module (mem_shift m _) v
      rw [Summit.Model.Over.mul, add_sub_add_right_eq_sub] at this
      exact (congrArg₂ (fun x y => (x, y) ∈ ρ.row (b + e)) this (congrArg (· *ᵥ w) (A.rows_twist ce p q m))).mpr (ρ.mem (a := a + e) (x := v.1) (w := w) (up q) (mem_shift m e) r)
  have isMap : Z'.IsMap := fun a g => by rw [Rel.image, ez g, Space.whole, A.twist_act ce g g]; exact k (up g)
  refine And.imp_right (fun t free => ⟨_, Z', R, ⟨isMap, gen.twist ce⟩, fun a v g c => kernels_part (Q := fun _ => 1) (up := up) (st := A.stable_one)
    (free (up g) c) g c, t⟩) <| And.symm <| converts_of (Z := Z') (gen.twist ce) isMap R 𝔸 am pos (fun a g => Submodule.ext fun x => ?_) fun n m => ?_
  · rw [er g, A.cl_twist ce (Z.keeps ⊥) (Z'.keeps ⊥) (fun b g => congrArg (fwd · _) (ez g)) g]
    exact mem_relationPreimage_iff.trans ((sub (up g) (add_assoc ..) x).trans mem_relationPreimage_iff).symm
  have g : ample H (n • 𝔸.h) := by convert ample_ray am (Weak.isConvex_of_ample am) (n - 1) using 1; rw [sub_nsmul _ m.1]; module
  obtain ⟨total, single, coker⟩ := (l n m).2
  rw [Rel.image, Rel.image, ez g, er g, A.rows_twist ce g g (A.rows.one _)]
  refine ⟨(l n m).1, top_unique fun x _ => (mem_relationPreimage_iff.1 (@total x.1 (by rw [add_assoc]; exact x.2))).elim fun w h => mem_relationPreimage_iff.2 ⟨w, h⟩,
    bot_unique fun w i => ?_, (ex_mono le_rfl fun w i => ?_).trans coker⟩ <;> obtain ⟨x, i, r⟩ := mem_fwd.1 i
  exacts [single.le (mem_fwd.2 ⟨x.1, congrArg Subtype.val i, r⟩), mem_fwd.2 ⟨⟨x, by rwa [← add_assoc]⟩, trivial, r⟩]

set_option maxHeartbeats 400000 in
theorem exists_converts (d K : ℕ) [NeZero d] (B : ℝ) {η : ℝ} (pos : 0 < η) : ∃ ω > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ ρ > 0,
    ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {𝕋 : EvenSiteBaseChange Y} [Fact (X.IsBig H.1)] (Γ : Bed H 𝕋) {e₀ p : Deg H}, Γ.G e₀ → IsConvex e₀.1 → ample H p →
    (∃ δ > (0 : ℝ), δ • H.1 ≤ p.1) → (∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, Γ.R.dim (x • p + e₀) ≤ B ∧ Hall Γ.R (x • p + e₀) (θ • p) ω) →
    ∀ {M M' : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} [HasLengths M] {ι} (f : M' ⟶ M), Γ.R.IsRowMatrixModel M' ι → ∀ (N : ℕ) (rays : Finset (Deg H × Deg H)),
    ∃ (r : ℝ) (pos : 0 < r) (S : Products.GradedSubmodules (Free.module 𝕋.base pos H)), r * X.vol p = ρ ∧ ∀ ⦃e h⦄, (e, h) ∈ rays →
      IsRay (Products.Rough.twist (Products.GradedSubmodules.map f (Products.GradedSubmodules.gen (a := e₀) ⊤)) e₀) p K (N + margin d) η e h →
      letI S := Products.Rough.twist S (e + ((θ / 2) • p - p))
      Converts h N (2 * η) ((M.twist e₀).twist e) S ∧ (Γ.IsFree → LinksFreely h N (2 * η) ((M.twist e₀).twist e) S) := by
  classical
  obtain ⟨ω, ω0, main⟩ := exists_fits d K B pos
  refine ⟨ω, ω0, ?_⟩
  filter_upwards [main, Ioc_mem_nhdsGT (one_half_pos (α := ℝ))] with θ ⟨m, m0, main⟩ ⟨θ0, θ1⟩
  refine ⟨m, m0, fun {P _ X Y H 𝕋} big Γ e₀ p good cv am eff hall M M' _ ι f of N rays => ?_⟩
  obtain ⟨A, Z, gen, spec⟩ := Γ.exists_space good cv of f
  have at' x (m : x ∈ Set.Icc (1 / 2 : ℝ) 1) := (spec (a := x • p) (Transport.IsAmple.smul (A := Y.all.rich H) am (one_half_pos.trans_le m.1))).2.2.2.imp (·.trans (hall x m).1)
    fun k => k (v := θ • p) (Divisors.smul_mem θ0.le (Weak.isConvex_of_ample am)) (hall x m).2
  have seed := (at' (1 - θ) ⟨by linarith only [θ1], by linarith only [θ0]⟩).2.2 ω ω0
  rw [add_right_comm, show (1 - θ) • p + θ • p = p by module] at seed
  obtain ⟨r, r0, ρ, rank, fits⟩ := main gen am eff (fun x m => (at' x m).imp_right And.left) ⟨Γ.R.dim_nonneg _, by simpa using (hall 1 (by norm_num)).1⟩ seed
    (Finset.image₂ (fun q (n : ℕ) => n • q.2 + q.1) rays (.Iic (N + margin d)))
  obtain ⟨S, sub⟩ := ρ.exists_sub (Space.keeps_cl (Z.keeps ⊥)).1 ((θ / 2) • p - p)
  refine ⟨r, r0, S, rank, fun e h mem ray => ?_⟩
  obtain ⟨𝔸, rfl, reg⟩ := ray.flaw
  exact (ρ.converts gen (fun _ g => (spec g).imp_right And.left) sub (sub_add_cancel e p ▸ Divisors.add_mem ray.start (Weak.isConvex_of_ample am)) 𝔸 ray.ample pos.le fun n m =>
    ⟨⟨reg n m, (ex_mono le_rfl (spec (ray.above am n)).2.2.1).trans (ray.rows n m).1⟩,
      fits _ (Finset.mem_image₂.2 ⟨_, mem, n, Finset.mem_Iic.2 m.2, rfl⟩) (ray.far n) (ray.rows n m).2⟩).imp_right fun k free => k fun _ _ g c => ((spec g).2.2.2.2 c (free ((ample H).add g cv) c)).1

end FormsAsCovers.Summit.Robustness.Values
