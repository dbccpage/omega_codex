import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.ChangeOfAxes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.RowModule
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.OrdinaryComplexes.MatrixSectionCone
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Descent.Sector

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Transport.Frame
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing FormsAsCovers.Language Real Finset Filter Topology GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw twAdd twZero)
open RamanujanBound.Descent (cone ext_cone coneObj)
open FormsAsCovers.Language.Thick (coh len_coh)
open FormsAsCovers.Tests.Mods (row)
open FormsAsCovers.Rate (Moves Commutes)
open FormsAsCovers.Rate.Fast (low low_ext low_le low_eq_zero mass_le_wide)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {g h k : G} {θ ε δ c c' w w' C K : ℝ} {X Y Z E : 𝔸.Mod R}

theorem proj_eq_sum (σ : Stability (𝔸.Mod R)) (θ X) : ∀ᶠ N : ℕ in atTop, σ.proj θ X = ∑ n ∈ Icc (-N : ℤ) N, (-1 : ℝ) ^ n * σ.rk (θ + n * π) X := by
  obtain ⟨b, -, h⟩ := σ.exists_between X
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const pi_pos).eventually_ge_atTop (b + |θ|)] with N big
  let f (n : ℤ) := σ.proj θ (σ.lo (θ + n * π - π / 2) X)
  have e (n : ℤ) : (-1 : ℝ) ^ n * σ.rk (θ + n * π) X = f (n + 1) - f n := by
    have s E : (-1 : ℝ) ^ n * σ.proj (θ + n * π) E = σ.proj θ E := by simp [Stability.proj, cos_add_int_mul_pi, sin_add_int_mul_pi, mul_add, ← mul_assoc, ← mul_zpow]
    rw [σ.rk_eq_sub, mul_sub, s, s]; simp only [f]; congr 3; push_cast; ring
  have := le_abs_self θ; have := neg_abs_le θ
  have t := sum_range_sub (fun k => f (-N + k)) (2 * N + 1)
  rw [Int.Icc_eq_finset_map, sum_map, show (N + 1 - -N : ℤ).toNat = 2 * N + 1 by omega]
  refine .trans ?_ (t.symm.trans (sum_congr rfl fun _ _ => by rw [e]; simp [add_assoc]))
  simp only [f]
  rw [(σ.proj_additive θ).iso (h.below.mono (θ := θ + (-N + (2 * N + 1 : ℕ) : ℤ) * π - π / 2)).loIso, (σ.proj_additive θ).zero (isZero_lo.2 h.above.mono), sub_zero]

theorem turns_of_rk {σ : Stability (𝔸.Mod R)} {F} (h : ∀ θ X, σ.rk θ (F X) = σ.rk θ X) : σ.Turns σ.toSlicing F (π / 48) := by
  have key {u v E} (Q : ℝ → Prop) (k : σ.Between u v E) (near : ∀ s, u ≤ s → s ≤ v → ∃ φ, Q φ ∧ |φ - s| ≤ π / 2 - π / 48) : (∀ φ, Q φ → σ.rk φ E ≤ 0) → IsZero E := by
    obtain l | l := le_total v u; · exact fun _ => k.isZero l
    refine k.induction (P := fun E => (∀ φ, Q φ → σ.rk φ E ≤ 0) → IsZero E) (w := π / 96) (by positivity) l (fun s t E a b c _ k z => by_contra fun n => ?_)
      fun _ A _ B t a b z => t.1.isZero (a fun φ m => by linarith [z φ m, σ.rk_cuts (θ := φ) t, σ.rk_nonneg φ B])
        (b fun φ m => by linarith [z φ m, σ.rk_cuts (θ := φ) t, σ.rk_nonneg φ A])
    obtain ⟨φ, m, l⟩ := near s a (b.trans c)
    obtain ⟨_, _⟩ := abs_le.1 l
    exact (σ.proj_pos (θ := φ) (b := t) k.mono n).not_ge (σ.rk_eq_proj (θ := φ) k.mono ▸ z φ m)
  refine ⟨fun θ X k => isZero_hi.1 ?_, fun θ X k => isZero_lo.1 ?_⟩ <;> obtain ⟨_, -, l⟩ := σ.exists_between (F X)
  · exact key (θ + π / 2 ≤ ·) (l.2.between_hi _) (fun s _ _ => ⟨s + π / 2 - π / 48, by angles, abs_le.2 ⟨by angles, by angles⟩⟩)
      fun φ m => (σ.rk_hi_le ..).trans ((h ..).trans (σ.rk_of_below k m)).le
  · exact key (· + π / 2 ≤ θ) (l.1.between_lo _) (fun s _ _ => ⟨s - π / 2 + π / 48, by angles, abs_le.2 ⟨by angles, by angles⟩⟩)
      fun φ m => (σ.rk_lo_le ..).trans ((h ..).trans (σ.rk_of_above k m)).le

theorem homologyLength_shift (X : 𝔸.Mod R) (n : ℤ) (a j) : (X⟦n⟧).obj.hl a j = X.obj.hl a (j + n) := by
  rw [Large.cohomologyLength_congr₂ (FinPart.shiftIso X n)]; simp [add_comm]

theorem chi_shift (X : 𝔸.Mod R) (g a) : ((tw 𝔸 R g).obj X).obj.chi a = X.obj.chi (a + g) := by simp [Large.chi]

theorem exists_cone (M : Moves 𝒜 .univ) (g : G) (s : B) : ∃ Θ : 𝔸.Mod R → 𝔸.Mod R, Commutes Θ ∧ (∀ h X, size h (Θ X) = loss h g s X) ∧
    (∀ X, IsExt ((M.on 0).obj X) ((M.on g).obj X) (Θ X)) ∧ ∀ {X Y Z}, IsExt X Y Z → IsExt (Θ X) (Θ Y) (Θ Z) := by
  obtain ⟨θ, p, θ', q, e, e', h⟩ := M.fresh trivial (DirectSum.decompose 𝒜 s g).2
  have same (N : GrMod 𝒜 (Spaces R)) a : rank (N.act a (a + g) (θ * DirectSum.decompose 𝒜 s g * θ')) = rank (N.act a (a + g) s) := by
    have iso {θ θ'} (p : θ ∈ 𝒜 0) (q : θ' ∈ 𝒜 0) (e : θ * θ' = 1) (e' : θ' * θ = 1) a : IsIso (N.act a a θ) :=
      ⟨N.act a a θ', by rw [N.act_comp (by simpa), e', N.act_one], by rw [N.act_comp (by simpa), e, N.act_one]⟩
    have := iso p q e e' (a + g); have := iso q p e' e a
    rw [← N.act_comp (b := a) (by simpa), ← N.act_comp (b := a + g) (by simp), rank_epi_comp, rank_comp_mono]
    congr 1; clear h
    induction s using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add _ _ a b => simp [a, b]
    | @homogeneous i x =>
      obtain rfl | n := eq_or_ne i g
      exacts [by simp, by rw [DirectSum.decompose_of_mem_ne 𝒜 x.2 n, map_zero, N.act_of_ne x.2 (by grind)]]
  refine ⟨fun X => cone (M.mul g ⟨_, h⟩ X), M.commutes_cone .., fun _ X => ?_, fun _ => ext_cone _, fun ⟨_, _, t⟩ => ?_⟩
  · rw [size_eq_sum, loss_eq_sum]
    refine sum_congr rfl fun n _ => (hasSum_row ..).unique ((hasSum_row _ 0).congr_fun fun j => ?_)
    rw [len_coh, len_coh, M.homologyLength_cone_eq_coker_add_ker, Thick.homologyLength_cone_eq_sub_hrank, Thick.hrank_mul, Thick.hrank_mul, Thick.hl_down_obj_eq, Thick.hl_down_obj_eq, zero_smul, zero_add, zero_add,
      len_kernel, len_cokernel, same, same, ← len_coh, ← len_coh]; rfl
  obtain ⟨T, s, ⟨e⟩⟩ := exists_splits (FinPart.isTri_iff.1 t)
  have m {X : 𝔸.Mod R} {K} (e : X.obj ≅ (𝔸.Q R).obj K) : (cone (M.mul g ⟨_, h⟩ X)).obj ≅ _ := (coneObj _).symm ≪≫ Operation.coneIso _ e
  exact FinPart.isExt_iff.2 ((Splits.isTri (𝔸 := 𝔸) (s.cone _)).isExt.of_iso (m (ShortComplex.π₁.mapIso e)).symm (m (ShortComplex.π₂.mapIso e)).symm
    (m (ShortComplex.π₃.mapIso e)).symm)

theorem mass_sub_le (t : IsExt X Y Z) (lo : σ.below (θ + 2 * π / 3) X) (hi : σ.above θ Z) : σ.mass X ≤ 144 * σ.mass Y := by
  linarith [low_ext σ t.inv (θ + 2 * π / 3) (θ + π), low_eq_zero (hi.shift (θ := θ + π) (-1)) _ le_rfl, low_le σ (θ + π) Y,
    show low σ (θ + 2 * π / 3) X = _ from σ.mass_iso lo.loIso]

variable [Module ℝ G] {A : Rich 𝔸} {z : Fin (r + 1) → ℂ}

def slope (r : ℕ) : ℝ := Thick.speed r * (4 * cost r 1 + 2)

theorem slope_pos (r) : 0 < slope r := by have := cost_twist_constant_pos r 1; unfold slope Thick.speed; positivity

theorem abs_tw_le (ample : IsAmple A h) {ζ : 𝔸.Mod R → ℝ} (add : TriAdditive ζ) (c0 : 0 ≤ c) (le : ∀ X, |ζ X| ≤ c * size h X) (p : 0 ≤ δ) (l : δ ≤ 1)
    (d : Dom A (δ • h) g) (X) : |ζ ((tw 𝔸 R g).obj X) - ζ X| ≤ c * slope r * (δ * size h X) := by
  have : Same ample.axes 𝔸 := Same.symm inferInstance
  have v : 1 ≤ Thick.speed r := by unfold Thick.speed; norm_cast; exact Nat.succ_le_of_lt (by positivity)
  obtain large | l := le_or_gt (1 / 2) δ
  · have := size_nonneg h X; have := cost_twist_constant_pos r 1
    grw [abs_sub, le, le, size_tw ample.nef (d.of_le ample.nef l), slope, ← v, ← large, ← sub_nonneg]; ring_nf; positivity
  have key {δ : ℝ} {b} (p : 0 < δ) (l : δ ≤ 1) (u : b ∈ A.nef) (d : δ • h - b ∈ A.nef) (X) :
      |ζ ((tw 𝔸 R b).obj X) - ζ X| ≤ c * Thick.speed r * (size h X * (2 * δ)) := by
    obtain ⟨Y, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (switch (𝔸 := ample.axes) 𝔸) X
    have n0 : 0 < ⌊δ⁻¹⌋₊ := Nat.floor_pos.2 ((one_le_inv₀ p).2 l)
    have s (Y : ample.axes.Mod R) : size h ((switch 𝔸).obj Y) = ‖Y‖ := (size_switch Y).trans (size_polar Y)
    have one {ζ : 𝔸.Mod R → ℝ} (add : TriAdditive ζ) (le : ∀ X, |ζ X| ≤ c * size h X) : ζ ((tw 𝔸 R b).obj X) - ζ X ≤ c * Thick.speed r * (size h X * (2 * δ)) := by
      rw [← add.iso (twZero rfl _ |> (switch 𝔸).mapIso |>.trans e), ← add.iso ((switchTw b Y).symm ≪≫ Functor.mapIso _ e), ← (isSize_size h).iso e, s]
      refine (Thick.test_tw_le (a := 0) (b := b) ample.rich.toAmple (add.comp (switch 𝔸)) c0 (fun Y => s Y ▸ le _) (zero_mem _) (by simpa using ample.nef)
        (by simpa using u) ?_ n0 Y).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by simp)) (by positivity))
      · convert add_mem (nsmul_mem d ⌊δ⁻¹⌋₊) (A.nef.smul_mem (r := 1 - ⌊δ⁻¹⌋₊ * δ) (by grw [Nat.floor_le (by positivity)]; simp [p.ne']) ample.nef) using 1
        exacts [rfl, by rw [IsAmple.axes_h]; module]
      · have := (inv_lt_iff_one_lt_mul₀ p).1 (Nat.lt_floor_add_one δ⁻¹)
        rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith [Nat.one_le_cast (α := ℝ).2 n0]
    exact abs_le.2 ⟨by linarith [one (ζ := (-ζ ·)) (fun _ _ _ t => by simp only [add t, neg_add]) (by simpa using le)], one add le⟩
  refine ge_of_tendsto (((by fun_prop : Continuous fun δ => c * slope r * (δ * size h X)).tendsto δ).mono_left nhdsWithin_le_nhds)
    (mem_of_superset (Ioo_mem_nhdsGT l) fun x ⟨a, b⟩ => ?_)
  replace d := d.of_le ample.nef a.le
  have x0 := p.trans_lt a
  have k₁ := key x0 (by linarith) d.nef (by simp) X
  have k₂ := key (δ := 2 * x) (by positivity) (by linarith) d.2 (by convert d.1 using 1; module) ((tw 𝔸 R g).obj X)
  grw [add.iso (twAdd (add_sub_cancel ..) X), size_tw ample.nef (d.of_le (y := 1) ample.nef (by linarith)), abs_sub_comm] at k₂
  exact (abs_sub_le ..).trans ((add_le_add k₂ k₁).trans_eq (by unfold slope; ring))

variable (A) in
structure Below (h : G) (c w : ℝ) (X E : 𝔸.Mod R) : Prop where
  pos : 0 < w
  nonneg : 0 ≤ c
  size : w * size h X ≤ c * size h E
  loss {δ : ℝ} {g : G} (s : B) : 0 ≤ δ → δ ≤ 1 → Dom A (δ • h) g → w * loss h g s X ≤ c * (loss h g s E + δ * Transport.size h E)

namespace Below

theorem refl : Below A h 1 1 E E := ⟨one_pos, zero_le_one, le_rfl, fun _ p _ _ => by linarith [mul_nonneg p (size_nonneg h E)]⟩

theorem mono (a : Below A h c w X E) (l : c ≤ c') : Below A h c' w X E := have := size_nonneg h E
  ⟨a.1, a.2.trans l, by grw [a.3, l], fun {_ g} s p q d => by have := loss_nonneg h g s E; grw [a.4 s p q d, l]⟩

theorem trans (b : Below A h c' w' Y X) (a : Below A h c w X E) : Below A h (2 * c * c') (w * w') Y E := by
  have := a.1; have := a.2; have := b.2; have := size_nonneg h E
  refine ⟨mul_pos a.1 b.1, by positivity, ?_, fun {δ g} s p q d => ?_⟩
  · grw [mul_assoc, b.3, mul_left_comm, a.3, ← sub_nonneg]; ring_nf; positivity
  · have := loss_nonneg h g s E
    grw [mul_assoc, b.4 s p q d, mul_left_comm, mul_add w, mul_left_comm w, a.3, a.4 s p q d, ← sub_nonneg]; ring_nf; positivity

theorem third (a : Below A h c 1 X E) (t : IsExt X E Z) : Below A h (c + 1) 1 Z E :=
  ⟨one_pos, by linarith [a.2], by linarith [a.3, (isSize_size h).le₃ t], fun {_ g} s p q d => by
    linarith [a.4 s p q d, (isSize_loss h g s).le₃ t, mul_nonneg p (size_nonneg h E)]⟩

theorem of_smul (a : Below A (K • h) c w X E) (nef : h ∈ A.nef) (one : 1 ≤ K) : Below A h (cost r 1 * (c * cost r K)) w X E := by
  have := a.1; have := a.2; have := cost_twist_constant_pos r 1; have := cost_twist_constant_pos r K
  have n := A.nef.smul_mem (zero_le_one.trans one) nef
  have d : Dom A ((1 : ℝ) • K • h) h := (Dom.of_abs (x := 1) (y := K) nef (by simpa)).congr
  refine ⟨a.1, by positivity, ?_, fun {δ g} s p q e => ?_⟩
  · grw [size_le n d, mul_left_comm, a.3, size_le nef (.refl n)]; linarith
  · grw [loss_le n d, mul_left_comm, a.4 s p q (e.of_le nef (le_mul_of_one_le_right p one)).congr, size_le nef (.refl n), loss_le nef (.refl n)]; linarith

theorem twist (nef : h ∈ A.nef) (d : Dom A (K • h) g) (E : 𝔸.Mod R) : Below A h (cost r K) 1 ((tw 𝔸 R g).obj E) E :=
  ⟨one_pos, (cost_twist_constant_pos ..).le, by simpa using size_tw nef d E, fun s p _ _ => by
    grw [loss_tw nef d, one_mul, ← mul_nonneg p (size_nonneg h E), add_zero]; exact (cost_twist_constant_pos ..).le⟩

end Below

variable (A) in
structure Lens (σ : Stability (𝔸.Mod R)) (θ ε : ℝ) (k : G) where
  V : Ordinary 𝒜
  j : ℤ
  w : ℝ
  pos : 0 < w
  length : V.length ≤ 4 * (r + 1)
  shift : |(j : ℝ) * π - θ| ≤ (2 * r + 3) * π
  short : V.IsIn {g | Dom A k g}
  ranks (X : 𝔸.Mod R) (g : G) (J : Finset ℤ) :
    ∑ n ∈ J, |w * len ((coh n ((V.apply X)⟦j⟧)).obj g) - σ.rk (θ + n * π) ((tw 𝔸 R g).obj X)| ≤ ε * σ.mass ((tw 𝔸 R g).obj X)

theorem IsSharp.lens (f : IsSharp A h C z σ) (n : cos θ ≠ 0) (p : 0 < ε) (q : 0 < δ) : Nonempty (Lens A σ θ ε (δ • h)) := by
  obtain ⟨m, a, b⟩ := (existsUnique_sub_zsmul_mem_Ico pi_pos θ (-(π / 2))).exists
  rw [zsmul_eq_mul] at a b
  obtain ⟨k⟩ := f.kernel (θ := θ - m * π) (abs_lt.2 ⟨a.lt_of_ne fun e => n (cos_eq_zero_iff.2 ⟨m - 1, by push_cast; linarith⟩), by linarith⟩) p q
  refine ⟨k.V, m + middle r, k.w, k.pos, k.length, ?_, k.short, fun X g J => le_of_eq_of_le ?_ (k.ranks _ (J.map (addRightEmbedding (m + middle r))))⟩
  · have := mul_nonneg r.cast_nonneg pi_pos.le
    simp only [middle, abs_le]; push_cast; constructor <;> linarith [pi_pos]
  rw [sum_map]
  refine sum_congr rfl fun n _ => ?_
  rw [len_coh, homologyLength_shift, hl_apply_twist_eq]; congr 3; simp [centre]; ring

def lensCostConstant (r : ℕ) (C : ℝ) : ℝ := (r + 1) * (2 * (C * cost r r))

namespace Lens
variable (L : Lens A σ θ ε k)

def on (X : 𝔸.Mod R) : 𝔸.Mod R := (L.V.apply X)⟦L.j⟧

theorem abs_le (X g) (n : ℤ) : |L.w * len ((coh n (L.on X)).obj g) - σ.rk (θ + n * π) ((tw 𝔸 R g).obj X)| ≤ ε * σ.mass ((tw 𝔸 R g).obj X) := by
  simpa using! L.ranks X g {n}

theorem row_le (X g) : L.w * row (L.on X) g ≤ (1 + ε) * σ.mass ((tw 𝔸 R g).obj X) := hasSum_le_of_sum_le ((hasSum_row ..).mul_left _) fun J => by
  grw [one_add_mul, ← L.ranks X g J, ← Hall.Angles.Ordinary.sum_rk_le (θ := θ) (J := J), ← sum_add_distrib]
  exact sum_le_sum fun _ _ => sub_le_iff_le_add'.1 (le_abs_self _)

theorem euler (X g) : |L.w * (L.on X).obj.chi g - σ.proj θ ((tw 𝔸 R g).obj X)| ≤ ε * σ.mass ((tw 𝔸 R g).obj X) := by
  obtain ⟨N, e, l⟩ := ((proj_eq_sum σ θ ((tw 𝔸 R g).obj X)).and (chi_eq_sum (L.on X) g)).exists
  rw [e, l, mul_sum, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans (le_of_eq_of_le (sum_congr rfl fun n _ => by rw [mul_left_comm, ← mul_sub]; simp [on]) (L.ranks X g _))

theorem size_le (f : IsSharp A h C z σ) (l : ε ≤ 1) (X) : L.w * size h (L.on X) ≤ lensCostConstant r C * size h X := by
  have := f.one_le
  grw [size_eq_sum, mul_sum, sum_le_card_nsmul _ _ (2 * (C * (cost r r * size h X))) fun n m => ?_]
  · simp [lensCostConstant, mul_assoc]
  have := σ.mass_nonneg ((tw 𝔸 R (n • h)).obj X)
  grw [L.row_le, l, one_add_one_eq_two, f.mass_le,
    size_tw f.ample.nef (K := r) ((Dom.of_abs (x := n) (y := r) f.ample.nef (by simpa using mem_range_succ_iff.1 m)).congr rfl)]

theorem below (f : IsSharp A h C z σ) (M : Moves 𝒜 .univ) (l : ε ≤ 1) (X) : Below A h (lensCostConstant r C) L.w (L.on X) X := by
  have c0 : 0 ≤ lensCostConstant r C := by have := f.one_le; have := cost_twist_constant_pos r r; unfold lensCostConstant; positivity
  refine ⟨L.pos, c0, L.size_le f l X, fun {δ g} s p _ _ => ?_⟩
  obtain ⟨Θ, comm, e, -⟩ := exists_cone (𝔸 := 𝔸) (R := R) M g s
  grw [on, (isSize_loss ..).shift, ← e, ← (isSize_size h).iso (comm.apply L.V X).some, ← (isSize_size h).shift _ L.j, ← on, L.size_le f l, e,
    ← mul_nonneg p (size_nonneg h X), add_zero]

end Lens

def cutCostErrorConstant (r : ℕ) (C : ℝ) : ℝ := 144 * C ^ 2 * (6 + 5 * C ^ 2 * slope r + 16 * C * (1 + cost r 1))

theorem mul_sq_le_cutConstant_for_cost (one : 1 ≤ C) : 864 * C ^ 2 ≤ cutCostErrorConstant r C := by
  have := slope_pos r; have := cost_twist_constant_pos r 1; rw [cutCostErrorConstant, ← sub_nonneg]; ring_nf; positivity

namespace IsSharp
variable (f : IsSharp A h C z σ) (M : Moves 𝒜 .univ)
include f

theorem rk_on (θ X) : σ.rk θ ((M.on 0).obj X) = σ.rk θ X := by
  have dense : Dense {θ | cos θ ≠ 0} := Set.Countable.dense_compl ℝ <| (Set.countable_range fun k : ℤ => (2 * k + 1) * π / 2).mono fun _ e =>
    (cos_eq_zero_iff.1 e).imp fun _ => Eq.symm
  refine congrFun (Continuous.ext_on (f := (σ.rk · _)) (g := (σ.rk · X)) dense (by fun_prop) (by fun_prop) fun θ m => eq_of_forall_dist_le fun ε pos => ?_) θ
  obtain ⟨δ, δ0, l⟩ := exists_pos_mul_lt pos (σ.mass ((M.on 0).obj X) + σ.mass X)
  obtain ⟨L⟩ := f.lens m δ0 one_pos
  have h X := L.abs_le X 0 0
  simp only [σ.mass_iso (twZero rfl _), σ.rk_iso (twZero rfl _), len_coh, abs_le, Lens.on, homologyLength_shift, Int.cast_zero, zero_mul, add_zero] at h
  have h' := h ((M.on 0).obj X)
  rw [show (L.V.apply ((M.on 0).obj X)).obj.hl 0 _ = _ from
    (Large.cohomologyLength_congr₂ ((isFin _).ι.mapIso ((M.commutes_on 0).apply L.V X).some) 0 (0 + L.j)).trans (M.homologyLength_on_obj ..), add_zero] at h'
  exact abs_le.2 ⟨by linarith [h X], by linarith [h X]⟩

theorem proj_on (θ g X) : σ.proj θ ((M.on g).obj X) = σ.proj θ ((tw 𝔸 R g).obj X) := by
  obtain ⟨N, a, b⟩ := ((proj_eq_sum σ θ ((M.on g).obj X)).and (proj_eq_sum σ θ ((tw 𝔸 R g).obj X))).exists
  simp only [a, b, ← σ.rk_iso (M.onTw g X), f.rk_on]

include M

theorem cut (t : IsExt X Y Z) (lo : σ.below (θ + 2 * π / 3) X) (hi : σ.above θ Z) : Below A h (cutCostErrorConstant r C) 1 X Y := by
  have one := f.one_le; have := slope_pos r; have := cost_twist_constant_pos r 1; have := size_nonneg h Y
  have big := mul_sq_le_cutConstant_for_cost (r := r) one
  have sz : size h X ≤ 144 * C ^ 2 * size h Y := by grw [f.le_mass, mass_sub_le t lo hi, f.mass_le]; linarith
  refine ⟨one_pos, le_trans (by positivity) big, by grw [one_mul, sz, ← big]; gcongr; norm_num, fun {δ g} s p l d => ?_⟩
  have := loss_nonneg h g s Y
  obtain large | small := le_or_gt 1 (16 * C * δ)
  · grw [large, loss_le_size f.ample.nef (d.of_le f.ample.nef l), sz, cutCostErrorConstant, ← sub_nonneg]
    exacts [by ring_nf; positivity, loss_nonneg ..]
  obtain ⟨Θ, -, same, tri, ext⟩ := exists_cone (𝔸 := 𝔸) (R := R) M g s
  have T := turns_of_rk (f.rk_on M)
  have T' : σ.Turns σ.toSlicing _ (π / 48) := (f.turns p d).mono (by linarith [pi_gt_three])
  have a : σ.below (θ + 5 * π / 24 + π / 2) (Θ X) := (tri X).below₃ (T.below lo) ((T.below (T'.below lo)).of_iso (M.onTw g X)).mono
  have z : σ.above (θ - π / 24 - π) (Θ Z) := (tri Z).above₃ (T.above hi) ((T.above (T'.above hi)).of_iso (M.onTw g Z)).mono
  have pr φ : |σ.proj φ (Θ X)| ≤ C * slope r * (δ * size h X) := by
    have add := σ.proj_additive φ
    rw [← sub_eq_of_eq_add' (add (tri X)), f.proj_on, f.proj_on, add.iso (twZero rfl X)]
    exact abs_tw_le f.ample add (by positivity) (fun X => (Rate.Fast.abs_proj ..).trans (f.mass_le X)) p l d X
  have key : σ.mass (Θ X) ≤ 864 * σ.mass (Θ Y) + 5 * (C * slope r * (δ * size h X)) := by
    linarith [mass_le_wide a, low_ext σ (ext t).inv (θ + 5 * π / 24 - π / 3) (θ - π / 24), low_eq_zero (z.shift (θ := θ - π / 24) (-1)) _ le_rfl,
      low_le σ (θ - π / 24) (Θ Y), abs_le.1 (pr (θ + 5 * π / 24)), abs_le.1 (pr (θ + 5 * π / 24 - π / 2))]
  grw [← same, f.le_mass, key, f.mass_le, same, sz, cutCostErrorConstant, ← sub_nonneg]; ring_nf; positivity

theorem isFrame (l : cutCostErrorConstant r C ≤ K) : IsFrame A h K σ := by
  have le : C ≤ K := by nlinarith [mul_sq_le_cutConstant_for_cost (r := r) f.one_le, f.one_le]
  exact ⟨f.one_le.trans le, f.complete, fun X => by grw [f.mass_le, le]; exact size_nonneg .., fun X => by grw [f.le_mass, le]; simp,
    fun p d => (f.turns p d).mono (by gcongr), f.narrow, fun s t lo hi p q d => by simpa using ((f.cut M t lo hi).mono l).loss s p q d, fun {X g δ} p q d => by
      have := f.one_le; have := slope_pos r; have := cost_twist_constant_pos r 1; have := σ.mass_nonneg X
      have k θ := abs_tw_le f.ample (σ.proj_additive θ) (by positivity) (fun X => (Rate.Fast.abs_proj ..).trans (f.mass_le X)) p q d X
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add (le_of_eq_of_le (by simp [Stability.proj]) (k 0)) (le_of_eq_of_le (by simp [Stability.proj]) (k (π / 2)))).trans ?_)
      have one : 1 ≤ 5 * C ^ 2 := by nlinarith
      grw [f.le_mass, ← l, cutCostErrorConstant, ← one, ← sub_nonneg]; ring_nf; positivity⟩

end IsSharp

theorem exists_isFrame (r : ℕ) [NeZero r] : ∃ C, ∀ (i : Case r) (_ : Moves i.𝒜 .univ) (h : i.G), IsAmple i.A h → ∃ σ : Stability (i.𝔸.Mod i.c.R), IsFrame i.A h C σ :=
  let ⟨_, _, _, _, e⟩ := exists_sharp r; ⟨_, fun i M h a => (e i h a).imp fun _ f => f.isFrame M le_rfl⟩

end FormsAsCovers.Summit.Transport.Frame
