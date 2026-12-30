import Gln.GaussianModel.FormsAsCovers.PresentedModules.ThickComplexes.Complex
import Gln.GaussianModel.FormsAsCovers.RankModules.Heart.TwistContinuity
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.ThickComplexes.CutPreservesThickness

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Language.Thick
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Filter Topology FormsAsCovers.Tests FormsAsCovers.Tests.Mods Finset Real
open RamanujanBound.Descent (cone toCone tri_cone ext_cone nine)
open FormsAsCovers.Infinity.Thickness (cos_maximalWidth)

theorem mass_le_proj {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [IsTriangulated D] {σ : Stability D} {θ} {X Y Z : D} (t : IsExt X Y Z) (lo : σ.below (θ + π / 2 + π / 8) X) (hi : σ.above (θ - π) Z) :
    σ.mass X ≤ (σ.proj (θ + 7 * π / 48) X + 8 * σ.mass Y) / cos (23 * π / 48) := by
  have u := σ.mass_lo_ext t.inv (a := θ) (b := θ - π / 3) (w := π / 3) ⟨by angles, by angles⟩
  rw [cos_pi_div_three, σ.isNorm.zero (Slicing.isZero_lo.2 (hi.shift (θ := θ) (-1)))] at u
  have v := σ.mass_mul_cos_le' (θ := θ + 7 * π / 48) (w := 23 * π / 48) (lo.between_hi (θ - π / 3)).mono (by angles) (by angles)
  rw [le_div_iff₀ cos_maximalWidth, ← σ.mass_lo_add_hi (θ - π / 3) X]
  linarith [σ.proj_additive (θ + 7 * π / 48) (σ.isExt (θ - π / 3) X), σ.mass_lo_le θ Y,
    (abs_le.1 ((σ.abs_proj_le (θ + 7 * π / 48) (σ.lo (θ - π / 3) X)).trans (σ.norm_Z_le _))).1,
    mul_le_of_le_one_right (σ.mass_nonneg (σ.lo (θ - π / 3) X)) (cos_le_one (23 * π / 48))]

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {R : Type} [Ring R] [BigLength R] {X Y Z : 𝔸.Mod R}

theorem exists_support (X : 𝔸.Mod R) : ∃ J : Finset ℤ, (∀ j ∉ J, ∀ n ∈ range (r + 1), X.obj.hl (n • 𝔸.h) j = 0) ∧
    HasSum (fun j => ∑ n ∈ range (r + 1), (X.obj.hl (n • 𝔸.h) j).toReal) ‖X‖ := by
  choose N k using fun n : ℕ => exists_degrees X.2 (n • 𝔸.h)
  have z (j : ℤ) (l : (range (r + 1)).sup N < |j|) (n) (m : n ∈ range (r + 1)) := k n j (l.trans_le' (Nat.cast_le.2 (le_sup m)))
  generalize (range (r + 1)).sup N = N at z
  have o (j) (m : j ∉ Icc (-N : ℤ) N) := z j (by rwa [← not_le, abs_le, ← mem_Icc])
  refine ⟨_, o, ?_⟩
  convert hasSum_sum fun n (m : n ∈ range (r + 1)) => (summable_of_ne_finset_zero (L := .unconditional ℤ) (f := fun j => (X.obj.hl (n • 𝔸.h) j).toReal)
    fun j i => congrArg _ (o j i n m)).hasSum using 1
  refine (congrArg ENNReal.toReal (esize_eq N fun j l n m => z j l n (mem_range_succ_iff.2 m))).trans ?_
  rw [ENNReal.toReal_sum fun n m => by rw [tsum_eq_sum fun j i => o j i n m]; exact ENNReal.sum_ne_top.2 fun _ _ => cohomologyLength_ne_top₂ X.2 _ _]
  exact sum_congr rfl fun _ _ => ENNReal.tsum_toReal_eq (cohomologyLength_ne_top₂ X.2 _)

theorem homologyLength_cone_eq_sub_hrank (f : X ⟶ Y) (a j) : ((cone f).obj.hl a j).toReal =
    (Y.obj.hl a j).toReal - (hrank f.hom a j).toReal + ((X.obj.hl a (j + 1)).toReal - (hrank f.hom a (j + 1)).toReal) := by
  have k {U V W : 𝔸.Large R} {f : U ⟶ V} {g : V ⟶ W} (t : IsTri f g) (n : V.hl a j ≠ ⊤) : (V.hl a j).toReal = (hrank f a j).toReal + (hrank g a j).toReal := by
    rw [cohomologyLength_eq_hrank_add t] at n ⊢; exact ENNReal.toReal_add (ENNReal.add_ne_top.1 n).1 (ENNReal.add_ne_top.1 n).2
  obtain ⟨w, t⟩ : IsTri f.hom (toCone f).hom := (tri_cone f).map (isFin _).ι
  have t' := Pretriangulated.rot_of_distTriang _ t
  have x := k (f := w) (g := -f.hom⟦1⟧') ⟨_, Pretriangulated.rot_of_distTriang _ t'⟩ (cohomologyLength_shift₂ X.obj 1 a j ▸ cohomologyLength_ne_top₂ X.2 _ _)
  rw [cohomologyLength_shift₂, hrank_neg, hrank_shift] at x
  linarith [k ⟨w, t⟩ (cohomologyLength_ne_top₂ Y.2 _ _), k (f := (toCone f).hom) (g := w) ⟨_, t'⟩ (cohomologyLength_ne_top₂ (cone f).2 _ _)]

theorem norm_cone (f : X ⟶ Y) {k} (h : HasSum (fun j => ∑ n ∈ range (r + 1), ((X.obj.hl (n • 𝔸.h) j).toReal - (hrank f.hom (n • 𝔸.h) j).toReal)) k) :
    ‖cone f‖ = ‖Y‖ - ‖X‖ + k + k := (exists_support _).choose_spec.2.unique <| by
  convert (((exists_support Y).choose_spec.2.sub (exists_support X).choose_spec.2).add h).add ((Equiv.addRight (1 : ℤ)).hasSum_iff.2 h) using 2
  simp [homologyLength_cone_eq_sub_hrank, sum_add_distrib]

theorem le_norm_cone (a b x j) : len ((coh j X).obj b) ≤ rank ((coh j X).act a b x) + ‖cone (mul a b x X)‖ := by
  have k := homologyLength_cone_eq_sub_hrank (mul a b x X) 0 j
  have l := (single_le_sum (fun _ _ => ENNReal.toReal_nonneg) (mem_range.2 r.succ_pos)).trans
    (le_hasSum (exists_support (cone (mul a b x X))).choose_spec.2 j fun _ _ => by positivity)
  have e (a : G) : (0 : ℤ) • 𝔸.h + a = a := by simp
  rw [hrank_mul, hrank_mul, hl_down_obj_eq, hl_down_obj_eq, ← len_coh (X := X), ← len_coh (X := X), e, e] at k
  rw [zero_smul] at l
  linarith [rank_le_src ((coh (j + 1) X).act a b x)]

theorem koszul_fwdDiff {ζ : 𝔸.Mod R → ℝ} (add : TriAdditive ζ) {g n} {M : ℕ → 𝔸.Mod R} (k : IsKoszul g n M) (a : G) :
    (fwdDiff 1)^[n] (fun j : ℕ => ζ ((tw (a + j • g)).obj (M 0))) = 0 := by
  induction n generalizing M a with
  | zero => exact funext fun _ => add.zero (Functor.map_isZero _ (k.1 0 le_rfl))
  | succ n ih =>
    rw [Function.iterate_succ_apply, ← ih k.tail (a + g)]
    refine congrArg _ (funext fun j => ?_)
    rw [fwdDiff, show a + (j + 1) • g = a + g + j • g by module, add (k.ext (b := a + j • g) (by abel)), add_sub_cancel_left]

variable [Module ℝ G] (A : Ample 𝔸) {a b : G} {n : ℕ}

def speed (r : ℕ) : ℝ := 2 * 2 ^ (r + 1) * (2 * (r + 2 : ℕ)) ^ twistCostConstant r

theorem test_tw_le {ζ : 𝔸.Mod R → ℝ} {c} (add : TriAdditive ζ) (p : 0 ≤ c) (le : ∀ X, |ζ X| ≤ c * ‖X‖) (u : a ∈ A.nef) (v : 𝔸.h - a ∈ A.nef)
    (x : b - a ∈ A.nef) (y : 𝔸.h - n • (b - a) ∈ A.nef) (pos : 0 < n) (X) : ζ ((tw b).obj X) - ζ ((tw a).obj X) ≤ c * speed r * (‖X‖ / n) := by
  obtain ⟨M, rfl, k⟩ := A.koszul x X
  have := le_of_abs_le <| Labels.abs_step_le pos _ (koszul_fwdDiff add k a) fun j l => (le _).trans <| mul_le_mul_of_nonneg_left
    (norm_tw_le A (n := r + 2) (by omega) (add_mem (nsmul_mem A.mem _) (add_mem u (nsmul_mem x j))) (by
      convert add_mem (add_mem v (nsmul_mem y (r + 1))) (A.nef.smul_mem (sub_nonneg.2 (Nat.cast_le (α := ℝ) |>.2 l)) x) using 1
      module) (.refl _)) p
  rw [one_smul, zero_smul, add_zero, add_sub_cancel] at this
  rw [← mul_div_assoc, le_div_iff₀ (mod_cast pos), speed]
  linear_combination this + 2 * c * (2 * (r + 2 : ℕ) : ℝ) ^ twistCostConstant r * FinPart.norm_nonneg (M 0)

variable [NeZero r] {s : Scale r} {σ : Stability (𝔸.Mod R)} {θ : ℝ}

variable (s σ) in
structure IsUsual : Prop where
  standard : Standard s σ
  one_le : 1 ≤ s.v

theorem IsUsual.mild (k : IsUsual s σ) : IsMild σ := fun _ _ b =>
  (neg_one_zsmul 𝔸.h ▸ (k.standard.turns_twist (n := -1) (by simpa using k.one_le)).below b).mono (by linarith [s.le, two_le_pi])

omit A in
variable (s) in
theorem mass_up (X : (space r).Mod R) : letI m := (s.lines R).mass ((FinPart.map (up r R)).obj X); m ≤ s.C ^ 2 * ‖X‖ ∧ ‖X‖ ≤ s.C * m := by
  have e : esize (((space r).U R).obj X.obj) = esize ((up r R).obj X.obj) := esize_iso ((up r R).mapIso (((space r).toSpace.pushId R (fun a => mul_one a)
    (RingHom.congr_fun (g := .id _) (MvPolynomial.ringHom_ext' (Subsingleton.elim ..) (space r).toSpace.ring_x))).app _))
  have p := zero_le_one.trans s.one_le_C
  have u := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (LT.lt.ne X.2)) (e.ge.trans (esize_U_le s X.obj))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal p] at u
  rw [sq, mul_assoc]
  exact ⟨(s.mass_lines_le _).trans (mul_le_mul_of_nonneg_left u p), (ENNReal.toReal_mono (LT.lt.ne ((FinPart.map (up r R)).obj X).2)
    ((le_esize_U X.obj).trans e.le)).trans (s.norm_le_mass_lines _)⟩

def cutCostConstant₂ (s : Scale r) : ℝ := s.C ^ 3 * (speed r + 8) / cos (23 * π / 48)

theorem cone_cut_le (k : IsUsual s σ) (t : IsExt X Y Z) (lo : σ.below (θ + π / 3) X) (hi : σ.above θ Z) (u : a ∈ A.nef) (v : 𝔸.h - b ∈ A.nef)
    (x : b - a ∈ A.nef) (y : 𝔸.h - n • (b - a) ∈ A.nef) (pos : 0 < n) (z : B) :
    ‖cone (mul a b z X)‖ ≤ cutCostConstant₂ s * (‖cone (mul a b z Y)‖ + ‖X‖ / n) := by
  obtain ⟨f, g, t⟩ := t
  let U := FinPart.map (up r R)
  have turn := k.standard.turns_U
  have w : 𝔸.h - a ∈ A.nef := by simpa using add_mem v x
  have l {a} (m : a ∈ A.nef) : (s.lines R).below (θ - π / 8 - s.ε / 8 + π / 2 + π / 8) (U.obj ((down a).obj X)) :=
    ((turn.below (A.below k.mild m lo)).of_iso (U.mapIso (pushIso a X))).mono (by linarith [s.le, two_le_pi])
  have h {a} (m : 𝔸.h - a ∈ A.nef) : (s.lines R).above (θ - π / 8 - s.ε / 8) (U.obj ((down a).obj Z)) :=
    (turn.above (A.lowers k.mild m hi)).of_iso (U.mapIso (pushIso a Z))
  obtain ⟨c, -, e⟩ := nine (t.map (down a)) (t.map (down b)) (mul_comm f a b z)
  have m := mass_le_proj (e.map U) (((ext_cone _).map U).rot.below₂ (l (by simpa using add_mem u x)) ((l u).shift 1))
    (((ext_cone _).map U).rot.above₂ (h v).mono ((h w).shift 1))
  generalize θ - π / 8 - s.ε / 8 + 7 * π / 48 = φ at m
  have add := ((s.lines R).proj_additive φ).comp U
  have d := test_tw_le A (add.comp (FinPart.map (𝔸.toSpace.push R))) (sq_nonneg s.C) (fun E => ((((s.lines R).abs_proj_le ..).trans
    ((s.lines R).norm_Z_le _)).trans (mass_up s _).1).trans_eq congr(_ * ENNReal.toReal $(𝔸.toSpace.esize_push R E.obj))) u w x y pos X
  rw [add.iso (pushIso a X), add.iso (pushIso b X), (s.lines R).proj_additive φ ((ext_cone (mul a b z X)).map U), add_sub_cancel_left] at d
  have := cos_maximalWidth; have := FinPart.norm_nonneg X; have := FinPart.norm_nonneg (cone (mul a b z Y)); have := s.one_le_C
  have : 0 ≤ speed r := by unfold speed; positivity
  grw [(mass_up s (cone (mul a b z X))).2, m, d, (mass_up s _).1, cutCostConstant₂, ← sub_nonneg]
  generalize cos (23 * π / 48) = c at *
  ring_nf; positivity

variable {N : Narrow 𝒜 𝔸.h}

theorem Narrow.IsThickComplex.small (k : N.IsThickComplex X) (g : G) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ t : ℝ in cocountable, ∀ η > 0, ∃ δ ∈ Set.Ioo 0 η, ∀ z ∈ N.sec δ, ‖cone (Thick.mul (g + (t - δ) • 𝔸.h) (g + t • 𝔸.h) z X)‖ ≤ 3 * ε := by
  let P (t : ℝ) (q : ℚ) := (0 : ℝ) < q ∧ ∀ δ ∈ Set.Ioo (0 : ℝ) q, ∀ z ∈ N.sec δ, ∀ b, g + t • 𝔸.h + δ • 𝔸.h = b →
    ‖cone (Thick.mul (g + t • 𝔸.h) b z X)‖ ≤ ‖(down b).obj X‖ - ‖(down (g + t • 𝔸.h)).obj X‖ + ε + ε
  have : ∀ᶠ t in cocountable, ∃ q, P t q := by
    filter_upwards [eventually_countable_forall.2 fun p : ℤ × ℕ => k p.1 ((p.2 : ℤ) • 𝔸.h + g)] with t k
    obtain ⟨J, z, -⟩ := exists_support ((down (g + t • 𝔸.h)).obj X)
    obtain ⟨η, p, l⟩ := exists_pos_mul_lt pos #(J ×ˢ range (r + 1))
    obtain ⟨u, p, k⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((eventually_all_finset (J ×ˢ range (r + 1))).2 fun i _ => (k i).1 η p)
    obtain ⟨q, p, o⟩ := exists_rat_btwn (Set.mem_Ioi.1 p)
    refine ⟨q, p, fun δ d x m b e => ?_⟩
    have key (j) (n : ℕ) : (((down (g + t • 𝔸.h)).obj X).obj.hl (n • (space r).h) j).toReal -
        (hrank (Thick.mul (g + t • 𝔸.h) b x X).hom (n • (space r).h) j).toReal = len ((coh j X).obj ((n : ℤ) • 𝔸.h + g + t • 𝔸.h)) -
          rank ((coh j X).act ((n : ℤ) • 𝔸.h + g + t • 𝔸.h) ((n : ℤ) • 𝔸.h + g + t • 𝔸.h + δ • 𝔸.h) x) := by
      rw [show n • (space r).h = n from nsmul_one n, hl_down_obj_eq, hrank_mul, len_coh, ← e, ← add_assoc, ← add_assoc, ← add_assoc]
    have s := sum_le_card_nsmul _ _ _ fun i j => sub_le_iff_le_add'.2 (k ⟨d.1, d.2.trans o⟩ i j x m)
    rw [sum_product, nsmul_eq_mul] at s
    rw [norm_cone _ (hasSum_sum_of_ne_finset_zero (s := J) fun j i => sum_eq_zero fun n m => by
      rw [z j i n m, nonpos_iff_eq_zero.1 ((hrank_le_src ..).trans (z j i n m).le), sub_self])]
    simp only [key]
    exact add_le_add (add_le_add le_rfl (s.trans l.le)) (s.trans l.le)
  choose! q w using fun t (h : ∃ q, P t q) => h
  choose v v₀ v₁ using fun t : ℝ => exists_rat_btwn (lt_add_of_pos_right ‖(down (g + t • 𝔸.h)).obj X‖ pos)
  filter_upwards [this, frequently_colour fun t => (∃ q, P t q, q t, v t)] with t x c η p
  obtain ⟨δ, ⟨d₀, d₁⟩, e⟩ := c _ (lt_min p (w t x).1)
  simp only [Prod.mk.injEq, lt_min_iff] at e d₁
  exact ⟨δ, ⟨d₀, d₁.1⟩, fun z m => by
    linarith [(w _ (e.1.mpr x)).2 δ ⟨d₀, e.2.1 ▸ d₁.2⟩ z m (g + t • 𝔸.h) (by module), v₀ t, e.2.2 ▸ v₁ (t - δ)]⟩

include A in
theorem Narrow.IsThickComplex.cut (h : N.IsThickComplex Y) (k : IsUsual s σ) (t : IsExt X Y Z) (lo : σ.below (θ + π / 3) X) (hi : σ.above θ Z) :
    N.IsThickComplex X ∧ N.IsThickComplex Z := by
  suffices x : N.IsThickComplex X from ⟨x, N.triClass.ext₃ t x h⟩
  refine N.of_small A fun g u v j => ?_
  filter_upwards [N.eventually_good (coh j X) g, eventually_countable_forall.2 fun n : ℕ => h.small g (Nat.one_div_pos_of_nat (n := n))] with x good c ⟨x₀, x₁⟩
  refine (N.thinLen_nonneg ..).antisymm' (le_of_forall_pos_le_add fun ε p => ?_)
  have pc : 0 ≤ cutCostConstant₂ s := by have := cos_maximalWidth; have := s.one_le_C; unfold cutCostConstant₂ speed; positivity
  obtain ⟨n, l⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (cutCostConstant₂ s * (3 + ‖X‖))).eventually_le_const
    (u := ε / 2) (by simpa)).exists
  obtain ⟨δ, ⟨d₀, d₁⟩, c⟩ := c n _ (lt_min x₀ (Nat.one_div_pos_of_nat (n := n)))
  obtain ⟨z, m, i⟩ := good.into _ (half_pos p) δ d₀
  rw [lt_min_iff, lt_div_iff₀ n.cast_add_one_pos] at d₁
  have nef {t : ℝ} (p : 0 ≤ t) := A.nef.smul_mem p A.mem
  have low := add_mem u (nef (sub_nonneg.2 d₁.1.le))
  have top {t : ℝ} (l : t ≤ 2⁻¹) : 𝔸.h - (g + t • 𝔸.h) ∈ A.nef := by convert add_mem v (nef (sub_nonneg.2 l)) using 1; module
  have w := cone_cut_le A k t lo hi low (top x₁.le) (by convert nef d₀.le using 1; module)
    (by convert nef (sub_nonneg.2 d₁.2.le) using 1; module) (Nat.add_one_pos n) z
  grw [c z m] at w
  push_cast at w
  rw [show g + x • 𝔸.h - δ • 𝔸.h = g + (x - δ) • 𝔸.h by module] at i
  unfold thinLen
  linear_combination le_norm_cone (X := X) (g + (x - δ) • 𝔸.h) (g + x • 𝔸.h) z j + w + l + i

end FormsAsCovers.Language.Thick
