import Gln.GaussianModel.Varieties.Fibre.Generic.SolutionDimension
import Gln.GaussianModel.Varieties.CycleClasses.RiemannRoch
import Gln.GaussianModel.Varieties.Contraction.PlaceFamilies

noncomputable section
namespace GaussianVarieties.Fibre.Generic
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety TensorProduct Finset GaussianVarieties.Class Jets
open Fintype (card)

variable {F R α ι : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {S : Blocks} {Y : Variety Qbar} [e : Embedded Y S] [Fintype α]
  {s : S.ι → ℕ} {c : ℕ} {γ : Germs F R} {W : Problem S F α}

def stretch {F : Type} (r : S.ι → ℝ) (W : Problem S F α) : Problem S F α := Prod.map (fun m k => (m k).map fun p => (p.1, r k * p.2)) id '' W

omit [Fintype α] in
theorem stretch_stretch {F : Type} (r t : S.ι → ℝ) (W : Problem S F α) : stretch r (stretch t W) = stretch (r * t) W := by
  simp [stretch, Set.image_image, Prod.map, Function.comp_def, mul_assoc]

theorem ideal_stretch {r : S.ι → ℝ} {u v : S.ι → ℕ} (h : ∀ k, r k * u k = v k) (m : S.Mark) : Blocks.Mark.ideal (fun k => (m k).map fun p => (p.1, r k * p.2)) u = m.ideal v := by
  simp only [Blocks.Mark.ideal, Factor.Mark.ideal, Factor.Mark.product, List.map_map, Function.comp_def, ← h, mul_assoc, mul_left_comm]

theorem sol_stretch {r : S.ι → ℝ} {u v : S.ι → ℕ} (h : ∀ k, r k * u k = v k) (W : Problem S R α) : (stretch r W).sol u = W.sol v := funext fun _ => Submodule.ext fun _ => by
  simp only [Problem.mem_sol, stretch, Set.forall_mem_image, Prod.map, ideal_stretch h, id]

theorem sols_stretch {r : S.ι → ℝ} {u v : S.ι → ℕ} (h : ∀ k, r k * u k = v k) (W : Problem S R α) : sols u (stretch r W) = sols v W := Submodule.ext fun _ => by
  simp only [mem_sols, stretch, Set.forall_mem_image, Prod.map, ideal_stretch h, id]

theorem limit_stretch [Fintype ι] {μ} {a : ι → _} (t : Problem.Tame (S := S) μ a) (r) : γ.limit (fun W => μ (stretch r W)) W = γ.limit μ (stretch r W) := by
  have (V : Problem S F α) (θ : F → R) : stretch r (V.map θ) = (stretch r V).map θ := Set.image_comm fun _ => rfl
  have k (p) := (γ.tendsto_lift t (show (stretch r (W.part p)).Finite from (W.part_finite p).image _)).limUnder_eq
  rw [Germs.limit]; simp only [this, k]
  exact (Problem.tendsto_image _ (γ.limit μ) (γ.tendsto_limit_part t (stretch r W))).limUnder_eq

variable (s) in
def scaledDefect (a : S.ι → ℝ) (P : Problem S R α) (u : S.ι → ℕ) : ℝ := (stretch (s ·)⁻¹ P).homology (s * u) (ceil a (s * u))

theorem sol_shrink (pos : ∀ k, 0 < s k) (P : Problem S R α) (u) : (stretch (s ·)⁻¹ P).sol (s * u) = P.sol u := sol_stretch (by simp [(pos _).ne']) P

theorem size_shrink (pos : ∀ k, 0 < s k) (a P u) : Problem.size a (stretch (s ·)⁻¹ P : Problem S R α) (s * u) = Problem.size (fun k => a k * s k) P u := by
  rw [Problem.size, sol_shrink pos]; exact congrArg (fun g => rdim R (P.sol u g)) (by simp [mul_assoc])

theorem tame_flaw_of_pos (pos : ∀ k, 0 < s k) (a) : Problem.Tame (scaledDefect (R := R) (α := α) s a) fun (T : Finset (Fin (S.width + 1))) k => (a k + #T) * s k := by
  refine ⟨fun P u => ?_, fun u l => ?_⟩ <;> simp only [← size_shrink pos]
  exacts [(Problem.tame_homology a).le (stretch _ P) (s * u), (Problem.tame_homology a).sub_le (s * u) (Set.image_mono l)]

theorem defectAt_one (d : ℕ) : γ.defectAt 1 W d = γ.defect W fun _ => d := by
  simp only [Germs.defect, ← Nat.cast_mul, Int.ceil_natCast]; simp [Germs.defectAt, Blocks.vol]

theorem defectAt_eq (pos : ∀ k, 0 < s k) (d : ℕ) : γ.defectAt s W d = γ.limit (scaledDefect s fun _ => d) (stretch (s ·) W) / S.vol (s ·) := by
  rw [← limit_stretch (tame_flaw_of_pos pos _)]
  refine congrArg (γ.limit · W / _) (funext₂ fun P u => ?_)
  simp only [scaledDefect, stretch_stretch]; unfold ceil; simp only [← Nat.cast_mul, Int.ceil_natCast]; simp [stretch, (pos _).ne', Prod.map]

variable (s) in
abbrev spot (b : ℕ) (k : S.ι) : ℝ := b * s k

variable (s) in
abbrev above (a : S.ι → ℝ) (b : ℕ) (k : S.ι) : ℝ := (a k + b) * s k

theorem ceil_above (a b u) : ceil (above s a b) u = ceil a (s * u) + b • intCastVector₂ (s * u) := funext fun k => .trans (by simp [ceil, add_mul, mul_assoc]) (Int.ceil_add_intCast ..)

theorem ceil_spot (b u) : ceil (spot s b) u = b • intCastVector₂ (s * u) := by rw [← nsmul_ints_mul_ints, ← ceil_mul_eq_mul_ints]; simp

namespace Subbundle
variable (B : Subbundle Y s c) (pos : ∀ k, 0 < s k)
include pos

theorem euler_le (P : Problem S R α) (a) (b n : ℕ) {u} (r : Retract _ Y (s * u) c (B.ρ u)) :
    ∑ T : Finset (Fin (S.width + 1)), (-1) ^ (#T + n) * B.size (above s a (b + (S.width + 2) * (c + 2) + #T)) P u ≤ loss (Fin (S.width + 1)) (c + 1) * 2 ^ (S.width + 1) * (S.width + 2) *
      (B.w u * card (B.ι u) * ∑ d ∈ range (2 * ((S.width + 2) * (c + 2)) + 1), scaledDefect s (a · + (b + d : ℕ)) P u) := by
  have := r.euler_le (W := stretch (s ·)⁻¹ P) (g := ceil (above s a (b + (S.width + 2) * (c + 2))) u) (ε := ∑ d ∈ range (2 * ((S.width + 2) * (c + 2)) + 1), scaledDefect s (a · + (b + d : ℕ)) P u)
    (fun q l => by
      obtain ⟨d, k⟩ := Int.le.dest (abs_le.1 l).1
      refine le_of_eq_of_le ?_ (single_le_sum (f := fun d => scaledDefect s (a · + (b + d : ℕ)) P u) (fun _ _ => Problem.homology_nonneg)
        (mem_range_succ_iff (a := d).2 (by zify; linarith [(abs_le.1 l).2])))
      refine congrArg (fun g => (stretch _ P).homology (s * u) g) (.trans (funext fun j => ?_) (ceil_add a (fun _ => (b + d : ℕ)) _).symm)
      rw [ceil_above, ← k]; simp [intCastVector₂]; ring) n
  refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_left this (B.nonneg u)).trans_eq (by ring))
  rw [mul_sum]; exact sum_congr rfl fun T _ => by rw [sol_shrink pos, size, ceil_above, ceil_above, add_assoc (ceil a _), ← add_smul, mul_left_comm]

theorem euler_eq_zero {a} {V : Problem S F α} (h : ∀ d : ℕ, γ.limit (scaledDefect s (a · + d)) V = 0) (b : ℕ) :
    ∑ T : Finset (Fin (S.width + 1)), (-1) ^ #T * B.dim γ (above s a (b + (S.width + 2) * (c + 2) + #T)) V = 0 := by
  have t := tame_flaw_of_pos (R := R) (α := α) pos
  obtain ⟨C, -, w⟩ := B.exists_weight γ
  have stage (P : Problem S R α) (n i) := B.euler_le pos P a b n (B.retract (γ.pos i))
  generalize loss (Fin (S.width + 1)) (c + 1) * _ * _ = K, (S.width + 2) * (c + 2) = r at *
  have fin (n : ℕ) (V : Problem S F α) (f : V.Finite) : ∑ T : Finset (Fin (S.width + 1)), (-1) ^ (#T + n) * B.dim γ (above s a (b + r + #T)) V ≤
      K * (C * ∑ d ∈ range (2 * r + 1), γ.limit (scaledDefect s (a · + (b + d : ℕ))) V) := by
    refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun T _ => (B.tendsto_lift γ _ f).const_mul _) ((w.mul (tendsto_finsetSum _ fun d _ => γ.tendsto_lift (t _) f)).const_mul K) fun i => ?_
    simp only [Germs.scaled, ← mul_div_assoc, ← sum_div]
    exact div_le_div_of_nonneg_right (stage _ n i) (γ.vol_pos S i).le
  have (n : ℕ) := le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun T _ => (B.tendsto_part γ _ V).const_mul _)
    (((tendsto_finsetSum _ fun d _ => γ.tendsto_limit_part (t _) V).const_mul C).const_mul K) fun p => fin n _ (V.part_finite p)
  have p := this 0; have q := this 1
  simp only [h] at p q; simp [pow_succ] at p q; linarith

variable [IsHard (lin R)] [AlgClosed R] {y : Λ Y γ}

variable (Y γ s) in
def _root_.GaussianVarieties.Fibre.Generic.unitLineBundle (b : ℕ) : Λ Y γ := Λ.line Y γ fun k => b * s k

omit pos in
variable (Y γ s) in
theorem _root_.GaussianVarieties.Fibre.Generic.limCl_twist_beam (b : ℕ) : γ.LimCl (fun i => ClassSpace.twist (b • e.unit (s * S.units (γ.n i))) 1) (unitLineBundle Y s γ b) := by
  have := γ.limCl_line Y (spot s b)
  rw [show S.round (spot s b) = fun k => (b * s k : ℝ) from funext fun _ => by rw [Blocks.round, spot, ← Nat.cast_mul, Int.ceil_natCast]; simp] at this
  exact this.congr fun _ => congrArg (ClassSpace.twist · 1) ((congrArg e.degree (ceil_spot ..)).trans (map_nsmul ..))

variable (γ y) in
def Has : Prop := γ.LimCl (fun i => B.w (S.units (γ.n i)) • ordSpan R (.range (stack (B.ρ (S.units (γ.n i)))))) y

variable {B}

section
omit pos [IsHard (lin R)] [AlgClosed R]

theorem _root_.GaussianVarieties.Fibre.Generic.isSheaf_of_good {H : Y.Rep R} [Spaced H] {g} (h : e.GoodFrom H.toMod g) : H.IsSheaf :=
  Variety.Rep.RegularFrom.isSheaf (fun n => .of_good (unit_nsmul (X := Y) n 1 ▸ h _) inferInstance inferInstance) (e.polarises (u := 1) fun _ => one_pos).ample

theorem _root_.GaussianVarieties.Fibre.Generic.chi_of_good {H : Y.Rep R} [Spaced H] {g} (s : H.IsSheaf) (h : H.Good g) : ClassSpace.chi (ClassSpace.twist g 1 * H.cl) = Class.dim H g := by
  rw [← ClassSpace.twist_eq_mul, ClassSpace.chi_twist_cl s, (Variety.Rep.Fine.of_good h inferInstance inferInstance).chi]
  exact (realModuleDim_congr (.ofBijective _ (Rep.bijective_toCohomology_part h))).symm

variable (s) in
theorem _root_.GaussianVarieties.Fibre.Generic.eventually_good {H : ℕ → Y.Mod} {a : ℕ} (good : ∀ i, e.GoodFrom (H i) (a • e.unit (S.units (γ.n i)))) (n : ℤ) :
    ∀ᶠ b in atTop, ∀ i, ∀ q ≥ n, (H i).Good (e.degree (ceil b (S.units (γ.n i))) + q • e.unit (s * S.units (γ.n i))) :=
  (eventually_ge_atTop fun k => (a - n * s k : ℝ)).mono fun b l i q o => by
    have (k : S.ι) : (a * S.units (γ.n i) k : ℕ) ≤ ceil b (S.units (γ.n i)) k + q * (s k * S.units (γ.n i) k : ℕ) := by
      unfold ceil; generalize S.units (γ.n i) k = u; rify at o ⊢; grw [← Int.le_ceil, ← l k, ← o]; linarith
    choose v k using fun k => Int.le.dest (this k)
    exact (congrArg _ (e.degree.symm.injective (funext fun j => by simpa [Embedded.unit] using k j))).mp (good i v)

end

theorem Has.of_sheaves (has : B.Has γ y) (cyc : γ.IsCycle W) {H : ℕ → Y.Rep R} [∀ i, Spaced (H i)] {V : ℕ → Submodule R (Row R α S)} (r : ∀ i, ∃ j, Realises (H i) (V i) j) {a : ℕ}
    (good : ∀ i, e.GoodFrom (H i).toMod (a • e.unit (S.units (γ.n i)))) (lim : γ.LimCl (fun i => (H i).cl) (γ.cl Y W))
    (sub : ∀ w ∈ W, ∃ x : α → ℕ → R, (∀ p, ultraMk Qbar R γ.filter (x p) = γ.emb (w.2 p)) ∧
      ∀ i g, Omega.rows S R α g ⊓ V i ≤ Problem.sol {(w.1, (x · i))} (S.units (γ.n i)) g) :
    ∀ᶠ b in atTop, B.dim γ (up s c b) W = Λ.chi (Λ.line Y γ (S.round (up s c b)) * y * γ.cl Y W) := by
  have sheaf (i) := isSheaf_of_good (good i)
  choose! x mk sub using sub
  obtain ⟨C, -, w⟩ := B.exists_weight γ
  filter_upwards [eventually_grid (s := s) (c := c) (eventually_forall_ge_atTop.2 cyc), eventually_good s good 0,
    (Set.finite_le_nat (2 + Y.width)).eventually_all.2 fun p _ => eventually_forall_ge_atTop.2 (eventually_good s good (-((S.width + 1) * c) + Link.tw c (-c) 0 p))]
    with b reg G tw
  let U (i) := Omega.rows S R α (ceil b (S.units (γ.n i))) ⊓ V i
  have D : Tendsto (fun i => rdim R (U i) / S.volAt (γ.n i)) γ.filter (𝓝 (γ.dim W b)) := by
    rw [γ.dim_eq_chi Y (reg _ (mem_grid b).1)]
    exact ((γ.limCl_line Y _).mul lim).chi.congr fun i => congrArg (· / _) ((chi_of_good (sheaf i) (by simpa only [zero_smul, add_zero] using G i 0 le_rfl)).trans ((r i).choose_spec.dim _))
  have K : Tendsto (fun i => B.w (S.units (γ.n i)) * rankOn (B.ρ (S.units (γ.n i))) (U i) / S.volAt (γ.n i)) γ.filter _ :=
    (((γ.limCl_line Y (up s c b)).mul has).mul lim).chi.congr fun i => by
      rw [(B.retract (γ.pos i)).rankOn_eq (r i).choose_spec (sheaf i) fun p m q o => ?_, ceil_up]; simp [-Blocks.cast_units]
      rw [ceil_up]; exact tw p m _ (fun _ => le_add_of_nonneg_right (by positivity)) i (q + Link.tw c (-c) 0 p) (by omega)
  have (p : Finset W) : Λ.chi (Λ.line Y γ (S.round (up s c b)) * y * γ.cl Y W) ≤ B.dim γ (up s c b) (W.part p) ∧ B.dim γ (up s c b) (W.part p) ≤ Λ.chi (Λ.line Y γ (S.round (up s c b)) * y * γ.cl Y W) +
      C * ((S.width + 1) * (γ.dim (W.part p) b - γ.dim W b +
        loss (Fin (S.width + 1)) (univ.sup s * c) * ∑ z ∈ grid s c b, γ.defect (W.part p) z)) := by
    have T {ι : Type} [Fintype ι] {μ} {a : ι → _} (t : Problem.Tame (S := S) μ a) := γ.tendsto_limit t (fun w : p => w.1.1.1) (·.1.1.2) (x ·.1.1) fun w => mk _ w.1.2
    have le (i) : U i ≤ Problem.sol (.range fun w : p => (w.1.1.1, (x w.1.1 · i))) (S.units (γ.n i)) _ := fun v m =>
      Problem.mem_sol.2 ⟨(m.1 · trivial), Set.forall_mem_range.2 fun w => (Problem.mem_sol.1 (sub _ w.1.2 i _ m)).2 _ rfl⟩
    have t := T ((B.exists_tame (up s c b)).choose_spec α)
    rw [Problem.part, Set.image_eq_range]
    refine ⟨le_of_tendsto_of_tendsto' K t fun i => B.scale γ i (realModuleDim_mono (Submodule.map_le_iff_le_comap.2 fun v m =>
        ⟨times_mem (fun _ => (B.retract (γ.pos i)).mem' _ _) (le i <| m · ·) (ceil_up ..), (B.retract (γ.pos i)).mem_kept v⟩)),
      le_of_tendsto_of_tendsto' t (K.add (w.mul ((((T (Problem.tame_size _)).sub D).add ((tendsto_finsetSum _ fun z _ => T (Problem.tame_homology _)).const_mul _)).const_mul _)))
        fun i => (B.scale γ i ((B.dimIn_le γ b _ i).trans (add_le_add_left (rankOn_sub (le i)) _))).trans_eq ?_⟩
    unfold Germs.scaled Problem.size Blocks.volAt; rw [← sum_div]; ring
  refine tendsto_nhds_unique (B.tendsto_part γ _ W) (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (this · |>.1) (this · |>.2))
  have := tendsto_finsetSum (grid s c b) fun z _ => γ.tendsto_defect_part W z
  rw [sum_eq_zero fun z m => reg z m _ le_rfl] at this
  exact (Tendsto.const_add _ (Tendsto.const_mul C (Tendsto.const_mul _ (((γ.tendsto_dim_part W _).sub_const _).add (this.const_mul _))))).mono_right (by simp)

theorem Has.eventually_dim [IsHard (lin F)] [γ.HasSections] (has : B.Has γ y) (onto : Function.Surjective γ.emb) (h : γ.IsCycle W) :
    ∀ᶠ b in atTop, B.dim γ (up s c b) W = Λ.chi (Λ.line Y γ (S.round (up s c b)) * y * γ.cl Y W) := by
  obtain ⟨d, span⟩ := Product.span_sheaves Y γ
  obtain ⟨a, span, honest, good⟩ := (span.and ((Product.eventually_isFilledByRegularSheaves Y γ d).and (eventually_goodFrom Y (Y.O.sub (⊤ : Ideal Y.A))))).exists
  refine h.eventually_eq Y (fun b _ _ => B.dim γ (up s c b)) _ (fun a => (eventually_grid (eventually_ge_atTop a)).mono fun b l =>
    ⟨_, _, l, (B.exists_isTest γ b).choose_spec⟩) (fun _ _ _ => B.tendsto_part γ _) span ?_
  rintro x (rfl | ⟨E, t, h, lim⟩)
  · have k := Germs.cutsOut_empty Y γ; have cl := k.cl_eq (Germs.limCl_top Y γ)
    exact ⟨_, k.isCycle, cl, cl ▸ has.of_sheaves pos k.isCycle (fun _ => realises_ideal R ⊤) (fun i v => Rep.Present.good (good _ (S.units_pos (γ.pos i)) v) R)
      (cl.symm ▸ Germs.limCl_top Y γ) (by simp)⟩
  choose f mk using fun p => onto (ultraMk Qbar R γ.filter fun i => t (S.units (γ.n i)) p)
  have k := honest _ _ f x h (mk · |>.symm) lim
  choose sp good _ _ _ V j r sol using h
  exact ⟨_, k.isCycle, k.cl_eq, k.cl_eq ▸ has.of_sheaves pos k.isCycle (fun i => ⟨_, r i⟩) good (k.cl_eq.symm ▸ lim) <| Set.forall_mem_range.2 fun p =>
    ⟨_, fun _ => (mk p).symm, fun i g => (sol i p.toFinset g).1.trans (Problem.sol_anti (Set.singleton_subset_iff.2 ⟨⟨p, by simp⟩, rfl⟩))⟩⟩

theorem Has.eventually_eq (has : B.Has γ y) (cyc : γ.IsCycle W) : ∀ᶠ b in atTop, B.dim γ (up s c b) W = Λ.chi (Λ.line Y γ (S.round (up s c b)) * y * γ.cl Y W) := by
  have all {c : ℕ → ClassSpace Y R} {x} (h : γ.LimCl c x) : γ.all.LimCl c (Λ.cast γ γ.all x) := h
  refine (Has.eventually_dim pos (all has) Function.surjective_id ((γ.toAll.isCycle_map _).2 cyc)).mono fun b k => ?_
  rw [cyc.cl_map Y γ.toAll] at k
  exact (γ.toAll.limit_map _ ((B.exists_tame (up s c b)).choose_spec α)).symm.trans <| k.trans <|
    tendsto_nhds_unique (((γ.all.limCl_line Y _).mul (all has)).mul (all (γ.cl Y W).lim)).chi (((γ.limCl_line Y _).mul has).mul (γ.cl Y W).lim).chi

theorem Has.dim_above (has : B.Has γ y) (cyc : γ.IsCycle W) {a} (h : ∀ d : ℕ, γ.limit (scaledDefect s (a · + d)) W = 0) {b} (eq : above s a ((S.width + 2) * (c + 2)) = b) :
    B.dim γ b W = Λ.chi (Λ.line Y γ (S.round b) * y * γ.cl Y W) := by
  have top := has.eventually_eq pos cyc
  have step := B.euler_eq_zero pos h
  generalize γ.cl Y W = x, (S.width + 2) * (c + 2) = r at *
  subst eq
  refine sub_eq_zero.1 (eq_zero_of_koszul (Fin (S.width + 1)) (f := fun b => B.dim γ (above s a b) W - Λ.chi (Λ.line Y γ (S.round (above s a b)) * y * x)) (fun n o => ?_) ?_)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' o
    have line : ∑ T : Finset (Fin (S.width + 1)), (-1 : ℝ) ^ #T • Λ.line Y γ (S.round (above s a (n + r + #T))) = 0 :=
      (Germs.LimCl.sum _ fun T _ => (γ.limCl_line Y _).const_smul _).unique .zero fun i => .trans (sum_congr rfl fun T _ => congrArg (_ • ClassSpace.twist · 1) <|
        (congrArg e.degree (ceil_above ..)).trans (by rw [add_smul (n + r), ← add_assoc, map_add, map_nsmul]; rfl))
          (sum_twist (e.axes (s * S.units (γ.n i))) (e.degree (ceil a (s * S.units (γ.n i)) + (n + r) • intCastVector₂ (s * S.units (γ.n i)))) (1 : ClassSpace Y R))
    replace line := congrArg (fun z => Λ.chi (z * y * x)) line
    simp only [sum_mul, map_sum, smul_mul_assoc, map_smul, zero_mul, map_zero, smul_eq_mul] at line
    simp only [mul_sub, sum_sub_distrib]; rw [line, step n, sub_zero]
  have : Tendsto (fun (n : ℕ) k => (a k - c + n : ℝ) * s k) atTop atTop := tendsto_atTop.2 fun a => eventually_all.2 fun k =>
    ((tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop).atTop_mul_const (Nat.cast_pos.2 (pos k))).eventually_ge_atTop (a k)
  refine (this.eventually top).mono fun n k => sub_eq_zero.2 ?_
  rwa [show up s c (fun k => (a k - c + n : ℝ) * s k) = above s a n from funext fun _ => by unfold up above; ring] at k

theorem Has.dim_eq (has : B.Has γ y) (cyc : γ.IsCycle (stretch (s ·) W)) {a b : ℕ} (h : ∀ d ≥ a, γ.defectAt s W d = 0) (l : a + (S.width + 2) * (c + 2) ≤ b) :
    B.dim γ (spot s b) (stretch (s ·) W) = Λ.chi (unitLineBundle Y s γ b * y * γ.cl Y (stretch (s ·) W)) := by
  obtain ⟨n, k⟩ := Nat.exists_eq_add_of_le' (le_add_self.trans l)
  rw [has.dim_above pos cyc (a := fun _ => n) (fun d => ?_) (funext fun _ => by simp [k, above, spot]),
    show S.round (spot s b) = spot s b from funext fun _ => by rw [Blocks.round, spot, ← Nat.cast_mul, Int.ceil_natCast]; simp]; rfl
  rw [← Nat.cast_add]
  exact (div_eq_zero_iff.1 ((defectAt_eq pos _).symm.trans (h (n + d) (by linarith)))).resolve_right (prod_ne_zero_iff.2 (by simp [(pos _).ne']))

end Subbundle
end GaussianVarieties.Fibre.Generic
