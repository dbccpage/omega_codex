import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.RegularSubmoduleHilbert
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.ImagesAndSpans
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.ApproximateComplements

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Order.Ideal Products.Lat Products.Lat.Stage
open Summit.Model (dim)
open Summit.Model.Over (IsRegular)

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E : Stage F} {g e w : Point} {x : F.Axis}
  {π : ∀ n, Shifted (E.M n) 0} {f : ι → Fin (d + 1) → ℝ} {A : E.Sub} {χ : ι → Deg H → ℝ}

structure HasPoly (A : E.Sub) (χ : ι → Deg H → ℝ) : Prop where
  smooth : A.IsSmooth 0
  mem (n : ι) : χ n ∈ polys X H
  eq (n : ι) {a : Deg H} : IsConvex a.1 → E.unit n * χ n a = dim (GradedSubmodules.quot (A n)) a

theorem exists_hasPoly (h : ∀ n, IsRegular (GradedSubmodules.quot (A n))) : ∃ χ, HasPoly A χ := by
  choose χ m e using fun n => exists_quot_poly (h n)
  exact ⟨fun n => (E.unit n)⁻¹ • χ n, fun n a c => h n a (by rwa [F.deg_zero, sub_zero] at c), fun n => Submodule.smul_mem _ _ (m n),
    fun n a c => (mul_inv_cancel_left₀ (E.pos n).ne' _).trans (e n a c)⟩

theorem exists_fixed {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R]
    {M : GrMod 𝒜 (ModuleCat.{0} R)} (π : Shifted M 0) : ∃ (A : GradedSubmodules M) (i : GradedSubmodules.quot A ⟶ M), ∀ a, (∀ v, π.app a a (π.app a a v) = π.app a a v) →
      A.1 a = (π.app a a).range ∧ ∀ v, (GradedSubmodules.proj A).app a (i.app a v) = v := by
  let c a := LinearMap.id - π.app a a
  have comm a b x v : c b (M.act a b x v) = M.act a b x (c a v) := by simp [c, π.comm (add_zero a) (add_zero b)]
  refine ⟨⟨(c · |>.ker), fun a b x v m => (comm ..).trans (by rw [m, map_zero])⟩, ⟨fun a => ModuleCat.ofHom ((c a).ker.liftQ (c a) le_rfl),
    fun a b x => by ext v; exact comm a b x v⟩, fun a h => ⟨Submodule.ext fun v => ⟨fun m => ⟨v, (sub_eq_zero.1 m).symm⟩, ?_⟩, ?_⟩⟩
  · rintro ⟨v, rfl⟩; exact sub_eq_zero.2 (h v).symm
  · rintro ⟨v⟩; exact (Submodule.Quotient.eq (c a).ker (x := c a v)).2 (by simp [c, h])

theorem isRegular_retract {Y : X.Over} {M N : Y.Mod H} (reg : IsRegular M) (i : N ⟶ M) (p : M ⟶ N) (h : ∀ a : Deg H, IsConvex a.1 → ∀ v, p.app a (i.app a v) = v) :
    IsRegular N := fun a c => by
  have nef (j l : ℕ) : a + j • (Y.all.axes H).h + l • (Y.all.axes H).h ∈ (Y.all.rich H).nef :=
    add_mem (add_mem c (nsmul_mem (Y.all.rich H).mem j)) (nsmul_mem (Y.all.rich H).mem l)
  simpa using Model.good_iff_exact.2 (fun j => exact_retract (Model.good_iff_exact.1 (reg.ray c) j) i p fun l => h _ (nef j l)) 0

theorem isRegular_quot_bot {Y : X.Over} {M : Y.Mod H} (reg : IsRegular M) : IsRegular (GradedSubmodules.quot (⊥ : GradedSubmodules M)) :=
  isRegular_retract reg ⟨fun a => ModuleCat.ofHom (Submodule.liftQ ⊥ .id bot_le), fun a b x => by ext; rfl⟩ (GradedSubmodules.proj _) (by rintro a - ⟨v⟩; rfl)

theorem IsProj.exists_hasPoly (h : IsProj π) : ∃ (A : E.Sub) (χ : _), HasPoly A χ ∧ ∀ n (a : Deg H), IsConvex a.1 → (A n).1 a = (summand π n).1 a := by
  choose A i k using fun n => exists_fixed (π n)
  obtain ⟨χ, p⟩ := First.exists_hasPoly (A := A) fun n => isRegular_retract (E.isTame.regular n) (i n) _ fun a c => (k n a (h n a c)).2
  exact ⟨A, χ, p, fun n a c => (k n a (h n a c)).1.trans (summand_apply ..).symm⟩

variable (x f) in
def rounded (g : Point) (n : ι) : (Deg H → ℝ) →ₗ[ℝ] Deg H → ℝ := (∑ j, f n j • Rough.shift (F.deg (x.i.by j.1) n)) ∘ₗ Rough.shift (F.deg g n)

section

variable {K : Rounding x} {Z : (K.on E).Sub} (h : K.Exact f g A Z)
include h

theorem agree_exact (e) : Agree (g + e) (principal Z) (principal (K.rel E ⊔ A.pow K.toMult)) :=
  ⟨(tendsto_nhds_unique (tendsto_excess₂ ..) (h.null (F.near_deg _) (.of_forall fun n => by rw [F.deg_add, add_sub_cancel_left]; exact F.convex_deg ..))).le,
    .of_le (Order.Ideal.principal_le_iff.2 h.le)⟩

theorem exists_poly_exact (p : HasPoly A χ) (e) : ∃ z : ι → Deg H → ℝ, (∀ n, z n ∈ polys X H) ∧ (∀ n (a : Deg H), IsConvex a.1 → z n a = xs ((Z n).1 (a + F.deg (g + e) n)) ⊥) ∧
    ∀ n, Rough.shift (F.deg (g + e) n) ((K.on E).sheaf n).cx.obj.chi - z n = (K.on E).unit n • rounded x f (g + e) n (χ n) := by
  refine ⟨_, fun n => sub_mem (shift_mem (chi_mem _) _) (Submodule.smul_mem _ _ ?_), fun n a c => ?_, fun n => sub_sub_cancel ..⟩
  · rw [rounded, LinearMap.comp_apply, LinearMap.sum_apply]; exact sum_mem fun j _ => Submodule.smul_mem _ _ (shift_mem (shift_mem (p.mem n) _) _)
  have up {a : Deg H} (c : IsConvex a.1) g : IsConvex (a + F.deg g n).1 := Divisors.add_mem c (F.convex_deg ..)
  have := h.dim n (a := a + F.deg (g + e) n) (by rw [add_comm g, F.deg_add, ← add_assoc, add_sub_cancel_right]; exact up c e)
  simp only [← p.eq n (up (up c _) _), mul_left_comm (f n _), ← mul_sum] at this
  rw [dim_quot, ← mul_assoc] at this
  refine .trans ?_ (sub_sub_cancel (dim ((K.on E).M n) (a + F.deg (g + e) n)) _)
  rw [this]
  refine congr($(((K.on E).sheaf n).hilbert_eq (up c _)) - _ * $(?_))
  simp only [rounded, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, Rough.shift_apply, smul_eq_mul,
    add_right_comm a (F.deg (g + e) n)]

theorem tendsto_rounded (p : HasPoly A χ) (e) : Tendsto (fun n => rounded x f (g + e) n (χ n) 0) F.𝒰 (𝓝 (Sub.size (⊤ : (K.on E).Sub) (g + e) - Z.size (g + e))) := by
  obtain ⟨z, -, val, eq⟩ := exists_poly_exact h p e
  refine ((Sub.tendsto_size ..).sub (Sub.tendsto_size ..)).congr fun n => ?_
  have a := congrFun (eq n) 0
  rw [Pi.sub_apply, val n 0 (convex P).Convex.zero_mem, Rough.shift_apply, zero_add] at a
  rw [term_top, term_eq, ← sub_div, div_eq_iff ((K.on E).pos n).ne', mul_comm]
  exact congr($(((K.on E).sheaf n).hilbert_eq (F.convex_deg (g + e) n)) - _).symm.trans a

theorem tendsto_test_rounded {τ c} (b : F.Bounds w τ c) (p : HasPoly A χ) (e) :
    Tendsto (fun n => τ n (rounded x f (g + e) n (χ n))) F.𝒰 (𝓝 (test τ w (g + e) (⊤ : (K.on E).Sub) - test τ w (g + e) Z)) := by
  obtain ⟨z, mem, val, eq⟩ := exists_poly_exact h p e
  refine ((b.test_top (S := (K.on E).sheaf) (fun _ => rfl) _).sub (tendsto_smooth b (fun n a c => h.smooth n ?_) mem val)).congr fun n => ?_
  · convert convex_add (F := F) e n c using 2; rw [F.deg_add]; abel
  · rw [← sub_div, ← map_sub, eq, map_smul]; exact mul_div_cancel_left₀ _ ((K.on E).pos n).ne'

end

variable (K : Rounding F.first) {Δ : Deform F}

theorem isModule_crown (π : ∀ n, Shifted (E.M n) 0) (p : (K.family E).Has g) : IsModule (K.family E) g (crown K π) := by
  refine ⟨⟨_, def_crown π p, .refl _⟩, fun e => ?_⟩
  rw [crown_eq, span_sup, ← Endo.map_span]
  exact .sup (add_zero (g + e) ▸ (excess_map_le₂ (funext fun n => (F.deg_zero n).symm) ..).trans (sits_top p.pos e)) ((fine K E).gen e p).le

theorem firm_map_of_projection {𝒟 : Family E} (fine : 𝒟.IsFine) (slopes : 𝒟.Slopes F.first) (p : 𝒟.Has g) {u : E.Endo 0} (op : 𝒟.Op u) (s : u.shift = F.deg 0)
    (idem : ∀ g, Sits g (u.map ⊤) (u.map (u.map ⊤))) : 𝒟.NoLowSlopeAbove g (u.map ⊤ ⊔ 𝒟.bot) 0 := by
  have z : 𝒟.Def g (u.comap 𝒟.bot) := .comap rfl op p (.bot (p.add 0))
  have base := le_inf (le_sup_right (a := u.map ⊤)) (z.bot_le fine)
  have key g : Sits g ((u.map ⊤ ⊔ 𝒟.bot) ⊓ u.comap 𝒟.bot) 𝒟.bot ∧ Sits g ⊤ (u.map ⊤ ⊔ 𝒟.bot ⊔ u.comap 𝒟.bot) := by
    have e I := add_zero g ▸ Endo.endo_excess_map_eq_comap s g I 𝒟.bot
    have a := (e _).symm.trans_le ((((idem g).mono le_rfl (u.gc.monotone_l (le_sup_left (b := 𝒟.bot)))).excess_le_excess₂ (.of_le le_rfl)).trans_eq (e _))
    have b := excess_inf_right₂ g (u.map ⊤ ⊔ 𝒟.bot) (u.comap 𝒟.bot) 𝒟.bot
    have c := excess_add_of_chain (g := g) (.of_le (le_sup_right (a := u.map ⊤ ⊔ 𝒟.bot) (b := u.comap 𝒟.bot))) (.of_le le_top)
    rw [inf_of_le_right (z.bot_le fine), excess_sup_self₂, e] at b; rw [excess_sup_self₂] at c
    constructor <;> unfold Sits <;> linarith [excess_nonneg₃ g ((u.map ⊤ ⊔ 𝒟.bot) ⊓ u.comap 𝒟.bot) 𝒟.bot, excess_nonneg₃ g ⊤ (u.map ⊤ ⊔ 𝒟.bot ⊔ u.comap 𝒟.bot)]
  refine (slopes.noLowSlopeAbove_bot.compl 𝒟.firm_top_zero z (.top p) base le_top).mono ?_
  rw [skew, skew, (key g).1.eq, (key g).2.eq, ← 𝒟.span_sup, (sits_span (key g).2 _).eq,
    ((key _).1.mono (inf_le_inf (sup_le (span_le ..) le_sup_right) (sup_le (span_le ..) (z.bot_le fine))) le_sup_right : Sits _ (𝒟.span _ _ ⊓ 𝒟.span _ _) (𝒟.span _ _)).eq]
  simp

theorem IsProj.noLowSlopeAbove_of_isProj (h : IsProj π) (slopes : (K.family E).Slopes F.first) (p : (K.family E).Has g) : (K.family E).NoLowSlopeAbove g (crown K π) 0 := by
  rw [crown_eq]
  refine firm_map_of_projection (fine ..) slopes p (op K _) (funext fun n => (F.deg_zero n).symm) fun g => ?_
  rw [← principal_top, Endo.map_principal, Endo.map_principal]
  refine sits_of_rows fun n v m => (Shifted.map_apply _ (add_zero _) _).ge ⟨v, m, ?_⟩
  obtain ⟨w, rfl⟩ := (summand_apply (E := K.on E) _ n _).le m
  exact h.pow K n _ (F.convex_deg ..) w

theorem test_eq_of_agree_principal {𝒟 : Family E} [fits : Δ.Fits 𝒟] {I} {Z : E.Sub} (h : 𝒟.Def g I) (mod : IsModule 𝒟 g I) (firm : 𝒟.NoLowSlopeAbove g I 0) (one : 1 ≤ g .slow)
    (same : ∀ e, Agree (g + e) (principal Z) I) (tame : ∀ e, jump (g + e) Z = 0) : Δ.test Δ.τ g I = test Δ.τ Δ.w g Z := by
  have lack := le_antisymm (firm.lack_le fits.fine h) (𝒟.kernel_nonneg ..)
  have gap o := ((same o).trans ⟨mod.gen o, .of_le (span_le ..)⟩).symm.gap
  have a := approx_spec (fits.fine.plain h)
  have flaw : quotientIrregularity Δ.w g Z ≤ 0 := (((Δ.under_koszulLength_of_definable h one a).add ((Under.sum (s := F.wideBox Δ.w) fun o _ => .of_tendsto ((a.tends o).congr (gap o))).mul
    (F.cost Δ.w).cast_nonneg)).mono (fun k => by simpa only [tame, sum_const_zero, add_zero] using! quotientIrregularity_le_add_apart_add_jump Δ.w g (approx g I k) Z) (by simp [lack])).le tendsto_const_nhds
  simpa [lack, gap, le_antisymm flaw quotientIrregularity_nonneg, sub_eq_zero] using Δ.abs_test_sub Δ.bounds h one Z

theorem jump_congr {Z N : E.Sub} (h : ∀ e, Agree (g + e) (principal Z) (principal N)) (e) : jump (g + e) Z = jump (g + e) N := by
  have k e : Z.size (g + e) = N.size (g + e) := by simpa only [Sub.size_principal] using (h e).size
  simp only [jump, add_assoc, k]

variable (Δ) in
def valuation (t : ℚ≥0) (u : ℝ) (n : ι) : (Deg H → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj (F.deg (Dir.one.by 1) n) + (if 1 ≤ t then Δ.ε else 0) • Δ.τ n - (Δ.ε * Δ.C₀ + u) • LinearMap.proj 0

variable (Δ) in
def exactValue (g : Point) (u : ℝ) (Z : E.Sub) : ℝ := Z.size (g + Dir.one.by 1) + (if 1 ≤ g .slow then Δ.ε else 0) * test Δ.τ Δ.w g Z - (Δ.ε * Δ.C₀ + u) * Z.size g

theorem tendsto_valuation {Z} (h : K.Exact f g A Z) (p : HasPoly A χ) (e u) : Tendsto (fun n => valuation Δ ((g + e) .slow) u n (rounded F.first f (g + e) n (χ n))) F.𝒰
    (𝓝 (exactValue Δ (g + e) u (⊤ : (K.on E).Sub) - exactValue Δ (g + e) u Z)) := by
  convert ((tendsto_rounded h p (e + Dir.one.by 1)).add ((tendsto_test_rounded h Δ.bounds p e).const_mul (if 1 ≤ (g + e) .slow then Δ.ε else 0))).sub
    ((tendsto_rounded h p e).const_mul (Δ.ε * Δ.C₀ + u)) using 2 with n
  · refine congr($(?_) + _ - _)
    simp only [LinearMap.proj_apply, rounded, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, Rough.shift_apply, F.deg_add]
    exact sum_congr rfl fun j _ => congrArg (_ • χ n ·) (by abel)
  · rw [exactValue, exactValue, add_assoc]; ring

theorem whole_exact [fits : Δ.Fits (K.family E)] (h : IsProj π) (p : (K.family E).Has g) {Z Z₀ : (K.on E).Sub} (a : ∀ e, Agree (g + e) (principal Z) (crown K π))
    (b : ∀ e, Agree (g + e) (principal Z₀) (K.family E).bot) (u) : whole Δ (K.family E) g u (crown K π) = exactValue Δ g u Z - exactValue Δ g u Z₀ := by
  have firm := h.noLowSlopeAbove_of_isProj K fits.reg.slopes p
  have mod := isModule_crown K π p
  have val := Δ.abs_phi_sub_le_of_firm (def_crown π p) firm
  have len e : exc (g + e) (crown K π) (K.family E).bot = Z.size (g + e) - Z₀.size (g + e) := by
    rw [excess_eq_size_sub_size_of_le (I := crown K π) le_sup_right, ← (a e).size, ← (b e).size, Sub.size_principal, Sub.size_principal]
  have tame {N} (k : (K.family E).Def g (principal N)) e : jump (g + e) N = 0 := by
    have := k.isTame (fine ..)
    rw [Union.large_principal, frequently_pure] at this; exact (this e).jump
  rw [mul_zero, mul_zero, abs_nonpos_iff, sub_eq_zero, Family.grow, ← (mod.span (fine ..) _).exc (.refl _), len] at val
  rw [whole_eq, φ_bot p, val, show exc g _ _ = _ from add_zero g ▸ len 0, exactValue, exactValue]
  split
  · rw [test_eq_of_agree_principal (def_crown π p) mod firm ‹_› a fun e => (jump_congr (N := part K π ⊔ K.rel E) (by rwa [principal_sup]) e).trans (tame (by rw [principal_sup]; exact def_crown π p) e),
      test_eq_of_agree_principal (.bot p) ⟨⟨_, .bot p, .refl _⟩, fun e => ((fine K E).gen e p).le⟩ fits.reg.slopes.noLowSlopeAbove_bot ‹_› b fun e => (jump_congr b e).trans (tame (.bot p) e)]; ring
  · simp only [Setup.test, ite_eq_right ‹_›]; ring

theorem isLinear {c} (good : K.IsGood c) (Δ : Deform F) [∀ E, Δ.Fits (K.family E)] : IsLinear K Δ := by
  obtain ⟨f, -, exact⟩ := good.exact
  have one {E : Stage F} {π : ∀ n, Shifted (E.M n) 0} {g} (h : IsProj π) (p : (K.family E).Has g) u : ∃ χ : ι → Deg H → ℝ, (∀ n, χ n ∈ polys X H) ∧
      (∀ n (a : Deg H), IsConvex a.1 → χ n a = breadth π n a) ∧
      Tendsto (fun n => valuation Δ (g .slow) u n (rounded F.first f g n (χ n))) F.𝒰 (𝓝 (whole Δ (K.family E) g u (crown K π))) := by
    obtain ⟨A, χ, a, eq⟩ := h.exists_hasPoly
    obtain ⟨χ₀, b⟩ := exists_hasPoly (A := (⊥ : E.Sub)) fun n => isRegular_quot_bot (E.isTame.regular n)
    obtain ⟨Z, z⟩ := exact a.smooth
    obtain ⟨Z₀, z₀⟩ := exact b.smooth
    obtain ⟨e, rfl⟩ := exists_add_of_le (show 0 + F.first.i.by K.ℓ ≤ g from fun i => (zero_add _).trans_le (p i).le)
    refine ⟨χ₀ - χ, fun n => sub_mem (b.mem n) (a.mem n), fun n v c => ?_, ?_⟩
    · rw [breadth, eq_div_iff (E.pos n).ne', mul_comm, Pi.sub_apply, Pi.sub_apply, mul_sub, a.eq n c, b.eq n c, dim_quot, dim_quot, eq n v c, summand_apply,
        relLength_eq_zero_of_le (A := ((⊥ : E.Sub) n).1 v) (B := ⊥) le_rfl, sub_zero, sub_sub_cancel]
    rw [whole_exact K h p (Z := Z) (Z₀ := Z₀) (fun t => ?_) (fun t => ?_), ← sub_sub_sub_cancel_left _ _ (exactValue Δ _ u (⊤ : (K.on E).Sub))]
    · simpa only [Pi.sub_apply, map_sub] using (tendsto_valuation K z₀ b e u).sub (tendsto_valuation K z a e u)
    all_goals rw [add_assoc]
    · refine (agree_exact z _).trans ?_
      rw [sup_comm, principal_sup, crown, part_eq]
      exact .sup ⟨sits_pow K fun n => (eq n _ (F.convex_deg ..)).le, sits_pow K fun n => (eq n _ (F.convex_deg ..)).ge⟩ (.refl _)
    · exact (agree_exact z₀ _).trans (.of_eq (by rw [Sub.pow_bot, sup_bot_eq]; rfl))
  intro κ _ E π g s h p slow rel u
  obtain _ | ⟨⟨j⟩⟩ := isEmpty_or_nonempty κ
  · exact sum_of_isEmpty _
  choose χ mem eq lim using fun i => one (h i) (p i) u
  refine tendsto_nhds_unique (tendsto_finsetSum _ fun i _ => (lim i).const_mul _) (tendsto_const_nhds.congr fun n => ?_)
  have := eq_zero_of_convex (sum_mem (t := univ) fun i _ => Submodule.smul_mem _ (s i) (shift_mem (mem i n) (F.deg (g i) n))) fun a c =>
    (Finset.sum_apply ..).trans ((sum_congr rfl fun i _ => congrArg (s i * ·) ((congrArg _ (add_comm ..)).trans (eq i n _ (convex_add _ n c)))).trans (rel n a c))
  simp only [slow _ j, rounded, LinearMap.comp_apply, ← smul_eq_mul (s _), ← map_smul (valuation ..), ← map_smul (∑ j, f n j • Rough.shift _), ← map_sum, this, map_zero]

end FormsAsCovers.Summit.Products.First
