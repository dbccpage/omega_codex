import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.HilbertPolynomial

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Values

open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport Set
open Transport.Frame (rowModuleFunctor)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open Summit.Near (EvenSiteBaseChange)
open Products.Rough (HasLengths ex dm ex_mono constants sharp isSharp_sharp submoduleKoszulLength hilbert shift IsSlim convex_of convex_add convex_smul)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {N K : ℕ} {η : ℝ}

open Summit.Model.Over (mul Kills Kernels)

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {a b c : G}

theorem twist_eq {C : Type*} [Category C] [Preadditive C] (M : GrMod 𝒜 C) (e : b + a = c) : (M.twist a).twist b = M.twist c := by
  have key (ψ χ : G → G) (e : ψ = χ) p q r p' q' r' :
      (⟨(M.obj <| ψ ·), fun x y => M.act (ψ x) (ψ y), p, q, r⟩ : GrMod 𝒜 C) = ⟨(M.obj <| χ ·), fun x y => M.act (χ x) (χ y), p', q', r'⟩ := by subst e; rfl
  exact key (· + b + a) (· + c) (by simp only [add_assoc, e]) ..

theorem twist_congr {R : Type} [Ring R] {α : Sort*} (f : ∀ M : GrMod 𝒜 (ModuleCat.{0} R), Products.GradedSubmodules M → α) {M} (Z : Products.GradedSubmodules M) (e : b + a = c) :
    f _ (Products.Rough.twist (Products.Rough.twist Z a) b) = f _ (Products.Rough.twist Z c) := by
  have key (ψ χ : G → G) (e : ψ = χ) p q r s p' q' r' s' :
      f ⟨(M.obj <| ψ ·), fun x y => M.act (ψ x) (ψ y), p, q, r⟩ ⟨(Z.1 <| ψ ·), s⟩ = f ⟨(M.obj <| χ ·), fun x y => M.act (χ x) (χ y), p', q', r'⟩ ⟨(Z.1 <| χ ·), s'⟩ := by subst e; rfl
  exact key (· + b + a) (· + c) (by simp only [add_assoc, e]) ..

end

variable {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {a b c h v W : Deg H}

theorem flaw_quot_map_le {F F' : Y.Mod H} [HasLengths F] [HasLengths F'] (π : F ⟶ F') (onto : ∀ a, Function.Surjective (π.app a)) {S : Products.GradedSubmodules F} (𝔸 : Axes (Y.all.deg H) d)
    (ker : ∀ k ≤ d + 1, (π.app (a + k • 𝔸.h)).hom.ker ≤ S.1 _) :
    submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : Products.GradedSubmodules (Products.GradedSubmodules.quot (Products.GradedSubmodules.map π S))) a ≤ submoduleKoszulLength 𝔸.cen 𝔸.h (⊤ : Products.GradedSubmodules (Products.GradedSubmodules.quot S)) a := by
  let u : Products.GradedSubmodules.quot S ⟶ Products.GradedSubmodules.quot (Products.GradedSubmodules.map π S) := ⟨fun a => ModuleCat.ofHom (Submodule.mapQ _ _ (π.app a).hom (Submodule.le_comap_map ..)), fun a b x =>
    ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun v => congrArg ((Products.GradedSubmodules.map π S).1 b).mkQ (Products.Rough.hom_act π x v)))⟩
  have x := (Products.Rough.submoduleKoszulLength_map_two_of_three (z := 𝔸.cen) 𝔸.mem u ⊤ a).2.2
  have y := (le_abs_self _).trans (Products.Rough.abs_submoduleKoszulLength_sub_le_sum (z := 𝔸.cen) (e := 𝔸.h) (bot_le : _ ≤ Products.Rough.pre u ⊥) a)
  rw [show Products.GradedSubmodules.map u ⊤ = ⊤ from top_unique fun a v _ => ((Submodule.mkQ_surjective _).comp (onto a) v).elim fun w e => ⟨(S.1 a).mkQ w, trivial, e⟩, top_inf_eq] at x
  rw [Products.Rough.submoduleKoszulLength_bot, Finset.sum_eq_zero fun T _ => QuaternionForms.Rk.real_eq_zero fun v m => ?_] at y
  · linarith only [x, y]
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ v
  exact (Submodule.Quotient.mk_eq_zero _).2 ((Submodule.comap_map_eq_self (ker _ (by simpa using T.card_le_univ))).le ((Submodule.Quotient.mk_eq_zero ((Products.GradedSubmodules.map π S).1 _)).1 m))

theorem Converts.map [Fact (X.IsBig H)] {M} {F F' : 𝕋.base.flat.Mod H} (f : HasLengths F) (f' : HasLengths F') {S : Products.GradedSubmodules F} (k : Converts h N η M S) (π : F ⟶ F')
    (onto : ∀ a, Function.Surjective (π.app a)) (ker : ∀ n ∈ Icc 1 (N + (d + 1)), (π.app (n • h)).hom.ker ≤ S.1 _) : Converts h N η M (Products.GradedSubmodules.map π S) := by
  refine ⟨fun K l => ?_, fun 𝔸 _ e n m => le_trans (flaw_quot_map_le (Y := 𝕋.base.flat) π onto 𝔸 fun j _ => ?_) (k.flaw 𝔸 e n m),
    fun b g n m l z => (onto _).forall.2 fun x => ⟨_, k.kills g n m l z x, Products.Rough.hom_act ..⟩⟩; swap
  · rw [e, ← add_smul]; exact ker _ ⟨le_add_right m.1, by have := m.2; omega⟩
  obtain ⟨A, Z, R, t⟩ := k.linked K l
  refine ⟨A, Z, R.map π, fun n m => ?_⟩
  have key a U : bwd ((R.map π).row a) U = (bwd (R.row a) U).map (π.app a).hom := by ext; simp [mem_relationPreimage_iff, Rel.map]; grind
  replace t := t n m
  refine ⟨t.old, t.new, by rw [key, t.top, Submodule.map_top, LinearMap.range_eq_top.2 (onto _)], by rw [key, t.bot]; rfl, fun w i => ?_, R.image_map .. ▸ t.onto, t.quot, t.sub⟩
  rw [R.image_map] at i
  obtain ⟨v, i, r⟩ := mem_fwd.1 i
  obtain ⟨y, i, s⟩ := mem_relationPreimage_iff.1 (t.bot.ge (ker n ⟨m.1, by have := m.2; omega⟩ i))
  exact (Submodule.sub_mem_iff_left _ i).1 (t.single (mem_fwd.2 ⟨v - v, sub_self v, sub_mem r s⟩))

theorem Converts.divide [Fact (X.IsBig H)] {M} (F E : 𝕋.base.flat.Sheaf H) {S : Products.GradedSubmodules F.M} (k : Converts h N η M (Products.Rough.twist S a)) (e : c + b = a) (π : F.M.twist b ⟶ E.M)
    (onto : ∀ a, Function.Surjective (π.app a)) (ker : ∀ n ∈ Icc 1 (N + (d + 1)), (π.app (n • h + c)).hom.ker ≤ S.1 (n • h + c + b)) :
    Converts h N η M (Products.Rough.twist (Products.GradedSubmodules.map π (Products.Rough.twist S b)) c) :=
  ((twist_congr (fun F (S : Products.GradedSubmodules F) => Converts h N η M (F := F) S) S e).mpr k).map (F := (F.M.twist b).twist c) (F' := E.M.twist c) (fun a => hasLengths_flat F (a + c + b))
    (fun a => hasLengths_flat E (a + c)) ((GrMod.twistF _ _ c).map π) (fun a => onto (a + c)) ker

section
open Summit.Model Summit.Model.Over Tests.Filtration
variable {r : ℝ} (pos : 0 < r)

theorem injective_free {s} (m : s ∈ Y.flat.all.sec ↑(b - a)) (u : IsUnit s) : Function.Injective (Summit.Model.Over.mul (Free.module Y pos H) a b s) := fun x y e =>
  Subtype.ext ((u.map Y.flat.fn).smul_left_cancel.1 <| (Free.mul_module m x).symm.trans ((congrArg Subtype.val e).trans (Free.mul_module m y)))

theorem kernels_free : Kernels (Free.module Y pos H) a v 0 := fun _ m u => le_add_of_le_of_nonneg
  ((congrArg dm (Submodule.map_top _).symm).trans (Products.Rough.length_map_of_injective (injective_free pos (mem_step m a) u) ⊤)).ge le_rfl

theorem vol_le (p : IsConvex a.1) (q : IsConvex v.1) (e : a + v = b) : X.vol a ≤ X.vol b := by
  obtain ⟨z, m, u⟩ := X.self.flat.exists_central q
  have := (kernels_free (Y := X.self) (a := a) one_pos z m u).trans (add_le_add_left (ENNReal.toReal_mono ((Free.sheaf X.self one_pos H).finite _) (QuaternionForms.Rk.mono_left le_top)) _)
  rw [add_zero] at this
  simpa [e] using (Free.dim_module p).ge.trans (this.trans (Free.dim_module (Y := X.self) (pos := one_pos) (a := a + v) (Divisors.add_mem p q)).le)

theorem pow_le_linear {x : ℝ} (m : x ∈ Icc 0 1) (n : ℕ) : (1 + x) ^ n + x ≤ 1 + 2 ^ n * x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; nlinarith [m.1, pow_le_pow_left₀ (by linarith [m.1]) (show 1 + x ≤ 2 by linarith [m.2]) n]

theorem ker_le_range_of_dm {F U V V' : Type} [GaussianFoundations.Laurent.OpField F] [AddCommGroup U] [Module Fᵐᵒᵖ U] [AddCommGroup V] [Module Fᵐᵒᵖ V] [AddCommGroup V'] [Module Fᵐᵒᵖ V'] [QuaternionForms.IsLat F U] [QuaternionForms.IsLat F V]
    (u : U →ₗ[Fᵐᵒᵖ] V) (v : V →ₗ[Fᵐᵒᵖ] V') (inj : Function.Injective u) (onto : Function.Surjective v) (zero : ∀ w, v (u w) = 0)
    (diff : dm (⊤ : Submodule Fᵐᵒᵖ V') = dm (⊤ : Submodule Fᵐᵒᵖ V) - dm (⊤ : Submodule Fᵐᵒᵖ U)) : v.ker ≤ u.range := by
  refine QuaternionForms.saturated_iff_fg.2 (Submodule.fg_range u) ((QuaternionForms.Rk.real_eq_zero_iff (QuaternionForms.Rk.ne_top _ _)).1 ((Products.Rough.ex_of_le (by rintro _ ⟨w, rfl⟩; exact zero w)).trans ?_))
  have h₁ := Products.Rough.dim_range_eq_sub_dim_ker v; have h₂ := Products.Rough.length_map_of_injective inj ⊤
  rw [LinearMap.range_eq_top.2 onto] at h₁; rw [Submodule.map_top] at h₂
  linarith only [h₁, h₂, diff]

theorem isSlim_divided (F E : Y.Sheaf H) {g : Deg H} (pos : 0 < r) (size : ∀ {g : Deg H}, IsConvex g.1 → dim F.M g = r * X.vol g) (ker : ∀ {a v}, Kernels F.M a v 0) (x : IsConvex a.1)
    (y : IsConvex b.1) (c : IsConvex g.1) (diff : ∀ {g : Deg H}, IsConvex g.1 → dim E.M g = dim F.M (g + b) - dim F.M (g + a))
    (spec : ∀ v : Deg H, IsConvex v.1 → Summit.Model.Over.thin E.M g v ≤ Summit.Model.Over.thin F.M (g + b) v + Summit.Model.Over.thin F.M (g + a) v) :
    IsSlim E.M g 1 (2 ^ d * (r * X.vol ↑(g + b))) := by
  have thin g {v : Deg H} (c : IsConvex v.1) := (kernels_iff (F.finite g) (F.finite _) c).1 ker
  have ca : IsConvex (g + a).1 := Divisors.add_mem c x
  have low : dim F.M (g + a) ≤ dim F.M (g + b) := sub_nonneg.1 (diff c ▸ ENNReal.toReal_nonneg)
  rw [← size (g := g + b) (Divisors.add_mem c y)]
  refine ⟨Products.Rough.isSheaf_of E, by simp, fun θ i => ?_,
    (diff c).trans_le ((sub_le_self _ ENNReal.toReal_nonneg).trans (le_mul_of_one_le_left ENNReal.toReal_nonneg (one_le_pow₀ one_le_two)))⟩
  have cv := convex_smul c i.1.le
  have grow : dim F.M (g + a + θ • g) ≤ (1 + θ) ^ d * dim F.M (g + a) := by
    rw [size (convex_add ca cv rfl), size ca, mul_left_comm, ← X.vol_smul ca (by linarith only [i.1])]
    exact mul_le_mul_of_nonneg_left (vol_le (b := (1 + θ) • (g + a)) (convex_add ca cv rfl) (convex_smul x i.1.le) (by module)) pos.le
  have main := spec _ cv
  rw [kernels_iff (E.finite _) (E.finite _) cv, diff c, diff (convex_add c cv rfl), add_right_comm g _ a, add_right_comm g _ b, Real.rpow_one]
  have z : 0 ≤ dim F.M (g + a) := ENNReal.toReal_nonneg
  linarith only [main, grow, thin (g + a) cv, thin (g + b) cv, mul_le_mul_of_nonneg_right (pow_le_linear ⟨i.1.le, i.2⟩ d) z, mul_nonneg i.1.le z,
    mul_le_mul_of_nonneg_left low (mul_nonneg (pow_nonneg zero_le_two d) i.1.le)]

set_option maxHeartbeats 400000 in
theorem exists_divided (F : Y.Sheaf H) (pos : 0 < r) (free : ∀ {a b : Deg H}, 1 ∈ Y.all.sec ↑(b - a) → Function.Injective (Summit.Model.Over.mul F.M a b 1))
    (size : ∀ {g : Deg H}, IsConvex g.1 → dim F.M g = r * X.vol g) (ker : ∀ {a v}, Kernels F.M a v 0)
    (x : IsConvex a.1) (y : IsConvex b.1) (l : a.1 ≤ b.1) : ∃ (E : Y.Sheaf H) (π : F.M.twist b ⟶ E.M), Kills E.M ↑(b - a) ∧
    (∀ g, Function.Surjective (π.app g)) ∧ ∀ g : Deg H, IsConvex g.1 → (π.app g).hom.ker ≤ (Summit.Model.Over.mul F.M (g + a) (g + b) 1).hom.range ∧
      IsSlim E.M g 1 (2 ^ d * (r * X.vol ↑(g + b))) := by
  have one g : 1 ∈ Y.all.sec ↑(g + b - (g + a)) := Y.all.one (by rw [add_sub_add_left_eq_sub]; exact sub_nonneg.2 l)
  have inj g := free (one g)
  have m (g : Deg H) : Y.all.of (b - a) 1 ∈ Y.all.deg H (g + b - (g + a)) := add_sub_add_left_eq_sub b a g ▸ of_mem ..
  have e (g : Deg H) : Summit.Model.Over.mul F.M (g + a) (g + b) 1 = F.M.act _ _ (Y.all.of (b - a) 1) := by rw [Summit.Model.Over.mul, add_sub_add_left_eq_sub]
  let f : F.M.twist a ⟶ F.M.twist b := ⟨fun g => Summit.Model.Over.mul F.M (g + a) (g + b) 1, fun g k s => by
    rw [e, e]
    exact (F.M.act_comp' (m k) _ s).trans ((congrArg _ (Subring.mem_center_iff.1 (Y.all.cen (b - a) 1).2 s).symm).trans (F.M.act_comp (m g) _ s).symm)⟩
  obtain ⟨E, π, zero, onto, spec⟩ := Sheaf.exists_quotient (E := F.twist a x) (F := F.twist b y) f fun g _ => inj g
  replace zero g w : π.app g (f.app g w) = 0 := congr($(zero).app g w)
  have diff {g : Deg H} c : dim E.M g = dim F.M (g + b) - dim F.M (g + a) := (spec g c).1
  refine ⟨E, π, fun g k le => ModuleCat.hom_ext (LinearMap.ext ((onto g).forall.2 fun w => (Products.Rough.hom_act π _ w).symm.trans ?_)), onto, fun g c => ⟨?_, ?_⟩⟩
  · have first : 1 ∈ Y.all.sec ↑(k + a - (g + b)) := Y.all.one fun p => by have := le p; simp at this ⊢; linarith
    refine .trans (congrArg _ ?_) (zero k (Summit.Model.Over.mul F.M (g + b) (k + a) 1 w))
    have := act_of F.M first (one k)
    rw [mul_one, add_sub_add_right_eq_sub k g] at this
    exact congr($(this.symm) w)
  · have := F.plain.space (g + a); have := F.plain.space (g + b)
    exact ker_le_range_of_dm (U := F.M.obj (g + a)) (V := F.M.obj (g + b)) _ _ (inj g) (onto g) (zero g) (diff c)
  exact isSlim_divided F E pos size ker x y c (fun c => diff c) fun v cv => by simpa only [Sheaf.twist, Sheaf.thin_twist] using (spec g c).2 v cv

end

variable {B : ℝ} {M M₁ : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)}

variable (v B M) in
def Rooted : Prop := ∃ (Γ : Bed H 𝕋) (M' ι : _) (f : M' ⟶ M.twist (-(2 • v))), Γ.G 0 ∧ Γ.IsFree ∧ Γ.R.IsRowMatrixModel M' ι ∧ (∀ x ∈ Icc (1 / 2 : ℝ) 1, Γ.R.dim (x • v) ≤ B) ∧
  ∀ a, IsConvex (a - 2 • v).1 → QuaternionForms.Rk ⊤ ((Products.GradedSubmodules.map f (Products.GradedSubmodules.gen (a := 0) ⊤)).1 a) = 0

theorem Rooted.map (g : M ⟶ M₁) (onto : ∀ a, QuaternionForms.Rk ⊤ (g.app a).hom.range = 0) : Rooted v B M → Rooted v B M₁
  | ⟨Γ, M', ι, f, x, y, z, w, k⟩ => ⟨Γ, M', ι, f ≫ (GrMod.twistF _ _ _).map g, x, y, z, w, fun a c => le_zero_iff.1 <|
    (congrArg (QuaternionForms.Rk ⊤) (Submodule.map_comp ..)).trans_le ((QuaternionForms.Rk.top_map_le (g.app _).hom _).trans_eq ((congrArg₂ _ (onto _) (k a c)).trans (add_zero 0)))⟩

set_option maxHeartbeats 1000000 in
theorem exists_killed (d K : ℕ) [NeZero d] (B : ℝ) (pos : 0 < η) : ∃ ω, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {𝕋 : EvenSiteBaseChange Y} [Fact (X.IsBig H.1)] {v W : Deg H}
    {M : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} [HasLengths M], IsAmple (Y.all.rich H) v → (∃ δ > (0 : ℝ), δ • H.1 ≤ v.1) → 0 ≤ W.1 → Dom (Y.all.rich H) v W → Rooted v B M →
    (∀ a b, M.act a b (Y.all.of W 1) = 0) → ∀ (N : ℕ) (rays : Finset (Deg H × Deg H)), ∃ (E : 𝕋.base.flat.Sheaf H) (Z : Products.GradedSubmodules E.M), Kills E.M W ∧
      (∀ k : Deg H, IsConvex k.1 → IsConvex (K • v - k).1 → IsSlim E.M k 1 ω) ∧ ∀ ⦃c h⦄, (c, h) ∈ rays → ∀ am : IsAmple (Y.all.rich H) h, IsConvex c.1 →
        (∀ n ∈ Icc 1 (N + margin d), submoduleKoszulLength am.axes.cen h (⊤ : Products.GradedSubmodules M) (n • h + c) ≤ η ∧ IsConvex (K • v - (n • h + c)).1) →
        Converts h N (2 * η) (M.twist c) (Products.Rough.twist Z c) := by
  classical
  obtain ⟨ω, ω0, main⟩ := exists_fits d (K + 3) B pos
  obtain ⟨θ, ⟨m, -, main⟩, θ0, θ1⟩ := (main.and (Ioc_mem_nhdsGT (one_half_pos (α := ℝ)))).exists
  refine ⟨2 ^ d * ((K + 2) ^ d * m), fun {P _ X Y H 𝕋} big v W M _ am eff W0 dom ⟨Γ, M', ι, f, good, free, of, bdd, onto⟩ kill N rays => ?_⟩
  have cv : IsConvex v.1 := am.nef; have more : IsConvex (v + W).1 := dom.1; have less : IsConvex (v - W).1 := dom.2
  obtain ⟨A, Z, gen, spec⟩ := Γ.exists_space good (by simpa using convex_nsmul cv 0) of f
  have k : Z.IsMap := fun _ g => (spec g).imp_right And.left
  have cθ := convex_smul cv θ0.le
  have at' x (m : x ∈ Icc (1 / 2 : ℝ) 1) := have g := ample_of (am.smul (one_half_pos.trans_le m.1))
    (spec g).2.2.2.imp (·.trans ((add_zero (x • v)).symm ▸ bdd x m)) fun k => k cθ (free ((add_zero (x • v)).symm ▸ g) cθ)
  have seed := (at' (1 - θ) ⟨by linarith only [θ1], by linarith only [θ0]⟩).2.2 (ω + ω) (by positivity)
  rw [add_zero, zero_add, show (1 - θ) • v + θ • v = v by module] at seed
  obtain ⟨r, r0, ρ, rfl, fits⟩ := main gen (ample_of am) eff (fun x m => (at' x m).imp_right fun k s m u => (k.1 s m u).trans (add_le_add le_rfl ω0.le))
    ⟨Γ.R.dim_nonneg _, by simpa using bdd 1 (by norm_num)⟩ seed (Finset.image₂ (fun q (n : ℕ × ℕ) => n.1 • q.2 + (q.1 + 2 • v) - n.2 • W) rays (.Iic (N + margin d, 1)))
  obtain ⟨S, sub⟩ := ρ.exists_sub (Space.keeps_cl (Z.keeps ⊥)).1 ((θ / 2) • v - v)
  have cg := convex_smul cv (show 0 ≤ 1 + θ / 2 by positivity)
  obtain ⟨E, π, kills, surj, each⟩ := exists_divided (a := (1 + θ / 2) • v - W) (Free.sheaf 𝕋.base r0 H) r0 (injective_free r0 · isUnit_one) Free.dim_module (kernels_free r0)
    (convex_add (convex_smul cv (half_pos θ0).le) less (by module)) cg (sub_le_self _ W0)
  refine ⟨E, Products.GradedSubmodules.map π (Products.Rough.twist S _), sub_sub_cancel ((1 + θ / 2) • v) W ▸ kills, fun k c l => (each k c).2.mono ?_, fun c h mem ah cc reg => ?_⟩
  · grw [vol_le (b := (K + 2 : ℝ) • v) (convex_add c cg rfl) (convex_add l (convex_smul cv (show 0 ≤ 1 - θ / 2 by linarith only [θ1])) rfl) (by module)]
    erw [X.vol_smul cv (by positivity), mul_left_comm r]
  replace fits n (m : n ∈ Icc 1 (N + margin d)) : ρ.Fits ((θ / 2) • v - v) η (n • h + (c + 2 • v)) ∧ ρ.Fits ((θ / 2) • v - v) η (n • h + (c + 2 • v) - W) :=
    have x := convex_add (convex_nsmul ah.nef n) cc rfl
    ⟨fits _ (Finset.mem_image₂.2 ⟨_, mem, (n, 0), Finset.mem_Iic.2 ⟨m.2, zero_le⟩, by simp⟩) (convex_add x cv (by module)) (convex_add (reg n m).2 cv (by module)),
      fits _ (Finset.mem_image₂.2 ⟨_, mem, (n, 1), Finset.mem_Iic.2 ⟨m.2, le_rfl⟩, by simp⟩) (convex_add x less (by module)) (convex_add (reg n m).2 more (by module))⟩
  have far (n : ℕ) {a u : Deg H} (p : IsConvex u.1) (e : v + (n • h + c + u) = a) : Weak.ample H a :=
    e ▸ (Weak.ample H).add (ample_of am) (convex_add (convex_add (convex_nsmul ah.nef n) cc rfl) p rfl)
  have same : ((M.twist (-(2 • v))).twist 0).twist (c + 2 • v) = M.twist c := by rw [twist_eq M (zero_add _), twist_eq M (add_neg_cancel_right ..)]
  have link := (ρ.converts (N := N) gen k sub (convex_add cc (convex_nsmul cv 2) rfl) ah.axes (ample_of ah) pos.le fun n m => ⟨⟨by
    rw [same]; exact (Products.Rough.submoduleKoszulLength_twist (Z := ⊤)).trans_le (reg n m).1, (ex_mono le_rfl (spec (a := n • h + (c + 2 • v)) (far n cv (by module))).2.2.1).trans
      ((congrArg ENNReal.toReal (onto (n • h + (c + 2 • v) + 0) (convex_add (convex_nsmul ah.nef n) cc (by module)))).trans_le pos.le)⟩, (fits n m).1⟩).1
  rw [same] at link
  refine link.divide (Free.sheaf 𝕋.base r0 H) E (by module) π surj fun n m => (each (n • h + c) (convex_add (convex_nsmul ah.nef n) cc rfl)).1.trans ?_
  rintro _ ⟨x, rfl⟩
  have p : Weak.ample H (n • h + (c + 2 • v) - W) := far n less (by module)
  have q : Weak.ample H (n • h + (c + 2 • v)) := far n cv (by module)
  obtain ⟨w, -, rel⟩ := mem_relationPreimage_iff.1 ((fits n ⟨m.1, by have := m.2; unfold margin; omega⟩).2.total (x := x.1) (by
    rw [show n • h + (c + 2 • v) - W + ((θ / 2) • v - v) = n • h + c + ((1 + θ / 2) • v - W) by module]; exact x.2))
  refine (sub (c := n • h + c + (1 + θ / 2) • v) q (by module) _).2 (Set.mem_of_eq_of_mem (Free.mul_module (𝕋.base.flat.all.one (by simpa using W0)) x) ?_)
  exact mem_relationPreimage_iff.2 ⟨_, k.kills p q (sub_le_self _ W0) (by rw [sub_sub_cancel]; exact kill ..), ρ.mem q (𝕋.base.flat.all.one (by simpa using W0)) rel⟩

end FormsAsCovers.Summit.Robustness.Values
