import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.TransportedSubspaces

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Along
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Summit.Model Summit.Model.Over Submodule
open Grand.Limit (Divisors IsConvex)
open Weak (ample terms)
open Values (grow grow_img)
open Summit.Prime.StrongRankDescent (Stiff Termwise)
open GaussianFoundations.TestsBoundedBy (spare)
open scoped ENNReal
variable {P K α β γ : Type} [Divisors P] [OpField K] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {n : Deg H → ℕ} {a b c : Deg H} {ε : ℝ}
local notation "I" => ℕ × ℕ × ℕ
local notation "𝐡" => FormsAsCovers.Tests.Space.polar H

theorem le_of_zero [Fintype α] {U V : Submodule Kᵐᵒᵖ (α → K)} (fg : V.FG) (h : Rk U V = 0) : U ≤ V := Grand.Transport.saturated_of_fg fg h

theorem grow_lin [Fintype α] (φ : K →+* K) (M : Matrix β α K) (U) : grow φ (.map (Mx.lin M) U) = (grow φ U).map (Mx.lin (M.map φ)) :=
  Values.grow_map (φ := φ) (fun v => funext (φ.map_mulVec M v)) U

theorem tendsto_copy {D} (g : 𝔖) : Tendsto (g • ·) (Y.nearby D) (Y.nearby D) := ((hasBasis_nearby D).tendsto_iff (hasBasis_nearby D)).2 fun ε z =>
  ⟨ε, z, fun _ ⟨_, a, _, b, h⟩ => ⟨_, Y.hasSwaps.copy g a, _, Y.hasSwaps.copy g b, by simpa only [Prime.Yoneda.fn_smul, ← smul_mul', ← smul_sub, show ∀ s : Y.Fn, ‖g • s‖ = ‖s‖ by simp] using h⟩⟩

section
variable {A B C A' B' C' : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C'] [Module Kᵐᵒᵖ A] [Module Kᵐᵒᵖ B]
  [Module Kᵐᵒᵖ C] [Module Kᵐᵒᵖ A'] [Module Kᵐᵒᵖ B'] [Module Kᵐᵒᵖ C'] {f : A →ₗ[Kᵐᵒᵖ] C} {g : B →ₗ[Kᵐᵒᵖ] C} {f' : A' →ₗ[Kᵐᵒᵖ] C'} {g' : B' →ₗ[Kᵐᵒᵖ] C'}
  {u : A →ₗ[Kᵐᵒᵖ] A'} {v : B →ₗ[Kᵐᵒᵖ] B'} {w : C →ₗ[Kᵐᵒᵖ] C'}

theorem leak_rank_map_comap_le_add_rank_ker (x : w ∘ₗ f = f' ∘ₗ u) (y : w ∘ₗ g = g' ∘ₗ v) {U V} (le : V ≤ v.range) :
    Rk ((Submodule.comap u U).map f) ((V.comap v).map g) ≤ Rk (U.map f') (V.map g') + Rk w.ker (v.ker.map g) := by
  refine (Rk.triangle _ ((V.comap v).map g ⊔ w.ker) _).trans (add_le_add ?_ ((Rk.self_sup ..).trans_le (Rk.anti_right (Submodule.map_mono (LinearMap.ker_le_comap v)))))
  rw [← Rk.map_map, ← map_comp, ← map_comp, x, y, map_comp, map_comp, map_comap_eq_of_le le]
  exact Rk.mono_left (Submodule.map_mono (Submodule.map_comap_le ..))

theorem leak_rank_ker_map_le (y : w ∘ₗ g = g' ∘ₗ v) : Rk w.ker (v.ker.map g) ≤ Rk ⊤ g.range + Rk (v.range ⊓ g'.ker) ⊥ := by
  refine (Rk.triangle _ (g.range ⊓ w.ker) _).trans (add_le_add ((Rk.inf_self ..).trans_le (Rk.mono_left le_top)) ?_)
  rw [← Submodule.map_comap_eq, ← Submodule.map_comap_eq, Rk.map_bot, ← LinearMap.ker_comp, y]; exact Rk.map_le ..
end

variable {S : Submonoid Y.Fn} {R : Weak.Rows K (ample H) n Y.all.sec} {W : Weak.Rows (Power K) (ample H) n Y.wideSec} {U : Submodule Kᵐᵒᵖ (Fin (n a) → K)}
  {V : Submodule Kᵐᵒᵖ (Fin (n b) → K)} {M : RamanujanBound.GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}

theorem leak_rank_image_eq_zero_of_tendsto (big : X.IsBig H) (stiff : Stiff R) (tw : Termwise (.id _) R W) (gb : ample H b) (p : U.FG) (q : V.FG) (le : grow diag V ≤ Mx.img (W.act b b 1)) {x}
    (m : x ∈ Y.wideSec ↑(b - a)) (h : ∀ θ > (0 : ℝ), ∃ τ ∈ terms Y ↑(b + θ • 𝐡 - b), ∃ σ ∈ terms Y ↑(b + θ • 𝐡 - a), IsUnit (Y.seq τ) ∧ Y.seq τ * x = Y.seq σ ∧
      Tendsto (fun i => Rk (U.map (Mx.lin (R.act a (b + θ • 𝐡) (σ i)))) (V.map (Mx.lin (R.act b _ (τ i))))) tripleUltrafilter (𝓝 0)) : Rk (image W U b x) (grow diag V) = 0 := by
  refine bot_unique (ENNReal.le_of_forall_pos_le_add fun ε z _ => le_add_left ?_)
  obtain ⟨θ, ⟨-, thick⟩, θ0⟩ := ((stiff.upper gb (NNReal.coe_pos.2 z)).and self_mem_nhdsWithin).exists
  obtain ⟨τ, mτ, σ, mσ, unit, eq, lim⟩ := h θ θ0
  have rank := stiff.le_lim thick (big.smul θ0).convex (by rwa [add_sub_cancel_left] at mτ) unit
  have wide := Summit.Free.seq_mem mτ (by rw [add_sub_cancel_left]; exact (big.smul θ0).convex)
  have zero := tendsto_nhds_unique (leak_tendsto_rank_map_act tw p q mσ mτ) lim
  rw [← eq, ← image_image gb m wide, Rk.map_map] at zero
  have one : W.act b b 1 = limitMatrix fun _ => R.act b b 1 := map_one Y.seq ▸ act_seq tw (t := 1) fun _ => R.one b
  have inside : image W U b x ≤ Mx.img (W.act b b 1) := by rw [← one_mul x, ← image_image gb m (W.one b)]; exact LinearMap.map_le_range
  have ker := Rk.map_add_ker (Mx.lin (W.act b (b + θ • 𝐡) (Y.seq τ))) (Mx.img (W.act b b 1))
  rw [map_img, W.mul_one wide, Mx.Rk_img, Mx.Rk_img] at ker
  refine (Rk.triangle _ (grow diag V ⊔ Mx.img (W.act b b 1) ⊓ (Mx.lin (W.act b (b + θ • 𝐡) (Y.seq τ))).ker) _).trans ((add_le_add (le_trans ?_ zero.le) ?_).trans (zero_add _).le)
  · rw [inf_comm (Mx.img _), ← sup_inf_assoc_of_le _ le]; exact (Rk.anti_right (inf_le_inf_left _ inside)).trans (Rk.inf_self ..).le
  refine ((Rk.self_sup ..).trans_le (Rk.anti_right bot_le)).trans ((ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).1 (ker.trans_le ?_))
  rw [one, tendsto_nhds_unique (tendsto_limitMatrix fun _ => R.act b b 1) tendsto_const_nhds, act_seq tw mτ, ← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_le_ofReal rank).trans ENNReal.ofReal_add_le

theorem Carries.inside (h : Carries S W U V) (cv : IsConvex (b - a).1) (has : HasInjective S W a b) (gb : ample H b) : grow diag V ≤ Mx.img (W.act b b 1) := by
  obtain ⟨g, mem, -, inj⟩ := has ∅ Set.countable_empty
  refine le_of_zero (fg_img _) (bot_unique ((Rk.anti_right ?_).trans (h.same cv mem inj).2.le))
  rw [← one_mul g, ← image_image gb (mem_wide cv mem) (W.one b)]; exact LinearMap.map_le_range

theorem Carries.stays (h : Carries S W U V) (cv : IsConvex (b - a).1) (has : HasInjective S W a b) (big : X.IsBig H) (stiff : Stiff R) (tw : Termwise (.id _) R W) (gb : ample H b)
    {g : 𝔖} (smul : ∀ {a b : Deg H} {s}, s ∈ Y.all.sec ↑(b - a) → R.act a b (g • s) = spare g • R.act a b s) (base : ∀ f ∈ S, g⁻¹ • f ∈ S)
    (stays : ∀ v ∈ U, spare g⁻¹ • v ∈ U) : ∀ v ∈ V, spare g • v ∈ V := by
  let φ := MulSemiringAction.toRingHom 𝔖 K (spare g)
  have fg : (grow φ V).FG := let ⟨v, e⟩ := exists_img h.fg.2; e ▸ (grow_img φ v).symm ▸ fg_img _
  have eq {k} {A B : Submodule Kᵐᵒᵖ (Fin k → K)} (p : A.FG) (q : B.FG) : Rk (grow φ A) (grow φ B) = Rk A B := (ENNReal.toReal_eq_toReal_iff' finite finite).1 (Values.ex_grow φ p q)
  have row {A : Submodule Kᵐᵒᵖ (Fin (n b) → K)} (p : A.FG) : Rk (grow diag A) (Mx.img (W.act b b 1)) = Rk A (Mx.img (R.act b b 1)) := by
    rw [← Rk_grow p (fg_img _), grow_img, ← map_one Y.seq, act_seq tw (t := 1) fun _ => R.one b]; rfl
  suffices k : Carries S W U (grow φ V) from fun v m => le_of_zero h.fg.2 ((k.Rk_eq cv has h).trans (Rk.self _)) (subset_span ⟨v, m, rfl⟩)
  refine ⟨⟨h.fg.1, fg⟩, h.le, le_of_eq_of_le (by rw [← eq h.fg.2 fg_bot, (Values.gc_grow _).l_bot]) h.size, fun x m => leak_rank_image_eq_zero_of_tendsto big stiff tw gb h.fg.1 fg
    (le_of_zero (fg_img _) ?_) (mem_wide cv m) fun θ θ0 => ?_⟩
  · rw [row fg, ← Rk.eq_zero (h.inside cv has gb), row h.fg.2, ← eq h.fg.2 (fg_img _), grow_img]
    exact congrArg (Rk _ <| Mx.img ·) ((congrArg _ (smul_one g).symm).trans (smul (R.one b)))
  obtain ⟨f, ⟨lim, inside⟩, rfl⟩ := m
  have mem : g⁻¹ • mk₃ f ∈ limits S ↑(b - a) := ⟨g⁻¹ • f, ⟨(tendsto_copy _).comp lim, fun _ => base _ (inside _)⟩, (smul_mk₃ ..).symm⟩
  obtain ⟨τ, mτ, σ, mσ, unit, e⟩ := Weak.Rows.exists_left big (mem_wide cv mem) θ0 rfl
  have seq (t) : Y.seq (g • t) = g • Y.seq t := .trans (congrArg mk₃ (funext fun _ => Prime.Yoneda.fn_smul ..)) (smul_mk₃ g (Y.fn <| t ·)).symm
  have leak := leak_tendsto_rank_map_act tw h.fg.1 h.fg.2 mσ mτ
  rw [← e, ← image_image gb (mem_wide cv mem) (Summit.Free.seq_mem mτ (by rw [add_sub_cancel_left]; exact (big.smul θ0).convex)),
    nonpos_iff_eq_zero.1 ((Rk.map_le ..).trans (h.takes _ mem).le)] at leak
  refine ⟨g • τ, fun q => Y.hasSwaps.copy g (mτ q), g • σ, fun q => Y.hasSwaps.copy g (mσ q), seq τ ▸ unit.map (MulSemiringAction.toRingHom 𝔖 _ g),
    by rw [seq, seq, ← e, smul_mul', smul_inv_smul], tendsto_nhds_bot_mono' leak fun q => ?_⟩
  rw [← eq (h.fg.1.map _) (h.fg.2.map (Mx.lin (R.act b _ (τ q)))), grow_lin, grow_lin, Pi.smul_apply, Pi.smul_apply, smul (mσ q), smul (mτ q)]
  exact Rk.mono_left (Submodule.map_mono fun v m => subset_span ⟨_, stays v m, (congrArg (spare g • · • v) (map_inv spare g)).trans (smul_inv_smul ..)⟩)

variable (R M) in
structure Down where
  app (a : Deg H) : M.obj a →ₗ[Kᵐᵒᵖ] Fin (n a) → K
  comm {a b : Deg H} {s} : ample H a → ample H b → s ∈ Y.all.sec ↑(b - a) → app b ∘ₗ (M.act a b (Y.all.of (b - a) s)).hom = Mx.lin (R.act a b s) ∘ₗ app a
  thick {a : Deg H} : ample H a → ∀ ε > (0 : ℝ), ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ ρ > 0, ∀ s ∈ Y.all.sec ↑(a + θ • 𝐡 - a), 1 - ρ ≤ ‖Y.fn s‖ →
    Rk (app (a + θ • 𝐡)).ker ((app a).ker.map (M.act a (a + θ • 𝐡) (Y.all.of (a + θ • 𝐡 - a) s)).hom) ≤ .ofReal ε

theorem Carries.leaks (h : Carries S W U V) (cv : IsConvex (b - a).1) (big : X.IsBig H) (tw : Termwise (.id _) R W) (ga : ample H a) (gb : ample H b) (u : Down R M)
    (le : V ≤ (u.app b).range) {p} (am : ample H p) {δ θ : ℝ} (δ0 : 0 < δ) (θ0 : 0 < θ) :
    ∀ᶠ f in Y.nearby ↑(b - a), f ∈ S → Compare.Leaks (M := M) p δ θ f (U.comap (u.app a)) (V.comap (u.app b)) := by
  obtain ⟨r, r0, rest⟩ := am
  obtain ⟨x, ⟨ρ, ρ0, thick⟩, x0, narrow⟩ := ((u.thick gb _ (half_pos δ0)).and (Ioc_mem_nhdsGT (mul_pos θ0 r0))).exists
  filter_upwards [h.leak_eventually_rank_map_act_le cv big tw gb x0 rfl (lt_min ρ0 θ0) (ENNReal.ofReal_pos.2 (half_pos δ0))] with f k base
  obtain ⟨τ, mτ, σ, mσ, ⟨rank, near⟩, leak⟩ := k base
  have gc := (ample H).up gb x0
  refine ⟨x • 𝐡, τ, σ, ⟨Covers.Cvx.polar.smul x0.le, (((Covers.Cvx.of (a := p - r • 𝐡) rest).smul θ0.le).add (Covers.Cvx.polar.smul (sub_nonneg.2 narrow))).congr⟩,
    by rwa [add_sub_cancel_left] at mτ, mσ, ⟨(sub_le_sub_left inf_le_right _).trans rank, near.trans inf_le_right⟩, ?_⟩
  rw [← add_halves δ, ENNReal.ofReal_add (half_pos δ0).le (half_pos δ0).le]
  exact (leak_rank_map_comap_le_add_rank_ker (u.comm ga gc mσ) (u.comm gb gc mτ) le).trans (add_le_add leak (thick τ mτ ((sub_le_sub_left inf_le_left _).trans rank)))

end FormsAsCovers.Summit.Robustness.Along
