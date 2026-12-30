import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.WideComplex
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.Bertini
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Modules.KoszulProducts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.ActionExtension

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Link.Wide
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Finset Tests.Filtration
open Summit.Model Summit.Model.Over
open RamanujanBound (GrMod Axes elen)
open Robustness.Hodge (homol delta delta_apply Idx)
open scoped ENNReal
local notation "I" => ℕ × ℕ × ℕ
variable {P A K K' ι : Type} [Divisors P] [Ring A] [OpField K] [OpField K'] {d r : ℕ} {F : Tests.Filtration (convex P) d A} {H : (convex P).Convex} {a b h v : Deg H} {𝒵 𝒱 : Set (Deg H)}

section
variable (𝔹 : Axes (F.deg H) r) {ε : ℝ≥0∞}

theorem gauge_eq {V : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] (U W : Submodule Kᵐᵒᵖ V) : ParametrisedFamilies.gauge Kᵐᵒᵖ U W = Rk U W :=
  (Rk.top_bot_subtype (U.map W.mkQ)).trans (by rw [Rk.map_bot, Submodule.ker_mkQ])

theorem exists_finset_inf {V : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] [IsLat K V] {N : ι → Submodule Kᵐᵒᵖ V} (sat : ∀ i, Saturated (N i)) (p : 0 < ε) : ∃ s : Finset ι, Rk (s.inf N) (⨅ i, N i) ≤ ε := by
  classical
  have fin (U : Submodule Kᵐᵒᵖ V) : Rk U ⊥ ≠ ∞ := ne_top_of_le_ne_top (Rk_ne_top ‹IsLat K V›.fg_top ⊥) (Rk.mono_left le_top)
  have key {ε : ℝ≥0∞} (p : ε ≠ 0) : ∃ s : Finset ι, ∀ t : Finset ι, Rk (s.inf N) (t.inf N) ≤ ε :=
    (iInf_lt_iff.1 (ENNReal.lt_add_right (a := ⨅ s : Finset ι, Rk (s.inf N) ⊥) (ne_top_of_le_ne_top (fin _) (iInf_le _ ∅)) p)).imp fun s l t =>
      ENNReal.le_of_add_le_add_right (fin (s.inf N ⊓ t.inf N)) (by
        rw [← Rk.self_inf, Rk.add_of_le inf_le_left bot_le, add_comm, ← Finset.inf_union]; exact l.le.trans (add_le_add (iInf_le _ _) le_rfl))
  choose s k using fun n : ℕ => key (ε := (n : ℝ≥0∞)⁻¹) (by simp)
  refine (key p.ne').imp fun t l => (Rk.anti_right (le_iInf fun i => sat i (le_zero_iff.1 (ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun n => ?_)))).trans
    ((QuaternionForms.Global.rk_iInf (Y := fun n => ((Finset.range n).sup s).inf N) (fun _ => by rw [Finset.inf_eq_iInf]; exact .iInf fun i => .iInf fun _ => sat i)
      (fun _ _ l => Finset.inf_mono (Finset.sup_mono (Finset.range_mono l))) _).trans (iSup_le fun _ => l _))
  exact (Rk.mono (iInf_le_of_le (n + 1) (Finset.inf_mono (Finset.le_sup (Finset.self_mem_range_succ n)))) (by simp)).trans (k n {i})

theorem homol_le_kos (M : RamanujanBound.GrMod (F.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) (c) (p : ℕ) : letI D := Summit.Model.koszul 𝔹 M (c + #· • 𝔹.h); homol 𝔹 M p (c + p • 𝔹.h) ≤ Rk D.ker D.range := by
  let π (q : ℤ) b : (∀ T : Finset (Fin (r + 1)), M.obj (c + #T • 𝔹.h)) →ₗ[Kᵐᵒᵖ] Idx r q → M.obj b := .pi fun T => (M.act _ b 1).hom ∘ₗ .proj T.1
  have back {a b} (e : a = b) v : M.act b a 1 (M.act a b 1 v) = v := by subst e; simp [M.act_one]
  have key {q q' : ℤ} {a b} (e : q + 1 = q') (x : c + q • 𝔹.h = a) (y : c + q' • 𝔹.h = b) w : π q' b (Summit.Model.koszul 𝔹 M _ w) = delta 𝔹 M q q' a b (π q a w) := funext fun U => by
    have u : c + #U.1 • 𝔹.h = b := by rw [← natCast_zsmul, U.2, y]
    subst u
    rw [delta_apply]
    refine .trans (by simp [π, M.act_one]) ((block_apply (v := w) ..).trans (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun T n => ?_) fun T => ?_).symm : Summit.Model.koszul 𝔹 M _ w U.1 = _)
    · rw [show RamanujanBound.Koszul.coef 𝔹.cen U.1 T = 0 from sum_eq_zero fun i m => by
        have : U.1.erase i ≠ T := fun k => n ⟨⟨T, by have := U.2; have := card_erase_add_one m; rw [← k]; omega⟩, rfl⟩
        simp [this, this.symm]]; simp
    · exact congr($(RamanujanBound.Axes.one_comp_act M (show c + #T.1 • 𝔹.h = a by rw [← natCast_zsmul, T.2, x]) _) (w T.1))
  rw [homol, gauge_eq]
  refine (Rk.mono (fun v z => ?_) ?_).trans (Rk.map_le (π p _) ..)
  swap; rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨_, (key (sub_add_cancel ..) (by module) (by simp) w).symm⟩
  obtain ⟨w, rfl, off⟩ : ∃ w, π p _ w = v ∧ ∀ T, #T ≠ p → w T = 0 := ⟨fun T => if h : (#T : ℤ) = p then M.act _ _ 1 (v ⟨T, h⟩) else 0,
    funext fun T => (congrArg _ (dite_eq_left T.2)).trans (back (by rw [Int.natCast_inj.1 T.2]) _), fun T n => by simp [n]⟩
  refine ⟨w, LinearMap.mem_ker.2 (funext fun U => ?_), rfl⟩
  by_cases e : #U = p + 1
  · exact (back (b := c + p • 𝔹.h + 𝔹.h) (by rw [e]; module) _).symm.trans ((congrArg _ (congrFun ((key (q := p) rfl (by simp) (by module) w).trans z) ⟨U, mod_cast e⟩)).trans (map_zero _))
  exact (koszul_apply ..).trans (sum_eq_zero fun i m => by rw [off _ (by have := card_erase_add_one m; omega)]; simp)

theorem koszul_le_kos (M : GrMod (F.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) (c) : Generic.koszul 𝔹 M c ≤ (r + 2) * kos Rk M 𝔹.cen 𝔹.h c :=
  (sum_le_sum fun p _ => homol_le_kos 𝔹 M c p).trans_eq (by simp [kos])

theorem kos_eq_ranks {M : GrMod (F.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {c} (fin : ∀ n : ℕ, elen (M.obj (c + n • 𝔹.h)) ≠ ∞) : letI a (T : Finset (Fin (r + 1))) := c + #T • 𝔹.h
    kos Rk M 𝔹.cen 𝔹.h c = .ofReal (∑ T, dim M (a T) - 2 * blockRank M a a fun U T => (RamanujanBound.Koszul.coef 𝔹.cen U T).1) := by
  have e := (Rk.pi (fun T : Finset (Fin (r + 1)) => (⊤ : Submodule Kᵐᵒᵖ (M.obj (c + #T • 𝔹.h)))) fun _ => ⊥).symm
  rw [Submodule.pi_top, Submodule.pi_univ_bot, ← Rk.range_add_ker (Summit.Model.koszul 𝔹 M _),
    ← Rk.add_of_le (X := LinearMap.ker _) (LinearMap.range_le_ker_iff.2 (LinearMap.ext koszul_koszul)) bot_le] at e
  have k := e ▸ ENNReal.sum_ne_top.2 fun T _ => fin #T
  have l := ENNReal.add_ne_top.1 k; have m := ENNReal.add_ne_top.1 l.2
  refine (ENNReal.ofReal_toReal m.1).symm.trans (congrArg _ (.symm ?_))
  simp only [dim]
  rw [← ENNReal.toReal_sum fun T _ => fin #T]
  refine (congrArg (·.toReal - _) e).trans ?_
  simp only [ENNReal.toReal_add l.1 l.2, ENNReal.toReal_add m.1 m.2, blockRank]; ring

end

variable [F.IsWhole]

theorem of_central {x : Subring.center A} (m : x.1 ∈ F.sec v) : F.of v x ∈ Subring.center (F.Alg H) :=
  Subring.mem_center_iff.2 fun y => DirectSum.Decomposition.inductionOn (F.deg H) (motive := (Commute · _)) (.zero_left _) (fun {g} y => by
    obtain ⟨t, k, e⟩ := exists_of y.2
    rw [← e, commute_iff_eq, ← of_mul (g' := v) k m rfl, ← of_mul (g := v) m k (add_comm ..), Subring.mem_center_iff.1 x.2]) (fun _ _ => .add_left) y

theorem hasSkoda : Generic.HasSkoda (F.rich H) := fun g nef => by
  obtain ⟨x, -, m, exact⟩ := F.params (L := g.1) nef
  refine ⟨fun i => ⟨_, of_central (m i)⟩, fun _ => of_mem .., fun c cv t o => ?_⟩
  obtain ⟨s, k, rfl⟩ := exists_of o
  obtain ⟨b, p, rfl⟩ := exists_sum_of_koszul (N := fun j => F.sec ((c - d • g).1 + j • g.1)) (x := x) (s := s) (by convert k using 2; push_cast; module) fun c m z => by
    obtain ⟨b, _, p, -, e⟩ := exact _ cv c 0 m (fun _ => zero_mem _) (by rw [z, smul_zero])
    exact ⟨b, p, by simpa [IsWhole.zero] using e⟩
  replace p i : b i ∈ F.sec c := by simpa using p i
  exact ⟨(F.of c <| b ·), fun _ => of_mem .., (sum_congr rfl fun i _ => (of_mul (p i) (m i) rfl).symm).trans (of_sum (g := c + g) fun i _ => F.mul (p i) (m i)).symm⟩

section
variable (V : GrMod (F.deg H) (ModuleCat.{0} Kᵐᵒᵖ))

def Loses (a v : Deg H) (ε : ℝ) : Prop := ∀ s ∈ F.sec v, IsUnit s → dim V a + dim V (a + v) - 2 * reach V a (a + v) s ≤ ε

variable (𝒵 𝒱 h) in
structure IsFirm : Prop where
  space {a : Deg H} : IsConvex a.1 → IsLat K (V.obj a)
  unit {a : Deg H} : IsConvex a.1 → ∀ z ∈ 𝒱, reach V a (a + z) 1 = dim V a ∧ dim V (a + z) = dim V a
  kill {a : Deg H} : IsConvex a.1 → ∀ z ∈ 𝒵, IsConvex (a + z).1 → reach V a (a + z) 1 = 0
  thick {a : Deg H} : IsConvex a.1 → ∀ ε > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, Loses V a (θ • h) ε

variable {V}

theorem IsFirm.finite (k : IsFirm h 𝒵 𝒱 V) (c : IsConvex a.1) : elen (V.obj a) ≠ ∞ := Rk_ne_top (k.space c).fg_top _

theorem Loses.kernelCokernelLength_le {ε} (k : Loses V a v ε) (f : elen (V.obj a) ≠ ∞) (g : elen (V.obj (a + v)) ≠ ∞) {x} (u : x ∈ units F H) (m : x ∈ F.deg H v) : Hodge.kernelCokernelLength₂ V a (a + v) x ≤ .ofReal ε := by
  have unit : IsUnit (F.value x) := by obtain ⟨_, _, k, u, rfl⟩ := u; rwa [value_of k]
  have x := ker_eq (b := a + v) (s := F.value x) f; have y := coker_eq (a := a) (s := F.value ‹_›) g
  rw [add_sub_cancel_left, of_value m] at x y
  rw [Hodge.kernelCokernelLength₂, gauge_eq, gauge_eq, ENNReal.le_ofReal_iff_toReal_le (ENNReal.add_ne_top.2 ⟨Rk_row_ne_top f _ _, Rk_row_ne_top g _ _⟩)]
  all_goals have := k _ (value_mem m) unit
  exacts [ENNReal.toReal_add_le.trans (by linarith), by linarith [ENNReal.toReal_nonneg.trans_eq x, ENNReal.toReal_nonneg.trans_eq y]]

theorem IsFirm.isWeak (k : IsFirm h 𝒵 𝒱 V) (cv : IsConvex h.1) (pole : ∀ z ∈ 𝒱, IsConvex z.1 ∧ 0 ≤ z.1) (central : ∀ {U}, IsConvex U → ∃ z : Subring.center A, z.1 ∈ F.sec U ∧ IsUnit z.1) :
    Generic.IsWeak (F.rich H) (kindOf F 𝒵 𝒱) h V where
  finite := k.finite
  solid p z := have := k.space p; le_bot_iff.1 (saturated_bot ((gauge_eq ..).symm.trans z))
  compact _ _ _ p q z := by have := k.space p; simp only [gauge_eq]; exact exists_finset_inf (fun i => have := k.space (q i); saturated_bot.comap _) z
  unit := by
    rintro a _ p _ ⟨z, m, rfl⟩ rfl
    have q : IsConvex (a + z).1 := Divisors.add_mem p (pole z m).1
    have := k.space p; have := k.space q
    have x := ker_eq (b := a + z) (s := 1) (k.finite p); have y := coker_eq (a := a) (s := 1) (k.finite q)
    rw [(k.unit p z m).2] at y
    rw [add_sub_cancel_left, (k.unit p z m).1, sub_self, ENNReal.toReal_eq_zero_iff] at x y
    rw [show ((F.cox H).form z).x = F.of z 1 from ite_eq_left (pole z m).2]
    exact ⟨LinearMap.ker_eq_bot.1 (le_bot_iff.1 (saturated_bot (x.resolve_right (Rk_row_ne_top (k.finite p) _ _)))),
      LinearMap.range_eq_top.1 (top_le_iff.1 (saturated_range (V.act a (a + z) (F.of z 1)).hom (y.resolve_right (Rk_row_ne_top (k.finite q) _ _))))⟩
  kill := by
    rintro a p _ ⟨z, m, rfl⟩ (q : IsConvex (a + z).1)
    by_cases pos : 0 ≤ z.1
    · have := k.space q
      have := eq_zero_of_reach (k.kill p z m q)
      rw [add_sub_cancel_left] at this
      exact (congrArg _ (ite_eq_left pos)).trans this
    exact (congrArg _ (ite_eq_right pos)).trans (map_zero _)
  thick {a ε} p z := by
    obtain ⟨e, -, pos, le⟩ := ENNReal.lt_iff_exists_real_btwn.1 z
    filter_upwards [k.thick p e (ENNReal.ofReal_pos.1 pos), self_mem_nhdsWithin] with θ l (z : 0 < θ) s u m
      using (l.kernelCokernelLength_le (k.finite p) (k.finite (Divisors.add_mem p (Divisors.smul_mem z.le cv))) u m).trans le.le
  central {θ} z := let ⟨_, m, u⟩ := central (Divisors.smul_mem z.le cv); ⟨⟨_, of_central (v := θ • h) m⟩, ⟨θ • h, _, m, u, rfl⟩, of_mem ..⟩

end

variable {X : Summit.Model P d} {Y : X.Over} (V : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) (N : GrMod (Y.wide.deg H) (ModuleCat.{0} K'ᵐᵒᵖ))

structure Widens : Prop where
  space {a : Deg H} : IsConvex a.1 → IsLat K' (N.obj a)
  same {α β : Type} [Fintype α] [Fintype β] {a : α → Deg H} {b : β → Deg H} (x) : (∀ i, IsConvex (a i).1) → (∀ j, IsConvex (b j).1) → blockRank ((Y.constantSectionMap H).res N) a b x = blockRank V a b x
  limit {a b : Deg H} {t : I → Y.Ring} : IsConvex a.1 → IsConvex b.1 → IsConvex (b - a).1 → (∀ q, t q ∈ Y.all.sec ↑(b - a)) → Tendsto (reach V a b <| t ·) tripleUltrafilter (𝓝 (reach N a b (Y.seq t)))

variable {V N}

namespace Widens
variable (w : Widens V N)
include w

theorem reach_eq (p : IsConvex a.1) (q : IsConvex b.1) {s} (m : s ∈ Y.all.sec ↑(b - a)) : reach N a b (Y.steady s) = reach V a b s := by
  have := w.same (a := fun _ : Unit => a) (b := fun _ : Unit => b) (fun _ _ => Y.all.of (b - a) s) (fun _ => p) fun _ => q
  rw [blockRank_unit, blockRank_unit, (Y.constantSectionMap H).res_act N m] at this
  exact this

theorem reach_one (p : IsConvex a.1) (q : IsConvex b.1) (l : a.1 ≤ b.1) : reach N a b 1 = reach V a b 1 := map_one Y.steady ▸ w.reach_eq p q (Y.all.one (sub_nonneg.2 l))

theorem dim_eq (p : IsConvex a.1) : dim N a = dim V a := by simpa only [Summit.Model.reach_one] using w.reach_one p p le_rfl

theorem finite (c : IsConvex a.1) : elen (N.obj a) ≠ ∞ := Rk_ne_top (w.space c).fg_top _

theorem loses (big : X.IsBig H) (fin : ∀ {a : Deg H}, IsConvex a.1 → elen (V.obj a) ≠ ∞) (p : IsConvex a.1) (am : Transport.IsAmple (Y.all.rich H) v) (pos : 0 ≤ v.1) {ε} (x : Loses V a v ε)
    (y : Loses V a (v + v) ε) : Loses N a v (3 * ε) := fun s m u => by
  have q : IsConvex (a + v).1 := Divisors.add_mem p am.nef
  obtain ⟨θ, z, cv⟩ := id am
  replace m : s ∈ Y.wide.sec ↑(a + v - a) := by rwa [add_sub_cancel_left]
  obtain ⟨ρ, mρ, β, mβ, unit, e⟩ := Weak.Rows.exists_left big m z rfl
  choose c small units using fun q => Free.exists_unit (β q)
  have mem q : β q + Y.const (c q) ∈ Y.all.sec ↑(a + v + θ • Tests.Space.polar H - a) :=
    add_mem (mβ q) (Y.sec_le (by rw [add_assoc, add_sub_cancel_left]; exact add_nonneg pos (big.smul z).nonneg) (Y.const_mem_sec _))
  have same : Y.seq (fun q => β q + Y.const (c q)) = Y.seq ρ * s := e ▸ mk₃_eq_iff.2 (squeeze_zero (fun _ => norm_nonneg _) (fun q => le_of_eq_of_le (by open Summit.Free in simp [fn_const]) (small q))
    (by simpa only [← seq_apply, isUnit_iff_rank.1 (e ▸ unit.mul u), sub_self] using (tendsto_mk₃ (Y.fn <| β ·)).const_sub 1))
  have key : dim V a - ε ≤ _ := ge_of_tendsto' (w.limit (b := a + v + θ • Tests.Space.polar H) p (Divisors.add_mem q (big.smul z).convex)
      (by rw [add_assoc, add_sub_cancel_left]; exact Divisors.add_mem am.nef (big.smul z).convex) mem) fun i => by
    obtain ⟨t, k, o⟩ := Y.exists_central (U := (v - θ • Tests.Space.polar H).1) cv
    replace k : t.1 ∈ Y.all.sec ↑(a + (v + v) - (a + v + θ • Tests.Space.polar H)) := by convert k using 3; abel
    have := y _ (by simpa only [add_sub_cancel_left] using Y.all.mul_mem_sub (mem i) k) (o.mul (units i))
    linarith [reach_mul_le (fin p) (mem i) k, reach_le_right (a := a) (s := t.1 * (β i + Y.const (c i))) (fin (a := a + (v + v)) (Divisors.add_mem p (Divisors.add_mem am.nef am.nef)))]
  have down := reach_mul_le (c := a + v + θ • Tests.Space.polar H) (w.finite p) m ((NearSection₂.of_mem big mρ).mem big (by rw [add_sub_cancel_left]; exact (big.smul z).convex))
  obtain ⟨t, k, o⟩ := Y.exists_central (U := v.1) am.nef
  rw [same] at key
  linarith [x t k o, reach_le_left (b := a + v) (s := t.1) (fin p), w.dim_eq p, w.dim_eq q]

theorem isFirm (k : IsFirm h 𝒵 𝒱 V) (big : X.IsBig H) (am : Transport.IsAmple (Y.all.rich H) h) (pos : 0 ≤ h.1) (eff : ∀ z ∈ 𝒵, 0 ≤ z.1) (pole : ∀ z ∈ 𝒱, IsConvex z.1 ∧ 0 ≤ z.1) :
    IsFirm h 𝒵 𝒱 N := by
  refine ⟨w.space, fun {a} p z m => ?_, fun p z m q => (w.reach_one p q (le_add_of_nonneg_right (eff z m))).trans (k.kill p z m q), fun p ε z => ?_⟩
  · have q : IsConvex (a + z).1 := Divisors.add_mem p (pole z m).1
    rw [w.reach_one p q (le_add_of_nonneg_right (pole z m).2), w.dim_eq p, w.dim_eq q]; exact k.unit p z m
  have l := k.thick p _ (div_pos z three_pos)
  filter_upwards [l, (show Tendsto ((2 : ℝ) * ·) (𝓝[>] 0) (𝓝[>] 0) by simpa using Filter.TendstoNhdsWithinIoi.const_mul two_pos (tendsto_id (x := 𝓝[>] (0 : ℝ)))).eventually l,
    self_mem_nhdsWithin] with θ x y (o : 0 < θ)
  rw [two_mul, add_smul] at y
  exact mul_div_cancel₀ ε three_ne_zero ▸ w.loses big k.finite p (am.smul o) (smul_nonneg o.le pos) x y

theorem kos_eq (fin : ∀ {a : Deg H}, IsConvex a.1 → elen (V.obj a) ≠ ∞) {𝔹 : Axes (Y.all.deg H) d} {𝔻 : Axes (Y.wide.deg H) d} (deg : 𝔻.h = 𝔹.h) (eq : ∀ i, 𝔻.x i = (Y.constantSectionMap H).alg (𝔹.x i))
    (p : IsConvex a.1) (q : IsConvex 𝔹.h.1) : kos Rk N 𝔻.cen 𝔻.h a = kos Rk V 𝔹.cen 𝔹.h a := by
  have cv (n : ℕ) : IsConvex (a + n • 𝔹.h).1 := Divisors.add_mem p (nsmul_mem (S := (convex P).Convex) q n)
  rw [kos_eq_ranks 𝔻 fun n => w.finite (deg ▸ cv n), kos_eq_ranks 𝔹 fun n => fin (cv n), ← w.same _ (fun _ => cv _) fun _ => cv _, deg]
  simp only [w.dim_eq (cv _)]
  refine congrArg (fun D : _ →ₗ[K'ᵐᵒᵖ] _ => ENNReal.ofReal (_ - 2 * (Rk D.range ⊥).toReal)) (LinearMap.ext fun v => funext fun U => ?_)
  refine (koszul_apply 𝔻 N _ v U).trans (.trans (sum_congr rfl fun i m => ?_) (koszul_apply 𝔹 ((Y.constantSectionMap H).res N) (a + #· • 𝔹.h) v U).symm)
  rw [eq, N.restrict_act _ _ (Y.constantSectionMap H).alg_mem (by convert 𝔹.mem i using 2; rw [← card_erase_add_one m]; module)]; rfl

end Widens
end FormsAsCovers.Summit.Robustness.Link.Wide
