import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.GroundSectionAction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.ThickComplexes

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory QuaternionForms RamanujanBound Ram Filter Topology Robustness Robustness.Link.Wide Tests.Filtration GenericFibreTheory.Rational
open GaussianFoundations.Laurent (OpField UltraPower)
open Summit.Model (dim reach blockRank)
open Summit.Model.Over (const_mem_sub)
open Products.Rough (ex dm Finite')
open Robustness.Covers (Cvx)
open Transport (cost)
open Transport.Frame (rowModuleFunctor rowsOf)
open Language.Thick (coh)
open Grand.Limit (Divisors IsConvex)
open Grand.Variety (late)
open scoped Grand.GradedComplexes

variable {P ι L : Type} [Divisors P] [OpField L] {d N : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {η : ℝ}

section

variable {R : Type} [Ring R] [BigLength R] {E : (Y.all.axes H).Mod R} {B : Deg H} (pos : 0 ≤ B.1) (kills : Grand.GradedComplexes.Kills ((Y.all.cox H).form B) (𝟙 E.obj))
include pos kills

theorem act_early {c : ℕ → UltraPower Y.K late} (z : ∀ᶠ n in late, c n = 0) (a : Deg H) : (coh 0 E).act a a (Y.all.of (a - a) (Y.const c)) = 0 := by
  classical
  let e : Y.Ring := Y.const fun n => if c n = 0 then 0 else 1
  have val n : e n = if c n = 0 then 0 else 1 := by change Grand.Variety.emb _ _ (ite ..) = _; split_ifs <;> simp
  have mem {D} (cv : IsConvex D) s : e * s ∈ Y.all.sec D := let ⟨_, q⟩ := X.exists_near cv
    (Tests.Tower.mem_sec (T := Y.tower) q).2 fun _ _ n => ((Tests.Tower.mem_sec (T := Y.tower) q).1 (zero_mem _) n).congr' (z.mono fun n z => by simp [val, z])
  have zero : e ∈ Y.all.sec ↑(a - a) := const_mem_sub _ a
  let w : Axes.Form (Y.all.deg H) := ⟨a - a, Y.all.of (a - a) e, of_mem .., fun y => .symm <| Subring.mem_center_iff.1
    (of_central (x := ⟨e, Subring.mem_center_iff.2 fun s => funext fun n => by simp [val]⟩) zero) y⟩
  have idem : IsIdempotentElem w := Grand.GradedComplexes.form_ext (by simp [w]) (((of_mul zero zero (by simp)).symm).trans (congrArg _ (funext fun n => by simp +contextual [val])))
  obtain ⟨n, cv⟩ := (Tests.Space.eventually_convex (-B)).exists
  have := (Tests.Mods.covers_ofFn (s := fun j => ⟨_, _, (Y.all.axes H).mem j, (Y.all.axes H).central j⟩) (fun j => ⟨1, Ideal.subset_span ⟨j, (pow_one _).symm⟩⟩) E.obj).kills (w := w) <|
    List.forall_mem_ofFn_iff.2 fun j => ⟨n, kills.of_dvd <| by
      have m := value_mem (SetLike.pow_mem_graded n ((Y.all.axes H).mem j))
      refine ⟨⟨n • (convex P).polar H + -B, _, of_mem _ (e * Y.all.value ((Y.all.axes H).x j ^ n)), fun y => .symm <| Subring.mem_center_iff.1 (of_central
        (x := ⟨_, mul_mem (Subring.mem_center_iff.2 fun s => funext fun n => by simp [val]) (map_pow Y.all.value .. ▸ pow_mem (Values.scalars (Y.all.axes H) j).2 n)⟩) (mem cv _)) y⟩,
        Grand.GradedComplexes.form_ext (by simp [w]; rfl) ?_⟩
      rw [Grand.GradedComplexes.mul_x, Grand.GradedComplexes.mul_x, (form_eq pos).2, ← of_mul (Y.all.one pos) (mem cv _) (add_add_neg_cancel'_right ..), one_mul, of_mul zero m (by simp; rfl),
        of_value (SetLike.pow_mem_graded n ((Y.all.axes H).mem j))]; rfl⟩
  rw [idem.pow_eq (by simp)] at this
  rw [show Y.const c = Y.const c * e from funext fun n => by rw [Pi.mul_apply, val]; split_ifs with z; exacts [(congrArg (Grand.Variety.emb _ _) z).trans (by simp), (mul_one _).symm],
    ← act_of _ zero (const_mem_sub c a), Far.Line.act_of_kills this, Limits.zero_comp]

theorem rank_const (c) (a : Deg H) : rank ((coh 0 E).act a a (Y.all.of (a - a) (Y.const c))) ≤ ‖UltraPower.mk late c‖ * len ((coh 0 E).obj a) := by
  let ρ : (ℕ → UltraPower Y.K late) →+* End ((coh 0 E).obj a) := .mk' ⟨⟨fun c => (coh 0 E).act a a (Y.all.of (a - a) (Y.const c)), by simp [of_one]⟩,
    fun x y => by simpa only [map_mul] using! (act_of (coh 0 E) (const_mem_sub y a) (const_mem_sub x a)).symm⟩
    fun x y => by simp only [MonoidHom.coe_mk, OneHom.coe_mk, map_add, of_add (const_mem_sub x a) (const_mem_sub y a)]
  refine ge_of_tendsto ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _) (eventually_nhdsWithin_of_forall (s := Set.Ioi ‖UltraPower.mk late c‖) fun r l => ?_)
  obtain one | one := le_total 1 r
  · exact le_trans (by linarith only [(isoError_nonneg (ρ c)).trans_eq (isoError_eq (ρ c))] : RamanujanBound.rank (ρ c) ≤ len ((coh 0 E).obj a)) (le_mul_of_one_le_left (len_nonneg _) one)
  obtain ⟨p, -, rfl⟩ := GaussianFoundations.Laurent.exists_idempotent (UltraPower Y.K late) ((norm_nonneg _).trans (le_of_lt l)) one
  choose! u v e using fun n => GaussianFoundations.Laurent.exists_factor (x := c n) (y := p)
  have : ρ c = ρ u * ρ (fun _ => p) * ρ v := by
    rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
    exact act_early pos kills (((UltraPower.tendsto_rank ..).eventually_le_const l).mono fun n l => sub_eq_zero.2 (e n l).symm) a
  exact (congrArg RamanujanBound.rank this).trans_le ((rank_comp_le_right ..).trans ((rank_comp_le_left ..).trans ((rank_action (ρ.comp (Pi.constRingHom ..)) p).trans (mul_comm ..)).le))

end

theorem off_eq {U W : Type} [AddCommGroup U] [Module Lᵐᵒᵖ U] [AddCommGroup W] [Module Lᵐᵒᵖ W] [Finite' L U] [Finite' L W] (f : U →ₗ[Lᵐᵒᵖ] W) :
    Exact.off Rk f = .ofReal (dm (⊤ : Submodule Lᵐᵒᵖ U) + dm (⊤ : Submodule Lᵐᵒᵖ W) - 2 * dm f.range) := by
  have b := Products.Rough.dim_map_eq_sub_dim_inf_ker f ⊤
  rw [Submodule.map_top, top_inf_eq] at b
  rw [Exact.off, ← ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨Rk.ne_top _ _, Rk.ne_top _ _⟩), ENNReal.toReal_add (Rk.ne_top _ _) (Rk.ne_top _ _)]
  exact congrArg _ (show dm f.ker + ex ⊤ f.range = _ by rw [Products.Rough.ex_of_le le_top]; linarith)

theorem off_map_app_eq_isoError {M M' : GrMod (Y.all.deg H) (Spaces Lᵐᵒᵖ)} (f : M ⟶ M') (a) : Exact.off Rk (((rowModuleFunctor _ _).map f).app a).hom = .ofReal (isoError (f.app a)) := by
  rw [off_eq, Products.Rough.length_top_rowModule, Products.Rough.length_top_rowModule, Products.Rough.length_range_rowModule_map, isoError_eq]

theorem Joins.comp {M V M' V' : GrMod (Y.all.deg H) (ModuleCat.{0} Lᵐᵒᵖ)} {S} (u : M ⟶ M') (v : V ⟶ V') (z : ∀ a ∈ S, Exact.off Rk (u.app a).hom = 0 ∧ Exact.off Rk (v.app a).hom = 0) :
    Joins M V S η → Joins M' V' S η := fun ⟨Z, f, g, k⟩ =>
  have le {M M'} (f : Z ⟶ M) (u : M ⟶ M') a (z : Exact.off Rk (u.app a).hom = 0) : Exact.off Rk ((f ≫ u).app a).hom ≤ Exact.off Rk (f.app a).hom := by
    obtain ⟨x, y⟩ := add_eq_zero.1 z
    change Exact.off Rk ((u.app a).hom ∘ₗ (f.app a).hom) ≤ _
    refine add_le_add ((Rk.triangle _ (f.app a).hom.ker _).trans ((add_le_add ((Rk.comap_le (f.app a).hom _ ⊥).trans x.le) le_rfl).trans_eq (zero_add _))) ?_
    grw [Rk.triangle _ (u.app a).hom.range, y, zero_add, LinearMap.range_comp, LinearMap.range_eq_map, Rk.map_le]
  ⟨Z, f ≫ u, g ≫ v, fun a m => (k a m).imp (le _ _ a (z a m).1).trans (le _ _ a (z a m).2).trans⟩

theorem exists_lattice (M : GrMod (Y.all.deg H) (ModuleCat.{0} Lᵐᵒᵖ)) [Products.Rough.HasLengths M] : ∃ (V : _) (f : M ⟶ V), (∀ a, IsLat L (V.obj a) ∧ Exact.off Rk (f.app a).hom = 0) ∧
    (∀ a b s, reach V a b s = reach M a b s) ∧ ∀ {α β : Type} [Fintype α] [Fintype β] (a : α → _) (b : β → _) x, blockRank V a b x = blockRank M a b x := by
  choose n ι z using fun a => (ENNReal.exists_nat_gt (Rk.ne_top (⊤ : Submodule Lᵐᵒᵖ (M.obj a)) ⊥)).imp fun _ l => Summit.Model.exists_embedding l.le
  obtain ⟨R, h⟩ := Summit.Model.exists_matrices z
  have same {α β : Type} [Fintype α] [Fintype β] (a : α → _) (b : β → _) x := (R.of_module.rank a b x).trans (h.rank a b x).symm
  let f a : M.obj a →ₗ[Lᵐᵒᵖ] Mx.img (R.act a a 1) := (ι a).codRestrict _ fun v => ⟨_, (h.shows a).fix v⟩
  refine ⟨R.module, GrMod.homMk (fun a => ModuleCat.ofHom (f a)) fun a b x m => ?_, fun a => ⟨inferInstanceAs (IsLat L (Mx.img _)), add_eq_zero.2 ⟨?_, ?_⟩⟩, by simp only [← blockRank_one, same, implies_true], same⟩
  · obtain ⟨s, k, rfl⟩ := exists_of m
    exact ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext ((h.comm k v).symm.trans (R.of_module.comm k (f a v))))
  · exact (congrArg (Rk · ⊥) (LinearMap.ker_codRestrict ..)).trans (z a)
  exact (congrArg _ (LinearMap.range_codRestrict ..)).trans ((Rk.top_comap_subtype ..).trans (h.shows a).dense)

theorem mild_of_deep [NeZero d] {K : ι → Type} [∀ i, OpField (K i)] [∀ i, Algebra ℚ (K i)] {𝒰 h} {𝒵 𝒱 : ι → Set (Deg H)} {E : ∀ i, (Y.all.axes H).Mod (K i)ᵐᵒᵖ}
    {V : ∀ i, GrMod (Y.all.deg H) (ModuleCat.{0} (K i)ᵐᵒᵖ)} (s : ∀ i, Suits N (h i) (𝒵 i) (𝒱 i) ∧ (𝒵 i).Nonempty) (has : ∀ i, (kindOf Y.all (𝒵 i) (𝒱 i)).Has (h i) (E i))
    (deep : AreDeep (H := fun _ => H) 𝒰 h 𝒵 𝒱 (fun _ => Y.all) E) (space : ∀ i a, IsLat (K i) ((V i).obj a)) (same : ∀ i a b s, reach (V i) a b s = reach (rowsOf (E i)) a b s) :
    Mild 𝒰 h 𝒵 𝒱 V ∧ ∀ i, ConstRankBounded (V i) := by
  replace same i a b s : reach (V i) a b s = rank ((coh 0 (E i)).act a b (Y.all.of (b - a) s)) := (same ..).trans <|
    (congrArg ENNReal.toReal ((Robustness.Sub.erank_eq _).symm.trans (Transport.Frame.erank_gradedPoints_act ..))).trans (ENNReal.toReal_ofReal (RamanujanBound.rank_nonneg _))
  have size i a : dim (V i) a = len ((coh 0 (E i)).obj a) := by rw [← Summit.Model.reach_one, same, sub_self, of_one, GrMod.act_one, rank_of_mono]
  have kills i {z} (m : z ∈ 𝒵 i) : Grand.GradedComplexes.Kills ((Y.all.cox H).form z) (𝟙 (E i).obj) := Grand.GradedComplexes.kills_id.2 congr($((has i).kill _ ⟨z, m, rfl⟩).hom)
  refine ⟨⟨fun i a _ => space i a, fun i a _ z m => ?_, fun i a _ z m _ => ?_, fun l m T ε p => ?_⟩, fun i a _ c => ?_⟩
  · have := (has i).inverts (a + z) _ ⟨z, m, rfl⟩
    rw [Tests.Cox.form_g, (form_eq ((s i).1.pole z m).1.2).2, add_sub_cancel_right] at this
    rw [same, size, size, add_sub_cancel_left, ← rank_of_epi ((coh 0 (E i)).act a (a + z) (Y.all.of z 1)), and_self, rank_of_mono]
  · rw [same, add_sub_cancel_left, ← (form_eq ((s i).1.kill z m).1).2, Far.Line.act_of_kills (kills i m), RamanujanBound.rank_zero]
  · have := Transport.cost_twist_constant_pos d |T|; have := Transport.cost_twist_constant_pos d 1
    obtain ⟨δ, z, lt⟩ := exists_pos_mul_lt p (cost d |T| * (1 + cost d 1))
    have : ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ i in l, Transport.thin (Transport.injective Y H) (h i) (θ • h i) (E i) + θ * Transport.size (h i) (E i) ≤ δ := by
      obtain rfl | ⟨i, rfl⟩ := m; exact (deep δ z).mono fun _ k => k.mono fun _ => And.right
      exact ((has i).thick.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (Transport.size (h i) (E i)))).eventually_le_const (by simpa)
    filter_upwards [this, Ioc_mem_nhdsGT one_pos] with θ k ⟨θ0, θ1⟩
    refine k.mono fun i k a c top => ?_
    have nef := (s i).1.nef
    have dom : Transport.Dom (Y.all.rich H) (|T| • h i) a := Covers.In.of c (top.add (nef.smul (sub_nonneg.2 (le_abs_self T)))).congr
    have x := (le_add_of_nonneg_right (mul_nonneg θ0.le (Transport.size_nonneg ..))).trans k; have y := (le_add_of_nonneg_left (Transport.thin_nonneg ..)).trans k
    refine ⟨?_, fun v am _ low t o u => ?_⟩
    · grw [size, Transport.len_le_row, Transport.row_le (A := Y.all.rich H) nef dom, mul_left_comm, y, ← lt]; gcongr; exact le_mul_of_one_le_right (by positivity) (by linarith)
    obtain ⟨z, mem, unit⟩ := Y.exists_central low
    have inj : Y.all.of (θ • h i - v) z ∈ Transport.injective Y H := ⟨_, _, mem, unit, rfl⟩
    have mono := Transport.thin_mono (A := Y.all.rich H) (U := Transport.injective Y H) (g := v) nef ((Covers.In.of low (Cvx.of (Weak.isConvex_of_ample am)).congr : Covers.In θ (h i) _).mono nef θ1)
      (of_mem ..) (fun _ j => ⟨Transport.mul_mem_injective inj j, Transport.mul_mem_injective j inj⟩) (add_sub_cancel ..) (E i)
    grw [same, size, size, ← isoError_eq, add_sub_cancel_left, Transport.isoError_le_lossAt, Transport.cost_lossAt_le_const_mul_loss (A := Y.all.rich H) nef dom,
      Transport.loss_le_thin (U := Transport.injective Y H) ⟨_, t, o, u, rfl⟩ (of_mem ..), mono, x, ← mul_assoc, lt]
  obtain ⟨z, m⟩ := (s i).2
  rw [same, size]; exact rank_const ((s i).1.kill z m).1 (kills i m) c a

end FormsAsCovers.Summit.Prime.StrongRankDescent
