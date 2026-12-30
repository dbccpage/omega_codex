import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.GroundSectionAction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.WideRingSubstitution
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.AlmostRegularity
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.Square.AmbientStages

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory QuaternionForms RamanujanBound Ram Filter Topology Robustness Robustness.Link Robustness.Link.Wide Tests.Filtration
open GaussianFoundations.Laurent (OpField)
open Summit.Model (dim reach blockRank)
open Products.Rough (ex dm Finite' length_map_of_injective)
open Robustness.Covers (Cvx)
open Grand.Limit (Divisors)
open Grand.Variety (ev)

noncomputable section

variable {P ι K L : Type} [Divisors P] [OpField K] [OpField L] {d N : ℕ} {X : Summit.Model P d} {Y : X.Over} {𝕋 : Summit.Near.EvenSiteBaseChange Y} {H : (convex P).Convex}
  {H' : (convex (P × ℝ)).Convex} (W : GrMod (Y.wide.deg H) (ModuleCat.{0} Lᵐᵒᵖ))

theorem isLat_range {V : Type} [AddCommGroup V] [Module Lᵐᵒᵖ V] [IsLat L V] (f : Module.End Lᵐᵒᵖ V) : IsLat L f.range := Saturated.isLat_of_fg QuaternionForms.saturated_bot (saturated_iff_fg.1 (Summit.Model.saturated_range f))

abbrev wideOn (a b : Deg H) (s : Y.flat.Fn) := (W.act a b (Y.wide.of (b - a) s)).hom

theorem on_on {a b c : Deg H} {s t} (m : s ∈ Y.wideSec ↑(b - a)) (k : t ∈ Y.wideSec ↑(c - b)) (v) : wideOn W b c t (wideOn W a b s v) = wideOn W a c (t * s) v :=
  congr($(act_of (F := Y.wide) W m k) v)

theorem mem_self {s} (m : s ∈ Y.wideSec 0) (a : Deg H) : s ∈ Y.wide.sec ↑(a - a) := by rwa [sub_self]

theorem on_one (a : Deg H) : wideOn W a a 1 = 1 := by rw [wideOn, sub_self, of_one, W.act_one]; rfl

theorem on_add {a b : Deg H} {s t} (m : s ∈ Y.wide.sec ↑(b - a)) (k : t ∈ Y.wide.sec ↑(b - a)) : wideOn W a b (s + t) = wideOn W a b s + wideOn W a b t :=
  congrArg ModuleCat.Hom.hom ((congrArg (W.act a b) (of_add m k)).trans ((W.act a b).map_add ..))

def rep (ρ : K →+* Y.flat.Fn) (m : ∀ c, ρ c ∈ Y.wideSec 0) (a : Deg H) : K →+* Module.End Lᵐᵒᵖ (W.obj a) :=
  .mk' ⟨⟨fun c => wideOn W a a (ρ c), (congrArg _ ρ.map_one).trans (on_one W a)⟩,
    fun x y => (congrArg (wideOn W a a) (ρ.map_mul x y)).trans (LinearMap.ext fun v => (on_on W (mem_self (m y) a) (mem_self (m x) a) v).symm)⟩
    fun x y => (congrArg (wideOn W a a) (ρ.map_add x y)).trans (on_add W (mem_self (m x) a) (mem_self (m y) a))

theorem dim_map_eq_norm_mul {V : Type} [AddCommGroup V] [Module Lᵐᵒᵖ V] [Finite' L V] (ρ : K →+* Module.End Lᵐᵒᵖ V) {U : Submodule Lᵐᵒᵖ V} (k : ∀ c, ∀ v ∈ U, ρ c v ∈ U) (c) : dm (U.map (ρ c)) = ‖c‖ * dm U :=
  (congrArg ENNReal.toReal (Blur.Skoda.len_map Rk ρ k (Rk.ne_top _ _) c)).trans (ENNReal.toReal_ofReal_mul _ _ (norm_nonneg c))

open GaussianFoundations.Laurent Grand.Variety in
theorem line_const (c : ℕ → UltraPower X.k late) : X.line.self.const c = (onLines X).ring (X.self.const c) := funext fun n => by
  obtain ⟨x, e⟩ := UltraPower.mk_surjective late (c n)
  change _ = UltraPower.map _ _ (UltraPower.map _ _ (X.self.const c n))
  rw [show X.self.const c n = .mk late (emb X.k X.F <| x ·) from (congrArg (emb (UltraPower X.k late) (UltraPower X.F late)) e.symm).trans (emb_mk x)]
  exact (congrArg (emb (UltraPower X.line.k late) (UltraPower X.line.F late)) e.symm).trans ((emb_mk (K := X.line.k) x).trans (.symm ((congrArg _ (UltraPower.map_mk ..)).trans
    ((UltraPower.map_mk ..).trans (congrArg _ (funext fun k => (Summit.Line.rational X.k X.F ℚ).const (x k)))))))

namespace Wheel

variable {T : PolarisedCircleProduct 𝕋.base.flat H H'} (w : Wheel T.toShiftRepresentation) {a b : Deg H'} {s : X.line.self.Ring}

abbrev proj (a : Deg H') := w.part (w.old.cut (arc T.L (slopes a)))

theorem proj_mem (c : Deg H) : w.proj a ∈ Y.wideSec ↑(c - c) := mem_self (w.part_mem _) c

theorem proj_proj : w.proj a * w.proj a = w.proj a := by rw [← map_mul, ShiftRepresentation.cut_mul, Set.inter_self]

theorem proj_moves (m : s ∈ X.line.self.all.sec ↑(b - a)) : w.proj b * (w.ring s * w.proj a) = w.ring s * w.proj a := by
  simpa only [map_sub, add_sub_cancel, mul_assoc] using w.moves T.L m (hasSlopes (b - a)) (slopes a)

variable [Fact (X.IsBig H)]

theorem mem (m : s ∈ X.line.self.all.sec ↑(b - a)) : w.ring s ∈ Y.wideSec ↑(T.mid b - T.mid a) := (w.twin (a := T.mid a) (b := T.mid b) m rfl).choose_spec.1.2.1

abbrev row (a : Deg H') := (wideOn W (T.mid a) (T.mid a) (w.proj a)).range

omit [Fact (X.IsBig H)] in
theorem fix (v : w.row W a) : wideOn W _ (T.mid a) (w.proj a) v.1 = v := by obtain ⟨_, v, rfl⟩ := v; rw [on_on W (w.proj_mem _) (w.proj_mem _), proj_proj]

def step (m : s ∈ X.line.self.all.sec ↑(b - a)) : w.row W a →ₗ[Lᵐᵒᵖ] w.row W b := (wideOn W _ _ (w.ring s)).restrict <| by
  rintro _ ⟨v, rfl⟩
  rw [on_on W (w.proj_mem _) (w.mem m), ← w.proj_moves m]; exact ⟨_, on_on W (Y.wide.mul_mem_sub (w.proj_mem _) (w.mem m)) (w.proj_mem _) v⟩

def long : GrMod (X.line.self.all.deg H') (ModuleCat.{0} Lᵐᵒᵖ) := .mk' (fun a => .of _ (w.row W a)) (fun _ _ _ m => ModuleCat.ofHom (w.step W (value_mem m)))
  (fun a b x y p q => ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun
    ((congrArg (wideOn W (T.mid a) (T.mid b)) ((w.ring.comp X.line.self.all.value).map_add x y)).trans (on_add W (w.mem (value_mem p)) (w.mem (value_mem q)))) v.1)))
  (fun a _ => ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun
    ((congrArg (wideOn W (T.mid a) (T.mid a)) (w.ring.comp (X.line.self.all.value (H := H'))).map_one).trans (on_one W _)) v.1)))
  fun a _ c x y p q _ => ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext (.trans (congrArg (wideOn W (T.mid a) (T.mid c) · v.1) ((w.ring.comp X.line.self.all.value).map_mul y x))
    (on_on W (w.mem (value_mem p)) (w.mem (value_mem q)) v.1).symm))

theorem long_act (m : s ∈ X.line.self.all.sec ↑(b - a)) : (w.long W).act a b (X.line.self.all.of (b - a) s) = ModuleCat.ofHom (w.step W m) := by
  have k {t} (n : t ∈ X.line.self.all.sec ↑(b - a)) (e : t = s) : ModuleCat.ofHom (w.step W n) = ModuleCat.ofHom (w.step W m) := by subst e; rfl
  have e {x} (n : x ∈ X.line.self.all.deg H' (b - a)) : (w.long W).act a b x = ModuleCat.ofHom (w.step W (value_mem n)) := by delta long; exact GrMod.mk'_act n
  exact (e (of_mem ..)).trans (k _ (value_of m))

theorem dim_long [Finite' L (W.obj (T.mid a))] : dim (w.long W) a = dm (w.row W a) ∧ dm (w.row W a) = width T.L (slopes a) * dim W (T.mid a) :=
  ⟨Products.Rough.length_top_subtype _, by rw [← w.old.norm_cut, row, LinearMap.range_eq_map]; exact dim_map_eq_norm_mul (rep W _ w.part_mem (T.mid a)) (U := ⊤) (fun _ _ => id) _⟩

theorem reach_long (m : s ∈ X.line.self.all.sec ↑(b - a)) : reach (w.long W) a b s = dm ((w.row W a).map (wideOn W _ (T.mid b) (w.ring s))) := by
  rw [reach, w.long_act W m]
  exact (length_map_of_injective (w.row W b).injective_subtype (w.step W m).range).symm.trans 
    (congrArg dm ((LinearMap.range_comp ..).symm.trans (LinearMap.range_domRestrict (w.row W a) (wideOn W _ (T.mid b) (w.ring s)))))

theorem le_reach [Finite' L (W.obj (T.mid a))] (m : s ∈ X.line.self.all.sec ↑(b - a)) :
    dim (w.long W) a + reach W (T.mid a) (T.mid b) (w.ring s) ≤ reach (w.long W) a b s + dim W (T.mid a) := by
  have := Products.Rough.dim_map_eq_sub_dim_inf_ker (wideOn W (T.mid a) (T.mid b) (w.ring s)) ⊤
  rw [Submodule.map_top] at this
  change reach W _ _ _ = dim W _ - _ at this
  rw [w.reach_long W m, (w.dim_long W).1, Products.Rough.dim_map_eq_sub_dim_inf_ker]
  linarith [Products.Rough.ex_mono (inf_le_inf_right (wideOn W (T.mid a) (T.mid b) (w.ring s)).ker (le_top (a := w.row W a))) (le_refl ⊥)]

variable {W} (fin : ∀ {a}, Cvx a → Finite' L (W.obj a))
include fin

theorem constRankBounded_long : ConstRankBounded (w.long W) := fun a cv c => by
  have := fin (a := T.mid a) (Summit.Line.isConvex_middle cv)
  let ρ : X.self.C →+* Y.flat.Fn := (Diagonal.PartialClassEmbedding.groundFn Y.flat).toRingHom.comp (Grand.Variety.emb _ _).toRingHom
  have eq (c : ℕ → GaussianFoundations.Laurent.UltraPower X.self.K Grand.Variety.late) : w.ring (X.line.self.const c) = ev (ev (ρ (.mk _ c))) := by
    rw [line_const, w.raise, Diagonal.PartialClassEmbedding.fn_ground]
    exact congrArg (ev <| ev <| Diagonal.PartialClassEmbedding.groundFn Y.flat ·) (Grand.Variety.emb_mk c).symm
  have mem : ∀ k, ev (ev (ρ k)) ∈ Y.wideSec 0 := (GaussianFoundations.Laurent.UltraPower.mk_surjective _).forall.2 fun c => by
    simpa only [eq, sub_self] using! w.mem (Summit.Model.Over.const_mem_sub (Y := X.line.self) c a)
  rw [w.reach_long W (Summit.Model.Over.const_mem_sub c a), (w.dim_long W).1, eq]
  refine (dim_map_eq_norm_mul (rep W (ev.comp (ev.comp ρ)) mem (T.mid a)) (U := w.row W a) ?_ (.mk _ c)).le
  rintro k _ ⟨v, rfl⟩
  exact ⟨_, (on_on W (mem_self (mem k) _) (w.proj_mem _) v).trans ((congrArg (wideOn W _ _ · v) (w.commute _ _).symm.eq).trans (on_on W (w.proj_mem _) (mem_self (mem k) _) v).symm)⟩

theorem blockRank_long {α β : Type} [Fintype α] [Fintype β] {a : α → Deg H'} {b : β → Deg H'} {s : β → α → _} {o} (m : ∀ j i, s j i ∈ X.line.self.all.sec ↑(b j - a i))
    (same : ∀ i, slopes (a i) = o) (cv : ∀ j, Cvx (b j)) (comm : ∀ j i c, Commute (w.ring (s j i)) (w.part c)) :
    blockRank (w.long W) a b (fun j i => X.line.self.all.of (b j - a i) (s j i)) =
      width T.L o * blockRank W (T.mid <| a ·) (T.mid <| b ·) fun j i => Y.wide.of (T.mid (b j) - T.mid (a i)) (w.ring (s j i)) := by
  have _ j := fin (a := T.mid (b j)) (Summit.Line.isConvex_middle (cv j))
  let ρ : Y.K →+* Module.End Lᵐᵒᵖ (∀ j, W.obj (T.mid (b j))) :=
    .mk' ⟨⟨fun c => .piMap fun j => rep W w.part w.part_mem (T.mid (b j)) c, by ext : 2; simp⟩, fun _ _ => by ext : 2; simp⟩ fun _ _ => by ext : 2; simp
  let B := Summit.Model.block W (T.mid <| a ·) (T.mid <| b ·) fun j i => Y.wide.of (T.mid (b j) - T.mid (a i)) (w.ring (s j i))
  have key c v : ρ c (B v) = B fun i => wideOn W _ _ (w.part c) (v i) := funext fun j => by
    change wideOn W (T.mid (b j)) (T.mid (b j)) (w.part c) (B v j) = _
    simp only [B, Summit.Model.block_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => (on_on W (w.mem (m j i)) (mem_self (w.part_mem c) _) _).trans ((comm j i c).eq ▸ (on_on W (mem_self (w.part_mem c) _) (w.mem (m j i)) _).symm)
  have val v : LinearMap.piMap (fun j => (w.row W (b j)).subtype) (Summit.Model.block (w.long W) a b (fun j i => X.line.self.all.of (b j - a i) (s j i)) v) = B (v · |>.1) := funext fun j => by
    simp only [B, LinearMap.coe_piMap, Pi.map_apply, Summit.Model.block_apply, w.long_act W (m _ _)]; exact map_sum (w.row W (b j)).subtype ..
  rw [← w.old.norm_cut]
  refine ((length_map_of_injective (f := LinearMap.piMap fun j => (w.row W (b j)).subtype) (.piMap fun _ => Subtype.val_injective) _).symm.trans (congrArg dm (le_antisymm ?_ ?_))).trans
    (dim_map_eq_norm_mul ρ (U := B.range) (by rintro c _ ⟨v, rfl⟩; exact ⟨_, (key c v).symm⟩) _)
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨_, ⟨(v · |>.1), rfl⟩, (key ..).trans (.trans (congrArg B (funext fun i => same i ▸ w.fix W (v i))) (val v).symm)⟩
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨_, ⟨fun i => ⟨_, v i, rfl⟩, rfl⟩, (val _).trans (by simp only [key, proj, same])⟩

theorem multiple [NeZero d] (m : H.1 ∘ Prod.fst ∈ Deg H') {o} (cv : Cvx o) (zero : T.mid o = 0) :
    Multiple {a | Cvx a} (width T.L (slopes o)) (((onLines X).map m).res ((w.long W).twist o)) (byTerms W) := fun α β _ _ a b s p q k => by
  have mid c : T.mid (((onLines X).map m).deg c + o) = c := by rw [map_add, zero, add_zero]; rfl
  rw [blockRank_twist _ _ _ k, ← blockRank_move (V := byTerms W) k GaussianFoundations.TestsBoundedBy.even, w.blockRank_long fin (o := slopes o) (a := fun i => ((onLines X).map m).deg (a i) + o)
    (b := fun j => ((onLines X).map m).deg (b j) + o) (s := fun j i => ((onLines X).map m).ring (s j i))
    (fun j i => by rw [add_sub_add_right_eq_sub]; exact (onLines X).mem (k j i)) (fun i => (map_add ..).trans (add_eq_right.2 (HasSlopes.of_eq (w := 0) (a i).1 fun _ _ _ => by simp).eq))
    (fun j => Cvx.add (a := ((onLines X).map m).deg (b j)) (Summit.Line.isConvex_fst (q j)) cv) fun _ _ _ => w.raise _ ▸ w.commute ..]
  simp only [mid]
  simp only [blockRank, Summit.Model.block, byTerms_act W (move_mem _ (k _ _)), w.raise, ← fn_even (H := H) (s _ _)] <;> rfl

end Wheel

theorem ample_mid (T : PolarisedCircleProduct Y H H') {a} : Weak.ample H' a → Weak.ample H (T.mid a) := fun ⟨δ, p, c⟩ => ⟨δ, p, by
  have : Cvx (T.mid (a - δ • (convex _).polar H')) := Summit.Line.isConvex_middle c
  rwa [map_sub, map_smul, T.mid_polar] at this⟩

set_option maxHeartbeats 800000 in
theorem Mild.long [Fact (X.IsBig H)] {K : ι → Type} [∀ i, OpField (K i)] {𝒰 h 𝒵 𝒱} {p : ι → Deg H'} {𝒵' 𝒱' : ι → Set (Deg H')} {W : ∀ i, GrMod (Y.wide.deg H) (ModuleCat.{0} (K i)ᵐᵒᵖ)}
    (m : Mild 𝒰 h 𝒵 𝒱 W) {𝕋 : ι → Summit.Near.EvenSiteBaseChange Y} {T : ∀ i, PolarisedCircleProduct (𝕋 i).base.flat H H'} (w : ∀ i, Wheel (T i).toShiftRepresentation) (mid : ∀ i, (T i).mid (p i) = h i)
    (short : ∀ i, breadth (p i) ≤ (T i).L) (kill : ∀ i, ∀ z ∈ 𝒵' i, 0 ≤ z.1 ∧ (T i).mid z ∈ 𝒵 i) (unit : ∀ i, ∀ z ∈ 𝒱' i, (Cvx z ∧ 0 ≤ z.1) ∧ slopes z = 0 ∧ (T i).mid z ∈ 𝒱 i) :
    Mild 𝒰 p 𝒵' 𝒱' fun i => (w i).long (W i) := by
  have cv i {a} (c : Cvx a) : Cvx ((T i).mid a) := Summit.Line.isConvex_middle c
  have fin i {a} (c : Cvx a) : Finite' (K i) ((W i).obj ((T i).mid a)) := ⟨Rk_ne_top (m.space i (cv i c)).fg_top _⟩
  have space i {a} (c : Cvx a) : IsLat (K i) (((w i).long (W i)).obj a) := have := m.space i (cv i c); isLat_range _
  refine ⟨space, fun i a c z k => ?_, fun i a c z k l => ?_, fun l k R ε pos => ?_⟩
  · obtain ⟨⟨x, y⟩, flat, k⟩ := unit i z k
    have := fin i c; have := fin i (c.add x)
    obtain ⟨r, e⟩ := m.unit i (cv i c) _ k
    have le := (w i).le_reach (W i) (Summit.Model.Over.mem_step (X.line.self.all.one y) a)
    rw [map_one, map_add, r] at le
    exact ⟨(Summit.Model.reach_le_left (Rk_ne_top (space i c).fg_top _)).antisymm (le_of_add_le_add_right le), by
      rw [((w i).dim_long _).1, ((w i).dim_long _).2, ((w i).dim_long _).1, ((w i).dim_long _).2, map_add, map_add, flat, add_zero, e]⟩
  · have := fin i l
    rw [(w i).reach_long _ (Summit.Model.Over.mem_step (X.line.self.all.one (kill i z k).1) a), map_one]
    have zero := m.kill i (cv i c) _ (kill i z k).2 (map_add (T i).mid a z ▸ cv i l)
    rw [← map_add] at zero
    exact le_antisymm ((Products.Rough.ex_mono LinearMap.map_le_range le_rfl).trans_eq zero) (Products.Rough.ex_nonneg ..)
  filter_upwards [m.smooth l k R _ (div_pos pos four_pos), self_mem_nhdsWithin] with θ k (z : 0 < θ)
  refine k.mono fun i k a c top => ?_
  obtain ⟨small, k⟩ := k (cv i c) (by simpa only [map_sub, map_smul, mid] using cv i top)
  have := fin i c
  have d0 := Summit.Model.dim_nonneg (M := W i) (a := (T i).mid a); have u := width_mem (L := (T i).L) (w := slopes a)
  have len := ((w i).dim_long (a := a) (W i)).1.trans ((w i).dim_long _).2
  refine ⟨by rw [len]; nlinarith only [small, pos, u.2, mul_nonneg z.le d0], fun v x y low s o unit => ?_⟩
  have cx : Cvx v := Weak.isConvex_of_ample x
  have := fin i (c.add cx)
  have le := (w i).le_reach (W i) (Summit.Model.Over.mem_step o a)
  replace k := k (ample_mid (T i) x) (fun _ => y _) (by simpa only [map_sub, map_smul, mid] using cv i low) _ (by simpa using! (w i).mem (Summit.Model.Over.mem_step o a)) (unit.map (w i).ring)
  have wide : width (T i).L (slopes (a + v)) ≤ width (T i).L (slopes a) + θ := width_le.trans <| add_le_add le_rfl <| (div_le_iff₀ (by positivity)).2 <| by
    have := breadth_nonneg low
    change |breadth (a + v) - breadth a| ≤ _
    rw [map_sub, map_smul, smul_eq_mul] at this
    grw [map_add, add_sub_cancel_left, abs_of_nonneg (breadth_nonneg cx), ← short i]; linarith only [this]
  have r := Summit.Model.reach_le_left (M := W i) (a := (T i).mid a) (b := (T i).mid a + (T i).mid v) (s := (w i).ring s) (Rk.ne_top _ _)
  have u' := width_mem (L := (T i).L) (w := slopes (a + v))
  rw [((w i).dim_long (a := a + v) _).1, ((w i).dim_long _).2]; rw [map_add (T i).mid] at le ⊢
  nlinarith only [le, len, k, r, small, pos, u'.1, u'.2, mul_le_mul_of_nonneg_right wide d0, Summit.Model.reach_le_right (M := W i) (a := (T i).mid a) (b := (T i).mid a + (T i).mid v)
    (s := (w i).ring s) (fin i (c.add cx)).1]

end

end FormsAsCovers.Summit.Prime.StrongRankDescent
