import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RegularPairs.FlatForm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RegularPairs.CoverKernel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.LatticePresentation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.FamilyLimit

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.RegularPairs
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt)
open scoped ENNReal NNReal
open Diagonal (Native gauge_eq_Rk)
open Diagonal.PartialClassEmbedding (Test ground_mem fn_ground)
open Summit.Free (rows)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H h : (convex P).Convex} {r : ℝ} (pos : 0 < r) {u : P → ℝ} {W : Y.flat.Mod H} {a b : Deg H}

theorem Rk_rows (c : IsConvex u) : Rk (rows Y pos u) ⊥ = .ofReal (r * X.vol u) := let ⟨_, q⟩ := X.exists_near c; by rw [Summit.Free.rows_eq q, Summit.Free.Rk_pads Y pos q]

theorem rows_mono : Monotone (rows Y pos) := fun _ _ l _ m => by simpa using Summit.Free.smul_mem_rows (Y.flat.all.one (sub_nonneg.2 l)) m

theorem smul_mem {s x} (m : s ∈ Y.flat.all.sec ↑(b - a)) (k : x ∈ rows Y pos (a.1 + u)) : Y.flat.fn s • x ∈ rows Y pos (b.1 + u) := by
  simpa only [Submodule.coe_sub, ← add_assoc, sub_add_cancel] using Summit.Free.smul_mem_rows m k

variable (u W) in
structure Cover where
  val (a : Deg H) : rows Y pos (a.1 + u) →ₗ[Y.flat.Cᵐᵒᵖ] W.obj a
  comm ⦃a b : Deg H⦄ ⦃s : Y.flat.Ring⦄ (m : s ∈ Y.flat.all.sec ↑(b - a)) (x : rows Y pos (a.1 + u)) : val b ⟨_, smul_mem pos m x.2⟩ = mul W a b s (val a x)

theorem exists_cover {u : Deg H} (φ : Summit.Free.module Y pos H ⟶ W.twist (-u)) : ∃ ψ : Cover pos u.1 W, ∀ a, Rk (ψ.val a).range ⊥ = Rk (φ.app (a + u)).hom.range ⊥ := by
  let i : (W.twist (-u)).twist u ≅ W := Axes.Hom.isoMk' (fun c => Axes.castIso W (add_neg_cancel_right c u)) fun c d _ _ =>
    Axes.Hom.cast_comm W (add_neg_cancel_right c _) (add_neg_cancel_right d _) rfl rfl rfl
  let ψ := (GrMod.twistF _ _ u).map φ ≫ i.hom
  refine ⟨⟨fun a => (ψ.app a).hom, fun a b s m x => .trans (congrArg _ (Subtype.ext ?_)) (map_mul_apply ψ ..)⟩, fun a => ?_⟩
  · exact (Summit.Free.mul_module (mem_shift m u) x).symm.trans congr(($(Covers.mul_twist (h := u) (a := a) (b := b) (Summit.Free.module Y pos H) s) x).1).symm
  exact .trans (congrArg₂ _ (LinearMap.range_comp ..) (Submodule.map_bot _).symm) (Rk.map_eq ((GrMod.eval _ _ a).mapIso i).toLinearEquiv.injective _ ⊥)

namespace Cover
variable {pos} (φ : Cover pos u W)

def ker (a : Deg H) := (φ.val a).ker.map (Submodule.subtype _)

theorem ker_le : φ.ker a ≤ rows Y pos (a.1 + u) := Submodule.map_subtype_le ..

theorem mem_ker (l : a.1 ≤ b.1) (x : rows Y pos (a.1 + u)) : x.1 ∈ φ.ker b ↔ mul W a b 1 (φ.val a x) = 0 := by
  rw [← φ.comm (Y.flat.all.one (sub_nonneg.2 l))]; simp [ker, rows_mono pos (add_le_add l le_rfl) x.2]

theorem late (l : a.1 ≤ b.1) : Rk (rows Y pos (a.1 + u) ⊓ φ.ker b) (φ.ker a) ≤ Rk (mul W a b 1).hom.ker ⊥ :=
  le_trans (Rk.mono_left fun x m => Submodule.mem_map.2 ⟨⟨x, m.1⟩, (φ.mem_ker l ⟨x, m.1⟩).1 m.2, rfl⟩) ((Rk.map_le _ _ _).trans (Rk.comap_le (φ.val a) (mul W a b 1).hom.ker ⊥))

end Cover

variable (h) in
theorem action_eq (A : Native X) (x) : (A.action h).hom x = A.y (X.self.fn (X.self.all.value x)) :=
  (RingHom.congr_fun ((A.action h).ext (f := (A.y.comp X.self.fn).comp X.self.all.value) fun _ _ m => congrArg (A.y.comp X.self.fn) (value_of m)) x).symm

variable (Y) in
theorem lattice_free (v : Deg h) : (Native.free Y pos).Lattice fun D : Deg h => rows Y pos (D.1 + v.1) :=
  ⟨fun _ _ _ m _ k => by simpa only [fn_ground] using! smul_mem pos (ground_mem Y.flat m) k,
    fun a => (Grand.ParametrisedFamilies.gauge_bot _).trans_ne ((Summit.Free.sheaf Y pos h).finite (a + v))⟩

variable {pos} in
def Cover.onto {v : Deg h} (φ : Cover pos v.1 W) (dom : h.1 ∈ Deg H) : Onto (ρ := ((Native.free Y pos).action h).hom) ⟨_, (lattice_free Y pos v).keeps⟩ (toGround dom W) :=
  ⟨fun a => φ.val (down dom a), fun a b x m y => by
    obtain ⟨s, k, rfl⟩ := exists_of m
    rw [Map.res_act _ _ k]; erw [Map.res_act (downMap Y.flat dom) W (a := a) (b := b) (ground_mem Y.flat k)]
    refine .trans (congrArg _ (Subtype.ext ?_)) (φ.comm (a := down dom a) (b := down dom b) (ground_mem Y.flat k) y)
    exact (LinearMap.congr_fun (action_eq h (Native.free Y pos) _) y.1).trans (congrArg (· • y.1) ((congrArg _ (congrArg _ (value_of k))).trans (fn_ground Y.flat s).symm))⟩

variable [NeZero d] {T : Test (X.self.all.axes h)}

variable (Y) in
theorem IsSuited.has_free (s : IsSuited T) {v : Deg h} (c : IsConvex v.1) (b) : ∃ a, T.Has ((Native.free Y pos).action h).hom b (fun D => rows Y pos (D.1 + v.1)) 0 a := by
  let y := Module.toModuleEnd (S := Y.flat.Fn) Y.flat.Cᵐᵒᵖ (Summit.Free.FreeAmbientModule Y pos)
  let i : ((Summit.Free.sheaf Y pos h).twist v c).M ⟶ Diagonal.PartialClassEmbedding.amb _ (y.comp (Y.flat.fn.comp Y.flat.all.value)) := GrMod.homMk (fun _ => ModuleCat.ofHom (Submodule.subtype _)) fun a c x m => by
    rw [GrMod.mk'_act m]; exact (show (Summit.Free.module Y pos h).act (a + v) (c + v) x = _ from GrMod.mk'_act (by rwa [add_sub_add_right_eq_sub])) =≫ _
  obtain ⟨O, zero⟩ := (Summit.Free.sheaf Y pos h).exists_multiple le_rfl zero_le_one
  have null (a) : O.size a = 0 := (zero.dim a).trans (zero_mul _)
  exact ⟨_, (congrArg (T.Has _ b · 0 _) (funext fun _ => (congrArg _ LinearMap.ker_zero).trans (Submodule.map_subtype_top _))).mp <|
    Diagonal.has_ker (E := O) (η := 0) (b := b) s.plain (s.γ ▸ s.large.nonneg) (s.large.isBig h.2 le_rfl) y 0 i (fun _ => Subtype.val_injective)
      fun _ _ => (gauge_eq_Rk ..).trans_le ((Rk.anti_right bot_le).trans ((ENNReal.toReal_eq_zero_iff _).1 (null _) |>.resolve_right (O.finite _)).le)⟩

variable (d) in
set_option maxHeartbeats 400000 in
theorem exists_has (b : ℕ) : ∃ (K : ℝ) (C : ℝ≥0), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H h r} {pos : 0 < r} {u v : Deg h} {W : Y.flat.Mod H} (φ : Cover pos u.1 W)
    {dom T χ} {t w : ℝ} {η : ℝ≥0}, letI g := t • (convex P).polar h; IsSuited (X := X) (h := h) T → IsNearThickComplex₂ ((convex P).polar h) w η (toGround dom W) χ → K + |t| ≤ w → IsConvex v.1 → g + u = v →
    Rk ⊤ (φ.val (down dom g)).range ≤ η → (∃ a, T.Has ((Native.free Y pos).action h).hom b (fun D => rows Y pos (D.1 + v.1)) 0 a ∧
      T.Has ((Native.free Y pos).action h).hom b (fun D => φ.ker (down dom (D + g))) (C * η) (a - testOf T (χ <| · + g))) ∧
        ∀ n ≤ b, Rk ⊤ (φ.val (down dom (n • (convex P).polar h + g))).range ≤ ↑(C * η) := by
  obtain ⟨K, C, kernel⟩ := exists_kernel d b
  refine ⟨K, C, fun {P _ X Y H h r pos u v W} φ dom T χ t w η s worth far c e first => ?_⟩
  obtain ⟨⟨f, Q, near, thick, chi⟩, a, top⟩ := And.intro (worth.twist h.2 far) (s.has_free Y pos c (b + K))
  have lattice := lattice_free Y pos u
  obtain ⟨has, onto⟩ := kernel (l := stage Y.flat.Cᵐᵒᵖ X h) (a := a) (η := η) ((φ.onto dom).shift (t • (convex P).polar h)) (s.suits _) rfl
    (fun x (m : _ = _) => (action_eq h _ x).trans (by rw [m, map_one, map_one])) (s.plain.acts _) (fun _ => lattice.finite _) (fun a c nef => by
      obtain ⟨z, m, unit, -⟩ := Summit.Free.exists_scalar X.self nef
      refine (Gauge.map_eq _ ((Module.End.isUnit_iff _).1 ((unit.map X.self.fn).map (Native.free Y pos).y)).1 ..).ge.trans (Gauge.mono _ ?_ bot_le)
      exact Submodule.map_le_iff_le_comap.2 (lattice.maps z (by rwa [add_sub_add_right_eq_sub])))
    ⟨thick.congr' (eventually_mem_nhdsWithin.mono fun θ (z : 0 < θ) => (Far.Line.thin_equations (g := θ • (convex P).polar h) (smul_nonneg z.le s.large.nonneg)).symm), nofun, nofun⟩
    near ((gauge_eq_Rk ..).trans_le (by rwa [← zero_add (t • _)] at first)) (by convert top.mono le_add_self le_rfl using 1; exact funext fun _ => congrArg (rows Y pos) (e ▸ add_assoc ..))
  exact ⟨⟨a, top.mono le_self_add le_rfl, chi ▸ has⟩, fun n l => (gauge_eq_Rk ..).ge.trans (onto n l)⟩

end FormsAsCovers.Summit.Robustness.RegularPairs
