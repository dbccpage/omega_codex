import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.FirstCover

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open scoped ENNReal
local notation "I" => ℕ × ℕ × ℕ

variable {P V : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a h p u : Deg H} {K T δ η r r' : ℝ}
  [AddCommGroup V] [Module Y.Cᵐᵒᵖ V] {ρ : Y.Fn →+* Module.End Y.Cᵐᵒᵖ V} {Γ Ker Z : Deg H → Submodule Y.Cᵐᵒᵖ V} {Δ : Deg H → Prop} {𝔸 : Axes (Y.all.deg H) d} {o : Prop}

theorem IsImage.maps (k : IsImage ρ r Z o) {b : Deg H} {s} (x : Cvx a) (y : Cvx b) (m : s ∈ Y.all.sec ↑(b - a)) : Z a ≤ (Z b).comap (ρ (Y.fn s)) := by
  obtain ⟨E, -, -, e, -, eq⟩ := k
  rw [eq a x, eq b y, ← Rk.closure_comap]; exact Rk.closure_mono fun _ ⟨v, i⟩ => ⟨_, i ▸ e.comm m v⟩

theorem IsImage.onto (k : IsImage ρ r Z o) [Transport.Same (Y.all.axes H) 𝔸] (c : Cvx 𝔸.h) (x : Cvx a) :
    Rk (Z (a + (d + 1) • 𝔸.h)) (⨆ i, (Z (a + d • 𝔸.h)).map (ρ (Y.fn (Y.all.value (𝔸.x i))))) = 0 := by
  obtain ⟨E, -, -, e, -, eq⟩ := k
  have cv (n : ℕ) : Cvx (a + n • 𝔸.h) := (x.add (c.smul n.cast_nonneg)).congr
  rw [eq _ (cv _), eq _ (cv _), Rk.closure_left]
  refine Rk.eq_zero (Set.range_subset_iff.2 ((isExactAt_of_good (𝔸 := 𝔸) c (fun g i => FormsAsCovers.Language.good_of_noZero (𝔸 := Y.all.axes H) Transport.Same.left Transport.Same.right
    (E.regular g i)) x).onto rfl rfl (Submodule.comap (e.val _) (⨆ i, (Rk.closure (e.val (a + d • 𝔸.h)).range).map (ρ (Y.fn (Y.all.value (𝔸.x i)))))).toAddSubgroup fun i w => ?_))
  have m : 𝔸.x i ∈ Y.all.deg H (a + (d + 1) • 𝔸.h - (a + d • 𝔸.h)) := by rw [succ_nsmul, ← add_assoc, add_sub_cancel_left]; exact 𝔸.mem i
  exact Submodule.mem_iSup_of_mem i ⟨_, Rk.le_closure _ ⟨w, rfl⟩, by rw [← e.comm (value_mem m), Over.mul, of_value m]⟩

variable (M h η ρ Γ Ker Δ) in
structure Shows where
  T : Y.Mod H
  plain : IsPlain T
  thick : AreUniformlyThick tripleUltrafilter.1 fun _ => T
  e : Into T ρ
  injective : e.IsInjective
  φ : T ⟶ M.twist h
  top {a : Deg H} : IsAmple (Y.all.rich H) a → Γ a = Rk.closure (e.val a).range
  ker {a : Deg H} : IsAmple (Y.all.rich H) a → Ker a = Rk.closure ((φ.app a).hom.ker.map (e.val a))
  onto {a : Deg H} : Δ a → Rk ⊤ (φ.app a).hom.range ≤ .ofReal η

namespace Shows
variable (S : Shows M h η ρ Γ Ker Δ)
include S

def mono {η' Δ'} (l : η ≤ η') (k : ∀ a, Δ' a → Δ a) : Shows M h η' ρ Γ Ker Δ' := { S with onto := fun m => (S.onto (k _ m)).trans (ENNReal.ofReal_le_ofReal l) }

theorem nonempty_shows_limitAmbientSpace (big : X.IsBig H) (W : LimitAmbientSpace ρ) (L : Flat fun _ => M) : Nonempty (Shows (Over.spread L.mod) h η W.act (W.sub <| Γ ·) (W.sub <| Ker ·) Δ) := by
  obtain ⟨N⟩ := nonempty_flat big (fun a => (ENNReal.exists_nat_gt (S.plain.isOver a).finite).imp fun _ l _ => l.le) S.thick
  obtain ⟨⟨e, x, inj⟩, φ, y⟩ := And.intro (W.into N S.e big S.thick) (exists_next_hom big S.thick N L S.φ)
  refine ⟨_, (N.isPlain fun _ => S.plain.isOver).spread, areThick_next N big S.plain S.thick, e, inj.1 S.injective, φ, fun {a} am => ?_, fun {a} am => ?_,
    fun m => (y _).coker (isWhole_next ..).onto (isWhole_next ..).onto (.of_forall fun _ => S.onto m)⟩
  · rw [S.top am]; exact W.p.lim_closure.trans ((x a).range (isWhole_next ..).onto)
  rw [S.ker am, LimitAmbientSpace.sub, W.p.lim_closure, (x a).map]
  have k := (y a).comap (isWhole_next ..).onto (isWhole_next ..) fun _ => ⊥
  refine le_antisymm (Rk.le_closure_iff.2 (bot_unique ?_)) (Rk.closure_mono (Submodule.map_mono ((Submodule.comap_mono bot_le).trans k.le)))
  exact (Rk.closure_left ..).trans_le ((Rk.map_le ..).trans ((Rk.mono_left k.ge).trans ((Rk.comap_le _ _ ⊥).trans (((next L _).Rk_bot _).symm.trans (Rk.self _)).le)))

theorem le (am : IsAmple (Y.all.rich H) a) : Ker a ≤ Γ a := by rw [S.top am, S.ker am]; exact Rk.closure_mono LinearMap.map_le_range

theorem len (am : IsAmple (Y.all.rich H) a) : Rk (Γ a) (Ker a) ≤ elen (M.obj (a + h)) ∧ (Δ a → elen (M.obj (a + h)) ≤ .ofReal η + Rk (Γ a) (Ker a)) := by
  rw [S.top am, S.ker am, Rk.closure_left, Rk.closure_right, ← Submodule.map_top, Rk.map_eq (S.injective (cvx am)), ← Rk.map_bot, Submodule.map_top]
  exact ⟨Rk.mono_left le_top, fun m => (Rk.triangle ..).trans (add_le_add (S.onto m) le_rfl)⟩

theorem step (free : IsImage ρ r Γ o) [Transport.Same (Y.all.axes H) 𝔸] (c : Cvx 𝔸.h) (am : IsAmple (Y.all.rich H) a) (ex : IsExactAt 𝔸 (M.twist h) a)
    (w : ∀ n ≤ d + 1, Δ (a + n • 𝔸.h)) : Rk (Ker (a + (d + 1) • 𝔸.h)) (⨆ i, (Ker (a + d • 𝔸.h)).map (ρ (Y.fn (Y.all.value (𝔸.x i))))) ≤ 2 ^ (d + 1) * .ofReal η := by
  classical
  let g (U : Finset (Fin (d + 1))) := a + U.card • 𝔸.h
  have amp (U) : IsAmple (Y.all.rich H) (g U) := am.add (c.smul U.card.cast_nonneg).nef
  have eq (Z : Deg H → Submodule Y.Cᵐᵒᵖ V) : Rk (Z (a + (d + 1) • 𝔸.h)) (⨆ i, (Z (a + d • 𝔸.h)).map (ρ (Y.fn (Y.all.value (𝔸.x i))))) =
    Rk (Z (g .univ)) (⨆ i, (Z (g (Finset.univ.erase i))).map (ρ (Y.fn (Y.all.value (𝔸.x i))))) := by simp [g]
  have onto := (eq Γ).symm.trans (free.onto c am.nef)
  let D := koszul 𝔸 S.T g; let D' := koszul 𝔸 (M.twist h) g
  let f : (∀ U, S.T.obj (g U)) →ₗ[Y.Cᵐᵒᵖ] ∀ U, (M.twist h).obj (g U) := .piMap fun _ => (S.φ.app _).hom
  let ι := LinearMap.single Y.Cᵐᵒᵖ (fun U => S.T.obj (g U)) .univ
  have comm (v) : f (D v) = D' (f v) := funext fun U => (congrArg (S.φ.app _) (koszul_apply ..)).trans <| by
    rw [koszul_apply, map_sum]; exact Finset.sum_congr rfl fun i _ => (map_zsmul ..).trans (congrArg (Koszul.sign i U • ·) congr($(S.φ.comm ..) _))
  have val (i v) : S.e.val _ (S.T.act (g (Finset.univ.erase i)) (g .univ) (𝔸.x i) v) = ρ (Y.fn (Y.all.value (𝔸.x i))) (S.e.val _ v) := by
    have m : 𝔸.x i ∈ Y.all.deg H (g .univ - g (Finset.univ.erase i)) := by simpa [g, succ_nsmul] using 𝔸.mem i
    rw [← S.e.comm (value_mem m), Over.mul, of_value m]
  have full : Rk ⊤ (D.range.comap ι) = 0 := by
    rw [← Rk.map_eq (S.injective (cvx (amp .univ))), Submodule.map_top, ← Rk.closure_left, ← S.top (amp _)]
    refine Rk.zero_trans onto (Rk.iSup_eq_zero.2 fun i => ?_)
    rw [Rk.map_left, S.top (amp _), Rk.closure_left]
    refine Rk.eq_zero (Set.range_subset_iff.2 fun v => ⟨_, ⟨Pi.single (Finset.univ.erase i) (Koszul.sign i .univ • v), funext fun U => (koszul_apply ..).trans ?_⟩, val i v⟩)
    have no {k} (m : k ∈ U) (e : U.erase k = Finset.univ.erase i) : k = i ∧ U = .univ := by
      obtain rfl : k = i := by simpa using congrArg (k ∈ ·) e
      exact ⟨rfl, Finset.erase_injOn' k m (Finset.mem_univ k) e⟩
    obtain rfl | ne := eq_or_ne U .univ
    · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun k m n => by rw [Pi.single_eq_of_ne fun e => n (no m e).1, map_zero, smul_zero]]
      rw [Pi.single_eq_same, map_zsmul, smul_smul, show Koszul.sign i .univ * Koszul.sign i .univ = 1 from
        Finset.prod_mul_distrib.symm.trans (Finset.prod_eq_one fun _ _ => by split <;> rfl)]; simp [ι]
    exact (Finset.sum_eq_zero fun k m => by rw [Pi.single_eq_of_ne fun e => ne (no m e).2, map_zero, smul_zero]).trans (Pi.single_eq_of_ne (M := fun U => S.T.obj (g U)) ne _).symm
  have key : Rk (D.range ⊓ f.ker) (f.ker.map D) ≤ Rk ⊤ f.range := by
    refine (Rk.mono (X' := ((Submodule.map D' ⊤).comap f).map D) (Y' := ((f.range.map D').comap f).map D) ?_ ?_).trans (by grw [Rk.map_le, Rk.comap_le, Rk.map_le])
    · rintro _ ⟨⟨v, rfl⟩, m : f _ = 0⟩; exact ⟨v, ((ex (f v)).1 ((comm v).symm.trans m)).imp fun _ e => ⟨trivial, e⟩, rfl⟩
    rintro _ ⟨v, ⟨_, ⟨x, rfl⟩, e⟩, rfl⟩
    exact ⟨v - D x, show f _ = 0 by rw [map_sub, comm, e, sub_self], by rw [map_sub, show D (D x) = 0 from koszul_koszul x, sub_zero]⟩
  have small : Rk ⊤ f.range ≤ 2 ^ (d + 1) * .ofReal η := by
    refine (Rk.mono (X' := .pi .univ fun _ => ⊤) (Y' := .pi .univ fun U => (S.φ.app (g U)).hom.range) (Submodule.pi_top _).ge fun v m => ?_).trans ?_
    · choose x e using fun U => m U trivial; exact ⟨x, funext e⟩
    rw [Rk.pi]; exact (Finset.sum_le_sum fun U _ => S.onto (w _ (by simpa using U.card_le_univ))).trans (by simp)
  rw [eq, S.ker (amp _), Rk.closure_left, Rk.map_left]
  refine (Rk.triangle _ ((D.range ⊓ f.ker).comap ι) _).trans ((add_le_add ((Rk.inf_eq_zero (Y := D.range.comap ι) (Y' := f.ker.comap ι)).2 ⟨Rk.zero_trans (Rk.eq_zero le_top) full, Rk.eq_zero fun v m => funext fun U => ?_⟩).le
    ((Rk.anti_right ?_).trans ((Rk.comap_le ι ..).trans (key.trans small)))).trans (zero_add _).le)
  · obtain rfl | ne := eq_or_ne U .univ
    exacts [(congrArg (S.φ.app _) (Pi.single_eq_same (M := fun U => S.T.obj (g U)) .univ v)).trans m, (congrArg (S.φ.app _) (Pi.single_eq_of_ne ne _)).trans (map_zero _)]
  rintro v ⟨x, m : f x = 0, e⟩
  obtain rfl : D x .univ = v := (congrFun e _).trans (Pi.single_eq_same ..)
  rw [koszul_apply]
  refine sum_mem fun i _ => zsmul_mem (Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem i ?_)) _
  exact ⟨_, (S.ker (amp _)).ge (Rk.le_closure _ ⟨x _, congrFun m _, rfl⟩), (val i _).symm⟩

end Shows

namespace Part
variable {Γ : Part H ρ} (free : Γ.IsFree r) (big : X.IsBig H) (φ : Γ.mod ⟶ M.twist h)
include free

theorem IsFree.len (c : Cvx a) : Rk (Γ.row a) ⊥ = .ofReal (r * X.vol a) := by rw [← free.dim c, dim_mod, ENNReal.ofReal_toReal (Γ.ne_top _ _)]

include big

theorem IsFree.shows (k : ∀ a, Δ a → IsAmple (Y.all.rich H) a ∧ Rk ⊤ (φ.app a).hom.range ≤ .ofReal η) : Nonempty (Shows M h η ρ Γ.row (fun a => Rk.closure ((ker φ).row a)) Δ) := by
  have le : (Γ.core big).row ≤ Γ.row := fun a => (Γ.core_le big a).trans (free.closed a).closure_eq.le
  have eq {a} (am : IsAmple (Y.all.rich H) a) : (Γ.core big).row a = Γ.row a := by
    refine (Rk.closed_closure _).eq_of_le (le a) bot_le ?_ ((Γ.core big).ne_top a ⊥)
    refine (ENNReal.toReal_le_toReal (Γ.ne_top a ⊥) ((Γ.core big).ne_top a ⊥)).1 ?_
    rw [← dim_mod, free.dim (cvx am)]
    refine le_of_tendsto (x := 𝓝[<] 1) (f := fun t : ℝ => r * (t ^ d * X.vol a)) (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t m
    obtain ⟨δ, z, c⟩ := (eventually_narrow am (sub_pos.2 m.2)).exists
    rw [← X.vol_smul (cvx am) m.1.le]
    exact (free.dim ((Cvx.of am.nef).smul m.1.le)).ge.trans ((Γ.dim_le (b := a - δ • Tests.Space.polar H) (show Cvx _ from c.congr)).trans
      (Γ.dim_mod.trans_le (ENNReal.toReal_mono ((Γ.core big).ne_top a ⊥) (Rk.mono_left (Γ.le_core big z a)))))
  have onto {a} (am) : Function.Surjective ((incl le).app a).hom := fun v => ⟨⟨v.1, (eq am).ge v.2⟩, rfl⟩
  have plain := Γ.isPlain big free.plain le
  refine ⟨_, plain, areThick plain _, (Γ.core big).into, fun _ _ => Subtype.val_injective, incl le ≫ φ, fun {a} am => ?_, fun {a} am => congrArg _ ?_, fun {a} m => ?_⟩
  · exact (free.closed a).closure_eq.symm.trans (congrArg _ ((Submodule.range_subtype _).trans (eq am)).symm)
  · exact le_antisymm (fun _ ⟨v, m, e⟩ => ⟨⟨v.1, (eq am).ge v.2⟩, m, e⟩) fun _ ⟨v, m, e⟩ => ⟨⟨v.1, le a v.2⟩, m, e⟩
  exact (congrArg _ (LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (onto (k a m).1)))).trans_le (k a m).2

theorem IsFree.exists_second (N : Part H ρ) (l : N.row ≤ Γ.row) (W : LimitAmbientSpace ρ) (am : IsAmple (Y.all.rich H) u) {x y θ : ℝ} (x0 : 0 ≤ x) (lt : x < y) (θ0 : 0 < θ) (pos : 0 < r') :
    ∃ t ∈ Set.Ioo x y, ∃ Z, IsImage W.act r' Z ∧ (∀ a, Z a ≤ W.sub (Rk.closure (N.row (a + t • u)))) ∧
      .ofReal (Model.dim N.mod (x • u) - Model.dim Γ.mod ((y + θ) • u) ^ 2 / (r' * X.vol ↑(θ • u))) ≤ Rk (Z (θ • u)) ⊥ := by
  have le : (N.core big).row ≤ Γ.row := fun a => (N.core_le big a).trans ((Rk.closure_mono (l a)).trans (free.closed a).closure_eq.le)
  have plain := N.isPlain big free.plain le
  have thick := areThick plain tripleUltrafilter.1
  have cu : Cvx u := am.nef
  obtain ⟨c, c0, k⟩ := id am
  obtain ⟨t, m, steady, low⟩ := exists_steady plain c0 k lt
  obtain ⟨L⟩ := nonempty_flat big (fun a => (ENNReal.exists_nat_gt ((N.core big).finite a)).imp fun _ l _ => l.le) thick
  have vol := vol_pos big (am.smul θ0)
  obtain ⟨ψ, rank⟩ := Free.exists_large_hom L big steady (cu.smul θ0.le) vol pos ((N.core big).kernels _ _)
  obtain ⟨e, tracks, inj⟩ := W.into L (N.core big).into big thick
  refine ⟨t, m, _, isImage_free pos (e.comp ψ) nofun, fun a => (Rk.closure_mono (LinearMap.range_comp_le_range ..)).trans (((tracks _).range (isWhole_next ..).onto).ge.trans
    (W.p.mono fun _ => (Submodule.range_subtype _).trans_le (N.core_le big _))), ?_⟩
  have eq := Rk.map_eq (inj.1 (fun _ _ => Subtype.val_injective) ((cu.smul θ0.le).add (cu.smul (x0.trans m.1.le)))) (ψ.app (θ • u)).hom.range ⊥
  rw [Submodule.map_bot, ← LinearMap.range_comp] at eq
  refine (ENNReal.ofReal_le_of_le_toReal (le_trans ?_ rank)).trans (eq.ge.trans (Rk.closure_left ..).ge)
  have top {a} (c : Cvx ((y + θ) • u - a)) : Model.dim (N.core big).mod a ≤ Model.dim Γ.mod ((y + θ) • u) :=
    le_trans (by rw [dim_mod, dim_mod]; exact ENNReal.toReal_mono (Γ.ne_top _ _) (Rk.mono_left (le a))) (Γ.dim_le c)
  rw [sub_zero, mul_one_sub, ← mul_div_assoc, sq]
  exact sub_le_sub low (div_le_div_of_nonneg_right (mul_le_mul (top (cu.smul (x := y + θ - t) (by linarith [m.2])).congr) (top (cu.smul (sub_pos.2 m.2).le).congr) dim_nonneg dim_nonneg)
    (mul_pos pos vol).le)

end Part

end FormsAsCovers.Summit.Robustness.Covers
