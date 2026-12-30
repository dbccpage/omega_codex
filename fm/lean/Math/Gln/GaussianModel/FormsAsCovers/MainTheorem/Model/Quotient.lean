import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Multiples
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.DirectImage

noncomputable section
namespace FormsAsCovers.Summit.Model
open CategoryTheory Limits QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Finset Function Tests.Filtration

section
variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r} [Ring R]
  {M N Q : GrMod 𝒜 (ModuleCat.{0} R)} {g : G}

theorem koszul_app (f : M ⟶ N) (a v T) : koszul 𝔸 N a (fun U => f.app _ (v U)) T = f.app _ (koszul 𝔸 M a v T) := by
  rw [block_apply, block_apply, map_sum]; exact sum_congr rfl fun U _ => congr($(f.comm _ _ _) (v U)).symm

theorem IsExactAt.quot (m : IsExactAt 𝔸 M g) (n : IsExactAt 𝔸 N g) {f : M ⟶ N} {p : N ⟶ Q} (inj : ∀ k : ℕ, Injective (f.app (g + k • 𝔸.h)))
    (e : ∀ a, Function.Exact (f.app a) (p.app a)) (onto : ∀ a, Surjective (p.app a)) : IsExactAt 𝔸 Q g := by
  refine fun v => ⟨fun z => ?_, fun ⟨w, q⟩ => q ▸ koszul_koszul w⟩
  choose w q using fun T => onto _ (v T)
  obtain rfl := funext q
  choose u k using fun T => (e _ _).1 ((koszul_app p _ w T).symm.trans (congrFun z T))
  obtain ⟨t, rfl⟩ := (m u).1 (funext fun T => inj _ (by rw [← koszul_app f (g + #· • 𝔸.h), funext k, koszul_koszul]; exact (map_zero _).symm))
  obtain ⟨s, l⟩ := (n (w - fun T => f.app _ (t T))).1 (by rw [map_sub]; exact sub_eq_zero.2 (funext fun T => ((koszul_app f _ t T).trans (k T)).symm))
  exact ⟨fun T => p.app _ (s T), funext fun T => by rw [koszul_app, l, Pi.sub_apply, map_sub, (e _).apply_apply_eq_zero, sub_zero]⟩

theorem exists_cokernel (f : M ⟶ N) : ∃ (Q : _) (p : N ⟶ Q), f ≫ p = 0 ∧ (∀ a, Function.Exact (f.app a) (p.app a)) ∧ ∀ a, Surjective (p.app a) :=
  ⟨_, cokernel.π f, cokernel.condition f,
    fun a => (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 ((ShortComplex.exact_cokernel f).map (GrMod.eval 𝒜 _ a)),
    fun a => (ModuleCat.epi_iff_surjective ((GrMod.eval 𝒜 _ a).map (cokernel.π f))).1 inferInstance⟩

end

namespace Over.Sheaf
variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} (E : Y.Sheaf H) {a b g v : Deg H}

local notation "𝐡" => Tests.Space.polar H

theorem mul_twist (M : Y.Mod H) (s) : mul (M.twist g) a b s = mul M (a + g) (b + g) s := by simp only [mul, add_sub_add_right_eq_sub]

theorem thin_twist (M : Y.Mod H) : Over.thin (M.twist g) a v = Over.thin M (a + g) v := iSup_congr fun _ => by rw [add_right_comm a g, loss, mul_twist]; rfl

def twist (g : Deg H) (c : IsConvex g.1) : Y.Sheaf H where
  M := E.M.twist g
  plain := ⟨fun _ => E.plain.space _, fun a => by simpa only [IsOver, mul_twist] using E.plain.isOver (a + g)⟩
  regular a k := (Y.all.axes H).good_twist.2 (E.regular (a + g) (Divisors.add_mem k c))
  thick := by simpa only [thin_twist] using E.tendsto_thin (a := 𝐡 + g) (v := 𝐡) (Divisors.add_mem H.2 c) H.2

theorem size_twist (c) : (E.twist g c).size a = E.size (a + g) := rfl

theorem hilbert_twist [NeZero d] (c) : (E.twist g c).hilbert = .shift g E.hilbert :=
  polyFun_ext fun a k => ((E.twist g c).hilbert_eq k).trans (E.hilbert_eq (g := a + g) (Divisors.add_mem k c)).symm

variable {E} {F : Y.Sheaf H}

theorem exists_quotient (f : E.M ⟶ F.M) (inj : ∀ a : Deg H, IsConvex a.1 → Injective (f.app a)) : ∃ (Q : Y.Sheaf H) (p : F.M ⟶ Q.M), f ≫ p = 0 ∧
    (∀ a, Surjective (p.app a)) ∧ ∀ a : Deg H, IsConvex a.1 → Q.size a = F.size a - E.size a ∧
      ∀ v : Deg H, IsConvex v.1 → Over.thin Q.M a v ≤ Over.thin F.M a v + Over.thin E.M a v := by
  obtain ⟨N, p, zero, e, onto⟩ := exists_cokernel f
  have lies a : IsOver N a := (F.plain.isOver a).quot p (by simp [LinearMap.range_eq_top.2 (onto a)])
  have cv {g : Deg H} (c : IsConvex g.1) (n : ℕ) : IsConvex (g + n • 𝐡).1 := (convex P).Convex.add_mem c (nsmul_mem H.2 n)
  have reg : IsRegular N := fun g c => by
    simpa using good_iff_exact.2 (fun n => (isExactAt_of_good H.2 E.regular (cv c n)).quot (isExactAt_of_good H.2 F.regular (cv c n))
      (fun k => inj _ (cv (cv c n) k)) e onto) 0
  have size {a : Deg H} (c : IsConvex a.1) : dim N a + dim E.M a = dim F.M a := by
    have k := Rk.range_add_ker (p.app a).hom
    rw [LinearMap.range_eq_top.2 (onto a), LinearMap.exact_iff.1 (e a), Rk.range_left, Submodule.comap_bot, LinearMap.ker_eq_bot.2 (inj a c)] at k
    exact (ENNReal.toReal_add (lies a).finite (E.finite a)).symm.trans (congrArg _ k)
  have le {a v : Deg H} (c : IsConvex a.1) (k : IsConvex v.1) {s} (m : s ∈ Y.all.sec v) (u : IsUnit s) :
      dim N a + dim N (a + v) - 2 * reach N a (a + v) s ≤ Over.thin F.M a v + Over.thin E.M a v := by
    have l : Rk ⊤ (mul N a (a + v) s).hom.range ≤ Rk ⊤ (mul F.M a (a + v) s).hom.range :=
      (Rk.comap_eq (onto (a + v)) ..).ge.trans (Rk.mono le_top fun _ ⟨w, q⟩ => ⟨p.app a w, q ▸ (map_mul_apply p w).symm⟩)
    replace l := ENNReal.toReal_mono (Rk_row_ne_top (F.finite _) _ _) l
    rw [coker_eq (lies _).finite, coker_eq (F.finite _)] at l
    linarith [size c, size (a := a + v) (Divisors.add_mem c k), (loss_eq (E.finite _) (E.finite _)).ge.trans (loss_le_thin (E.finite a) (E.finite _) m u),
      (loss_eq (F.finite _) (F.finite _)).ge.trans (loss_le_thin (F.finite a) (F.finite _) m u), reach_le_left (b := a + v) (s := s) (E.finite a)]
  obtain ⟨Q, q, dense, same⟩ := reg.exists_sheaf (fun a _ => lies a) fun ε z =>
    (eventually_mem_nhdsWithin.and ((F.thick.add E.thick).eventually_le_const (u := ε) (by simpa))).exists.imp fun θ h => ⟨h.1, fun s m u => by
      linarith [le (a := 𝐡) (v := θ • 𝐡) H.2 (Divisors.smul_mem (le_of_lt h.1) H.2) m u, h.2, reach_le_right (a := 𝐡) (s := s) (lies (𝐡 + θ • 𝐡)).finite]⟩
  have eq {a : Deg H} (c : IsConvex a.1) : dim Q.M a = dim N a := by simpa only [reach_one] using (same a c).2 a c 1
  refine ⟨Q, p ≫ q, by rw [reassoc_of% zero, zero_comp], fun a w => ?_, fun a c => ⟨(eq c).trans (eq_sub_of_add_eq (size c)), fun v k =>
    Real.iSup_le (fun s => ?_) (add_nonneg (thin_nonneg ..) (thin_nonneg ..))⟩⟩
  · have := F.plain.space a; have := Q.plain.space a
    exact saturated_range ((p ≫ q).app a).hom ((congrArg (Rk ⊤) (LinearMap.range_comp_of_range_eq_top (q.app a).hom (LinearMap.range_eq_top.2 (onto a)))).trans
      (dense a)) Submodule.mem_top
  · have o : IsConvex (a + v).1 := Divisors.add_mem c k
    rw [loss_eq (Q.finite _) (Q.finite _), eq c, eq o, (same a c).2 _ o]; exact le c k s.2.1 s.2.2

variable (E) in
theorem exists_cut (x : IsConvex a.1) (y : IsConvex b.1) (l : a.1 ≤ b.1) (inj : ∀ g : Deg H, IsConvex g.1 → Injective (mul E.M (g + a) (g + b) 1)) :
    ∃ Q : Y.Sheaf H, Kills Q.M ↑(b - a) ∧ (∀ D, Kills E.M D → Kills Q.M D) ∧ ∀ g : Deg H, IsConvex g.1 → Q.size g = E.size (g + b) - E.size (g + a) ∧
      ∀ v : Deg H, IsConvex v.1 → Over.thin Q.M g v ≤ Over.thin E.M (g + b) v + Over.thin E.M (g + a) v := by
  have m (g : Deg H) : Y.all.of (b - a) 1 ∈ Y.all.deg H (g + b - (g + a)) := add_sub_add_left_eq_sub b a g ▸ of_mem ..
  have e (g : Deg H) : mul E.M (g + a) (g + b) 1 = E.M.act _ _ (Y.all.of (b - a) 1) := by rw [mul, add_sub_add_left_eq_sub]
  let f : E.M.twist a ⟶ E.M.twist b := ⟨fun g => mul E.M (g + a) (g + b) 1, fun g k s => by
    rw [e, e]
    exact (E.M.act_comp' (m k) _ s).trans ((congrArg _ (Subring.mem_center_iff.1 (Y.all.cen (b - a) 1).2 s).symm).trans (E.M.act_comp (m g) _ s).symm)⟩
  obtain ⟨Q, p, zero, onto, h⟩ := exists_quotient (E := E.twist a x) (F := E.twist b y) f inj
  refine ⟨Q, fun g k le => ModuleCat.hom_ext (LinearMap.ext ((onto g).forall.2 fun w => (map_mul_apply p w).symm.trans ?_)),
    fun D k => Kills.quot (fun g h l => (mul_twist E.M 1).trans (k _ _ ((add_right_comm ..).trans_le (add_le_add l le_rfl)))) Q.plain p
      fun a => (congrArg (Rk ⊤) (LinearMap.range_eq_top.2 (onto a))).trans (Rk.self ⊤), fun g c => ⟨(h g c).1, by simpa only [twist, thin_twist] using (h g c).2⟩⟩
  have := mul_mul (M := E.M) (a := g + b) (b := k + a) (c := k + b) (Y.all.one fun p => by have := le p; dsimp at this ⊢; linarith) (Y.all.one (by simpa using l)) w
  rw [one_mul] at this
  exact (congrArg (p.app k) (congr($(mul_twist E.M 1) w).trans this.symm)).trans congr(($zero).app k _)

end Over.Sheaf
end FormsAsCovers.Summit.Model
