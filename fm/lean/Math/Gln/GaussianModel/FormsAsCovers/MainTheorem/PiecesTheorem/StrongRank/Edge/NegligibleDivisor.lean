import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Edge.RayToGrid
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDenominators.Exhaustion

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Rays.Edge
open CategoryTheory RamanujanBound Generic QuaternionForms Finset
open Transport.Frame (gauge_eq)
open scoped ENNReal

variable {P K : Type} [Grand.Limit.Divisors P] [GaussianFoundations.Laurent.OpField K] {d n A : ℕ} {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex}
  {V : GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {U X Y X' Y' : Generic.Part V} {a b c e g h q v w x : Deg H} {s t : 𝕐.all.Alg H} {u ξ ζ : Subring.center (𝕐.all.Alg H)}
  {𝓡 : Set (Deg H)} {𝔸 : Axes (𝕐.all.deg H) d} {η ε : ℝ≥0∞} {Φ : Deg H}
open Filter Topology
open Tests.Filtration (of_mem of_mul exists_of)

local notation "𝐡" => Tests.Space.polar H

variable (V a b s ε) in
def IsNearly : Prop := Rk (V.act a b s).hom.ker ⊥ ≤ ε ∧ Rk ⊤ (V.act a b s).hom.range ≤ ε

theorem IsNearly.pole (k : IsNearly V a b s ε) (p : IsPole V Φ) (x : Nef a) (y : Nef b) (m : s ∈ 𝕐.all.deg H (b - a)) (i : a + Φ = c := by module) (j : b + Φ = e := by module) : IsNearly V c e s ε := by
  have comm := act_central (V := V) (b' := e) p.s p.mem m i
  refine k.imp (le_trans (Rk.mono ?_ (Submodule.map_bot _).le) (Rk.map_le (V.act a c p.s).hom ..)).trans
    (le_trans (Rk.mono (fun z _ => ((p.bij y j).2 z).imp fun _ e => ⟨trivial, e⟩) ?_) (Rk.map_le (V.act b e p.s).hom ..)).trans
  · exact (p.bij x i).2.forall.2 fun z l => ⟨z, (injective_iff_map_eq_zero _).1 (p.bij y j).1 _ ((comm z).trans l), rfl⟩
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩; exact ⟨_, (comm z).symm⟩

theorem cen_pow (pos : 0 ≤ v.1) (j : ℕ) : (𝕐.all.cen v 1).1 ^ j = 𝕐.all.of (j • v) 1 := by
  induction j with
  | zero => rw [zero_smul, pow_zero, Tests.Filtration.of_one]
  | succ j ih => rw [pow_succ, ih]; exact (of_mul (𝕐.all.one (nsmul_nonneg pos j)) (𝕐.all.one pos) (succ_nsmul v j).symm).symm.trans (congrArg _ (one_mul 1))

theorem exists_factor {t} (pos : 0 ≤ v.1) (mem : t ∈ 𝕐.all.sec g) (k : 𝕐.IsBroad (g - v).1 t) (cv : Nef (q + g - a)) (deg : s ∈ 𝕐.all.deg H (q + v - a)) :
    ∃ y ∈ 𝕐.all.deg H (q + g - a), 𝕐.all.of g t * s = 𝕐.all.of v 1 * y := by
  obtain ⟨⟨s, m, rfl⟩, A, B, c, -, l, k⟩ := And.intro (exists_of deg) k
  obtain ⟨_, chart, axes, _⟩ := 𝕐.all.params c
  have : t * s ∈ 𝕐.all.sec (q + g - a).1 := Summit.Model.Over.cancel chart c cv fun i => mul_assoc _ t s ▸ 𝕐.sec_le (by grw [l]; exact le_of_eq (by push_cast; abel)) (𝕐.all.mul (k _ (axes i)) m)
  exact ⟨_, of_mem _ (t * s), (of_mul mem m rfl).symm.trans ((congrArg _ (one_mul _).symm).trans (of_mul (𝕐.all.one pos) this (by abel)))⟩

variable {L : ℕ → Type} [∀ m, GaussianFoundations.Laurent.OpField (L m)] {M : ∀ m, GrMod (𝕐.all.deg H) (ModuleCat.{0} (L m)ᵐᵒᵖ)} {l : Filter ℕ}

variable (Φ M l) in
structure IsFirm : Prop where
  big : 𝕏.IsBig H.1 ∧ Nef Φ ∧ 0 ≤ Φ.1
  lean (m : ℕ) : IsLean (M m)
  pole (m : ℕ) : Nonempty (IsPole (M m) Φ)
  thin {a : Deg H} {ε : ℝ≥0∞} : Weak.ample H a → 0 < ε → ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ k : ℕ, letI g := θ • 𝐡 + k • Φ; ∀ t ∈ 𝕐.all.sec g, IsUnit t → ∀ᶠ m in l, IsNearly (M m) a (a + g) (𝕐.all.of g t) ε
  socle {a : Deg H} (v : Deg H) : Nef a → ∃ (g : _) (y : Fin (d + 1) → _), Nef (g - v) ∧ (∀ j, y j ∈ 𝕐.all.deg H g) ∧ Tendsto (fun m => Rk (⨅ j, ((M m).act a (a + g) (y j)).hom.ker) ⊥) l (𝓝 0)

namespace IsFirm
variable (k : IsFirm Φ M l) (pos : 0 ≤ v.1) (neg : 𝕏.Negligible Φ v)
include k pos neg

theorem exists_narrow {θ : ℝ} (z : 0 < θ) : ∃ (j : ℕ) (t : _), letI g := θ • 𝐡 + j • Φ; Nef g ∧ t ∈ 𝕐.all.sec g ∧ IsUnit t ∧ 𝕐.IsBroad (g - v).1 t :=
  (tendsto_natCast_atTop_atTop.eventually (neg (k.big.1.smul z))).exists.imp fun j e => (e 𝕐).imp fun t ⟨unit, broad⟩ => by
    have cv : Nef (θ • 𝐡 + j • Φ) := (Nef.smul (a := 𝐡) H.2 θ).add (k.big.2.1.times j)
    rw [Nat.cast_smul_eq_nsmul] at broad
    exact ⟨cv, one_mul t ▸ broad.mem cv ((zero_add _).trans_le (sub_le_self _ pos)) (𝕐.all.one le_rfl), unit, broad⟩

variable [NeZero d]

set_option maxHeartbeats 800000 in
theorem equation (p : Weak.ample H a) (r : Weak.ample H (a + v)) (z : 0 < ε) : ∀ᶠ m in l, IsNearly (M m) a (a + v) (𝕐.all.of v 1) ε := by
  replace z := ENNReal.half_pos z.ne'
  obtain ⟨θ, θ0, first, second⟩ := (eventually_mem_nhdsWithin.and ((k.thin p z).and (k.thin r z))).exists
  obtain ⟨j, t, cg, mem, unit, broad⟩ := k.exists_narrow pos neg θ0
  specialize first j t mem unit; specialize second j t mem unit
  generalize θ • 𝐡 + j • Φ = g at *
  obtain ⟨b, y, far, deg, lim⟩ := k.socle v (Nef.add (Weak.isConvex_of_ample p) cg)
  obtain ⟨n, -, (room : Nef ((d + n : ℝ) • a - d • (a + v)))⟩ := ((tendsto_atTop_add_const_left _ (d : ℝ) tendsto_natCast_atTop_atTop).eventually
    (Transport.IsAmple.eventually (A := 𝕐.all.rich H) (h := a) p (d • (a + v)))).exists
  have d0 := NeZero.pos d
  filter_upwards [first, second, lim.eventually_le_const z] with m first second socle
  rw [← ENNReal.add_halves ε]
  refine ⟨(Rk.triangle ..).trans (add_le_add (((Rk.comap_le ((M m).act a _ (𝕐.all.of g t)).hom ..).trans socle).trans'
    (Rk.mono_left fun w zero => Submodule.mem_comap.2 ((Submodule.mem_iInf _).2 fun i => ?_))) first.1), ?_⟩
  · obtain ⟨s, lies, e⟩ := exists_of (deg i)
    have : s * t ∈ 𝕐.all.sec (b - v + g).1 := broad.mem (far.add cg) (le_of_eq (by push_cast; abel)) lies
    change (((M m).act _ _ _).hom ∘ₗ ((M m).act a _ _).hom) w = 0
    rw [← act_mul (of_mem ..) rfl, ← e, ← of_mul lies mem rfl, ← mul_one (s * t), of_mul this (𝕐.all.one pos) (by abel), act_mul (of_mem ..) rfl]
    exact LinearMap.ker_le_ker_comp _ _ zero
  let I : Generic.Part (M m) := hull {a + v} fun c => ((M m).act (a + g) (a + v + g) (𝕐.all.of v 1)).hom.range.comap ((M m).act c _ (𝕐.all.of g t)).hom
  have whole := (k.lean m).rank_row_le_pow_mul I (a := d • (d + n : ℝ)⁻¹ • (a + v)) (b := a + v) (Nef.smul (Weak.isConvex_of_ample r) (d + n)⁻¹) Nef.zero.of n (by match_scalars <;> field_simp)
  rw [Rk.eq_zero (Y := I.row (d • _)) fun w _ => mem_hull.2 <| forall_eq.2 fun s i => by
    obtain ⟨y, j, e⟩ := exists_factor pos mem broad (((room.smul (d + n)⁻¹).add cg).of (by match_scalars <;> field_simp)) i
    exact ⟨_, congr($((act_comp (M m) j (a + v + g) _).symm.trans ((congrArg _ e.symm).trans (act_comp (M m) i _ _))) w)⟩, mul_zero] at whole
  refine (Rk.triangle ..).trans ((add_le_of_nonpos_left whole).trans ((Rk.triangle ..).trans (add_le_add ?_ ((Rk.self_sup ..).trans_le ((Rk.anti_right bot_le).trans second.1)))))
  rw [← Submodule.comap_map_eq]
  refine (Rk.mono_left fun w i => ?_).trans ((Rk.comap_le ..).trans ((Rk.mono (Submodule.map_top _).ge ?_).trans ((Rk.map_le ((M m).act _ _ (𝕐.all.of v 1)).hom ..).trans first.2)))
  · simpa only [GrMod.act_one, ModuleCat.hom_id, LinearMap.id_apply] using mem_hull.1 i _ rfl 1 (sub_self (a + v) ▸ SetLike.one_mem_graded _)
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
  exact ⟨_, ⟨w, rfl⟩, (act_central (𝕐.all.cen v 1) (of_mem v 1) (by rw [add_sub_cancel_left]; exact of_mem ..) rfl w).symm⟩

set_option maxHeartbeats 800000 in
theorem ignores (am : Weak.ample H h) (nef : Nef w ∧ Nef (w + v)) (fin : 𝓡.Finite) (rows : ∀ c ∈ 𝓡, Weak.ample H c) (z : 0 < η) (A0 : 0 < A) {κ : ℕ → ℕ} (top : Tendsto κ l atTop) :
    ∀ᶠ m in l, ∀ ⦃𝓢⦄, (∀ b ∈ 𝓢, ∃ c ∈ 𝓡, ∃ i : ℕ, c + i • Φ = b) → Ignores n A (M m) (h + κ m • Φ) v w (𝕐.all.cen v 1) 𝓢 η := by
  have both {c} (p : Weak.ample H c) (j : ℕ) : Weak.ample H (c + j • w) ∧ Weak.ample H (c + j • w + j • v) :=
    ⟨(Weak.ample H).add p (nef.1.times j), by rw [add_assoc, ← smul_add]; exact (Weak.ample H).add p (nef.2.times j)⟩
  have each {c} (p : Weak.ample H c) (j : ℕ) : ∀ᶠ m in l, ∀ (i : ℕ) ⦃b⦄, c + j • w + i • Φ = b → IsNearly (M m) b (b + j • v) ((𝕐.all.cen v 1).1 ^ j) η :=
    (k.equation (v := j • v) (nsmul_nonneg pos j) (Nat.cast_smul_eq_nsmul ℝ j v ▸ neg.smul k.big.2.2 pos j) (both p j).1 (both p j).2 z).mono fun m near i b e => cen_pow (𝕐 := 𝕐) pos j ▸
      near.pole ((k.pole m).some.nsmul i) (Weak.isConvex_of_ample (both p j).1) (Weak.isConvex_of_ample (both p j).2) (by rw [add_sub_cancel_left]; exact of_mem ..) e (by rw [← e]; module)
  have start : Weak.ample H (A • h) := Robustness.Values.ample_nsmul (Y := 𝕐) am A0
  obtain ⟨δ, δ0, (round : Nef (h - δ • 𝐡))⟩ := show Transport.IsAmple (𝕐.all.rich H) h from am
  obtain ⟨θ, θ0, small, thin⟩ := (eventually_mem_nhdsWithin.and (((((continuous_const_mul (n : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds).eventually_le_const (u := δ) (by simpa)).and
    (k.thin (both start A).1 z))).exists
  obtain ⟨j, t, cg, mem, unit, broad⟩ := k.exists_narrow (v := A • v) (nsmul_nonneg pos A) (Nat.cast_smul_eq_nsmul ℝ A v ▸ neg.smul k.big.2.2 pos A) θ0
  filter_upwards [thin j t mem unit, each ((Weak.ample H).add start cg) A, top.eventually_ge_atTop (n * j),
    fin.eventually_all.2 fun c i => (Set.finite_Iic A).eventually_all.2 fun j _ => each (rows c i) j] with m thin last late all 𝓢 sub
  have cv : Nef _ := Weak.isConvex_of_ample (both start A).1
  refine ⟨of_mem v 1, fun b i j le => ?_, _, ⟨cg, ((round.add (Nef.smul (a := 𝐡) H.2 _ (sub_nonneg.2 small))).add (k.big.2.1.gap _ _ late)).of⟩, _, of_mem _ t,
    fun a p r i => cen_pow (𝕐 := 𝕐) pos A ▸ exists_factor (v := A • v) (nsmul_nonneg pos A) mem broad (p.add cg).of i,
    (thin.pole ((k.pole m).some.nsmul (A * κ m)) cv (cv.add cg) (by rw [add_sub_cancel_left]; exact of_mem ..)).2, (last (A * κ m) (by module)).1⟩
  obtain ⟨c, among, r, rfl⟩ := sub b i
  exact (all c among j le r (by module)).2

end IsFirm
end FormsAsCovers.Summit.Prime.Rays.Edge
