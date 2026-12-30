import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Relations.Pushforward
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.ComparableProducts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.SingleRound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Quotient

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Link

open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology RamanujanBound Covers Finset
open GaussianFoundations.Laurent hiding reach
open Summit.Model Summit.Model.Over
open Summit.Transport (IsFine IsAmple thinAt cost)
open Transport.Frame (rowsOf)

variable {P P' : Type} [Divisors P] [Divisors P'] {d d' k : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} {H : (convex P).Convex} {H' : (convex P').Convex} {a g p : Deg H}
  {θ K : ℝ} {ω : ℝ → ℝ} {𝒵 : Set (P → ℝ)}

section

variable {Y : X.Over} {M : Y.Mod H}

structure IsExactPlainThick (M : Y.Mod H) (p : Deg H) (K : ℝ) (ω : ℝ → ℝ) (𝒵 : Set (P → ℝ)) : Prop extends IsKoszul M p K where
  field {a : Deg H} : In K p a → IsOver M a
  thin {a v : Deg H} {θ : ℝ} : In K p a → θ ∈ Set.Ioc 0 1 → Cvx v → Cvx (θ • p - v) → Kernels M a v (ω θ) ∧ dim M (a + v) ≤ dim M a + ω θ ∧ θ * dim M a ≤ ω θ
  kills {z : P → ℝ} {a b : Deg H} : z ∈ 𝒵 → In K p a → In K p b → a.1 + z = b.1 → reach M a b 1 = 0

theorem IsKoszul.finite (h : IsKoszul M p K) (a) : elen (M.obj a) ≠ ⊤ := Rk_ne_top (h.space a).fg_top _

theorem isFirm_total {M : Bool → Y.Mod H} (h : ∀ j, IsExactPlainThick (M j) p (K + 1) ω 𝒵) (cp : Cvx p) (m : θ ∈ Set.Ioc 0 1) (i : In K p a) : IsFirm (total M) p θ (10 * ω θ) a := fun e c n σ s r => by
  replace i : In (K + 1) p (a - e) := (i.add (In.of (.of c) ((Cvx.of n).add (cp.smul (sub_nonneg.2 m.2))).congr).neg).congr
  have key j : Exact.off Rk (Over.mul (M j) (a - e) a σ).hom ≤ .ofReal (5 * ω θ) := by
    obtain ⟨k, l, z⟩ := (h j).thin i m c n
    have fin := (h j).finite
    have := k.le ((h j).field i) c s
    rw [sub_add_cancel] at this l
    rw [Exact.off, ← ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨Rk_row_ne_top (fin _) _ _, Rk_row_ne_top (fin _) _ _⟩), ENNReal.toReal_add (Rk_row_ne_top (fin _) _ _) (Rk_row_ne_top (fin _) _ _)]
    exact ENNReal.ofReal_le_ofReal ((loss_eq (fin _) (fin _)).trans_le (by nlinarith [dim_nonneg (M := M j) (a := a - e)]))
  rw [show 10 * ω θ = 2 * (5 * ω θ) by ring, ENNReal.ofReal_mul zero_le_two,
    show (Over.mul (total M) (a - e) a σ).hom = .piMap fun j => (Over.mul (M j) (a - e) a σ).hom from LinearMap.ext fun v => funext (mul_total v)]
  exact (off_pi Rk _).trans ((sum_le_sum fun j _ => key j).trans_eq (by simp))

theorem exists_isExactPlainThick [NeZero d] {E : Y.Cx H} (fine : IsFine 𝒵 ((13 * (K + margin d + (d + 1))) • p) E) (K0 : 0 ≤ K) (am : IsAmple (Y.all.rich H) p)
    (thin : ∀ θ ∈ Set.Ioc 0 1, cost d K * ((1 + cost d 1) * thinAt p θ E + θ * Transport.size p E) ≤ ω θ) :
    ∃ (N : _) (u : rowsOf E ⟶ N), (∀ a, Exact.off Rk (u.app a).hom = 0) ∧ IsExactPlainThick N p K ω 𝒵 ∧ ∀ a, In K p a → dim N a = E.obj.chi a ∧ dim N a ≤ cost d K * Transport.size p E := by
  obtain ⟨N, u, m, lat, o, null⟩ := exists_hull (Transport.Frame.finite_rowsOf E)
  replace m : Transport.Frame.Scales 1 E N := ⟨zero_le_one, m, fun _ => Rk_ne_top Module.Finite.fg_top _⟩
  have far {a} (i : In K p a) : In (13 * (K + margin d + (d + 1))) p a := i.mono am.nef (by linarith [(margin d).cast_nonneg (α := ℝ), d.cast_nonneg (α := ℝ)])
  have size {a} (i : In K p a) : dim N a ≤ cost d K * Transport.size p E := by grw [m.dim_eq, one_mul, Transport.len_le_row, Transport.row_le am.nef i]
  refine ⟨N, u, (add_eq_zero.2 <| null ·), ⟨isKoszul_of (y := am.axes.cen) lat am.axes.mem fun a i => ?_, fun i => o _ (fine.lies.rows (far i)), fun {a v θ} i z cv l => ?_,
    fun z i j e => by rw [m.reach_eq, fine.lies.kills _ z _ (far i) _ (far j) e, mul_zero]⟩, fun a i => ⟨?_, size i⟩⟩
  · refine Rk.eq_zero (LinearMap.exact_iff.1 (Transport.Frame.isExactAt_of_defect (A := Y.all.rich H) (𝔸' := am.axes) (M := N) (a := a) (k := (K + margin d + (d + 1)) • p)
      (i.mono am.nef (le_add_of_nonneg_right (by positivity))) (i.add (b := (d + 1) • p) (.of ((Cvx.of (a := p) am.nef).smul (d + 1).cast_nonneg).congr Cvx.zero.congr)) fun a w => ?_)).le
    rw [smul_smul] at w
    exact (Transport.Frame.gap_eq am.axes m.3 a).1.trans (ENNReal.ofReal_eq_zero.2 (by simpa using (m.gap_le fun p l => (fine.regular.irreg (w p l)).le).2))
  · have := Transport.cost_twist_constant_pos d K; have := Transport.cost_twist_constant_pos d 1; have := z.1
    have key s (k : s ∈ Y.all.sec v) (u : IsUnit s) : dim N a + dim N (a + v) - 2 * reach N a (a + v) s ≤ ω θ := by
      grw [m.loss_eq, one_mul, Transport.isoError_le_lossAt, Transport.cost_lossAt_le_const_mul_loss am.nef i, Transport.loss_le_thin (U := Transport.injective Y H) ⟨_, s, k, u, rfl⟩ (Tests.Filtration.of_mem ..),
        Transport.thin_le_thinAt am.nef cv l z.2, ← thin θ z, ← mul_nonneg z.1.le (Transport.size_nonneg p E), add_zero]
    obtain ⟨x, k, u⟩ := Y.exists_central cv
    refine ⟨fun s k u => by linarith [key s k u, reach_le_right (a := a) (s := s) (m.3 (a + v))], by linarith [key _ k u, reach_le_left (b := a + v) (s := x.1) (m.3 a)], ?_⟩
    grw [size i, ← thin θ z, ← show 0 ≤ thinAt p θ E from Transport.thin_nonneg ..]; linarith
  rw [m.dim_eq, one_mul]; exact (eq_of_abs_sub_nonpos ((Transport.Frame.abs_chi_le E a).trans_eq (fine.regular.irreg (far i)))).symm

def ExactOn (M : Y.Mod H) (x : Fin k → Y.Ring) (A : Finset (Fin k) → Deg H) : Prop :=
  letI D (v : ∀ U, M.obj (A U)) U := ∑ i ∈ U, Koszul.sign i U • Over.mul M _ (A U) (x i) (v (U.erase i)); ∀ v, (∀ U, D v U = 0) → ∃ w, ∀ U, D w U = v U

theorem exactOn_iff {x : Fin k → Subring.center Y.Ring} :
    (differential M (Y.all.cen g <| x ·) g a).ker ≤ (differential M (Y.all.cen g <| x ·) g a).range ↔ ExactOn M (x ·) (a + #· • g) := by
  simp only [ExactOn, ← differential_apply, ← funext_iff]; rfl

end

variable {𝕂 F F' : Type} [OpField 𝕂] [Algebra ℚ 𝕂] [OpField F] [Consts 𝕂 F] [HasPoints 𝕂 F] [OpField F'] [Consts 𝕂 F'] [HasPoints 𝕂 F'] {pull : (P → ℝ) → P' → ℝ} {f : X.Hom X' pull}
  {c : Change X.k X.F 𝕂 F} {c' : Change X'.k X'.F 𝕂 F'} (e : f.Extends c c') (dom : pull H.1 ∈ Deg H')

local notation "𝐘" => Summit.Model.Over.mk (X := X) 𝕂 F c

open GenericFibreTheory.Rational in
set_option maxHeartbeats 800000 in
theorem IsExactPlainThick.exists_push [NeZero d] {M : (Summit.Model.Over.mk (X := X') 𝕂 F' c').Mod H'} {p' o} (h : IsExactPlainThick M p' (1 + K) ω (pull '' 𝒵)) (le : d ≤ d') (pos : ∀ z ∈ 𝒵, 0 ≤ z)
    (am : IsAmple ((𝐘).all.rich H) p) (lp : Cvx (p' - (2 * (d + 1) : ℝ) • f.isPull.deg dom p)) (io : In K p' o) (lim : Tendsto ω (𝓝[>] 0) (𝓝 0))
    {σ : ℝ} (σ1 : σ ≤ 1) (size : ∑ n ∈ range (d + 1), dim M (f.isPull.deg dom (n • p) + o) ≤ σ) : ∃ (E : (𝐘).Cx H) (Z : _) (u : Z ⟶ pushed e dom o M) (v : Z ⟶ rowsOf E),
    (IsFine 𝒵 p E ∧ Transport.size p E ≤ σ ∧ ∀ θ ∈ Set.Ioc 0 1, thinAt p θ E ≤ modulus d ω 1 θ) ∧
      ∀ a, In (1 + 1) p a → Exact.off Rk (u.app a).hom = 0 ∧ Exact.off Rk (v.app a).hom = 0 ∧ E.obj.chi a = dim M (f.isPull.deg dom a + o) := by
  have up {a} (c : Cvx a) : Cvx (f.isPull.deg dom a) := f.isPull.convex c
  have cp : Cvx p := am.nef
  have d1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (NeZero.pos d)
  have inside {a} (i : In (2 * (d + 1)) p a) : In (1 + K) p' (f.isPull.deg dom a + o) :=
    In.add ⟨(lp.add (up i.1)).congr (by rw [map_add, map_smul]; module), (lp.add (up i.2)).congr (by rw [map_sub, map_smul]; module)⟩ io
  have near {a} (i : In (d + 1) p a) := inside (i.mono cp (by linarith))
  have mul {a b : Deg H} {s} (m : s ∈ (𝐘).all.sec ↑(b - a)) : Over.mul (pushed e dom o M) a b s = Over.mul M (f.isPull.deg dom a + o) (f.isPull.deg dom b + o) (e.ring s) :=
    ((e.map dom).res_act _ m).trans (mul_twist M _)
  have rank {a b : Deg H} {s} (m : s ∈ (𝐘).all.sec ↑(b - a)) : reach (pushed e dom o M) a b s = reach M (f.isPull.deg dom a + o) (f.isPull.deg dom b + o) (e.ring s) := by
    rw [reach, ← Over.mul, mul m]; rfl
  have := h.space
  obtain ⟨L⟩ := Transport.IsExact.rounding (A := (𝐘).all.rich H) (M := pushed e dom o M) (h := (d + 1 : ℝ) • p) (fun g k => by
    obtain ⟨y, chart, mem, -⟩ := (𝐘).all.params k.nef
    refine ⟨Transport.axesOf k y, rfl, Transport.noZero_axesOf k chart, fun a i j v => ⟨?_, fun ⟨w, e⟩ => e ▸ koszul_koszul ..⟩⟩
    rw [smul_smul] at i j
    replace i : In (2 * (d + 1)) p a := i
    replace j : In (2 * (d + 1)) p (a + (d + 1) • g) := j
    have low : Cvx ((2 * (d + 1) : ℝ) • p - g) := (((i.1.add j.2).smul (x := (d + 1)⁻¹) (by positivity)).add
      (cp.smul (x := 2 * (d - 1)) (by linarith))).congr (by match_scalars <;> field_simp <;> ring)
    have := exactOn_iff.1 (saturated_range _ (h.exact (z := fun i => ⟨_, e.central (y i)⟩) le (up k.nef) ((lp.add (up low)).congr (by rw [map_sub, map_smul]; module))
      ⟨(e.mem_sec <| mem ·), fun D c s m => e.exists_sum chart c (by rwa [succ_nsmul, ← add_assoc])⟩ (inside i)))
    simp only [add_right_comm _ o, ← map_nsmul, ← map_add] at this
    refine fun z => exactOn_iff (x := y).2 ?_ z
    have eq (v : ∀ U : Finset (Fin (d + 1)), (pushed e dom o M).obj (a + #U • g)) (U : Finset (Fin (d + 1))) :
        ∑ i ∈ U, Koszul.sign i U • Over.mul (pushed e dom o M) _ (a + #U • g) (y i) (v (U.erase i)) =
          ∑ i ∈ U, Koszul.sign i U • Over.mul M (f.isPull.deg dom (a + #(U.erase i) • g) + o) (f.isPull.deg dom (a + #U • g) + o) (e.ring (y i)) (v (U.erase i)) :=
      sum_congr rfl fun i m => by rw [mul (mem_erase (g := g) (mem i) m)]; rfl
    exact fun v z => (this v fun U => (eq v U).symm.trans (z U)).imp fun w h U => (eq w U).trans (h U)) (am.smul (by positivity)) fun _ _ => h.finite _
  have thin {θ} (m : θ ∈ Set.Ioc 0 1) : ∀ n ∈ range (d + 1), Kernels (pushed e dom o M) (n • p) (θ • p) |ω θ| := fun n l s k u => by
    rw [rank (mem_step k _), map_add, add_right_comm]
    exact (h.thin (near (Transport.Frame.dom_row (v := p) am.nef l le_rfl (.of_nef cp (Cvx.zero.nef))).1) m (up (cp.smul m.1.le))
      (((lp.add ((up cp).smul (x := 2 * d + 1) (by positivity))).smul m.1.le).congr (by rw [map_smul]; module))).1.mono (le_abs_self _) _ (e.mem_sec k) (u.map _)
  have one : Transport.size p L.cx ≤ σ := size.trans_eq' <| sum_congr rfl fun n l =>
    have i := (Transport.Frame.dom_row (v := p) am.nef l le_rfl (.of_nef cp (Cvx.zero.nef))).1
    ((tsum_eq_single 0 fun _ => L.len_eq_zero i).trans (L.len_eq i)).symm
  have sub ⦃a⦄ (i : Transport.Dom ((𝐘).all.rich H) p a) : In (d + 1) p a := In.mono (K := 1) (by rwa [In, one_smul]) cp (by linarith)
  refine ⟨L.cx, _, L.π, Transport.Frame.liftToModuleHom (N := Language.Thick.coh 0 L.cx) ((Rate.Roof.toRows _ _ 0).app L.K), ⟨⟨L.regular sub, L.isThick am le_rfl fun ε z => ?_,
    (L.mono sub).isOver (fun a i => ?_) fun z m a i b j k => ?_⟩, one, fun θ m => ?_⟩, fun a i => ?_⟩
  · filter_upwards [lim.abs.eventually_le_const (abs_zero.trans_lt z), Ioc_mem_nhdsGT one_pos] with θ l m n k using (thin m n k).mono l
  · exact (h.field (near (sub i))).imp fun _ => .imp fun ι => .imp_right fun k c v => by rw [mul (const_mem_sub c a), e.ring_const]; exact k c v
  · rw [rank ((𝐘).all.one (by rw [Submodule.coe_sub, ← k, add_sub_cancel_left]; exact pos z m)), map_one]
    exact h.kills ⟨z, m, rfl⟩ (near (sub i)) (near (sub j)) ((add_right_comm ..).trans (congrArg (· + o.1) ((f.isPull.linear.map_add a z).symm.trans (congrArg pull k))))
  · have := Transport.Frame.slope_pos d; have := m.1
    grw [L.thinAt_le am le_rfl m.1.le m.2 (abs_nonneg _) (thin m), one, σ1]; rfl
  replace i : In (d + 1) p a := i.mono cp (by linarith)
  have := L.iso a i; have := Rate.Roof.isIso_toRows (L.saturated a i) 0
  exact ⟨Exact.off_null (L.π.app a), Exact.off_null (i := (congrArg IsIso ((toQuot _).map_comp ((Transport.Frame.toPoints _).app _)
    ((Transport.Frame.points _).map (((Rate.Roof.toRows ((𝐘).all.axes H) _ 0).app L.K).app a)))).mpr inferInstance), L.chi_eq i⟩

end FormsAsCovers.Summit.Robustness.Link
