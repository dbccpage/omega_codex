import Gln.GaussianModel.RationalPoints.Construction.Peeling.Grid
import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.AmbientSheaf

noncomputable section
namespace GaussianFoundations.Points.Construction.Peel
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} {α : Type} [Lattice α] [OrderBot α] [RankLattice α]
  [c.Spectral] [c.spectrum.Growth] {𝔣 : Fibres ι c α} {s : Finset (Axis c)} {V : Vars c} {S : Set Site} {T X Y Y' : α} {F G : Axis c}
  {x : Axis c → c.spectrum.N} {D : Axis c → Z → ℝ} {Q : L.Sub Unit} {b : Pole c} {a w δ μ t h h' K : ℝ}
open Peel.Fibres Rules
variable {v : Axis c → c.spectrum.N} {φ : c.spectrum.N} {A : L.Sub ι}

variable (L ι) in
@[simps] def Deg.bundles : Deg (L.Sub ι) where
  C X := Bdl X
  d X := -ht X
  bot := Class.bot _
  d_bot := by simp
  sup := Class.sup _
  inf := Class.inf _
  super x y := by simpa using (GaussianFoundations.hn 0).supermodular x y
  bdd := ⟨0, fun _ x => neg_nonpos.2 (Degrees.ht_nonneg x)⟩
  closed t := by simpa only [le_neg (a := t)] using Degrees.closed (L := L) (ι := ι) (-t)

theorem exists_hp (h : V.SubsheafClass A) (l : V.Fin v A → V.deg v A < t) : ∃ K, hp (2 * (K + V.ν (V.lift v))) (V.ev (V.lift v) A) (K + V.ν (V.lift v)) ≤ t + K * rk A := by
  obtain ⟨K, z, k⟩ := (Deg.bundles L ι).exists_bound (Y := V.ev (V.lift v) A) (t := t - V.ν (V.lift v) * rk A) fun b => by
    have := l ⟨h, V.moving_of_subsheaf h, b⟩; rw [Vars.deg] at this; rw [Deg.bundles_d]; linarith
  refine ⟨K - V.ν (V.lift v), hp_le fun X x => ?_⟩
  have := k X x
  rw [dist_eq_two_mul_excess, PartialRankEmbedding.rk_eq _ (V.moving_of_subsheaf h), Deg.bundles_d] at this
  rw [sub_add_cancel, abs_of_nonneg (by positivity)]; linarith

theorem exists_h0_le (h : V.SubsheafClass A) (l : V.Fin v A → V.deg v A < t) : ∃ K : ℕ, ∃ u ≤ (K : ℝ), V.h0 v ⊥ A u ≤ t + u * rk A :=
  let ⟨K, k⟩ := exists_hp h l; ⟨_, K, Nat.le_ceil K, by simpa [Vars.h0] using (h0_le_hp ..).trans k⟩

theorem deg_le_h0 {B : L.Sub ι} (k : V.Fin v B) (h : V.SubsheafClass A) (l : B ≤ A) (t : ℝ) : V.deg v B + t * rk B ≤ V.h0 v ⊥ A t := by
  have := le_h0_bot k.2.2 ((V.ev (V.lift v)).mono k.2.1 (V.moving_of_subsheaf h) l) (t + V.ν (V.lift v))
  rw [PartialRankEmbedding.rk_eq _ k.2.1] at this; rw [Vars.deg, Vars.h0, (V.ev _).map_bot]; linarith

theorem exists_near (h : V.SubsheafClass A) (le : A ≤ V.amb.pow ι) (l : V.Fin v A → V.deg v A < t) : ∃ K : ℕ, ∀ {W p T}, Spectator.Flat p → V.IsUnion p.vars W p.sitesᶜ →
    (∀ F ∈ p.vars.axes, v F = φ) → On p.sitesᶜ A → W.IsFiniteDegreeSubquotient v (p.times (V.amb.pow ι) ⊥) T → T ≤ V.amb.pow ι ⊓ p.hi.pow ι →
      W.deg v T ≤ W.deg v (p.times (V.amb.pow ι) ⊥) + p.ε * t + K * dist T (p.times (V.amb.pow ι) A) := by
  obtain ⟨K, H⟩ := exists_hp h l
  refine ⟨⌈|2 * (K + V.ν (V.lift v))| + |K|⌉₊, fun {W p T} f u e o q hi => ?_⟩
  obtain ⟨D, B, B', ν, k⟩ := f.exists_view u e
  rw [← show V.ν D = V.ν (V.lift v) from Finset.sum_congr rfl fun F m => by rw [k.eq F m]] at H ⊢
  rw [← Vars.ev_congr k.eq] at H
  have a := Class.pow (κ := ι) _ V.subsheaf_ambient
  have oa := Class.pow (κ := ι) _ (On.mono V.on_sites_ambient u.sub)
  have m := W.moving_of_subsheaf (W.sh_of_fin q.right)
  have Q := k.lifts.isFiniteDegreeSubquotient_eval q
  have r := (W.ev D).rk_eq (W.moving_of_subsheaf (W.sh_of_fin q.left))
  have up := (W.ev D).mono m (W.moving_of_subsheaf (p.sh_times u a a oa oa le_rfl le_rfl).1) (hi.trans p.times_self.ge)
  have ex := (W.ev D).exc_apply_apply m (W.moving_of_subsheaf (p.sh_times u a h oa o le le_rfl).1)
  grw [← Nat.le_ceil, k.lifts.deg_eq q.right q.le_ambient_pow, k.lifts.deg_eq q.left (q.le.trans q.le_ambient_pow), k.ν_eq]
  simp only [k.ev_times a a oa oa, k.ev_times a h oa o, k.ev_times a (Class.bot _) oa (Class.bot _), (V.ev D).map_bot, bot_inf_eq, bot_sup_eq] at Q r up ex ⊢
  have O := k.left.fits.on_ev (V.moving_of_subsheaf h) u.sub o
  have b : B.pow ι ≤ B'.pow ι := by grw [k.subq.le]
  have bB := Class.pow (κ := ι) _ k.subq.left
  have P := (le_h0 ⟨bB, Class.sup _ Q.right bB, le_sup_right⟩ (Class.sup _ Q.right bB) le_sup_right le_rfl _).trans <|
    SmoothingHypothesisPrice.pow c.prices k.subq (On.indep_compl k.on_lo O) (On.indep_compl k.on_hi O) le_sup_right (sup_le (by order) b) (2 * (K + V.ν D)) ν (K + V.ν D)
  have z := p.pos
  rw [k.slopes.h0_eq k.subq (neg_add_cancel ν).le, k.rk_eq] at P
  grw [H, excess_sup_le₂, excess_eq_zero₂.2 le_sup_left, (excess_mono₃ le_rfl (show _ ≤ B.pow ι ⊔ V.ev D A by order)).trans ex.le, excess_le_dist₂] at P
  have i := (Deg.bundles L ι).super Q.right bB
  have j := rk_sup_add_inf (W.ev D T) (B.pow ι)
  rw [show W.ev D T ⊓ B.pow ι = V.ev D (V.amb.pow ι) ⊓ B.pow ι by have := Q.le; order] at i j
  rw [r, PartialRankEmbedding.rk_eq _ m] at j
  have R := (neg_le_abs _).trans ((abs_mul K _).trans_le (mul_le_mul_of_nonneg_left (abs_rk_sub_le T (p.times (V.amb.pow ι) A)) (abs_nonneg K)))
  simp only [Deg.bundles_d, p.rk_times oa o le, p.rk_times oa (Class.bot _) bot_le, rk_bot] at i j R ⊢
  linear_combination P + i + R - (ν + K + V.ν D) * j

theorem _root_.GaussianFoundations.Points.Construction.Vars.congr (e : ∀ F ∈ V.axes, x F = v F) :
    V.Fin x = V.Fin v ∧ V.deg (ι := ι) x = V.deg v ∧ V.h0 (ι := ι) x = V.h0 v := by unfold Vars.Fin Vars.deg Vars.h0; simp only [Vars.lift_congr e, and_self]

def twist (s : Finset (Axis c)) (v : Axis c → c.spectrum.N) (φ : c.spectrum.N) (F : Axis c) : c.spectrum.N := if F ∈ s then v F else φ

theorem twist_new (n : V.New F w) (e : s ⊆ V.axes) : ∀ G ∈ n.vars.axes, Function.update (twist s v φ) F φ G = twist s v φ G := by
  have := mt (@e F) n.notMem; grind [twist]

namespace Fibres

theorem exists_frequently {P : ℕ → 𝔣.Pt → Prop} (h : ∃ᶠ p in 𝔣.l, ∃ K, P K p) : ∃ K, ∃ᶠ p in 𝔣.l, P K p := by
  contrapose! h; exact eventually_countable_forall.2 h

theorem frequently_lt [𝔣.Gridded] (h : 𝔣.Fin V v X → 𝔣.deg V v X < t) (k : 𝔣.IsAmbientSubsheaf V X) : ∃ᶠ p in 𝔣.l, V.Fin v (𝔣.fib X p) → V.deg v (𝔣.fib X p) < t := by
  by_contra! n
  have f : 𝔣.Fin V v X := (n.and k).mono fun _ h => ⟨h.1.1, h.2.2⟩
  exact 𝔣.general (by filter_upwards [n, deg_general f] with _ n e using (h f).not_ge (e ▸ n.2))

theorem fin_sup (h : 𝔣.Fin V v X) (k : 𝔣.Fin V v Y) : 𝔣.Fin V v (X ⊔ Y) := ((𝔣.is X).sup (𝔣.is Y)).all (by filter_upwards [h, k] with _ using (V.single ι v).sup)

variable (𝔣) [𝔣.Gridded]

abbrev probe (V : Vars c) (v : Axis c → c.spectrum.N) : Deg α :=
  { C := 𝔣.Fin V v, d := 𝔣.deg V v, bot := fin_bot, d_bot := deg_bot, sup := fin_sup, inf := fin_inf
    super {X Y} h k := 𝔣.general <| by
      filter_upwards [h, k, deg_general h, deg_general k, deg_general (fin_sup h k), deg_general (fin_inf h k), 𝔣.fib_sup X Y, 𝔣.fib_inf X Y] with _ h k a b e f i j
      rw [← a, ← b, ← e, ← f, i, j]; exact Vars.deg_super h.1 k.1
    bdd := ⟨0, fun _ h => 𝔣.general (by filter_upwards [h, deg_general h] with _ h e using e ▸ Vars.deg_nonpos h.1 h.2)⟩
    closed t := by
      convert isClosed_all (𝔣 := 𝔣) ((V.single ι v).closed t) using 3 with X
      refine (and_congr_right fun h => ?_).trans eventually_and.symm
      exact (eventually_const (f := 𝔣.l)).symm.trans (eventually_congr ((deg_general h).mono fun _ e => e ▸ .rfl)) }

theorem probe_d_eq_deg : (𝔣.probe V v).d X = 𝔣.deg V v X := rfl

theorem testMap_congr (e : ∀ F ∈ V.axes, x F = v F) : 𝔣.probe V x = 𝔣.probe V v := by
  obtain ⟨a, b, -⟩ := Vars.congr (ι := ι) e
  simp only [probe, Deg.mk.injEq]; unfold Fibres.Fin Fibres.deg; simp only [a, b, and_self]

end Fibres

private theorem new {V W : Vars c} {p : Spectator c} (l : s ⊆ V.axes) (u : V.IsUnion p.vars W p.sitesᶜ) : ∀ F ∈ p.vars.axes, twist s v φ F = φ :=
    fun _ m => ite_eq_right (mt (@l _) (u.notMem m))

variable (𝔣 s v φ) in
def Direction.probe [𝔣.Gridded] : Direction 𝔣 s :=
  { D V := 𝔣.probe V (twist s v φ)
    sh := sh_of_fin
    const {V _} h l := all_const (P := fun A => V.Fin (twist s v φ) A ∧ A ≤ V.amb.pow ι) ⟨h _, l⟩
    bounded V := ((Vars.exists_riemannRoch_ambient (V := V) (ι := ι)).choose_spec.right (twist s v φ)).imp fun K p => ⟨finite_const_ambient_pow, p.nonneg, fun {X} h => 𝔣.general <| by
      filter_upwards [h, deg_general h, (𝔣.is_const (V.amb.pow ι)).of_all (P := (V.deg _ · = _)) (deg_general (x := twist s v φ) finite_const_ambient_pow),
        (𝔣.is X).dist (𝔣.is_const (V.amb.pow ι))] with _ h a b e
      rw [← a, ← b, e]; exact p.le h⟩
    copy {V W g e X} k fix h := by
      obtain ⟨e₁, e₂, -⟩ := Vars.congr (ι := ι) (V := V) (x := twist s v φ ∘ e) (v := twist s v φ) fun F m => by have := fix F m; grind [twist]
      have A := k.agree (ι := ι) (twist s v φ)
      have C : 𝔣.Fin W (twist s v φ) (𝔣.copy g X) := ((𝔣.is X).copy g).all <| h.mono fun _ h =>
        ⟨(A.fin ⟨V.sh_of_fin h.1, h.2⟩).2 (e₁ ▸ h.1), by simpa [k.amb] using (perm g).mono h.2⟩
      refine ⟨C, 𝔣.common_eq ?_⟩
      filter_upwards [h, deg_general h, ((𝔣.is X).copy g).1] with _ h a b
      rw [b, A.deg ⟨V.sh_of_fin h.1, h.2⟩ (e₁ ▸ h.1), e₂]; exact a
    times {V W p A X} l f u o o' a h le := by
      have H : ∀ᶠ z in 𝔣.l, W.IsFiniteDegreeSubquotient (twist s v φ) (p.times A ⊥) (p.times A (𝔣.fib X z)) ∧ W.deg (twist s v φ) (p.times A (𝔣.fib X z)) -
          W.deg (twist s v φ) (p.times A ⊥) = p.ε * (V.deg (twist s v φ) (𝔣.fib X z) - V.deg (twist s v φ) (⊥ : L.Sub ι)) := by
        filter_upwards [h, (𝔣.is_const A).of_all (show 𝔣.Fin V (twist s v φ) _ from a), le_const.1 le, o'] with _ h a le o'
        exact (f.alike u (new l u) ⟨Class.bot _, h.1, bot_le, h.2⟩ ⟨h.1, a.1, le, a.2⟩ (Class.bot _) o' o).imp_right And.left
      have C : 𝔣.Fin W (twist s v φ) (𝔣.times p A X) := ((𝔣.is X).times p A).all (H.mono fun _ h => ⟨h.1.right, h.1.le_ambient_pow⟩)
      have C' : 𝔣.Fin W (twist s v φ) (𝔣.times p A ⊥) := (𝔣.is_bot.times p A).all (H.mono fun _ h => ⟨h.1.left, h.1.le.trans h.1.le_ambient_pow⟩)
      refine ⟨C, 𝔣.common_eq ?_⟩
      filter_upwards [H, deg_general h, deg_general C', ((𝔣.is X).times p A).1, (𝔣.is_bot.times p A).1] with _ H a b e e'
      rw [← a, ← b, e, e']; simpa [sub_eq_iff_eq_add'] using H.2
    near {V X t} l h lt := by
      obtain ⟨K, H⟩ := exists_frequently (((frequently_lt lt h).and_eventually h).mono fun _ h => exists_near (φ := φ) h.2.1 h.2.2 h.1)
      refine ⟨K, fun {W p T} f u o m lo hi => ?_⟩
      have q := (f.alike (ι := ι) (v := twist s v φ) u (new l u) ⟨Class.bot _, Class.bot _, le_rfl, bot_le⟩ ⟨Class.bot _, Class.pow _ Vars.finite_ambient, bot_le, le_rfl⟩ (Class.bot _) (Class.bot _)
        (Class.pow _ (On.mono V.on_sites_ambient u.sub))).1
      have C : 𝔣.Fin W (twist s v φ) (𝔣.times p (V.amb.pow ι) ⊥) := (𝔣.is_bot.times p _).all (.of_forall fun _ => ⟨q.right, q.le_ambient_pow⟩)
      refine frequently_const.1 (H.mp ?_)
      filter_upwards [o, m, le_const.1 hi, (𝔣.is_bot.times p _).of_le (𝔣.is T) lo, deg_general m, deg_general C, (𝔣.is_bot.times p (V.amb.pow ι)).1,
        (𝔣.is T).dist ((𝔣.is X).times p (V.amb.pow ι))] with _ o m hi lo a b e d H
      rw [← a, ← b, e, d]; exact H f u (new l u) o ⟨q.left, m.1, lo, m.2⟩ hi
    tr {V D y X} f g h := by
      have A := f.agree (ι := ι) g (twist s v φ)
      have C : 𝔣.Fin f.wide (twist s v φ) (𝔣.tr V y D X) ↔ 𝔣.Fin V (twist s v φ) X := eventually_congr <| by
        filter_upwards [h, (is_tr h y D).1, le_const.1 (tr_le_const (y := y) (x := D) h)] with _ h e l
        exact and_congr (e ▸ A.fin h) (iff_of_true (by grw [l, f.translate_ambient_le_wide g]) h.2)
      refine ⟨C, fun k => 𝔣.common_eq ?_⟩
      filter_upwards [h, k, (is_tr h y D).1, deg_general k] with _ h k e a using e ▸ (A.deg h k.1).trans a
    inf_const {V A X} k h := 𝔣.general <| by
      obtain ⟨q, l⟩ := k (twist s v φ)
      filter_upwards [h, deg_general h, deg_general (fin_inf h (all_const ⟨q.left, q.le⟩)), ((𝔣.is X).inf (𝔣.is_const A)).1] with _ h a b e
      rw [← a, ← b, e]
      linarith [Vars.deg_super h.1 q.left, Vars.le_h0 q (Class.sup _ h.1 q.left) le_sup_right (sup_le h.2 q.le) 0]
    axis {V F w X t} n l h o lt := by
      obtain ⟨K, H⟩ := exists_frequently (((frequently_lt lt (sh_sec n h o)).and_eventually (sh_sec n h o)).mono fun _ h => exists_h0_le h.2.1 h.1)
      refine ⟨K, fun {G T} m o' k le => frequently_const.1 (H.mp ?_)⟩
      filter_upwards [h, o, o', k, (𝔣.is T).of_le (is_sec h o' w) le, deg_general k, (is_sec h o w).1, (is_sec h o' w).rk, 𝔣.fib_rk T] with z h o o' k le a e r r' ⟨u, lu, H⟩
      have E := n.h0_axis h.1 o h.2.1 m o' h.2.2 (twist s v φ) φ u
      rw [(Vars.congr (twist_new n l)).2.2, (Vars.congr (twist_new m l)).2.2] at E
      have i := G.width_pos; have j := F.width_pos
      rw [e] at H; rw [← a, r, ← r']
      linear_combination G.width * deg_le_h0 k.1 (m.sh_sections h.1 o' h.2.1) le u + E + F.width * H +
        G.width * mul_le_mul_of_nonneg_right lu (sub_nonneg.2 (rk_mono le)) + u * (F.rk_Γ_T ⟨V.alg_of_moving h.1, o⟩ n.lt.le - G.rk_Γ_T ⟨V.alg_of_moving h.1, o'⟩ m.lt.le)
    pole {V F w X S b} n m z h l oS oB o oF k := by
      have I := is_sec (moving_inf_pole h l oB) (on_inf o (all_const (Class.pow _ oF))) (w + b.order)
      replace I := I.congr (((𝔣.is X).inf (𝔣.is_const (b.B.pow ι))).1.mono fun _ => congrArg (F.Γ · ⊓ _))
      have H := (h.and <| oS.and <| o.and ((is_sec h o _).of_all (show 𝔣.Fin m.vars (twist s v φ) _ from k))).mono fun _ ⟨h, oS, o, k⟩ =>
        n.deg_pole h.1 o h.2.1 m z h.2.2 ⟨b.alg, On.mono oB (Set.compl_subset_compl.2 l)⟩ oF (On.indep_compl oS oB) (b.rk_eq ▸ b.h0_eq) k.1
      have C : 𝔣.Fin n.vars (twist s v φ) (𝔣.sec F w X) := (is_sec h o w).all ((H.and h).mono fun _ h => ⟨h.1.1, n.Γ_le_ambient_pow h.2.2.2⟩)
      have C' := I.all (P := fun A => m.vars.Fin (twist s v φ) A ∧ A ≤ m.vars.amb.pow ι) ((H.and h).mono fun _ h => ⟨h.1.2.1, m.Γ_le_ambient_pow (inf_le_left.trans h.2.2.2)⟩)
      refine ⟨C', 𝔣.general ?_⟩
      filter_upwards [H, deg_general C, deg_general C', I.1, (is_sec h o w).1] with _ H a a' e e'
      rw [← a, ← a', e, e', H.2.2, b.rk_eq]; ring }

end GaussianFoundations.Points.Construction.Peel
