import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Constants.UncountableExchange
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.Main

noncomputable section

namespace FormsAsCovers.Summit.Near

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over Matrix Set
open Prime.Lift (Swaps)
open scoped Cardinal

theorem exists_swaps (K : Type) [OpField K] (κ : Cardinal.{0}) : ∃ (L : Type) (_ : OpField L) (_ : K →ₒ L), Swaps κ (.id L) := by
  classical
  let U : Ultrafilter (Finset κ.out × ℕ) := .of atTop
  have le : U.toFilter ≤ atTop := Ultrafilter.of_le _
  have : GaussianFoundations.Unbounded (U : Filter (Finset κ.out × ℕ)) := ⟨Prod.snd, tendsto_atTop.2 fun n => le ((eventually_ge_atTop (∅, n)).mono fun _ l => l.2)⟩
  refine ⟨Power K U, inferInstance, Power.diag U, fun g R S N x card r s l fix => ?_⟩
  obtain ⟨j⟩ : Nonempty (N ↪ κ.out) := (Cardinal.le_def ..).1 (by simpa)
  obtain ⟨T, t, sub, room⟩ := Prime.Lift.exists_room s
  have each (n) : ∃ a, Lies T a ∧ Rep a (x n) := by
    obtain ⟨a, e⟩ := exists_rep (x n)
    obtain ⟨p, q, o⟩ := Prime.exists_within (⟨a, e.1⟩ : Variety.Fam _ K) s sub room
    exact ⟨_, o.of fun _ e => congrArg Subtype.val e, (l n).fixed q ▸ e.smul p⟩
  choose a o rep using each
  have few := r.union (t.union (t.image g))
  obtain ⟨V, v, sub, room⟩ := Prime.Lift.exists_room few
  have each (i : Finset κ.out × ℕ) : ∃ u : K, IsUnit u ∧ Lies (V ∩ Rᶜ) u ∧ ∀ n, j n ∈ i.1 → u * a n i = g • a n i * u := by
    obtain ⟨y, all⟩ := Set.countable_iff_exists_subset_range.1 ((i.1.countable_toSet.preimage j.injective).image (a · i))
    obtain ⟨u, unit, off, e⟩ := OpField.swaps g R y r fix
    obtain ⟨p, q, l⟩ := Prime.exists_within u few sub room
    refine ⟨p • u, unit.map (MulSemiringAction.toRingHom 𝔖 K p), l.inter ((off.image p).mono fun _ ⟨_, n, e⟩ m => n (p.injective ((q _ (.inl m)).trans e.symm) ▸ m)), fun n m => ?_⟩
    obtain ⟨k, (eq : _ = a n i)⟩ := all ⟨n, m, rfl⟩
    simpa only [smul_mul', eq, ((o n).apply i).fixed fun s m => q s (.inr (.inl m)), (((o n).apply i).image g).fixed fun s m => q s (.inr (.inr m))] using congrArg (p • ·) (e k)
  choose u unit off e using each
  have fixed (p : 𝔖) (q : ∀ s ∈ V ∩ Rᶜ, p s = s) : p • u = u := funext fun i => (off i).fixed q
  obtain ⟨w, h⟩ : ∃ w : Power K U, Rep u w := ⟨_, ⟨_, subset_univ _, v.mono inter_subset_left, fixed⟩, rfl⟩
  refine ⟨w, isUnit_iff_rank.2 (tendsto_nhds_unique h.tendsto (by simp [isUnit_iff_rank.1 (unit _)])), ⟨_, inter_subset_right (s := V), v.mono inter_subset_left, fun p q =>
    ((h.smul p).eq_iff h).2 (by simp [(off _).fixed q])⟩, fun n => ((h.mul (rep n)).eq_iff (((rep n).smul g).mul h)).2 (tendsto_const_nhds.congr' ?_)⟩
  exact le ((eventually_ge_atTop ({j n}, 0)).mono fun i l => (sub_eq_zero.2 (e i n (l.1 (Finset.mem_singleton_self _)))).symm)

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex}

theorem EvenSiteBaseChange.exists_conversion (𝕋 : EvenSiteBaseChange Y) (big : X.IsBig H) {L : Type} [OpField L] (T : Y.C →+* L) (f : L →ₒ 𝕋.base.C) (e : f.toRingHom.comp T = 𝕋.T) :
    ∃ c : Conversion H T, c.Y' = 𝕋.base.flat := by
  have same {α β : Type} (B : Matrix α β Y.C) : (B.map T).map f.toRingHom = B.map 𝕋.T := e ▸ rfl
  let κ : 𝕋.base.C →+* 𝕋.base.flat.C := (MulSemiringAction.toRingHom 𝔖 _ regroup).comp (mk₃.comp (Pi.constRingHom ..))
  refine ⟨{
    Y' := 𝕋.base.flat
    change := (((Change.ultra Y.K Y.F late).trans (.ultra _ _ late)).trans 𝕋.change).trans (.ultra _ _ late)
    change_eq s := congrArg (UltraPower.diag late) (𝕋.embed s)
    κ := κ.comp f.toRingHom
    odd o := lies_regroup ((((UltraPower.diag late).comp (twice _)).comp f).lies_iff.2 o)
    R A := 𝕋.matrices A big
    unit A _ _ _ _ l := by rw [RingHom.comp_assoc, e]; exact congrArg (Matrix.map · _) (𝕋.action_unit A big l)
    one A _ _ l := by rw [RingHom.comp_assoc, e]; exact congrArg (Matrix.map · _) (𝕋.action_one A big l)
    const A a c := by
      rw [matrices, Matrices.map_act, Matrices.map_act, action_const, 𝕋.action_one A big le_rfl]
      exact Matrix.ext fun _ _ => (smul_mul' ..).trans (congrArg (· * _) (regroup_smul _).1)
    regular A := 𝕋.isRegular A big
    map A B t u o h a b s m := (Matrix.map_mul (f := MulSemiringAction.toRingHom 𝔖 _ regroup)).symm.trans ((congrArg (Matrix.map · _)
      (action_map A big B (u := fun a => (u a).map f.toRingHom) (fun a i j => f.lies_iff.2 (o a i j))
        (fun m => by simpa only [Matrix.map_mul, same] using! congrArg (Matrix.map · f.toRingHom) (h m)) m)).trans Matrix.map_mul)
    piece A m W o h := (𝕋.isPiece A big (W := fun a => (W a).map f.toRingHom) (by rw [mat, ← e]; exact h.map f.toRingHom)
      fun a i j => f.lies_iff.2 (o a i j)).map (MulSemiringAction.toRingHom 𝔖 _ regroup)
    kernels A _ _ _ _ reg := 𝕋.kernels A big reg }, rfl⟩

theorem exists_roomy [NeZero d] (big : X.IsBig H) {κ : Cardinal.{0}} (large : ℵ₀ ≤ κ) (n₀) (E : Y.Sheaf H) : ∃ D : Second.Double n₀ E, Swaps κ (.id D.Y'.C) := by
  obtain ⟨M, f, ext, t⟩ := Products.exists_tidy E
  have tidy : Second.Tidy M := ⟨t.steady, t.thick, E.regular.of_iso f t.iso⟩
  obtain ⟨⟨A⟩, first, -⟩ := And.intro tidy.shown (Products.Extends.exists_copy (n₀ := n₀) ext t.iso)
  obtain ⟨L, _, j, h⟩ := exists_swaps Y.C κ
  let alg := algebraAlong ℚ (j.comp (twice Y.K))
  obtain ⟨G, _, _, _, c, rfl⟩ := exists_change Y.Fn j
  obtain ⟨C, e⟩ := EvenSiteBaseChange.exists_conversion (Y := Y) ⟨⟨L, G, Y.full.change.trans c⟩, c.trans ((Change.ultra _ _ late).trans (.ultra _ _ late)), fun _ => rfl,
    (twice L).toRingHom.comp c.j.toRingHom, fun a => (congrArg (twice L) (map_ev c.j a)).trans (map_ev ..), fun o => (twice L).lies_iff.2 (c.j.lies_iff.2 o)⟩ big c.j.toRingHom (twice L) rfl
  refine ⟨Second.double C A tidy c.j.lies_iff.2 t first, ?_⟩
  change Swaps κ (.id C.Y'.C)
  rw [e]; exact ((((h.ultra _ large).ultra _ large).ultra _ large).ultra _ large).ultra _ large

end FormsAsCovers.Summit.Near
