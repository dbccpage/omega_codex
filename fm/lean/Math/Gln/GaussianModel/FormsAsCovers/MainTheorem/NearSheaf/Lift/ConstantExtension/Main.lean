import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.ConstantExtension.RegularSubmodule

noncomputable section
namespace FormsAsCovers.Summit.Near
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over Matrix Set

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a u v : Deg H} {θ : ℝ}

theorem isPiece_iff {n : Deg H → ℕ} (R : Matrices Y.all Y.C n) : IsPiece R (fun a => Mx.img (R.act a a 1)) ↔ Over.IsRegular R.module := by
  have one a : ∀ v ∈ Mx.img (R.act a a 1), R.act a a 1 *ᵥ v = v := by rintro _ ⟨v, rfl⟩; simp [R.mul_one (Y.all.one_mem_sub a)]
  have mem (a b : Deg H) s (m : s ∈ Y.all.sec ↑(b - a)) v (_ : v ∈ Mx.img (R.act a a 1)) : R.act a b s *ᵥ v ∈ Mx.img (R.act b b 1) :=
    ⟨R.act a b s *ᵥ v, by simp [R.one_mul m]⟩
  exact .trans ⟨(·.exact), fun h => ⟨⟨fun _ => one _ _, fun _ _ m => mem _ _ _ m _⟩, h⟩⟩ (exactOn_iff one mem)

theorem Shown.isRegular (A : Shown M) (h : Over.IsRegular M) : Over.IsRegular A.R.module := fun _ => good_of_fault fun g c =>
  have e a : (RamanujanBound.elen (A.R.module.obj a)).toReal = (RamanujanBound.elen (M.obj a)).toReal :=
    reach_one.symm.trans ((A.R.of_module.reach (Y.all.one_mem_sub a)).trans (A.rk_one a))
  .trans (by simp only [fault, ← e, A.of.rank, A.R.of_module.rank]) ((isExactAt_of_good (𝔸 := Y.all.axes H) H.2 h c).fault A.finite)

theorem kernels_thin (f : ∀ a, RamanujanBound.elen (M.obj a) ≠ ⊤) (c : IsConvex v.1) : Kernels M a v (thin M a v) ∧ dim M (a + v) ≤ dim M a + thin M a v := by
  have key s m u := (loss_eq (f a) (f (a + v))).ge.trans (loss_le_thin (s := s) (f _) (f _) m u)
  have l s := reach_le_left (b := a + v) (s := s) (f a); have r s := reach_le_right (a := a) (s := s) (f (a + v))
  obtain ⟨z, m, u⟩ := Y.exists_central c
  exact ⟨fun s m u => by linarith [key s m u, r s], by linarith [key z m u, l z]⟩

namespace EvenSiteBaseChange
variable (𝕋 : EvenSiteBaseChange Y) (A : Shown M) (big : X.IsBig H)

def matrices : Matrices 𝕋.base.flat.all 𝕋.base.flat.C A.n := (𝕋.action A big).map (MulSemiringAction.toRingHom 𝔖 _ regroup).toNonUnitalRingHom

theorem reach_matrices {b s} (m : s ∈ 𝕋.base.flat.all.sec ↑(b - a)) : reach (𝕋.matrices A big).module a b s = Mx.rk ((𝕋.action A big).act a b s) :=
  ((𝕋.matrices A big).of_module.reach m).trans (Mx.rk_copy regroup)

theorem dim_matrices (a) : dim (𝕋.matrices A big).module a = dim M a :=
  reach_one.symm.trans ((𝕋.reach_matrices A big (Tests.Filtration.one_mem_sub ..)).trans ((congrArg _ (𝕋.action_one A big le_rfl)).trans (𝕋.rk_proj A a)))

variable [NeZero d] (reg : Over.IsRegular M)
include reg

theorem isRegular : Over.IsRegular (𝕋.matrices A big).module := (isPiece_iff _).1 <| by
  simpa only [matrices, Matrices.map_act, 𝕋.action_one A big le_rfl] using! (𝕋.isPiece A big (((isPiece_iff _).2 (A.isRegular reg)).map 𝕋.T)
    fun a => 𝕋.odd_one A (Y.all.one_mem_sub a)).map (MulSemiringAction.toRingHom 𝔖 _ regroup)

theorem kernels {B} (steady : IsSteady M a) (c : IsConvex a.1) (k : IsConvex u.1) (ample : ∃ δ > (0 : ℝ), δ • H.1 ≤ u) (p : 0 < θ) (one : θ ≤ 1) (pos : 0 < B)
    (la : dim M a ≤ B) (lb : dim M (a + (θ + θ ^ 3) • u) ≤ B) :
    Kernels (𝕋.matrices A big).module a (θ ^ 3 • u) ((d + 1) * (thin M a (θ • u) + thin M a ((θ + θ ^ 3) • u) + 3 ^ d * θ * B)) := by
  obtain ⟨δ, z, l⟩ := ample
  have hu : X.IsBig u := ⟨k, (big.smul z).nonneg.trans l, (big.smul z).pos.trans_le (Free.vol_mono X (big.smul z).convex k l)⟩
  have fin a : RamanujanBound.elen ((𝕋.matrices A big).module.obj a) ≠ ⊤ := Rk.ne_top _ _
  refine Kernels.lower (b := a + θ • u) (fun s m unit => ?_) (𝕋.isRegular A big reg) (fin _) (fin _) c (by rw [add_sub_cancel_left]; exact (hu.smul p).convex)
  have e : a + θ • u + θ ^ 3 • u = a + (θ + θ ^ 3) • u := by module
  have all := (hu.smul (c := θ + θ ^ 3) (by positivity)).convex
  have U := hu.smul (half_pos p)
  have vol := U.pos
  have key := le_rk_action A big (a := a + θ • u) (v := θ ^ 3 • u) (ω := thin M a ((θ + θ ^ 3) • u)) (r := B / θ / X.vol ((θ / 2) • u.1)) steady
    (by rwa [e, add_sub_cancel_left]) (by rw [e, add_sub_cancel_left]; exact (kernels_thin A.finite all).1)
    ⟨θ / 2 * δ, by positivity, by grw [mul_smul, l, ← add_smul, add_halves, add_sub_cancel_left]; rfl⟩ U.convex U.pos (by positivity)
    (hu.smul (pow_pos p 3)).convex (hu.smul (pow_pos p 3)).nonneg m unit
  rw [dim_matrices, reach_matrices _ _ _ (mem_step m _)]
  generalize Mx.rk ((𝕋.action A big).act _ _ s) = ρ at key ⊢
  rw [e, show (θ ^ 3 • u).1 + (θ / 2) • u.1 = (1 + 2 * θ ^ 2) • (θ / 2) • u.1 by rw [Submodule.coe_smul]; module, X.vol_smul U.convex (by positivity), ← sub_one_mul,
    mul_left_comm, div_mul_cancel₀ _ vol.ne'] at key
  have pow (n : ℕ) : (1 + 2 * θ ^ 2) ^ n ≤ 1 + (3 ^ n - 1) * θ ^ 2 := by
    have := (convexOn_pow n).2 (mem_Ici.2 (zero_le_one (α := ℝ))) (mem_Ici.2 zero_le_three) (sub_nonneg.2 (pow_le_one₀ (n := 2) p.le one)) (sq_nonneg θ) (sub_add_cancel ..)
    simp only [smul_eq_mul, one_pow] at this; convert this using 1 <;> ring
  have x : ((1 + 2 * θ ^ 2) ^ d - 1) * (B / θ) ≤ (3 ^ d - 1) * θ * B := by grw [pow]; exact le_of_eq (by field_simp; ring)
  have y : dim M a * (dim M (a + (θ + θ ^ 3) • u) / (B / θ)) ≤ θ * B := by have := dim_nonneg (M := M) (a := a); grw [lb, la]; exact le_of_eq (by field_simp)
  linarith [(kernels_thin (a := a) (v := θ • u) A.finite (hu.smul p).convex).2]

end EvenSiteBaseChange

theorem lies_regroup {K : Type} [OpField K] {x : K} (o : Lies (range TestsBoundedBy.odd) x) : Lies (range TestsBoundedBy.odd) (regroup • x) := by
  obtain ⟨x, rfl⟩ := exists_oddEmbedding_eq o; rw [(regroup_smul x).2.2]; exact lies_range_odd_oddEmbedding _

theorem EvenSiteBaseChange.nonempty_conversion (𝕋 : EvenSiteBaseChange Y) (big : X.IsBig H) {L : Type} [OpField L] (T : Y.C →+* L) (f : L →ₒ 𝕋.base.C) (e : f.toRingHom.comp T = 𝕋.T) :
    Nonempty (Conversion H T) := by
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
    kernels A _ _ _ _ reg := 𝕋.kernels A big reg }⟩

theorem nonempty_conversion (big : X.IsBig H) {L : Type} [OpField L] (j : Y.C →ₒ L) (T : Y.C →+* L) (const : ∀ c, T (ev c) = ev (j c))
    (lies : ∀ {S x}, Lies (range TestsBoundedBy.odd ∪ S) x → Lies (range TestsBoundedBy.odd ∪ S) (T x)) : Nonempty (Conversion H T) := by
  let alg := algebraAlong ℚ (j.comp (twice Y.K))
  obtain ⟨G, _, _, _, c, rfl⟩ := exists_change Y.Fn j
  exact EvenSiteBaseChange.nonempty_conversion ⟨⟨L, G, Y.full.change.trans c⟩, c.trans ((Change.ultra _ _ late).trans (.ultra _ _ late)), fun _ => rfl, (twice L).toRingHom.comp T,
    fun a => (congrArg (twice L) (const a)).trans (map_ev ..), fun o => (twice L).lies_iff.2 (lies o)⟩ big T (twice L) rfl

end FormsAsCovers.Summit.Near
