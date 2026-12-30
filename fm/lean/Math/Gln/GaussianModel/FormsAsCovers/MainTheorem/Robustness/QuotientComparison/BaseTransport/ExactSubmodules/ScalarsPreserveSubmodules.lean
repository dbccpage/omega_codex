import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.RowImages
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.SubspaceFamilyTransfer

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Inner
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone Pairs
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Robustness.Along (IsScalar IsWellBehaved)
local notation "Cvx" => Grand.Limit.IsConvex
variable {B : Ground} {P ρ : Type} [Limit.Divisors P] [Fintype ρ] [DecidableEq ρ] {d m : ℕ} {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} (Q : Inner 𝕐 H A)
  (h : B.SplitsAt tripleUltrafilter) {c : B.Cell tripleUltrafilter} {a u : Deg H} {f : 𝕐.C →ₒ B.E} {T : Set Site}

include h in
theorem commute_loc {x} (loc : B.IsLocal x) (l : Lies T x) {z : B.ring} (off : Lies Tᶜ z.1) : Commute (c.ρ m (B.ofFixed _ z)) (c.loc m x) := by
  rw [← h.loc_mk]
  exact Commute.map (x := (⟨_, h.isLocal (B.ofFixed _ z)⟩ : h.ring)) (y := ⟨_, loc⟩) (Subtype.ext (Apart.commute ⟨T, l, UltraPower.lies_mk tripleUltrafilter fun _ => off⟩).eq.symm) (h.loc c m)

theorem reads (O : CellChoice f c) (mem : ∀ x, f x ∈ B.consts) (m) : c.Reads m ((O.φ m).comp Q.hide) B.sites (Q.site ⁻¹' B.sites) := by
  obtain ⟨back, rest⟩ := (exists_back (Q.site.trans even)).choose_spec
  let _ := O.consts m
  refine ⟨B.countable, fun g fix => ?_, _, inferInstance, f, (B.le <| mem ·), fun x off => ?_⟩
  · obtain ⟨γ, e⟩ := Q.exists_perm fun t n => fix t (.inl n)
    refine ⟨γ, fun t n => Q.site.injective ((e t).symm.trans (fix _ n)), fun x => (congrArg (O.φ m) (QuaternionForms.move_smul _ (fun t => ?_) x)).trans ((O.C m).isCopy_into.smul γ _)⟩
    obtain ⟨t, rfl⟩ | no := em (∃ u, Q.site.trans even u = t)
    · rw [back]; simpa [e] using back (γ t)
    rw [show spare g t = t by
      obtain ⟨t | t, rfl⟩ := TestsBoundedBy.halves.surjective t; swap; exact show spare g (odd t) = odd t by simp
      exact show spare g (even t) = even t by simpa using fix t (.inl (by_contra fun n => no ((Q.range_site.ge n).imp fun _ => congrArg even))), rest t no]
    simp
  obtain ⟨x, rfl⟩ := exists_unmove (off.mono (T := .range Q.site) fun _ n => Q.range_site.ge (n ∘ .inl))
  have : Q.hide (c.ρ m (B.ofFixed _ ⟨_, B.le (mem (QuaternionForms.move Q.site x))⟩)) = ev (emb 𝕐.C _ x) := by
    rw [O.V.isEven (O.plain m) _ _ rfl, QuaternionForms.map_move Q.site (emb 𝕐.C (Op (c.Λ m).L)) (_root_.map_smul _)]
    exact (move_move ..).trans ((move_move ..).trans (congrArg (QuaternionForms.move · _) (Function.Embedding.ext back)))
  rw [RingHom.comp_apply, this, (O.C m).isCopy_into.const]
  refine lies_move even ((OpHom.lies_iff _).2 ?_)
  obtain ⟨V, sub, few, l⟩ := off.exists_countable
  refine ⟨Q.site ⁻¹' V, fun _ n => sub n, few.preimage Q.site.injective, fun g fix => sub_eq_zero.1 (norm_eq_zero.1 ((norm_hom (moveHom Q.site) _).symm.trans (norm_eq_zero.2 ?_)))⟩
  refine (_root_.map_sub ..).trans (sub_eq_zero.2 ((QuaternionForms.move_smul _ (g.viaEmbedding_apply Q.site · |>.symm) x).trans (l.fixed fun t n => ?_)))
  obtain ⟨t, rfl⟩ := Q.range_site.ge (sub n ∘ .inl)
  rw [g.viaEmbedding_apply, fix t n]

namespace Folding
variable {Q h} {deg : ρ → Deg H} {F : Q.Folding deg} {p : Q.Poles h}

theorem od_dvd_mul_of_idempotent {X : c.Sub} (count : T.Countable) (sub : c.IsSub T X) {e : Op (c.Λ m).L} (spec : e * e = e ∧ e.range = X m) {z : B.ring} (off : Lies B.rowsᶜ z.1) :
    od e ∣ Q.hide (c.ρ m (B.ofFixed _ z)) * od e := by
  obtain ⟨w, idem, range, on⟩ := exists_proj (sub.lies m)
  have dvd {e f : Op (c.Λ m).L} (i : f * f = f) (l : e.range = f.range) : od f ∣ od e :=
    map_dvd od ⟨e, Op.ext fun v => ((Op.mem_range_idem i (v := fun _ => e v)).1 (l.le (by simp))).symm⟩
  obtain ⟨C, eq⟩ := (Robustness.Along.screens (G := odd) Q subset_rfl (fun t n => ((exists_back (Q.site.trans even)).choose_spec.2 t (by
      rintro ⟨t, rfl⟩; exact Q.range_site.le ⟨t, rfl⟩ (by simpa using n))).symm) fun _ _ => rfl).keeps (B.countable.mono Set.subset_union_left) (c := c) (m := m)
    (W := .of fun _ _ : Unit => w) ⟨count, lies_pi.2 fun _ => lies_pi.2 fun _ => on, fun a l =>
      let ⟨t, k⟩ := keeps_range.1 (range.symm ▸ sub.keeps' (a := B.ofFixed _ a) (lies_pi.2 fun _ => l) m); ⟨.of fun _ _ => t, Matrix.ext fun _ _ => by simpa [mul_apply] using k⟩⟩ off
  exact (dvd spec.1 (range.trans spec.2.symm)).trans (.trans ⟨C () (), (congrFun₂ eq () ()).trans (Fintype.sum_unique (od w * C · ()))⟩ (mul_dvd_mul_left _ (dvd idem (spec.2.trans range.symm))))

set_option maxHeartbeats 800000 in
theorem smul_mem_whole [NeZero d] [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]
    {e : Op (c.Λ m).L} (q : Cvx a.1) (inv : Weak.Invariant (rowOf (F.whole p e) q)) {z : B.ring} (off : Lies B.rowsᶜ z.1)
    (dvd : od e ∣ Q.hide (c.ρ m (B.ofFixed _ z)) * od e) {v} (mem : v ∈ rowOf (F.whole p e) q) : Q.hide (c.ρ m (B.ofFixed _ z)) • v ∈ rowOf (F.whole p e) q := by
  have quiet {x} (loc : B.IsLocal (A.ι x)) (l : Lies B.rows x) := And.intro (odd_hide (Q := Q) (c := c) (m := m) loc (A.ι.lies_iff.2 l))
    ((commute_loc (c := c) (m := m) h loc (A.ι.lies_iff.2 l) off).map Q.hide)
  have scalar {a b : Deg H} (y : Subring.center _) (J : Joins a b fun _ => y.1) (i j) := quiet (Q.isLocal J i j) (((lies_scalar y J).apply i).apply j)
  have col (i x y) := quiet (F.col_mem (h := h) i x y).1 (((F.lies_col i).apply x).apply y)
  obtain ⟨t, one⟩ := ((Q.cone h c m).range_val q).le (LinearMap.map_le_range mem)
  obtain ⟨w, val⟩ := ((Q.cone h c m).range_val q).ge ⟨_, (Robustness.Along.commute_mulVec (M := (Q.cone h c m).act a a 1) (scalar 1 (.one q) · · |>.2) t).trans (congrArg _ one)⟩
  refine ⟨w, (mem_whole q).2 (mem_hull.2 ?_), val⟩
  rintro i u y _ s k rfl n
  have j := Poles.joins k (F.isConvex i)
  obtain ⟨⟨V, cV, ls⟩, Z, sub, cZ, lz⟩ := And.intro (exists_lies s) off.exists_countable
  rw [val]
  refine Robustness.Along.keeps_fresh inv (.img fun x z => ((lies_mul (lies_pi.2 fun x => lies_pi.2 (scalar y j x · |>.1)) (lies_mul (M := Q.see c m (F.col i))
      (N := diagonal fun _ : Unit => od e) (lies_pi.2 fun x => lies_pi.2 (col i x · |>.1)) (lies_pi.2 fun _ => lies_pi.2 fun _ => lies_range_odd_oddEmbedding e))).apply x).apply z)
    (Robustness.Along.fg_img _) (cZ.preimage Q.site.injective) cV ?_ (fun _ ⟨v, l, e⟩ => e ▸ mem_hull.1 ((mem_whole q).1 l) k rfl n) (fun γ far x o => ?_) mem
  · rintro _ ⟨t, rfl⟩
    obtain ⟨r, eq⟩ := dvd
    refine ⟨r • t, ?_⟩
    have pass {α β : Type} [Fintype β] {M : Matrix α β _} {N : Matrix β Unit _} {z : Op (c.Λ m).L} {t'} (k : ∀ i j, Commute z (M i j)) (e : N *ᵥ t' = z • (N *ᵥ t)) :
        (M * N) *ᵥ t' = z • ((M * N) *ᵥ t) := by rw [← mulVec_mulVec, e, Robustness.Along.commute_mulVec k, mulVec_mulVec]
    exact pass (M := (Q.cone h c m).act _ _ y) (scalar y j · · |>.2) (pass (M := Q.see c m (F.col i)) (N := diagonal fun _ => od e) (col i · · |>.2)
      (funext fun _ => by simp only [Pi.smul_apply, mulVec_diagonal, smul_eq_mul, ← mul_assoc, eq]))
  have J : Joins a (deg i + u) fun _ => γ⁻¹ • s := ⟨q, j.2, fun _ => 𝕐.hasSwaps.copy _ n⟩
  have := ((commute_loc (c := c) (m := m) h (Q.isLocal J x o) (A.ι.lies_iff.2 (((Q.lies J (lies_pi.2 fun _ => ls.image γ⁻¹)).apply x).apply o)) (lz.mono (by
    rintro _ l (r | ⟨_, ⟨t, r, rfl⟩, rfl⟩); exacts [sub l r, far _ l (by simpa using r)]))).map Q.hide).map (MulSemiringAction.toRingHom 𝔖 (Op (c.Λ m).L) (spare γ))
  rwa [← smul_inv_smul γ s, Q.cone_smul h c m q j.2 (J.3 0)]

theorem size_whole {y} (k : p.Mem u y) (e : Op (c.Λ m).L) (q : Cvx a.1) {b : Deg H} (r : Cvx b.1) (eq : a + u = b) : Rk (rowOf (F.whole p e) r) ⊥ = Rk (rowOf (F.whole p e) q) ⊥ := by
  subst eq
  rw [rowOf, rowOf, Rk.map_bot, Rk.map_bot, LinearMap.ker_eq_bot.2 ((Q.cone h c m).val_injective q), LinearMap.ker_eq_bot.2 ((Q.cone h c m).val_injective r),
    ← Submodule.map_comap_eq_of_surjective (Poles.bijective c m k a).2 ((F.whole p e).row (a + u)), Rk.map_bot, LinearMap.ker_eq_bot.2 (Poles.bijective c m k a).1]
  exact congrArg (Rk · ⊥) (Submodule.ext fun _ => step_iff k q)

end Folding
end FormsAsCovers.Summit.Prime.Inner
