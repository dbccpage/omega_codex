import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.ProductCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Quotient

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.StrongRankDescent

open CategoryTheory QuaternionForms RamanujanBound Filter Topology Robustness Robustness.Link Robustness.Values Finset
open Grand.Limit (Divisors IsConvex)
open Products.Rough (HasLengths ex_mono)
open Transport (IsAmple AreSmall)
open Transport.Frame (rowModuleFunctor)
open Summit.Near (EvenSiteBaseChange)
open Ranks (IsRank)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h : Deg H}

theorem tame_twist {M : Y.Mod H} (t : ∀ a, tame M a = ⊤) (g a) : tame (M.twist g) a = ⊤ := eq_top_iff.2 fun v _ => mem_tame.2 fun b s m z =>
  .trans congr($(Summit.Model.Over.Sheaf.mul_twist M s) v) (mem_tame.1 ((t (a + g)).ge trivial) _ s (by rwa [add_sub_add_right_eq_sub]) z)

theorem tame_free {r : ℝ} (pos : 0 < r) (a) : tame (Free.module Y pos H) a = ⊤ :=
  eq_top_iff.2 fun v _ => mem_tame.2 fun _ _ m z => Subtype.ext ((Free.mul_module m v).trans (by rw [z, zero_smul]; rfl))

theorem isFree_twist {r c : ℝ} (pos : 0 < r) (mem : c ∈ Set.Icc 1 (d + 2 : ℝ)) (cv : IsConvex h.1) {g k : Deg H} (e : k + g = c • h) : IsFree (((Free.module Y pos H).twist g).twist k) h r c where
  pos := pos.le
  mem := mem
  space a := Free.isPlain.space (a + k + g)
  rows a := ⟨by simpa only [Summit.Model.Over.IsOver, Summit.Model.Over.Sheaf.mul_twist] using (Free.isPlain (Y := Y) (pos := pos)).isOver (a + k + g), tame_twist (tame_twist (tame_free pos) _) ..⟩
  size {a} k := by rw [← Free.dim_module (Y := Y) (pos := pos) (a := a + c • h) (Divisors.add_mem k (Divisors.smul_mem (zero_le_one.trans mem.1) cv)), ← e, ← add_assoc]; rfl
  kernels a v s m u := by
    have i : Function.Injective (Summit.Model.Over.mul (((Free.module Y pos H).twist g).twist k) a (a + v) s) := by
      rw [Summit.Model.Over.Sheaf.mul_twist, Summit.Model.Over.Sheaf.mul_twist]; exact Free.injective (by simpa using m) (u.map _)
    exact (((congrArg Products.Rough.dm (Submodule.map_top _).symm).trans (Products.Rough.length_map_of_injective i ⊤)).symm.trans (add_zero _).symm).le

set_option maxHeartbeats 800000 in
theorem exists_ready (d K : ℕ) [NeZero d] : ∃ C ≥ (1 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ B, ∀ η > 0, ∃ ω > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ ρ, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H h}
    {𝕋 : EvenSiteBaseChange Y} [Fact (X.IsBig H.1)] {Γ : Bed H 𝕋} {D M m}, IsAmple (Y.all.rich H) h → (∃ δ > (0 : ℝ), δ • H.1 ≤ h.1) →
    (∀ x ∈ Set.Icc (1 : ℝ) N, Γ.R.dim (x • h) ≤ B ∧ Hall Γ.R (x • h) (θ • h) ω) → Values.Covers Γ D h N η M → (∀ n ∈ Set.Icc 1 N, len (M.obj (n • h)) + η ≤ m) →
    ∃ (E : {E : 𝕋.base.flat.Sheaf H // ∀ a, tame E.M a = ⊤}) (S : Products.GradedSubmodules E.1.M), IsReady ((Products.GradedSubmodules.quot S).twist ((d + 1) • h)) h D K (conversionConstantCost d * (C * η)) (2 * C * m) ρ ∧
      Converts h (last d K) (C * η) ((((rowModuleFunctor _ _).obj M).twist ((d + 1) • h)).twist (1 • h)) S := by
  obtain ⟨R, eq⟩ : ∃ R, last d K + Values.margin d + 1 = R := ⟨_, rfl⟩
  have one : (1 : ℝ) ≤ (d + 2) ^ R := one_le_pow₀ (by linarith [d.cast_nonneg (α := ℝ)])
  refine ⟨2 * (d + 2) ^ R, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (R + (d + 2))] with N large B η pos
  obtain ⟨ω, ω0, main⟩ := exists_converts d R B (η := (d + 2) ^ R * η) (by positivity)
  refine ⟨ω, ω0, ?_⟩
  filter_upwards [main, Ioc_mem_nhdsGT one_pos] with θ ⟨ρ, ρ0, main⟩ ⟨θ0, θ1⟩
  refine ⟨ρ, fun {P _ X Y H h 𝕋} big Γ D M m am eff hall cover size => ?_⟩
  obtain ⟨⟨M', ι, f, of, onto⟩, 𝔸, rfl, reg⟩ := And.intro cover.onto cover.flaw
  simp only [← Products.Rough.koszulDefect_top_rowModule] at reg
  have nef : IsConvex 𝔸.h.1 := am.nef
  have top : (d + 2 : ℝ) ≤ N := mod_cast le_of_add_le_right large
  obtain ⟨r, r0, S, rfl, link⟩ := main Γ (e₀ := (d + 1) • 𝔸.h) (Γ.good (ample_nsmul am d.succ_pos)) (convex_nsmul nef _) (ample_of am) eff
    (fun x m => by convert hall (x + (d + 1)) ⟨by linarith [m.1], by linarith [m.2]⟩ using 3 <;> module) f of (last d K) {(1 • 𝔸.h, 𝔸.h)}
  obtain ⟨link, -⟩ := link (mem_singleton_self _) ⟨ample_of am, by simpa using convex_nsmul nef 0, ⟨𝔸, rfl, fun j ⟨_, _⟩ => by
      refine ((Products.Rough.submoduleKoszulLength_twist (Z := ⊤)).trans (Products.Rough.submoduleKoszulLength_twist (Z := ⊤))).trans_le (le_trans ?_ (le_mul_of_one_le_left pos.le one))
      convert reg (j + (d + 2)) ⟨by omega, by omega⟩ using 2; module⟩,
    fun j ⟨_, _⟩ => ⟨(excess_generated_le_pow_mul 𝔸 (Products.GradedSubmodules.map f (Products.GradedSubmodules.gen (a := (d + 1) • 𝔸.h) ⊤)) ((ex_mono le_rfl (by
        rintro _ ⟨v, rfl⟩; exact ⟨v, Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (sub_self ((d + 1) • 𝔸.h) ▸ SetLike.one_mem_graded _) ⟨v, trivial, by simp⟩), rfl⟩)).trans
          (ENNReal.toReal_le_of_le_ofReal pos.le (onto (d + 1) ⟨by omega, by omega⟩))) reg (n := j + 1) (by omega) (by module)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) pos.le),
      Products.Rough.convex_of (convex_nsmul nef (R - (j + 1))) (by rw [sub_nsmul _ (show j + 1 ≤ R by omega)]; module)⟩⟩
  clear main
  generalize e : 1 • 𝔸.h + ((θ / 2) • 𝔸.h - 𝔸.h) = g at link
  rw [← mul_assoc] at link
  have cg : IsConvex g.1 := Products.Rough.convex_of (Products.Rough.convex_smul nef (half_pos θ0).le) (by rw [← e]; module)
  let E := (Free.sheaf 𝕋.base r0 H).twist g cg
  let 𝔹 := (show IsAmple (𝕋.base.flat.all.rich H) 𝔸.h from am).axes
  have mem {j} (m : j ∈ Icc 1 K) : j + (d + 1) ∈ Set.Icc 1 (last d K) := by rw [mem_Icc] at m; unfold last; constructor <;> omega
  refine ⟨⟨E, tame_twist (tame_free r0) g⟩, _, ⟨⟨_, (GrMod.twistF _ _ _).map (Products.GradedSubmodules.proj _), r, d + 1 + θ / 2,
    isFree_twist r0 ⟨by linarith only [θ0, d.cast_nonneg (α := ℝ)], by linarith only [θ1]⟩ nef (by rw [← e]; module), rfl, fun _ => Submodule.mkQ_surjective _⟩,
    ⟨scalars 𝔹, (Tests.Filtration.value_mem <| 𝔹.mem ·), fun j k => ⟨?_, ?_⟩⟩, fun y i j k => ?_⟩, link⟩
  · refine ((congrArg (kos Rk _ · 𝔸.h _) (funext fun i => Subtype.ext (Tests.Filtration.of_value (𝔹.mem i)))).trans (kos_eq 𝔹 _)).trans_le (ENNReal.ofReal_le_ofReal ?_)
    exact (Products.Rough.submoduleKoszulLength_twist (Z := ⊤)).trans_le (add_smul j (d + 1) 𝔸.h ▸ link.flaw 𝔹 rfl _ (mem k))
  · have := (link.linked _ le_rfl).ex_le E (mem k)
    rw [← add_smul, ← add_smul, add_smul j] at this
    refine (congrArg ENNReal.toReal (Rk.top_bot_quotient _)).trans_le (this.trans ?_)
    grw [← size (j + (d + 1) + 1 + (d + 1)) ⟨by omega, by have := (mem k).2; omega⟩]
    nlinarith only [one, len_nonneg (M.obj ((j + (d + 1) + 1 + (d + 1)) • 𝔸.h))]
  have old {a b v} (p : (j + (d + 1) + (d + 2)) • 𝔸.h = a) (q : a + y = b) (e : y = v) : ((rowModuleFunctor _ _).obj M).act a b (Y.all.of v 1) = 0 := by
    subst p q e
    exact (Functor.congr_map (ObjectProperty.ι _ ⋙ Transport.Frame.points _) (cover.kills i _ ⟨by omega, by have := (mem k).2; omega⟩)).trans (Functor.map_zero ..)
  have new {a b v} (p : (j + (d + 1)) • 𝔸.h = a) (q : a + y = b) (r : y = v) x : E.M.act a b (𝕋.base.flat.all.of v 1) x ∈ (Products.Rough.twist S g).1 b := by
    subst p q r
    have := link.kills (b := (j + (d + 1)) • 𝔸.h + y) (by
      convert (Weak.ample H).add (v := (1 : ℝ) • 𝔸.h + y) (ample_nsmul am (n := j + d) (Nat.add_pos_right _ (NeZero.pos d)))
        ((cover.small.dom i).of_le (A := Y.all.rich H) nef (Nat.cast_inv_le_one N)).1 using 1; module)
      _ (mem k) (le_add_of_nonneg_right (cover.small _ i).1) (old (by module) (by module) (add_sub_cancel_left ..).symm) x
    rwa [add_sub_cancel_left] at this
  exact ModuleCat.hom_ext (LinearMap.ext ((Submodule.mkQ_surjective _).forall.2 fun x => (Submodule.Quotient.mk_eq_zero _).2 (new (by module) (by module) (by module) x)))

variable (H) in
theorem nonempty_freeCoverSubspace (𝕋 : EvenSiteBaseChange Y) : Nonempty (Bed H 𝕋) := ⟨{
  G := Weak.ample H
  n _ := 0
  R := ⟨fun _ _ _ => 0, by simp, by simp, by simp, Y.all.one_mem_sub⟩
  smul _ _ := Subsingleton.elim ..
  const _ _ := Subsingleton.elim ..
  hall _ _ _ p := ⟨1, one_pos, fun _ _ _ _ => ⟨by simp [Weak.Rows.dim, Weak.Rows.Kernels, p.le], .of_forall fun _ _ _ _ _ _ _ _ _ _ _ _ => ⟨0, zero_mem _, by simp [p.le]⟩⟩⟩ }⟩

theorem covers_mono {𝕋 : EvenSiteBaseChange Y} {Γ : Bed H 𝕋} {D N η η' M} (c : Values.Covers Γ D h N η M) (l : η ≤ η') : Values.Covers Γ D h N η' M :=
  { c with
    onto := c.onto.imp fun _ => .imp fun _ => .imp fun _ => .imp_right fun k n m => (k n m).trans (ENNReal.ofReal_le_ofReal l)
    flaw := c.flaw.imp fun _ => .imp_right fun k n m => (k n m).trans l }

end FormsAsCovers.Summit.Prime.StrongRankDescent
