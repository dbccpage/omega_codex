import Gln.GaussianModel.Foundations.Moduli.Regular.DivisorConstants
import Gln.GaussianModel.Foundations.Moduli.Regular.Limit
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Main

noncomputable section
namespace GaussianFoundations.Moduli.Regular
open Lin.Sub Sheaf Places Filter Topology Set MeasureTheory Galois Nullstellensatz

variable {L M N : Lin} [World L] [Sited M] [Sited N] {ι : Type} [Finite ι]

theorem type_eq {C P : Class L} (x : PPoint C P M) (x' : PPoint C P N) (copies : ∀ {n} (g) {X : L.Sub (Fin n)}, P X → P (perm g X))
    (h : ∀ {ι : Type} [Finite ι] {X Y : L.Sub ι}, P X → P Y → exc (x X) (x Y) = exc (x' X) (x' Y)) {V} (B : Family V L) (m : ∀ n a, P (B n a)) :
    Family.type (fun n a => x (B n a)) = Family.type fun n a => x' (B n a) := by
  have s : SameRanks (x'.const.comp x.const.symm fun _ _ _ => x.const.symm_mem) (fun p : Σ n, {X : L.Sub (Fin n) // P X} => x p.2.1) (x' ·.2.1) := by
    rintro α _ g _ ⟨K, k, rfl⟩
    have m a := (g a).2.2
    have := h (P.sigma m) (x.le k)
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, x.rk_eq (P.sigma m), x'.rk_eq (P.sigma m), sub_right_inj, x.map_sigma m, x'.map_sigma m] at this
    rw [PartialRankEmbedding.comp_apply, x.const.symm_apply_apply k]; exact this.symm
  obtain ⟨ψ, -, gen⟩ := s.exists_adjoin
  have key {n} (e : Term V n) : ∀ g, (x.const.range.adjoin fun p : Σ n, {X : L.Sub (Fin n) // P X} => x p.2.1) (perm g (e.eval fun n a => x (B n a))) ∧
      ψ (perm g (e.eval fun n a => x (B n a))) = perm g (e.eval fun n a => x' (B n a)) := by
    induction e with intro g
    | var a =>
      simp only [Term.eval, ← x.map_perm g (m _ a), ← x'.map_perm g (m _ a)]
      exact ⟨Class.adjoin_self _ (fun p : Σ n, {X : L.Sub (Fin n) // P X} => x p.2.1) ⟨_, _, copies g (m _ a)⟩, gen ⟨_, _, copies g (m _ a)⟩⟩
    | top => simp
    | inf _ _ a b => simp only [Term.eval, Hom.map_inf]; exact ⟨Class.inf _ (a g).1 (b g).1, by rw [ψ.map_inf (a g).1 (b g).1, (a g).2, (b g).2]⟩
    | map f _ a => simp only [Term.eval, Hom.map_map]; exact ⟨Class.map _ (a g).1, by rw [ψ.map_map f (a g).1, (a g).2]⟩
    | comap f _ a => simp only [Term.eval, Hom.map_comap]; exact ⟨Class.comap _ (a g).1, by rw [ψ.map_comap f (a g).1, (a g).2]⟩
    | copy k _ a => simpa only [Term.eval, perm_mul] using a (g * k)
  exact funext fun e => by simpa only [Family.type, (key e.2 1).2, Emb.rk_eq] using (ψ.rk_eq (key e.2 1).1).symm

variable [Sheaves L] [Places L] (c : SmoothCurve L)

structure FlatPoint where
  M : Lin
  [sited : Sited M]
  j : SitedFieldEmbedding c.consts.lin M
  x : PPoint c.C.toClass c.Expr M
  flat : FlatExt j
  const {ι : Type} [Finite ι] (X : c.consts.lin.Sub ι) : x (c.consts.incl X) = j X

attribute [instance] FlatPoint.sited

theorem rich_constants₄ : Nullstellensatz.Rich c.consts.lin :=
  .of_image c.consts.incl (show c.consts.incl.range.Rich from c.consts.range_incl.symm ▸ ⟨c.C.ample.packing, c.swaps⟩)

theorem exists_flatPoint {J} (r : c.Regular J) (pos : 0 < ∫ v, J v) : ∃ p : FlatPoint c, ∀ {ι : Type} [Finite ι] {X Y : L.Sub ι}, c.Expr X → c.Expr Y →
    (∫ v, J v) * exc (p.x X) (p.x Y) = lenMod J (sheaf X ⊔ sheaf Y) - rk Y * ∫ v, J v := by
  obtain ⟨k, l⟩ := exists_nat_ge (∫ v, J v)
  obtain ⟨σ, hidden⟩ : ∃ σ : Sections c.C c.A, σ.sites ⊆ range MatrixExtension.hid :=
    (Site.exists_extend c.σ.countable MatrixExtension.hid.injective.injOn).elim fun g h => ⟨c.σ.copy g, image_subset_iff.2 fun s m => ⟨s, (h s m).symm⟩⟩
  have fixes (g : Equiv.Perm Site) : ∀ s ∈ σ.sites, g.viaEmbedding MatrixExtension.vis s = s := fun s m => by obtain ⟨t, rfl⟩ := hidden m; simp
  have off {ι : Type} [Finite ι] (X : L.Sub ι) : On σ.sitesᶜ (MatrixExtension.shift MatrixExtension.vis X) :=
    On.mono (MatrixExtension.on_shift _ (on_univ X)) (by rintro _ ⟨s, -, rfl⟩ m; simpa using hidden m)
  have both {ι : Type} [Finite ι] (X Y : L.Sub ι) : ∃ g, MatrixExtension.shift MatrixExtension.vis X = perm g X ∧ MatrixExtension.shift MatrixExtension.vis Y = perm g Y :=
    let ⟨_, _, g, h⟩ := MatrixExtension.shift_eq MatrixExtension.vis (on_univ (X.prod Y)); ⟨g, by simpa using h.2.2⟩
  have dom {ι : Type} [Finite ι] {X : L.Sub ι} (h : c.Expr X) : σ.Dom (sheaf (MatrixExtension.shift MatrixExtension.vis X)) :=
    σ.dom_sheaf ((both X X).elim fun g e => e.1 ▸ Constants.regular_perm g (Constants.regular_of_expr h)) (off X)
  obtain ⟨e, eP, eS, onto⟩ : ∃ e : Emb (MatrixExtension c.consts.lin) L,
      (∀ {ι : Type} [Finite ι] (g : Equiv.Perm Site) (X : Lin.Sub _ ι), e (perm g X) = perm (g.viaEmbedding MatrixExtension.vis) (e X)) ∧
      (∀ {ι : Type} [Finite ι] (X : Lin.Sub _ ι), e (MatrixExtension.scalar _ X) = MatrixExtension.shift MatrixExtension.vis (c.consts.incl X)) ∧
      ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, c.C X → ∃ Y, e Y = X :=
    ⟨c.consts.incl.toEmb.comp MatrixExtension.down, by simp, by simp [MatrixExtension.scalar_apply], fun h => (c.consts.exists_incl h).elim fun Y e => ⟨MatrixExtension.up Y, by simpa⟩⟩
  obtain ⟨V, eV⟩ := onto (σ.vanLaws.const k J)
  have size : rk (⊤ : (MatrixExtension c.consts.lin).Sub (Fin k)) - rk V = ∫ v, J v := by rw [← e.rk_eq V, eV, σ.vanLaws.rk_eq r]; simp [l]
  obtain ⟨S, rfl, top⟩ : ∃ S : Subquot _ _, S.bot = V ∧ S.top = ⊤ := ⟨⟨V, ⊤, Ne.lt_top fun h => by rw [h] at size; linarith⟩, rfl, rfl⟩
  replace size : S.size = ∫ v, J v := by rwa [Subquot.size, top]
  have hb : On ∅ S.bot := (on_iff countable_empty).2 fun g _ => e.eq_iff.1 (by rw [eP, eV, On.fixed (σ.vanLaws.on _ _) (fixes g)])
  have ht : On ∅ S.top := top ▸ Class.top _
  let _ := subquotSited S hb ht
  obtain ⟨j, flat, ej⟩ := (FlatExt.refl c.consts.lin).flatExt_scalar_comp.subquot (rich_constants₄ c) S hb ht
  have (ι : Type) (_ : Finite ι) (X : L.Sub ι) : ∃ Y : S.lin.Sub ι, e (S.lift Y) = along σ k J (sheaf (MatrixExtension.shift MatrixExtension.vis X)) :=
    (onto (const_along σ _)).elim fun Y h => ⟨S.induce Y, .trans
      (by rw [S.lift_induce_of_le (e.le_iff.1 (by rw [h, Lax.map_right, eV]; exact van_le_along σ _)) (by simp [top])]) h⟩
  choose x ex using this
  have excess {ι : Type} [i : Finite ι] {X Y : L.Sub ι} (a : c.Expr X) (b : c.Expr Y) :
      (∫ v, J v) * exc (x ι i X) (x ι i Y) = lenMod J (sheaf X ⊔ sheaf Y) - rk Y * ∫ v, J v := by
    obtain ⟨g, h, h'⟩ := both X Y
    rw [← lenMod_sheaf r.nonneg (c.isBundle_of_expr b), ← size, ← S.excess_subquotient_lift, ← e.excess_hom_eq, ex, ex, excess_along₂ σ r l (dom a) (dom b), h, h', ← move_sheaf,
      ← move_sheaf, ← Hom.map_sup, lenMod_move, lenMod_move]
  have rank {ι : Type} [i : Finite ι] {X : L.Sub ι} (a : c.Expr X) : rk (x ι i X) = rk X := by
    have : x ι i ⊥ = ⊥ := S.lift_inj.1 (e.eq_iff.1 (by simp [ex, along_bot, eV]))
    simpa [this, rk_bot, lenMod_sheaf r.nonneg (c.isBundle_of_expr a), mul_comm (rk X), pos.ne'] using excess a (Class.bot _)
  have const {ι : Type} [i : Finite ι] (X : c.consts.lin.Sub ι) : x ι i (c.consts.incl X) = j X := by
    have m : c.C _ := c.consts.incl_mem X
    refine (eq_of_le_of_rk_le ?_ (by simp [rank (Constants.expr_const m)])).symm
    rw [ej, S.lax_apply, S.induce_le_iff]
    refine inf_le_of_left_le (e.le_iff.1 ?_)
    rw [ex, Lax.map_left, SitedFieldEmbedding.comp_apply, eS]
    exact le_along σ ((both _ ⊤).elim fun g e => e.1 ▸ c.C.perm g m) (off _)
  refine ⟨⟨S.lin, j, ⟨fun X => x _ ‹_› X, fun _ _ _ => Constants.expr_const, rank, fun {ι κ _ _ f X Y} a b le => ?_, fun g X _ => ?_, fun f X m => ?_⟩,
    flat, const⟩, excess⟩
  · rw [← S.lift_le_iff, S.lift_comap, top, right_top, inf_top_eq, ← e.le_iff, Hom.map_comap, ex, ex]
    refine (along_le_comap σ (f := f) (dom a) (dom b) ?_).trans fun z m => by simpa using m
    have k : Bdl (MatrixExtension.shift MatrixExtension.vis Y) := (both Y Y).elim fun g e => e.1 ▸ Invariant.bdl_perm g (c.isBundle_of_expr b)
    exact (sheaf_mono (Bdl.comap k) (Lax.le_comap _ le)).trans (sheaf_comap f k).le
  · refine S.lift_inj.1 (.trans (e.eq_iff.1 ?_) (lift_induce_perm S hb ht g _).symm)
    rw [eP, ex, ex, ← along_move σ (fixes g), move_sheaf, MatrixExtension.shift_perm fun _ => MatrixExtension.via_self.symm]
  · obtain ⟨Y, rfl⟩ := c.consts.exists_incl m
    rw [← Hom.map_map, const, const, Hom.map_map]

theorem exists_flatPoint_place (v : L.Place) : ∃ p : FlatPoint c, ∀ {ι : Type} [Finite ι] {X Y : L.Sub ι}, c.Expr X → c.Expr Y →
    exc (p.x X) (p.x Y) = exc (val v X) (val v Y) := by
  classical
  let T := Σ n, {X : L.Sub (Fin n) // c.Expr X} × {X : L.Sub (Fin n) // c.Expr X}
  have (i : Finset T × ℕ) : ∃ p : FlatPoint c, ∀ t ∈ i.1, |exc (p.x t.2.1.1) (p.x t.2.2.1) - exc (val v t.2.1.1) (val v t.2.2.1)| ≤ 1 / (i.2 + 1) := by
    have m {n} (X : {X : L.Sub (Fin n) // c.Expr X}) : c.CurveSheaves (sheaf X.1) := Constants.sheaves_sheaf (Constants.regular_of_expr X.2)
    obtain ⟨J, r, pos, h⟩ := exists_divisor c.toCurve v (fun t : i.1 => Class.sup _ (m t.1.2.1) (m t.1.2.2)) (Nat.one_div_pos_of_nat (n := i.2))
    refine (exists_flatPoint c r pos).imp fun p e ⟨n, ⟨X, a⟩, Y, b⟩ mem => le_of_mul_le_mul_right (le_of_eq_of_le ?_ (h ⟨_, mem⟩)) pos
    nth_rw 1 [← abs_of_pos pos]
    rw [← abs_mul, sub_mul, mul_comm, e a b, image_sup, image_sheaf v (c.isBundle_of_expr a), image_sheaf v (c.isBundle_of_expr b), exc, Spec.rk_eq]
    congr 1; ring
  choose p h using this
  let 𝒰 := Ultrafilter.of (atTop : Filter (Finset T × ℕ))
  have late i : ∀ᶠ j in 𝒰.toFilter, i ≤ j := Ultrafilter.of_le _ (eventually_ge_atTop i)
  obtain ⟨M, _, Λ, _⟩ := UltraOn.exists_sited 𝒰 (Families.supported fun i => (p i).M)
  have s {ι : Type} [Finite ι] {X : L.Sub ι} (a : c.Expr X) : Families.supported _ fun i => (p i).x X :=
    (exists_on X).imp fun _ h => ⟨h.1, fun i => (p i).x.on a h.2⟩
  let x : PPoint c.C.toClass c.Expr M := ⟨fun X => Λ.lim fun i => (p i).x X, fun _ _ _ => Constants.expr_const,
    fun a => tendsto_nhds_unique (Λ.tendsto_rk (s a)) (by simp [PPoint.rk_eq _ a]),
    fun a b l => (Λ.lim_mono (s a) (Families.comap _ (s b)) (.of_forall fun i => (p i).x.le_comap a b l)).trans (Λ.lim_comap _ (s b)).le,
    fun g _ a => by simpa only [PPoint.map_perm _ g a] using Λ.lim_perm g (s a),
    fun f _ a => by simpa only [PPoint.map_map _ f a] using Λ.lim_map f (s (Constants.expr_const a))⟩
  refine ⟨⟨M, _, x, .ultra Λ fun i => (p i).flat, fun X => congrArg Λ.lim (funext fun i => (p i).const X)⟩, fun {ι _ X Y} a b => ?_⟩
  refine tendsto_nhds_unique (Λ.tendsto_excess₂ (s a) (s b)) (Metric.tendsto_nhds.2 fun ε hε => ?_)
  obtain ⟨n, small⟩ := exists_nat_one_div_lt hε
  let t : T := ⟨_, ⟨X.reindex (Finite.equivFin ι), Class.reindex _ a⟩, Y.reindex (Finite.equivFin ι), Class.reindex _ b⟩
  refine (late ({t}, n)).mono fun i l => lt_of_eq_of_lt ?_ (((h i t (l.1 (by simp))).trans (Nat.one_div_le_one_div l.2)).trans_lt small)
  simp [t, PPoint.map_reindex _ _ a, PPoint.map_reindex _ _ b, Real.dist_eq]

instance : PlacesAreFlat where
  out {L} _ _ _ c v := by
    obtain ⟨p, h⟩ := exists_flatPoint_place c v
    obtain ⟨Ω, _, _, Λ, _⟩ := exists_fUltra (hyperfilter ℕ) fun _ => Fib v
    obtain ⟨y, same⟩ : ∃ y : c.Valued Ω, c.SameType y (c.place v) := ⟨_, c.sameType_extend Λ.diagonal _⟩
    let B : Family (fun n => {X : L.Sub (Fin n) // c.Expr X}) Ω := fun _ a => y a.1
    have mem ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄ (a : c.Alg X) : (B.field.incl.toPartialRankEmbedding ⊤).range (y X) := by
      obtain ⟨Y, e, t⟩ := Class.closure_iff_seq.1 a
      refine (B.field.exists_incl ((B.field.closed ι).mem_of_tendsto (y.tendsto (.of_forall fun n => c.alg_of_expr (e n)) a t)
        (.of_forall fun n => (mem_toFin B.field.toClass (X := y (Y n))).1 ?_))).imp fun _ h => ⟨trivial, h⟩
      rw [toFin, ← y.map_reindex _ (c.alg_of_expr (e n))]
      exact Family.mem_field (B := B) _ ⟨_, Class.reindex _ (e n)⟩
    obtain ⟨x, ex⟩ : ∃ x : c.Valued B.field.lin, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, c.Alg X → B.field.incl (x X) = y X := by
      have e {ι : Type} [Finite ι] {X : L.Sub ι} (a : c.Alg X) : B.field.incl ((B.field.incl.toPartialRankEmbedding ⊤).symm (y X)) = y X :=
        (B.field.incl.toPartialRankEmbedding ⊤).apply_symm_apply (mem a)
      exact ⟨⟨fun X => (B.field.incl.toPartialRankEmbedding ⊤).symm (y X), y.le, fun a => by rw [← B.field.incl.rk_eq, e a, y.rk_eq a],
        fun a b l => B.field.incl.le_iff.1 (by rw [Hom.map_comap, e a, e b]; exact y.le_comap a b l),
        fun g _ a => B.field.incl.eq_iff.1 (by rw [SitedFieldEmbedding.map_perm, e a, e (c.alg_perm.2 a), y.map_perm g a]),
        fun f _ a => B.field.incl.eq_iff.1 (by rw [Hom.map_map, e (y.le a), e (Class.map _ (y.le a)), y.map_map f a])⟩, e⟩
    have m {ι : Type} [Finite ι] (X : c.consts.lin.Sub ι) : c.C _ := c.consts.incl_mem X
    let j : SitedFieldEmbedding c.consts.lin B.field.lin := ⟨x.const.compEmb c.consts.incl.toEmb fun _ _ => m, fun g X => by simp [x.map_perm g (x.le (m X))]⟩
    refine ⟨⟨_, j⟩, x, Flat.generated (σ := B.field.incl) (B := B) ((p.flat.family fun _ a => p.x a.1).congr ?_) fun _ _ => SubField.sup_right (by simp),
      fun _ _ X Y a b => by rw [← same a b, ← ex a, ← ex b, Emb.excess_hom_eq], fun _ => rfl⟩
    have := type_eq p.x (y.restrict p.x.le le_rfl fun _ _ _ => c.alg_of_expr) (fun g _ => Constants.expr_perm g)
      (fun a b => (h a b).trans (same (c.alg_of_expr a) (c.alg_of_expr b)).symm)
      ((Family.ofEmb c.consts.incl.toEmb).join fun n (a : {X : L.Sub (Fin n) // c.Expr X}) => a.1)
      fun n => Sum.rec (fun X => Constants.expr_const (m X)) fun a => a.2
    refine (congrArg Family.type ?_).trans (this.trans (congrArg Family.type ?_)) <;> funext n a <;> obtain X | _ := a
    exacts [(p.const X).symm, rfl, (ex (x.le (m X))).symm, rfl]

end GaussianFoundations.Moduli.Regular
