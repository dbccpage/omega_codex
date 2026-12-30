import Gln.GaussianModel.SteinbergForms.Descent.DeFinetti.Operators
import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.DeFinettiRanks

noncomputable section

namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Equiv Set
open GaussianFoundations.Nullstellensatz (FlatExt FlatTheory SitedUltraproduct)
open GaussianFoundations.Laurent (Op)
open GaussianFoundations.TestsBoundedBy (move move_eq)
open SteinbergRankThree.Bundles.DeFinettiTheory (State piece on_move)

variable {K M L N : Lin} {β R ι α : Type} [Fintype β] [Finite ι] [Finite α] [Ring R] [MulSemiringAction (Perm Site) R]

def Good [Ranked L] (s : Set (β → ℝ)) (Γ : β → L.Sub (Unit ⊕ Unit)) (C : Class L) : Prop :=
  ∀ ⦃α : Type⦄ [Finite α] ⦃X Y : L.Sub α⦄, C X → C Y → ∀ c ∈ s, ∑ t, c t * exc (turn (Γ t) X) Y ≤ 0

theorem Good.image [Ranked L] [Ranked N] {c : Set (β → ℝ)} {Γ} {C : Class L} (h : Good c Γ C) (e : Emb L N) : Good c (fun t => e (Γ t)) (C.image e.toHom) := by
  rintro α _ _ _ ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩; simpa only [← map_turn, Emb.excess_hom_eq] using h x y

variable [Tensor K] [Sited M]

variable (K M β R) in
structure Problem where
  i : SitedFieldEmbedding K M
  Γ : R → M.Sub (Unit ⊕ Unit)
  U : Set Site
  c : Set (β → ℝ)
  a : β → R
  Γ_smul (g : Perm Site) (a) : Γ (g • a) = perm g (Γ a)
  countable : U.Countable
  on_a (t) : On U (Γ (a t))

structure FlatModuleStage (P : Problem K M β R) where
  L : Lin
  [sited : Sited L]
  [complete : Complete L]
  j : SitedFieldEmbedding K L
  φ : Lax M L
  ρ : R →+* Op L
  flat : FlatExt j
  const {ι : Type} [Finite ι] (X : K.Sub ι) : φ (P.i X) = j X
  φ_perm {ι : Type} [Finite ι] (g) (X : M.Sub ι) : φ (perm g X) = perm g (φ X)
  graph (a) : (ρ a).graph = φ (P.Γ a)
  keeps {ι : Type} [Finite ι] {X : M.Sub ι} {a} : Indep X (P.Γ a) → turn (φ (P.Γ a)) (φ X) ≤ φ X
  good {V : Set Site} : V.Countable → Disjoint P.U V →
    ∃ C : Class L, (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : M.Sub ι⦄, On V X → C (φ X)) ∧ Good P.c (fun t => φ (P.Γ (P.a t))) C

attribute [instance] FlatModuleStage.sited FlatModuleStage.complete

namespace FlatModuleStage

variable {P : Problem K M β R} (s : FlatModuleStage P)

theorem «on» {X : M.Sub ι} {S} : On S X → On S (s.φ X) := fun ⟨U, l, c, e⟩ => ⟨U, l, c, fun g f => by rw [← s.φ_perm, e g f]⟩

theorem ρ_smul (g : Perm Site) (a) : s.ρ (g • a) = g • s.ρ a := Op.graph_inj.1 (by simp [s.graph, P.Γ_smul, s.φ_perm])

abbrev state : State M := ⟨s.L, s.φ, fun _ _ _ => by simp [s.φ_perm, ← Hom.map_comap]⟩

instance instTopologicalSpace : TopologicalSpace (FlatModuleStage P) := .induced state inferInstance

@[fun_prop] theorem continuous_comap (f : Mat ι α) (X : M.Sub α) : Continuous fun s : FlatModuleStage P => rk ((s.φ X).comap f) :=
  (State.continuous_comap f X).comp (continuous_induced_dom (f := state))

theorem continuous_eval (A : SteinbergRankThree.Bundles.DeFinettiTheory.Formula M ι) : Continuous fun s : FlatModuleStage P => rk (A.eval s.φ) :=
  (State.continuous_eval A).comp (continuous_induced_dom (f := state))

theorem exists_limit {I : Type} (𝒱 : Ultrafilter I) (u : I → FlatModuleStage P) : ∃ t, Tendsto u 𝒱 (𝓝 t) := by
  let 𝒰 := Ultrafilter.of (𝒱 ×ˢ atTop : Filter (I × ℕ))
  have l : (𝒰 : Filter (I × ℕ)) ≤ (𝒱 : Filter I) ×ˢ atTop := Ultrafilter.of_le _
  have := Unbounded.of_tendsto (tendsto_snd.mono_left l)
  let s (i : I × ℕ) := u i.1
  obtain ⟨N, _, Λ, _⟩ := UltraOn.exists_sited 𝒰 (.supported fun i => (s i).L)
  have := Λ.complete Families.closed_supported
  have p {ι : Type} [Finite ι] (X : M.Sub ι) : Families.supported _ fun i => (s i).φ X := let ⟨S, c, o⟩ := exists_on X; ⟨S, c, fun i => (s i).on o⟩
  refine ⟨⟨N, SitedUltraproduct.into Λ fun i => (s i).j, ⟨fun X => Λ.lim fun i => (s i).φ X, by simp, by simp, fun {_ _ _ _ f X Y} l => ?_⟩,
    (limOp Λ).comp ((RingHom.pi fun i => (s i).ρ).codRestrict _ fun a => show Families.supported _ _ by simpa [graph] using p (P.Γ a)),
    FlatTheory.ultra Λ fun i => (s i).flat, fun X => by simp only [const]; rfl, fun g X => by simp only [φ_perm, Λ.lim_perm g (p X)],
    fun a => (graph_limOp ..).trans (congrArg _ (funext fun i => (s i).graph a)), fun {_ _ X a} d => ?_, fun c d => ?_⟩, ?_⟩
  · exact Λ.lim_comap f (p Y) ▸ Λ.lim_mono (p X) (Families.comap _ (p Y)) (.of_forall fun i => (s i).φ.le_comap l)
  · obtain ⟨q, e⟩ := lim_turn Λ (p (P.Γ a)) (p X)
    exact e ▸ Λ.lim_mono q (p X) (.of_forall fun i => (s i).keeps d)
  · choose C m g using fun i => (s i).good c d
    refine ⟨⟨fun Y => ∃ X, Families.supported _ X ∧ (∀ i, C i (X i)) ∧ Λ.lim X = Y, ⟨_, Families.top _, fun _ => Class.top _, Λ.lim_top⟩, ?_, ?_, ?_⟩,
      fun _ _ X o => ⟨_, p X, fun i => m i o, rfl⟩, ?_⟩
    · rintro _ _ _ _ ⟨X, a, x, rfl⟩ ⟨Y, b, y, rfl⟩; exact ⟨_, Families.inf _ a b, fun i => Class.inf _ (x i) (y i), Λ.lim_inf a b⟩
    · rintro _ _ _ _ f _ ⟨X, a, x, rfl⟩; exact ⟨_, Families.map _ a, fun i => Class.map _ (x i), Λ.lim_map f a⟩
    · rintro _ _ _ _ f _ ⟨X, a, x, rfl⟩; exact ⟨_, Families.comap _ a, fun i => Class.comap _ (x i), Λ.lim_comap f a⟩
    rintro _ _ _ _ ⟨X, a, x, rfl⟩ ⟨Y, b, y, rfl⟩ c n
    refine le_of_tendsto' (x := 𝒰) (tendsto_finsetSum _ fun t _ => .const_mul _ ?_) fun i => g i (x i) (y i) c n
    obtain ⟨q, e⟩ := lim_turn Λ (p (P.Γ (P.a t))) a
    exact e ▸ Λ.tendsto_excess₂ q b
  rw [← 𝒱.unique (tendsto_fst.mono_left l), tendsto_map'_iff, nhds_induced, tendsto_comap_iff, State.inducing.tendsto_nhds_iff]
  exact tendsto_pi_nhds.2 fun k => by simpa [State.type, Λ.lim_comap _ (p _)] using Λ.tendsto_rk (Families.comap _ (f := k.2.2.1) (p k.2.2.2))

instance : CompactSpace (FlatModuleStage P) := by
  have h : IsInducing fun s : FlatModuleStage P => s.state.type := State.inducing.comp ⟨rfl⟩
  refine ⟨h.isCompact_iff.2 (isCompact_iff_isCompact_univ.2 (isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_))⟩
  choose s _ e using fun x : (fun s : FlatModuleStage P => s.state.type) '' .univ => x.2
  obtain ⟨t, k⟩ := exists_limit 𝒰 s
  refine ⟨⟨_, t, trivial, rfl⟩, trivial, tendsto_subtype_rng (f := id) |>.2 ?_⟩
  simpa only [Function.comp_def, e, id] using h.tendsto_nhds_iff.1 k

variable [Complete K] [Maass.IsRich K]

theorem exists_piece {H : Set Site} (c : H.Countable) (d : Disjoint P.U H) (S : Subquot s.L α)
    (gen : ∀ C : Class s.L, (∀ ⦃ι : Type⦄ [Finite ι] ⦃X : M.Sub ι⦄, On H X → C (s.φ X)) → C S.top ∧ C S.bot) :
    ∃ t : FlatModuleStage P, ∀ {μ κ : Type} [Finite μ] [Finite κ] (f : Mat μ κ) {X}, On Hᶜ X → rk ((t.φ X).comap f) = rk ((S.lax (s.φ X)).comap f) := by
  obtain ⟨ot, ob⟩ := gen (On H) fun _ _ _ => s.on
  obtain ⟨Q⟩ := nonempty_space Maass.rich_top s.flat c S ob ot
  have st {a} (o : On Hᶜ (P.Γ a)) : diag α (s.ρ a) ∈ SubquotientOperators.stab S :=
    gen (kept (s.ρ a)) fun _ _ _ x => kept_iff.2 (s.graph a ▸ s.keeps ⟨H, x, o⟩)
  have gr {a} (g : Perm Site) (o : On Hᶜ (P.Γ (g • a))) : (g⁻¹ • Op.mapHom Q.b.toHom (SubquotientOperators.op S ⟨_, st o⟩)).graph = Q.ψ (s.φ (P.Γ a)) := by
    rw [Op.graph_smul, Op.mapHom_apply, Op.graph_map, SubquotientOperators.graph_op_diag, s.graph, Q.off (s.on o)]; simp [P.Γ_smul, s.φ_perm, Q.ψ_perm]
  have mv {ι κ : Type} [Finite ι] [Finite κ] (X : M.Sub ι) (Y : M.Sub κ) : ∃ g, On Hᶜ (perm g X) ∧ On Hᶜ (perm g Y) := by
    obtain ⟨A, a, x⟩ := exists_on X; obtain ⟨B, b, y⟩ := exists_on Y
    exact (Site.exists_disjoint (a.union b) c).imp fun g d => ⟨On.compl (On.image (On.inl x) g) d, On.compl (On.image (On.inr y) g) d⟩
  have two a b : ∃ g : Perm Site, On Hᶜ (P.Γ (g • a)) ∧ On Hᶜ (P.Γ (g • b)) := by simpa only [P.Γ_smul] using mv (P.Γ a) (P.Γ b)
  have three a b e : ∃ g : Perm Site, On Hᶜ (P.Γ (g • a)) ∧ On Hᶜ (P.Γ (g • b)) ∧ On Hᶜ (P.Γ (g • e)) := by
    obtain ⟨A, a, x⟩ := exists_on (P.Γ a); obtain ⟨B, b, y⟩ := exists_on (P.Γ b); obtain ⟨E, e, z⟩ := exists_on (P.Γ e)
    simp only [P.Γ_smul]
    exact (Site.exists_disjoint (a.union (b.union e)) c).imp fun g d => by refine ⟨?_, ?_, ?_⟩ <;> exact On.compl (On.image (by sites) g) d
  choose ρ e using fun a => show ∃ x : Op Q.N, x.graph = Q.ψ (s.φ (P.Γ a)) from let ⟨g, o, _⟩ := two a a; ⟨_, gr g o⟩
  have eq {a} (g : Perm Site) (o) := Op.graph_inj.1 ((e a).trans (gr g o).symm)
  refine ⟨⟨Q.N, Q.i, Q.ψ.comp s.φ, .mk' ⟨⟨ρ, ?_⟩, fun a b => ?_⟩ fun a b => ?_, Q.flat, by simp [s.const, Q.const], by simp [s.φ_perm, Q.ψ_perm], e,
    fun {ι _ X a} i => ?_, fun {V} v k => ?_⟩, fun f X o => by simp [← Q.off (s.on o), ← Hom.map_comap]⟩
  · obtain ⟨g, o, -⟩ := two 1 1
    rw [eq g o, show (⟨_, st o⟩ : SubquotientOperators.stab S) = 1 from Subtype.ext (by simp)]; simp only [_root_.map_one, smul_one]
  · obtain ⟨g, x, y, z⟩ := three a b (a * b)
    change ρ _ = ρ _ * ρ _; rw [eq g x, eq g y, eq g z, ← smul_mul', ← map_mul, ← map_mul]; congr 3; simp [smul_mul']
  · obtain ⟨g, x, y, z⟩ := three a b (a + b)
    change ρ _ = ρ _ + ρ _; rw [eq g x, eq g y, eq g z, ← smul_add, ← map_add, ← map_add]; congr 3; simp
  · obtain ⟨g, x, o⟩ := mv X (P.Γ a)
    have k := s.keeps (P.Γ_smul g a ▸ i.perm g)
    rw [← P.Γ_smul] at o
    rw [← (perm g).le_iff]; simp only [map_turn, Lax.comp_apply, ← Q.ψ_perm, ← s.φ_perm, ← P.Γ_smul]
    rw [← s.graph, ← kept_iff] at k
    rw [← Q.off (s.on x), ← Q.off (s.on o), ← map_turn, Q.b.le_iff, ← s.graph, ← SubquotientOperators.graph_op_diag S (st o), ← kept_iff]
    intro y m; obtain ⟨t, h, rfl⟩ := S.mem_induce.1 m
    exact S.mem_induce.2 ⟨fun i => ⟨_, (st o).1 _ (t i).2⟩, mem_left.2 fun b => k _ (mem_left.1 h b), by simp [SubquotientOperators.cls_eq]⟩
  obtain ⟨g, f, off⟩ := Site.exists_move_off P.countable v c d
  have u : Disjoint P.U (g '' V) := disjoint_left.2 fun x m ⟨y, n, e⟩ => disjoint_left.1 k m (g.injective (e.trans (f x m).symm) ▸ n)
  obtain ⟨C, m, good⟩ := s.good (c.union (v.image g)) (d.union_right u)
  obtain ⟨t, b⟩ := gen C fun _ _ _ o => m (On.inl o)
  have o t : On Hᶜ (P.Γ (P.a t)) := On.compl (P.on_a t) d.symm
  have : Good P.c (fun t => S.lax (s.φ (P.Γ (P.a t)))) (SubquotientOperators.cls S C t b) := fun _ _ X Y x y c n => nonpos_of_mul_nonpos_right (by
    convert good x y c n using 1
    rw [Finset.mul_sum]; congr! 1 with t
    beta_reduce; rw [mul_left_comm, ← s.graph, ← SubquotientOperators.graph_op_diag S (st (o t)), SubquotientOperators.excess_turn₃, turn_eq_image]; congr 3; ext; simp) S.size_pos
  have fix t : perm g⁻¹ (P.Γ (P.a t)) = P.Γ (P.a t) := On.fixed (P.on_a t) fun x m => Perm.inv_eq_iff_eq.2 (f x m).symm
  refine ⟨((SubquotientOperators.cls S C t b).image Q.b.toHom).image (perm g⁻¹).toHom, ?_,
    by simpa only [Q.off (s.on (o _)), ← Q.ψ_perm, ← s.φ_perm, Lax.comp_apply, fix] using (this.image Q.b).image (perm g⁻¹)⟩
  refine fun _ _ X x => ⟨_, ⟨S.lax (s.φ (perm g X)), ?_, rfl⟩, ?_⟩
  · have := m (On.inr (On.image x g)); change C _; rw [S.lax_apply, S.lift_induce]; in_class
  · rw [Q.off (s.on (On.compl (On.image x g) off))]; simp [s.φ_perm, Q.ψ_perm]

def Splits (w : Bool → ℝ) (t : Bool → FlatModuleStage P) : Prop := (∀ b, 0 < w b) ∧
  ∀ ⦃μ κ : Type⦄ [Finite μ] [Finite κ] (f : Mat μ κ) (X), 0 ≤ ∑ b, w b * (rk (((t b).φ X).comap f) - rk ((s.φ X).comap f))

def Pure : Prop := ∀ (ι α : Type) [Finite ι] [Finite α] (A : SteinbergRankThree.Bundles.DeFinettiTheory.Formula M ι) (B : SteinbergRankThree.Bundles.DeFinettiTheory.Formula M α),
  Indep A.X B.X → rk ((A.eval s.φ).tens (B.eval s.φ)) = rk (A.eval s.φ) * rk (B.eval s.φ)

theorem pure_of_splits (h : ∀ w t, s.Splits w t → ∀ (b) {μ κ : Type} [Finite μ] [Finite κ] (f : Mat μ κ) (X), rk (((t b).φ X).comap f) = rk ((s.φ X).comap f)) :
    s.Pure := by
  intro ι α _ _ A B i
  obtain ⟨V, H, v, c, k, a, o⟩ := i.exists_countable
  wlog d : Disjoint P.U H generalizing A B V H
  · obtain ⟨g, d⟩ := Site.exists_disjoint c P.countable
    have := this ⟨perm g A.X, A.f, A.p⟩ ⟨perm g B.X, B.f, B.p⟩ (i.perm g) _ _ (v.image g) (c.image g) ((disjoint_image_iff g.injective).2 k)
      (On.image a g) (On.image o g) d
    rw [← (perm g).rk_eq, ← (perm g).rk_eq (A.eval _), ← (perm g).rk_eq (B.eval _)]
    simpa [-Emb.rk_eq, SteinbergRankThree.Bundles.DeFinettiTheory.Formula.eval, s.φ_perm, Lin.Sub.tens] using this
  by_cases proper : ⊥ < B.eval s.φ ∧ B.eval s.φ < ⊤; swap; exact SteinbergRankThree.Bundles.DeFinettiTheory.free_of_not proper
  obtain ⟨e, r, fix⟩ := Nullstellensatz.Correction.exists_embedding v c k
  choose t q using fun b => s.exists_piece c d (piece proper b) fun C m => by
    have := m o; cases b <;> constructor <;> simp only [piece, SteinbergRankThree.Bundles.DeFinettiTheory.Formula.eval] <;> in_class
  have split : s.Splits (fun b => (piece proper b).size) t := ⟨fun _ => Subquot.size_pos _, fun μ κ _ _ f X => by
    obtain ⟨g, x⟩ := exists_on_compl c X
    have l b := mul_le_mul_of_nonneg_left (rk_mono ((piece proper b).lax.comap_le (s.φ (perm g X)) f)) (piece proper b).size_pos.le
    simp only [← s.state.symm f g X, ← (t _).state.symm f g X, q _ f x, Fintype.sum_bool]
    have a := l true; have b := l false
    simp only [SteinbergRankThree.Bundles.DeFinettiTheory.size_sub, SteinbergRankThree.Bundles.DeFinettiTheory.size_quot, SteinbergRankThree.Bundles.DeFinettiTheory.rk_sub, SteinbergRankThree.Bundles.DeFinettiTheory.rk_quot] at a b ⊢
    linarith⟩
  have := SteinbergRankThree.Bundles.DeFinettiTheory.free_eval proper (φ := s.φ.comp (move e).toLax) (fun b _ _ _ _ f X =>
    (q b f (r ▸ on_move e X)).symm.trans ((h _ _ split b f _))) A
  simpa only [SteinbergRankThree.Bundles.DeFinettiTheory.Formula.eval, SteinbergRankThree.Bundles.DeFinettiTheory.Free, Lax.comp_apply, move_eq (g := 1) a fun s m => (fix s m).symm, perm_one] using this

omit [Complete K] [Maass.IsRich K] in
theorem pure_of_tendsto {I : Type} {𝒰 : Ultrafilter I} {u : I → FlatModuleStage P} (t : Tendsto u 𝒰 (𝓝 s)) (p : ∀ i, (u i).Pure) : s.Pure := by
  intro ι α _ _ A B d
  let v (o : Option I) := o.elim s u
  let φ (o) := (v o).φ
  obtain ⟨C, e⟩ := (SteinbergRankThree.Bundles.DeFinettiTheory.formulas φ).tens (SteinbergRankThree.Bundles.DeFinettiTheory.formulas_eval φ A) (SteinbergRankThree.Bundles.DeFinettiTheory.formulas_eval φ B)
  have l {ι : Type} [Finite ι] (A : SteinbergRankThree.Bundles.DeFinettiTheory.Formula M ι) := ((continuous_eval A).tendsto s).comp t
  have r o : rk (C.eval (v o).φ) = rk ((A.eval (v o).φ).tens (B.eval (v o).φ)) := congrArg _ (e o)
  exact (r none).symm.trans (tendsto_nhds_unique ((l C).congr fun i => (r (some i)).trans (p i ι α A B d)) ((l A).mul (l B)))

omit [Complete K] [Maass.IsRich K] in
theorem norm_eq (a) : ‖s.ρ a‖ = 1 - rk ((s.φ (P.Γ a)).comap .inl) := by rw [← s.graph]; exact ((s.ρ a).rk_ker ▸ sub_sub_cancel ..).symm

theorem exists_pure {γ : Type} (u : Finset γ) (w : γ → ℝ) (p : 0 ≤ w) (a : γ → R) :
    ∃ t : FlatModuleStage P, t.Pure ∧ ∑ x ∈ u, w x * ‖t.ρ (a x)‖ ≤ ∑ x ∈ u, w x * ‖s.ρ (a x)‖ := by
  let 𝓕 := {F : Set (FlatModuleStage P) | IsClosed F ∧ F.Nonempty ∧ ∀ s ∈ F, ∀ w t, s.Splits w t → ∀ b, t b ∈ F}
  have top {F} (m : F ∈ 𝓕) (f : FlatModuleStage P → ℝ) (c : Continuous f) (r : ∀ (s : FlatModuleStage P) w t, s.Splits w t → 0 ≤ ∑ b, w b * (f (t b) - f s)) :
      {s ∈ F | ∀ t ∈ F, f t ≤ f s} ∈ 𝓕 := by
    refine ⟨m.1.inter (show IsClosed {s | ∀ t ∈ F, f t ≤ f s} by simpa only [ofPred_forall] using isClosed_biInter fun _ _ => isClosed_le continuous_const c),
      m.1.isCompact.exists_isMaxOn m.2.1 c.continuousOn, fun s ⟨k, l⟩ w t h b => ⟨m.2.2 s k w t h b, fun u n => (l u n).trans ?_⟩⟩
    have e b := l _ (m.2.2 s k w t h b)
    have := r s w t h; rw [Fintype.sum_bool] at this
    cases b <;> nlinarith [e true, e false, h.1 true, h.1 false]
  obtain ⟨F, l, m⟩ := zorn_superset_nonempty 𝓕 (fun C c ch ne => by
    have := ne.to_subtype
    exact ⟨⋂₀ C, ⟨isClosed_sInter fun _ m => (c m).1, IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed 
      (fun a x b y => (ch.total x y).elim (⟨a, x, le_rfl, ·⟩) (⟨b, y, ·, le_rfl⟩))
      (fun _ m => (c m).2.1) (fun _ m => (c m).1.isCompact) fun _ m => (c m).1, fun s k w t h b F m => (c m).2.2 s (k F m) w t h b⟩, fun _ => sInter_subset_of_mem⟩) _
    (top (F := univ) ⟨isClosed_univ, ⟨s, trivial⟩, by simp⟩ (fun t => ∑ x ∈ u, w x * rk ((t.φ (P.Γ (a x))).comap .inl)) (by fun_prop) fun s v t h => by
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← mul_sub, mul_left_comm (v _)]
      rw [Finset.sum_comm]; exact Finset.sum_nonneg fun x _ => by rw [← Finset.mul_sum]; exact mul_nonneg (p x) (h.2 .inl _))
  obtain ⟨t, k⟩ := m.1.2.1
  refine ⟨t, t.pure_of_splits fun v u h b _ _ _ _ f X => ?_, by simpa only [norm_eq, mul_sub, Finset.sum_sub_distrib, sub_le_sub_iff_left] using (l k).2 s trivial⟩
  have l := m.2 (top m.1 _ (continuous_comap f X) fun s w t h => h.2 f X) fun _ => And.left
  have n := m.1.2.2 t k v u h b
  exact ((l k).2 _ n).antisymm ((l n).2 _ k)

end FlatModuleStage

end SteinbergForms.Descent
