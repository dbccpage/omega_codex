import Gln.GaussianModel.SteinbergForms.Descent.Classes.PairingRankLimit
import Gln.GaussianModel.SteinbergForms.Descent.Classes.GramMatrices
import Gln.GaussianModel.SteinbergForms.Variety.Extension.Ultraproduct
import Gln.GaussianModel.SteinbergForms.Model.AbstractVariety

noncomputable section
namespace SteinbergForms.Cyc
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Variety
open Nullstellensatz (FlatExt toFin finMat toFin_inf toFin_map toFin_comap)

set_option linter.unusedSectionVars false

variable {Ω K K' N : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P Q I α : Type} [MulAction G P] [MulAction G Q] {S : Variety Ω G P} [S.Smooth]
  {F : S.Ground} [Tensor K] [Complete K] [IsRich K] [Tensor K'] [Tensor N] [Complete N] [IsRich N] {j : PartialFieldEmb F.const K} {e : G → ℝ} {v : ℝ} {U V : Set Site}

theorem _root_.SteinbergForms.Functions.Framed.flatExt_incl {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Ω : Lin} [Tensor E] [Complete E] [Tensor Ω] [Complete Ω] [IsRich Ω]
    {𝓕 : Functions G Φ E Ω} (𝓜 : 𝓕.Framed) : FlatExt 𝓜.v.const.incl := by
  obtain ⟨l, f⟩ := 𝓜.v.flatOver
  obtain ⟨σ, e⟩ := 𝓜.v.field.incl.exists_lift (.id Ω) fun _ _ _ => by simp [𝓜.field_eq.ge trivial]
  exact .of_comp σ (by convert f; exact SitedFieldEmbedding.ext fun _ _ X => 𝓜.v.field.incl.eq_iff.1 (by simp [e]))

theorem exists_ext (flat : FlatExt F.const.incl) (j : PartialFieldEmb F.const K) : ∃ (N : Lin) (_ : Tensor N) (_ : Complete N) (_ : IsRich N) (X : Variety N G P) (x : S.Ext X)
    (i : SitedFieldEmbedding K N), X.frames = x.frame '' S.frames ∧ Agrees j i (x.emb.toPartialFieldEmb _) := by
  obtain ⟨N, _, _, _, l, i, c, -⟩ := SteinbergRankThree.Descent.exists_amalgam flat j.toSitedFieldEmbedding
  obtain ⟨X, x, rfl, -, -, f, -⟩ := S.exists_map l
  exact ⟨N, _, _, ‹_›, X, x, i, f, fun _ _ A a => by obtain ⟨A, rfl⟩ := F.const.exists_incl a; exact (Nullstellensatz.fEmb_congr c A).symm⟩

abbrev overOf {X : Variety N G Q} {F' : X.Ground} (f : F.Hom F') (l : X.Like S) {i : SitedFieldEmbedding K N} (a : Agrees j i f.emb) : F.Over j :=
  have le : f.emb.range ≤ i.range := f.emb.range_le.2 fun _ _ _ c => ⟨_, trivial, a c⟩
  ⟨N, Q, X, (f.image l.bound_eq.ge).enlarge i.range le i.rich_range, i, f.codRestrict _ le le_rfl, l, rfl, fun c => (a c).symm⟩

theorem isBundle_ultralimit (flat : FlatExt F.const.incl) (𝒰 : Ultrafilter ℕ) {j : ℕ → PartialFieldEmb F.const K} {y : Cyc K' F} {Y : ℕ → K.Sub Unit}
    (b : ∀ n, (y.at' (Y n)).IsBundle (j n) v) : ∃ v, (y.at' (ulim 𝒰 Y)).IsBundle (.ulim 𝒰 j) v := by
  choose N _ _ _ X x i fr a using fun n => exists_ext flat (j n)
  let R (n) := overOf ((x n).toHom F) ((x n).target_like (fr n).le) (a n)
  have l (n) := (x n).limitOf (all := False) (fr n).le
  have one (_ : ℕ) : (1 : Width).Pos := fun _ => one_pos
  have (T) (m : T ∈ F.frames) : ∃ W : Frame (FieldUltraproduct 𝒰 N) G (ℕ → P), Frame.IsLim 1 (fun n => (x n).frame T) W ∧ W.width = T.width ∧ W.sites = T.sites :=
    Frame.exists_isLim 𝒰 T.width_pos (fun n => by simp [(x n).width_eq (F.subset m)]) T.countable (fun n => ((x n).sites_eq (F.subset m)).le)
      (r := rk T.space) (by rw [T.rk_space]; exact mul_pos T.unit_pos (G.vol_pos T.width_pos)) (.of_forall fun n => by rw [(x n).space_eq (F.subset m), Emb.rk_eq])
  have ne : Nonempty (Frame (FieldUltraproduct 𝒰 N) G (ℕ → P)) := (F.exists_frame (one 0)).elim fun T m => (this T m.1).nonempty
  choose! W lim w s using this
  have tr {T} (m : T ∈ F.frames) (g) : W (T.translate g) = (W T).translate g :=
    (lim _ (F.translate_mem m g)).unique (by simpa only [Ext.frame_translate _ (F.subset m)] using (lim T m).translate g) (by simp [s _ m, s _ (F.translate_mem m g)])
  have mv {T} (m : T ∈ F.frames) (g) : W (T.move g) = (W T).move g :=
    (lim _ (F.move_mem m g)).unique (by simpa only [Ext.frame_move _ (F.subset m)] using (lim T m).move g) (by simp [s _ m, s _ (F.move_mem m g)])
  have sub : W '' F.frames ⊆ limits 𝒰 1 X := Set.image_subset_iff.2 fun T m => ⟨_, fun n => (x n).mem (F.subset m), lim T m⟩
  obtain ⟨X', bd, nh, eq⟩ := exists_of_limits l one sub (fun p => (F.exists_frame p).elim fun T m => ⟨_, ⟨T, m.1, rfl⟩, (w T m.1).trans m.2⟩)
    (by rintro _ ⟨T, m, rfl⟩ g; exact ⟨_, F.translate_mem m g, tr m g⟩) (by rintro _ ⟨T, m, rfl⟩ g; exact ⟨_, F.move_mem m g, mv m g⟩)
  let f : F.Hom X'.ground := ⟨(SitedFieldEmbedding.ulim 𝒰 fun n => (x n).emb).toPartialFieldEmb _, W, fun _ => trivial, fun m => eq.ge ⟨_, m, rfl⟩, fun m => by simp [w _ m], s _, tr, mv,
    fun m => by simp [(lim _ m).space, Ext.space_eq _ (F.subset m)], fun m m' d p q => by
      rw [Scaling.one_app, (lim _ m).D_eq l (lim _ m') (fun n => (x n).mem p.mem) (fun n => (x n).mem q.mem) (by rwa [s _ m, s _ m']) (w _ m ▸ p.wide) (w _ m' ▸ q.wide)]
      simp [Ext.D_eq _ p.mem q.mem d]⟩
  let R' := overOf (j := .ulim 𝒰 j) (i := .uprod 𝒰 i) f (f.target_like bd nh eq.le) fun _ _ A c => by simp [f, a _ c]
  have : ∀ n, (X n).Smooth := fun n => (R n).like.smooth
  have : X'.Smooth := R'.like.smooth
  refine (Sheaf.IsLim.isBundle (V := X) (V' := X') (B := fun n => (R n).sheaf (y.at' (Y n))) (B' := R'.sheaf (y.at' (ulim 𝒰 Y))) (K := fun n => (R n).ground)
    (K' := R'.ground) ⟨fun _ => lim _ y.mem, fun _ => rfl, inferInstance, SitedFieldEmbedding.uprod_ultralimit i Y⟩
    ⟨fun n => (x n).bound_eq.trans bd.symm, fun n => (x n).nhd_eq.trans nh.symm, SitedFieldEmbedding.range_uprod i, ?_, fun m m' h k d p q => ?_⟩ (fun _ => R'.hom.mem y.mem)
    (by first | exact .of_forall fun n => (b n).sheaf (R n) | exact fun n => (b n).sheaf (R n))).imp fun _ b => ⟨R', b⟩
  · rintro _ ⟨T, m, rfl⟩; exact ⟨_, fun n => (R n).hom.mem m, lim T m⟩
  simpa using h.D_eq l k (fun n => (R n).ground.subset (m n)) (fun n => (R n).ground.subset (m' n)) d (bd ▸ p.wide) (bd ▸ q.wide)

theorem tendsto_pair (n : Integrable e) (𝒰 : Ultrafilter ℕ) {j : ℕ → PartialFieldEmb F.const K} {y z : Cyc K' F} {Y Z : ℕ → K.Sub Unit}
    (b : ∀ n, (y.at' (Y n)).IsBundle (j n) v) (c : ∀ n, (z.at' (Z n)).IsBundle (j n) v) (b' : (y.at' (ulim 𝒰 Y)).IsBundle (.ulim 𝒰 j) v)
    (c' : (z.at' (ulim 𝒰 Z)).IsBundle (.ulim 𝒰 j) v) :
    Tendsto (fun n => pair (j n) e (y.at' (Y n)) (z.at' (Z n))) 𝒰 (𝓝 (pair (.ulim 𝒰 j) e (y.at' (ulim 𝒰 Y)) (z.at' (ulim 𝒰 Z)))) := by
  choose U u p using fun n => (b n).exists_valid; choose V k q using fun n => (c n).exists_valid
  replace p (n) := (p n).mono (Set.subset_iUnion U n); replace q (n) := (q n).mono (Set.subset_iUnion V n)
  obtain ⟨s, -, d⟩ := exists_perm_disjoint Set.countable_empty (Set.countable_iUnion k) (Set.countable_iUnion u) (Set.disjoint_empty _)
  replace q (n) : ((z.at' (Z n)).move s).Valid (s '' ⋃ n, V n) := ⟨((c n).move s).fits, Set.image_mono (q n).sites, On.image (q n).on s⟩
  obtain ⟨t⟩ := exists_test F (width G v) ((Set.countable_iUnion u).union ((Set.countable_iUnion k).image s))
  have := t.tendsto_integral n _ (q 0) (fun i => ((c 0).move s).root (t.wide i) Set.subset_union_right) (p 0) (fun i => (b 0).root (t.wide i) Set.subset_union_left)
    𝒰 j Y (Z := fun n => perm s (Z n)) fun n => (q n).on
  rw [ultralimit_perm] at this
  rw [← pair_move s, b'.pair_eq_test (c'.move s) ((p 0).at' (on_ultralimit (.of_forall fun n => (p n).on)))
    ((q 0).at' (X := perm s (ulim 𝒰 Z)) (ultralimit_perm (𝒰 := 𝒰) Z s ▸ on_ultralimit (.of_forall fun n => (q n).on))) d t]
  exact this.congr fun n => ((b n).pair_eq_test ((c n).move s) (p n) (q n) d t).symm.trans (pair_move s)

inductive Word (d : ℕ → ℕ) : ℕ → Type
  | var {n} (k) : d k = n → Word d n
  | top (n) : Word d n
  | inf {n} : Word d n → Word d n → Word d n
  | map {m n} : Mat (Fin m) (Fin n) → Word d m → Word d n
  | comap {m n} : Mat (Fin m) (Fin n) → Word d n → Word d m
  deriving Countable

@[simp] def Word.eval {d} {L : Lin} (X : ∀ k, L.Sub (Fin (d k))) : ∀ {n}, Word d n → L.Sub (Fin n)
  | _, var k rfl => X k
  | _, top _ => ⊤
  | _, inf a b => a.eval X ⊓ b.eval X
  | _, map f a => (a.eval X).map f
  | _, comap f a => (a.eval X).comap f

theorem exists_subsequence (𝒰 : Ultrafilter I) {d : ℕ → ℕ} (X : ∀ k, I → K.Sub (Fin (d k))) (_ : ∀ k, HasLim (X k)) : ∃ l : Filter I, l.IsCountablyGenerated ∧ 𝒰 ≤ l ∧
    ∀ (𝒱 : Ultrafilter ℕ) f, Tendsto f 𝒱 l → ∃ (C : _) (σ : PartialRankEmbedding C (FieldUltrapower 𝒱 K)), ∀ k, C (ulim 𝒰 (X k)) ∧ σ (ulim 𝒰 (X k)) = ulim 𝒱 fun n => X k (f n) := by
  have lim {I : Type} (𝒰 : Ultrafilter I) (X : ∀ k, I → K.Sub (Fin (d k))) [∀ k, HasLim (X k)] {n} (a : Word d n) :
      Tendsto (fun i => rk (a.eval (X · i))) 𝒰 (𝓝 (rk (a.eval fun k => ulim 𝒰 (X k)))) := by
    obtain ⟨_, e⟩ : ∃ _ : HasLim fun i => a.eval (X · i), ulim 𝒰 (fun i => a.eval (X · i)) = a.eval fun k => ulim 𝒰 (X k) := by
      induction a <;> subst_vars <;> (try casesm* ∃ _, _) <;> dsimp only [Word.eval] <;> exact ⟨inferInstance, by simp [*]⟩
    exact e ▸ tendsto_rk_ultralimit ..
  refine ⟨⨅ a : Σ n, Word d n, comap (fun i => rk (a.2.eval (X · i))) (𝓝 (rk (a.2.eval fun k => ulim 𝒰 (X k)))), inferInstance,
    le_iInf fun a => (lim 𝒰 X a.2).le_comap, fun 𝒱 f t => ?_⟩
  let m : Matching (FieldUltrapower 𝒰 K) (FieldUltrapower 𝒱 K) :=
    { Rel A B := ∃ a : Word d _, (a.eval fun k => ulim 𝒰 (X k)) = toFin A ∧ (a.eval fun k => ulim 𝒱 fun n => X k (f n)) = toFin B
      top := ⟨.top _, rfl, rfl⟩
      inf := fun ⟨e, a⟩ ⟨e', b⟩ => ⟨e.inf e', by simp [toFin_inf, a, b]⟩
      map f _ _ := fun ⟨e, a⟩ => ⟨e.map (finMat f), by simp [toFin_map, a]⟩
      comap f _ _ := fun ⟨e, a⟩ => ⟨e.comap (finMat f), by simp [toFin_comap, a]⟩
      rk_eq := fun ⟨a, e⟩ => by simpa [e] using tendsto_nhds_unique (lim 𝒱 (fun k n => X k (f n)) a) (tendsto_comap_iff.1 (tendsto_iInf.1 t ⟨_, a⟩) :) }
  obtain ⟨σ, h⟩ := m.exists_pEmb le_rfl
  have (k : ℕ) : m.Rel (ulim 𝒰 (X k)) (ulim 𝒱 fun n => X k (f n)) := ⟨.comap (.pull (Finite.equivFin _)) (.var k rfl), rfl, rfl⟩
  exact ⟨_, σ, fun k => ⟨⟨_, this k⟩, h (this k)⟩⟩

theorem IsBundle.exists_filter {𝒰 : Ultrafilter I} {y : Cyc K' F} {Y : I → K.Sub Unit} [HasLim Y] (b : (y.at' (ulim 𝒰 Y)).IsBundle ((udiag 𝒰 K).compPartialFieldEmb j) v) :
    ∃ l : Filter I, l.IsCountablyGenerated ∧ 𝒰 ≤ l ∧
      ∀ (𝒱 : Ultrafilter ℕ) f, Tendsto f 𝒱 l → (y.at' (ulim 𝒱 fun n => Y (f n))).IsBundle ((udiag 𝒱 K).compPartialFieldEmb j) (size G Unit v) := by
  obtain ⟨p, h⟩ := exists_marks b.eventually
  have (p : Mark (FieldUltrapower 𝒰 K)) : ∃ X, HasLim X ∧ (∀ i, On p.offᶜ (X i)) ∧ ulim 𝒰 X = p.sub ∧ ∀ A, udiag 𝒰 K A = p.sub → X = fun _ => A := by
    by_cases c : ∃ A, udiag 𝒰 K A = p.sub
    · obtain ⟨A, e⟩ := c
      exact ⟨fun _ => A, inferInstance, fun _ => (udiag 𝒰 K).on_iff.1 (e ▸ p.on), by simp [← e]⟩
    · exact (exists_ultralimit_on p.on).imp fun X h => ⟨h.1, h.2.1, h.2.2, fun A e => (c ⟨A, e⟩).elim⟩
  choose X lim o x c using fun k => this (p k)
  let d (k : ℕ) : ℕ := Nat.casesOn (motive := fun _ => ℕ) k (Nat.card Unit) fun k => (p k).n
  let X' (k : ℕ) : I → K.Sub (Fin (d k)) := k.casesOn (fun i => toFin (Y i)) X
  have : ∀ k : ℕ, @HasLim I (Fin (d k)) (Finite.of_fintype _) (fun _ => K) _ (X' k) := by rintro (_ | k); exacts [HasLim.reindex (X := Y) _, lim k]
  obtain ⟨l, count, le, k⟩ := exists_subsequence 𝒰 X' this
  refine ⟨l, count, le, fun 𝒱 f t => ?_⟩
  obtain ⟨C, σ, s⟩ := k 𝒱 f t
  obtain ⟨R⟩ : Nonempty (F.Over ((udiag 𝒱 K).compPartialFieldEmb j)) := inferInstance
  have z : C (toFin (ulim 𝒰 Y)) ∧ σ (toFin (ulim 𝒰 Y)) = toFin (ulim 𝒱 fun n => Y (f n)) := by simp only [toFin, ← ultralimit_reindex]; exact s 0
  rw [← Nullstellensatz.toFin_inj.1 ((σ.map_reindex _ ((Nullstellensatz.mem_toFin _).1 z.1)).symm.trans z.2)]
  refine ⟨R, h ⟨R, σ⟩ fun k => ?_⟩
  have z : C (p k).sub ∧ σ (p k).sub = ulim 𝒱 fun n => X k (f n) := x k ▸ s (k + 1)
  exact ⟨z.1, z.2 ▸ on_ultralimit (.of_forall fun _ => o ..), fun A _ e => z.2.trans (by rw [c k _ e]; exact ulim_const_eq_ultrapowerDiagonal _)⟩

theorem Bundles.exists_sequence [Finite α] (n : Integrable e) {𝒰 : Ultrafilter I} {y : α → Cyc (FieldUltrapower 𝒰 K) F} (b : Bundles ((udiag 𝒰 K).compPartialFieldEmb j) y)
    {𝒱 : Ultrafilter ℕ} (le : (𝒱 : Filter ℕ) ≤ atTop) : ∃ z : α → Cyc (FieldUltrapower 𝒱 K) F, (∀ a, (z a).cell = (y a).cell) ∧ Bundles ((udiag 𝒱 K).compPartialFieldEmb j) z ∧
      gram ((udiag 𝒱 K).compPartialFieldEmb j) e z z = gram ((udiag 𝒰 K).compPartialFieldEmb j) e y y := by
  obtain ⟨v, b⟩ := b.eventually.exists
  choose U u p using fun a => (b a).exists_valid
  choose Y _ o eq using fun a => exists_ultralimit_on (p a).on
  have same (a) : (y a).at' (ulim 𝒰 (Y a)) = y a := by rw [eq]; rfl
  choose l _ le' h using fun a => IsBundle.exists_filter ((same a).symm ▸ b a)
  replace b (a) := (b a).mono (le_size (G := G) (ι := Unit))
  have (a c : α) : ∃ φ : I → ℝ, ∀ {J : Type} (𝒲 : Ultrafilter J) (f : J → I), (∀ a, ((y a).at' (ulim 𝒲 fun n => Y a (f n))).IsBundle ((udiag 𝒲 K).compPartialFieldEmb j) (size G Unit v)) →
      Tendsto (φ ∘ f) 𝒲 (𝓝 (pair ((udiag 𝒲 K).compPartialFieldEmb j) e ((y a).at' (ulim 𝒲 fun n => Y a (f n))) ((y c).at' (ulim 𝒲 fun n => Y c (f n))))) := by
    obtain ⟨s, -, d⟩ := exists_perm_disjoint Set.countable_empty (u c) (u a) (Set.disjoint_empty _)
    have q : ((y c).move s).Valid (s '' U c) := ⟨((b c).move s).fits, Set.image_mono (p c).sites, On.image (p c).on s⟩
    obtain ⟨t⟩ := exists_test F (width G (size G Unit v)) ((u a).union ((u c).image s))
    refine ⟨fun i => ∫ g, e g * t.euler j ((y a).at' (Y a i)) (((y c).move s).at' (perm s (Y c i))) g, fun 𝒲 f k => ?_⟩
    have (a : α) := HasLim.comp (Y a) f
    have := t.tendsto_integral n _ q (fun i => ((b c).move s).root (t.wide i) Set.subset_union_right) (p a) (fun i => (b a).root (t.wide i) Set.subset_union_left)
      𝒲 (fun _ => j) (fun n => Y a (f n)) (Z := fun n => perm s (Y c (f n))) fun _ => On.image (o ..) s
    rw [ultralimit_perm] at this
    rwa [← pair_move s, (k a).pair_eq_test ((k c).move s) ((p a).at' (on_ultralimit (.of_forall fun _ => o ..))) (q.at' (On.image (on_ultralimit (.of_forall fun _ => o ..)) s)) d t]
  choose φ t using this
  have t₀ (a c) := t a c 𝒰 id fun a => (same a).symm ▸ b a
  simp only [id, same] at t₀
  let L := (⨅ a, l a) ⊓ ⨅ (a) (c), comap (φ a c) (𝓝 (pair ((udiag 𝒰 K).compPartialFieldEmb j) e (y a) (y c)))
  have : L.NeBot := 𝒰.neBot.mono (le_inf (le_iInf le') (le_iInf₂ fun a c => (t₀ a c).le_comap))
  obtain ⟨f, m⟩ := L.exists_seq_tendsto
  replace m := m.mono_left le
  simp only [L, tendsto_inf, tendsto_iInf, tendsto_comap_iff] at m
  exact ⟨fun a => (y a).at' _, fun _ => rfl, fun a => ⟨_, h a 𝒱 f (m.1 a)⟩, Matrix.ext fun a c => tendsto_nhds_unique (t a c 𝒱 f fun a => h a 𝒱 f (m.1 a)) (m.2 a c)⟩

end SteinbergForms.Cyc
