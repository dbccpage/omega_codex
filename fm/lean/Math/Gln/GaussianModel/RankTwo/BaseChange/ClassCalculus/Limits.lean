import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.SubsheafClassRules
import Gln.GaussianModel.RankTwo.BaseChange.Functoriality
import Gln.GaussianModel.RankTwo.TameSystems.Perturbation.ClassSemicontinuity

noncomputable section
namespace RankTwoForms.Surf
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {E k k' : Lin} [Tensor E] [Tensor k] [Tensor k'] [Complete E] [Complete k] [Complete k'] {S : Surf E} {ι : Type} [Finite ι] {Y : (Fun E).Sub ι} {α : S.SystemClass₂} {C v : ℝ}

private theorem eq_bot {L : Lin} [IsEmpty ι] (Y : L.Sub ι) : Y = ⊥ := le_bot_iff.1 fun _ _ => mem_bot.2 (Subsingleton.elim ..)

private theorem const_map {T : Surf k} (f : SitedFieldEmbedding E k) (c : S.V.const Y) : T.V.const (Fun.map f Y) := by simpa using const_point (T' := T) f.toPoint c

theorem IsChange.subsheaf {T : Surf k} {f} (h : S.IsChange T f) (y : S.V.Subsheaf Y) : T.V.Subsheaf (Fun.map f Y) :=
  h.toChange_apply Y ▸ ⟨h.toChange.field y.1, fun i => (h.toChange.bdl i y.1).2 (y.2 i)⟩

theorem IsChange.cl_poles {T : Surf k} {f} (h : S.IsChange T f) (y : S.V.Subsheaf Y) : h.cl (S.poles Y) = T.poles (Fun.map f Y) := by
  cases isEmpty_or_nonempty ι
  · simp [poles_of_isEmpty]
  obtain ⟨Φ, p, c, i⟩ := S.V.exists_indep_packing ι Y
  have a := Class.pack _ (subsheaf_const c) y
  rw [Chern.poles_eq p c y i, Chern.poles_eq (p.hom (Fun.map f).toHom) (const_map f c) (h.subsheaf y) (((Fun.map f).toPoint.toPPoint ⊤).indep trivial trivial i),
    ← Hom.map_pack]
  generalize pack Φ Y = A at a
  obtain z | z := (exc_nonneg ⊤ A).eq_or_lt
  · simp [chern, top_unique (excess_eq_zero₂.1 z.symm)]
  · simp [chern, h.cl_cls (fixed_sys.2 ⟨Class.top _, a.1, z, by simpa⟩), Sys.map_sys]

section Below
variable {J : Type*} {K : J → Lin} [∀ j, Tensor (K j)] [∀ j, Complete (K j)] {𝒰 : Ultrafilter J} {T : ∀ j, Surf (K j)} {U : Surf k} {g : SitedFieldEmbedding E k} {f : ∀ j, SitedFieldEmbedding E (K j)}
  (u : S.IsChange U g) (t : ∀ j, S.IsChange (T j) (f j)) (M : Submonoid (Sys (Fun k) × ∀ j, Sys (Fun (K j)))) (h : ∀ p ∈ M, U.Below p.1 𝒰 T p.2)
  (old : ∀ P, S.Fixed P → (Fun.sys g.toPoint P, fun j => Fun.sys (f j).toPoint P) ∈ M) {a : Fin 2 → ℝ}
include h old

private theorem chern_below {A : (Fun k).Sub Unit} {B : ∀ j, (Fun (K j)).Sub Unit} (r : Tendsto (fun j => exc ⊤ (B j)) 𝒰 (𝓝 (exc ⊤ A)))
    (m : 0 < exc ⊤ A → (sys ⊤ A, fun j => sys ⊤ (B j)) ∈ M) (b : ∀ᶠ j in 𝒰, ((T j).chern (B j)).1 ≤ a) : U.V.Subsheaf A ∧ (U.chern A).1 ≤ a ∧
      ∀ α v, Nef α → (∀ᶠ j in 𝒰, dot ((t j).cl α) ((T j).chern (B j)) ≤ v) → dot (u.cl α) (U.chern A) ≤ v := by
  obtain z | p := (exc_nonneg ⊤ A).eq_or_lt
  · rw [top_unique (excess_eq_zero₂.1 z.symm), Chern.const U.V.const.top]
    exact ⟨Class.top _, b.exists.elim fun _ => le_trans (nef_chern _).fst_nonneg, fun α v n l => l.exists.elim fun j l =>
      (dot_zero_right _).trans_le ((((t j).nef n).dot_nonneg (nef_chern _)).trans l)⟩
  have key {x : J → ℝ} {c ε} (l : ∀ᶠ j in 𝒰, exc ⊤ (B j) * x j ≤ c) (e : 0 < ε) : ∀ᶠ j in 𝒰, x j ≤ c / exc ⊤ A + ε := by
    filter_upwards [l, r.eventually_const_lt p, ((tendsto_const_nhds (x := c)).div r p.ne').eventually_le_const (lt_add_of_pos_right _ e)] with j l p
    exact ((le_div_iff₀' p).2 l).trans
  have d {ε} (e : 0 < ε) := eventually_all.2 fun i => key (x := fun j => ((T j).cls (sys ⊤ (B j))).1 i) (b.mono fun _ l => by simpa [chern_eq] using l i) e
  have deg : (U.chern A).1 ≤ a := fun i => chern_eq (S := U) A ▸ (le_div_iff₀' p).1 (le_of_forall_pos_le_add fun ε e => ((h _ (m p)).degrees_le (d e)).2 i)
  refine ⟨by simpa using (fixed_sys.1 ((h _ (m p)).degrees_le (d one_pos)).1).2.2.2, deg, fun α v n l => Degree.le_of_small (fun δ => v + 8 * δ * (a 0 + a 1)) fun δ e => ?_⟩
  obtain ⟨Z, z, near⟩ := n.exists_near e
  have err {k : Lin} [Tensor k] [Complete k] {T : Surf k} {f B} (t : S.IsChange T f) (b : (T.chern B).1 ≤ a) :
      |dot (t.cl (S.cls Z)) (T.chern B) - dot (t.cl α) (T.chern B)| ≤ 4 * (δ * (a 0 + a 1)) := by
    rw [← dot_sub_left, ← map_sub]
    refine (abs_dot_le ..).trans ?_
    gcongr
    · simpa only [Prod.norm_def, t.cl_fst, t.cl_snd, LinearIsometry.norm_map] using near.le
    · exact (nef_chern B).norm_le.trans (add_le_add (b 0) (b 1))
  suffices dot (u.cl (S.cls Z)) (U.chern A) ≤ v + 4 * (δ * (a 0 + a 1)) by linarith [(abs_le.1 (err u deg)).1]
  rw [chern_eq, dot_smul_right, ← le_div_iff₀' p, u.cl_cls z]
  refine le_of_forall_pos_le_add fun ε e => Below.dot_le (a := (S.cls Z).1) M h (m p) (old Z z) (d e)
    (.of_forall fun j => by rw [← u.cl_cls z, ← (t j).cl_cls z]; simp) (key ((b.and l).mono fun j ⟨b, l⟩ => ?_) e)
  rw [← dot_smul_right, ← chern_eq, ← (t j).cl_cls z]
  linarith [(abs_le.1 (err (t j) b)).2]

private theorem poles_below {X : (Fun k).Sub ι} {Y : ∀ j, (Fun (K j)).Sub ι} {Φ : (Fun E).Sub (ι ⊕ Unit)} (p : IsPacking Φ) (c : S.V.const Φ) (x : U.V.field X)
    (i : Indep X (Fun.map g Φ)) (i' : ∀ j, Indep (Y j) (Fun.map (f j) Φ)) (r : Tendsto (fun j => rk (Y j)) 𝒰 (𝓝 (rk X)))
    (m : (sys ⊤ (pack (Fun.map g Φ) X)).Over U.V.const U.V.field → (∀ᶠ j in 𝒰, (T j).Fixed (sys ⊤ (pack (Fun.map (f j) Φ) (Y j)))) →
      (sys ⊤ (pack (Fun.map g Φ) X), fun j => sys ⊤ (pack (Fun.map (f j) Φ) (Y j))) ∈ M)
    (b : ∀ᶠ j in 𝒰, (T j).V.Subsheaf (Y j) ∧ ((T j).poles (Y j)).1 ≤ a) : U.V.Subsheaf X ∧ (U.poles X).1 ≤ a ∧
      ∀ α v, Nef α → (∀ᶠ j in 𝒰, dot ((t j).cl α) ((T j).poles (Y j)) ≤ v) → dot (u.cl α) (U.poles X) ≤ v := by
  have := p.nonempty
  have z : (0 : ℝ) < Nat.card ι := Nat.cast_pos.2 Nat.card_pos
  have q := p.hom (Fun.map g).toHom
  have q' j := p.hom (Fun.map (f j)).toHom
  have d := const_map (T := U) g c
  have e {j} y := Chern.poles_eq (S := T j) (q' j) (const_map _ c) y (i' j)
  have lim : Tendsto (fun j => exc ⊤ (pack (Fun.map (f j) Φ) (Y j))) 𝒰 (𝓝 (exc ⊤ (pack (Fun.map g Φ) X))) := by
    simpa [excess_eq_rank_sub_rank_inf₂, q.rk_pack i, (q' _).rk_pack (i' _)] using (r.div_const (Nat.card ι)).const_sub 1
  obtain ⟨s, deg, l⟩ := chern_below (a := (Nat.card ι : ℝ)⁻¹ • a) u t M h old lim (fun p => m (Sys.over_sys.2 ⟨Class.top _, Class.pack _ (U.V.le d) x, p⟩) <| by
    filter_upwards [b, lim.eventually_const_lt p] with j b p
    have s := Class.pack _ (subsheaf_const (const_map (f j) c)) b.1
    exact fixed_sys.2 ⟨Class.top _, s.1, p, by simpa⟩) (b.mono fun j b => (le_inv_smul_iff_of_pos z).2 (by simpa [e b.1] using b.2))
  have y : U.V.Subsheaf X := ⟨x, fun n => (Change.isPacking_emb _ (U.V.le d) q).bundle_of_bundle_pack (Height.neutral _ d) (Height.indep _ x (U.V.le d) i)
    (Change.emb_pack (U.V.height n).emb (U.V.le d) x ▸ s.2 n)⟩
  rw [Chern.poles_eq q d y i]
  refine ⟨y, (le_inv_smul_iff_of_pos z).1 deg, fun α v n k => ?_⟩
  rw [dot_smul_right, ← le_div_iff₀' z]
  exact l α _ n ((b.and k).mono fun j ⟨b, k⟩ => by rwa [le_div_iff₀' z, ← dot_smul_right, ← e b.1])

end Below

private theorem point_pack {Φ : k.Sub (ι ⊕ Unit)} {Y} (x : Point k k') (p : IsPacking Φ) (q : IsPacking (x Φ)) (i : Indep Y Φ) : pack (x Φ) (x Y) = x (pack Φ Y) := by
  have r : rk (pack (x Φ) (x Y)) = rk (pack Φ Y) := by rw [p.rk_pack i, q.rk_pack (X := x Y) ((x.toPPoint ⊤).indep trivial trivial i), x.rk_eq]
  have s {k : Lin} [Tensor k] {Φ : k.Sub (ι ⊕ Unit)} (p : IsPacking Φ) (Y : k.Sub ι) : rk (Φ ⊓ Y.comap .fst) = rk (pack Φ Y) := by
    rw [← rk_exact .snd, inf_right_comm, p.injective]; simp [pack]
  have e : x (Φ ⊓ Y.comap .fst) = x Φ ⊓ (x Y).comap .fst :=
    eq_of_le_of_rk_le ((x.toLax.inf_le ..).trans (inf_le_inf_left _ (x.toLax.comap_le ..))) (by rw [x.rk_eq, s p, s q, r])
  exact eq_of_le_of_rk_le (by rw [pack, ← e]; exact x.toLax.map_le ..) (by rw [x.rk_eq, r])

theorem IsChange.poles_point {T : Surf k} {T' : Surf k'} {f f'} {x : Point k k'} {Y : (Fun k).Sub ι} (h : S.IsChange T f) (h' : S.IsChange T' f')
    (e : x.comp f.toPoint = f'.toPoint) (y : T.V.Subsheaf Y) : T'.V.Subsheaf (Fun.point x Y) ∧ (T'.poles (Fun.point x Y)).1 ≤ (T.poles Y).1 ∧
      ∀ α, Nef α → dot (h'.cl α) (T'.poles (Fun.point x Y)) ≤ dot (h.cl α) (T.poles Y) := by
  cases isEmpty_or_nonempty ι
  · simp [eq_bot Y]
  have point : T.IsPoint T' x := ⟨E, _, _, S, f, f', h, h', e⟩
  have same {ι : Type} [Finite ι] (Y : (Fun E).Sub ι) : Fun.point x (Fun.map f Y) = Fun.map f' Y := Fun.point_map e Y
  obtain ⟨Φ, p, c⟩ := S.V.packings ι
  obtain ⟨g, i⟩ := exists_indep Y (Fun.map f Φ)
  rw [← SitedFieldEmbedding.map_perm] at i
  replace p := p.perm g
  replace c := S.V.const.perm_mem g c
  generalize perm g Φ = Φ at p c i
  have q := point_pack (Fun.point x) (p.hom (Fun.map f).toHom) (same Φ ▸ p.hom _) i
  rw [same] at q
  have ⟨a, b, d⟩ := poles_below (Y := fun _ => Y) h' (fun _ => h) _ point.below (fun P z => ?_) p c (point.field y.1)
    (same Φ ▸ ((Fun.point x).toPPoint ⊤).indep trivial trivial i) (fun _ => i) (by simp) (fun _ z => ⟨_, z, by simp [Sys.map_sys, excess_eq_rank_sub_rank_inf₂, q]⟩) (eventually_pure.2 ⟨y, le_rfl⟩)
  · exact ⟨a, b, fun α n => d α _ n (eventually_pure.2 le_rfl)⟩
  have s : Fun.sys x (Fun.sys f.toPoint P) = Fun.sys f'.toPoint P := (Sys.map_sys _ trivial trivial).trans (by simp [Sys.map, same])
  exact ⟨_, h.fixed z, by rw [s]; simp [Sys.map]⟩

variable {J : Type*} {l : Filter J} [l.NeBot] {X : J → (Fun E).Sub ι}

theorem subsheaf_of_tendsto {a : Fin 2 → ℝ} (t : Tendsto X l (𝓝 Y)) (x : ∀ᶠ j in l, S.V.Subsheaf (X j) ∧ (S.poles (X j)).1 ≤ a) : S.V.Subsheaf Y ∧ (S.poles Y).1 ≤ a := by
  have f := x.mono fun _ h => h.1.1
  have y := (S.V.field.closed ι).mem_of_tendsto t f
  have h i := (Degrees.closed (a i)).mem_of_tendsto (((S.V.height i).emb.tendsto_iff f y).2 t) (x.mono fun _ h => ⟨h.1.2 i, (poles_fst h.1 i).ge.trans (h.2 i)⟩)
  have s : S.V.Subsheaf Y := ⟨y, fun i => (h i).1⟩
  exact ⟨s, fun i => (poles_fst s i).trans_le (h i).2⟩

theorem eventually_poles_le {ε : ℝ} (y : S.V.Subsheaf Y) (e : 0 < ε) : ∀ᶠ Z in 𝓝 Y, S.V.Subsheaf Z → S.poles Y ≼ S.poles Z + ε • (1, 0) := by
  cases isEmpty_or_nonempty ι
  · exact .of_forall fun Z _ => ⟨by simp [poles_of_isEmpty, e.le], fun n => by have := n.fst_nonneg 0; have := n.fst_nonneg 1; simp [poles_of_isEmpty]; positivity⟩
  have z : (0 : ℝ) < Nat.card ι := Nat.cast_pos.2 Nat.card_pos
  have s {A} (a : S.V.Subsheaf A) : S.V.family.Subsheaf fun _ => A :=
    ⟨.of_forall fun _ => a.1, fun p => fixed_sys.2 ⟨Class.top _, a.1, by simpa [Varieties.corank, excess_eq_rank_sub_rank_inf₂] using p, by simpa⟩⟩
  have f (A) : S.proj (S.V.family.chern fun _ => A) = S.chern A := by rw [Varieties.chern, map_smul, Varieties.corank, Varieties.lim_const]; exact congrArg _ (proj_cls _)
  obtain ⟨Φ, p, c, i⟩ := S.V.exists_indep_packing ι Y
  obtain ⟨δ, d, h⟩ := (s (Class.pack _ (subsheaf_const c) y)).exists_chern_le (div_pos e z)
  refine Metric.eventually_nhds_iff.2 ⟨_, mul_pos d z, fun Z near x => ?_⟩
  obtain ⟨_, R, -, r, _, _, _⟩ := i.exists_countable
  obtain ⟨g, fix, _⟩ := exists_perm_off (X := Y) r (by sites) Z
  have j : Indep (perm g Z) Φ := by sites
  rw [← subsheaf_perm g] at x
  replace h := h _ (s (Class.pack _ (subsheaf_const c) x)) (by
    rw [Varieties.gap, Varieties.lim_const, p.dist_pack j i, div_le_iff₀ z, ← fix, Emb.dist_eq]; exact near.le)
  have m {ξ η : S.V.family.Cl} (h : Varieties.NumLe ξ η) : S.proj ξ ≼ S.proj η :=
    ⟨fun i => by simpa [Varieties.dot_ruling, add_assoc] using h (Varieties.nef_ruling _ (i + 1)), fun n => n.induction (isClosed_le (by fun_prop) (by fun_prop)) fun X _ => by
      simpa only [dot_cls_proj, Varieties.dot_apply] using h (.cls fun _ => X)⟩
  rw [← poles_perm g Z, Chern.poles_eq p c y i, Chern.poles_eq p c x j]
  convert (m h).smul z.le <;> simp [f, Varieties.rulings, funext_iff, mul_div_cancel₀ _ z.ne']

theorem dot_poles_le_of_subsheaf (n : Nef α) (t : Tendsto X l (𝓝 Y)) (y : S.V.Subsheaf Y) (h : ∀ᶠ j in l, S.V.Subsheaf (X j) ∧ dot α (S.poles (X j)) ≤ v) :
    dot α (S.poles Y) ≤ v := Degree.le_of_small (fun ε => v + ε * dot α (1, 0)) fun ε e => by
  obtain ⟨j, a, b⟩ := ((t.eventually (eventually_poles_le y e)).and h).exists
  grw [(a b.1).dot n, dot_add_right, dot_smul_right, b.2]

theorem dot_poles_le_of_tendsto {a : Fin 2 → ℝ} (n : Nef α) (t : Tendsto X l (𝓝 Y)) (x : ∀ᶠ j in l, S.V.Subsheaf (X j) ∧ (S.poles (X j)).1 ≤ a)
    (h : ∀ᶠ j in l, dot α (S.poles (X j)) ≤ v) : dot α (S.poles Y) ≤ v :=
  dot_poles_le_of_subsheaf n t (subsheaf_of_tendsto t x).1 ((x.mono fun _ => And.left).and h)

theorem isClosed_dot_poles (n : Nef α) (p : 0 < dot α α) (v : ℝ) : IsClosed {Y : (Fun E).Sub ι | S.V.Subsheaf Y ∧ dot α (S.poles Y) ≤ v} := by
  refine IsSeqClosed.isClosed fun X Y h t => ?_
  have y := (subsheaf_of_tendsto (S := S) (a := fun _ => 2 * (α.1 0 + α.1 1) * v / dot α α) t (.of_forall fun j => ⟨(h j).1, fun i => ?_⟩)).1
  · exact ⟨y, dot_poles_le_of_subsheaf n t y (.of_forall h)⟩
  have m := nef_poles (S := S) (X j)
  have := n.fst_nonneg 0; have := n.fst_nonneg 1
  grw [le_div_iff₀' p, ← (h j).2, ← n.sq_mul_le m]
  gcongr; fin_cases i <;> simp [m.fst_nonneg]

variable {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, Complete (K i)] {f : ∀ i, SitedFieldEmbedding E (K i)} {T : ∀ i, Surf (K i)} {U : Surf (FieldUltraproduct 𝒰 K)}
  {X : (Fun (FieldUltraproduct 𝒰 K)).Sub ι} {Y : ∀ i, (Fun (K i)).Sub ι} [HasLim Y] {a : Fin 2 → ℝ}

private theorem terms_below (τ : Terms S f T U) (x : U.V.field X) (e : τ.toPartialFieldEmb X = ulim 𝒰 Y) (y : ∀ᶠ i in 𝒰, (T i).V.Subsheaf (Y i) ∧ ((T i).poles (Y i)).1 ≤ a) :
    U.V.Subsheaf X ∧ (U.poles X).1 ≤ a ∧ ∀ α v, Nef α → (∀ᶠ i in 𝒰, dot ((τ.term i).cl α) ((T i).poles (Y i)) ≤ v) → dot (τ.limit.cl α) (U.poles X) ≤ v := by
  cases isEmpty_or_nonempty ι
  · simpa [eq_bot X, eq_bot (Y _)] using y
  obtain ⟨Φ, p, c⟩ := S.V.packings ι
  obtain ⟨R, r, o⟩ := HasLim.exists_on Y
  obtain ⟨R', r', o'⟩ := Site.exists_large (eventually_on X)
  obtain ⟨g, -, n⟩ := exists_perm_off (X := (⊤ : (Fun E).Sub ι)) (r.union r') (Class.top _) Φ
  replace c := S.V.const.perm_mem g c
  refine poles_below τ.limit τ.term τ.pairs (fun _ => Terms.AreTermsOf.below) (fun _ => τ.areTermsOf_of_fixed) (p.perm g) c x (On.indep_compl (On.inr o') (SitedFieldEmbedding.on _ n))
    (fun i => On.indep_compl (On.inl (o i)) (SitedFieldEmbedding.on _ n)) (by rw [← τ.rk_eq x, e]; exact tendsto_rk_ultralimit ..) (fun a b => ?_) y
  have ⟨l, h⟩ := ultralimit_natural₂ 𝒰 (fun i => Fun.map (f i) (perm g Φ)) Y pack fun φ _ _ => φ.map_pack
  have d := U.V.le (const_map (.ulim 𝒰 f) c)
  refine ⟨a, b, fun _ => ⊤, _, inferInstance, l, .of_forall fun _ => rfl, (Sys.map_sys _ (Class.top _) (Class.pack _ d x)).trans (congrArg₂ _ (by simp) ?_)⟩
  rw [h, ← e, ← τ.old (S.V.le c)]
  exact Change.emb_pack τ.toPartialFieldEmb d x

theorem Terms.subsheaf (τ : Terms S f T U) (x : U.V.field X) (e : τ.toPartialFieldEmb X = ulim 𝒰 Y) (y : ∀ᶠ i in 𝒰, (T i).V.Subsheaf (Y i) ∧ ((T i).poles (Y i)).1 ≤ a) :
    U.V.Subsheaf X ∧ (U.poles X).1 ≤ a := (terms_below τ x e y).imp_right And.left

theorem Terms.dot_poles_le (τ : Terms S f T U) (n : Nef α) (x : U.V.field X) (e : τ.toPartialFieldEmb X = ulim 𝒰 Y) (y : ∀ᶠ i in 𝒰, (T i).V.Subsheaf (Y i) ∧ ((T i).poles (Y i)).1 ≤ a)
    (h : ∀ᶠ i in 𝒰, dot ((τ.term i).cl α) ((T i).poles (Y i)) ≤ v) : dot (τ.limit.cl α) (U.poles X) ≤ v := (terms_below τ x e y).2.2 α v n h

end RankTwoForms.Surf
