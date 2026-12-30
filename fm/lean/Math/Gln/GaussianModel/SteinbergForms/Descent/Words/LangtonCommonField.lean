import Gln.GaussianModel.SteinbergForms.Descent.Words.LangtonPresentationsSample
import Gln.GaussianModel.Foundations.Lines.Closure.Chain
import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.FlatExtensions

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations GaussianFoundations.Galois Maass Finset Descent Nullstellensatz
variable {Ω K F : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [Complete K] [Tensor F] [Complete F] {I J α : Type} [Fintype I] [DecidableEq I] [Preorder J] {e : SitedFieldEmbedding K F}
  {h s n d : ℕ} {δ μ B ε η : ℝ}
set_option linter.unusedSectionVars false

theorem exists_map_eq_ultra_lim {T : Type} (𝒰 : Ultrafilter T) {K : T → Lin} [∀ t, Tensor (K t)] [∀ t, Complete (K t)] {p : T → Prop} (h : ∀ᶠ k in 𝒰, p k) (σ : ∀ k, p k → SitedFieldEmbedding F (K k)) :
    ∃ τ : SitedFieldEmbedding F (FieldUltraproduct 𝒰 K), ∀ {Ω : Lin} [Tensor Ω] (j : ∀ k, SitedFieldEmbedding Ω (K k)) {ι : Type} [Finite ι] (X : F.Sub ι) Y,
      (∀ k m, σ k m X = j k Y) → τ X = (FieldUltraproduct.ultra 𝒰 K).lim (j · Y) := by
  classical
  let P := Families.supported K; let Λ := FieldUltraproduct.ultra 𝒰 K
  let t {ι : Type} [Finite ι] (X : F.Sub ι) (k) := if m : p k then σ k m X else ⊥
  have mem {ι : Type} [Finite ι] (X : F.Sub ι) : P (t X) := (exists_on X).imp fun S o => ⟨o.1, fun k => by unfold t; split; exacts [SitedFieldEmbedding.on _ o.2, Class.bot _]⟩
  have key {ι : Type} [Finite ι] {X : F.Sub ι} {Y} (y : P Y) (e : ∀ k m, σ k m X = Y k) : Λ.lim (t X) = Λ.lim Y := Λ.lim_congr (mem X) y (h.mono fun k m => by simp [t, m, e])
  let φ : GaussianFoundations.Hom F (FieldUltraproduct 𝒰 K) := .mk' (fun X => Λ.lim (t X))
    (fun X Y => (key (P.inf (mem X) (mem Y)) fun k m => by simp [t, m]).trans (Λ.lim_inf (mem X) (mem Y)))
    (fun f X => (key (P.map (mem X)) fun k m => by simp [t, m]).trans (Λ.lim_map f (mem X)))
    (fun f X => (key (P.comap (mem X)) fun k m => by simp [t, m]).trans (Λ.lim_comap f (mem X)))
  exact ⟨⟨⟨φ, fun X => tendsto_nhds_unique (Λ.tendsto_rk (mem X)) (tendsto_nhds_of_eventually_eq (h.mono fun k m => by simp [t, m]))⟩,
    fun g X => (key (P.perm_mem g (mem X)) fun k m => by simp [t, m]).trans (Λ.lim_perm g (mem X))⟩,
    fun j _ _ _ Y => key ((exists_on Y).imp fun S o => ⟨o.1, fun k => SitedFieldEmbedding.on _ o.2⟩)⟩

theorem exists_common [IsRich Ω] {T : Type} {K L : T → Lin} [∀ t, Tensor (K t)] [∀ t, Tensor (L t)] [∀ t, Complete (L t)] {j : ∀ t, SitedFieldEmbedding (K t) (L t)}
    (flat : ∀ t, FlatExt (j t)) (σ : ∀ t, SitedFieldEmbedding (K t) Ω) : ∃ (N : Lin) (_ : Tensor N) (_ : Complete N) (_ : IsRich N) (e : SitedFieldEmbedding Ω N),
      ∀ t, ∃ τ : SitedFieldEmbedding (L t) N, τ.comp (j t) = e.comp (σ t) := by
  classical
  choose E _ _ _ l r comm flat using fun t => SteinbergRankThree.Descent.exists_amalgam (flat t) (σ t)
  have (s : Finset T) : ∃ X : NewPoints.Ext Ω, IsRich X.N ∧ ∀ t ∈ s, Nonempty (NewPoints.Ext.Hom ⟨E t, r t⟩ X) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨⟨Ω, .id _⟩, ‹_›, nofun⟩
    | insert t s _ i =>
      obtain ⟨X, _, h⟩ := i; obtain ⟨N, _, _, _, a, b, c, -⟩ := SteinbergRankThree.Descent.exists_amalgam (flat t) X.j
      exact ⟨⟨N, b.comp X.j⟩, ‹_›, (forall_mem_insert ..).2 ⟨⟨a, fun Y => congr($c Y)⟩, fun t m => (h t m).map (.comp ⟨b, fun _ => rfl⟩)⟩⟩
  choose X _ h using this
  let 𝒰 := Ultrafilter.of (Filter.atTop (α := Finset T))
  obtain ⟨e, lim⟩ := exists_map_eq_ultra_lim 𝒰 (K := (X · |>.N)) (.of_forall fun _ => trivial) fun s _ => (X s).j
  refine ⟨_, _, inferInstance, inferInstance, e, fun t => ?_⟩
  have late : ∀ᶠ s : Finset T in 𝒰, t ∈ s := Ultrafilter.of_le _ ((Filter.eventually_ge_atTop ({t} : Finset T)).mono fun _ => singleton_subset_iff.1)
  obtain ⟨f, k⟩ := exists_map_eq_ultra_lim 𝒰 (K := (X · |>.N)) late (h · t · |>.some.j)
  exact ⟨f.comp (l t), SitedFieldEmbedding.ext fun _ _ Y => (congrArg (f ·) congr($(comm t) Y)).trans
    ((k (X · |>.j) _ (σ t Y) fun s m => (h s t m).some.comm _).trans (lim (X · |>.j) _ _ fun _ _ => rfl).symm)⟩

@[ext] theorem diagram_ext {D E : Diagram Ω J} (a : ∀ j, D.top j = E.top j) (b : ∀ j, D.bot j = E.bot j) (c : D.unit = E.unit) : D = E := by
  cases D; cases E; congr <;> exact funext ‹_›

theorem restrict_map (ψ : GaussianFoundations.Hom F Ω) (Y : Diagram F (Finset I)) {x y} (p : 0 < μ) {R} (h : ∀ k ∈ R, ψ (x k) = y k) :
    (Y.restrict x p R).map ψ = (Y.map ψ).restrict y p R := diagram_ext (fun _ => rfl) (fun _ => by
  simp only [Diagram.map_bot, Diagram.restrict_bot, Hom.map_sup, Hom.map_finsetSup]; exact congrArg _ (sup_congr rfl fun k m => by simp [h k m])) rfl

theorem regular_map (ψ : Emb F Ω) {Y : Diagram F (Finset I)} {x y} {p : 0 < μ} (h : ∀ k, ψ (x k) = y k) : (Y.map ψ.toHom).Regular y p d δ ↔ Y.Regular x p d δ := by
  have e (R) := (restrict_map ψ.toHom Y p (R := R) fun k _ => h k).symm
  constructor <;> exact fun r => ⟨fun a => by simpa only [e, rank_map] using r.1 a, fun a b => by simpa only [e, rank_map] using r.2 a b⟩

theorem exists_input (ψ : SitedFieldEmbedding F Ω) {Y : α → Diagram Ω (Finset I)} {x : I → Ω.Sub Unit} {W : I → Set Site} {rest priv : Set Site} (p : 0 < μ) (c : rest.Countable)
    (l : priv ⊆ rest) (apart : Pairwise fun i j => Disjoint (W i) (W j))
    (w : ∀ k, (W k).Countable ∧ Disjoint rest (W k) ∧ On (W k) (x k) ∧ rk (x k) = μ ∧ ∃ y, ψ (e y) = x k)
    (y : ∀ a, (Y a).LiesOn (fun S => rest ∪ ⋃ k ∈ S, W k) ∧ (Y a).Regular x p d δ ∧ ∀ S, (Y a).rank S ≤ μ ^ #S * (1 + #S) ^ d)
    (t : ∀ C : Class Ω, C.Closed → (∀ X : F.Sub Unit, On priv X → C (ψ X)) → (∀ X : K.Sub Unit, On privᶜ X → C (ψ (e X))) → ∀ a S, ((Y a).obj S).In C) :
    ∃ X : Input e I α d δ, X.μ = μ ∧ X.sites = W ∧ X.rest = rest ∧ ∀ a, (X.Y a).map ψ.toHom = Y a := by
  have k (a S) := t ⟨fun X => ∃ Y, tame e priv Y ∧ ψ Y = X, ⟨⊤, Class.top _, by simp⟩, fun ⟨_, a, x⟩ ⟨_, b, y⟩ => ⟨_, Class.inf _ a b, by simp [x, y]⟩,
    fun ⟨_, a, x⟩ => ⟨_, Class.map _ a, x ▸ ψ.map_map ..⟩, fun ⟨_, a, x⟩ => ⟨_, Class.comap _ a, x ▸ ψ.map_comap ..⟩⟩
    (fun ι _ => ψ.isometry.isClosedEmbedding.isClosedMap {X | tame e priv X} (by
      change IsClosed {X | ∀ Q : Class F, _ → Q X}; simp only [Set.ofPred_forall]; exact isClosed_iInter fun _ => isClosed_iInter fun h => h.1 ι))
    (fun X o => ⟨X, fun _ h => h.2.1 o, rfl⟩) (fun X o => ⟨_, fun _ h => h.2.2 _ X o, rfl⟩) a S
  choose A tA eA using (k · · |>.top); choose B tB eB using (k · · |>.rel); choose cW dW o r z ez using w
  let Z (a) : Diagram F (Finset I) := ⟨A a, B a, (Y a).unit, fun _ _ l => ψ.le_iff.1 (by rw [eA, eA]; exact (Y a).top_mono l),
    fun _ _ l => ψ.le_iff.1 (by rw [eB, eB]; exact (Y a).bot_mono l), fun _ => ψ.le_iff.1 (by rw [eB, eA]; exact (Y a).bot_le _), (Y a).unit_pos⟩
  have m (a) : (Z a).map ψ.toHom = Y a := diagram_ext (eA a) (eB a) rfl
  exact ⟨⟨μ, W, rest, priv, Z, z, p, cW, c, apart, dW, l, fun a S => by simpa [← m] using (y a).1 S, fun a S => ⟨tA a S, tB a S⟩,
    fun k => by simpa [← ez] using o k, fun k => by simpa [← ez] using r k, fun a S => by simpa only [← m, rank_map] using (y a).2.2 S,
    fun a => (regular_map ψ.toEmb ez).1 (m a ▸ (y a).2.1)⟩, rfl, rfl, rfl, m⟩

theorem koszul_map (ψ : GaussianFoundations.Hom F Ω) (D : Diagram F (Finset I)) (x l) : (D.toTwoTermComplex.koszul x l).map ψ = (D.map ψ).toTwoTermComplex.koszul (ψ <| x ·) l := by
  induction l with
  | nil => change Cx.mk .. = Cx.mk ..; congr 1; ext : 2; exact (ψ.map_prod ..).trans (by simp [apply_ite ψ.toFun])
  | cons k l i =>
    change ((D.toTwoTermComplex.koszul x l).arrow k (x k)).cone.map ψ = (((D.map ψ).toTwoTermComplex.koszul _ l).arrow k _).cone
    rw [← i]; change Cx.mk .. = Cx.mk ..; congr 1; ext : 2; simp

namespace Sample
variable {Y Y' : α → Diagram Ω (Finset I)} {rest rest' : Set Site} {zone zone' : I → Set Site} {k 𝔽 𝕟 : SubField Ω} {size : ℝ}
  (σ : Sample h s d Y rest zone k 𝔽 𝕟 μ B ε η size) (τ : Sample h s d Y' rest' zone' k 𝔽 𝕟 μ B ε η size)

def all : Set Site := σ.sites univ ∪ ⋃ j, σ.own j

def comp {β : Type} (f : β → α) : Sample h s d (Y <| f ·) rest zone k 𝔽 𝕟 μ B ε η size :=
  { σ with wild := (σ.wild <| f ·), flat := (σ.flat <| f ·), regular _ := σ.regular _, wild_spec _ := σ.wild_spec _, flat_spec _ := σ.flat_spec _
           rank_eq _ := σ.rank_eq _, rank_wild _ := σ.rank_wild _, coker _ := σ.coker _, block_le _ := σ.block_le _, defect _ := σ.defect _ }

def Joint (a b : α) : Prop := ∀ {Λ : Type} [Fintype Λ] {P : Λ → Pair Ω} {c : Λ → Finset _ × Finset _},
  IsPres P c (fun S => σ.sites S.1.toLeft ∪ τ.sites S.2.toLeft) k.toClass → letI f (D : Diagram Ω _) := (eval P fun w => (D.obj (c w)).pair).dim / D.unit
    f ((σ.wild a).mul (τ.wild b)) ≤ f ((σ.flat a).mul (τ.flat b))

end Sample

variable {X : Input e ((Fin h × Fin s) × Fin n) α d δ} (O : Output X B ε η)

def sitesOfOutput : Set Site := O.rest ∪ (⋃ k, X.sites k) ∪ ⋃ k, O.spare k
theorem countable_output : (sitesOfOutput O).Countable := (O.countable_rest.union (Set.countable_iUnion X.countable)).union (Set.countable_iUnion O.countable_spare)
theorem output_mono : Monotone O.sites := fun _ _ l => by rw [O.sites_eq, O.sites_eq]; exact Set.union_subset_union_right _ (Set.biUnion_subset_biUnion_left l)

theorem output_subset (S) : O.sites S ⊆ sitesOfOutput O :=
  O.sites_eq S ▸ Set.subset_union_of_subset_left (Set.union_subset_union_right _ (Set.iUnion₂_subset fun _ _ => Set.subset_iUnion ..)) _

set_option maxHeartbeats 800000 in
theorem exists_sample (e0 : 0 ≤ ε) {χ : Emb K Ω} {ψ : Emb O.F' Ω} {ν : Emb O.N Ω} {k 𝔽 𝕟 g} (pk : Placed χ k g) (pw : Placed ψ 𝔽 g) (pf : Placed ν 𝕟 g)
    (c₁ : ∀ {ι : Type} [Finite ι] (Z : K.Sub ι), ψ (O.up (e Z)) = χ Z) (c₂ : ∀ {ι : Type} [Finite ι] (Z : K.Sub ι), ν (O.base Z) = χ Z) {Y}
    (hY : (fun a => (X.Y a).map (ψ.comp O.up.toEmb).toHom) = Y) {zone} (z : ∀ j, zone j ⊆ g '' X.sites j) :
    ∃ σ : Sample h s d Y (g '' X.rest) zone k 𝔽 𝕟 X.μ B ε η (n ^ (d + 1)), σ.all ⊆ g '' sitesOfOutput O ∧ σ.sites = (g '' O.sites ·) ∧
      σ.wild = (O.wild · |>.map ψ.toHom) ∧ σ.flat = (O.flat · |>.map ν.toHom) := by
  let own (j : (Fin h × Fin s) × Fin n) := X.sites j ∪ if j.2 = O.pick j.1.1 then O.spare j.1 else ∅
  let x (j : (Fin h × Fin s) × Fin n) := χ (if j.2 = O.pick j.1.1 then O.x j.1 else X.y j)
  have pick {j} : j ∈ Set.range (picked (s := s) O.pick) ↔ j.2 = O.pick j.1.1 := ⟨by rintro ⟨_, rfl⟩; rfl, fun e => ⟨j.1, Prod.ext rfl e.symm⟩⟩
  have sp (j) : own j ⊆ X.sites j ∪ O.spare j.1 := Set.union_subset_union_right _ (by split <;> simp)
  have sub : g '' O.sites univ ∪ ⋃ j, g '' own j ⊆ g '' sitesOfOutput O := Set.union_subset (Set.image_mono (output_subset O _)) (Set.iUnion_subset fun j =>
    Set.image_mono ((sp j).trans (Set.union_subset_union (Set.subset_union_of_subset_right (Set.subset_iUnion ..) _) (Set.subset_iUnion ..))))
  have sub𝔽 : k.toClass ≤ 𝔽.toClass := fun _ _ _ h => have ⟨Z, e⟩ := pk.onto.1 h; pw.onto.2 ⟨_, (c₁ Z).trans e⟩
  have dis {A B} (d : Disjoint A B) := (Set.disjoint_image_iff g.injective).2 d
  have count (S) := (countable_output O).mono (output_subset O S)
  have ⟨r₁, r₂⟩ := Set.union_subset_iff.1 O.rest_subset; rw [Set.iUnion₂_subset_iff] at r₂
  have r₃ (S) : O.rest ⊆ O.sites S := O.sites_eq S ▸ Set.subset_union_left
  have lw (a) : ((O.wild a).map ψ.toHom).LiesOn (g '' O.sites ·.toLeft) := fun S => (O.wild_on a S).imp pw.on_iff.2 pw.on_iff.2
  have lf (a) : ((O.flat a).map ν.toHom).LiesOn (g '' O.sites ·.toLeft) := fun S => (O.flat_on a S).imp pf.on_iff.2 pf.on_iff.2
  have r₄ {S R} (o : ∀ k, picked O.pick k ∉ R) {j} (m : j ∈ S.map (picked O.pick) ∪ R) : X.sites j ⊆ O.sites S := by
    obtain m | m := mem_union.1 m
    · obtain ⟨j, k, rfl⟩ := mem_map.1 m; exact O.sites_eq S ▸ fun _ x => .inr (Set.mem_biUnion k x)
    · exact (r₂ j fun ⟨k, e⟩ => o k (e ▸ m)).trans (r₃ S)
  have lY (a S) {R} (o : ∀ k, picked O.pick k ∉ R) : ((Y a).obj (S.map (picked O.pick) ∪ R)).In (On (g '' O.sites S)) := by
    have l : X.rest ∪ ⋃ j ∈ S.map (picked O.pick) ∪ R, X.sites j ⊆ O.sites S := Set.union_subset (r₁.trans (r₃ S)) (Set.iUnion₂_subset fun _ => r₄ o)
    subst hY; exact ⟨pw.on_iff.2 (O.up.on (On.mono (X.liesOn a _).1 l)), pw.on_iff.2 (O.up.on (On.mono (X.liesOn a _).2 l))⟩
  have mean {T} {f f' : _ → ℝ} (h : ∀ R, (∀ k, picked O.pick k ∉ R) → f R = f' R) : ∑ R, O.p T R * f R = ∑ R, O.p T R * f' R :=
    sum_congr rfl fun R _ => mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun n => h R (O.p_support n).2)
  have cut (a) {R} (o : ∀ k, picked O.pick k ∉ R) : (Y a).restrict x X.μ_pos R = ((X.Y a).restrict (e <| X.y ·) X.μ_pos R).map (ψ.comp O.up.toEmb).toHom :=
    hY ▸ (restrict_map (ψ.comp O.up.toEmb).toHom (X.Y a) (x := (e <| X.y ·)) (y := x) X.μ_pos
      fun j m => (c₁ _).trans (by simp only [x]; rw [if_neg fun h => have ⟨k, e⟩ := pick.2 h; o k (e ▸ m)])).symm
  let W (a T) := ((O.wild a).map ψ.toHom).comap (fun S : Finset _ => S.disjSum T) fun _ _ l => disjSum_mono l le_rfl
  let V (a R) := ((Y a).restrict x X.μ_pos R).comap (Finset.map (picked O.pick)) fun _ _ => map_subset_map.2
  have eW (a T) (φ : Formula O.F' _) : φ.rank (.id _) ((O.wild a).comap (fun S : Finset _ => S.disjSum T) fun _ _ l => disjSum_mono l le_rfl) = φ.rank ψ.toHom (W a T) :=
    formula_map φ _ ψ _ (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) rfl
  have lower (a T) (φ : Formula O.F' _) (o : φ.Off O.sites) : ∑ R, O.p T R * φ.rank ψ.toHom (V a R) ≤ φ.rank ψ.toHom (W a T) + ε * φ.size (X.μ ^ #·) :=
    eW a T φ ▸ (mean fun R o => formula_map φ _ ψ _ (fun _ => rfl) (fun _ => by simp only [V, cut a o]; exact ⟨rfl, rfl⟩) (by subst hY; rfl)).ge.trans (O.le_wild a T φ o)
  have lV (a) {R} (o : ∀ k, picked O.pick k ∉ R) : (V a R).LiesOn (g '' O.sites ·) := fun S => ⟨(lY a S o).top, Class.sup _ (lY a S o).rel
    (Class.finsetSup _ fun j m => Class.inf _ (pk.on_iff.2 (by
      rw [if_neg fun h => have ⟨k, e⟩ := pick.2 h; o k (e ▸ m)]; exact On.mono (X.on_y j) (r₄ o (mem_union_right _ m)))) (lY a S fun k => mt mem_of_mem_erase (o k)).top)⟩
  have lW (a T) : (W a T).LiesOn (g '' O.sites ·) := fun S => by simpa using! lw a (S.disjSum T)
  have μ0 : 0 ≤ fun S : Finset (Fin h × Fin s) => X.μ ^ #S := fun _ => (pow_pos X.μ_pos _).le
  have near (a S T) : |(W a T).rank S - ∑ R, O.p T R * (V a R).rank S| ≤ 2 * ε * X.μ ^ #S ∧ (W a T).rank S ≤ ∑ R, O.p T R * (V a R).rank S + ε * X.μ ^ #S := by
    have up : (W a T).rank S ≤ ∑ R, O.p T R * (V a R).rank S + ε * X.μ ^ #S := (rank_map ψ _ _).trans_le ((O.wild_le a S T).trans_eq
      (congrArg (· + _) (mean fun R o => by simp only [V, cut a o]; exact (rank_map (ψ.comp O.up.toEmb) _ _).symm)))
    obtain ⟨φ, o, size, r⟩ := pw.exists_block (output_mono O) count (le_refl S) (X := ⊤) (Z := ⟨⊤, ⊥, le_top⟩) le_rfl (Class.top _) ⟨Class.top _, Class.bot _⟩ (Class.top _)
      ⟨Class.top _, Class.bot _⟩
    replace r (D l) : φ.rank ψ.toHom D = D.rank S := (r D l).trans (by simp [block, Obj.mul_rel, Diagram.obj, Diagram.rank])
    have low := lower a T φ o
    grw [mean fun _ o => r _ (lV a o), r _ (lW a T), size _ μ0] at low; simp [Obj.dim] at low
    exact ⟨abs_le.2 ⟨by linarith, by linarith [mul_nonneg e0 (μ0 S)]⟩, up⟩
  refine ⟨⟨picked O.pick, x, (g '' own ·), (g '' O.sites ·), _, _, O.p, X.μ_pos, fun _ _ l => Set.image_mono (output_mono O l), ((countable_output O).image g).mono sub,
    fun i j n => dis ?_, fun j => ⟨pk.onto.2 ⟨_, rfl⟩, pk.on_iff.2 ?_, by simp [x, apply_ite rk, O.rk_x, X.rk_y], (z j).trans (Set.image_mono Set.subset_union_left),
      dis (((X.disjoint_rest j).union_right ((O.disjoint_rest j.1).mono r₁ Set.subset_union_right)).mono_right (sp j))⟩,
    ⟨Set.image_mono (r₁.trans (r₃ _)), fun j m => Set.image_mono (by simpa [own, mt pick.2 m] using (r₂ j m).trans (r₃ _))⟩, fun {j S} n => dis (.mono_right (sp _) ?_),
    fun m => (z _).trans (Set.image_mono (r₄ (R := ∅) (by simp) (mem_union_left _ (mem_map_of_mem _ m)))),
    fun a => hY ▸ (regular_map (ψ.comp O.up.toEmb) fun _ => c₁ _).2 (O.regular a), fun a => ⟨lw a, fun _ => ⟨pw.onto.2 ⟨_, rfl⟩, pw.onto.2 ⟨_, rfl⟩⟩⟩,
    fun a => ⟨lf a, fun _ => ⟨pf.onto.2 ⟨_, rfl⟩, pf.onto.2 ⟨_, rfl⟩⟩⟩, fun T => ⟨O.p_nonneg T, O.sum_p_le T, fun _ => O.p_support⟩, O.sum_p_empty,
    fun a => funext fun S => by simp [O.rank_eq], (near · · · |>.1), fun a T Λ _ P c Z pres r => ?_, fun a T i j A Z l le kA kZ oA oZ => ?_, fun a i S n => ?_⟩,
    sub, rfl, rfl, rfl⟩
  · dsimp only [own]; split_ifs with a b <;> simp [X.disjoint n, O.spare_fresh, (O.spare_fresh ..).symm]
    exact O.disjoint_spare fun e => n (Prod.ext e (by rw [a, b, e]))
  · dsimp only [own]; split_ifs with a; exacts [by simpa only [show picked O.pick j.1 = j from Prod.ext rfl a.symm] using O.on_x j.1, On.inl (X.on_y j)]
  · rw [O.sites_eq]; exact (O.disjoint_rest j).union_left (Set.disjoint_iUnion₂_left.2 fun i m =>
      (X.disjoint ((picked O.pick).injective.ne (ne_of_mem_of_not_mem m n))).union_right (O.spare_fresh ..).symm)
  · obtain ⟨φ, o, size, c⟩ := pres.exists_formula (V := O.sites) pw.rich ψ pw.onto.1 (fun _ _ l => Set.image_mono (output_mono O l)) (count · |>.image g) pw.off r
    refine (c _ (lW a T)).ge.trans (le_trans ?_ (add_le_add (mean fun _ o => c _ (lV a o)).le (mul_le_mul_of_nonneg_left (size _ μ0) (by positivity))))
    have one := sum_le_sum (s := univ) fun S _ => mul_le_mul_of_nonneg_left (near a S T).2 (rk_nonneg (φ.tgt S))
    have two : ∑ S, rk (φ.tgt S) * (ε * X.μ ^ #S) ≤ ε * φ.size (X.μ ^ #·) := by
      rw [Formula.size, mul_sum]; exact sum_le_sum fun S _ => by linarith [mul_nonneg (mul_nonneg e0 (μ0 S)) (rk_nonneg (φ.src S))]
    simp only [Formula.coker, mul_sub, mul_add, sum_add_distrib, sum_sub_distrib, mul_sum, mul_left_comm _ (O.p T _)] at one ⊢
    rw [sum_comm] at one; linarith [lower a T φ o]
  · constructor
    · obtain ⟨φ, o, -, r⟩ := pk.exists_block (U := (O.sites <| toLeft ·)) (fun _ _ l => output_mono O (toLeft_subset_toLeft l)) (fun _ => count _) (disjSum_mono l (le_refl T))
        le kA kZ (by simpa) (by simpa)
      rw [← r _ (lw a), ← r _ (lf a), ← formula_map φ O.base.toHom ν (O.flat a) (fun _ => c₂ _) (fun _ => ⟨rfl, rfl⟩) rfl,
        ← formula_map φ (O.up.comp e).toHom ψ (O.wild a) (fun _ => c₁ _) (fun _ => ⟨rfl, rfl⟩) rfl]; exact O.rank_le a φ o
    obtain ⟨φ, o, size, r⟩ := pw.exists_block (output_mono O) count l le (sub𝔽 kA) (kZ.mono sub𝔽) oA oZ
    refine ((eW a T φ).trans (r _ (lW a T))).ge.trans ((O.wild_rank_le a T φ o).trans (add_le_add (congrArg _ (sum_congr rfl fun R m => ?_)).le
      (mul_le_mul_of_nonneg_left (size _ μ0) e0)))
    exact congrArg (· / _) (.trans (formula_map φ _ ψ _ (fun _ => rfl) (by subst hY; exact fun _ => ⟨rfl, rfl⟩) (by subst hY; rfl))
      (r ((Y a).comap (Finset.map (picked O.pick) · ∪ R) fun _ _ l => union_subset_union_left (map_subset_map.2 l))
        fun S => have := lY a S (mem_filter.1 m).2; ⟨this.1, this.2⟩))
  refine le_of_eq_of_le ?_ (O.defect a i S n)
  rw [← Cx.size_map ν, show (O.flat a).toTwoTermComplex.koszul ⊤ (.ofFn .inr) = (O.flat a).toTwoTermComplex.koszul (Sum.elim (O.base <| O.x ·) ⊤) (.ofFn .inr) from
    List.foldr_ext _ _ _ (by simp), ← show ∀ (X : Cx O.N (Finset (Fin h × Fin s ⊕ Fin h))) x l m, X.koszul x (l ++ m) = (X.koszul x m).koszul x l from
      fun _ _ _ _ => List.foldr_append, koszul_map]
  congr 2; ext1 (k | k) <;> simp [x, show ∀ k : Fin h × Fin s, picked O.pick k = (k, O.pick k.1) from fun _ => rfl, c₂]

theorem exists_samples [IsRich K] {χ : SitedFieldEmbedding K Ω} {τ : SitedFieldEmbedding O.F' Ω} {ν : SitedFieldEmbedding O.N Ω} (c₁ : (τ.comp O.up).comp e = χ) (c₂ : ν.comp O.base = χ) (e0 : 0 ≤ ε)
    {g : Bool → Equiv.Perm Site} (one : g false = 1) (far : Disjoint (sitesOfOutput O) (g true '' sitesOfOutput O)) {Y zone : Bool → _}
    (hY : ∀ b a, (X.Y a).map ((perm (g b)).toHom.comp (τ.comp O.up).toHom) = (Y b : α → _) a) (z : ∀ b j, (zone b : _ → Set Site) j ⊆ g b '' X.sites j) :
    ∃ σ : ∀ b, Sample h s d (Y b) (g b '' X.rest) (zone b) χ.range τ.range ν.range X.μ B ε η (n ^ (d + 1)),
      (∀ b, (σ b).all ⊆ g b '' sitesOfOutput O) ∧ ∀ a b, a ≠ b → (σ false).Joint (σ true) a b := by
  choose σ sub eS eW eF using fun b => exists_sample O e0 (placed χ (g b)) (placed τ _) (placed ν _) (fun Z => congr(perm _ ($c₁ Z))) (fun Z => congr(perm _ ($c₂ Z)))
    (funext (hY b)) (z b)
  refine ⟨σ, sub, fun a b n Λ _ P c pres => ?_⟩
  have lies {D E : Diagram Ω (Finset _)} (x : D.LiesOn ((σ false).sites ·.toLeft)) (y : E.LiesOn ((σ true).sites ·.toLeft)) :
      (D.mul E).LiesOn (fun S : Finset (_ ⊕ Fin h) × Finset (_ ⊕ Fin h) => (σ false).sites S.1.toLeft ∪ (σ true).sites S.2.toLeft) ∧
        ∀ S, (D.mul E).rank S = D.rank S.1 * E.rank S.2 := by
    refine ⟨fun S => ?_, fun S => (congrArg (· / _) (Obj.dim_mul (X := D.obj S.1) (Y := E.obj S.2) ⟨(x _).1, (x _).2⟩ (.on ⟨(y _).1, (y _).2⟩ ?_))).trans (mul_div_mul_comm ..)⟩
    · exact Pair.In.mul (A := (_, _)) (B := (_, _)) ((x _).imp On.inl On.inl) ((y _).imp On.inr On.inr)
    simpa only [eS, one, Equiv.Perm.coe_one, Set.image_id] using (far.mono (output_subset O _) (Set.image_mono (output_subset O _))).subset_compl_left
  obtain ⟨φ, o, -, r⟩ := IsPres.exists_formula (h := pres) (R := fun _ => ⊥) χ.rich_range χ.toEmb range_iff.1
    (by exact fun _ _ l => Set.union_subset_union ((σ _).mono (toLeft_subset_toLeft l.1)) ((σ _).mono (toLeft_subset_toLeft l.2)))
    (fun _ => by simp only [eS]; exact .union (((countable_output O).mono (output_subset O _)).image _) (((countable_output O).mono (output_subset O _)).image _))
    χ.on_iff.1 fun _ => ⟨Class.bot _, Class.bot _, bot_le⟩
  have x := lies ((σ _).wild_spec a).1 ((σ _).wild_spec b).1; have y := lies ((σ _).flat_spec a).1 ((σ _).flat_spec b).1
  dsimp only; rw [← r _ x.1, ← r _ y.1]; simp only [Formula.coker, x.2, y.2, Sample.rank_eq]
  refine sub_le_sub_left (le_of_eq_of_le (formula_map φ _ ν.toEmb _ (fun _ => congr($c₂ _)) ?_ ?_).symm ((O.rank_mul_le a b (g true) φ n
    (far.mono (output_subset O _) (Set.image_mono (output_subset O _))) (by simpa only [eS, one, Equiv.Perm.coe_one, Set.image_id] using o)).trans_eq
      (formula_map φ _ τ.toEmb _ (fun _ => congr($c₁ _)) ?_ ?_))) _ <;> simp [eW, eF, one]

end SteinbergForms.ModuleWords
