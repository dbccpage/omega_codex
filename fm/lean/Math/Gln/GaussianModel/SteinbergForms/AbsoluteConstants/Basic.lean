import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.ApproximateJoints
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Main
import Gln.GaussianModel.MaassForms.RichFields.UltralimitMaps

noncomputable section
namespace SteinbergForms.Absolute
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Lin.Sub
open GaussianFoundations.Laurent (Op)
open GaussianFoundations.Nullstellensatz (FlatExt SitedUltraproduct)

variable {I R R' : Type} [Ring R] [Ring R'] {k₀ k k' K K' : Lin}

section
variable [Sited k₀] [Sited k] [Sited k'] [Sited K] [Sited K'] {i : SitedFieldEmbedding k₀ k} {j : SitedFieldEmbedding k K} {graph : R → K.Sub (Unit ⊕ Unit)} {rank : R → ℝ}

@[simp] theorem norm_map (j : SitedFieldEmbedding k K) (b : Op k) : ‖b.map j.toHom‖ = ‖b‖ := by
  rw [← Op.rk_range, Op.range_map]; exact j.rk_eq _

theorem commute_of_on {k : Lin} [Tensor k] {S : Set Site} {a b : Op k} (h : On S a.graph) (h' : On Sᶜ b.graph) : Commute a b :=
  (Op.tensor (Op.apart_iff.2 ⟨S, h, h'⟩)).1

variable (k) in
protected theorem refl : Absolute (.id k) := fun Q =>
  ⟨Q.N, .id _, Q.act, fun _ => rfl, Q.norm_act, fun h => congrArg Q.act (Op.graph_inj.1 h), fun _ w o => w _ o⟩

theorem Joins.trans (h : Joins j graph rank) (a : Absolute i) : Joins (j.comp i) graph rank := fun Q => by
  obtain ⟨A⟩ := a Q
  obtain ⟨B⟩ := h ⟨A.N, A.act, A.norm_act⟩
  refine ⟨B.N, B.old.comp A.old, B.act, fun r => (B.norm_baseMap _).trans (A.norm_baseMap r), B.norm_act, fun {a b} e => ?_,
    fun c w o => B.commute c (fun _ => A.commute c w) o⟩
  exact (B.act_const (b := b.map i.toHom) (by simpa using e)).trans (congrArg B.old (A.act_const (Op.graph_map ..)))

theorem Joins.comap {j' : SitedFieldEmbedding k K'} {graph' : R' → K'.Sub (Unit ⊕ Unit)} {rank' : R' → ℝ} (h : Joins j graph rank) (f : R' →+* R)
    (r : ∀ a, rank (f a) = rank' a) (const : ∀ a X, graph' a = j' X → graph (f a) = j X) (o : ∀ a S, On S (graph' a) → On S (graph (f a))) :
    Joins j' graph' rank' := fun Q => (h Q).map fun J =>
  ⟨J.N, J.old, J.act.comp f, J.norm_baseMap, fun a => (J.norm_act _).trans (r a), fun e => J.act_const (const _ _ e), fun c w h => J.commute c w (o _ _ h)⟩

protected theorem trans (a : Absolute i) (h : Absolute j) : Absolute (j.comp i) := Joins.trans h a

theorem of_comp (σ : SitedFieldEmbedding K K') (h : Absolute (σ.comp j)) : Absolute j :=
  Joins.comap h (Op.mapHom σ.toHom) (by simp) (by simp) (by simp)

structure Imitates (j : SitedFieldEmbedding k K) (graph : R → K.Sub (Unit ⊕ Unit)) (rank : R → ℝ) (S : Set Site) (d : SitedFieldEmbedding k k') (φ : R → Op k') : Prop where
  one : φ 1 = 1
  add {a b} : On S (graph a) → On S (graph b) → φ (a + b) = φ a + φ b
  mul {a b} : On S (graph a) → On S (graph b) → φ (a * b) = φ a * φ b
  norm {a} : On S (graph a) → ‖φ a‖ = rank a
  const {a X} : On S (graph a) → graph a = j X → (φ a).graph = d X
  off {a T} : On S (graph a) → T ⊆ S → On Tᶜ (graph a) → On Tᶜ (φ a).graph

theorem Joins.of_local (h : ∀ S : Set Site, S.Countable → ∃ (k' : Lin) (_ : Sited k') (d : SitedFieldEmbedding k k') (φ : _), Absolute d ∧ Imitates j graph rank S d φ) :
    Joins j graph rank := fun Q => by
  let I := {S : Set Site // S.Countable}
  have : Nonempty I := ⟨∅, Set.countable_empty⟩
  have : IsDirectedOrder I := ⟨fun S T => ⟨⟨_, S.2.union T.2⟩, Set.subset_union_left, Set.subset_union_right⟩⟩
  choose k' _ d φ abs im using fun S : I => h S S.2
  have J (S) := (abs S Q).some
  have ev (a) : ∀ᶠ S : I in atTop, On S.1 (graph a) :=
    have ⟨T, c, o⟩ := exists_on (graph a); (eventually_ge_atTop ⟨T, c⟩).mono fun _ => On.mono o
  refine Joint.of_near atTop (fun S => (J S).old) (fun S a => (J S).act (φ S a)) (.of_hom _)
    ⟨.of_eq (by simp [(im _).one]), fun a b => .of_eq ?_, fun a b => .of_eq ?_⟩ (by simp [Joint.norm_baseMap])
    (fun a => tendsto_nhds_of_eventually_eq ?_) (fun a b e => .of_eq ?_) fun T r a c w o => .of_eq ?_
  · filter_upwards [ev a, ev b] with S x y; rw [(im S).add x y, map_add]
  · filter_upwards [ev a, ev b] with S x y; rw [(im S).mul x y, map_mul]
  · filter_upwards [ev a] with S x; rw [Joint.norm_act, (im S).norm x]
  · filter_upwards [ev a] with S x using (J S).act_const ((im S).const x e)
  · filter_upwards [ev a, eventually_ge_atTop ⟨T, c⟩] with S x l using (J S).commute c w ((im S).off x l o)

theorem exists_imitates {M : Lin} [Ranked M] {P : Class M} (e : PartialRankEmbedding P k') (ρ : R →+* Op M) {S : Set Site} {d : SitedFieldEmbedding k k'}
    (mem : ∀ {a}, On S (graph a) → P (ρ a).graph) (norm : ∀ a, ‖ρ a‖ = rank a)
    (const : ∀ {a X}, On S (graph a) → graph a = j X → e (ρ a).graph = d X)
    (off : ∀ {a T}, On S (graph a) → T ⊆ S → On Tᶜ (graph a) → On Tᶜ (e (ρ a).graph)) : ∃ φ, Imitates j graph rank S d φ := by
  choose! φ g using fun (x : Op M) (m : P x.graph) => (Op.exists_graph (Γ := e x.graph)).2
    ⟨by rw [← e.map_map _ m]; simp, by rw [← e.map_comap _ m]; simp⟩
  let ψ : Hom P.lin k' := .mk' (fun X => e (P.incl X)) (fun X Y => by rw [Hom.map_inf, e.map_inf (P.incl_mem _) (P.incl_mem _)])
    (fun f X => by rw [Hom.map_map, e.map_map _ (P.incl_mem _)]) fun f X => by rw [Hom.map_comap, e.map_comap _ (P.incl_mem _)]
  have val (y : Op P.lin) : φ (Op.mapHom P.incl y) = Op.mapHom ψ y :=
    Op.graph_inj.1 ((g _ (by simp [P.incl_mem])).trans (by simp only [Op.mapHom_apply, Op.graph_map]; rfl))
  have lift {a} (o : On S (graph a)) : ∃ y, Op.mapHom P.incl y = ρ a := by
    obtain ⟨X, h⟩ : ∃ X, P.incl X = (ρ a).graph := ⟨P.toLin _ (mem o), rfl⟩
    obtain ⟨y, rfl⟩ := (Op.exists_graph (Γ := X)).2 ⟨P.emb.eq_iff.1 (show P.incl _ = P.incl _ by simp [h]), P.emb.eq_iff.1 (show P.incl _ = P.incl _ by simp [h])⟩
    exact ⟨y, Op.graph_inj.1 (by simpa using h)⟩
  refine ⟨fun a => φ (ρ a), by simpa only [_root_.map_one] using val 1, fun x y => ?_, fun x y => ?_, fun {a} x => ?_, fun x h => (g _ (mem x)).trans (const x h),
    fun x l o => g _ (mem x) ▸ off x l o⟩
  · obtain ⟨⟨x, a⟩, y, b⟩ := And.intro (lift x) (lift y)
    rw [map_add, ← a, ← b, ← map_add, val, val, val, map_add]
  · obtain ⟨⟨x, a⟩, y, b⟩ := And.intro (lift x) (lift y)
    rw [map_mul, ← a, ← b, ← map_mul, val, val, val, map_mul]
  · rw [← norm, ← Op.rk_range, Op.range, g _ (mem x), ← e.map_map _ (mem x)]; exact e.rk_eq (P.map (mem x))

theorem exists_hidden {S : Set Site} (c : S.Countable) : ∃ H : Set Site, H.Countable ∧ H.Infinite ∧ Disjoint S H := by
  obtain ⟨H, a, b⟩ := Nullstellensatz.exists_infinite_sites
  obtain ⟨g, -, d⟩ := exists_perm_disjoint Set.countable_empty a c (by simp)
  exact ⟨_, a.image g, b.image g.injective.injOn, d⟩

end

variable [Tensor k] {𝒰 : Ultrafilter I} {F : I → Lin} [∀ i, Tensor (F i)] [∀ i, Complete (F i)] [∀ i, IsRich (F i)]

theorem uprod {j : ∀ i, SitedFieldEmbedding k (F i)} (h : ∀ i, Absolute (j i)) : Absolute (SitedFieldEmbedding.ulim 𝒰 j) := by
  have mat (n : ℤ) {L : Lin} : (n : Op L).graph = relOfMat (.of fun x i => n • x i) := by
    ext v; rw [← Sum.elim_comp_inl_inr v]
    exact Op.rel_graph.trans (.trans (by simp [funext_iff, Unique.forall_iff]) rel_relOfMat.symm)
  let A : Set ((∀ i, Op (F i)) × Op (FieldUltraproduct 𝒰 F)) := {p | (HasLim fun i => (p.1 i).graph) ∧ (ulim 𝒰 fun i => (p.1 i).graph) = p.2.graph}
  have int (n : ℤ) : ↑n ∈ A := by
    simp only [A, Set.mem_ofPred_eq, Prod.fst_intCast, Prod.snd_intCast, Pi.intCast_apply, mat, ultralimit_relOfMat, and_true]; infer_instance
  have mul {p q} : p ∈ A → q ∈ A → p * q ∈ A := fun ⟨_, a⟩ ⟨_, b⟩ => by
    simp only [A, Set.mem_ofPred_eq, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, Op.graph_mul, ultralimit_relComp, a, b, and_true]; infer_instance
  have add {p q} : p ∈ A → q ∈ A → p + q ∈ A := fun ⟨_, a⟩ ⟨_, b⟩ => by
    simp only [A, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Pi.add_apply, Op.graph_add, ultralimit_relComp, ultralimit_relProd, ultralimit_relOfMat, a, b, and_true]
    infer_instance
  refine Joins.limit 𝒰 h ⟨⟨⟨⟨A, mul⟩, by simpa using int 1⟩, add, by simpa using int 0⟩, fun h => by simpa using mul (int (-1)) h⟩ norm_op_zero
    ?_ (fun a b e => ⟨fun i => b.map (j i).toHom, ?_, by simp⟩) fun S a c o => ?_
  · rintro p ⟨_, e⟩
    have := tendsto_rk_ultralimit 𝒰 fun i => (p.1 i).graph.map .snd
    rwa [ultralimit_map₂, e] at this
  · exact ⟨by simp only [Op.graph_map]; exact HasLim.fEmb (X := fun _ => b.graph) j, by simp [e]⟩
  obtain ⟨f, _, -, e⟩ := exists_ultralimitMap (𝒰 := 𝒰) (F := fun i => (⊤ : SubField (F i))) (fun _ => rich_top)
    (φ := .ofGraph a.graph Op.graph_fst Op.graph_inr) (by simp)
  choose x gx using fun i => (Op.exists_graph (Γ := (f i).graph)).2 (by simp)
  obtain ⟨T, cT, oT⟩ := HasLim.exists_on fun i => (f i).graph
  obtain ⟨U, l, cU, fix⟩ := o
  obtain ⟨g, u, d⟩ := exists_perm_disjoint cU cT c (Set.subset_compl_iff_disjoint_left.1 l)
  refine ⟨fun i => g • x i, ⟨?_, by simp only [Op.graph_smul, gx, ultralimit_perm, ultralimit_graph, e, Lin.Map.graph_ofGraph, fix g u]⟩, fun i => ?_⟩
  · simp only [Op.graph_smul, gx]; infer_instance
  · have := oT i; rw [Op.graph_smul, gx]; sites

variable [Complete k] [IsRich k]

variable (𝒰 k) in
theorem upow : Absolute (udiag 𝒰 k) := by
  convert uprod (𝒰 := 𝒰) fun _ => Absolute.refl k; ext1; simp

theorem of_flatExt [Sited K] {j : SitedFieldEmbedding k K} (h : FlatExt j) : Absolute j := Joins.of_local fun S c => by
  obtain ⟨H, cH, big, d⟩ := exists_hidden c
  obtain ⟨I, 𝒰, _, k', _, _, Λ, _, ⟨e⟩⟩ := h.exists_imitation cH big
  have abs : Absolute Λ.diagonal := by
    obtain ⟨ψ, h⟩ := Λ.exists_emb (FieldUltraproduct.ultra 𝒰 fun _ => k) (fun _ => .id k) id
    have p {ι : Type} [Finite ι] (g) (X : k'.Sub ι) : ψ (perm g X) = perm g (ψ X) := by
      obtain ⟨X, x, rfl⟩ := Λ.surjective X
      have : HasLim X := ⟨x⟩
      rw [h x, ← Λ.lim_perm g x, h (Families.perm_mem _ g x)]; exact ultralimit_perm X g
    refine of_comp ⟨ψ, p⟩ ?_
    convert upow k 𝒰; ext1 ι _ X; exact h (Families.supported_const X)
  have mem {X : K.Sub (Unit ⊕ Unit)} (o : On S X) : On Hᶜ X := On.compl o d.symm
  obtain ⟨φ, im⟩ := exists_imitates (j := j) (graph := Op.graph) (S := S) (d := Λ.diagonal) e.toPartialRankEmbedding (.id _) mem (fun _ => rfl)
    (fun {a X} o h => (congrArg (e ·) h).trans (e.const (j.on_iff.1 (h ▸ mem o)))) fun {a T} o l t =>
      On.mono (e.on (mem o) t) (Set.union_subset (d.mono_left l).subset_compl_left le_rfl)
  exact ⟨k', _, _, φ, abs, im⟩

theorem of_isGalois [Tensor K] [Complete K] {j : SitedFieldEmbedding k K} (h : j.range.IsGalois) : Absolute j :=
  of_flatExt (Nullstellensatz.FlatTheory.galois rich_top h)

end SteinbergForms.Absolute
