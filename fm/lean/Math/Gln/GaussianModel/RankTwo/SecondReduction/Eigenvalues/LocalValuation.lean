import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.ApproximateActions
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.RankContraction
import Gln.GaussianModel.MaassForms.RichFields.Subfield

noncomputable section
namespace RankTwoForms.Eigen
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Equiv Topology
open scoped ENNReal NNReal

variable {Ω : Lin} [Tensor Ω] {ι κ : Type} [Finite ι] [Finite κ] {R S : Set Site} {F : SubField Ω} {B : Class Ω}

def moved (S : Set Site) (Q : Class Ω) : SubField Ω where
  Mem X := ∀ᶠ U in Site.large, ∀ k : Perm Site, Set.MapsTo k U S → Q.closure (perm k X)
  top := .of_forall fun _ _ _ => by simpa using Class.top _
  inf x y := (x.and y).mono fun _ h k m => by simpa using Class.inf _ (h.1 k m) (h.2 k m)
  map x := x.mono fun _ h k m => by simpa using Class.map _ (h k m)
  comap x := x.mono fun _ h k m => by simpa using Class.comap _ (h k m)
  closed _ _ := IsSeqClosed.isClosed fun Y X x l => by
    have h := eventually_countable_forall.2 fun n => show ∀ᶠ U in Site.large, ∀ k : Perm Site, Set.MapsTo k U S → Q.closure (perm k (Y n)) from x n
    show ∀ᶠ U in Site.large, ∀ k : Perm Site, Set.MapsTo k U S → Q.closure (perm k X)
    exact h.mono fun _ h k m => (Q.closed_closure _).mem_of_tendsto (((perm k).continuous.tendsto _).comp l) (.of_forall fun n => h n k m)
  perm_mem g _ x := by
    obtain ⟨U, u, h⟩ := Site.exists_large x
    exact (Site.eventually_subset (u.image g)).mono fun _ l k m => by simpa only [perm_mul] using h (k * g) fun t n => m (l ⟨t, n, rfl⟩)

theorem moved_iff {Q : Class Ω} {X : Ω.Sub ι} : moved S Q X ↔ ∀ᶠ U in Site.large, ∀ k : Perm Site, Set.MapsTo k U S → Q.closure (perm k X) := .rfl

theorem exists_perms (r : R.Countable) (s : S.Countable) (d : Disjoint R S) : ∃ G : Set (Perm Site), G.Countable ∧ (∀ g ∈ G, ∀ t ∈ R, g t = t) ∧
    ∀ U ⊆ S, U.Finite → ∀ k : Perm Site, Set.MapsTo k U S → ∃ g ∈ G, ∀ t ∈ U, k t = g t := by
  have := s.to_subtype
  have := (Set.countable_ofPred_finite_subset s).to_subtype
  have (U : {U : Set Site | U.Finite ∧ U ⊆ S}) : Finite U.1 := U.2.1
  let p (i : Σ U : {U : Set Site | U.Finite ∧ U ⊆ S}, U.1 → S) (g : Perm Site) := (∀ t ∈ R, g t = t) ∧ ∀ t, i.2 t = g t
  refine ⟨Set.range (fun i => Classical.epsilon (p i)) ∩ {g | ∀ t ∈ R, g t = t}, (Set.countable_range _).mono Set.inter_subset_left, fun _ m => m.2, fun U l f k m => ?_⟩
  obtain ⟨g, a, b⟩ := Site.exists_glue₂ r f.countable 1 k (d.mono_right l) (by simpa using d.mono_right m.image_subset)
  have h := Classical.epsilon_spec (p := p ⟨⟨U, f, l⟩, fun t => ⟨k t, m t.2⟩⟩) ⟨g, a, fun t => (b t t.2).symm⟩
  exact ⟨_, ⟨⟨_, rfl⟩, h.1⟩, fun t n => h.2 ⟨t, n⟩⟩

theorem exists_section (compl : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, B X → ∃ C, B C ∧ IsCompl X C) {X : Ω.Sub ι} (x : B X) (f : Mat ι κ) :
    ∃ b : Ω.Map κ ι, B.HasMap b ∧ (∀ y, b y ∈ X) ∧ ∀ y ∈ X.map f, f.app (b y) = y := by
  obtain ⟨C, c, i⟩ := compl (B.inf x (B.comap (f := f) B.bot))
  obtain ⟨D, d, j⟩ := compl (B.map (f := f) x)
  have ex y : ∃ v ∈ X ⊓ C, f.app v = projAlong j y := by
    obtain ⟨v, m, e⟩ := mem_map.1 (projAlong_mem j y)
    exact ⟨v - projAlong i v, Lin.Sub.mem_inf.2 ⟨sub_mem m (projAlong_mem i v).1, sub_projAlong_mem i v⟩,
      by rw [map_sub, e, mem_bot.1 (mem_comap.1 (projAlong_mem i v).2), sub_zero]⟩
  choose b m e using ex
  have key y v : v ∈ X ⊓ C ∧ y - f.app v ∈ D ↔ b y = v := by
    refine ⟨fun ⟨p, q⟩ => ?_, fun h => h ▸ ⟨m y, by simp [e]⟩⟩
    have := sub_mem (m y) p
    exact sub_eq_zero.1 (mem_bot.1 (i.disjoint.le_bot ⟨⟨this.1, by simp [e, (projAlong_eq_iff j).2 ⟨⟨v, p.1, rfl⟩, q⟩]⟩, this.2⟩))
  let G : Ω.Sub (κ ⊕ ι) := (X ⊓ C).comap .snd ⊓ D.comap (.fst - f.comp .snd)
  obtain ⟨b, rfl⟩ : ∃ a : Ω.Map κ ι, ⇑a = b := ⟨⟨b, G, fun y v => by simpa [G, Lin.Sub.Rel] using key y v⟩, rfl⟩
  refine ⟨b, ?_, fun y => (m y).1, fun y h => by rwa [e, projAlong_eq_self]⟩
  rw [Class.HasMap, show b.graph = G by ext; rw [Lin.Map.mem_graph, ← key]; simp [G]]; unfold G; in_class

variable (R F B) in
structure Skeleton where
  S : Set Site
  countable_S : S.Countable
  infinite : S.Infinite
  disjoint : Disjoint R S
  Q : Class Ω
  countable : Q.IsCountable
  le : Q ≤ F.toClass
  finite {ι : Type} [Finite ι] {X : Ω.Sub ι} : Q X → ∃ U ⊆ S, U.Finite ∧ On U X
  dense {ι : Type} [Finite ι] {X : Ω.Sub ι} : F X → ∃ k, Q.closure (perm k X)
  near (X : Q.Members) : ℕ → Ω.Sub (Fin X.1)
  tendsto (X) : Filter.Tendsto (near X) .atTop (𝓝 X.2.1)
  sect (X : Q.Members) (n : ℕ) {m} : Mat (Fin X.1) (Fin m) → Ω.Map (Fin m) (Fin X.1)
  spec (X n) {m} (f : Mat _ (Fin m)) : B.HasMap (sect X n f) ∧ (∀ y, sect X n f y ∈ near X n) ∧ ∀ y ∈ (near X n).map f, f.app (sect X n f y) = y

theorem exists_skeleton (r : R.Countable) (s : S.Countable) (d : Disjoint R S) {E : Type} [Countable E] {e : E → Type} [∀ a, Finite (e a)] {Y : ∀ a, Ω.Sub (e a)}
    (compl : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, B X → ∃ C, B C ∧ IsCompl X C)
    (copy : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι} {g : Perm Site}, (∀ t ∈ R, g t = t) → B X → B (perm g X))
    (y : ∀ a, B.closure (Y a)) (o : ∀ a, ∃ U ⊆ S, U.Finite ∧ On U (Y a)) :
    ∃ k : Skeleton R (.gen Y) B, S ⊆ k.S ∧ ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, SubField.gen Y X → On S X → k.Q.closure X := by
  obtain ⟨u, i, new⟩ := Site.exists_new ℕ (r.union s)
  have inf := Set.infinite_range_of_injective i
  have c := s.union (Set.countable_range u)
  have d' : Disjoint R (S ∪ .range u) := by grind
  obtain ⟨G, g, fix, all⟩ := exists_perms r c d'
  have := g.to_subtype
  choose U l f o using o
  let Z (p : {p : G × E // Set.MapsTo p.1.1 (U p.2) (S ∪ .range u)}) := perm p.1.1.1 (Y p.1.2)
  have le : SubField.gen Y ≤ moved (S ∪ .range u) (.gen Z) := SubField.gen_le.2 fun a => moved_iff.2 <| (Site.eventually_subset (f a).countable).mono fun _ h k m => by
    obtain ⟨g, n, e⟩ := all _ (Set.subset_union_of_subset_left (l a) _) (f a) k (m.mono_left h)
    rw [On.congr (o a) e]; exact subset_closure (Class.gen_self Z ⟨(⟨g, n⟩, a), fun t p => e t p ▸ m (h p)⟩)
  have near : Class.gen Z ≤ B.closure := Class.gen_le.2 fun p => map_mem_closure (perm _).continuous (y _) fun _ => copy (fix _ p.1.1.2)
  choose N b lim using fun X : (Class.gen Z).Members => Class.closure_iff_seq.1 (near X.2.2)
  choose σ spec using fun X n m => exists_section (κ := Fin m) compl (b X n)
  let fin : Class Ω := ⟨fun X => ∃ U ⊆ S ∪ .range u, U.Finite ∧ On U X, ⟨∅, by simp⟩,
    fun ⟨_, l, f, o⟩ ⟨_, l', f', o'⟩ => ⟨_, Set.union_subset l l', f.union f', Class.inf _ (On.inl o) (On.inr o')⟩,
    fun ⟨_, l, f, o⟩ => ⟨_, l, f, Class.map _ o⟩, fun ⟨_, l, f, o⟩ => ⟨_, l, f, Class.comap _ o⟩⟩
  refine ⟨⟨_, c, inf.mono Set.subset_union_right, d', .gen Z, Class.isCountable_gen Z, Class.gen_le.2 fun _ => SubField.perm_mem _ _ (SubField.gen_self Y _),
    fun x => (Class.gen_le (P := fin)).2 (fun p => ⟨_, p.2.image_subset, (f _).image _, On.image (o _) _⟩) x, fun x => ?_, N, lim, fun X n _ => σ X n _, fun X n _ => spec X n _⟩,
    Set.subset_union_left, fun x o => ?_⟩ <;> obtain ⟨V, v, h⟩ := Site.exists_large (le x)
  · exact (exists_mapsTo v (inf.mono Set.subset_union_right)).imp h
  · obtain ⟨k, f, m⟩ := exists_perm_into s v inf (by grind)
    exact On.fixed o f ▸ h k fun t _ => by grind

namespace Skeleton
variable (k : Skeleton R F B) {K : Lin} [Tensor K] [ValuedField K]

abbrev Index := Σ (X : k.Q.Members) (m : ℕ), Mat (Fin X.1) (Fin m) × ℕ

instance : Countable k.Index := have := k.countable.members; inferInstance

def oper (j : k.Index) : BundledOperator Ω := ⟨k.sect j.1 j.2.2.2 j.2.2.1⟩

def loss (ψ : Maass.PPoint F K) (j : k.Index) : ℝ≥0∞ :=
  ⨆ θ > 0, .ofReal (θ * (rk (j.1.2.1.map j.2.2.1) - test θ j.2.2.1 (ψ j.1.2.1) - 2 * dist (k.near j.1 j.2.2.2) j.1.2.1))

omit k in
theorem loss_le (f : Mat ι κ) {X Y : Ω.Sub ι} {X' Y' : K.Sub ι} (h : dist X' Y' ≤ dist X Y) {θ : ℝ} (p : 0 < θ) :
    rk (X.map f) - test θ f X' ≤ rk (Y.map f) - test θ f Y' + 2 * dist X Y := by
  linarith [(abs_le.1 (abs_test_sub_le f X' Y' p)).1, distMod_le_dist X' Y' p, dist_map_le f X Y, excess_le_dist₂ (X.map f) (Y.map f), excess_eq_rank_sub_rank_inf₂ (X.map f) (Y.map f),
    rk_mono (inf_le_right : X.map f ⊓ Y.map f ≤ _)]

theorem exists_index (f : Mat ι κ) {X} (x : F X) {ε : ℝ} (p : 0 < ε) : ∃ j, ∀ {K : Lin} [Tensor K] [ValuedField K] (ψ : Maass.PPoint F K), ∀ θ > 0,
    .ofReal (θ * (rk (X.map f) - test θ f (ψ X) - ε)) ≤ k.loss ψ j := by
  obtain ⟨g, m⟩ := k.dense x
  obtain ⟨Y, y, d⟩ := Class.closure_iff.1 m (ε / 4) (by positivity)
  let e := Finite.equivFin ι; let e' := Finite.equivFin κ
  let Z : k.Q.Members := ⟨_, Y.reindex e, k.Q.reindex y⟩
  obtain ⟨n, d'⟩ := (Metric.tendsto_nhds.1 (k.tendsto Z) (ε / 4) (by positivity)).exists
  refine ⟨⟨Z, _, (Mat.pull e'.symm).comp (f.comp (.pull e)), n⟩, fun ψ θ q => le_iSup₂_of_le θ q (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ q.le))⟩
  have r {M : Lin} [Ranked M] (X : M.Sub ι) : rk ((X.reindex e).map ((Mat.pull e'.symm).comp (f.comp (.pull e)))) = rk (X.map f) := by
    rw [← rk_reindex e' (X.map f), reindex_eq_map, reindex_eq_map]; congr 1; ext; simp
  have := loss_le f (ψ.dist_le (F.perm_mem g x) (k.le y)) q
  rw [ψ.map_perm g x, test_perm, ← Hom.map_map, Emb.rk_eq] at this
  dsimp only [Z] at d' ⊢
  rw [ψ.map_reindex e (k.le y), r, test_eq_rk _ (reindex ..) q, Lax.map_reindex, r, ← test_eq_rk _ _ q]; linarith

theorem exists_emb (ψ : Maass.PPoint F K) (h : ∀ j, k.loss ψ j ≠ ∞) : ∃ σ : PartialFieldEmb F K, σ.toPPoint = ψ := by
  refine ⟨ψ.toPartialFieldEmb fun ι _ X Y x y => ?_, rfl⟩
  rw [Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, ← ψ.map_prod x y]
  refine le_of_forall_pos_le_add fun ε p => ?_
  obtain ⟨j, l⟩ := k.exists_index (.fst + .snd) (F.toClass.prod x y) (half_pos p)
  obtain ⟨θ, q, big⟩ := ((Filter.eventually_gt_atTop 0).and ((Filter.tendsto_id.atTop_mul_const (half_pos p)).eventually_gt_atTop (k.loss ψ j).toReal)).exists
  linarith [lt_of_mul_lt_mul_left (((ENNReal.ofReal_le_iff_le_toReal (h j)).1 (l ψ θ q)).trans_lt big) q.le, test_le_rk_map (.fst + .snd) (ψ (X.prod Y)) q]

omit [Tensor Ω] k in
theorem projection {X : Ω.Sub ι} {e : Ω.Map ι ι} (h : (∀ y, e y ∈ X) ∧ ∀ y ∈ X.map 1, (1 : Mat ι ι).app (e y) = y) : e.comp e = e ∧ e.range = X := by
  simp only [Lin.Sub.map_one, Mat.one_app] at h
  exact ⟨Lin.Map.ext fun y => h.2 _ (h.1 y), by ext; simpa using ⟨fun ⟨y, e⟩ => e ▸ h.1 y, fun m => ⟨_, h.2 _ m⟩⟩⟩

variable {O J : Type} [Countable O] [Countable J] {s t : J → Type} [∀ j, Finite (s j)] [∀ j, Finite (t j)] {o : O → Type} [∀ a, Finite (o a)]

set_option maxHeartbeats 400000 in
theorem eventually_emb (A : Actions Ω R) (le : B ≤ A.P) (G : ∀ j, Ω.Map (s j) (t j)) (hG : ∀ j, A.P.HasMap (G j) ∧ ∃ U ⊆ k.S, U.Finite ∧ On U (G j).graph)
    (π : ∀ a, Ω.Map (o a) (o a)) (hπ : ∀ a, B.HasMap (π a) ∧ (1 - π a).comp (1 - π a) = 1 - π a ∧ k.Q.closure (π a).ker) :
    ∀ᶠ w in A.l, ∀ (c : k.Index ⊕ O → ℝ≥0) (C), (∀ j, c j ≠ 0) → C ≠ ∞ → ∑' j, c j * poleLen (A.x w (Sum.elim k.oper (⟨π ·⟩) j).a.graph) < C →
      ∃ (V : ValuedExt (A.K w)) (σ : PartialFieldEmb F V.Ω), (∀ j, c (.inl j) * k.loss σ.toPPoint j ≤ C) ∧
        (∀ a, On Rᶜ (A.x w (π a).ker) → σ (π a).ker = V.emb (A.x w (π a).ker)) ∧
        ∀ I : Set J, (∀ j ∈ I, poleLen (A.x w (G j).graph) = 0) →
          ∃ G' : ∀ j : I, V.Ω.Sub (s j ⊕ t j), (∀ j, poleLen (G' j) = 0) ∧ Specialises σ (fun j : I => (G j).graph) G' := by
  have := k.countable.members
  obtain ⟨H, cH, fix, all⟩ := exists_perms A.countable k.countable_S k.disjoint
  choose U l fin oU using fun X : k.Q.Members => k.finite X.2.2
  choose T cT oT using fun X n => A.exists_on (k.sect X n (m := X.1) 1).graph
  have cV X : ((⋃ n, T X n) \ (R ∪ U X)).Countable := (Set.countable_iUnion (cT X)).mono sdiff_le
  choose g fg dg using fun X => exists_copy (A.countable.union (fin X).countable) (cV X) (cV X) disjoint_sdiff_self_right
  choose mG UG lG fG oG using hG
  filter_upwards [eventually_countable_forall.2 fun j => A.eventually_on (mG j) (fG j).countable (oG j), A.eventually_hom (G := H ∪ .range g) (Sum.elim (Sum.elim k.oper (⟨π ·⟩)) (⟨G ·⟩))
    (Sum.rec (Sum.rec (fun _ => le (k.spec ..).1) fun a => le (hπ a).1) mG) (cH.union (Set.countable_range g))
    (by rintro _ (m | ⟨X, rfl⟩); exacts [fix _ m, fun t m => fg X t (.inl m)])] with w onG h c C c0 top sum
  obtain ⟨V, φ, ranks, h⟩ := h (Sum.elim c 0) C top (by rw [ENNReal.summable.tsum_sum ENNReal.summable]; simpa using! sum)
  replace ranks := contracts_ranges ranks
  have val j := h (.inl j) fun e => ENNReal.ne_top_of_tsum_ne_top sum.ne_top j (ENNReal.mul_eq_top.2 (.inl ⟨by simpa using c0 j, e⟩))
  have val' X n {m} (f : Mat _ (Fin m)) : ∃ b, φ.Rel (k.sect X n f) b ∧ c (.inl ⟨X, m, f, n⟩) * poleLen b.graph ≤ C ∧ A.Image w φ (H ∪ .range g) (k.sect X n f) b :=
    val (.inl ⟨X, m, f, n⟩)
  choose b rel pole image using @val'
  have proj X n := projection (k.spec X n (m := X.1) 1).2
  have mem X n : (k.near X n, (b X n 1).range) ∈ ranges φ _ := ⟨_, _, rel X n 1, (proj X n).1, (proj X n).2, rfl⟩
  have member (X : k.Q.Members) : ∃ X', (X.2.1, X') ∈ (ranges φ).close _ ∧ (X.2.1, X') ∈ (ranges φ).close.saturate k.S _ := by
    obtain ⟨X', lim⟩ := ranks.exists_tendsto (mem X) (k.tendsto X)
    have copy {p} (m : p ∈ H ∪ .range g) : (perm p X.2.1, perm p X') ∈ (ranges φ).close _ :=
      mem_closure_of_tendsto ((((perm p).continuous.tendsto _).comp (k.tendsto X)).prodMk_nhds (((perm p).continuous.tendsto _).comp lim)) (.of_forall fun n =>
        ⟨_, _, (image X n 1).copy p m, by rw [← Hom.onMap_comp, (proj X n).1], by simp [← (proj X n).2], by simp⟩)
    have base := mem_closure_of_tendsto ((k.tendsto X).prodMk_nhds lim) (.of_forall (mem X))
    have lies : On (U X) X' := On.of_copy (On.of_tendsto lim (.of_forall fun n => Class.HasMap.image ((image X n 1).on (On.mono (oT X n w) (by
      have := Set.subset_iUnion (T X) n; grind))) (Class.top _))) (fun t m => fg X t (.inr m)) (dg X)
        (ranks.close.unique (copy (.inr ⟨X, rfl⟩)) (by rwa [On.fixed (oU X) fun t m => fg X t (.inr m)]))
    refine ⟨X', base, U X, fin X, oU X, lies, fun p m => ?_⟩
    obtain ⟨q, m, e⟩ := all _ (l X) (fin X) p m
    simpa only [On.congr (oU X) e, On.congr lies e] using copy (.inl m)
  replace member {ι : Type} [Finite ι] (X : Ω.Sub ι) (x : k.Q X) : ∃ X', (X, X') ∈ (ranges φ).close _ ∧ (X, X') ∈ (ranges φ).close.saturate k.S _ := by
    let e := Finite.equivFin ι
    have back {X : Ω.Sub ι} {X'} (m : (X.reindex e, X') ∈ (ranges φ).close _) : (X, X'.reindex e.symm) ∈ (ranges φ).close _ := by
      convert map_mem_closure (f := fun p : Ω.Sub _ × V.Ω.Sub _ => (p.1.reindex e.symm, p.2.reindex e.symm)) (by unfold reindex; fun_prop) m fun _ => ranges_reindex _
      ext; simp
    obtain ⟨X', m, U, f, p, q, h⟩ := member ⟨_, X.reindex e, k.Q.reindex x⟩
    exact ⟨_, back m, U, f, (Class.reindex_iff _).1 p, Class.reindex _ q, fun g m => by
      simpa only [Lax.map_reindex] using back (X := perm g X) (X' := perm g X') (by simpa only [Lax.map_reindex] using h g m)⟩
  obtain ⟨ψ, sat⟩ := ranks.close.exists_point k.infinite k.dense fun X x => (member X x).imp fun _ => And.right
  have big := (ranks.close.saturate k.infinite).close
  have near {ι : Type} [Finite ι] {X : Ω.Sub ι} (x : k.Q.closure X) : (X, ψ X) ∈ (ranges φ).close _ := by
    obtain ⟨Y, y, lim⟩ := Class.closure_iff_seq.1 x
    refine isClosed_closure.mem_of_tendsto (lim.prodMk_nhds (ψ.tendsto (.of_forall fun n => k.le (y n)) (F.closed.closure_le.2 k.le x) lim)) (.of_forall fun n => ?_)
    obtain ⟨Y', p, q⟩ := member _ (y n)
    rwa [big.unique (subset_closure q) (sat (k.le (y n)))] at p
  have small j : c (.inl j) * k.loss ψ j ≤ C := by
    obtain ⟨X, m, f, n⟩ := j
    refine le_trans (mul_le_mul_right (iSup₂_le fun θ (p : 0 < θ) => ?_) _) (pole X n f)
    refine le_trans ?_ (loss_le_poleLen ranks (mem X n) (rel X n f) (k.spec X n f).2.1 (k.spec X n f).2.2 p)
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ p.le)
    rw [sub_le_iff_le_add, dist_comm]
    exact loss_le f (ranks.close.dist_le (near (subset_closure X.2.2)) (subset_closure (mem X n))) p
  obtain ⟨σ, rfl⟩ := k.exists_emb ψ fun j e => top (by simpa [e, c0] using small j)
  refine ⟨V, σ, small, fun a off => ?_, fun I int => ?_⟩
  · obtain ⟨v, r, -, i⟩ : ∃ v, φ.Rel (π a) v ∧ _ ∧ A.Image w φ (H ∪ .range g) (π a) v := val (.inr a)
    have r' := OpHom.Rel.one.sub r
    have m : ((π a).ker, v.ker) ∈ ranges φ _ := ⟨_, _, r', (hπ a).2.1, by rw [range_eq_ker (hπ a).2.1, sub_sub_cancel],
      by rw [range_eq_ker (idempotent r' (hπ a).2.1), sub_sub_cancel]⟩
    exact (ranks.close.unique (near (hπ a).2.2) (subset_closure m)).trans (i.old off (ranks.rk_eq m).le)
  · have (j : I) : ∃ v, φ.Rel (G j) v ∧ A.Image w φ (H ∪ .range g) (G j) v :=
      (h (.inr j.1) ((int j j.2).trans_ne ENNReal.zero_ne_top)).imp fun _ h => ⟨h.1, h.2.2⟩
    choose v r i using this
    have m (j : I) : ((G j).graph, (v j).graph) ∈ (ranges φ).saturate k.S _ := by
      have lies := (i j).on (onG j)
      refine ⟨_, fG j, oG j, lies, fun p m => ?_⟩
      obtain ⟨q, m, e⟩ := all _ (lG j) (fG j) p m
      dsimp only; rw [On.congr (oG j) e, On.congr lies e, Hom.map_graph, Hom.map_graph]; exact ranges_graph ((i j).copy q (.inl m))
    refine ⟨fun j => (v j).graph, fun j => (i j).integral (int j j.2), by simp, fun p j X x => ?_⟩
    have y := subset_closure (saturate_sigma fun a => saturate_perm (p a) (m (j a)))
    have := big.excess_le_of_mem y (sat x)
    rwa [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, big.rk_eq y, sub_le_sub_iff_left] at this

end Skeleton
end RankTwoForms.Eigen
