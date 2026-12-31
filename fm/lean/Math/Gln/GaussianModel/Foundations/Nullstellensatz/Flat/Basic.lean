import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Defs
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.Matrices

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open Galois Equiv Set Filter Topology MatrixExtension

variable {V V' : ℕ → Type} {K K' L N : Lin} [Sited K] [Sited K'] [Sited L] [Sited N] {ι : Type} [Finite ι] {R S : Set Site}
  {T : ∀ n, V n → Set Site} {j : SitedFieldEmbedding K L} {B : Family V L} {τ : TermValueList (SumIndex (ElementIndices K) V)}

variable (K) in
def flatTypes (T : ∀ n, V n → Set Site) : Set (TermValueList (SumIndex (ElementIndices K) V)) := closure (typeOver (scalar K) '' {B | ∀ n a, On (T n a) (B n a)})

theorem isClosed_flatTypes : IsClosed (flatTypes K T) := isClosed_closure
theorem closure_matrixTypes : closure (matrixTypes V K S) = flatTypes K fun _ _ => S := by rw [matrixTypes_eq, flatTypes]
theorem mem_flatTypes {B : Family V (MatrixExtension K)} (o : ∀ n a, On (T n a) (B n a)) : typeOver (scalar K) B ∈ flatTypes K T := subset_closure ⟨B, o, rfl⟩

theorem flatTypes_induction {X : Type*} [TopologicalSpace X] {C : Set X} (h : τ ∈ flatTypes K T) {f : _ → X} (c : Continuous f) (k : IsClosed C)
    (m : ∀ B : Family V (MatrixExtension K), (∀ n a, On (T n a) (B n a)) → f (typeOver (scalar K) B) ∈ C) : f τ ∈ C :=
  closure_minimal (t := f ⁻¹' C) (forall_mem_image.2 m) (k.preimage c) h

theorem flatTypes_comp (h : typeOver j B ∈ flatTypes K T) (f : ∀ n, V' n → V n) :
    typeOver j (fun n a => B n (f n a)) ∈ flatTypes K fun n a => T n (f n a) :=
  restrict_typeOver j B (.id K) f ▸ flatTypes_induction h (TermValueList.continuous_restrict (.id K) f) isClosed_flatTypes fun C o => by
    rw [restrict_typeOver]; exact mem_flatTypes fun _ _ => o ..

theorem flatTypes_sharpen (h : typeOver j B ∈ flatTypes K fun _ _ => S) (s : S.Countable) (c : ∀ n a, (T n a).Countable)
    (o : ∀ n a, On (T n a) (B n a)) : typeOver j B ∈ flatTypes K T := by
  choose g f d using fun n a => Site.exists_move_off (c n a) s (s.mono (sdiff_subset (t := T n a))) disjoint_sdiff_right
  rw [flatTypes, image_eq_range, mem_closure_iff_clusterPt, ClusterPt, ← Filter.map_comap, map_neBot_iff] at h
  choose Z z e using fun (C : {C : Family V (MatrixExtension K) | ∀ n a, On S (C n a)}) n a => MatrixExtension.exists_dist_eq (C.2 n a) (On.image (C.2 n a) (g n a))
  have t := tendsto_comap (f := fun C : {C : Family V (MatrixExtension K) | ∀ n a, On S (C n a)} => typeOver (scalar K) C.1) (x := 𝓝 (typeOver j B))
  refine isClosed_flatTypes.mem_of_tendsto (f := fun C => typeOver (scalar K) (Z C)) (Family.tendsto_type_of_dist t ?_)
    (.of_forall fun C => mem_flatTypes fun n a => On.mono (z C n a) fun s m => by_contra fun k => disjoint_left.1 (d n a) ⟨m.1, k⟩ m.2)
  rintro n (X | a)
  · simpa using tendsto_const_nhds
  · simpa [e, Function.comp_def, typeOver, On.fixed (o n a) (f n a)] using
      ((TermValueList.continuous_gap (.var (.inr a)) (.copy (g n a) (.var (.inr a)))).tendsto _).comp t

theorem Flat.mem_of_on (h : Flat j B) (s : S.Countable) (f : ∀ n, V' n → V n) (o : ∀ n a, On S (B n (f n a))) :
    typeOver j (fun n a => B n (f n a)) ∈ flatTypes K fun _ _ => S :=
  flatTypes_comp (closure_matrixTypes (K := K) ▸ h S s) fun n a => ⟨f n a, o n a⟩

def Term.bot {n} : Term V n := .map (0 : Mat (Fin n) _) .top

@[simp] theorem Term.eval_bot {n} : (bot : Term V n).eval B = ⊥ := by ext; simp [bot, eq_comm]

theorem Flat.mem (h : Flat j B) (c : ∀ n a, (T n a).Countable) (o : ∀ n a, On (T n a) (B n a)) : typeOver j B ∈ flatTypes K T := by
  classical
  have : Site.large.NeBot := forall_mem_nonempty_iff_neBot.1 fun _ m => (Site.exists_large m).imp fun _ => And.right
  have t : Tendsto (fun S n a => if On S (B n a) then B n a else ⊥) Site.large (𝓝 B) :=
    tendsto_pi_nhds.2 fun n => tendsto_pi_nhds.2 fun a => tendsto_nhds_of_eventually_eq ((eventually_on (B n a)).mono fun _ o => by simp [o])
  refine isClosed_flatTypes.mem_of_tendsto (((continuous_typeOver j).tendsto _).comp t) ⟨∅, by simp, fun S _ s => ?_⟩
  refine flatTypes_sharpen ?_ s c fun n a => by dsimp only; split <;> simp [o]
  have := flatTypes_induction (closure_matrixTypes (K := K) ▸ h S s)
    (TermValueList.continuous_substOver fun n a => if k : On S (B n a) then .var (.inr ⟨a, k⟩) else .bot) (isClosed_flatTypes (T := fun _ _ => S))
    fun C o => by rw [substOver_typeOver]; exact mem_flatTypes fun n a => by split <;> simp [o]
  rw [substOver_typeOver] at this
  convert this using 2; funext n a; split <;> simp [*]

theorem Flat.of_mem (h : ∀ T : ∀ n, V n → Set Site, (∀ n a, (T n a).Countable) → (∀ n a, On (T n a) (B n a)) → typeOver j B ∈ flatTypes K T) :
    Flat j B := fun S s => by
  classical
  choose T c o using fun n a => exists_on (B n a)
  have := flatTypes_comp (h (fun n a => if On S (B n a) then S else T n a) (by grind) fun n a => by split <;> simp [*])
    fun n (a : {a // On S (B n a)}) => a.1
  rw [closure_matrixTypes]; convert this using 4 with n a; simp [a.2]

theorem flat_iff (s : S.Countable) (o : ∀ n a, On S (B n a)) : Flat j B ↔ typeOver j B ∈ closure (matrixTypes V K S) := by
  rw [closure_matrixTypes]
  exact ⟨fun h => h.mem (fun _ _ => s) o, fun h => .of_mem fun _ => flatTypes_sharpen h s⟩

theorem Flat.congr {j' : SitedFieldEmbedding K N} {B' : Family V N} (h : Flat j B) (e : typeOver j B = typeOver j' B') : Flat j' B' :=
  .of_mem fun _ c o => e ▸ h.mem c fun n a => on_of_typeOver e.symm (o n a)

@[simp] theorem flat_image (σ : SitedFieldEmbedding L N) : Flat (σ.comp j) (B.image σ) ↔ Flat j B := ⟨(·.congr (by simp)), (·.congr (by simp))⟩

theorem Flat.comp (h : Flat j B) (f : ∀ n, V' n → V n) : Flat j fun n a => B n (f n a) := fun S s => by
  rw [closure_matrixTypes]; exact h.mem_of_on s _ fun _ => Subtype.property

theorem FlatExt.family (h : FlatExt j) (B : Family V L) : Flat j B := Flat.comp h B

theorem FlatExt.of_mem (h : ∀ S : Set Site, S.Countable → ∀ V (B : Family V L), (∀ n a, On S (B n a)) → typeOver j B ∈ flatTypes K fun _ _ => S) :
    FlatExt j := fun S s => by rw [closure_matrixTypes]; exact h S s _ _ fun _ => Subtype.property

namespace FlatExt

theorem of_comp (σ : SitedFieldEmbedding L N) (h : FlatExt (σ.comp j)) : FlatExt j := (flat_image σ).1 (h.family _)

variable (K) in
theorem refl : FlatExt (.id K) := of_comp (scalar K) (of_mem fun _ _ _ _ => mem_flatTypes)

theorem flatExt_scalar_comp (h : FlatExt j) : FlatExt ((scalar L).comp j) := of_mem fun S _ V B o => by
  choose T c l o using fun n a => on_down (o n a)
  obtain ⟨σ, e⟩ := exists_join K
  simpa using flatTypes_induction ((h.family _).mem c o) MatrixExtension.continuous_type (isClosed_flatTypes (T := fun _ _ => S)) fun C o => by
    rw [type_typeOver, ← typeOver_image σ, e]; exact mem_flatTypes fun n a => σ.on (On.mono (on_up (o n a)) (l n a))

theorem flat {σ : SitedFieldEmbedding L N} {B : Family V N} (h : FlatExt j) (k : Flat σ B) : Flat (σ.comp j) B := .of_mem fun T c o => by
  simpa using flatTypes_induction (k.mem c o) (TermValueList.continuous_restrict j fun _ a => a) (isClosed_flatTypes (T := T)) fun C o => by
    rw [restrict_typeOver]; exact (h.flatExt_scalar_comp.family C).mem c o

theorem trans {σ : SitedFieldEmbedding L N} (h : FlatExt j) (k : FlatExt σ) : FlatExt (σ.comp j) := h.flat k

theorem ultra {I : Type} {𝒰 : Ultrafilter I} {M : I → Lin} [∀ i, Sited (M i)] (Λ : SitedUltraproduct 𝒰 M N) [Λ.Termwise] {j : ∀ i, SitedFieldEmbedding K (M i)}
    (h : ∀ i, FlatExt (j i)) : FlatExt (Λ.into j) := of_comp (scalar N) <| of_mem fun S s V B o => by
  have (n : ℕ) (a : V n) : ∃ Y, Families.supported M Y ∧ Λ.lim Y = down (B n a) ∧ ∀ i, On S (up (Y i)) := by
    obtain ⟨T, c, l, x⟩ := on_down (o n a)
    obtain ⟨Y, p, e⟩ := Λ.surjective (down (B n a))
    obtain ⟨U, u, y⟩ := id p
    obtain ⟨k, f, m⟩ := exists_hide c u
    exact ⟨_, Families.perm_mem _ k p, by rw [Λ.lim_perm k p, e, On.fixed x f], fun i => On.mono (on_up (On.image (y i) k)) fun _ z => l (m z).1⟩
  choose Y p e y using this
  have t := (MatrixExtension.continuous_type.tendsto _).comp (Λ.tendsto_typeOver (B := fun i n a => Y n a i) p j)
  simp only [Function.comp_def, type_typeOver, SitedUltraproduct.family, e, up_down] at t
  exact isClosed_flatTypes.mem_of_tendsto t (.of_forall fun i => ((h i).flatExt_scalar_comp.family _).mem (fun _ _ => s) (y · · i))

theorem diagonal {I : Type} {𝒰 : Ultrafilter I} (Λ : SitedUltraproduct 𝒰 (fun _ => K) N) [Λ.Termwise] : FlatExt Λ.diagonal := ultra Λ fun _ => refl K

end FlatExt

theorem Imitation.exists_fEmb {d : SitedFieldEmbedding K K'} (e : Imitation j d R) : ∃ τ : SitedFieldEmbedding L (MatrixExtension K'), τ.comp j = (scalar K').comp d ∧
    ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, On Rᶜ X → τ X = toMatrixOnSites R (e X) := by
  obtain ⟨τ, q⟩ := exists_fEmb_of_off e.countable ((toMatrixOnSites R).compPEmb e.toPartialRankEmbedding) (fun _ => On.mono (on_diff_bury (on_univ _)) fun _ => And.right)
    fun x f => (congrArg (toMatrixOnSites R ·) (e.map_perm x f)).trans (bury_perm_comm f _)
  refine ⟨τ, SitedFieldEmbedding.ext fun ι _ X => ?_, q⟩
  obtain ⟨g, x⟩ := exists_on_compl e.countable X
  rw [← (perm g).eq_iff, ← SitedFieldEmbedding.map_perm, ← SitedFieldEmbedding.map_perm, SitedFieldEmbedding.comp_apply, q (j.on x), Emb.compPEmb_apply, e.const x]
  exact bury_eq_scalar_of_on_compl (d.on x)

theorem Imitation.flatExt {d : SitedFieldEmbedding K K'} (e : Imitation j d R) (h : FlatExt d) : FlatExt j :=
  let ⟨τ, q, _⟩ := e.exists_fEmb; .of_comp τ (q ▸ h.flatExt_scalar_comp)

theorem exists_imitation_of_range {d : SitedFieldEmbedding K K'} (c : R.Countable) (τ : SitedFieldEmbedding L N) (b : Emb K' N)
    (off : ∀ {ι : Type} [Finite ι] {X : K.Sub ι}, On Rᶜ X → b (d X) = τ (j X))
    (hp : ∀ {ι : Type} [Finite ι] {g : Perm Site} (X : K'.Sub ι), (∀ s ∈ R, g s = s) → b (perm g X) = perm g (b X))
    (onto : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, On Rᶜ X → ∃ Y, b Y = τ X) : Nonempty (Imitation j d R) := by
  have inv {ι : Type} [Finite ι] (Y : K'.Sub ι) : (b.toPartialRankEmbedding ⊤).symm (b Y) = Y := (b.toPartialRankEmbedding ⊤).symm_apply_apply trivial
  have m ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄ (x : On Rᶜ X) : (b.toPartialRankEmbedding ⊤).range (τ.toPartialRankEmbedding (On Rᶜ) X) := (onto x).imp fun _ e => ⟨trivial, e⟩
  refine ⟨⟨(b.toPartialRankEmbedding ⊤).symm.comp (τ.toPartialRankEmbedding _) m, c, fun x f => ?_, fun x => ?_⟩⟩
  · obtain ⟨Y, e⟩ := onto x
    simp only [PartialRankEmbedding.comp_apply, Emb.toPEmb_apply, τ.map_perm, ← e, ← hp Y f, inv]
  · simp only [PartialRankEmbedding.comp_apply, Emb.toPEmb_apply, ← off x, inv]

theorem flatExt_of_hides {b : Emb K L} (h : Hides R j b) (c : R.Countable) : FlatExt j :=
  (exists_imitation_of_range (d := .id K) c (.id L) b h.off h.map_perm h.onto).elim (·.flatExt (.refl K))

theorem exists_ultrafilter_of_closure {A : Type} {X : Type*} [TopologicalSpace X] {f : A → X} {s x} (h : x ∈ closure (f '' s)) :
    ∃ (I : Type) (𝒰 : Ultrafilter I) (_ : Unbounded (𝒰 : Filter I)) (a : I → A), (∀ i, a i ∈ s) ∧ Tendsto (fun i => f (a i)) 𝒰 (𝓝 x) := by
  rw [image_eq_range, mem_closure_iff_clusterPt, ClusterPt, ← Filter.map_comap, map_neBot_iff] at h
  let l := (𝓝 x).comap (fun a : s => f a) ×ˢ (atTop : Filter ℕ)
  have : Unbounded l := ⟨_, tendsto_snd⟩
  exact ⟨_, .of l, inferInstance, (·.1.1), (·.1.2), (tendsto_comap.comp tendsto_fst).mono_left (Ultrafilter.of_le l)⟩

theorem flatTypes_subset (h : τ ∈ flatTypes K T) (r : R.Infinite) :
    τ ∈ closure ((fun B => MatrixExtension.type (typeOver (.id K) B)) '' {B | ∀ n a, On (hid '' R ∪ vis '' T n a) (B n a)}) := by
  classical
  refine flatTypes_induction h continuous_id isClosed_closure fun B o => ?_
  choose U c l o using fun n a => on_down (o n a)
  have t : Tendsto (fun (F : Finset (Σ n, V n)) n a => if ⟨n, a⟩ ∈ F then B n a else ⊥) atTop (𝓝 B) :=
    tendsto_pi_nhds.2 fun n => tendsto_pi_nhds.2 fun a =>
      tendsto_nhds_of_eventually_eq ((eventually_ge_atTop {⟨n, a⟩}).mono fun _ m => by simp [Finset.singleton_subset_iff.1 m])
  refine mem_closure_of_tendsto (((continuous_typeOver _).tendsto _).comp t) (.of_forall fun F => ?_)
  obtain ⟨H, n, m⟩ : ∃ H : Set Site, H.Countable ∧ ∀ p ∈ F, ∀ s, hid s ∈ U p.1 p.2 → s ∈ H :=
    ⟨_, F.countable_toSet.biUnion fun p _ => (c p.1 p.2).preimage hid.injective, fun p m _ k => mem_iUnion₂.2 ⟨p, m, k⟩⟩
  obtain ⟨w, inj⟩ := countable_iff_exists_injOn.1 n
  obtain ⟨k, e⟩ := Site.exists_extend n ((Subtype.val_injective.comp r.natEmbedding.injective).comp_injOn inj)
  refine ⟨fun n a => perm (k.viaEmbedding hid) (down (if ⟨n, a⟩ ∈ F then B n a else ⊥)), fun n a => ?_, ?_⟩
  · dsimp only; split_ifs with p
    · refine On.mono (On.image (o n a) _) (forall_mem_image.2 fun s u => ?_)
      obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := mem_range_vis_or_mem_range_hid s
      · exact .inr ⟨s, l n a u, by simp⟩
      · exact .inl ⟨k s, by simp [e s (m _ p s u)], by simp⟩
    · simp
  · refine (type_typeOver ..).trans (.trans ?_ (typeOver_image (hiddenSitePerm k) ..))
    congr 1; ext1; simp

theorem FlatExt.exists_imitation {K : Lin} [Tensor K] {j : SitedFieldEmbedding K L} (h : FlatExt j) (c : R.Countable) (r : R.Infinite) :
    ∃ (I : Type) (𝒰 : Ultrafilter I) (_ : Unbounded (𝒰 : Filter I)) (K' : Lin) (_ : Tensor K') (_ : Complete K')
      (Λ : SitedUltraproduct 𝒰 (fun _ => K) K') (_ : Λ.Termwise), Nonempty (Imitation j Λ.diagonal R) := by
  choose T n o using fun n (X : L.Sub (Fin n)) => exists_on X
  obtain ⟨I, 𝒰, _, B, b, t⟩ := exists_ultrafilter_of_closure (flatTypes_subset (Flat.mem h n o) r)
  obtain ⟨K', _, _, Λ, _⟩ := exists_fUltra 𝒰 fun _ => K
  have p k X : Families.supported (fun _ => K) (B · k X) := ⟨_, (c.image _).union ((n k X).image _), (b · k X)⟩
  have e := tendsto_nhds_unique t ((MatrixExtension.continuous_type.tendsto _).comp (Λ.tendsto_typeOver p fun _ => .id K))
  obtain ⟨τ, q, e⟩ := exists_fEmb_over (e.trans (type_typeOver ..))
  refine ⟨I, 𝒰, ‹_›, K', _, ‹_›, Λ, ‹_›, exists_imitation_of_range c τ (toMatrixOnSites R) (fun x => (bury_eq_scalar_of_on_compl (SitedFieldEmbedding.on _ x)).trans (fEmb_congr q _).symm)
    (fun X f => bury_perm_comm f X) fun {ι _ X} x => exists_bury_eq (τ.on x) ?_⟩
  rw [← mem_toFin, ← map_toFin, ← map_toFin, e, down_up]
  exact On.mono (Λ.on_lim (p ..) (.of_forall (b · _ _))) (union_subset_union_right _ (image_subset_range ..))

theorem exists_infinite_sites : ∃ R : Set Site, R.Countable ∧ R.Infinite := (infinite_univ.exists_subset_countable_infinite).imp fun _ => And.right

theorem free_of_fEmb (σ : SitedFieldEmbedding L N) {X : L.Sub ι} (h : Free (σ X)) : Free X := fun κ _ Y ⟨S, x, y⟩ => by
  rw [← σ.rk_eq]; simpa [Lin.Sub.tens] using h ⟨S, σ.on x, σ.on y⟩

theorem FlatExt.free {K : Lin} [Tensor K] {j : SitedFieldEmbedding K L} (h : FlatExt j) (X : K.Sub ι) : Free (j X) := by
  obtain ⟨R, c, r⟩ := exists_infinite_sites
  obtain ⟨_, _, _, K', _, _, Λ, _, ⟨e⟩⟩ := h.exists_imitation c r
  obtain ⟨τ, q, -⟩ := e.exists_fEmb
  exact free_of_fEmb τ ((congrArg Free (fEmb_congr q X)).mpr (free_scalar _))

end GaussianFoundations.Nullstellensatz
