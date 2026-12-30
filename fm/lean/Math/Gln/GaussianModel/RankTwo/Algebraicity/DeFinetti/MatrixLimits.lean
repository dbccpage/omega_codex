import Gln.GaussianModel.MaassForms.RemoteFields.DeFinetti.FlatPieces
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields

noncomputable section
namespace RankTwoForms.Algebraicity₂.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Equiv Set Filter Topology MatrixExtension

variable {K L N : Lin} [Tensor K] [Tensor L] [Sited N] {ι : Type} [Finite ι] {V : ℕ → Type} {S : Set Site} (e : SitedFieldEmbedding K L)

def lowTypes (S : Set Site) : Set (TermValueList (SumIndex (ElementIndices L) V)) :=
  closure ((fun B : Family V (MatrixExtension K) => typeOver (scalar L) (B.image (MatrixExtension.map e))) '' {B | ∀ n a, On S (B n a)})

variable {e} {τ : TermValueList (SumIndex (ElementIndices L) V)}

theorem mem_lowTypes {I : Type} {𝒰 : Ultrafilter I} {B : Family V (MatrixExtension (FieldUltrapower 𝒰 K))} (o : ∀ n a, On S (B n a)) :
    typeOver ((scalar _).comp (udiag 𝒰 L)) (B.image (MatrixExtension.map (e.upow 𝒰))) ∈ lowTypes e S := by
  have (n : ℕ) (a : V n) : ∃ Y : I → K.Sub (Fin n), HasLim Y ∧ ulim 𝒰 Y = down (B n a) ∧ ∀ i, On S (up (Y i)) := by
    obtain ⟨T, c, l, x⟩ := on_down (o n a)
    obtain ⟨Y, p, e⟩ := exists_ultralimit_eq (down (B n a))
    obtain ⟨U, u, y⟩ := HasLim.exists_on Y
    obtain ⟨k, f, m⟩ := exists_hide c u
    exact ⟨fun i => perm k (Y i), inferInstance, by rw [ultralimit_perm, e, On.fixed x f], fun i => On.mono (on_up (On.image (y i) k)) fun _ z => l (m z).1⟩
  choose Y p q y using this
  have t := (MatrixExtension.continuous_type.tendsto _).comp
    ((FieldUltraproduct.ultra 𝒰 fun _ => L).tendsto_typeOver (B := fun i n a => e (Y n a i)) (fun n a => HasLim.out) fun _ => .id L)
  simp only [Function.comp_def, type_typeOver] at t
  refine mem_closure_of_tendsto (t.trans_eq (congrArg _ ?_)) (.of_forall fun i => ⟨_, (y · · i), ?_⟩)
  · congr 1; funext n a; simp [MatrixExtension.map_apply, ← q, SitedUltraproduct.family, FieldUltraproduct.ultra_lim]
  · dsimp only; congr 1; funext n a; simp [MatrixExtension.map_apply]

theorem lowTypes_subset {R : Set Site} (h : τ ∈ lowTypes e S) (r : R.Infinite) :
    τ ∈ closure ((fun B : Family V K => MatrixExtension.type (typeOver (.id L) (B.image e))) '' {B | ∀ n a, On (hid '' R ∪ vis '' S) (B n a)}) := by
  classical
  refine closure_minimal (forall_mem_image.2 fun B o => ?_) isClosed_closure h
  choose U c l o using fun n a => on_down (o n a)
  have t : Tendsto (fun (F : Finset (Σ n, V n)) n a => MatrixExtension.map e (if ⟨n, a⟩ ∈ F then B n a else ⊥)) atTop (𝓝 (B.image (MatrixExtension.map e))) :=
    tendsto_pi_nhds.2 fun n => tendsto_pi_nhds.2 fun a =>
      tendsto_nhds_of_eventually_eq ((eventually_ge_atTop {⟨n, a⟩}).mono fun _ m => by simp [Finset.singleton_subset_iff.1 m])
  refine mem_closure_of_tendsto (((continuous_typeOver _).tendsto _).comp t) (.of_forall fun F => ?_)
  obtain ⟨H, n, m⟩ : ∃ H : Set Site, H.Countable ∧ ∀ p ∈ F, ∀ s, hid s ∈ U p.1 p.2 → s ∈ H :=
    ⟨_, F.countable_toSet.biUnion fun p _ => (c p.1 p.2).preimage hid.injective, fun p m _ k => mem_iUnion₂.2 ⟨p, m, k⟩⟩
  obtain ⟨w, inj⟩ := countable_iff_exists_injOn.1 n
  obtain ⟨k, q⟩ := Site.exists_extend n ((Subtype.val_injective.comp r.natEmbedding.injective).comp_injOn inj)
  refine ⟨fun n a => perm (k.viaEmbedding hid) (down (if ⟨n, a⟩ ∈ F then B n a else ⊥)), fun n a => ?_, ?_⟩
  · dsimp only; split_ifs with p
    · refine On.mono (On.image (o n a) _) (forall_mem_image.2 fun s u => ?_)
      obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := mem_range_vis_or_mem_range_hid s
      · exact .inr ⟨s, l n a u, by simp⟩
      · exact .inl ⟨k s, by simp [q s (m _ p s u)], by simp⟩
    · simp
  · refine (type_typeOver ..).trans (.trans ?_ (typeOver_image (hiddenSitePerm k) ..))
    congr 1
    · ext1; simp
    · funext n a; simp [stir_eq_up_perm_down, MatrixExtension.map_apply]

theorem exists_matrices (h : τ ∈ lowTypes e S) (s : S.Countable) : ∃ (I : Type) (𝒰 : Ultrafilter I) (_ : Unbounded (𝒰 : Filter I))
    (A : Family V (MatrixExtension (FieldUltrapower 𝒰 K))), τ = typeOver ((scalar _).comp (udiag 𝒰 L)) (A.image (MatrixExtension.map (e.upow 𝒰))) := by
  obtain ⟨R, c, r⟩ := exists_infinite_sites
  obtain ⟨I, 𝒰, u, B, b, t⟩ := exists_ultrafilter_of_closure (lowTypes_subset h r)
  have p n a : HasLim (B · n a) := .of_on ((c.image _).union (s.image _)) (b · n a)
  refine ⟨I, 𝒰, u, fun n a => up (ulim 𝒰 (B · n a)), (tendsto_nhds_unique t ((MatrixExtension.continuous_type.tendsto _).comp
    ((FieldUltraproduct.ultra 𝒰 fun _ => L).tendsto_typeOver (B := fun i n a => e (B i n a)) (fun n a => HasLim.out) fun _ => .id L))).trans ?_⟩
  rw [type_typeOver]; congr 1; funext n a; simp [MatrixExtension.map_apply, SitedUltraproduct.family, FieldUltraproduct.ultra_lim]

structure Chart (e : SitedFieldEmbedding K L) (j : SitedFieldEmbedding L N) where
  F : Lin
  [sited : Sited F]
  k : SitedFieldEmbedding L F
  σ : SitedFieldEmbedding F N
  comm {ι : Type} [Finite ι] (X : L.Sub ι) : σ (k X) = j X
  {I : Type}
  𝒰 : Ultrafilter I
  [unbounded : Unbounded (𝒰 : Filter I)]
  φ : SitedFieldEmbedding F (MatrixExtension (FieldUltrapower 𝒰 L))
  scalar {ι : Type} [Finite ι] (X : L.Sub ι) : φ (k X) = scalar _ (udiag 𝒰 L X)

attribute [instance] Chart.sited Chart.unbounded

variable {j : SitedFieldEmbedding L N} {B : Family V N}

namespace Chart
variable (U : Chart e j)

def has : Class N where
  Mem X := ∃ Y A, U.σ Y = X ∧ U.φ Y = MatrixExtension.map (e.upow U.𝒰) A
  top := ⟨⊤, ⊤, by simp⟩
  inf := fun ⟨X, A, x⟩ ⟨Y, B, y⟩ => ⟨X ⊓ Y, A ⊓ B, by simp [x, y]⟩
  map {_ _ _ _ f _} := fun ⟨X, A, x⟩ => ⟨X.map f, A.map f, by simp [x]⟩
  comap {_ _ _ _ f _} := fun ⟨X, A, x⟩ => ⟨X.comap f, A.comap f, by simp [x]⟩

theorem has_perm (g) {X : N.Sub ι} : U.has X → U.has (perm g X) := fun ⟨Y, A, y⟩ => ⟨perm g Y, perm g A, by simp [y]⟩

theorem has_const (X : K.Sub ι) : U.has (j (e X)) := ⟨U.k (e X), MatrixExtension.scalar _ (udiag _ K X), U.comm _, by simp [U.scalar]⟩

theorem mem (h : ∀ n a, U.has (B n a)) (o : ∀ n a, On S (B n a)) : typeOver j B ∈ lowTypes e S := by
  choose Y A y q using h
  convert mem_lowTypes (e := e) (B := A) fun n a => (MatrixExtension.map (e.upow U.𝒰)).on_iff.1 (q n a ▸ U.φ.on (U.σ.on_iff.1 ((y n a).symm ▸ o n a))) using 1
  convert (typeOver_image U.σ U.k Y).trans (typeOver_image U.φ U.k Y).symm using 2
  exacts [SitedFieldEmbedding.ext fun _ _ _ => (U.comm _).symm, funext₂ fun _ _ => (y ..).symm, SitedFieldEmbedding.ext fun _ _ _ => (U.scalar _).symm, funext₂ fun _ _ => (q ..).symm]

end Chart

theorem exists_chart [Complete K] [Complete L] [Complete N] (h : typeOver j B ∈ lowTypes e S) (s : S.Countable) : ∃ U : Chart e j, U.has.Closed ∧ ∀ n a, U.has (B n a) := by
  obtain ⟨I, 𝒰, _, A, q⟩ := exists_matrices h s
  obtain ⟨φ, x, b⟩ := exists_partialFieldEmb_over q
  obtain ⟨F, _, _, σ, m⟩ : ∃ (F : Lin) (_ : Sited F) (_ : Complete F) (σ : SitedFieldEmbedding F N),
      ∀ {ι : Type} [Finite ι] {X : N.Sub ι}, (j.range ⊔ B.field) X ↔ ∃ Y, σ Y = X :=
    let G := j.range ⊔ B.field; let _ := G.toClass.stableClassSited G.perm_mem
    ⟨_, _, G.toClass.complete_lin G.closed, ⟨G.toClass.emb, G.toClass.incl_perm G.perm_mem⟩,
      ⟨fun x => ⟨G.toClass.toLin _ x, rfl⟩, fun ⟨Y, e⟩ => e ▸ G.toClass.incl_mem Y⟩⟩
  obtain ⟨k, q⟩ := exists_fEmb_lift σ j fun _ _ X => m.1 (le_sup_left (a := j.range) (j.range_self X))
  replace q {ι : Type} [Finite ι] (X : L.Sub ι) : σ (k X) = j X := fEmb_congr q X
  refine ⟨⟨F, k, σ, q, 𝒰, ⟨φ.toPartialRankEmbedding.compEmb σ.toEmb fun _ _ _ => m.2 ⟨_, rfl⟩, fun g X => ?_⟩, fun X => (congrArg (φ ·) (q X)).trans (x X)⟩, fun ι _ => ?_, fun n a => ?_⟩
  · exact (congrArg (φ ·) (σ.map_perm g X)).trans (φ.map_perm g (m.2 ⟨_, rfl⟩))
  · convert (σ.isometry (ι := ι)).isClosedEmbedding.isClosedMap _ ((MatrixExtension.map (e.upow 𝒰)).isometry.isClosedEmbedding.isClosed_range.preimage
      (φ.toPartialRankEmbedding.compEmb σ.toEmb fun _ _ _ => m.2 ⟨_, rfl⟩).continuous) using 1
    exact Set.ext fun X => ⟨fun ⟨Y, A, y, a⟩ => ⟨Y, ⟨A, a.symm⟩, y⟩, fun ⟨Y, ⟨A, a⟩, y⟩ => ⟨Y, A, y, a.symm⟩⟩
  obtain ⟨Y, y⟩ := m.1 (le_sup_right (a := j.range) (Family.mem_field (B := B) n a))
  exact ⟨Y, A n a, y, (congrArg (φ ·) y).trans (b n a)⟩

end RankTwoForms.Algebraicity₂.DeFinettiTheory
