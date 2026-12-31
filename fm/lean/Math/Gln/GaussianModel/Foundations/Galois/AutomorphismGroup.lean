import Gln.GaussianModel.Foundations.Galois.Quotient

noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology
variable {L : Lin}

structure BundledSubspace (L : Lin) where
  {ι : Type}
  [finite : Finite ι]
  val : L.Sub ι

attribute [instance] BundledSubspace.finite

variable [Sited L]

instance : Monoid (SitedFieldEmbedding L L) where
  mul σ τ := τ.comp σ
  one := .id L
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

variable (L) in
theorem exists_aut : ∃ (A : Type) (_ : Group A) (_ : TopologicalSpace A) (_ : IsTopologicalGroup A) (_ : T2Space A) (ρ : Action A L), ρ.Faithful ∧
    (∀ σ : SitedFieldEmbedding L L, σ.Surjective → ∃ g, ρ g = σ) ∧
      ∀ (l : Filter A) g, (∀ (ι : Type) [Finite ι] (X : L.Sub ι), Tendsto (ρ · X) l (𝓝 (ρ g X))) → l ≤ 𝓝 g := by
  have : Small.{0} (SitedFieldEmbedding L L)ˣ := small_of_injective (f := fun (σ : (SitedFieldEmbedding L L)ˣ) n (X : L.Sub (Fin n)) => σ.1 X) fun σ τ h =>
    Units.ext (SitedFieldEmbedding.ext fun ι _ X => by simpa using congrFun₂ h _ (X.reindex (Finite.equivFin ι)))
  obtain ⟨A, _, ⟨e⟩⟩ : ∃ (A : Type) (_ : Group A), Nonempty (A ≃* (SitedFieldEmbedding L L)ˣ) := ⟨Shrink.{0} (SitedFieldEmbedding L L)ˣ, inferInstance, ⟨Shrink.mulEquiv⟩⟩
  let v (g : A) (p : BundledSubspace L) := (e g).1 p.val
  let _ : TopologicalSpace A := .induced v inferInstance
  have emb : IsEmbedding v := ⟨⟨rfl⟩, fun g h q => e.injective (Units.ext (SitedFieldEmbedding.ext fun ι _ X => congrFun q ⟨X⟩))⟩
  let ρ : Action A L := ⟨fun g => e g, fun _ => by rw [e.map_one]; rfl, fun _ _ _ => by rw [map_mul]; rfl,
    fun X => (continuous_apply (BundledSubspace.mk X)).comp emb.continuous⟩
  have lim (l : Filter A) g (h : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), Tendsto (ρ · X) l (𝓝 (ρ g X))) : l ≤ 𝓝 g :=
    tendsto_id'.1 (emb.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun p => h _ p.val))
  refine ⟨A, _, _, ?_, emb.t2Space, ρ, fun g h => emb.injective (funext fun p => (h _ p.val).trans (ρ.one_apply _).symm), fun σ s => ?_, lim⟩
  · clear_value ρ
    refine @IsTopologicalGroup.mk _ _ _ ⟨continuous_iff_continuousAt.2 fun p => lim _ _ fun ι _ X => ?_⟩
      ⟨continuous_iff_continuousAt.2 fun g => lim _ _ fun ι _ X => ?_⟩ <;> rw [tendsto_map'_iff]
    · have := continuous_prod_of_continuous_lipschitzWith (fun p : L.Sub ι × A => ρ p.2 p.1) 1 ρ.continuous fun g => (ρ g).isometry.lipschitzWith
      simpa only [Function.comp_def, ρ.mul_apply] using (this.comp (((ρ.continuous X).comp continuous_fst).prodMk continuous_snd)).tendsto p
    · refine tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 ((ρ.continuous (ρ g⁻¹ X)).tendsto g)).congr fun h => ?_)
      rw [← (ρ h⁻¹).dist_eq, dist_comm]; simp
  choose f q using @s
  let τ : SitedFieldEmbedding L L := ⟨⟨.mk' f (by simp [← σ.eq_iff, -Emb.eq_iff, q]) (by simp [← σ.eq_iff, -Emb.eq_iff, q]) (by simp [← σ.eq_iff, -Emb.eq_iff, q]),
    fun X => (σ.rk_eq _).symm.trans (congrArg rk (q X))⟩, fun g X => σ.eq_iff.1 (show σ (f _) = σ (perm g (f _)) by simp only [σ.map_perm, q])⟩
  exact ⟨e.symm ⟨σ, τ, SitedFieldEmbedding.ext fun _ _ X => σ.eq_iff.1 (q (σ X)), SitedFieldEmbedding.ext fun _ _ => q⟩, by simp [ρ]⟩

variable [Complete L] {I : Type*} (l : Filter I) [l.NeBot] (σ : I → SitedFieldEmbedding L L)

def convergent : SubField L where
  Mem X := ∃ Y, Tendsto (σ · X) l (𝓝 Y)
  top := ⟨⊤, by simp⟩
  inf := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, by simpa using h.inf_nhds k⟩
  map {_ _ _ _ f _} := fun ⟨_, h⟩ => ⟨_, by simpa using tendsto_mapSub f h⟩
  comap {_ _ _ _ f _} := fun ⟨_, h⟩ => ⟨_, by simpa using tendsto_comapSub f h⟩
  perm_mem g _ := fun ⟨Y, h⟩ => ⟨_, by simpa [Function.comp_def] using ((perm g).continuous.tendsto Y).comp h⟩
  closed ι _ := isClosed_of_closure_subset fun X h => cauchy_map_iff_exists_tendsto.1 <| Metric.cauchy_iff.2 ⟨inferInstance, fun ε e0 => by
    obtain ⟨X', ⟨Y, t⟩, d⟩ := Metric.mem_closure_iff.1 h (ε / 4) (by positivity)
    refine ⟨{Z | dist Z Y < ε / 2}, (Metric.tendsto_nhds.1 t (ε / 4) (by positivity)).mono fun i k => show dist _ _ < _ from ?_,
      fun a (x : dist a Y < ε / 2) b (y : dist b Y < ε / 2) => by linarith [dist_triangle_right a b Y]⟩
    linarith [dist_triangle (σ i X) (σ i X') Y, (σ i).dist_eq X X']⟩

theorem exists_pointwise (h : ⊤ ≤ convergent l σ) : ∃ τ : SitedFieldEmbedding L L, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), Tendsto (σ · X) l (𝓝 (τ X)) := by
  choose f t using fun (ι : Type) [Finite ι] (X : L.Sub ι) => show ∃ Y, Tendsto (σ · X) l (𝓝 Y) from h (X := X) trivial
  exact ⟨⟨⟨.mk' (f _) (fun X Y => tendsto_nhds_unique (t ..) (by simpa using (t _ X).inf_nhds (t _ Y)))
    (fun m X => tendsto_nhds_unique (t ..) (by simpa using tendsto_mapSub m (t _ X)))
    fun m X => tendsto_nhds_unique (t ..) (by simpa using tendsto_comapSub m (t _ X)),
    fun X => tendsto_nhds_unique ((continuous_rk.tendsto _).comp (t _ X)) (by simp [Function.comp_def])⟩,
    fun g X => tendsto_nhds_unique (t ..) ((((perm g).continuous.tendsto _).comp (t _ X)).congr (by simp))⟩, t _⟩

theorem exists_compact_action (K : SubField L) (h : ∀ F, K ≤ F → (∀ (ι : Type) [Finite ι] (X : L.Sub ι) (R : Set (L.Sub ι)), IsCompact R →
    (∀ σ : SitedFieldEmbedding L L, K ≤ .equalizer σ (.id L) → σ X ∈ R) → F X) → ⊤ ≤ F) :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G) (ρ : Action G L),
      K ≤ ρ.fixed ∧ ∀ σ : SitedFieldEmbedding L L, K ≤ .equalizer σ (.id L) → ∃ g, ρ g = σ := by
  have conv {I : Type} (𝒰 : Ultrafilter I) (σ : I → SitedFieldEmbedding L L) (k : ∀ i, K ≤ .equalizer (σ i) (.id L)) : ⊤ ≤ convergent 𝒰.1 σ :=
    h _ (fun _ _ X x => ⟨X, tendsto_nhds_of_eventually_eq (.of_forall fun i => k i x)⟩) fun ι _ X R c m =>
      (c.ultrafilter_le_nhds' (𝒰.map (σ · X)) (Eventually.of_forall (f := 𝒰.1) fun i => m _ (k i))).imp fun _ => And.right
  have onto (σ : SitedFieldEmbedding L L) (k : K ≤ .equalizer σ (.id L)) : σ.Surjective := fun {ι} _ X => by
    obtain ⟨Y, t⟩ := conv (hyperfilter ℕ) (σ ^ ·) (fun n _ _ Z z => n.rec rfl fun _ e => (congrArg (σ ·) e).trans (k z)) (X := X) trivial
    refine σ.range_apply.1 (σ.range.closed.of_dist fun ε e0 => ?_)
    have f := frequently_atTop.1 ((Metric.tendsto_nhds.1 t (ε / 2) (by positivity)).frequently.filter_mono Nat.hyperfilter_le_atTop)
    obtain ⟨m, -, a⟩ := f 0; obtain ⟨n, l, b⟩ := f (m + 1)
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + m := ⟨n - m - 1, by omega⟩
    refine ⟨_, σ.range_self ((σ ^ j) X), ((σ ^ m).dist_eq ..).symm.trans_lt ((dist_triangle_right _ _ Y).trans_lt ?_)⟩
    dsimp only at b; rw [pow_add] at b; exact (add_lt_add a b).trans_eq (add_halves ε)
  obtain ⟨A, _, _, _, _, ρ, -, all, lim⟩ := exists_aut L
  refine ⟨ρ.fixing K, _, _, inferInstance, isCompact_iff_compactSpace.1 (isCompact_iff_ultrafilter_le_nhds'.2 fun 𝒰 m => ?_), ρ.restrict _,
    fun _ _ _ x => (Action.fixed_apply _).2 fun g => g.2 x, fun σ k => ?_⟩
  · classical
    obtain ⟨τ, t⟩ := exists_pointwise _ _ (conv 𝒰 (fun g => if g ∈ ρ.fixing K then ρ g else .id L) fun g => by
      split; exacts [‹g ∈ _›, fun _ _ _ _ => rfl])
    replace t (ι : Type) [Finite ι] (X : L.Sub ι) : Tendsto (ρ · X) 𝒰 (𝓝 (τ X)) := (t X).congr' (mem_of_superset m fun g (k : g ∈ ρ.fixing K) => by simp [k])
    have k : K ≤ .equalizer τ (.id L) := fun ι _ X x =>
      tendsto_nhds_unique (t ι X) (tendsto_nhds_of_eventually_eq (mem_of_superset m fun _ k => ρ.mem_fixing.1 k x))
    obtain ⟨g, rfl⟩ := all τ (onto τ k)
    exact ⟨g, k, lim _ g t⟩
  · obtain ⟨g, rfl⟩ := all σ (onto σ k); exact ⟨⟨g, k⟩, rfl⟩

end GaussianFoundations.Galois
