import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.Atlas
import Gln.GaussianModel.FormsAsCovers.FibrePowers.FunctionFields.Countable
import Gln.GaussianModel.FormsAsCovers.FibrePowers.FunctionFields.Ratio

namespace FormsAsCovers.Summit
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand FormsAsCovers.Graph FormsAsCovers.Powers Filter
open Grand.Variety (emb Consts)

theorem isRatio_of_generated {K F E : Type} [OpField K] [OpField F] [Consts K F] [Variety.Serves K F] [AddCommGroup E] [Module ℚ E] {d : ℕ} (X : Variety K E d)
    (f : F →ₒ X.F) (const : ∀ a, f (emb K F a) = emb K X.F a) {S N : Set F} (h : ∀ s ∈ S, IsRatio X.toPads {f s}) (fin : N.Finite)
    (gen : ∀ s ∈ N, Generated K S s) : IsRatio X.toPads (f '' N) := by
  obtain ⟨G, _, j, e⟩ := exists_generated K S
  obtain ⟨c, k⟩ := Variety.exists_lift j (emb K F) fun a => e.ge (.const a)
  let _ : Consts K G := ⟨c⟩
  obtain ⟨N, rfl⟩ := Set.subset_range_iff_exists_image_eq.1 fun s m => e.ge (gen s m)
  rw [Set.image_image]
  refine Powers.Generates.ratio X (S := j ⁻¹' S) (fun z => ?_) (f.comp j) (fun a => (congrArg f (k a)).trans (const a)) (fun _ => h _) (fin.of_finite_image j.injective.injOn)
  suffices ∀ s, Generated K S s → ∀ z, j z = s → Generated K (j ⁻¹' S) z from this _ (e.le ⟨z, rfl⟩) z rfl
  intro s m
  induction m with intro z eq
  | mem m => exact .mem (show j z ∈ S from eq ▸ m)
  | const a => exact j.injective ((k a).trans eq.symm) ▸ .const a
  | copy g m a => obtain ⟨x, rfl⟩ := e.ge m; exact j.injective ((map_smul j g x).trans eq.symm) ▸ (a x rfl).copy g
  | add m n a b => obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro (e.ge m) (e.ge n); exact j.injective ((map_add j x y).trans eq.symm) ▸ (a x rfl).add (b y rfl)
  | mul m n a b => obtain ⟨⟨x, rfl⟩, y, rfl⟩ := And.intro (e.ge m) (e.ge n); exact j.injective ((map_mul j x y).trans eq.symm) ▸ (a x rfl).mul (b y rfl)
  | inv m i a => obtain ⟨x, rfl⟩ := e.ge m; exact (a x rfl).inv (j.injective (by simpa [eq]))
  | lim m t a =>
    choose x k using fun n => e.ge (m n)
    exact .lim (fun n => a n _ (k n)) ((AddMonoidHomClass.isometry_of_norm j (norm_map j)).tendsto_nhds_iff.2 (by simpa [Function.comp_def, k, eq]))

theorem Counted.eventually_isRatio {P : Type} {d : ℕ} [Meets d P] (W : Counted P) : ∀ᶠ A in W.models, ∀ n (N : Set (Op W.Ω)), N.Finite →
    (∀ s ∈ N, (W.k ⊔ ⨆ (j) (_ : HasGenerators (W.𝓕 j).k), (W.𝓚.emb j).range) s.graph) → IsRatio ((A.piece n).chart.pads W.K) (emb _ W.F '' N) := by
  choose s count gen using fun j : {j // HasGenerators (W.𝓕 j).k} => j.2
  choose x _ _ range using fun j (A : (W.𝓕 j).F.Sub Unit) => Products.out.exists_proj (show (⊤ : SubField _) A from trivial)
  refine (W.eventually_narrows (Set.countable_iUnion fun j => (count j).image fun A => (0, ·) '' (W.𝓚.op j.1 '' ({x j A} : Finset _)))).mono fun A h n N fin mem =>
    isRatio_of_generated (A.piece n).chart.variety (emb (Op W.Ω) W.F) W.scalars.adjoins.tower (S := ⋃ j : {j // HasGenerators (W.𝓕 j).k}, (W.𝓚.op j.1 <| x j ·) '' s j) ?_ fin fun y m => ?_
  · rintro _ ⟨_, ⟨j, rfl⟩, B, m, rfl⟩
    simpa using (h n).isRatio (Set.mem_iUnion.2 ⟨j, B, m, rfl⟩)
  obtain ⟨G, _, i, e⟩ := exists_generated W.K (⋃ j : {j // HasGenerators (W.𝓕 j).k}, (W.𝓚.op j.1 <| x j ·) '' s j)
  obtain ⟨σ, eq⟩ : ∃ σ : SitedFieldEmbedding (Laurent.lin G) W.Ω, Set.range (OpHom.ofFEmb σ) = Set.range i :=
    ⟨(i.comp (ofOp G)).toSitedFieldEmbedding, by rw [OpHom.ofFEmb_toFEmb]; exact ofOp_surjective.range_comp i⟩
  rw [e] at eq
  have const : W.k ≤ σ.range := by
    obtain ⟨ψ, e⟩ := Variety.exists_lift (OpHom.ofFEmb σ) (emb W.K (Op W.Ω)) fun a => eq.ge (.const a)
    have : σ.comp ψ.toSitedFieldEmbedding = W.k.incl := OpHom.ofFEmb_bijective.1 (by rw [OpHom.ofFEmb_comp, OpHom.ofFEmb_toFEmb]; exact OpHom.ext e)
    exact W.k.range_incl.ge.trans ((SitedFieldEmbedding.range_le _).2 fun _ _ X => this ▸ σ.range_self _)
  refine eq.le ((range_graph_iff σ).1 (sup_le const (iSup₂_le fun j k => ?_) (mem y m)))
  refine (SitedFieldEmbedding.range_le _).2 fun _ _ X => (gen ⟨j, k⟩ (σ.range.preimage (W.𝓚.emb j)) (fun _ _ _ m => const (W.𝓚.const j m)) (fun A m => ?_) (X := X) trivial :)
  obtain ⟨z, e⟩ := eq.ge (Generated.mem (Set.mem_iUnion.2 ⟨⟨j, k⟩, A, m, rfl⟩))
  exact ⟨z.range, trivial, by simpa [range] using congrArg Op.range e⟩

end FormsAsCovers.Summit
