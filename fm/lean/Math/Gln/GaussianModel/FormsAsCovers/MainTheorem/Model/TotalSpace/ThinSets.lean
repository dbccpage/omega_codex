import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.Hom

noncomputable section
namespace FormsAsCovers.Summit.Source
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Powers
open Grand.Volume (single)
open Grand.Variety (late ev od)
open scoped Pointwise Grand.Volume

section
open Grand.Variety GaussianFoundations.TestsBoundedBy
open QuaternionForms (moveHom_apply)

theorem exists_middle : ∃ g : Laurent.Sym, ∀ {F : Type} [OpField F] (s : F),
    g • ev (ev s) = ev (ev s) ∧ g • ev (od s) = od (ev s) ∧ g • od (ev s) = ev (od s) ∧ g • od (od s) = od (od s) := by
  refine ⟨((halves.sumCongr halves).trans halves).permCongr (Equiv.sumSumSumComm ..), fun s => ?_⟩
  simp only [ev, od, moveHom_apply, move_move']; and_intros <;> exact Variety.smul_move (by simp [TestsBoundedBy.even, TestsBoundedBy.odd]) s

theorem exists_on_odd (g : Laurent.Sym) : ∃ γ : Laurent.Sym, ∀ {F : Type} [OpField F] (s : F), γ • ev s = ev s ∧ γ • od s = od (g • s) := by
  refine ⟨halves.permCongr (Equiv.sumCongr 1 g), fun s => ?_⟩
  rw [← QuaternionForms.move_eq (g := g) g.toEmbedding (Nominal.lies s) fun _ _ => rfl]
  simp only [ev, od, moveHom_apply, move_move']; and_intros <;> exact Variety.smul_move (by simp [TestsBoundedBy.even, TestsBoundedBy.odd]) s

end

variable {d : ℕ} {W : Source d} {δ : ℝ} {s t : Set W.Term}

theorem ThinFor.subset {𝓣} (h : W.ThinFor 𝓣 δ t) (l : s ⊆ t) : W.ThinFor 𝓣 δ s := ⟨h.1.subset l, h.2.mono fun _ => .subset (Set.image_mono l)⟩

theorem ThinFor.copy {𝓣} (h : W.ThinFor 𝓣 δ t) (g : Laurent.Sym) : W.ThinFor 𝓣 δ (Prod.map id (g • ·) '' t) :=
  let ⟨γ, e⟩ := exists_on_odd g
  ⟨h.1.image _, h.2.mono fun _ k => by simpa [Set.image_image, e] using k.copy γ⟩

variable (W)

theorem exists_tiny_of_sub (pos : 0 < δ) : ∃ η > 0, ∀ Z : ℕ → Finset (Op W.Ω), (∀ᶠ n in late, W.𝓚.smallness.TinySet η (Z n)) →
    ∀ {ι : Type} [Fintype ι] (b : ι → ℕ → Op W.Ω), (∀ i, W.𝓢.counter.Sub (single (b i)) Z) → ∀ᶠ n in late, W.𝓚.smallness.TinySet δ (.range (b · n)) := by
  refine (W.𝓢.exists_tiny (Vol.eventually_sub (W.𝓢.eventually_tiny (W.𝓚.isRow W.R) pos))).imp fun η => .imp_right fun h Z tiny ι _ b sub => ?_
  refine Eventually.mono (h (1 ⊔ Z) le_sup_left (tiny.mono fun n ⟨X, A, r, o, s, t⟩ =>
    ⟨X, A, r, o, Finset.coe_subset.2 (Finset.union_subset (Finset.one_subset.2 o) s), t⟩) (1 ⊔ Finset.univ.sup (single <| b ·)) le_sup_left
      (.sup (.of_le le_sup_left) (.finsetSup fun i _ => (sub i).trans (.of_le le_sup_right)))) fun n x => x.subset ?_
  rintro _ ⟨i, rfl⟩
  exact Finset.mem_union_right _ (Finset.le_sup (f := (single <| b ·)) (Finset.mem_univ i) n (Finset.mem_singleton_self _))

theorem exists_thin_of_mono (pos : 0 < δ) : ∃ η > 0, ∀ {ι : Type} [Fintype ι] (p : ι → W.Term) (a : ι → ℕ → Op W.Ω), (∀ i, W.monos.Mono (p i).1 (a i)) →
    (∀ᶠ n in late, W.𝓚.smallness.TinySet η (.range fun i => ev (a i n) * od (p i).2)) → W.Thin δ (.range p) := by
  refine (W.exists_tiny_of_sub pos).imp fun η => .imp_right fun h ι _ p a m tiny => ⟨Set.finite_range _, ?_⟩
  simp only [← Set.range_comp]
  have apart (b : ℕ → Op W.Ω) (c : Op W.Ω) : Volume.Apt (single (ev <| b ·)) (single fun _ => od c) := ⟨fun n => sep_single.2 (Variety.evenEmbedding_apart_oddEmbedding ..)⟩
  have e (b : ℕ → Op W.Ω) (c : Op W.Ω) : (single fun n => ev (b n) * od c) = single (ev <| b ·) * single fun _ => od c :=
    funext fun _ => (Finset.singleton_mul_singleton ..).symm
  refine h (fun n => Finset.univ.image fun i => ev (a i n) * od (p i).2) (by simpa using tiny) (fun i n => ev (W.𝓚.units (.id _) (p i).1 n) * od (p i).2) fun i => ?_
  rw [e]
  exact ((W.monos.sub (Variety.mono_move (W.𝓚.mono_units W.𝓢 (.id _) (p i).1) TestsBoundedBy.even) (Variety.mono_move (m i) TestsBoundedBy.even)).mul_right (apart ..) (apart ..)).trans
    (.of_le ((e ..).ge.trans fun n => Finset.singleton_subset_iff.2 (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)))

variable {W} in
def times (p q : W.Term) : W.Term := (p.1 + q.1, ev p.2 * od q.2)

theorem term_times (p q : W.Term) : term W.x (times p q) = ev (term W.x p) * od (term W.x q) := by
  have fix (J ψ) : QuaternionForms.move J (W.x ψ) = W.x ψ := let ⟨g, e⟩ := Variety.exists_move_on J (Set.countable_singleton (W.x ψ)); (e _ rfl).trans (W.scalars.scalar ..)
  simp only [term, times, map_mul, AddChar.map_add_eq_mul, Variety.map_ev, Variety.map_oddEmbedding]
  rw [show ev (W.x p.1) = _ from fix .., show od (W.x q.1) = _ from fix ..]
  exact (Apart.of_fixed (W.scalars.scalar · q.1)).commute.mul_mul_mul_comm ..

theorem exists_thin_times (pos : 0 < δ) : ∃ η > 0, ∀ {s t}, W.Thin η s → W.Thin η t → W.Thin δ (Set.image2 times s t) := by
  obtain ⟨⟨η, z, h⟩, γ, e⟩ := And.intro (W.exists_thin_of_mono pos) exists_middle
  refine ⟨η / 3, by positivity, fun {s t} a b => ?_⟩
  have := (a.1.prod b.1).fintype
  have m (ψ J) := Variety.mono_move (W.𝓚.mono_units W.𝓢 (.id _) ψ) J
  rw [← Set.image_prod, Set.image_eq_range]
  refine h _ (fun p : ↑(s ×ˢ t) => fun n => ev (W.𝓚.units (.id _) p.1.1.1 n) * od (W.𝓚.units (.id _) p.1.2.1 n)) (fun _ => W.monos.mul (m ..) (m ..))
    ((a.2.and b.2).mono fun n k => ((k.1.tens k.2).copy γ).subset ?_)
  rintro _ ⟨p, rfl⟩
  refine ⟨_, Variety.mul_mem_tens ⟨_, p.2.1, rfl⟩ ⟨_, p.2.2, rfl⟩, ?_⟩
  simp only [times, map_mul, smul_mul', e]
  exact (Variety.evenEmbedding_apart_oddEmbedding ..).commute.symm.mul_mul_mul_comm ..

variable [NeZero d] (V : Submodule ℚ W.E) [Module.Finite ℚ V]

def quotient (j : ℕ) (ψ : W.E) : W.Term := (-ψ, W.𝓚.unit ψ j)

theorem eventually_quotients {s : Set V} (fin : s.Finite) (pos : 0 < δ) : ∀ᶠ j in late, W.Thin δ ((W.quotient j ·.1) '' s) := by
  obtain ⟨c, units, -, -, σ⟩ := W.𝓚.exists_sizes W.𝓢 W.dim (NeZero.pos d) V.subtype.toAddMonoidHom (W.scalars.scalar · ·.1) (adjoins V)
  obtain ⟨σ, tiny⟩ := σ _ (fun δ p => ⟨δ, p, fun _ => id⟩) fun δ p => ⟨δ, p, fun _ => id⟩
  refine (σ.cauchy (fin.image fun ψ => (-ψ, W.𝓚.unit ψ.1)) (Set.forall_mem_image.2 fun ψ _ => ?_) pos).mono fun i h => ⟨fin.image _, ?_⟩
  · rw [neg_neg]; exact W.𝓚.mono_unit W.𝓢 _
  simpa only [Set.image_image, tiny, units, units_subtype, Submodule.coe_neg, quotient] using h

theorem exists_thin_shift {H : Val V → ℝ} (q : IsPolytope H) (z : 0 ≤ H) (pos : 0 < δ) : ∃ r > 0, ∃ η > 0, ∀ Ψ : Finset V, (∀ ψ ∈ Ψ, ∀ G : Val V, G ψ ≤ r * H G) →
    ∀ {t}, W.Thin η t → W.Thin δ (Set.image2 (fun (ψ : V) p => (ψ.1 + p.1, p.2)) Ψ t) := by
  obtain ⟨η, a, mul⟩ := W.exists_thin_times pos
  obtain ⟨θ, b, sub⟩ := W.exists_tiny_of_sub a
  obtain ⟨c, -, -, -, σ⟩ := W.𝓚.exists_sizes W.𝓢 W.dim (NeZero.pos d) V.subtype.toAddMonoidHom (W.scalars.scalar · ·.1) (adjoins V)
  obtain ⟨σ, tiny⟩ := σ _ (fun δ p => ⟨δ, p, fun _ => id⟩) fun δ p => ⟨δ, p, fun _ => id⟩
  obtain ⟨Z, fills, h⟩ := σ.narrow q z
  obtain ⟨m, h⟩ := (h θ b).exists
  refine ⟨(m + 1)⁻¹, by positivity, η, a, fun Ψ l t k => ?_⟩
  have : W.Thin η (.range fun ψ : Ψ => (ψ.1.1, 1)) := ⟨Set.finite_range _, by
    simp only [← Set.range_comp, Function.comp_def, map_one, mul_one]
    exact sub (Z m) (tiny ▸ h) (fun (ψ : Ψ) n => ev (W.𝓚.units (.id _) ψ.1.1 n)) fun ψ =>
      (fills m).above ψ.1 (fun G => by simpa [Rat.smul_def] using l _ ψ.2 G) _ (Variety.mono_move (W.𝓚.mono_units W.𝓢 (.id _) _) TestsBoundedBy.even)⟩
  obtain ⟨g, e⟩ := Variety.exists_move_on TestsBoundedBy.odd (k.1.image Prod.snd).countable
  refine ((mul this k).copy g⁻¹).subset (Set.image2_subset_iff.2 fun ψ i p j => ⟨_, ⟨_, ⟨⟨ψ, i⟩, rfl⟩, p, j, rfl⟩, ?_⟩)
  simp [times, show od p.2 = _ from e _ ⟨p, j, rfl⟩]

variable {W} in
omit [NeZero d] in
theorem Piece.exists_terms (A : W.Piece) : ∃ t : ℕ → Finset (A.V × Op W.Ω), ∀ δ > 0,
    ∀ᶠ i in late, W.Thin δ (Prod.map Subtype.val id '' (t i : Set (A.V × _))) ∧ ∀ b ∈ A.chart.base i, ∃ p ∈ t i, term W.x (p.1.1, p.2) = b := by
  refine GaussianFoundations.exists_diagonal_pos (l := (late : Filter ℕ)) (A := fun _ => Finset (A.V × Op W.Ω))
    (p := fun δ i t => W.Thin δ (Prod.map Subtype.val id '' (t : Set (A.V × _))) ∧ ∀ b ∈ A.chart.base i, ∃ p ∈ t, term W.x (p.1.1, p.2) = b)
    (fun δ p => (A.shaped δ p).mono fun i ⟨g, t, ⟨a, m⟩, sub⟩ => ?_) fun _ l => .imp_left (·.mono l)
  obtain ⟨u, -, f, e⟩ := (a.copy g⁻¹).1.exists_subset_finite_image_eq (f := Prod.map (Subtype.val : A.V → _) id) (s := .univ)
    (Set.image_subset_iff.2 fun p i => ⟨(⟨_, m p i⟩, g⁻¹ • p.2), trivial, rfl⟩)
  lift u to Finset (A.V × Op W.Ω) using f
  refine ⟨u, e ▸ a.copy _, fun b m => ?_⟩
  obtain ⟨p, i, k⟩ := sub ⟨b, m, rfl⟩
  refine Exists.imp (fun q => .imp_right fun e => (congrArg (term W.x) e).trans ?_) (e.ge ⟨p, i, rfl⟩)
  rw [← inv_smul_eq_iff.2 k]; simp [term, W.scalars.scalar]

end FormsAsCovers.Summit.Source
