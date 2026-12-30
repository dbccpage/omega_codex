import Gln.GaussianModel.AllRanks.Column.Approximation
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.RemoteChains
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GenericFibre.Homogeneity
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Orders
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Different.Cells
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.Square
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.TowerDescent.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LineHeights.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.SoundFrames.Shtukas

noncomputable section
namespace FormsAsCovers.Blur
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur.True Equation Diagonal
open scoped Pointwise

variable (L : Lin) [World L] [Arith L] (n : ℕ) [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {a : ℕ}

structure Choice where
  {𝔾 : Subgroup (GL (Fin n) 𝔸)}
  {𝓖 : Setting L n}
  {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V}
  {A : Set (Op (Sht (matrices L) n))}
  M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A
  Q : HodgeSquare M
  {γ : ℕ → V}
  mem (i : ℕ) : (γ i).1 ∈ thetas n

variable {L n}

abbrev Choice.square (c : Choice L n) : Square L n := c.Q.square c.mem

variable (L) in
set_option maxHeartbeats 1600000 in
theorem exists_choice (z : a ≠ 0) {G : Set (GL (Fin n) 𝔸)} (sub : G ⊆ special n) (count : G.Countable) :
    ∃ c : Choice L n, G ⊆ c.𝔾 ∧ c.M.X.geometry.Uniform (ℕ → c.𝔾) ((frank n * frank n : ℕ) + 2) ∧ c.square.HasRatios ∧
      c.square.HasMonomials ∧ ∃ β ∈ 𝓝 1, ∀ θ > 0, c.square.HasSeparation (c.𝔾.subgroupOf (Label n)) a θ β := by
  have two : 2 ≤ frank n := Bridge.two_le
  obtain ⟨G₁, c₁, sub₁, hom⟩ := Bridge.uniform L n
  obtain ⟨G₂, c₂, sub₂, halves⟩ := Equation.exists_halves two
  obtain ⟨𝔾, _, le, all⟩ : ∃ 𝔾 : Subgroup (GL (Fin n) 𝔸), Countable 𝔾 ∧ 𝔾 ≤ special n ∧ G ∪ G₁ ∪ resGL n '' G₂ ⊆ 𝔾 := by
    have := ((count.union c₁).union (c₂.image (resGL n))).to_subtype
    refine ⟨.closure _, ?_, (Subgroup.closure_le _).2 (Set.union_subset (Set.union_subset sub sub₁) (Set.image_mono sub₂)), Subgroup.subset_closure⟩
    simpa only [FreeGroup.closure_eq_range] using! (Set.countable_range (FreeGroup.lift (Subtype.val : ↥(G ∪ G₁ ∪ resGL n '' G₂) → _))).to_subtype
  have lin := le.trans special_le
  have det (g) (m : g ∈ 𝔾) := absDet_special g (le m)
  obtain ⟨𝓖, suits, -⟩ := exists_suits (L := L) two lin ∅ Set.countable_empty
  obtain ⟨T₁, t₁, hom⟩ := hom 𝓖
  obtain ⟨φ₀, m₀, T₂, t₂, interior⟩ := exists_interior 𝓖
  obtain ⟨T₃, t₃, rows⟩ := exists_rows two z fun _ => (Size.mixed z m₀).lower
  have t₄ : (⋃ Φ ∈ criterion n, Exponent.val '' Φ).Countable :=
    have h := (exists_generic_criterion n).choose_spec; h.1.biUnion fun Φ m => (h.2.1 Φ m).1.countable.image _
  obtain ⟨A, cA, gen⟩ := (ground 𝓖).exists_generates 𝓖
  obtain ⟨V, stable, l, ⟨M⟩⟩ := exists_hodgeModel two (ground 𝓖) lin det (fun g m => fixes_special g (le m)) suits
    (t₁.union <| t₂.union <| t₃.union <| t₄.union <| (Set.countable_range (mixed a · φ₀)).union (countable_majorants n)) cA
  simp only [Set.union_subset_iff] at l all
  obtain ⟨l₁, l₂, l₃, l₄, l₅, l₆⟩ := l
  obtain ⟨Q⟩ := nonempty_hodgeSquare (M := M) le
  obtain ⟨γ, eq⟩ : ∃ γ : ℕ → V, ∀ i, (γ i).1 = mixed a i φ₀ := ⟨fun i => ⟨_, l₅ ⟨i, rfl⟩⟩, fun _ => rfl⟩
  have mem (i) : (γ i).1 ∈ thetas n := eq i ▸ mixed_mem z m₀
  replace hom := hom M lin det suits l₁ all.1.2
  have facts := Q.facts mem gen (interior V l₂ γ fun i => ⟨_, gamma_mem z, eq i⟩)
  have tests (Φ) (m : Φ ∈ criterion n) (ψ) (k : ψ ∈ Φ) : ψ.val ∈ V := l₄ (Set.mem_biUnion m ⟨ψ, k, rfl⟩)
  replace halves := halves 𝔾 (fun g m => all.2 ⟨g, m, rfl⟩) (Size.mixed z m₀)
  have remote := Q.seesRemote mem l₆
  refine ⟨⟨M, Q, mem⟩, all.1.1, hom, Q.hasRatios mem gen, ⟨?_,
    Q.hasSeparation mem z m₀ eq le halves tests gen remote facts (Sound.true_hasFrames Q mem lin det hom (Lines.hasLineRatios M gen))⟩⟩
  exact hasMonomials_of_modular Q mem (rows V l₃) (Q.isModular mem z m₀ eq) facts ((Q.isTrue mem z m₀ eq le halves tests remote).isHodge facts).generic

open Different

omit [NeZero (2 * frank n - 2)] in
theorem label_special {q : ℕ} [Fact q.Prime] (ι : Fld n →+* ℚ_[q]) (g) : (label ι g).1 ∈ special n := by
  let φ := (resEquiv n).symm.toMonoidHom.comp ((Hodge.embed ι).codRestrict _ (Hodge.embed_mem ι))
  let χ := Matrix.GeneralLinearGroup.det.comp φ
  refine ⟨φ g.toGL, Column.mem_of_transvection (H := (χ.comp Matrix.SpecialLinearGroup.toGL).ker) (fun {i j} ne c => ?_) g, restrictScalarsGL_symm ..⟩
  let d := Matrix.GeneralLinearGroup.mkOfDetNeZero (.diagonal fun k => if k = i then (2 : ℚ_[q]) else 1) (by simp)
  let t := (Matrix.SpecialLinearGroup.transvection ne c).toGL
  have : t * t * d = d * t := Units.ext <| show Matrix.transvection i j c * .transvection i j c * .diagonal _ = .diagonal _ * .transvection i j c by
    rw [Matrix.transvection_mul_transvection_same _ _ ne]; ext x y
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]; grind
  have e := congrArg χ this
  rw [map_mul, map_mul, map_mul, mul_assoc, mul_comm (χ d)] at e
  exact mul_eq_right.1 e

variable (L) in
theorem exists_isSmall {P : Type} [Fintype P] [DecidableEq P] {q : P → ℕ} [∀ p, Fact (q p).Prime] (ι : ∀ p, Fld n →+* ℚ_[q p]) (inj : q.Injective)
    (large : ∀ p, IsLarge (ι p)) : ∃ c : Choice L n,
      ∃ β ∈ 𝓝 1, ∀ m E (compact : IsCompact E) (off : ∀ p, E ⊆ away (ι p)), labels ι inj '' Different.level q (frank n) m * E ⊆ β →
        ∃ C, (cells m ι inj Bridge.two_le compact off).IsSmall c.square C := by
  choose G count steps dense using fun p => Different.exists_countable (ι p)
  obtain ⟨c, sub, -, ratios, h⟩ := exists_choice L one_ne_zero Set.inter_subset_left (((Set.countable_iUnion count).image Subtype.val).mono Set.inter_subset_right)
  have mem {p g} (m : label (ι p) g ∈ G p) : label (ι p) g ∈ c.𝔾.subgroupOf (Label n) := sub ⟨label_special .., _, Set.mem_iUnion_of_mem p m, rfl⟩
  refine ⟨c, ?_⟩
  obtain ⟨β, m, sep⟩ := h.2
  obtain ⟨β', m', apart⟩ := c.square.exists_separated ratios
  exact ⟨_, inter_mem m m', fun m E compact off => isSmall ι inj _ compact off (β := β ∩ β') (isPure c.Q c.mem) one_ne_zero large
    (fun A x A' y => sep 1 one_pos A (x.trans Set.inter_subset_left) A' (y.trans Set.inter_subset_left)) (fun p i => mem (steps p i))
    (fun p g m => (dense p g m).imp fun _ => .imp_left mem) fun A x A' y i j k => apart A (x.trans Set.inter_subset_right) A' (y.trans Set.inter_subset_right) i j k 1⟩

end FormsAsCovers.Blur
