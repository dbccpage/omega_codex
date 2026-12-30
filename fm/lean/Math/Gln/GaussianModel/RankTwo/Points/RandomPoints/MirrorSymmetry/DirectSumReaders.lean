import Gln.GaussianModel.RankTwo.Points.RandomPoints.MirrorSymmetry.KernelImageTests
import Gln.GaussianModel.RankTwo.Square.FarImages.PrimePowerScalar
import Gln.GaussianModel.RankTwo.Square.FunctionField.Basic

noncomputable section
namespace RankTwoForms.Points.Mirror
open GaussianFoundations GaussianFoundations.Galois Maass Square Lin.Sub Filter Topology ValuedField

variable {L K K' : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ) [Tensor K] [Tensor K'] [ValuedField K] [ValuedField K']
  {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {T : Set Site}

structure Fixed where
  {ι : Type}
  [finite : Finite ι]
  toFun : Posn → L.Sub ι
  isFn : Q.IsFn₂ toFun

attribute [instance] Fixed.finite

variable [Q.Crossings]

variable (K) in
structure Reader (u : ℝ) where
  value {ι : Type} [Finite ι] : (Posn → L.Sub ι) → K.Sub ι
  pos : 0 < u
  on {ι : Type} [Finite ι] {A : Posn → L.Sub ι} {T} : Q.IsFn₂ A → (∀ t, On T (A t)) → On T (value A)
  rk_eq {A : Posn → L.Sub Unit} : Q.IsFn₂ A → rk (value A) = grk A
  block {A B} (a b) : Q.IsFn₂ A → Q.IsFn₂ B → (value fun t => scalarBlock (Fin a) (Fin b) (A t) (B t)) = scalarBlock (Fin a) (Fin b) (value A) (value B)
  excMod_eq {A B : Posn → L.Sub Unit} {θ} : Q.IsFn₂ A → Q.IsFn₂ B → 0 < θ → excMod θ (value A) (value B) = Q.taylor (θ / u) 0 A B

variable [HasCopies L] [Q.Kernels] [Q.Margins] [Q.Reciprocity]

theorem exists_scalars (c : T.Countable) : ∃ 𝓑 : Set (Fixed Q), 𝓑.Countable ∧ ∀ {K K' : Lin} [Tensor K] [Tensor K'] [ValuedField K] [ValuedField K'] {u u'}
    (v : Reader K Q u) (v' : Reader K' Q u') {ι : Type} [Finite ι] {X : K.Sub ι} {X'}, On T X → On T X' →
    (∀ B ∈ 𝓑, SameReducedTests (u' / u) (X.prod (v.value B.toFun)) (.prod X' (v'.value B.toFun))) → SamePairs u u' X X' := by
  obtain ⟨C, -, h⟩ := Q.exists_power 0 0
  choose V Z Γ d h using fun (q : {q : ℚ // 0 < (q : ℝ)}) (n : ℕ) => h q.1 q.2 (1 / (n + 1)) (by positivity) T c
  have γ q n := IsFn₂.const (Q := Q) (Θ.neutral_mem (h q n).neutral)
  have z q n := (h q n).isFn
  refine ⟨.range fun ((q, n, a, b) : _ × ℕ × ℕ × ℕ) => ⟨fun t => scalarBlock (Fin a) (Fin b) (Γ q n) (Z q n t),
    ((γ q n).pow.prod (.const (Class.bot _))).prod ((z q n).pow.prod (z q n).pow)⟩, Set.countable_range _, fun v v' _ _ _ _ x x' k => samePairs v.pos v'.pos x x' fun q n o => ?_⟩
  specialize h ⟨q, o⟩ n
  have off t := On.mono (h.on_Z t) (d ⟨q, o⟩ n).subset_compl_left
  have s {K : Lin} [Tensor K] [ValuedField K] {u} (v : Reader K Q u) : IsScalar (u * q) (1 / (n + 1)) (v.value fun _ => Γ ⟨q, o⟩ n) (v.value (Z ⟨q, o⟩ n)) := fun θ p => by
    rw [v.excMod_eq (γ ..) (z ..) p, v.rk_eq (z ..), mul_comm u, ← div_div_eq_mul_div]; exact h.taylor 0 (by simp) _ (div_pos p v.pos)
  refine ⟨_, _, _, _, v.on (z ..) off, v'.on (z ..) off, (v.rk_eq (z ..)).trans_lt h.genericRank_lt_one, (v'.rk_eq (z ..)).trans (v.rk_eq (z ..)).symm, s v, s v', fun a b => ?_⟩
  rw [← v.block a b (γ ..) (z ..), ← v'.block a b (γ ..) (z ..)]; exact k _ ⟨(⟨q, o⟩, n, a, b), rfl⟩

theorem exists_family (c : T.Countable) : ∃ 𝓑 : Set (Fixed Q × Fixed Q), 𝓑.Countable ∧ ∀ {K K' : Lin} [Tensor K] [Tensor K'] [ValuedField K] [ValuedField K'] {u u'}
    (v : Reader K Q u) (v' : Reader K' Q u') {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {X : K.Sub ι} {X'} (g : Mat ι κ) (h : Mat ι μ), On T X → On T X' →
    (∀ B ∈ 𝓑, SameReducedTests (u' / u) ((X.prod (v.value B.1.toFun)).prod (v.value B.2.toFun)) ((Lin.Sub.prod X' (v'.value B.1.toFun)).prod (v'.value B.2.toFun))) →
    SameReducedTests (u' / u) ((X ⊓ ker g).map h) ((X' ⊓ ker g).map h) := by
  obtain ⟨𝓑, a, first⟩ := exists_scalars Q c
  choose V d o using fun B : Fixed Q => B.isFn.sites
  obtain ⟨𝓒, b, second⟩ := exists_scalars Q (c.union (a.biUnion fun B _ => d B))
  refine ⟨𝓑 ×ˢ 𝓒, a.prod b, fun v v' ι _ _ _ _ _ X X' g h x x' k => (first v v' (by sites) (by sites) fun B m => ?_).image v.pos v'.pos h⟩
  have e {K : Lin} (X : K.Sub ι) (Z : K.Sub B.ι) : (X ⊓ ker g).prod Z = X.prod Z ⊓ ker (g.comp .fst) := by ext; simp [and_right_comm]
  have on {K : Lin} [Tensor K] [ValuedField K] {u} (v : Reader K Q u) {X : K.Sub ι} (x : On T X) : On (T ∪ ⋃ B ∈ 𝓑, V B) (X.prod (v.value B.toFun)) :=
    Class.prod _ (On.mono x Set.subset_union_left) (On.mono (v.on B.isFn (o B)) (Set.subset_union_of_subset_right (Set.subset_biUnion_of_mem m) _))
  rw [e, e]; exact (second v v' (on v x) (on v' x') fun C n => k (B, C) ⟨m, n⟩).kernel v.pos v'.pos _

variable {Q} in
def Reader.Matches {u} (v : Reader K Q u) (X : K.Sub ι) (B : Fixed Q × Fixed Q) (φ : ∀ a, Mat ((ι ⊕ B.1.ι) ⊕ B.2.ι) (Fin a) → ℚ → ℝ) : Prop :=
  ∀ a M (q : ℚ), 0 < (q : ℝ) → test (u * q) M ((X.prod (v.value B.1.toFun)).prod (v.value B.2.toFun)) = φ a M q

theorem exists_universal (c : T.Countable) (g : Mat ι κ) (h : Mat ι μ) : ∃ 𝓑 : Set (Fixed Q × Fixed Q), 𝓑.Countable ∧
    ∀ φ : ∀ (B : Fixed Q × Fixed Q) a, Mat ((ι ⊕ B.1.ι) ⊕ B.2.ι) (Fin a) → ℚ → ℝ, ∃ Ψ : ∀ (ν : Type) [Finite ν], Mat μ ν → ℝ → ℝ,
    ∀ {K : Lin} [Tensor K] [ValuedField K] {u} (v : Reader K Q u) {X}, On T X → (∀ B ∈ 𝓑, v.Matches X B (φ B)) →
      ∀ (ν : Type) [Finite ν] M, ∀ θ > 0, test (u * θ) M ((X ⊓ ker g).map h) = Ψ ν M θ := by
  obtain ⟨𝓑, a, same⟩ := exists_family Q c
  refine ⟨𝓑, a, fun φ => by_contra fun n => n ⟨fun _ _ => 0, fun {K _ _ u} v X x m => (n ⟨fun _ _ M θ => test (u * θ) M ((X ⊓ ker g).map h), fun v' _ x' m' ν _ M θ p => ?_⟩).elim⟩⟩
  dsimp only
  rw [← (same v v' g h x x' fun B k => sameTests_of_forall_rat v.pos v'.pos fun a M q o => (m' B k a M q o).trans (m B k a M q o).symm).test_eq M (mul_pos v.pos p),
    ← mul_assoc, div_mul_cancel₀ _ v.pos.ne']

end RankTwoForms.Points.Mirror
