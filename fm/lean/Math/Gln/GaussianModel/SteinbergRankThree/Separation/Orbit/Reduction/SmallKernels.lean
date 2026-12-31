import Gln.GaussianModel.SteinbergRankThree.Surface.FunctionField

noncomputable section
namespace SteinbergRankThree.Surface
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Generation

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {ι : Type} [Finite ι] {V : Set G} {b : ℝ}

abbrev Ground.Tiny.block {F : S.Ground} (p : ι → F.Tiny V b) (x : P) := Frame.block (fun i => (p i).T) (fun i => (p i).ψ) x

def Ground.Tiny.move {F : S.Ground} (p : F.Tiny V b) (g : Equiv.Perm Site) : F.Tiny V b := ⟨_, _, F.move_mem p.mem g, p.fits.move g, p.small, p.wide⟩

namespace Var
open Ground.Tiny
variable (v : S.Var) (n : V ∈ 𝓝 1)
include n

theorem exists_expr_tiny (b) {A : Ω.Sub ι} {Y} (a : v.Values A Y) {ε : ℝ} (e : 0 < ε) :
    ∃ (n : ℕ) (p : Fin n → v.Tiny V b) (R : Ω.Sub (Fin n × Unit ⊕ ι)), v.const R ∧ ∀ᶠ y in S.generic, dist (Y y) (R.relImage (block p y)) < ε :=
  have ⟨n, g, q, R, c, d⟩ := SubField.exists_expr_pi ((v.field_eq_tiny n b).le (v.field_of_values a)) e
  ⟨n, fun i => (q i).move (g i), R, c, (v.tendsto_dist a (v.values_relImage c (v.values_block (fun i => ((q i).move (g i)).mem) _))).eventually_lt_const d⟩

theorem le_generic (frames : v.frames = S.frames) (top : v.field = ⊤) (dense : ∃ᶠ x in S.generic, v.Rational x) {l : Filter P} (r : ∀ᶠ y in l, v.Rational y)
    (h : ∀ n (p : Fin n → v.Tiny V b) X, v.const X → Tendsto (fun y => rk (block p y ⊓ X)) l (𝓝 (rk (block p v.pt ⊓ X)))) : l ≤ S.generic := by
  have t : TendsToType l (fun _ => .refl v.const) (fun y (p : v.Tiny V b) => p.T.K y p.ψ) fun p => p.T.K v.pt p.ψ :=
    tendsToType_of_excess fun n g q X c => by
      let p i := (q i).move (g i)
      show Tendsto (fun y => exc (block p y) X) l (𝓝 (exc (block p v.pt) X))
      simp only [excess_eq_rank_sub_rank_inf₂]
      exact ((h n p X c).const_sub _).congr fun y => by rw [S.rk_block_eq (fun i => (p i).fits) v.pt y]
  simp only [Surface.generic, le_iInf_iff, le_principal_iff]
  intro k T ψ f X ε e
  have m i := frames.ge (f i).mem
  have q : 0 < ε / 8 := by positivity
  obtain ⟨R, B, -, d, c, near⟩ := v.exists_imitation (.refl _) v.generic (A := X) (top.ge trivial) (Set.countable_iUnion fun i => (T i).countable) q
  replace near y (r : v.Rational y) := abs_le.1 <|
    near (Frame.block T ψ y) (v.const.toClass.pi fun i => r _ (m i) _) (Frame.on_compl_block (Set.disjoint_iUnion_right.1 d) ψ y)
  replace t := t.tendsto_rk <| .inf (tracks_pi fun i => (stable_tracks v.const l (fun y (p : v.Tiny V b) => p.T.K y p.ψ) v.pt).kernel (.refl _) n b
    (fun W m ψ f s w => Tracks.gen (B := fun y (p : v.Tiny V b) => p.T.K y p.ψ) ⟨W, ψ, m, f, s, w⟩) (m i) (ψ i)) (.const c)
  obtain ⟨z, rz, a, least⟩ := (dense.and_eventually (((v.tendsto_rk ((v.values_block m ψ).inf (v.values_const c))).eventually_const_lt
    (sub_lt_self _ q)).and ((S.isMeet_block (fun i => (f i).toWide) X).eventually_le q))).exists
  filter_upwards [r, t.eventually_lt_const (lt_add_of_pos_right _ q)] with y r (l : rk (Frame.block T ψ y ⊓ B) < rk (Frame.block T ψ v.pt ⊓ B) + _) w
  have ⟨⟨_, _⟩, _, _⟩ := And.intro (near y r) (near z rz)
  simp only [excess_eq_rank_sub_rank_inf₂, inf_comm B, inf_comm X] at *
  linarith [least w, S.rk_block_eq f w y]

end Var
end SteinbergRankThree.Surface
