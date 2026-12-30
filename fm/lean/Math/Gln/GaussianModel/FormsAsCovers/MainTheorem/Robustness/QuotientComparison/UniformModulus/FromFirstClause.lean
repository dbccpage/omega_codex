import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.UniformModulus.EventualTerms

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
noncomputable section
namespace FormsAsCovers.Summit.Main.AssembledFrameData
open Filter Topology Choices GaussianFoundations.Laurent Grand Grand.Variety
open GaussianFoundations (Lin Site)
open Grand.Limit (IsConvex majorant)
open Prime.Term (TestConstants Query Floor)
open Prime.Rays (IsLow Likens)
open Robustness.Covers (Cvx)
attribute [local instance] Prime.Settled.field
variable {G : Given} {C : Choices G} [C.HasGrids] {𝔸 : C.base.counted.Atlas} {Q H} {F : C.Frame Q H} {g : 𝔸.model.Hom C.total C.base.pull} {κ a π size letters y K ε cost η}
  {𝔅 : AssembledFrameData F g κ a π size letters y K ε cost η} {δ : Dials} {m : ℝ} {P : 𝔅.Placing δ m} {S : C.Shared 𝔸} {s : ℚ} {w : Prime.Weight C.Λ} {rows shared : Set Site}
  {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared} {ρ ι : Type} [Fintype ρ]
open Summit.Prime Prime.Strong Prime.Inner.Folding Prime.Term

theorem Placing.Term.HasRankFunctions.mono [NeZero δ.N] [Algebra ℚ (Op (𝔅.home.tame w.zone count apart).L)]
    [∀ (c : (𝔅.home.ground w.zone count apart).Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {x} {t : P.Term S s w count apart x} {r p q} (h : Placing.Term.HasRankFunctions r t p) (le : ∀ u, p u → q u) :
    Placing.Term.HasRankFunctions r t q := Exists.imp (fun _ => Exists.imp fun _ => And.imp_right fun tests u ours a b => And.imp_left (le u) (tests ours a b)) h

variable (g s ρ) in
set_option maxHeartbeats 4000000 in
theorem judges [Nonempty ρ] (stock : S.B.AbsorbsExponent) (N₁ N₂ o M : ℕ) : Judges g S s ρ N₁ N₂ o M := fun J => by
  refine (Uniform.exists_family C.dim ρ N₁ N₂ o M J).mono fun T main => main.elim fun n main => main.elim fun D main => main.mono fun N main => main.mono fun W main E E1 C₀ C1 α α0 => ?_
  have early := main.1
  refine (main.2 C₀ C1 (α / 384) (div_pos α0 (by norm_num))).imp fun α' => .imp_right <| .imp fun ε₀ => .imp_right fun main η₀ z => ?_
  refine (((Inner.tendsto_pos (φ := fun x => 2 * (2 * x)) (by fun_prop) (by simp) fun _ z => mul_pos two_pos (mul_pos two_pos z)).eventually (main η₀ z)).and self_mem_nhdsWithin).mono
    fun η main ι _ => ?_
  have η0 : 0 < η := main.2
  refine (Uniform.exists_both (main.1 ι)).elim fun few main => main.mono fun letters main => (stock.eventually_isBase (ground g)).mono fun H base large => ?_
  intro Q F κ a π size y K ε cost m 𝔅 P j r w Ψ ω short full roomy all
  refine (exists_taken 𝔅 w).imp fun rows => .imp fun shared => .imp fun count => .imp fun apart sites => ⟨sites.1, sites.2.1, fun c β β0 => (all β β0).elim fun ℓ has => ?_⟩
  have base (i) := have k := (ℓ.solid i).choose_spec; base large k.1 k.2.1.choose_spec.1 k.2.1.choose_spec.2 k.2.2
  have clauses := Uniform.exists_clauses (A := 𝔅.home.tame w.zone count apart) (T := P.Term S s w count apart) (η := 2 * η) (α := α / 384) (Lie := Lies (rows ∪ shared)) (letters := letters)
    (fun _ t => t.n) (fun _ t => t.T.V.plain t.T.V.poles) (fun _ t => ℓ.ArisesFromRankFunctions M t) (fun _ t => t.IsThin D)
    (fun x n c => IsLow (2 ^ π.Δ.i • P.tick x n) (ℓ.w + c • FormsAsCovers.Tests.Space.polar H) 1) (fun p : Deg H => Below C.top (beforeFlow C) p)
    (fun _ t p => (t.T.V.G.under (.root _)).IsFraction (t.T.V.poles.under (.root _)) {0, p}) F.L (le_mul_of_one_le_left (mul_pos two_pos η0).le one_le_two)
    ⟨⟨0, 0, .of_nonneg (by simp)⟩, .of_fixed smul_zero⟩
    (fun k mem ν x t u l₀ owns thin above => main.2 k mem (Thin := fun l => (t l).IsThin)
      (fun l => (t l).exists_bundle (owns l) roomy stock large c (fun i => one_smul ℝ (ℓ.Z i) ▸ base i 1 one_pos) early (one_pos.trans_le E1).ne' (t l₀).n
        ((t l₀).Φ.sites w.zone count apart (t l₀).inf).splits) has.2.2.2.1 l₀ ⟨short.2, has.2.1, E1⟩ thin ⟨F.frame.big, ℓ.nef⟩ (fun _ => (t l₀).T.bed.based.mem _) (Banded.splits _ _ _) sites.2.2
      (fun i => ⟨base i, ℓ.nonneg i⟩) (Term.lies_value _ _) (fun _ m => Exists.imp (fun _ => congrArg (Transport.ground C.top.self)) m) above)
    (fun _ _ _ _ k => (IsFraction.of_under _ k).mem) (fun _ _ => .inl ⟨0, map_zero _⟩) (fun _ _ _ _ _ _ _ => Placing.Term.IsThin.mono) (exists_thin S s w count apart full c D)
    (exists_low roomy has.2.2.1) fun x k r => eventually_polar (k := k) (r := r) x sites.2.1 main.1 η0
  refine clauses.imp fun Ours k => ⟨fun x cheap D b => ((has.2.2.2.2 count apart c x cheap D b).and (k.1 x)).mono fun n l i => ?_,
    fun x _ n r => (k.2.1 x n r).mono fun _ k t e u m β l => k t e u m β (short.1 ▸ l), fun x t u m β l => k.2.2 x t u m β (short.1 ▸ l)⟩
  exact (l.1 i).imp fun _ => .imp fun _ => .imp fun _ => .imp_right <| .imp_right <| .imp_right fun k t e =>
    (k t ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.trans has.1.symm⟩).mono (l.2 t e.1)

end FormsAsCovers.Summit.Main.AssembledFrameData
