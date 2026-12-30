import Gln.Motives.AbelianVarieties.Shtukas.Fibre.Defs
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology

def Index.Normed (I : Index) {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)] (y : ∀ i, GaussianFoundations.Flag (L i)) : Prop :=
  ∃ C, ∀ᶠ i in I.𝒰, ‖y i‖ ≤ C * √(I.U i)

abbrev Index.Centred (I : Index) {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)] (y : ∀ i, GaussianFoundations.Flag (L i)) : Prop :=
  Tendsto (fun i => GaussianFoundations.Flag.mean (y i) / √(I.U i)) I.𝒰 (𝓝 0)

def Fibre.IsSum {I : Index} {S : I → System} (φ : Fibre I S) {Ω : I → Type} (y z w : ∀ i, (S i).Flag (Ω i)) : Prop :=
  ∀ ε > 0, ∀ᶠ c in 𝓝[>] 0, ∀ᶠ i in I.𝒰,
    dist (((φ.red c i).flag (y i)) + ((φ.red c i).flag (z i))) ((φ.red c i).flag (w i)) ≤ ε * √(I.U i)

set_option linter.unusedVariables false in
set_option maxHeartbeats 2000000 in
class StateTheory : Prop where
  pairing_oplus : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {Ω Ω' : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)] {y z : ∀ i, (S i).Flag (Ω i)} {y' z' : ∀ i, (S i).Flag (Ω' i)}
    (hy : I.Tame y) (hz : I.Tame z) (hy' : I.Tame y') (hz' : I.Tame z') (my : I.Centred y) (mz : I.Centred z),
    φ.pairing (fun i => (S i).oplus (y i) (y' i)) (fun i => (S i).oplus (z i) (z' i)) = φ.pairing y z + φ.pairing y' z'
  same_of_oplus : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {Ω Ω' : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)] {y z : ∀ i, (S i).Flag (Ω i)} {y' z' : ∀ i, (S i).Flag (Ω' i)}
    (e : φ.Same (fun i => (S i).oplus (y i) (y' i)) (fun i => (S i).oplus (z i) (z' i))) (hy : I.Tame y) (hz : I.Tame z) (hy' : I.Tame y') (hz' : I.Tame z') (my : I.Centred y) (mz : I.Centred z),
    φ.Same y z ∧ φ.Same y' z'
  isSum_oplus : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {Ω Ω' : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)] {y z w : ∀ i, (S i).Flag (Ω i)} {y' z' w' : ∀ i, (S i).Flag (Ω' i)}
    (e : φ.IsSum y z w) (e' : φ.IsSum y' z' w') (hy : I.Tame y) (hz : I.Tame z) (hy' : I.Tame y') (hz' : I.Tame z'),
    φ.IsSum (fun i => (S i).oplus (y i) (y' i)) (fun i => (S i).oplus (z i) (z' i)) (fun i => (S i).oplus (w i) (w' i))
  state_zero : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    (hX : I.Sample X),
    φ.State (X := X) fun _ => 0
  state_whole : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] {b : ℝ}
    (hX : I.Sample X) (hb : 0 ≤ b),
    φ.State (fun i => (S i).whole (X i) (-b))
  state_congr : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y Z : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) (e : φ.Same Y Z),
    φ.State Z
  state_oplus : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)}
    (h : φ.State Y) (h' : φ.State Y'),
    φ.State (fun i => (S i).oplus (Y i) (Y' i))
  state_smul : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)} {c : ℝ}
    (h : φ.State Y) (hc : 0 ≤ c),
    φ.State (fun i => ((c : ℝ) • Y i))
  state_move : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) (e : ∀ i, X i ≃+ X' i),
    φ.State (fun i => (S i).move (e i).toEquiv (Y i))
  state_sum : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y Y' Z : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) (h' : φ.State Y') (e : φ.IsSum Y Y' Z) (hZ : I.Tame Z),
    φ.State Z
  state_along : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)] {Y : ∀ i, (S i).Flag (X i)} {j : ∀ i, X i →+ X' i}
    (h : φ.State Y) (hX : I.Sample X') (hj : ∀ᶠ i in I.𝒰, ∃ r : X' i →+ X i, ∀ x, r (j i x) = x),
    φ.State (fun i => (S i).along (j i) (Y i))
  state_mor_along : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)] {Y : ∀ i, (S i).Flag (X i)} {j : ∀ i, X i →+ X' i}
    (h : φ.State Y) (hX : I.Sample X') (hj : ∀ᶠ i in I.𝒰, ∃ r : X' i →+ X i, ∀ x, r (j i x) = x),
    φ.Mor Y (fun i => (S i).along (j i) (Y i)) j
  state_along_mor : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X X' X'' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, AddCommGroup (X'' i)] [∀ i, Finite (X' i)] {Y : ∀ i, (S i).Flag (X i)} {Y'' : ∀ i, (S i).Flag (X'' i)} {j : ∀ i, X i →+ X' i} {f : ∀ i, X' i →+ X'' i}
    (h : φ.State Y) (hX : I.Sample X') (hj : ∀ᶠ i in I.𝒰, ∃ r : X' i →+ X i, ∀ x, r (j i x) = x) (h'' : φ.State Y'') (m : φ.Mor Y Y'' fun i => (f i).comp (j i)),
    φ.Mor (fun i => (S i).along (j i) (Y i)) Y'' f
  exists_pi : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → I → Type} [∀ k i, AddCommGroup (X k i)] {Y : ∀ k i, (S i).Flag (X k i)}
    (h : ∀ k, φ.State (Y k)),
    ∃ Z : ∀ i, (S i).Flag (∀ k, X k i), φ.State Z ∧ (∀ k, φ.Mor Z (Y k) fun i => Pi.evalAddMonoidHom (X · i) k) ∧ ∀ k, φ.Mor (Y k) Z fun i => AddMonoidHom.single (X · i) k
  mor_comp : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X X' X'' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, AddCommGroup (X'' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)} {Y'' : ∀ i, (S i).Flag (X'' i)} {f : ∀ i, X i →+ X' i} {g : ∀ i, X' i →+ X'' i}
    (mg : φ.Mor Y' Y'' g) (mf : φ.Mor Y Y' f) (h : φ.State Y) (h' : φ.State Y') (h'' : φ.State Y''),
    φ.Mor Y Y'' fun i => (g i).comp (f i)
  mor_sum : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y₁ Y₂ Z : ∀ i, (S i).Flag (X i)} {Y₁' Y₂' Z' : ∀ i, (S i).Flag (X' i)} {f : ∀ i, X i →+ X' i}
    (m₁ : φ.Mor Y₁ Y₁' f) (m₂ : φ.Mor Y₂ Y₂' f) (h₁ : φ.State Y₁) (h₁' : φ.State Y₁') (h₂ : φ.State Y₂) (h₂' : φ.State Y₂') (e : φ.IsSum Y₁ Y₂ Z) (e' : φ.IsSum Y₁' Y₂' Z'),
    φ.Mor Z Z' f
  state_mor_inl : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)}
    (h : φ.State Y) (h' : φ.State Y'),
    φ.Mor Y (fun i => (S i).oplus (Y i) (Y' i)) fun _ => .inl _ _
  state_mor_inr : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)}
    (h : φ.State Y) (h' : φ.State Y'),
    φ.Mor Y' (fun i => (S i).oplus (Y i) (Y' i)) fun _ => .inr _ _
  state_mor_fst : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)}
    (h : φ.State Y) (h' : φ.State Y'),
    φ.Mor (fun i => (S i).oplus (Y i) (Y' i)) Y fun _ => .fst _ _
  state_mor_snd : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)}
    (h : φ.State Y) (h' : φ.State Y'),
    φ.Mor (fun i => (S i).oplus (Y i) (Y' i)) Y' fun _ => .snd _ _
  state_mor_move : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) (e : ∀ i, X i ≃+ X' i),
    φ.Mor Y (fun i => (S i).move (e i).toEquiv (Y i)) fun i => (e i).toAddMonoidHom
  state_move_mor : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) (e : ∀ i, X i ≃+ X' i),
    φ.Mor (fun i => (S i).move (e i).toEquiv (Y i)) Y fun i => (e i).symm.toAddMonoidHom
  state_zero_mor : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)] {Y : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) (f : ∀ i, X' i →+ X i),
    φ.Mor (fun _ => 0) Y f
  state_mor_smul : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)} {c c' : ℝ}
    (h : φ.State Y) (hc : 0 ≤ c) (le : c ≤ c'),
    φ.Mor (fun i => ((c : ℝ) • Y i)) (fun i => ((c' : ℝ) • Y i)) fun _ => .id _
  whole_mor : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X i)] [∀ i, Finite (X' i)] {b b' : ℝ}
    (le : b ≤ b') (f : ∀ i, X i →+ X' i),
    φ.Mor (fun i => (S i).whole (X i) (-b)) (fun i => (S i).whole (X' i) (-b')) f
  state_rk_nonneg : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X Z : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Z i)] {Y : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) (f : ∀ i, X i →+ Z i),
    0 ≤ φ.rk Y f
  state_rk_mono : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X Z Z' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Z i)] [∀ i, AddCommGroup (Z' i)] {Y : ∀ i, (S i).Flag (X i)} {f : ∀ i, X i →+ Z i} {g : ∀ i, X i →+ Z' i}
    (h : φ.State Y) (le : ∀ᶠ i in I.𝒰, (f i).ker ≤ (g i).ker),
    φ.rk Y g ≤ φ.rk Y f
  state_rk_prodMap : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X X' Z Z' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, AddCommGroup (Z i)] [∀ i, AddCommGroup (Z' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)}
    (h : φ.State Y) (h' : φ.State Y') (f : ∀ i, X i →+ Z i) (g : ∀ i, X' i →+ Z' i),
    φ.rk (fun i => (S i).oplus (Y i) (Y' i)) (fun i => (f i).prodMap (g i)) = φ.rk Y f + φ.rk Y' g
  state_rk_triangle : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X X' Z Z' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, AddCommGroup (Z i)] [∀ i, AddCommGroup (Z' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)}
    (h : φ.State Y) (h' : φ.State Y') (f : ∀ i, X i →+ Z i) (k : ∀ i, X' i →+ Z i) (g : ∀ i, X' i →+ Z' i),
    φ.rk Y f + φ.rk Y' g ≤ φ.rk (fun i => (S i).oplus (Y i) (Y' i)) fun i => ((f i).coprod (k i)).prod ((g i).comp (.snd _ _))
  mor_rk_le : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X X' Z : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, AddCommGroup (Z i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)} {f : ∀ i, X i →+ X' i}
    (m : φ.Mor Y Y' f) (h : φ.State Y) (h' : φ.State Y') (g : ∀ i, X' i →+ Z i),
    φ.rk Y (fun i => (g i).comp (f i)) ≤ φ.rk Y' g
  state_mor_iff_rk : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)}
    (h : φ.State Y) (h' : φ.State Y') (f : ∀ i, X i →+ X' i),
    φ.Mor Y Y' f ↔ φ.rk (fun i => (S i).oplus (Y i) (Y' i)) (fun i => (f i).coprod (.id _)) ≤ φ.rk Y' fun i => .id (X' i)
  mor_same : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y Y' : ∀ i, (S i).Flag (X i)}
    (m : φ.Mor Y Y' fun _ => .id _) (m' : φ.Mor Y' Y fun _ => .id _) (h : φ.State Y) (h' : φ.State Y'),
    φ.Same Y Y'
  state_rk_smul : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X Z : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Z i)] {Y : ∀ i, (S i).Flag (X i)} {c : ℝ}
    (h : φ.State Y) (hc : 0 ≤ c) (f : ∀ i, X i →+ Z i),
    φ.rk (fun i => ((c : ℝ) • Y i)) f = c * φ.rk Y f
  state_rk_congr : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X Z : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Z i)] {Y Y' : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) (e : φ.Same Y Y') (f : ∀ i, X i →+ Z i),
    φ.rk Y f = φ.rk Y' f
  rk_whole : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X Z : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Z i)] [∀ i, Finite (X i)]
    (hX : I.Sample X) (b : ℝ) (f : ∀ i, X i →+ Z i),
    φ.rk (fun i => (S i).whole (X i) (-b)) f = b * I.lim fun i => Real.log (f i).ker.index / I.U i
  state_rk_id : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y),
    φ.rk Y (fun i => .id (X i)) = φ.pairing Y (fun i => (S i).whole (X i) (-1))
  state_rk_sum_le : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y Y' Z : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) (h' : φ.State Y') (e : φ.IsSum Y Y' Z) (f : ∀ i, X i →+ X' i),
    φ.rk Z f ≤ φ.rk Y f + φ.rk Y' f
  state_rk_sum_id : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y Y' Z : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) (h' : φ.State Y') (e : φ.IsSum Y Y' Z),
    φ.rk Z (fun i => .id (X i)) = φ.rk Y (fun i => .id (X i)) + φ.rk Y' fun i => .id (X i)
  state_sum_whole_cancel : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y Z : ∀ i, (S i).Flag (X i)} {b : ℝ}
    (h : φ.State Y) (e : φ.IsSum Y (fun i => (S i).whole (X i) (-b)) Z),
    φ.IsSum Z (fun i => (S i).whole (X i) b) Y
  state_rk_sum_whole : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y Z : ∀ i, (S i).Flag (X i)} {b : ℝ}
    (h : φ.State Y) (e : φ.IsSum Y (fun i => (S i).whole (X i) (-b)) Z) (f : ∀ i, X i →+ X' i),
    φ.rk Z f = φ.rk Y f + b * I.lim fun i => Real.log (f i).ker.index / I.U i
  state_count : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {R : Type} [CommRing R] [Adic R] {ι : Type} [Fintype ι] {n : I → ℕ} {t : ι → I → ℕ} {X Z : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Z i)] {Y : ∀ i, (S i).Flag (X i)} {x : ι → ∀ i, Res R R (n i) →+ X i} {f : ∀ i, X i →+ Z i}
    (h : φ.State Y) (hn : I.Modulus n) (ht : ∀ k, t k ≤ n) (m : ∀ k, φ.Mor (fun i => (S i).β R (n i) (t k i)) Y (x k)) (inj : ∀ᶠ i in I.𝒰, ∀ b : ι → ℤ, (∀ k, |b k| < (Adic.L R : ℤ) ^ t k i) → ∑ k, b k • f i (x k i (Submodule.Quotient.mk 1)) = 0 → b = 0),
    ∑ k, I.lim (fun i => t k i * Real.log (Adic.L R) / I.U i) ≤ φ.rk Y f
  box_rk_id : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
    (h : φ.Box Y D),
    φ.rk Y (fun i => .id (X i)) = I.lim fun i => Real.log (D i).index / I.U i
  box_rk_quot : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
    (h : φ.Box Y D),
    φ.rk Y (fun i => QuotientAddGroup.mk' (D i)) = I.lim fun i => Real.log (D i).index / I.U i
  box_pairing_self : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
    (h : φ.Box Y D),
    φ.pairing Y Y = I.lim fun i => Real.log (D i).index / I.U i
  box_isSum : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
    (h : φ.Box Y D),
    φ.IsSum Y (fun i => (S i).quot (D i)) fun _ => 0
  state_box : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
    (h : φ.State Y) (r : (I.lim fun i => Real.log (D i).index / I.U i) ≤ φ.rk Y (fun i => QuotientAddGroup.mk' (D i))) (short : φ.pairing Y Y ≤ I.lim fun i => Real.log (D i).index / I.U i),
    φ.Box Y D
  box_congr : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y Z : ∀ i, (S i).Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
    (h : φ.Box Y D) (e : φ.Same Y Z),
    φ.Box Z D
  box_oplus : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)} {D : ∀ i, AddSubgroup (X i)} {D' : ∀ i, AddSubgroup (X' i)}
    (h : φ.Box Y D) (h' : φ.Box Y' D'),
    φ.Box (fun i => (S i).oplus (Y i) (Y' i)) fun i => (D i).prod (D' i)
  box_move : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
    (h : φ.Box Y D) (e : ∀ i, X i ≃+ X' i),
    φ.Box (fun i => (S i).move (e i).toEquiv (Y i)) fun i => (D i).comap (e i).symm.toAddMonoidHom
  box_whole : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    (hX : I.Sample X),
    φ.Box (fun i => (S i).whole (X i) (-1)) fun _ => ⊥
  box_rigid : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y M : ∀ i, (S i).Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
    (h : φ.Box Y D) (γ : ∀ i, X i ≃+ X i) (e : φ.IsSum Y (fun i => (S i).move (γ i).toEquiv (Y i)) M) (r : φ.rk M (fun i => .id (X i)) ≤ φ.rk M (fun i => QuotientAddGroup.mk' (D i))),
    φ.Same (fun i => (S i).move (γ i).toEquiv (Y i)) Y
  box_mor_of_smul : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)} {D : ∀ i, AddSubgroup (X i)} {D' : ∀ i, AddSubgroup (X' i)} {c c' : ℝ} {f : ∀ i, X i →+ X' i}
    (h : φ.Box Y D) (h' : φ.Box Y' D') (hc : 0 < c) (hc' : 0 < c') (m : φ.Mor (fun i => ((c : ℝ) • Y i)) (fun i => ((c' : ℝ) • Y' i)) f),
    φ.Mor Y Y' f
  box_mor_whole : ∀ {I : Index} {S : I → System} {φ : Fibre I S} {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
    (h : φ.Box Y D),
    φ.Mor Y (fun i => (S i).whole (X i) (-1)) fun _ => .id _
  isLattice_β : ∀ {I : Index} {S : I → System} {φ : Fibre I S} 
    (R : Type) [CommRing R] [Adic R],
    φ.IsLattice fun i => (S i).β R

namespace Fibre
variable [StateTheory] {I : Index} {S : I → System} {φ : Fibre I S}

theorem pairing_oplus {Ω Ω' : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)] {y z : ∀ i, (S i).Flag (Ω i)} {y' z' : ∀ i, (S i).Flag (Ω' i)}
    (hy : I.Tame y) (hz : I.Tame z) (hy' : I.Tame y') (hz' : I.Tame z') (my : I.Centred y) (mz : I.Centred z) :
    φ.pairing (fun i => (S i).oplus (y i) (y' i)) (fun i => (S i).oplus (z i) (z' i)) = φ.pairing y z + φ.pairing y' z' :=
  StateTheory.pairing_oplus hy hz hy' hz' my mz

theorem Same.of_oplus {Ω Ω' : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)] {y z : ∀ i, (S i).Flag (Ω i)} {y' z' : ∀ i, (S i).Flag (Ω' i)}
    (e : φ.Same (fun i => (S i).oplus (y i) (y' i)) (fun i => (S i).oplus (z i) (z' i))) (hy : I.Tame y) (hz : I.Tame z) (hy' : I.Tame y') (hz' : I.Tame z') (my : I.Centred y) (mz : I.Centred z) :
    φ.Same y z ∧ φ.Same y' z' :=
  StateTheory.same_of_oplus e hy hz hy' hz' my mz

theorem IsSum.oplus {Ω Ω' : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)] {y z w : ∀ i, (S i).Flag (Ω i)} {y' z' w' : ∀ i, (S i).Flag (Ω' i)}
    (e : φ.IsSum y z w) (e' : φ.IsSum y' z' w') (hy : I.Tame y) (hz : I.Tame z) (hy' : I.Tame y') (hz' : I.Tame z') :
    φ.IsSum (fun i => (S i).oplus (y i) (y' i)) (fun i => (S i).oplus (z i) (z' i)) (fun i => (S i).oplus (w i) (w' i)) :=
  StateTheory.isSum_oplus e e' hy hz hy' hz'

theorem state_zero {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    (hX : I.Sample X) :
    φ.State (X := X) fun _ => 0 :=
  StateTheory.state_zero hX

theorem state_whole {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)] {b : ℝ}
    (hX : I.Sample X) (hb : 0 ≤ b) :
    φ.State (fun i => (S i).whole (X i) (-b)) :=
  StateTheory.state_whole hX hb

theorem State.congr {X : I → Type} [∀ i, AddCommGroup (X i)] {Y Z : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) (e : φ.Same Y Z) :
    φ.State Z :=
  StateTheory.state_congr h e

theorem State.oplus {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)}
    (h : φ.State Y) (h' : φ.State Y') :
    φ.State (fun i => (S i).oplus (Y i) (Y' i)) :=
  StateTheory.state_oplus h h'

theorem State.smul {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)} {c : ℝ}
    (h : φ.State Y) (hc : 0 ≤ c) :
    φ.State (fun i => ((c : ℝ) • Y i)) :=
  StateTheory.state_smul h hc

theorem State.move {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) (e : ∀ i, X i ≃+ X' i) :
    φ.State (fun i => (S i).move (e i).toEquiv (Y i)) :=
  StateTheory.state_move h e

theorem State.sum {X : I → Type} [∀ i, AddCommGroup (X i)] {Y Y' Z : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) (h' : φ.State Y') (e : φ.IsSum Y Y' Z) (hZ : I.Tame Z) :
    φ.State Z :=
  StateTheory.state_sum h h' e hZ

theorem State.along {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)] {Y : ∀ i, (S i).Flag (X i)} {j : ∀ i, X i →+ X' i}
    (h : φ.State Y) (hX : I.Sample X') (hj : ∀ᶠ i in I.𝒰, ∃ r : X' i →+ X i, ∀ x, r (j i x) = x) :
    φ.State (fun i => (S i).along (j i) (Y i)) :=
  StateTheory.state_along h hX hj

theorem State.mor_along {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)] {Y : ∀ i, (S i).Flag (X i)} {j : ∀ i, X i →+ X' i}
    (h : φ.State Y) (hX : I.Sample X') (hj : ∀ᶠ i in I.𝒰, ∃ r : X' i →+ X i, ∀ x, r (j i x) = x) :
    φ.Mor Y (fun i => (S i).along (j i) (Y i)) j :=
  StateTheory.state_mor_along h hX hj

theorem State.along_mor {X X' X'' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, AddCommGroup (X'' i)] [∀ i, Finite (X' i)] {Y : ∀ i, (S i).Flag (X i)} {Y'' : ∀ i, (S i).Flag (X'' i)} {j : ∀ i, X i →+ X' i} {f : ∀ i, X' i →+ X'' i}
    (h : φ.State Y) (hX : I.Sample X') (hj : ∀ᶠ i in I.𝒰, ∃ r : X' i →+ X i, ∀ x, r (j i x) = x) (h'' : φ.State Y'') (m : φ.Mor Y Y'' fun i => (f i).comp (j i)) :
    φ.Mor (fun i => (S i).along (j i) (Y i)) Y'' f :=
  StateTheory.state_along_mor h hX hj h'' m

theorem exists_pi {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → I → Type} [∀ k i, AddCommGroup (X k i)] {Y : ∀ k i, (S i).Flag (X k i)}
    (h : ∀ k, φ.State (Y k)) :
    ∃ Z : ∀ i, (S i).Flag (∀ k, X k i), φ.State Z ∧ (∀ k, φ.Mor Z (Y k) fun i => Pi.evalAddMonoidHom (X · i) k) ∧ ∀ k, φ.Mor (Y k) Z fun i => AddMonoidHom.single (X · i) k :=
  StateTheory.exists_pi h

theorem Mor.comp {X X' X'' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, AddCommGroup (X'' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)} {Y'' : ∀ i, (S i).Flag (X'' i)} {f : ∀ i, X i →+ X' i} {g : ∀ i, X' i →+ X'' i}
    (mg : φ.Mor Y' Y'' g) (mf : φ.Mor Y Y' f) (h : φ.State Y) (h' : φ.State Y') (h'' : φ.State Y'') :
    φ.Mor Y Y'' fun i => (g i).comp (f i) :=
  StateTheory.mor_comp mg mf h h' h''

theorem Mor.sum {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y₁ Y₂ Z : ∀ i, (S i).Flag (X i)} {Y₁' Y₂' Z' : ∀ i, (S i).Flag (X' i)} {f : ∀ i, X i →+ X' i}
    (m₁ : φ.Mor Y₁ Y₁' f) (m₂ : φ.Mor Y₂ Y₂' f) (h₁ : φ.State Y₁) (h₁' : φ.State Y₁') (h₂ : φ.State Y₂) (h₂' : φ.State Y₂') (e : φ.IsSum Y₁ Y₂ Z) (e' : φ.IsSum Y₁' Y₂' Z') :
    φ.Mor Z Z' f :=
  StateTheory.mor_sum m₁ m₂ h₁ h₁' h₂ h₂' e e'

theorem State.mor_inl {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)}
    (h : φ.State Y) (h' : φ.State Y') :
    φ.Mor Y (fun i => (S i).oplus (Y i) (Y' i)) fun _ => .inl _ _ :=
  StateTheory.state_mor_inl h h'

theorem State.mor_inr {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)}
    (h : φ.State Y) (h' : φ.State Y') :
    φ.Mor Y' (fun i => (S i).oplus (Y i) (Y' i)) fun _ => .inr _ _ :=
  StateTheory.state_mor_inr h h'

theorem State.mor_fst {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)}
    (h : φ.State Y) (h' : φ.State Y') :
    φ.Mor (fun i => (S i).oplus (Y i) (Y' i)) Y fun _ => .fst _ _ :=
  StateTheory.state_mor_fst h h'

theorem State.mor_snd {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)}
    (h : φ.State Y) (h' : φ.State Y') :
    φ.Mor (fun i => (S i).oplus (Y i) (Y' i)) Y' fun _ => .snd _ _ :=
  StateTheory.state_mor_snd h h'

theorem State.mor_move {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) (e : ∀ i, X i ≃+ X' i) :
    φ.Mor Y (fun i => (S i).move (e i).toEquiv (Y i)) fun i => (e i).toAddMonoidHom :=
  StateTheory.state_mor_move h e

theorem State.move_mor {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) (e : ∀ i, X i ≃+ X' i) :
    φ.Mor (fun i => (S i).move (e i).toEquiv (Y i)) Y fun i => (e i).symm.toAddMonoidHom :=
  StateTheory.state_move_mor h e

theorem State.zero_mor {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X' i)] {Y : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) (f : ∀ i, X' i →+ X i) :
    φ.Mor (fun _ => 0) Y f :=
  StateTheory.state_zero_mor h f

theorem State.mor_smul {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)} {c c' : ℝ}
    (h : φ.State Y) (hc : 0 ≤ c) (le : c ≤ c') :
    φ.Mor (fun i => ((c : ℝ) • Y i)) (fun i => ((c' : ℝ) • Y i)) fun _ => .id _ :=
  StateTheory.state_mor_smul h hc le

theorem whole_mor {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X i)] [∀ i, Finite (X' i)] {b b' : ℝ}
    (le : b ≤ b') (f : ∀ i, X i →+ X' i) :
    φ.Mor (fun i => (S i).whole (X i) (-b)) (fun i => (S i).whole (X' i) (-b')) f :=
  StateTheory.whole_mor le f

theorem State.rk_nonneg {X Z : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Z i)] {Y : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) (f : ∀ i, X i →+ Z i) :
    0 ≤ φ.rk Y f :=
  StateTheory.state_rk_nonneg h f

theorem State.rk_mono {X Z Z' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Z i)] [∀ i, AddCommGroup (Z' i)] {Y : ∀ i, (S i).Flag (X i)} {f : ∀ i, X i →+ Z i} {g : ∀ i, X i →+ Z' i}
    (h : φ.State Y) (le : ∀ᶠ i in I.𝒰, (f i).ker ≤ (g i).ker) :
    φ.rk Y g ≤ φ.rk Y f :=
  StateTheory.state_rk_mono h le

theorem State.rk_prodMap {X X' Z Z' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, AddCommGroup (Z i)] [∀ i, AddCommGroup (Z' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)}
    (h : φ.State Y) (h' : φ.State Y') (f : ∀ i, X i →+ Z i) (g : ∀ i, X' i →+ Z' i) :
    φ.rk (fun i => (S i).oplus (Y i) (Y' i)) (fun i => (f i).prodMap (g i)) = φ.rk Y f + φ.rk Y' g :=
  StateTheory.state_rk_prodMap h h' f g

theorem State.rk_triangle {X X' Z Z' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, AddCommGroup (Z i)] [∀ i, AddCommGroup (Z' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)}
    (h : φ.State Y) (h' : φ.State Y') (f : ∀ i, X i →+ Z i) (k : ∀ i, X' i →+ Z i) (g : ∀ i, X' i →+ Z' i) :
    φ.rk Y f + φ.rk Y' g ≤ φ.rk (fun i => (S i).oplus (Y i) (Y' i)) fun i => ((f i).coprod (k i)).prod ((g i).comp (.snd _ _)) :=
  StateTheory.state_rk_triangle h h' f k g

theorem Mor.rk_le {X X' Z : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] [∀ i, AddCommGroup (Z i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)} {f : ∀ i, X i →+ X' i}
    (m : φ.Mor Y Y' f) (h : φ.State Y) (h' : φ.State Y') (g : ∀ i, X' i →+ Z i) :
    φ.rk Y (fun i => (g i).comp (f i)) ≤ φ.rk Y' g :=
  StateTheory.mor_rk_le m h h' g

theorem State.mor_iff_rk {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)}
    (h : φ.State Y) (h' : φ.State Y') (f : ∀ i, X i →+ X' i) :
    φ.Mor Y Y' f ↔ φ.rk (fun i => (S i).oplus (Y i) (Y' i)) (fun i => (f i).coprod (.id _)) ≤ φ.rk Y' fun i => .id (X' i) :=
  StateTheory.state_mor_iff_rk h h' f

theorem Mor.same {X : I → Type} [∀ i, AddCommGroup (X i)] {Y Y' : ∀ i, (S i).Flag (X i)}
    (m : φ.Mor Y Y' fun _ => .id _) (m' : φ.Mor Y' Y fun _ => .id _) (h : φ.State Y) (h' : φ.State Y') :
    φ.Same Y Y' :=
  StateTheory.mor_same m m' h h'

theorem State.rk_smul {X Z : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Z i)] {Y : ∀ i, (S i).Flag (X i)} {c : ℝ}
    (h : φ.State Y) (hc : 0 ≤ c) (f : ∀ i, X i →+ Z i) :
    φ.rk (fun i => ((c : ℝ) • Y i)) f = c * φ.rk Y f :=
  StateTheory.state_rk_smul h hc f

theorem State.rk_congr {X Z : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Z i)] {Y Y' : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) (e : φ.Same Y Y') (f : ∀ i, X i →+ Z i) :
    φ.rk Y f = φ.rk Y' f :=
  StateTheory.state_rk_congr h e f

theorem rk_whole {X Z : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Z i)] [∀ i, Finite (X i)]
    (hX : I.Sample X) (b : ℝ) (f : ∀ i, X i →+ Z i) :
    φ.rk (fun i => (S i).whole (X i) (-b)) f = b * I.lim fun i => Real.log (f i).ker.index / I.U i :=
  StateTheory.rk_whole hX b f

theorem State.rk_id {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) :
    φ.rk Y (fun i => .id (X i)) = φ.pairing Y (fun i => (S i).whole (X i) (-1)) :=
  StateTheory.state_rk_id h

theorem State.rk_sum_le {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y Y' Z : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) (h' : φ.State Y') (e : φ.IsSum Y Y' Z) (f : ∀ i, X i →+ X' i) :
    φ.rk Z f ≤ φ.rk Y f + φ.rk Y' f :=
  StateTheory.state_rk_sum_le h h' e f

theorem State.rk_sum_id {X : I → Type} [∀ i, AddCommGroup (X i)] {Y Y' Z : ∀ i, (S i).Flag (X i)}
    (h : φ.State Y) (h' : φ.State Y') (e : φ.IsSum Y Y' Z) :
    φ.rk Z (fun i => .id (X i)) = φ.rk Y (fun i => .id (X i)) + φ.rk Y' fun i => .id (X i) :=
  StateTheory.state_rk_sum_id h h' e

theorem State.sum_whole_cancel {X : I → Type} [∀ i, AddCommGroup (X i)] {Y Z : ∀ i, (S i).Flag (X i)} {b : ℝ}
    (h : φ.State Y) (e : φ.IsSum Y (fun i => (S i).whole (X i) (-b)) Z) :
    φ.IsSum Z (fun i => (S i).whole (X i) b) Y :=
  StateTheory.state_sum_whole_cancel h e

theorem State.rk_sum_whole {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y Z : ∀ i, (S i).Flag (X i)} {b : ℝ}
    (h : φ.State Y) (e : φ.IsSum Y (fun i => (S i).whole (X i) (-b)) Z) (f : ∀ i, X i →+ X' i) :
    φ.rk Z f = φ.rk Y f + b * I.lim fun i => Real.log (f i).ker.index / I.U i :=
  StateTheory.state_rk_sum_whole h e f

theorem State.count {R : Type} [CommRing R] [Adic R] {ι : Type} [Fintype ι] {n : I → ℕ} {t : ι → I → ℕ} {X Z : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Z i)] {Y : ∀ i, (S i).Flag (X i)} {x : ι → ∀ i, Res R R (n i) →+ X i} {f : ∀ i, X i →+ Z i}
    (h : φ.State Y) (hn : I.Modulus n) (ht : ∀ k, t k ≤ n) (m : ∀ k, φ.Mor (fun i => (S i).β R (n i) (t k i)) Y (x k)) (inj : ∀ᶠ i in I.𝒰, ∀ b : ι → ℤ, (∀ k, |b k| < (Adic.L R : ℤ) ^ t k i) → ∑ k, b k • f i (x k i (Submodule.Quotient.mk 1)) = 0 → b = 0) :
    ∑ k, I.lim (fun i => t k i * Real.log (Adic.L R) / I.U i) ≤ φ.rk Y f :=
  StateTheory.state_count h hn ht m inj

theorem Box.rk_id {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
    (h : φ.Box Y D) :
    φ.rk Y (fun i => .id (X i)) = I.lim fun i => Real.log (D i).index / I.U i :=
  StateTheory.box_rk_id h

theorem Box.rk_quot {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
    (h : φ.Box Y D) :
    φ.rk Y (fun i => QuotientAddGroup.mk' (D i)) = I.lim fun i => Real.log (D i).index / I.U i :=
  StateTheory.box_rk_quot h

theorem Box.pairing_self {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
    (h : φ.Box Y D) :
    φ.pairing Y Y = I.lim fun i => Real.log (D i).index / I.U i :=
  StateTheory.box_pairing_self h

theorem Box.isSum {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
    (h : φ.Box Y D) :
    φ.IsSum Y (fun i => (S i).quot (D i)) fun _ => 0 :=
  StateTheory.box_isSum h

theorem State.box {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
    (h : φ.State Y) (r : (I.lim fun i => Real.log (D i).index / I.U i) ≤ φ.rk Y (fun i => QuotientAddGroup.mk' (D i))) (short : φ.pairing Y Y ≤ I.lim fun i => Real.log (D i).index / I.U i) :
    φ.Box Y D :=
  StateTheory.state_box h r short

theorem Box.congr {X : I → Type} [∀ i, AddCommGroup (X i)] {Y Z : ∀ i, (S i).Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
    (h : φ.Box Y D) (e : φ.Same Y Z) :
    φ.Box Z D :=
  StateTheory.box_congr h e

theorem Box.oplus {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)} {D : ∀ i, AddSubgroup (X i)} {D' : ∀ i, AddSubgroup (X' i)}
    (h : φ.Box Y D) (h' : φ.Box Y' D') :
    φ.Box (fun i => (S i).oplus (Y i) (Y' i)) fun i => (D i).prod (D' i) :=
  StateTheory.box_oplus h h'

theorem Box.move {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
    (h : φ.Box Y D) (e : ∀ i, X i ≃+ X' i) :
    φ.Box (fun i => (S i).move (e i).toEquiv (Y i)) fun i => (D i).comap (e i).symm.toAddMonoidHom :=
  StateTheory.box_move h e

theorem box_whole {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    (hX : I.Sample X) :
    φ.Box (fun i => (S i).whole (X i) (-1)) fun _ => ⊥ :=
  StateTheory.box_whole hX

theorem Box.rigid {X : I → Type} [∀ i, AddCommGroup (X i)] {Y M : ∀ i, (S i).Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
    (h : φ.Box Y D) (γ : ∀ i, X i ≃+ X i) (e : φ.IsSum Y (fun i => (S i).move (γ i).toEquiv (Y i)) M) (r : φ.rk M (fun i => .id (X i)) ≤ φ.rk M (fun i => QuotientAddGroup.mk' (D i))) :
    φ.Same (fun i => (S i).move (γ i).toEquiv (Y i)) Y :=
  StateTheory.box_rigid h γ e r

theorem Box.mor_of_smul {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)] {Y : ∀ i, (S i).Flag (X i)} {Y' : ∀ i, (S i).Flag (X' i)} {D : ∀ i, AddSubgroup (X i)} {D' : ∀ i, AddSubgroup (X' i)} {c c' : ℝ} {f : ∀ i, X i →+ X' i}
    (h : φ.Box Y D) (h' : φ.Box Y' D') (hc : 0 < c) (hc' : 0 < c') (m : φ.Mor (fun i => ((c : ℝ) • Y i)) (fun i => ((c' : ℝ) • Y' i)) f) :
    φ.Mor Y Y' f :=
  StateTheory.box_mor_of_smul h h' hc hc' m

theorem Box.mor_whole {X : I → Type} [∀ i, AddCommGroup (X i)] {Y : ∀ i, (S i).Flag (X i)} {D : ∀ i, AddSubgroup (X i)}
    (h : φ.Box Y D) :
    φ.Mor Y (fun i => (S i).whole (X i) (-1)) fun _ => .id _ :=
  StateTheory.box_mor_whole h

theorem isLattice_β 
    (R : Type) [CommRing R] [Adic R] :
    φ.IsLattice fun i => (S i).β R :=
  StateTheory.isLattice_β R

end Fibre
end ShtukaTheory
