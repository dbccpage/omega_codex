import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Grading.SequencesInPiece
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Grading.Basic

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Stages
open Lin.Sub Filter Topology FlatSheaf
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι] {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k]
  {W : Stages c U I} {𝒰 : Ultrafilter I} {K : Lin} [Ranked K] [Module k K.M] [Linear k K] {Λ : W.Limit 𝒰 k K} {F : FlatSheaf k U K} {x : U}
  {M : Type} {𝒱 : Ultrafilter M} {G : M → F.Grading} {C : M → W.Chain} {K' : Lin} [Ranked K'] [Module k K'.M] [Linear k K'] {F' : FlatSheaf k U K'}

namespace Grade

variable (G C) in
abbrev join (R : M → ℕ → W.Family ι) : (W.graded C fun m => (G m).n).Family ι := fun i p => R i.1 p.2 i.2 p.1

variable (Λ G C) in
def Represents₂ (R : M → ℕ → W.Family ι) (X : M → ℕ → K.Sub ι) : Prop := ∀ m l, (C m).Inside Λ l (R m l) ((G m).piece l (X m l))

variable {R R' : M → ℕ → W.Family ι} {X X' : M → ℕ → K.Sub ι}

private theorem sum {N} {u : I → ℝ} {f : ℕ → I → ℝ} {a : ℕ → ℝ} (e : ∀ n, u n = (1 : NNReal) * ∑ l ∈ .range N, f l n) (t : ∀ l, Tendsto (f l) 𝒰 (𝓝 (a l))) :
    Tendsto u 𝒰 (𝓝 (∑ l ∈ .range N, a l)) := (tendsto_finsetSum _ fun l _ => t l).congr (by simp [e])

theorem Represents₂.has (i : Represents₂ Λ G C R X) : Has _ (join G C R) := ⟨fun a p => (i _ _).has a.2 p.1, fun a p => (i _ _).lim.has.on a.2 p.1⟩
theorem Represents₂.fin (i : Represents₂ Λ G C R X) (f : ∀ m l, W.Fin (R m l)) : Fin _ (join G C R) := ⟨i.has, fun a p => (f _ _).fin a.2 p.1⟩

theorem Represents₂.tendsto_excess_join_iff (i : Represents₂ Λ G C R X) (i' : Represents₂ Λ G C R' X') {e : ℝ} :
    Tendsto (fun a => Stage.exc _ (join G C R a) (join G C R' a)) (iterated 𝒱 𝒰) (𝓝 e) ↔ Tendsto (fun m => (G m).exc (X m) (X' m)) 𝒱 (𝓝 e) :=
  tendsto_iterated fun m => sum (fun n => (C m).stage_excess_eq_mul_sum _ 1 n (R m · n) (R' m · n)) fun l => (i m l).lim.tendsto_excess₂ (i' m l).lim

variable (Λ) (Λ' : (W.graded C fun m => (G m).n).Limit (iterated 𝒱 𝒰) k K')

def lim (X : M → ℕ → K.Sub ι) : K'.Sub ι := Λ'.lim (induced C _ fun m l => (Λ.exists_to (X m l)).choose)

variable {Λ} (h : ∀ m, (C m).Tends Λ F (G m).step)
include h

theorem exists_in (X : M → ℕ → K.Sub ι) : ∃ R, Represents₂ Λ G C R X := ⟨_, fun m l => (h m).inside (Λ.exists_to (X m l)).choose_spec l⟩

theorem Represents₂.tends (i : Represents₂ Λ G C R X) : Λ'.To (join G C R) (lim Λ Λ' X) := by
  have i' : Represents₂ Λ G C _ X := fun m l => (h m).inside (Λ.exists_to (X m l)).choose_spec l
  have z : Tendsto (fun m => (G m).exc (X m) (X m)) 𝒱 (𝓝 0) := by simp [Grading.exc]
  refine (Λ'.to_lim i'.has).congr i.has ?_
  simpa only [Stage.dist_eq, add_zero] using ((i.tendsto_excess_join_iff i').2 z).add ((i'.tendsto_excess_join_iff i).2 z)

theorem to_induced (t : ∀ m l, Λ.To (R m l) (X m l)) : Λ'.To (induced C _ R) (lim Λ Λ' X) := Represents₂.tends Λ' h fun m l => (h m).inside (t m l) l

theorem Represents₂.tendsto_ht (i : Represents₂ Λ G C R X) (f : ∀ m l, W.Fin (R m l)) (b : ∀ m l, W.Best 𝒰 (R m l) x) (m) :
    Tendsto (fun n => Stage.ht _ x (join G C R (m, n))) 𝒰 (𝓝 ((G m).ht x (X m))) :=
  sum (fun n => (C m).ht_eq _ 1 n x (R m · n)) fun l => (h m).tendsto_sub (i m l) (f m l) (b m l)

theorem Represents₂.best (i : Represents₂ Λ G C R X) (f : ∀ m l, W.Fin (R m l)) (b : ∀ m l, W.Best 𝒰 (R m l) x) (a : Grading.Best G 𝒱 x X) :
    Best _ (iterated 𝒱 𝒰) (join G C R) x := fun ε p => (a.small _ (half_pos p)).imp fun t k => eventually_iterated.2 <| k.mono fun m k =>
  (sum (fun n => (C m).price_stageDegreeExcess_eq_mul_sum (G m).n 1 n x (R m · n) t) fun l => (h m).price_tendsto_h0_add_h1_in_piece (i m l) (f m l) (b m l) t).eventually_le_const <| by
    simpa only [Grading.h0, Grading.h1, Grading.piece_top, Grading.piece_bot, Finset.sum_add_distrib] using k.trans_lt (half_lt_self p)

theorem exists_best (a : ∀ m l, F.Fin x (X m l)) : ∃ R, Represents₂ Λ G C R X ∧ (∀ m l, W.Fin (R m l)) ∧ ∀ m l, W.Best 𝒰 (R m l) x := by
  choose R i f b using fun m l => (h m).exists_best ((G m).fin_piece l (a m l)) (Grading.le_piece ..) (Grading.piece_le ..)
  exact ⟨R, i, f, b⟩

def graded (g : Λ'.Gives F') : Graded G 𝒱 F' where
  lim := lim Λ Λ'
  tendsto_excess₂ X Y := by
    obtain ⟨R, i⟩ := exists_in h X; obtain ⟨R', i'⟩ := exists_in h Y
    exact (i.tendsto_excess_join_iff i').1 ((i.tends Λ' h).tendsto_excess₂ (i'.tends Λ' h))
  lim_inf X Y := by
    obtain ⟨R, i⟩ := exists_in h X; obtain ⟨R', i'⟩ := exists_in h Y
    have t := (i.tends Λ' h).inf (i'.tends Λ' h)
    exact ((to_induced Λ' h fun m l => (i m l).lim.inf (i' m l).lim).of_eq fun a p => (t.has.has a p).induced_eq).unique t
  lim_scalarMap f X := by
    obtain ⟨R, i⟩ := exists_in h X
    refine ((to_induced Λ' h fun m l => (i m l).lim.limit_scalarMap_sup_bot f).of_eq fun a p => ?_).unique ((i.tends Λ' h).limit_scalarMap_sup_bot f)
    have key {α : Type} [Lattice α] {a b c d : α} (h : a ≤ d) (k : b ≤ c) (l : c ≤ d) : (a ⊔ b) ⊓ d ⊔ c = a ⊔ c := by order
    exact key (scalarMap_le_iff_le_scalarComap.2 (((i _ _).le a.2 p.1).trans (pow_le_scalarComap f _))) (((C a.1).fin _).pow.has a.2 p.1).bot_le ((C a.1).pow_le _ a.2 p.1)
  lim_scalarComap f X := by
    obtain ⟨R, i⟩ := exists_in h X
    have t := (i.tends Λ' h).limit_scalarComap_inf_top f
    have key {α : Type} [Lattice α] {a b c d : α} (h : d ≤ b) (k : c ≤ a ⊓ d) : a ⊓ b ⊓ d ⊔ c = a ⊓ d := by order
    refine ((to_induced Λ' h fun m l => (i m l).lim.limit_scalarComap_inf_top f).of_eq fun a p => ?_).unique t
    exact key (((C a.1).fin _).pow.has a.2 p.1).le_top (t.has.has a p).bot_le
  ht_le {_ _ _ _ B} a l := by
    obtain ⟨R, i, f, b⟩ := exists_best h a
    have k {B'} (p : B < B') :=
      g.ht_le (i.tends Λ' h) (i.fin f) (eventually_iterated.2 (l.mono fun m l => (i.tendsto_ht h f b m).eventually_le_const (l.trans_lt p)))
    exact ⟨(k (lt_add_one B)).1, le_of_forall_gt_imp_ge_of_dense fun _ p => (k p).2⟩
  tendsto_h0 {_ _ _ Y x} a a' le t := by
    obtain ⟨R, i, f, b⟩ := exists_best h a.fin
    choose R' ge i' f' b' using fun m l =>
      (h m).exists_ge (i m l) (f m l) (b m l) ((G m).fin_piece l (a'.fin m l)) ((G m).piece_mono l (le m l)) (Grading.piece_le ..)
    have i' : Represents₂ Λ G C R' Y := i'
    refine (tendsto_iterated fun m => ?_).1
      (g.tendsto_h0 (i.tends Λ' h) (i'.tends Λ' h) (i.fin f) (i'.fin f') (i.best h f b a) (i'.best h f' b' a') (fun a p => ge _ _ a.2 p.1) t)
    exact sum (fun n => (C m).h0_eq _ 1 n x (R m · n) (R' m · n) t) fun l =>
      (h m).gives.tendsto_h0 (i m l).lim (i' m l).lim (f m l) (f' m l) (b m l) (b' m l) (ge m l) t
  tendsto_ht {_ _ _ x} a := by
    obtain ⟨R, i, f, b⟩ := exists_best h a.fin
    exact (tendsto_iterated (f := fun a => Stage.ht _ x (join G C R a)) (i.tendsto_ht h f b)).1 (g.tendsto_ht (i.tends Λ' h) (i.fin f) (i.best h f b a))

end Grade

theorem exists_graded (h : ∀ m, (C m).Tends Λ F (G m).step) {Λ' : (W.graded C fun m => (G m).n).Limit (iterated 𝒱 𝒰) k K'} (g : Λ'.Gives F') :
    ∃ γ : Graded G 𝒱 F', ∀ {ι : Type} [Finite ι] {R : M → ℕ → W.Family ι} {X}, (∀ m l, Λ.To (R m l) (X m l)) → Λ'.To (induced C _ R) (γ.lim X) :=
  ⟨Grade.graded Λ' h g, Grade.to_induced Λ' h⟩

end GaussianFoundations.Points.Construction.Flat.Stages
