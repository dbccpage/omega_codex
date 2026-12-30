import Gln.GaussianModel.RationalPoints.Construction.Transport.Stages.StageMember
import Gln.GaussianModel.RationalPoints.Construction.Transport.Stages.ChainSplitting
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Limit

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open Filter Finset Lin.Sub SlopeInstability Plane Topology
open scoped NNReal
variable {k : Type} [Field k] [Ground k] [Uncountable k] [CharZero k] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {e : c.spectrum.N} {F : Type} [Finite F]

variable (k e) in
structure Scene (D : ℝ) where
  M : ℕ → Type
  [fintype : ∀ n, Fintype (M n)]
  weight : ∀ n, M n → ℝ≥0
  unit : ℕ → ℕ+
  dvd (q) : ∀ᶠ n in hyperfilter ℕ, q ∣ unit n
  (base sites : Set Site)
  subset : base ⊆ sites
  countable : sites.Countable
  seat (n) : M n → PackedEnsembleMember k e (unit n) base
  on (n m) : On sites (seat n m).Φ
  flat : IsFlat (fun n => ∑ m, weight n m • Mixture.dirac (seat n m).toView) D

attribute [instance] Scene.fintype

namespace Scene
variable {D : ℝ} (S : Scene k e D)

abbrev length (n : ℕ) (m : S.M n) : ℕ := (S.seat n m).chain.n

abbrev J (n : ℕ) : Type := Σ m, Fin (S.length n m)

def near (n) (j : S.J n) : Forms e (Fin 2) := S.flat.near.choose (S.seat n j.1).toView j.2

abbrev stages : Flat.Stages c (Fin 2 → e.ideal) ℕ where
  stage n := ⟨S.J n, fun j => (S.seat n j.1).piece j.2 (S.near n j), fun j => S.weight n j.1 * Nat.card (S.seat n j.1).ω.ι, fun _ => by positivity⟩
  sites := S.sites
  countable := S.countable
  subset n j := (S.seat n j.1).subset.trans S.subset
  on_lo n j := Class.pack _ (S.on n j.1) (Class.pi _ fun w => On.mono (((S.seat n j.1).fair w).on _) S.subset)
  on_hi n j := Class.pack _ (S.on n j.1) (Class.pi _ fun w => On.mono (((S.seat n j.1).fair w).on _) S.subset)

theorem total (n) : ∑ j : S.J n, S.weight n j.1 * (S.seat n j.1).chain.rank j.2 = 1 := by
  refine .trans ?_ (S.flat.rank n)
  simp only [Fintype.sum_sigma, ← mul_sum, Mixture.eval_sum, Mixture.eval_smul, Mixture.eval_dirac]
  exact sum_congr rfl fun m _ => congrArg _ ((sum_range _).symm.trans (S.seat n m).chain.sum_rank)

abbrev layout : Layout k L where
  J := S.J
  weight n j := S.weight n j.1
  size n j := (S.seat n j.1).chain.rank j.2
  nonneg _ _ := NNReal.coe_nonneg _
  ι n j := (S.seat n j.1).ω.ι
  fibres n j := (S.seat n j.1).setting.piece (S.seat n j.1).point j.2
  Subsheaves₂ n j := On S.base ⊓ (S.seat n j.1).ω.vars.SubsheafClass
  unit := S.unit
  dvd := S.dvd
  total := by simp only [S.total, tendsto_const_nhds]

abbrev packed (X : S.layout.Family F) : S.stages.Family F := fun n j => (S.seat n j.1).packed (X n j)

abbrev Has (X : S.layout.Family F) : Prop := ∀ n j, (S.layout.fibres n j).Has (S.layout.Subsheaves₂ n j) (·.2) (X n j)

theorem packed_bot (n j) : (S.seat n j.1).packed (S.layout.bot (F := F) n j) = (S.stages n j).bot := (S.seat n j.1).packed_step j.2

theorem on_bot (n j) : On S.base (S.layout.bot (F := F) n j) := Class.pi _ fun p => ((S.seat n j.1).fair p.2).on _

variable {S} {X : S.layout.Family F}

theorem Has.packed (h : S.Has X) : S.stages.Has (S.packed X) :=
  ⟨fun n j => ⟨PackedEnsembleMember.sh_packed (h n j).mem.2, (S.packed_bot n j).ge.trans (PackedEnsembleMember.packed_mono (h n j).bot_le),
    (PackedEnsembleMember.packed_mono (h n j).le_top).trans ((S.seat n j.1).packed_step (j.2 + 1)).le⟩, fun n j => PackedEnsembleMember.class_packed _ (S.on n j.1) (On.mono (h n j).mem.1 S.subset)⟩

theorem Has.rk_eq (h : S.Has X) (n j) : (S.stages n j).rk (S.packed X n j) = exc (X n j) (S.layout.bot n j) / (S.seat n j.1).bulk :=
  (excess_of_ge₂ (h.packed.has n j).bot_le).symm.trans (S.packed_bot (F := F) n j ▸ PackedEnsembleMember.excess_packed (h n j).mem.1 (S.on_bot n j))

variable (S)

theorem sum_div (n) (f : S.J n → ℝ) :
    (S.stages n).sum (fun j => f j / (S.seat n j.1).bulk) = S.layout.sum n fun j => f j / Nat.card (S.layout.Offset n) :=
  sum_congr rfl fun j _ => by
    have : (Nat.card (S.seat n j.1).ω.ι : ℝ) ≠ 0 := mod_cast Nat.card_pos.ne'
    simp only [PackedEnsembleMember.bulk]; field_simp

variable {K : Lin} [Ranked K] [Module k K.M] [Linear k K] (Λ : S.stages.Limit (hyperfilter ℕ) k K)

def limit : S.layout.Limit K where
  To X Y := S.Has X ∧ Λ.To (S.packed X) Y
  exists_lim h := (Λ.exists_lim (Has.packed h)).imp fun _ => .intro h
  sup h h' := ⟨fun n j => ⟨Class.sup _ (h.1 n j).mem (h'.1 n j).mem, le_sup_of_le_left (h.1 n j).bot_le, sup_le (h.1 n j).le_top (h'.1 n j).le_top⟩,
    (h.2.sup h'.2).of_eq fun n j => (PackedEnsembleMember.packed_sup (h.1 n j).mem.1 (h'.1 n j).mem.1).symm⟩
  kmap {_ G _ _ X _} f h := by
    refine ⟨fun n j => ?_, (h.2.limit_scalarMap_sup_bot f).of_eq fun n j => ?_⟩
    · have fair := (S.seat n j.1).fair
      refine ⟨Class.sup _ ⟨Class.kmap _ (h.1 n j).mem.1, Class.kmap _ (h.1 n j).mem.2⟩ ⟨S.on_bot n j, Class.pi _ fun p => ((fair p.2).fin _ 0).1⟩, le_sup_right,
        sup_le (fun _ y => ?_) fun x m => Lin.Sub.mem_pi.2 fun p => (fair p.2).mono (Nat.le_succ _) (Lin.Sub.mem_pi.1 m p)⟩
      obtain ⟨x, m, rfl⟩ := mem_blocks.1 y
      refine Lin.Sub.mem_pi.2 fun p => ?_
      have := @Fintype.ofFinite
      convert sum_mem (t := @univ _ (this _)) fun a _ => smul_mem ((S.layout.fibres n j).hi p.2) (f p.1 a) (Lin.Sub.mem_pi.1 ((h.1 n j).le_top m) (a, p.2)) using 1
      ext; simp [@act_apply _ _ _ _ _ _ _ (this _)]
    · rw [← S.packed_bot (F := G)]
      exact ((PackedEnsembleMember.packed_sup (Class.kmap _ (h.1 n j).mem.1) (S.on_bot n j)).trans (congrArg (· ⊔ _) (PackedEnsembleMember.packed_blocks f (h.1 n j).mem.1))).symm
  tendsto h := h.2.tendsto_rk.congr fun n => (congrArg (S.stages n).sum (funext (Has.rk_eq h.1 n))).trans (S.sum_div n _)

end Scene

structure PackedEnsembleMember.Splits {unit sites} (s : PackedEnsembleMember k e unit sites) : Prop where
  good {σ : Type} [Fintype σ] (P : Peel.Mixture c σ) : (∀ i, P.v i ∈ Set.range s.ω.probe) → ∀ j, (s.ω.vars.fibreDeg k P).Good (s.ω.split j).1
  on (j) : (On sites : Class L).fam _ (s.ω.split j).1
  fair (w : offsets k (unit * unit)) : IsGeneralFibreChain s.ω.toSheaf s.ω.split sites (place s.A s.point w)
  typical (w : offsets k (unit * unit)) : Typical s.toView.split (place s.A s.point w)
  parted (j) (w : offsets k (unit * unit)) : Parted s.ω.toSheaf j sites (place s.A s.point w)

abbrev PackedEnsembleMember.Splits.seat {unit sites} {s : PackedEnsembleMember k e unit sites} (h : s.Splits) : PackedEnsembleMember k e unit sites :=
  { s with chain := s.ω.split, finite := s.ω.finite_split, good := h.good, on := h.on, fair := h.fair, typical := h.typical }

structure Scene.Splits {D} (S : Scene k e D) : Prop where
  seat (n m) : (S.seat n m).Splits
  flat : IsFlat (fun n => ∑ m, S.weight n m • Mixture.dirac (S.seat n m).toView.split) 0

abbrev Scene.Splits.scene {D} {S : Scene k e D} (h : S.Splits) : Scene k e 0 := { S with seat n m := (h.seat n m).seat, flat := h.flat }

end GaussianFoundations.Points.Construction.Transport
