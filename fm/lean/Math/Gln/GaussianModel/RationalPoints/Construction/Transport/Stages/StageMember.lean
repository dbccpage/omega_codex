import Gln.GaussianModel.RationalPoints.Construction.Transport.ValueSpaceLimits
import Gln.GaussianModel.RationalPoints.Construction.Transport.Chain.Main
import Gln.GaussianModel.RationalPoints.Construction.Transport.Stages.DirectSumPacking
import Gln.GaussianModel.RationalPoints.Construction.Transport.Stages.GeneralFibres
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Stage
import Gln.GaussianModel.RationalPoints.Scalars.Tensor

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open Filter Finset Lin.Sub SlopeInstability Plane Topology
open scoped NNReal
variable {k : Type} [Field k] [Ground k] [Uncountable k] [CharZero k] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {e : c.spectrum.N} {F G : Type} [Finite F] [Finite G]

variable (k e) in
structure PackedEnsembleMember (unit : ℕ+) (sites : Set Site) extends View k e where
  good {σ : Type} [Fintype σ] (P : Peel.Mixture c σ) : (∀ i, P.v i ∈ Set.range ω.probe) → ∀ j, (ω.vars.fibreDeg k P).Good (chain j).1
  subset : ω.vars.sites ⊆ sites
  on (j) : (On sites : Class _).fam _ (chain j).1
  on_C (a) : On sites (ω.R.C a)
  A : Matrix ω.I (Fin 2) ℤ
  A_eq (i j) : (A i j : ℝ) = unit * toView.L i j
  point : ω.I → M k
  fair (w : offsets k (unit * unit)) : IsGeneralFibreChain ω.toSheaf chain sites (place A point w)
  typical (w : offsets k (unit * unit)) : Typical toView (place A point w)
  Φ : Lin.Sub ‹Lin› (offsets k (unit * unit) × ω.ι ⊕ Unit)
  packing : IsPacking Φ
  const : c.C Φ
  off : On sitesᶜ Φ

namespace PackedEnsembleMember
variable {unit : ℕ+} {sites : Set Site} (s : PackedEnsembleMember k e unit sites)

abbrev setting : Setting k e := ⟨s.ω.toSheaf, s.chain, s.finite, s.A, sites, s.on, s.good⟩

abbrev Sub (F : Type) := L.Sub ((F × offsets k (unit * unit)) × s.ω.ι)

def packed (N : s.Sub F) : L.Sub F := pack (packAlong F s.Φ) (N.reindex (.prodAssoc ..))

def step (j : ℕ) : L.Sub Unit := pack s.Φ (.pi fun w : offsets k (unit * unit) => (s.chain j).1.fibre (place s.A s.point w))

def probe : ShiftEquivariantMap (Fin 2 → e.ideal) (Axis c → c.spectrum.N) := s.ω.probe.comp (.ofMatrix e.ideal s.L)

def centre : Forms e (Fin 2) := Plane.pull s.L s.ω.centre

def bulk : ℝ := Nat.card (offsets k (unit * unit)) * Nat.card s.ω.ι

instance : Nonempty s.ω.ι := s.packing.nonempty.map (·.2)

theorem bulk_pos : 0 < s.bulk := by simp [bulk]

theorem rk_base : rk (packBase s.Φ) = s.bulk⁻¹ := by simp only [s.packing.rk_base, bulk, Nat.card_prod, Nat.cast_mul]

theorem apart : Packing.Off s.ω.vars sites s.Φ (packBase s.Φ) := ⟨s.packing.packs, s.const, s.subset, s.off, Class.packBase _ s.off⟩

variable (F) in
theorem apart_along : Packing.Off s.ω.vars sites (packAlong F s.Φ) (packBase s.Φ) :=
  ⟨s.packing.along F, Class.packAlong _ s.const, s.subset, Class.packAlong _ s.off, s.apart.off_base⟩

theorem coef : s.ω.vars.Coef s.Φ := s.apart.coef

variable {s} {N N' : s.Sub F}

theorem class_packed (P : Class L) (h : P s.Φ) (n : P N) : P (s.packed N) := P.pack (P.packAlong h) (P.reindex n)
theorem sh_packed (h : s.ω.vars.SubsheafClass N) : s.ω.vars.SubsheafClass (s.packed N) := class_packed _ (Vars.sh_of_coef s.coef) h
theorem fin_packed {x} (h : s.ω.vars.Fin x N) : s.ω.vars.Fin x (s.packed N) := class_packed _ (Vars.fin_of_coef s.coef) h

@[gcongr] theorem packed_mono (l : N ≤ N') : s.packed N ≤ s.packed N' := pack_mono (comap_mono _ l)

theorem packed_inf : s.packed (N ⊓ N') = s.packed N ⊓ s.packed N' := (s.packing.along F).pack_inf (N.reindex _) (N'.reindex _)

theorem packed_sup (o : On sites N) (o' : On sites N') : s.packed (N ⊔ N') = s.packed N ⊔ s.packed N' := by
  simp only [packed, reindex_eq_map, Lin.Sub.map_sup]
  exact (s.packing.along F).pack_sup (On.indep_compl (Class.map _ o) s.apart.off_base) (On.indep_compl (Class.map _ o') s.apart.off_base)

theorem rk_packed (o : On sites N) : rk (s.packed N) = rk N / s.bulk := by
  rw [packed, (s.packing.along F).rk_pack (On.indep_compl (Class.reindex _ o) s.apart.off_base), rk_reindex, rk_base, div_eq_mul_inv]

theorem excess_packed (o : On sites N) (o' : On sites N') : exc (s.packed N) (s.packed N') = exc N N' / s.bulk := by
  rw [excess_eq_rank_sub_rank_inf₂, ← packed_inf, rk_packed o, rk_packed (Class.inf _ o o'), excess_eq_rank_sub_rank_inf₂, sub_div]

theorem dist_packed (o : On sites N) (o' : On sites N') : dist (s.packed N) (s.packed N') = dist N N' / s.bulk := by
  simp only [dist_eq_excess_add_excess, excess_packed o o', excess_packed o' o, add_div]

theorem deg_packed {x} (h : s.ω.vars.Fin x N) (o : On sites N) : s.ω.vars.deg x (s.packed N) = s.ω.vars.deg x N / s.bulk := by
  rcases isEmpty_or_nonempty F with _ | _
  · have {κ : Type} [IsEmpty κ] (X : L.Sub κ) : s.ω.vars.deg x X = 0 := by
      rw [show X = ⊥ from bot_unique fun _ _ => mem_bot.2 (Subsingleton.elim ..), Vars.deg_bot]
    simp only [this, zero_div]
  · rw [packed, (s.apart_along F).deg (Class.reindex _ h) (Class.reindex _ o), Packing.deg_reindex h, rk_base, inv_mul_eq_div]

theorem packed_blocks (f : Matrix G F k) (o : On sites N) : s.packed (blocks f N) = (s.packed N).scalarMap₂ f := by
  rw [packed, packed, ← s.packing.pack_scalarMap f (On.indep_compl (Class.reindex _ o) s.off)]
  congr 1; ext; simp [reindex_eq_map, blocks]

variable (s)

theorem packed_pi (Y : offsets k (unit * unit) → L.Sub s.ω.ι) : s.packed (.pi fun p : F × _ => Y p.2) = (pack s.Φ (.pi Y)).pow F := by
  rw [packed, ← s.packing.pack_right]; congr 1; ext; simp only [mem_reindex, Lin.Sub.mem_pi, mem_right, Prod.forall]; rfl

theorem packed_step (j) : s.packed (.pi fun p : F × offsets k _ => (s.chain j).1.fibre (place s.A s.point p.2)) = (s.step j).pow F :=
  s.packed_pi fun w => (s.chain j).1.fibre (place s.A s.point w)

theorem subquotient_chain_fibre {i j} (l : i ≤ j) (x) (w : offsets k (unit * unit)) :
    s.ω.vars.IsFiniteDegreeSubquotient (s.probe x) ((s.chain i).1.fibre (place s.A s.point w)) ((s.chain j).1.fibre (place s.A s.point w)) :=
  ⟨(s.fair w).fin .., (s.fair w).fin .., (s.fair w).mono l, (s.fair w).le j⟩

theorem isSubbundlePair_step {i j} (l : i ≤ j) (x) : s.ω.vars.IsFiniteDegreeSubquotient (s.probe x) (s.step i) (s.step j) :=
  let _ := Fintype.ofFinite (offsets k (unit * unit)); s.apart.isSubbundlePair_pack (Packing.subquotient_pi (s.subquotient_chain_fibre l x))

@[simps] def piece (j : ℕ) (h : Forms e (Fin 2)) : Flat.Piece c (Fin 2 → e.ideal) :=
  ⟨s.ω.vars, s.probe, s.step j, s.step (j + 1), (h + s.centre).1, s.isSubbundlePair_step j.le_succ⟩

end PackedEnsembleMember

end GaussianFoundations.Points.Construction.Transport
