import Gln.GaussianModel.RationalPoints.Construction.Transport.Chain.Defs
import Gln.GaussianModel.RationalPoints.Construction.Transport.Chain.ChernFormTwist
import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.Family.EnsembleMembers
import Gln.GaussianModel.RationalPoints.Construction.Family.Quotient.Main
import Gln.GaussianModel.RationalPoints.Construction.Family.Main
import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.Family.LineBundleEulerCharacteristic

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open Filter Finset Matrix SlopeInstability Plane
variable {k : Type} [Field k] [Ground k] [Uncountable k] [CharZero k] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {e : c.spectrum.N}

@[simps deg] def adding (S : GaussianMixingBounds.Sheaf k e) (sites : Set Site) (x : S.I → e.ideal) (u : ℝ) : Adding L where
  Fin := On sites ⊓ ⨅ v, S.vars.Fin (S.probe v)
  deg N := S.vars.deg (S.probe x) N - u * rk N
  deg_pi h := by rw [Vars.deg_pi fun r => Class.iInf_apply.1 (h r).2 x, rk_pi, sum_sub_distrib, mul_sum]
  deg_reindex f _ h := by have h := Class.iInf_apply.1 h.2 x; simp [Vars.deg, h.2.1, ht_reindex f h.2.2]

variable (k e) in
structure Setting where
  S : GaussianMixingBounds.Sheaf k e
  chain : Chain S.V.Fin
  finite : S.V.FiniteMeanSquareSlope chain
  A : Matrix S.I (Fin 2) ℤ
  sites : Set Site
  on (j) : (On sites : Class L).fam _ (chain j).1
  good {σ : Type} [Fintype σ] (P : Peel.Mixture c σ) : (∀ i, P.v i ∈ Set.range S.probe) → ∀ j, (S.vars.fibreDeg k P).Good (chain j).1

namespace Setting
variable (X : Setting k e) (t : Fin 2 → ℤ) {θ ε w s : ℝ}

def chern (j : ℕ) : Forms e X.S.I := X.S.V.chern X.chain j + X.S.centre

def slope (j : ℕ) (t : Fin 2 → ℤ) : ℝ := (X.chern j).2.1 (X.A *ᵥ t)

theorem slope_mem (j) : X.slope j ∈ intForms (Fin 2 → ℤ) := fun t v => by simpa only [slope, mulVec_add, mulVec_sub] using (X.chern j).2.2 (X.A *ᵥ t) (X.A *ᵥ v)

def dir : Dir e X.S.I := .inr (X.A *ᵥ t)
def size : ℝ := rk (⊤ : X.S.Sub)
def instability (x : Dir e X.S.I) : ℝ := X.S.V.instability X.chain ((dirs e X.S.I).ev x)
def disc (x v : Dir e X.S.I) : ℝ := X.S.V.disc X.chain X.S.χ x v

def loss (θ : ℝ) : ℝ := (1 + θ) * X.size + X.instability (X.dir t) / θ

abbrev fibres (p : X.S.I → M k) (i j : ℕ) (twist : LineBundle (Torus k)) : Fibres k L X.S.ι := .of X.A p (X.chain i).1 (X.chain j).1 twist

abbrev piece (p : X.S.I → M k) (j : ℕ) : Fibres k L X.S.ι := X.fibres p j (j + 1) (centringLineBundle k (X.slope j))

abbrev step (j : ℕ) := (X.chain j).1

theorem step_mono : Monotone X.step := fun _ _ l => X.chain.monotone l
theorem step_zero : X.step 0 = X.S.lo := (congrArg (·.1) X.chain.isChain.bot).trans X.S.sheaf.val_bot
theorem step_last : X.step X.chain.n = X.S.hi := congrArg (·.1) X.chain.isChain.top
theorem allFin (j) : X.S.vars.AllFin X.S.probe (X.step j) := X.chain.isChain.mem j

theorem rk_sub (a b : X.S.Sub) : rk a - rk b = rk a.1 - rk b.1 := by linarith [X.S.sheaf.rk_eq a, X.S.sheaf.rk_eq b]
theorem rank_eq (j) : X.chain.rank j = rk (X.step (j + 1)) - rk (X.step j) := X.rk_sub ..
theorem size_eq : X.size = rk (X.step X.chain.n) - rk (X.step 0) := by simp only [size, ← X.chain.sum_rank, rank_eq, sum_range_sub fun j => rk (X.step j)]
theorem size_nonneg : 0 ≤ X.size := rk_nonneg _

variable (x : Dir e X.S.I)

theorem along_sub {a b : X.S.Sub} (h : X.S.V.Fin a) (h' : X.S.V.Fin b) : X.S.V.along ((dirs e _).ev x) a - X.S.V.along ((dirs e _).ev x) b =
    X.S.vars.dirDeg X.S.probe x a.1 - X.S.vars.dirDeg X.S.probe x b.1 - (dirs e _).ev x X.S.centre * (rk a.1 - rk b.1) := by
  have eq (a : X.S.Sub) : X.S.V.along ((dirs e _).ev x) a = (dirs e _).ev x (X.S.sheaf.data.deg a) - (dirs e _).ev x X.S.centre * rk a :=
    congrFun (X.S.sheaf.data.untwist_along X.S.centre _) a
  rw [eq, eq, FamSheaf.ev_deg h, FamSheaf.ev_deg h', ← rk_sub]; ring

theorem mean (j) : X.S.vars.dirDeg X.S.probe x (X.step (j + 1)) - X.S.vars.dirDeg X.S.probe x (X.step j) =
    (dirs e _).ev x (X.chern j) * (rk (X.step (j + 1)) - rk (X.step j)) := by
  have := (X.S.V.mul_chern X.chain ((dirs e _).ev x) j).trans (X.along_sub x (X.allFin _) (X.allFin _))
  rw [rank_eq] at this; rw [chern, map_add]; linarith

def spread (j : ℕ) : ℝ := (pieceMeanSquareSlope X.S.V.Fin (tilt (X.S.V.along ((dirs e _).ev x)) ((dirs e _).ev x (X.S.V.chern X.chain j))) (X.chain j) (X.chain (j + 1))).toReal

theorem spread_nonneg (j) : 0 ≤ X.spread x j := ENNReal.toReal_nonneg

theorem sum_spread : ∑ j ∈ range X.chain.n, X.spread x j = X.instability x :=
  let ⟨f, e⟩ := DegreeData.instability_eq (X.finite x); (e.trans (ENNReal.toReal_sum (ENNReal.sum_ne_top.1 f))).symm

theorem instability_nonneg : 0 ≤ X.instability x := X.sum_spread x ▸ sum_nonneg fun j _ => X.spread_nonneg x j

theorem isSpread {C : _ → Prop} {d} (h : ∀ Y, C Y → X.S.vars.AllFin X.S.probe Y ∧ d Y = X.S.vars.dirDeg X.S.probe x Y) (m : ∀ j, C (X.step j)) {j}
    (l : j < X.chain.n) : Spread C d (X.step j) (X.step (j + 1)) ((dirs e _).ev x (X.chern j)) (X.spread x j) := by
  refine ⟨by rw [(h _ (m _)).2, (h _ (m _)).2, mean], X.spread_nonneg .., ?_⟩
  rw [spread, ENNReal.ofReal_toReal (ENNReal.sum_ne_top.1 (DegreeData.instability_eq (X.finite x)).1 j (mem_range.2 l))]
  unfold pieceMeanSquareSlope
  gcongr with u u <;> refine iSup₂_le fun Y y => ?_ <;>
  · obtain ⟨a, rfl⟩ : ∃ a : X.S.Sub, a.1 = Y := ⟨⟨Y, (X.S.sheaf.lo_le (X.chain j)).trans' inf_le_left |>.trans y.2.1, y.2.2.trans (X.chain _).le⟩, rfl⟩
    refine le_iSup₂_of_le a ⟨(h _ y.1).1, y.2⟩ (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have a₀ := X.along_sub x (a := a) (h _ y.1).1 (X.allFin j)
    have a₁ := X.along_sub x (a := a) (h _ y.1).1 (X.allFin (j + 1))
    have r (a : X.S.Sub) : rk a = rk a.1 - rk X.S.lo := X.S.sheaf.rk_eq a
    simp only [tilt, (h _ y.1).2, (h _ (m _)).2, chern, map_add, r]; linarith

theorem disc_eq (v) : X.disc x v = ∑ j ∈ range X.chain.n, X.chain.rank j * (dirs e _).ch x v (X.chern j) - X.S.chi x v := by
  refine (X.S.sheaf.data.untwist_disc X.S.centre X.chain X.S.chi x v).trans (congrArg (· - _) ?_)
  exact Eq.trans (by simp only [sub_add_cancel]) (X.S.sheaf.data.untwist_mean X.S.centre X.chain fun g => (dirs e _).ch x v (g + X.S.centre)).symm

structure Full (B : FibreDeg k L) : Prop where
  good (j) : B.Good (X.step j)
  fin {ι : Type} [Finite ι] {Y : (Fam (X.S.I → M k) L).Sub ι} : B.All Y → X.S.vars.AllFin X.S.probe Y

theorem exists_full (x) : ∃ B, X.Full B ∧ B.C ≤ X.S.vars.Fin (X.S.probe x) := by
  let b := Module.finBasis ℝ (X.S.I → e.ideal)
  refine ⟨_, ⟨X.good ⟨fun _ => 1, fun i : Option _ => X.S.probe (i.elim x b), fun _ => one_pos⟩ fun _ => ⟨_, rfl⟩, fun {ι _ _} h => ⟨fun v => ?_, h.fin⟩⟩,
    fun _ _ _ h => Class.iInf_apply.1 h.2 none⟩
  filter_upwards [h.fam, Fam.le_iff.1 (h.le.trans (Lax.map_pow ..).ge), Fam.fibre_const _ (X.S.vars.amb.pow ι)] with p h l eq
  replace l := l.trans_eq eq
  exact ⟨(Vars.quadratic X.S.probe h.1 l (s := Set.range b) (top_unique (b.span_eq.ge.trans (Submodule.span_le.2 Probe.subset_span)))
    (Set.forall_mem_range.2 fun i => Class.iInf_apply.1 h.2 (some i)) v).1, l⟩

variable {X} in
theorem Full.piece {B} (h : X.Full B) (t) {j} (l : j < X.chain.n) : B.Piece (X.A *ᵥ t) (X.step j) (X.step (j + 1)) (X.slope j t) (X.spread (X.dir t) j) :=
  ⟨h.good _, h.good _, X.step_mono j.le_succ, X.isSpread (X.dir t) (fun _ a => ⟨h.fin a, rfl⟩) (fun j => (h.good j).all) l⟩

theorem fast {j} (l : j ≤ X.chain.n) : Fam.Fast (X.A *ᵥ t) (X.step j) := by
  induction j with
  | zero =>
    rw [step_zero, ← X.S.lo_eq, show X.S.R.lo = X.S.R.step ∅ by simp [RegularFamily.step_eq]]
    exact tendsto_const_nhds.congr' ((X.S.R.count_step ∅ (X.A *ᵥ t)).mono fun a h => by simp only [h]; ring)
  | succ j ih => exact let ⟨_, h, _⟩ := X.exists_full 0; (h.piece t l).fast (ih (by omega))

theorem sum_mean : ∑ j ∈ range X.chain.n, X.chain.rank j * (dirs e _).ev x (X.chern j) =
    X.S.vars.dirDeg X.S.probe x X.S.hi - X.S.vars.dirDeg X.S.probe x X.S.lo := by
  simp only [← step_zero, ← step_last, ← sum_range_sub fun j => X.S.vars.dirDeg X.S.probe x (X.step j), mean, rank_eq, mul_comm]

theorem roch (pos : 0 < ε) : ∀ᶠ a : ℕ in atTop, a * ∑ j ∈ range X.chain.n, X.chain.rank j * (dirs e _).ev x (X.chern j) + X.S.chi (X.dir t) x - ε ≤
    ∑ j ∈ range X.chain.n, (X.S.vars.dirDeg X.S.probe x (Fam.sec (X.A *ᵥ t) (X.step (j + 1)) a) - X.S.vars.dirDeg X.S.probe x (Fam.sec (X.A *ᵥ t) (X.step j) a)) := by
  simp only [sum_mean, fun a => sum_range_sub fun j => X.S.vars.dirDeg X.S.probe x (Fam.sec (X.A *ᵥ t) (X.step j) a), step_zero, step_last, ← X.S.lo_eq, ← X.S.hi_eq]
  rcases x with x | v <;> simp only [Vars.dirDeg, Sum.elim_inl, Sum.elim_inr]
  · filter_upwards [X.S.R.famDeg_sec (t := X.A *ᵥ t) (x := X.S.probe x)] with a h
    rw [h]; exact (sub_le_self _ pos.le).trans_eq (by simp [GaussianMixingBounds.Sheaf.chi, GaussianMixingBounds.Sheaf.error, GaussianMixingBounds.Sheaf.form, dir])
  · filter_upwards [(X.S.R.tendsto_sec (t := X.A *ᵥ t) (v := v)).eventually_const_le (u := X.S.chi (X.dir t) (.inr v) - ε) ((sub_lt_self _ pos).trans_eq
      (by simp [GaussianMixingBounds.Sheaf.chi, GaussianMixingBounds.Sheaf.error, GaussianMixingBounds.Sheaf.form, dir, Directions.ch, IntForm.ch, polar_apply, sq]))] with a h
    linarith

end Setting
end GaussianFoundations.Points.Construction.Transport
