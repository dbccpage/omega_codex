import Gln.GaussianModel.RationalPoints.Construction.Peeling.Basic
import Gln.GaussianModel.RationalPoints.Construction.Sheaf.Main

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub Rules Filter Topology Peel
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} {σ : Type*} [Fintype σ]

@[simps] def Peel.Deg.mix {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] (B : α → Prop) (bot : B ⊥) (lat : ∀ {X Y}, B X → B Y → B (X ⊔ Y) ∧ B (X ⊓ Y))
    (closed : IsClosed {X | B X}) (p : σ → ℝ) (pos : ∀ i, 0 < p i) (D : σ → Deg α) : Deg α :=
  have bdd (s : Finset σ) : ∃ K, ∀ X, (B X ∧ ∀ i ∈ s, (D i).C X) → ∑ i ∈ s, p i * (D i).d X ≤ K :=
    ⟨_, fun X x => Finset.sum_le_sum fun i m => mul_le_mul_of_nonneg_left ((D i).bdd.choose_spec X (x.2 i m)) (pos i).le⟩
  { C X := B X ∧ ∀ i, (D i).C X
    d X := ∑ i, p i * (D i).d X
    bot := ⟨bot, fun i => (D i).bot⟩
    d_bot := by simp [Deg.d_bot]
    sup x y := ⟨(lat x.1 y.1).1, fun i => (D i).sup (x.2 i) (y.2 i)⟩
    inf x y := ⟨(lat x.1 y.1).2, fun i => (D i).inf (x.2 i) (y.2 i)⟩
    super x y := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((D i).super (x.2 i) (y.2 i)) (pos i).le
    bdd := by simpa using bdd .univ
    closed := by
      classical
      suffices ∀ (s : Finset σ) t, IsClosed {X | (B X ∧ ∀ i ∈ s, (D i).C X) ∧ t ≤ ∑ i ∈ s, p i * (D i).d X} by simpa using this .univ
      refine Finset.induction (fun t => by simpa using closed.and isClosed_const) fun i s n h t => ?_
      convert isClosed_add (d := fun X => p i * (D i).d X) ((D i).bdd.imp' _ fun _ k X x => mul_le_mul_of_nonneg_left (k X x) (pos i).le) (bdd s)
        (fun t => by simpa only [div_le_iff₀' (pos i)] using (D i).closed (t / p i)) h t using 3
      simp [n]; tauto }

variable (c) in
structure Pole where
  B : L.Sub Unit
  order : ℝ
  alg : c.Alg B
  bdl : Bdl B
  rk_eq : rk B = 2⁻¹
  h0_eq (t : ℝ) : h0 ⊥ B t = 2⁻¹ * max (t - order) 0

def Pole.sheaf (b : Pole c) (A A' : L.Sub ι) : L.Sub ι := A ⊔ A' ⊓ b.B.pow ι

variable (c) in
def Pole.large : Filter (Pole c) := comap Pole.order atTop ⊓ ⨅ S : {S : Set Site // S.Countable}, 𝓟 {b | On S.1ᶜ b.B}

theorem Pole.tendsto_order : Tendsto Pole.order (Pole.large c) atTop := tendsto_inf_left tendsto_comap

theorem Pole.eventually_on {S : Set Site} (h : S.Countable) : ∀ᶠ b in Pole.large c, On Sᶜ b.B :=
  mem_inf_of_right (mem_iInf_of_mem ⟨S, h⟩ (mem_principal_self _))

def Pole.Off (b : Pole c) (V : Vars c) (Y Y' : L.Sub ι) : Prop := ∃ S, V.sites ⊆ S ∧ On S Y ∧ On S Y' ∧ On Sᶜ b.B

theorem Pole.eventually_off (V : Vars c) (Y Y' : L.Sub ι) : ∀ᶠ b in Pole.large c, b.Off V Y Y' :=
  let ⟨_, n, o, o'⟩ := Site.exists_large ((GaussianFoundations.eventually_on Y).and (GaussianFoundations.eventually_on Y'))
  (Pole.eventually_on (V.countable.union n)).mono fun _ h => ⟨_, Set.subset_union_left, On.inr o, On.inr o', h⟩

variable [c.Spectral]

variable (c σ) in
structure Peel.Mixture where
  p : σ → ℝ
  v : σ → Axis c → c.spectrum.N
  pos (i) : 0 < p i

namespace Vars
variable {V : Vars c} {F : Axis c} {w : ℝ} {D : Axis c → Z → ℝ}

def New.q (n : V.New F w) (A : L.Sub ι) (v : Axis c → c.spectrum.N) (φ : c.spectrum.N) : ℝ :=
  F.width * n.vars.deg (Function.update v F φ) (F.Γ A ⊓ (F.T w).pow ι)

open Classical in
variable (V) in
def q (A : L.Sub ι) (w : ℝ) (v : Axis c → c.spectrum.N) (φ : c.spectrum.N) : ℝ :=
  if h : ∃ F, V.New F w ∧ On F.sitesᶜ A then h.choose_spec.1.q A v φ else 0

def Fits.q (f : V.Fits D) (Y : L.Sub ι) (a : ℝ) := f.wide.q (V.ev D Y) (a + V.ν D)

def Fits.quot (f : V.Fits D) (b : Pole c) (Y Y' : L.Sub ι) (a : ℝ) (v : Axis c → c.spectrum.N) (φ : c.spectrum.N) : ℝ :=
  2 * (f.wide.q (b.sheaf (V.ev D Y) (V.ev D Y')) (a + b.order + V.ν D) v φ - f.q Y (a + b.order) v φ)

variable [c.spectrum.Growth] (V)

variable (ι) in
@[simps] def single (v : Axis c → c.spectrum.N) : Deg (L.Sub ι) where
  C Y := V.Fin v Y ∧ Y ≤ V.amb.pow ι
  d := V.deg v
  bot := ⟨Class.bot _, bot_le⟩
  d_bot := deg_bot
  sup x y := ⟨Class.sup _ x.1 y.1, sup_le x.2 y.2⟩
  inf x y := ⟨Class.inf _ x.1 y.1, inf_le_left.trans x.2⟩
  super x y := deg_super x.1 y.1
  bdd := ⟨0, fun _ x => deg_nonpos x.1 x.2⟩
  closed t := by simpa only [and_right_comm] using (V.isClosed_deg v t).and (isClosed_Iic (a := V.amb.pow ι))

variable (ι) in
def mix (P : Mixture c σ) : Deg (L.Sub ι) :=
  .mix (fun Y => V.SubsheafClass Y ∧ Y ≤ V.amb.pow ι) ⟨Class.bot _, bot_le⟩
    (fun x y => ⟨⟨Class.sup _ x.1 y.1, sup_le x.2 y.2⟩, Class.inf _ x.1 y.1, inf_le_left.trans x.2⟩)
    ((V.closed_sh ι).and isClosed_Iic) P.p P.pos fun i => V.single ι (P.v i)

variable {V} in
theorem mix_C {P : Mixture c σ} {Y : L.Sub ι} : (V.mix ι P).C Y ↔ V.SubsheafClass Y ∧ Y ≤ V.amb.pow ι ∧ ∀ i, V.Fin (P.v i) Y := by simp [mix]; aesop

theorem mix_d (P : Mixture c σ) (Y : L.Sub ι) : (V.mix ι P).d Y = ∑ i, P.p i * V.deg (P.v i) Y := rfl

structure Roch (Y Y' : L.Sub ι) (χ : (Axis c → c.spectrum.N) → (Axis c → c.spectrum.N) → ℝ) : Prop where
  le : Y ≤ Y'
  left (v) : (V.single ι v).Bounded Y
  right (v) : (V.single ι v).Bounded Y'
  out {x D} (d : V.Lifts x D) (v) {δ : ℝ} : 0 < δ →
    ∀ᶠ a in atTop, a * (V.deg v Y' - V.deg v Y) + χ x v - δ ≤ d.fits.q Y' a v 0 - d.fits.q Y a v 0

end Vars
end GaussianFoundations.Points.Construction
