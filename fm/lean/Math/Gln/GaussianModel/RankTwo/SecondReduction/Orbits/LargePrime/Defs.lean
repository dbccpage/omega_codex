import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.PrimeSequence
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Defs
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Frame
import Gln.GaussianModel.RankTwo.Planes.Basic
import Gln.GaussianModel.RankTwo.Points.FarLegs
import Gln.GaussianModel.RankTwo.SecondReduction.Tiles

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Polynomial Topology RankTwoForms.Integers.Orbits
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L}

theorem primes_div_le (p : RayPrime) : W.primes.div p ≤ (classDeg : ℝ) • W.splitting.div p.rat :=
  smul_le_smul_of_nonneg_left ((smul_le_smul_iff_of_pos_left (by simpa using log_prime_pos p)).1 (power_le (W := W) (p := p) zero_le_one)) (Nat.cast_nonneg _)

instance (p : RayPrime) : Fact (W.infty ⊓ W.primes.div p = 0) := fact_infty (W.primes.div_nonneg p) (primes_div_le p)

variable [Sheaves L] [Places L] (F : Far W)

def q (i : F.I) : ℕ+ := ⟨(F.p i).1, (F.p i).2.pos⟩

theorem coe_q (i) : (F.q i : ℕ) = F.p i := rfl

theorem prime_q (i) : (F.q i : ℕ).Prime := (F.p i).2

theorem tendsto_q : Tendsto (fun i => ((F.q i : ℕ) : ℝ)) F.𝒰 atTop := tendsto_natCast_atTop_atTop.comp F.tendsto

theorem tendsto_primes : Tendsto F.p F.𝒰 cofinite := fun _ h =>
  have ⟨n, h⟩ := RayPrime.eventually_iff.1 h; (F.tendsto.eventually_ge_atTop n).mono fun _ => h _

def integralSequences : Subring (F.I → Qbar) where
  carrier := {a | ∀ᶠ i in F.𝒰, Powers (W.Integral (W.primes.div (F.p i))) (a i)}
  one_mem' := .of_forall fun _ => .one
  zero_mem' := .of_forall fun _ => .zero
  mul_mem' h k := (h.and k).mono fun _ h => h.1.mul h.2
  add_mem' h k := (h.and k).mono fun _ h => h.1.add h.2
  neg_mem' h := h.mono fun _ h => h.neg

def origin : Qbar →+ F.I → Qbar := letI := datum.emb.toAlgebra
  ((Module.Basis.ofVectorSpace Fld Qbar).constr Fld fun e i => Classical.epsilon fun z => z ^ (F.q i : ℕ) - z = e.1).toAddMonoidHom

theorem origin_mul (k : Fld) (α i) : F.origin (datum.emb k * α) i = datum.emb k * F.origin α i := letI := datum.emb.toAlgebra
  congrFun (((Module.Basis.ofVectorSpace Fld Qbar).constr Fld fun e i => Classical.epsilon fun z => z ^ (F.q i : ℕ) - z = e.1).map_smul k α) i

def Apart (a b : F.I → Qbar) : Prop := ∀ᶠ i in F.𝒰, ∀ j k : FldInt, Distinct (W.Integral (W.primes.div (F.p i))) (a i + intEmb j) (b i + intEmb k)

def dir (g : G) (z : F.I → Qbar) : F.Pt := fun i => (g * fricke, -z i)

abbrev arc (θ : Adele) (S : Set Angle) (i : F.I) : Finset FldInt := (F.p i).arc θ S

def equation (a : F.I → Qbar) (J : F.I → Finset FldInt) (i : F.I) : Qbar[X] := ∏ j ∈ J i, (X - C (a i + intEmb j))

def Density (J : F.I → Finset FldInt) (t : ℝ) : Prop := Tendsto (fun i => ((J i).card / (F.q i : ℕ) : ℝ)) F.𝒰 (𝓝 t)

structure Cell where
  origin : F.I → Qbar
  set : F.I → Finset FldInt
  angle : Adele
  (length order : ℝ)

variable {F} in
structure Cell.Fine (x : F.Cell) (ε δ : ℝ) : Prop where
  int : x.origin ∈ F.integralSequences
  density : F.Density x.set x.length
  order : x.order ∈ Set.Icc 0 ε
  near : ∀ᶠ i in F.𝒰, ∀ j ∈ x.set i, ‖j * (F.p i).inv - x.angle‖ ≤ δ

variable [Countable F.I]

abbrev scale : Scale := along τ F.𝒰 F.q

abbrev Integral : (F.scale → Qbar) → Prop := Along F.𝒰 F.q fun i => W.Integral (W.primes.div (F.p i))

abbrev low : Width F.scale :=
  widthAlong F.𝒰 F.q (fun _ => .N τ) (Scale.Poly.N.mono (.of_forall fun i => Nat.le_mul_of_pos_left _ (F.q i.1).2))

abbrev high : Width F.scale := widthAlong F.𝒰 F.q (fun i => (Width.N τ).times (F.q i)) .N

instance : F.low.Linear := ⟨1, .of_forall fun i => (Nat.le_mul_of_pos_left _ (F.q i.1).2).trans (one_mul _).ge⟩
instance : F.high.Linear := ⟨1, .of_forall fun _ => (one_mul _).ge⟩

def modulus (a : F.I → Qbar) (J : F.I → Finset FldInt) (ε : ℝ) (i : F.scale) : Qbar[X] := F.equation a J i.1 ^ F.low.len ε i

structure Polys where
  frame : Frame W (.N τ)
  frames (i) : Frame W ((Width.N τ).times (F.q i))
  low : Ordinary F.low F.Integral F.K
  high : Ordinary F.high F.Integral F.K
  sites_frame : frame.sites = low.sites
  sites_frames (i) : (frames i).sites = low.sites
  sites_high : high.sites = low.sites
  low_act {a} : Entries F.Integral a → (low.act a).graph = F.limit.lim fun i => (frame.act fun n => a (i, n)).graph
  high_act {a} : Entries F.Integral a → (high.act a).graph = F.limit.lim fun i => ((frames i).act fun n => a (i, n)).graph
  oper_eq {κ κ' : Type} [Finite κ] [Finite κ'] {T S} : IsOper F.Integral T → IsOper F.Integral S →
    (∀ i j, ∀ r < (F.q i.1 : ℕ), S i (X ^ (r + F.q i.1 * j)) = X ^ r * expand _ (F.q i.1) (T i (X ^ j))) →
      low.oper κ κ' T = high.oper κ κ' S ∧ low.res.oper κ κ' T = high.res.oper κ κ' S
  kills {θ : ℝ} : 0 < θ → (low.res.Kills fun i => ((F.q i.1 : ℕ) : Qbar) ^ F.low.len θ i) ∧ high.res.Kills fun i => ((F.q i.1 : ℕ) : Qbar) ^ F.low.len θ i

variable {F} (P : F.Polys) (A : F.Pt → F.K.Sub Unit)

def Polys.cell (κ : Type) [Finite κ] (g : G) (x : F.Cell) : F.K.Sub κ :=
  P.high.cond κ (F.modulus x.origin x.set x.order) (A (F.dir (g * slide x.angle) x.origin))

def Polys.RankLe (g : G) (v M r ε : ℝ) : Prop := ∀ᶠ δ in 𝓝[>] 0, ∀ (κ : Type) [Finite κ] {α : Type} (s : Finset α) (x : α → F.Cell),
  (∀ a ∈ s, (x a).Fine ε δ) → ∑ a ∈ s, (x a).order * (x a).length ≤ M → exc (P.high.polys κ v) (s.inf fun a => P.cell A κ g (x a)) ≤ r

structure _root_.RankTwoForms.Integers.Orbits.Bounds where
  b : ℝ
  order : ℝ → ℝ → ℝ
  moves : ℝ → Set G
  b_nonneg : 0 ≤ b
  order_pos (M) {η} : 0 < η → 0 < order M η
  moves_mem {η} : 0 < η → moves η ∈ 𝓝 1

variable (F) in
abbrev fixed (g : G) (k : ℕ) : F.Pt := F.dir g fun i => k * intEmb (F.p i).gen

def rank (g : G) : ℝ := 1 - limUnder atTop fun k => rk (A (F.fixed g k))

structure Polys.System (B : Bounds) : Prop where
  «on» : ∃ S : Set Site, S.Countable ∧ Disjoint P.low.sites S ∧ ∀ z, On S (A z)
  tendsto_rk (g) (θ : Adele) : Tendsto (fun k => rk (A (F.fixed (g * slide θ) k))) cofinite (𝓝 (1 - rank A g))
  tendsto_orbits (g) {𝔸 : Type} {a : 𝔸 → F.I → Qbar} : (∀ x, a x ∈ F.integralSequences) → (Pairwise fun x y => F.Apart (a x) (a y)) →
    Tendsto (fun x => rk (A (F.dir g (a x)))) cofinite (𝓝 (1 - rank A g))
  near {η v} (g z) : 0 < η → v ∈ B.moves η → dist (A (F.dir (v * g) z)) (A (F.dir g z)) ≤ η
  slides (g z) {j : F.I → FldInt} {θ : Adele} : Tendsto (fun i => j i * (F.p i).inv) F.𝒰 (𝓝 θ) → A (F.dir g fun i => z i + intEmb (j i)) = A (F.dir (g * slide θ) z)
  rankLe (g) {M η v} : 0 < η → v ∈ Set.Icc 0 M → P.RankLe A g v M (rank A g * v + B.b + η) (B.order M η)

end RankTwoForms.Points.Far
