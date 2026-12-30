import Gln.GaussianModel.RankTwo.Multipliers.Balls.Defs
import Gln.GaussianModel.RankTwo.Multipliers.Jets.FatPointTerm
import Gln.GaussianModel.RankTwo.Multipliers.Jets.LineBundles

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {K L : Ground}

abbrev Ground.scaled (K : Ground) (u : ℕ → ℕ) := K.S.V.family.scale u

def Centre.freeze (z : Centre K L) (X : SubsystemClass (Fun K.k)) : SubsystemClass (Fun L.k) :=
  subsystemClassMk (Fun.const _ (z.value X.part)) (Fun.map z.emb X.source) (Fun.map z.emb X.kernel)

namespace Origin
variable (O : Origin K) (B : Ball)

abbrev power (s : Multiset Member) (u : ℕ → ℕ) (n : ℕ) : Sys (Fun K.k) := O.prod s ^ u n

def moving (m : ℕ) : SubsystemClass (Fun K.k) :=
  letI E := O.prod B.members
  (subsystemClassMk (E.source ⊓ E.kernel) E.source E.kernel).hamming m ⌈B.radius * m⌉₊

@[irreducible] def centreImageRankLeak (m : ℕ) (R N A : (Fun K.k).Sub Unit) : ℝ := exc N A * (O.spot K.centre B m).share (K.centre.freeze (subsystemClassMk R N A))

end Origin

structure MovingFatPoint₂ (O : Origin K) (B : Ball) (u : ℕ → ℕ) where
  small : O.Small B
  top : Tendsto u (hyperfilter ℕ) atTop
  frame : (K.scaled u).Frame
  probe : ℕ → Probe K
  eq (n) : sys (probe n).part (probe n).kernel = frame.sys n * O.prod B.members ^ u n
  generates {L : Ground} (z : Centre K L) : O.error z B u (fun n => z.subsystemClassMap (subsystemClassMk (probe n).part (probe n).source (probe n).kernel)) = 1
  vanishes {L : Ground} (z : Centre K L) : O.error z B u (fun n => z.freeze (subsystemClassMk (probe n).ideal (probe n).source (probe n).kernel)) = 0

namespace MovingFatPoint₂
variable {O : Origin K} {B : Ball} {u : ℕ → ℕ} (T : MovingFatPoint₂ O B u) (X : ℕ → Sys (Fun K.k))

def mass (n : ℕ) : ℝ := O.weight B * T.frame.κ n * exc (T.probe n).part (T.probe n).kernel

abbrev vol : ℝ := (K.scaled u).vol ((K.scaled u).cls (T.frame.sys * (O.power B.members u * X)))

def jets (n : ℕ) : Sys (Fun K.k) := (T.probe n).jets (X n)

structure Serves : Prop where
  rational : (K.scaled u).Rational X
  hull : Tendsto (fun n => (sys (T.probe n).source (T.probe n).kernel * X n).hull K.S.V.const (T.probe n).price / (T.probe n).price) (hyperfilter ℕ) (𝓝 0)
  rank : Tendsto (fun n => (T.jets X n).rank / (T.mass n * (X n).rank)) (hyperfilter ℕ) (𝓝 1)

structure Line : Prop extends T.Serves X where
  counts (m : ℕ) : T.frame.Counts (O.power B.members u ^ m * X)
  sections : Tendsto (fun n => (sys (T.probe n).part (T.probe n).kernel * X n).hull K.S.V.const (T.probe n).price / T.frame.κ n) (hyperfilter ℕ) (𝓝 (T.vol X))

end MovingFatPoint₂
end RankTwoForms
