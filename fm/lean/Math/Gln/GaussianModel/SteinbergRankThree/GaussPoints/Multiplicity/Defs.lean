import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Defs
import Gln.GaussianModel.Foundations.Sites.Words

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge Finset

variable {F L : Lin} [Tensor F] [Tensor L] {k : SubField F}

def Slow (k : SubField F) (X : Sys F) : Prop := ∀ q > (1 : ℝ), ∀ σ > 0, ∃ n > 0, (X ^ n).hull k (q ^ n) ≤ σ * q ^ n

structure Whole (V : Hodge.Variety F) : Prop where
  top : V.field = ⊤
  dense : Dense {A | V.Finite (sys ⊤ A)}
  slow {X : Sys F} : X.Over V.const ⊤ → Slow V.const X

structure IsLevel (k : SubField F) (u δ : ℝ) (X : Sys F) : Prop where
  le : (1 - δ) * u ≤ X.hull k u
  ge : X.hull k (u / δ) ≤ (1 + δ) * u

structure Layout (P : Sys F) (T : Set Site) where
  (N A : F.Sub Unit)
  S : Set Site
  g : ℕ → Equiv.Perm Site
  sys_eq : sys N A = P
  countable : S.Countable
  countable' : T.Countable
  on_N : On S N
  on_A : On S A
  copies : Copies S T g

namespace Layout
variable {P : Sys F} {T : Set Site} (l : Layout P T) (m : ℕ)

def source (N : F.Sub Unit) : F.Sub Unit := l.N ⊓ (range m).inf fun i => perm (l.g i) N

def kernel (A : F.Sub Unit) : F.Sub Unit := l.A ⊔ (range m).sup fun i => perm (l.g i) A

def words (B : Fibre k) (N : F.Sub Unit) (I : B.κ.Sub Unit) (j : ℕ) : B.κ.Sub Unit :=
  B.c (l.source m N) ⊓ atLeast (range m) (fun i => perm (l.g i) I) j

end Layout

structure Stage (F : Lin) [Tensor F] where
  m : ℕ
  pad : Sys F × ℝ
  extra : Sys F

def Stage.unit (s : Stage F) : ℝ := s.pad.2 * s.m ^ 2

def late (V : Hodge.Variety F) : Filter (Stage F) :=
  (⨅ Z : {Z // V.Finite Z}, 𝓟 {X | ∃ Y, V.Finite Y ∧ X = Y * Z.1}).bind fun Z => (𝓝[>] (0 : ℝ)).bind fun η => (hyperfilter ℕ : Filter ℕ).bind fun m =>
    (V.pads (η * m)).map (⟨m, ·, Z⟩)

instance (V : Hodge.Variety F) : (late V).NeBot := by
  have bind {α β : Type} {l : Filter α} [l.NeBot] {f : α → Filter β} (h : ∀ᶠ a in l, (f a).NeBot) : (l.bind f).NeBot :=
    forall_mem_nonempty_iff_neBot.1 fun s m => let ⟨_, n, m⟩ := (h.and (mem_bind'.1 m)).exists; n.nonempty_of_mem m
  have : Nonempty {Z // V.Finite Z} := ⟨⟨1, .one⟩⟩
  have : (⨅ Z : {Z // V.Finite Z}, 𝓟 {X | ∃ Y, V.Finite Y ∧ X = Y * Z.1}).NeBot :=
    iInf_neBot_of_directed' (fun Z Z' => ⟨⟨_, Z.2.mul Z'.2⟩, principal_mono.2 fun _ ⟨Y, y, e⟩ => ⟨_, y.mul Z'.2, by rw [e]; ac_rfl⟩,
      principal_mono.2 fun _ ⟨Y, y, e⟩ => ⟨_, y.mul Z.2, by rw [e, mul_assoc]⟩⟩) fun Z => principal_neBot_iff.2 ⟨_, 1, .one, rfl⟩
  exact bind <| .of_forall fun Z => bind <| eventually_mem_nhdsWithin.mono fun η (p : 0 < η) => bind <|
    ((eventually_gt_atTop 0).filter_mono Nat.hyperfilter_le_atTop).mono fun m q => (V.pads_neBot (by positivity)).map _

namespace Fibre

def Arc.potential {B : Fibre k} (w : B.Arc) (θ : ℝ) (N A : F.Sub Unit) (I : B.κ.Sub Unit) : ℝ :=
  1 - excMod θ (w.j I) (w.x (N ⊓ A)) / exc N A

def cost (B : Fibre k) (Λ : ℝ) (N A : F.Sub Unit) (I : B.κ.Sub Unit) : ℝ :=
  (⨅ R : {R : F.Sub Unit // k R ∧ R ≤ N}, exc (B.c N) (I ⊔ B.c R.1) + Λ * exc R.1 A) / exc N A

def colengthAtCost (B : Fibre k) (N A : F.Sub Unit) (L : Finset (B.κ.Sub Unit × ℝ)) (Λ : ℝ) (s : Stage F) : ℝ :=
  (⨅ l : Σ T : {T // On T N ∧ On T A ∧ ∀ p ∈ L, On T p.1}, Layout (s.pad.1 * s.extra) T,
    B.cost (s.unit * Λ) (l.2.source s.m N) (l.2.kernel s.m A) (L.sup fun p => l.2.words s.m B N p.1 ⌈(1 - p.2) * s.m⌉₊)) / s.unit

def colengths {V : Hodge.Variety F} (B : Fibre V.const) (N A : F.Sub Unit) (L : Finset (B.κ.Sub Unit × ℝ)) : ℝ :=
  ⨆ Λ : ℕ, limUnder (Ultrafilter.of (late V) : Filter _) (B.colengthAtCost N A L Λ)

def colength {V : Hodge.Variety F} (B : Fibre V.const) (N A : F.Sub Unit) (I : B.κ.Sub Unit) (ε : ℝ) : ℝ := B.colengths N A {(I, ε)}

end Fibre
end SteinbergRankThree.Gauss
