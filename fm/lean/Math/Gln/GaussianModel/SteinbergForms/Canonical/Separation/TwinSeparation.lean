import Gln.GaussianModel.SteinbergForms.Canonical.Separation.PiecewiseFunctions
import Gln.GaussianModel.SteinbergForms.Canonical.Twins.SectionsInLattice

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling

variable {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Finite ι]

def FunctionFieldWithConstants.closure (𝓐 : FunctionFieldWithConstants K P) (w : Weight P) : FunctionFieldWithConstants K P where
  Mem A := (∃ S : Set Site, S.Countable ∧ ∀ y, On S (A y)) ∧ ∀ ε > 0, ∃ B, 𝓐.Mem B ∧ (w fun y => dist (B y) (A y)) ≤ ε
  const X := ⟨𝓐.exists_on (𝓐.const X), fun _ p => ⟨_, 𝓐.const X, by simp [p.le]⟩⟩
  inf := fun ⟨⟨_, s, o⟩, a⟩ ⟨⟨_, t, u⟩, b⟩ => ⟨⟨_, s.union t, fun y => Class.inf _ (On.inl (o y)) (On.inr (u y))⟩, fun ε p => by
    obtain ⟨⟨A, a, x⟩, B, b, y⟩ := And.intro (a _ (half_pos p)) (b _ (half_pos p))
    refine ⟨_, 𝓐.inf a b, le_trans ?_ ((add_le_add x y).trans_eq (add_halves ε))⟩
    rw [← Weight.map_add]; exact w.mono fun _ => dist_inf_inf ..⟩
  map f h := ⟨h.1.imp fun _ k => ⟨k.1, fun y => Class.map _ (k.2 y)⟩, fun ε p => have ⟨_, b, l⟩ := h.2 ε p; ⟨_, 𝓐.map f b, l.trans' (w.mono fun _ => dist_map_le ..)⟩⟩
  comap f h := ⟨h.1.imp fun _ k => ⟨k.1, fun y => Class.comap _ (k.2 y)⟩, fun ε p => have ⟨_, b, l⟩ := h.2 ε p; ⟨_, 𝓐.comap f b, l.trans' (w.mono fun _ => dist_comap_le ..)⟩⟩
  perm g := fun ⟨⟨_, s, o⟩, h⟩ => ⟨⟨_, s.image g, fun y => On.image (o y) g⟩, fun ε p => have ⟨_, b, l⟩ := h ε p; ⟨_, 𝓐.perm g b, by simpa⟩⟩
  exists_on h := h.1

theorem FunctionFieldWithConstants.Mem.closure {𝓐 : FunctionFieldWithConstants K P} {A : P → K.Sub ι} (h : 𝓐.Mem A) (w) : (𝓐.closure w).Mem A := ⟨𝓐.exists_on h, fun _ p => ⟨A, h, by simp [p.le]⟩⟩

section
variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {X : Target Y} {A : Y.Pt → K.Sub ι}

variable (X) in
def Target.funs : FunctionFieldWithConstants K Y.Pt := .closure (.span {A | ∃ N ψ, X.V.Fits N ψ ∧ (fun y => N.K (X.pt y) ψ) = A}
  (fun g _ ⟨N, ψ, f, e⟩ => ⟨N.move g, ψ, ⟨X.move_mem f.mem g, f.small, f.wide⟩, e ▸ rfl⟩) fun _ ⟨N, _, _, e⟩ => ⟨_, N.countable, fun _ => e ▸ N.on_K ..⟩) Y.gauss.mean

theorem FunctionFieldWithConstants.Mem.isFun (h : X.funs.Mem A) : X.IsFun A := fun θ p ε q => by
  obtain ⟨_, ⟨κ, _, B, R, rfl⟩, l⟩ := h.2 ε q
  choose N ψ f e using fun k => (B k).2
  simp only [← e] at l
  exact ⟨κ, ‹_›, N, ψ, R, f, l.trans' (Y.gauss.mean.mono (fun _ => distMod_le_dist _ _ p) (.of_le (fun _ => distMod_nonneg _ _ p.le) fun _ => distMod_le_dist _ _ p))⟩

theorem FunctionFieldWithConstants.Mem.tells {𝓐 : FunctionFieldWithConstants K Y.Pt} (h : (𝓐.piecewise Y.gauss.mean).Mem A) (k : ∀ {ι : Type} [Finite ι] {A : Y.Pt → K.Sub ι}, 𝓐.Mem A → X.IsFun A) : X.Tells A :=
  fun _ p _ q => have ⟨κ, f, G, m, l⟩ := h.exists_comap (one_pos.trans_le p) q; ⟨κ, f, G, k m, l⟩

end

variable {n : ℕ} [NeZero n]

def Common.restrict {ι : Type} {C : ι → Chart n} (Q : Common C) (𝓐 : ∀ p, FunctionFieldWithConstants (C p).K (C p).Pt) : Common C :=
  { Q with
    Mem B := Q.Mem B ∧ ∀ p, (𝓐 p).Mem (B p)
    const_mem X h := ⟨Q.const_mem X h, fun p => (𝓐 p).const _⟩
    inf a b := ⟨Q.inf a.1 b.1, fun p => (𝓐 p).inf (a.2 p) (b.2 p)⟩
    map f a := ⟨Q.map f a.1, fun p => (𝓐 p).map f (a.2 p)⟩
    comap f a := ⟨Q.comap f a.1, fun p => (𝓐 p).comap f (a.2 p)⟩
    perm g a := ⟨Q.perm g a.1, fun p => (𝓐 p).perm g (a.2 p)⟩
    exists_on a := Q.exists_on a.1
    flip a := Q.flip a.1
    sample a := Q.sample a.1 }

end SteinbergForms.Canonical
