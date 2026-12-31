import Gln.GaussianModel.FormsAsCovers.RankModules.Main
import Gln.GaussianModel.Foundations.Laurent.Series.Ultrapower
import Gln.GaussianModel.AllRanks.Variety.Systems
import Gln.GaussianModel.QuaternionForms.Length.Defs

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels Lin.Sub Filter Topology
open GaussianFoundations.TestsBoundedBy (even odd spare)
open FormsAsCovers.Tuples.Stable (box)

local notation "late" => hyperfilter ℕ

structure Values where
  L : Lin
  [tensor : Tensor L]
  [complete : Complete L]
  [products : Products L]

attribute [instance] Values.tensor Values.complete Values.products

section
variable {S K R : Type} [Ring S] [OpField K] [OpField R] (v : S →+* K) (r : S →+* R)

structure Takes (x : K) (y : R) : Prop where
  near (p q) : ‖y * r q - r p‖ ≤ ‖x * v q - v p‖
  full : ∃ (n : ℕ) (p q : Fin n → S) (t : Fin n → R), (∀ j, x * v (q j) = v (p j)) ∧ ∑ j, r (q j) * t j = 1

def Follows (y : R) : Prop := ∃ s : Set S, s.Countable ∧ ∀ e, (∀ a ∈ s, e ∣ r a * e) → e ∣ y * e

end

structure Ground where
  (E G : Type)
  [field : OpField E]
  [group : Group G]
  [topology : TopologicalSpace G]
  [topGroup : IsTopologicalGroup G]
  [compact : CompactSpace G]
  [t2 : T2Space G]
  act : G → E →ₒ E
  act_one (x) : act 1 x = x
  act_mul (g h x) : act (g * h) x = act g (act h x)
  continuous (x) : Continuous (act · x)
  (consts ring : Subring E)
  le : consts ≤ ring
  matrix : ∃ (K : Type) (_ : OpField K) (j : K →ₒ E), ∀ x, j x ∈ consts
  smul_mem (g : Laurent.Sym) {x} : x ∈ ring → g • x ∈ ring
  act_mem (g) {x} : x ∈ ring → act g x ∈ ring
  act_const (g) {x} : x ∈ consts → act g x = x
  depth : ℕ → E → ℝ
  depth_mem (m x) : depth m x ∈ Set.Icc 0 ‖x‖
  depth_act (m g) {x} : x ∈ ring → depth m (act g x) = depth m x
  (rows shared : Set Site)
  countable : (rows ∪ shared).Countable
  disjoint : Disjoint rows shared

attribute [instance] Ground.field Ground.group Ground.topology Ground.topGroup Ground.compact Ground.t2

namespace Ground
variable (B : Ground) {I : Type} (𝒰 : Ultrafilter I)

abbrev sites : Set Site := B.rows ∪ B.shared

variable (I) in
def seqs : Subring (I → B.E) := ⨅ i, B.ring.comap (Pi.evalRingHom _ i)

@[simp] theorem mem_seqs {a} : a ∈ B.seqs I ↔ ∀ i, a i ∈ B.ring := by simp [seqs, Subring.mem_iInf]

def pull {J : Type} (π : I → J) : B.seqs J →+* B.seqs I :=
  (RingHom.pi fun i => Pi.evalRingHom _ (π i)).restrict _ _ fun _ h => (B.mem_seqs).2 fun _ => (B.mem_seqs).1 h _

def conj (γ : I → B.G) : B.seqs I →+* B.seqs I :=
  (RingHom.pi fun i => (B.act (γ i)).toRingHom.comp (Pi.evalRingHom _ i)).restrict _ _ fun _ h => (B.mem_seqs).2 fun _ => B.act_mem _ ((B.mem_seqs).1 h _)

@[simp] theorem coe_pull {J : Type} (π : I → J) (a) : (B.pull π a).1 = fun i => a.1 (π i) := rfl
@[simp] theorem coe_conj (γ : I → B.G) (a) : (B.conj γ a).1 = fun i => B.act (γ i) (a.1 i) := rfl

def rank (m : ℕ) (a : I → B.E) : ℝ := limUnder 𝒰 fun i => B.depth m (a i)

def term (i : I) : B.seqs I →+* B.ring := (Pi.evalRingHom _ i).restrict _ _ fun _ h => (B.mem_seqs).1 h i

section
variable {L α ι : Type} [OpField L] [Fintype α] [Fintype ι]

def Spans (m N : ℕ) (ω : ℝ) (a : Matrix α ι B.ring) : Prop := ∀ ⦃K β : Type⦄ [OpField K] [Fintype β] (r : B.ring →+* K) (A : Matrix β ι B.consts), (∀ x, ‖r x‖ = B.depth m x) →
  (∀ i j, Lies B.rowsᶜ (A i j).1) → QuaternionForms.Mx.rk (A.map Subtype.val) ≤ N * ω → ∃ x : Matrix ι ι B.consts, A * x = 0 ∧ ω ≤ QuaternionForms.Mx.rk ((a * x.map (Subring.inclusion B.le)).map r)

structure IsDiffuse (m : ℕ) (ρ : B.seqs I →+* L) : Prop where
  smul (g : Laurent.Sym) {a b} : b.1 = g • a.1 → ρ b = spare g • ρ a
  const {a} : (∀ i, a.1 i ∈ B.consts) → Lies (.range even) (ρ a)
  rank (a) : ‖ρ a‖ = B.rank 𝒰 m a
  spans {α ι : Type} [Fintype α] [Fintype ι] (a : Matrix α ι (B.seqs I)) {N ω} : 0 < N → (∀ᶠ i in 𝒰, B.Spans m N ω (a.map (B.term i))) →
    ∃ ξ : L, (∀ g : Laurent.Sym, (∀ s ∈ B.rows, g s = s) → spare g • ξ = ξ) ∧ N * ‖ξ‖ ≤ 1 ∧ ω ≤ QuaternionForms.Mx.rk (a.map (ρ · * ξ))

def IsCovered (k m : ℕ) (ρ : B.seqs I →+* L) : Prop := ∃ (ν : Type) (_ : Fintype ν) (u v : ν → L) (ρ' : B.seqs I →+* L), Fintype.card ν ≤ k ∧ B.IsDiffuse 𝒰 m ρ' ∧
  (∀ (g : Laurent.Sym) l, spare g • u l = u l ∧ spare g • v l = v l) ∧ ∀ a, ρ a = ∑ l, u l * ρ' a * v l

variable {B 𝒰} {J : Type} {𝒮 : Ultrafilter J} {k m : ℕ} {ρ : B.seqs I →+* L}

theorem IsDiffuse.along {π : I → J} (e : 𝒰.map π = 𝒮) (h : B.IsDiffuse 𝒰 m ρ) : B.IsDiffuse 𝒮 m (ρ.comp (B.pull π)) :=
  e ▸ ⟨fun g _ _ e => h.smul g (funext fun i => congrFun e (π i)), fun k => h.const fun _ => k _, fun _ => h.rank _, fun a _ _ p k => h.spans (a.map (B.pull π)) p k⟩

theorem IsDiffuse.twist (γ : I → B.G) (h : B.IsDiffuse 𝒰 m ρ) : B.IsDiffuse 𝒰 m (ρ.comp (B.conj γ)) where
  smul g _ _ e := h.smul g (funext fun i => (congrArg (B.act (γ i)) (congrFun e i)).trans ((B.act _).map_smul' ..))
  const k := h.const fun i => (congrArg (· ∈ B.consts) (B.act_const (γ i) (k i))).mpr (k i)
  rank a := (h.rank _).trans (by simp only [Ground.rank, coe_conj, B.depth_act _ _ ((B.mem_seqs).1 a.2 _)])
  spans a _ _ p k := h.spans (a.map (B.conj γ)) p <| k.mono fun i k _ _ _ _ r A e l s =>
    (k (r.comp ((B.act (γ i)).toRingHom.restrict _ _ fun _ => B.act_mem _)) A (fun x => (e _).trans (B.depth_act _ _ x.2)) l s).imp fun x => .imp_right fun b =>
      b.trans_eq <| congrArg _ <| Matrix.ext fun _ _ => congrArg r <| Subtype.ext <| by simp [Matrix.mul_apply, B.act_const _ (x _ _).2]; rfl

theorem IsCovered.comp (h : B.IsCovered 𝒰 k m ρ) {f : B.seqs J →+* B.seqs I} (p : ∀ ρ : _ →+* L, B.IsDiffuse 𝒰 m ρ → B.IsDiffuse 𝒮 m (ρ.comp f)) : B.IsCovered 𝒮 k m (ρ.comp f) :=
  let ⟨_, _, u, v, _, l, d, o, e⟩ := h; ⟨_, _, u, v, _, l, p _ d, o, fun _ => e _⟩

end

structure Cell where
  Λ : ℕ → Values
  ρ (m) : B.seqs I →+* Op (Λ m).L
  smul (m) (g : Laurent.Sym) {a b} : b.1 = g • a.1 → ρ m b = spare g • ρ m a
  const (m) {a} : (∀ i, a.1 i ∈ B.consts) → Lies (.range even) (ρ m a)
  below : ∃ r : ℝ, ∀ m a, ‖ρ m a‖ ≤ r * B.rank 𝒰 m a ∧ 1 - ‖ρ m a‖ ≤ r * (1 - B.rank 𝒰 m a)
  covered : ∃ k, ∀ m, B.IsCovered 𝒰 k m (ρ m)

variable [Countable I]

def generic : B.seqs I →+* UltraPower B.E 𝒰 := (UltraPower.mk 𝒰).comp (Subring.subtype _)

@[simp] theorem generic_apply (a) : B.generic 𝒰 a = UltraPower.mk 𝒰 a.1 := rfl

variable {𝒰} in
def IsLocal (x : UltraPower B.E 𝒰) : Prop := ∀ (c : B.Cell 𝒰) m, ∃ y, Takes (B.generic 𝒰) (c.ρ m) x y ∧ Follows (c.ρ m) y

variable {B 𝒰} in
def Cell.loc (c : B.Cell 𝒰) (m : ℕ) (x : UltraPower B.E 𝒰) : Op (c.Λ m).L := Classical.epsilon (Takes (B.generic 𝒰) (c.ρ m) x)

structure Tame extends Values where
  ι : Op L →ₒ UltraPower B.E 𝒰
  deep {a x} : a ∈ B.seqs I → ι x = UltraPower.mk 𝒰 a → Tendsto (B.rank 𝒰 · a) late (𝓝 ‖x‖)
  ratio (x : Op L) {ε : ℝ} : 0 < ε → ∃ p p' q : Op L, (∀ y ∈ [p, p', q], ∃ a ∈ B.seqs I, ι y = UltraPower.mk 𝒰 a) ∧ 1 - ε ≤ ‖q‖ ∧ ‖x * q - p‖ ≤ ε ∧ ‖q * x - p'‖ ≤ ε

def Splits : Prop := ∀ x : B.E, ∀ ε > 0, (∃ e ∈ B.ring, ‖x * e‖ ≤ ε ∧ ‖1 - e‖ ≤ ‖x‖ + ε) ∧ ∃ e ∈ B.ring, ‖e * x‖ ≤ ε ∧ ‖1 - e‖ ≤ ‖x‖ + ε

end Ground

variable {B : Ground} {I J : Type} {𝒰 : Ultrafilter I} {𝒮 : Ultrafilter J}

namespace Ground.Cell
variable (c : B.Cell 𝒰) {ι : Type}

abbrev Sub (ι : Type := Unit) := ∀ m, (c.Λ m).L.Sub ι

def Within (r : ℝ) : Prop := (∃ k : ℕ, k ≤ r ∧ ∀ m, B.IsCovered 𝒰 k m (c.ρ m)) ∧ ∀ m a, ‖c.ρ m a‖ ≤ r * B.rank 𝒰 m a ∧ 1 - ‖c.ρ m a‖ ≤ r * (1 - B.rank 𝒰 m a)

@[simps] def along (π : I → J) (h : 𝒰.map π = 𝒮) : B.Cell 𝒮 where
  Λ := c.Λ
  ρ m := (c.ρ m).comp (B.pull π)
  smul m g _ _ e := c.smul m g (funext fun i => congrFun e (π i))
  const m _ k := c.const m fun _ => k _
  below := c.below.imp fun _ k m _ => h ▸ k m (B.pull π _)
  covered := c.covered.imp fun _ k m => (k m).comp fun _ => .along h

@[simps] def twist (γ : I → B.G) : B.Cell 𝒰 where
  Λ := c.Λ
  ρ m := (c.ρ m).comp (B.conj γ)
  smul m g _ _ e := c.smul m g (funext fun i => (congrArg (B.act (γ i)) (congrFun e i)).trans ((B.act _).map_smul' ..))
  const m _ k := c.const m fun i => (congrArg (· ∈ B.consts) (B.act_const (γ i) (k i))).mpr (k i)
  below := c.below.imp fun _ k m a => by
    rw [show B.rank 𝒰 m a = B.rank 𝒰 m fun i => B.act (γ i) (a.1 i) by simp only [rank, B.depth_act _ _ ((B.mem_seqs).1 a.2 _)]]; exact k m (B.conj γ a)
  covered := c.covered.imp fun _ k m => (k m).comp fun _ => .twist γ

structure IsSub (T : Set Site) (X : c.Sub ι) [Finite ι] : Prop where
  lies (m) : On (.range odd ∪ even '' T) (X m)
  keeps (m) {a : B.seqs I} : Lies Tᶜ a.1 → ∀ v ∈ X m, (fun i => c.ρ m a (v i)) ∈ X m

variable {c}

abbrev limit [Finite ι] (X : c.Sub ι) := Maass.ulim late X

variable (c) in
structure IsPiece (T : Set Site) (Z Z' : c.Sub) (c' : B.Cell 𝒰) : Prop where
  countable : T.Countable
  left : c.IsSub T Z
  right : c.IsSub T Z'
  le : Z ≤ Z'
  hom : ∀ᶠ m in late, ∃ f : Op (c.Λ m).L →+ Op (c'.Λ m).L, (∀ a : B.seqs I, Lies Tᶜ a.1 → f (c.ρ m a) = c'.ρ m a) ∧ ∀ x, Keeps x (Z m) → Keeps x (Z' m) →
    exc (img x (Z' m)) (Z m) = exc (Z' m) (Z m) * ‖f x‖ ∧ ∀ y, Keeps y (Z m) → Keeps y (Z' m) → f (x * y) = f x * f y

theorem IsPiece.rank {T Z Z' c'} (p : c.IsPiece T Z Z' c') : ∀ᶠ m in late, ∀ a : B.seqs I, Lies Tᶜ a.1 → exc (img (c.ρ m a) (Z' m)) (Z m) = exc (Z' m) (Z m) * ‖c'.ρ m a‖ :=
  p.hom.mono fun m ⟨_, e, h⟩ a l => e a l ▸ (h _ (keeps_iff.2 fun _ => p.2.keeps m l _) (keeps_iff.2 fun _ => p.3.keeps m l _)).1

variable (c)

def slow (m : ℕ) (x : B.ring) : ℝ := ‖c.ρ m ⟨fun _ => x, (B.mem_seqs).2 fun _ => x.2⟩‖

def IsPower : Prop := ∃ (K : Type) (_ : Countable K) (𝒱 : Ultrafilter K) (π : K → I) (c₀ : B.Cell 𝒱), 𝒱.map π = 𝒰 ∧ ∀ m, ∃ f : UltraPower (Op (c₀.Λ m).L) 𝒱 →ₒ Op (c.Λ m).L,
  ∀ a, c.ρ m a = f (UltraPower.mk 𝒱 fun k => c₀.ρ m (B.pull (fun _ => π k) a))

def space [Countable I] (x : UltraPower B.E 𝒰) : c.Sub := fun m => Classical.epsilon (IsLUB {X | ∃ a : B.seqs I, x * UltraPower.mk 𝒰 a.1 = 0 ∧ (c.ρ m a).range = X})

def HasCopies (P : c.Sub) : Prop := ∀ (g : Laurent.Sym) (R : Set Site) (x : ℕ → B.E) (h : ℕ → Laurent.Sym), R.Countable → (∀ s ∈ R, g s = s) →
  ∃ θ : (B.seqs I)ˣ, Lies Rᶜ θ.1.1 ∧ (∃ u ∈ B.consts, θ.1.1 = (fun _ => u) ∧ ∀ n, u * x n = g • x n * u) ∧
    ∀ n m, img (c.ρ m θ) (perm (spare (h n)) (P m)) = perm (spare (g * h n)) (P m)

end Ground.Cell

open Ground.Cell (limit)
variable [Countable J] (A : B.Tame 𝒮)

def Ground.Cell.lim (c : B.Cell 𝒮) (a : Op A.L) := ultralimitOperator (c.loc · (A.ι a))

structure Tuple where
  ops : Set (Op A.L)
  isLocal {a} : a ∈ ops → B.IsLocal (A.ι a)
  copy {g : Laurent.Sym} {a} : (∀ s ∈ B.rows, g s = s) → a ∈ ops → g • a ∈ ops
  group : Subgroup B.G
  fixed {a} : a ∈ ops → ∃ b, A.ι a = UltraPower.mk 𝒮 b ∧ ∀ i, ∀ g ∈ group, B.act g (b i) = b i
  d : Op A.L
  d_mem : d ∈ ops
  d_lies : Lies B.sites d
  d_sq : d * d = 0

namespace Tuple
variable {A} (V : Tuple A)

def IsTrue (c : B.Cell 𝒮) (X : c.Sub) : Prop := ∃ T : Set Site, T.Countable ∧ Disjoint B.sites T ∧ c.IsSub (B.rows ∪ T) X ∧
  ∀ a ∈ V.ops, Lies Tᶜ a → ∀ m, Keeps (c.loc m (A.ι a)) (X m)

structure IsKernel (T : Set Site) (x : Op A.L) : Prop where
  countable : T.Countable
  disjoint : Disjoint B.sites T
  lies : Lies (B.rows ∪ T) x
  keeps : ∀ a ∈ V.ops, Lies Tᶜ a → Keeps a x.ker

def cellKoszulLength (c : B.Cell 𝒮) (X Y : c.Sub) : ℝ := irregularity (c.lim A V.d) (limit X) (limit Y)

def err (Y : A.L.Sub Unit) : ℝ := irregularity V.d ⊥ Y ⊔ irregularity V.d ⊥ ⊤

structure Test (C : ℝ) where
  t (c : B.Cell 𝒮) : c.Sub → c.Sub → ℝ
  bound {c X Y} : V.IsTrue c X → V.IsTrue c Y → X ≤ Y → |t c X Y| ≤ rk (limit Y) - rk (limit X)
  near {c X Y X' Y'} : V.IsTrue c X → V.IsTrue c Y → V.IsTrue c X' → V.IsTrue c Y' → X ≤ Y → X' ≤ Y' →
    t c X Y ≤ t c X' Y' + (dist (limit X) (limit X') + dist (limit Y) (limit Y'))
  add {c X Y Z} : V.IsTrue c X → V.IsTrue c Y → V.IsTrue c Z → X ≤ Y → Y ≤ Z → t c X Y + t c Y Z ≤ t c X Z
  upper (c : B.Cell 𝒮) : ∃ u : _ → _ → ℝ, ∀ ⦃X Y⦄, V.IsTrue c X → V.IsTrue c Y → X ≤ Y → u (limit X) (limit Y) - t c X Y ∈ Set.Icc 0 (C * V.cellKoszulLength c X Y) ∧
    (∀ Z, V.IsTrue c Z → Y ≤ Z → u (limit X) (limit Z) ≤ u (limit X) (limit Y) + u (limit Y) (limit Z)) ∧
    ∀ X' Y', V.IsTrue c X' → V.IsTrue c Y' → X' ≤ Y' → u (limit X) (limit Y) ≤ u (limit X') (limit Y') + (dist (limit X) (limit X') + dist (limit Y) (limit Y'))
  iso {c X Y} : V.IsTrue c X → V.IsTrue c Y → |t c (X ⊓ Y) X - t c Y (X ⊔ Y)| ≤ C * V.cellKoszulLength c Y (X ⊔ Y)
  piece {c c' : B.Cell 𝒮} {T U Z Z' x} : c.IsPiece U Z Z' c' → V.IsKernel T x → Disjoint (B.sites ∪ T) U →
    |t c (c.space (A.ι x) ⊓ Z) (c.space (A.ι x) ⊓ Z') - (rk (limit Z') - rk (limit Z)) * t c' ⊥ (c'.space (A.ι x))| ≤
      C * V.err x.ker * (rk (limit Z') - rk (limit Z))
  spectator (c) {T x y z} : V.IsKernel T x → Lies (B.sites ∪ T)ᶜ z → Op.ker y = x.ker ⊓ Op.ker z →
    |t c ⊥ (c.space (A.ι y)) - (1 - ‖z‖) * t c ⊥ (c.space (A.ι x))| ≤ C * V.err x.ker * (1 - ‖z‖)
  twist {I : Type} [Countable I] {𝒰 : Ultrafilter I} (c : B.Cell 𝒰) {π : I → J} (h : 𝒰.map π = 𝒮) (γ : I → B.G) {X : c.Sub} :
    (∀ m, ∀ a ∈ V.ops, ((c.twist γ).along π h).loc m (A.ι a) = (c.along π h).loc m (A.ι a)) →
    V.IsTrue (c.along π h) X → V.IsTrue ((c.twist γ).along π h) X → |t ((c.twist γ).along π h) ⊥ X - t (c.along π h) ⊥ X| ≤ C * V.cellKoszulLength (c.along π h) ⊥ X

end Tuple

structure Matches {N : Lin} [Ranked N] {ι κ : Type} [Fintype κ] (a : ι → κ ⊕ κ → Op N) (η : ℝ) (X Y : κ ⊕ κ → N.Sub Unit) (R : N.Sub (κ ⊕ κ)) : Prop where
  low : box X ≤ R
  high : R ≤ box Y
  total : exc (box (Y ∘ .inl)) (R.map .fst) ≤ η
  onto : exc (box (Y ∘ .inr)) (R.map .snd) ≤ η
  injective : exc (R.comap .inl) (box (X ∘ .inl)) ≤ η
  single : exc (R.comap .inr) (box (X ∘ .inr)) ≤ η
  commutes (i) : ∃ R', exc R R' ≤ η ∧ ∀ v ∈ R', (fun l => a i l (v l)) ∈ R

def Decide {N ι : Type} (V : N → Tuple A) (t : N → ∀ c : B.Cell 𝒮, c.Sub → c.Sub → ℝ) (a : N → ι → Op A.L) (η α : ℝ) (k : ℕ) (s : Finset N) (r : ℝ)
    (small : Bool := true) : Prop :=
  ∀ {I κ : Type} [Countable I] [Fintype κ] (n : κ ⊕ κ → N) {𝒰 : Ultrafilter I} (c : B.Cell 𝒰) (π : κ ⊕ κ → I → J) (h : ∀ l, 𝒰.map (π l) = 𝒮) (X Y Z Z' : κ ⊕ κ → c.Sub)
    (R : c.Sub (κ ⊕ κ)) (T U : Set Site) (m : ℝ), letI c' l := c.along (π l) (h l)
    Fintype.card κ ≤ k → (∀ l, n l ∈ s) → c.Within r ∧ 1 ≤ r * m ∧ cond small (m ≤ η) True → (∀ l, (V (n l)).IsTrue (c' l) (X l) ∧ (V (n l)).IsTrue (c' l) (Y l) ∧ X l ≤ Y l) →
    T.Countable → Disjoint B.sites T → (∀ l, c.IsSub T (Z l) ∧ c.IsSub T (Z' l) ∧ limit (Y l) ≤ limit (Z' l) ∧ limit (Y l) ⊓ limit (Z l) ≤ limit (X l) ∧ exc (limit (Z' l)) (limit (Z l)) ≤ m) →
    0 < m → ∑ l, (rk (limit (Y l)) - rk (limit (X l))) ≤ 2 * m → ∑ l, (V (n l)).cellKoszulLength (c' l) (X l) (Y l) ≤ 2 * η * m →
    U.Countable → c.IsSub U R → Matches (fun i l => (c' l).lim A (a (n l) i)) (η * m) (limit <| X ·) (limit <| Y ·) (limit R) →
    ∑ l, t (n (.inr l)) (c' (.inr l)) (X (.inr l)) (Y (.inr l)) ≤ ∑ l, t (n (.inl l)) (c' (.inl l)) (X (.inl l)) (Y (.inl l)) + α * m

def AreDeterminedTests {N : Type} {C : ℝ} {V : N → Tuple A} (t : ∀ n, (V n).Test C) (ι : Type) (η α : ℝ) : Prop :=
  ∀ (k : ℕ) (s : Finset N) (r : ℝ), ∃ a : N → ι → Op A.L, (∀ l i, a l i ∈ (V l).ops ∧ Lies B.sites (a l i)) ∧ Decide A V (t · |>.t) a η α k s r false

end FormsAsCovers.Summit.Prime
