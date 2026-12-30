import Gln.GaussianModel.SteinbergForms.Descent.DeFinetti.Operators
import Gln.GaussianModel.SteinbergForms.Descent.WildLangton
import Gln.GaussianModel.SteinbergForms.Descent.Complexes.Basic

noncomputable section

namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset
open GaussianFoundations.Laurent (Op)

variable {Ω Ω' : Lin} {J J' : Type} [Preorder J] [Preorder J'] {q : ℕ}

variable (Ω J) in
structure Dg where
  ι : Type
  [fintype : Fintype ι]
  (top bot : J → Ω.Sub ι)
  top_mono : Monotone top
  bot_mono : Monotone bot
  bot_le (j) : bot j ≤ top j

attribute [instance] Dg.fintype

abbrev Diagram.dg (D : Diagram Ω J) : Dg Ω J := { D with ι := Unit }

abbrev Cx.dg (X : Cx Ω J) : Dg Ω J := letI := Fintype.ofFinite X.ι; ⟨X.ι, X.cycles 0, X.bounds 0, X.cycles_mono 0, X.bounds_mono 0, X.bounds_le 0⟩

variable (Ω J) in
structure Rep where
  f : J → J → Op Ω
  zero {w' w} : ¬w ≤ w' → f w' w = 0
  mul {u v w} : u ≤ v → v ≤ w → f w v * f v u = f w u
  orth {v v'} (w u) : v ≠ v' → f w v * f v' u = 0

def Rep.LiesOn [Sited Ω] (ρ : Rep Ω J) (U : J → Set Site) : Prop := ∀ w' w, On (U w') (ρ.f w' w).graph

def Dg.LiesOn [Sited Ω] (D : Dg Ω J) (U : J → Set Site) : Prop := ∀ j, On (U j) (D.top j) ∧ On (U j) (D.bot j)

structure Dg.Contains [Sited Ω] (D : Dg Ω J) (ρ : Rep Ω J) (U : J → Set Site) where
  (σ π : J → D.ι → Op Ω)
  on_σ (w i) : On (U w) (σ w i).graph
  on_π (w i) : On (U w) (π w i).graph
  σ_mem (w x) : (σ w · x) ∈ D.top w
  σ_mul (w i) : σ w i * ρ.f w w = σ w i
  π_σ (w) : ∑ i, π w i * σ w i = ρ.f w w
  π_bot {w x} : x ∈ D.bot w → ∑ i, π w i (x i) = 0
  natural {w w'} (x) : w ≤ w' → (fun i => σ w' i (ρ.f w' w x) - σ w i x) ∈ D.bot w'

inductive Depth (R : Set (Op Ω)) : ℕ → ∀ {α : Type} [Finite α], Ω.Sub α → Prop
  | graph {a : Op Ω} : a ∈ R → Depth R 1 a.graph
  | top {α : Type} [Finite α] : Depth R (Nat.card α) (⊤ : Ω.Sub α)
  | inf {α : Type} [Finite α] {m n : ℕ} {X Y : Ω.Sub α} : Depth R m X → Depth R n Y → Depth R (m + n + Nat.card α) (X ⊓ Y)
  | map {α β : Type} [Finite α] [Finite β] {m : ℕ} {X : Ω.Sub α} (f : Mat α β) : Depth R m X → Depth R m (X.map f)
  | comap {α β : Type} [Finite α] [Finite β] {m : ℕ} {X : Ω.Sub β} (f : Mat α β) : Depth R m X → Depth R (m + Nat.card α + Nat.card β) (X.comap f)

variable [Fintype J] [DecidableEq J]

def adm [Sited Ω] (U : J →o Set Site) : Subring (Matrix J J (Op Ω)) where
  carrier := {C | ∀ w' w, (¬w ≤ w' → C w' w = 0) ∧ On (U w)ᶜ (C w' w).graph}
  one_mem' w' w := by rw [Matrix.one_apply]; split <;> simp [*]
  zero_mem' := by simp
  add_mem' a b w' w := ⟨fun n => by simp [(a w' w).1 n, (b w' w).1 n], Twigs.op_add (a w' w).2 (b w' w).2⟩
  neg_mem' a w' w := ⟨fun n => by simp [(a w' w).1 n], Twigs.op_neg (a w' w).2⟩
  mul_mem' a b w' w := by
    refine ⟨fun n => sum_eq_zero fun v _ => ?_, Twigs.op_sum fun v => ?_⟩ <;> by_cases l : w ≤ v
    exacts [by simp [(a w' v).1 fun k => n (l.trans k)], by simp [(b v w).1 l],
      Twigs.op_mul (On.mono (a w' v).2 (Set.compl_subset_compl.2 (U.mono l))) (b v w).2, by simp [(b v w).1 l]]

def value {R : Type} [Ring R] (f : J → J → R) (C : Matrix J J R) : R := ∑ w', ∑ w, f w' w * C w' w

def Rep.total [Ranked Ω] (ρ : Rep Ω J) : ℝ := ∑ w, ‖ρ.f w w‖

def arrows {R : Type} [Ring R] (f : Fin q → J → J → R) (w' w : Fin q → J) : R := (List.ofFn fun i => f i (w' i) (w i)).prod

def onFactor {R : Type} [Ring R] (i : Fin q) (C : Matrix J J R) : Matrix (Fin q → J) (Fin q → J) R :=
  .of fun w' w => if ∀ l ≠ i, w' l = w l then C (w' i) (w i) else 0

structure Ignores [Sited Ω] (i : Fin q) (A : Set Site) (C : Matrix (Fin q → J) (Fin q → J) (Op Ω)) : Prop where
  zero {w' w} : w' i ≠ w i → C w' w = 0
  update {w' w} (v) : w' i = w i → C (Function.update w' i v) (Function.update w i v) = C w' w
  off (w' w) : On Aᶜ (C w' w).graph

namespace Dg

variable (D : Dg Ω J)

def hom : Matrix J J (Op Ω) →+* Ω.Map (J × D.ι) (J × D.ι) where
  toFun C := (Twigs.mat C).left _
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [Twigs.mat_mul, -Twigs.mat_apply]
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [sum_add_distrib]

@[simp] theorem hom_apply (C x) : D.hom C x = fun p => ∑ w, C p.1 w (x (w, p.2)) := by simp [hom]

def total [Ranked Ω] : ℝ := ∑ j, exc (D.top j) (D.bot j)

def rank [Ranked Ω] (C : Matrix J J (Op Ω)) : ℝ := exc ((D.hom C).image (.pi D.top)) (.pi D.bot)

variable [Tensor Ω] {D} {U : J →o Set Site}

theorem pi_le : Lin.Sub.pi D.bot ≤ .pi D.top := fun _ h => Lin.Sub.mem_pi.2 fun j => D.bot_le j (Lin.Sub.mem_pi.1 h j)

theorem total_eq : D.total = rk (Lin.Sub.pi D.top) - rk (Lin.Sub.pi D.bot) := by simp [total, excess_of_ge₂ (D.bot_le _)]

@[simps] def quot (p : 0 < D.total) : Subquot Ω (J × D.ι) := ⟨.pi D.bot, .pi D.top, pi_le.lt_of_ne fun e => p.ne' (by rw [total_eq, e, sub_self])⟩

theorem hom_mem {X : J → Ω.Sub D.ι} (m : Monotone X) (o : ∀ j, On (U j) (X j)) {C} (c : C ∈ adm U) (x) (h : x ∈ Lin.Sub.pi X) : D.hom C x ∈ Lin.Sub.pi X := by
  rw [Lin.Sub.mem_pi] at h ⊢; intro w'
  convert sum_mem (S := X w') (t := univ) (f := fun w i => C w' w (x (w, i))) fun w _ => ?_
  · simp
  by_cases l : w ≤ w'; exacts [m l (Op.apply_mem ⟨_, o w, (c w' w).2⟩ (h w)), by simp [(c w' w).1 l]]

def op (o : D.LiesOn U) (p : 0 < D.total) : adm (Ω := Ω) U →+* Op (quot p).lin :=
  (SubquotientOperators.op _).comp (D.hom.restrict _ _ fun _ c => ⟨hom_mem D.top_mono (fun j => (o j).1) c, hom_mem D.bot_mono (fun j => (o j).2) c⟩)

end Dg

variable {K F : Lin} [Tensor K] [Tensor F]

structure Layout (K : Lin) [Tensor K] (J : Type) [Preorder J] where
  (I β : Type)
  [fintype : Fintype I]
  [fintype' : Fintype β]
  sites : I → Set Site
  used : J →o Set I
  (rest spare : Set Site)
  c : β → ℝ
  C : β → Matrix J J (Op K)
  countable : (rest ∪ spare ∪ ⋃ k, sites k).Countable
  pairwise : Pairwise fun k l => Disjoint (sites k) (sites l)
  fresh (k) : Disjoint (rest ∪ spare) (sites k)
  disjoint : Disjoint rest spare
  C_zero (t) {w' w} : ¬w ≤ w' → C t w' w = 0
  on_C (t w' w) : On (spare ∪ ⋃ k ∉ used w, sites k) (C t w' w).graph

attribute [instance] Layout.fintype Layout.fintype'

namespace Layout

variable (L : Layout K J)

def U : J →o Set Site := ⟨fun w => L.rest ∪ ⋃ k ∈ L.used w, L.sites k, fun _ _ l => Set.union_subset_union_right _ (Set.biUnion_subset_biUnion_left (L.used.mono l))⟩

def shared : Set Site := L.spare ∪ ⋃ k, L.sites k

def piU (g : Fin q → Equiv.Perm Site) (H : Set Site) : (Fin q → J) →o Set Site :=
  ⟨fun w => H ∪ ⋃ i, g i '' L.U (w i), fun _ _ l => Set.union_subset_union_right _ (Set.iUnion_mono fun i => Set.image_mono (L.U.mono (l i)))⟩

structure Power (g : Fin q → Equiv.Perm Site) (R : Set Site) (m : ℕ) (ε : ℝ) where
  V : Dg (FieldUltrapower (Filter.hyperfilter ℕ) K) (Fin q → J)
  H : Set Site
  countable : H.Countable
  disjoint : Disjoint H (R ∪ ⋃ i, g i '' L.shared)
  liesOn : V.LiesOn (L.piU g H)
  pos : 0 < V.total
  good (i) (a : L.β → adm (L.piU g H)) {α : Type} [Finite α] {X Y : (Dg.quot pos).lin.Sub α} {x y} :
    (∀ t, (a t).1 = onFactor i ((L.C t).map fun c => (g i • c).map (udiag _ K).toHom)) →
      Depth (Dg.op liesOn pos '' {C | Ignores i (g i '' L.shared) C.1}) x X → Depth (Dg.op liesOn pos '' {C | Ignores i (g i '' L.shared) C.1}) y Y →
        x + y + Nat.card α ≤ m → ∑ t, L.c t * exc (turn (Dg.op liesOn pos (a t)).graph X) Y ≤ ε

def Narrow (e : SitedFieldEmbedding K F) (𝒢 : ℕ → Set (Rep F J)) : Prop := ∀ (q) (g : Fin q → Equiv.Perm Site) (R : Set Site) (m), ∀ ε > 0,
  (Pairwise fun i l => Disjoint (g i '' (L.rest ∪ L.shared)) (g l '' (L.rest ∪ L.shared))) → R.Countable → (∀ i, Disjoint R (g i '' L.rest)) →
    ∀ s : Finset (Matrix (Fin q → J) (Fin q → J) (Op K)), (∀ C ∈ s, C ∈ adm (L.piU g ∅) ∧ ∀ w' w, On R (C w' w).graph) →
      ∀ᶠ n in Filter.atTop, ∀ ρ : Fin q → Rep F J, (∀ i, ρ i ∈ 𝒢 n) → ∃ P : L.Power g R m ε, ∀ C ∈ s,
        P.V.rank (C.map (·.map (udiag _ K).toHom)) / P.V.total ≤
          ‖value (arrows fun i w' w => g i • (ρ i).f w' w) (C.map (·.map e.toHom))‖ + ε

structure Slices (W : ℕ → Rep F J) (𝒢 : ℕ → Set (Rep F J)) : Prop where
  liesOn (n) : (W n).LiesOn L.U
  slice {n ρ} : ρ ∈ 𝒢 n → ρ.LiesOn L.U ∧ ρ.total = 1
  mix : ∀ ε > 0, ∀ᶠ n in Filter.atTop, ∃ (k : ℕ) (p : Fin k → ℝ) (ρ : Fin k → Rep F J), 0 ≤ p ∧ (∀ t, ρ t ∈ 𝒢 n) ∧ |∑ t, p t - (W n).total| ≤ ε ∧
    ∀ C ∈ adm L.U, ∑ t, p t * ‖value (ρ t).f C‖ ≤ ‖value (W n).f C‖ + ε

end Layout

end SteinbergForms.Descent
