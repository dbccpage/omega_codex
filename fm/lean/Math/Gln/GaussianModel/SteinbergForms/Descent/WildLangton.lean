import Gln.GaussianModel.SteinbergForms.Descent.Complexes.Defs
import Gln.GaussianModel.MaassForms.RichFields.Subfield

noncomputable section

namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Finset

variable {K F Ω Ω' : Lin} {J J' I : Type} [Preorder J] [Preorder J'] [DecidableEq I]

variable (Ω J) in
structure Diagram where
  (top bot : J → Ω.Sub Unit)
  unit : ℝ
  top_mono : Monotone top
  bot_mono : Monotone bot
  bot_le (j) : bot j ≤ top j
  unit_pos : 0 < unit

namespace Diagram

variable (D : Diagram Ω J)

def rank [Ranked Ω] (j : J) : ℝ := exc (D.top j) (D.bot j) / D.unit

def LiesOn [Sited Ω] (U : J → Set Site) : Prop := ∀ j, On (U j) (D.top j) ∧ On (U j) (D.bot j)

@[simps] def map (φ : GaussianFoundations.Hom Ω Ω') : Diagram Ω' J :=
  ⟨fun j => φ (D.top j), fun j => φ (D.bot j), D.unit, fun _ _ l => φ.mono (D.top_mono l), fun _ _ l => φ.mono (D.bot_mono l),
    fun j => φ.mono (D.bot_le j), D.unit_pos⟩

@[simps] def comap (f : J' → J) (m : Monotone f) : Diagram Ω J' :=
  ⟨fun j => D.top (f j), fun j => D.bot (f j), D.unit, D.top_mono.comp m, D.bot_mono.comp m, fun _ => D.bot_le _, D.unit_pos⟩

@[simps] def mul (D' : Diagram Ω J') : Diagram Ω (J × J') where
  top j := D.top j.1 ⊓ D'.top j.2
  bot j := D.bot j.1 ⊓ D'.top j.2 ⊔ D.top j.1 ⊓ D'.bot j.2
  unit := D.unit * D'.unit
  top_mono _ _ l := inf_le_inf (D.top_mono l.1) (D'.top_mono l.2)
  bot_mono _ _ l := sup_le_sup (inf_le_inf (D.bot_mono l.1) (D'.top_mono l.2)) (inf_le_inf (D.top_mono l.1) (D'.bot_mono l.2))
  bot_le _ := sup_le (inf_le_inf_right _ (D.bot_le _)) (inf_le_inf_left _ (D'.bot_le _))
  unit_pos := mul_pos D.unit_pos D'.unit_pos

def toTwoTermComplex : Cx Ω J :=
  Cx.Hom.cone (A := .single D.bot D.bot_mono) (E := .single D.top D.top_mono) ⟨1, by simp, fun {n j x} h => by
    dsimp only at h ⊢; split_ifs at h ⊢; exacts [by simpa using D.bot_le j h, by simpa using h]⟩

@[simps] def restrict (Y : Diagram Ω (Finset I)) (y : I → Ω.Sub Unit) {μ : ℝ} (p : 0 < μ) (T : Finset I) : Diagram Ω (Finset I) where
  top S := Y.top (S ∪ T)
  bot S := Y.bot (S ∪ T) ⊔ T.sup fun k => y k ⊓ Y.top (S ∪ T.erase k)
  unit := Y.unit * μ ^ #T
  top_mono _ _ l := Y.top_mono (union_subset_union_left l)
  bot_mono _ _ l := sup_le_sup (Y.bot_mono (union_subset_union_left l)) (sup_mono_fun fun _ _ => inf_le_inf_left _ (Y.top_mono (union_subset_union_left l)))
  bot_le _ := sup_le (Y.bot_le _) (Finset.sup_le fun _ _ => inf_le_right.trans (Y.top_mono (union_subset_union_right (erase_subset ..))))
  unit_pos := mul_pos Y.unit_pos (pow_pos p _)

structure Regular [Ranked Ω] (Y : Diagram Ω (Finset I)) (y : I → Ω.Sub Unit) {μ : ℝ} (p : 0 < μ) (d : ℕ) (δ : ℝ) : Prop where
  rank_le {S T : Finset I} : Disjoint S T →
    (Y.restrict y p T).rank S ≤ ∑ R ∈ T.powerset, (-1) ^ (#T - #R) * Y.rank (S ∪ R) / μ ^ #R + δ * μ ^ #S
  small {S T : Finset I} : Disjoint S T → d < #T → (Y.restrict y p T).rank S ≤ δ * μ ^ #S

end Diagram

variable (Ω J) in
structure Formula [Fintype J] where
  κ : Type
  [finite : Finite κ]
  src : J → Ω.Sub (J × κ)
  tgt : J → Ω.Sub κ
  src_le (j) : src j ≤ Lin.Sub.pi tgt
  support {j x} (p : J × κ) : x ∈ src j → ¬j ≤ p.1 → x p = 0

attribute [instance] Formula.finite

namespace Formula

variable [Fintype J] (φ : Formula K J)

def Off [Sited K] (U : J → Set Site) : Prop := ∀ j, On (U j)ᶜ (φ.src j) ∧ On (U j)ᶜ (φ.tgt j)

def rank [Ranked Ω] (e : GaussianFoundations.Hom K Ω) (D : Diagram Ω J) : ℝ :=
  exc (univ.sup fun j => e (φ.src j) ⊓ (D.top j).pow _) (Lin.Sub.pi fun j => (D.bot j).pow φ.κ) / D.unit

def size [Ranked K] (w : J → ℝ) : ℝ := ∑ j, w j * (rk (φ.src j) + rk (φ.tgt j))

end Formula

variable [Tensor K] [Tensor F] (e : SitedFieldEmbedding K F)

def tame (P : Set Site) : Class F :=
  sInf {Q | Q.Closed ∧ (On P : Class F) ≤ Q ∧ ∀ (ι : Type) [Finite ι] (X : K.Sub ι), On Pᶜ X → Q (e X)}

structure Input (I α : Type) [DecidableEq I] (d : ℕ) (δ : ℝ) where
  μ : ℝ
  sites : I → Set Site
  (rest priv : Set Site)
  Y : α → Diagram F (Finset I)
  y : I → K.Sub Unit
  μ_pos : 0 < μ
  countable (k) : (sites k).Countable
  countable_rest : rest.Countable
  disjoint : Pairwise fun k l => Disjoint (sites k) (sites l)
  disjoint_rest (k) : Disjoint rest (sites k)
  private_subset_rest : priv ⊆ rest
  liesOn (a) : (Y a).LiesOn fun S => rest ∪ ⋃ k ∈ S, sites k
  isTame (a S) : tame e priv ((Y a).top S) ∧ tame e priv ((Y a).bot S)
  on_y (k) : On (sites k) (y k)
  rk_y (k) : rk (y k) = μ
  rank_le (a S) : (Y a).rank S ≤ μ ^ #S * (1 + #S) ^ d
  regular (a) : (Y a).Regular (fun k => e (y k)) μ_pos d δ

variable {e} {h n s d : ℕ} {α : Type} {δ : ℝ}

def picked (pick : Fin h → Fin n) : Fin h × Fin s ↪ (Fin h × Fin s) × Fin n := ⟨fun k => (k, pick k.1), fun _ _ e => congrArg Prod.fst e⟩

structure Output (X : Input e ((Fin h × Fin s) × Fin n) α d δ) (B ε η : ℝ) where
  (F' N : Lin)
  [tensor' : Tensor F']
  [complete' : Complete F']
  [isRich_field₂ : IsRich F']
  [tensor : Tensor N]
  [complete : Complete N]
  [rich : IsRich N]
  up : SitedFieldEmbedding F F'
  base : SitedFieldEmbedding K N
  flatExt : Nullstellensatz.FlatExt base
  flatExt_up : Nullstellensatz.FlatExt up
  pick : Fin h → Fin n
  wild : α → Diagram F' (Finset (Fin h × Fin s ⊕ Fin h))
  flat : α → Diagram N (Finset (Fin h × Fin s ⊕ Fin h))
  rest : Set Site
  sites : Finset (Fin h × Fin s) → Set Site
  x : Fin h × Fin s → K.Sub Unit
  spare : Fin h × Fin s → Set Site
  p : Finset (Fin h) → Finset ((Fin h × Fin s) × Fin n) → ℝ
  countable_rest : rest.Countable
  rest_subset : X.rest ∪ ⋃ k ∉ Set.range (picked pick), X.sites k ⊆ rest
  disjoint_rest (k) : Disjoint rest (X.sites (picked pick k) ∪ spare k)
  sites_eq (S) : sites S = rest ∪ ⋃ k ∈ S, X.sites (picked pick k)
  countable_spare (k) : (spare k).Countable
  disjoint_spare : Pairwise fun k l => Disjoint (spare k) (spare l)
  spare_fresh (k l) : Disjoint (spare k) (X.sites l)
  on_x (k) : On (X.sites (picked pick k) ∪ spare k) (x k)
  rk_x (k) : rk (x k) = X.μ
  regular (a) : (X.Y a).Regular (fun k => e (if k.2 = pick k.1.1 then x k.1 else X.y k)) X.μ_pos d ε
  wild_on (a) : (wild a).LiesOn (sites ·.toLeft)
  flat_on (a) : (flat a).LiesOn (sites ·.toLeft)
  p_nonneg (T R) : 0 ≤ p T R
  p_support {T R} : p T R ≠ 0 → #R ≤ d ∧ ∀ k, picked pick k ∉ R
  sum_p_le (T) : ∑ R, p T R ≤ n ^ (d + 1)
  sum_p_empty : ∑ T, (-1) ^ (h - #T) * p T ∅ = 1
  wild_le (a S T) : (wild a).rank (S.disjSum T) ≤
    ∑ R, p T R * ((X.Y a).restrict (fun k => e (X.y k)) X.μ_pos R).rank (S.map (picked pick)) + ε * X.μ ^ #S
  le_wild (a T) (φ : Formula F' (Finset (Fin h × Fin s))) : φ.Off sites →
    ∑ R, p T R * φ.rank (.id _) ((((X.Y a).restrict (fun k => e (X.y k)) X.μ_pos R).comap (·.map (picked pick)) fun _ _ => map_subset_map.2).map up.toHom) ≤
      φ.rank (.id _) ((wild a).comap (·.disjSum T) fun _ _ l => disjSum_mono l le_rfl) + ε * φ.size (X.μ ^ #·)
  wild_rank_le (a T) (φ : Formula F' (Finset (Fin h × Fin s))) : φ.Off sites →
    φ.rank (.id _) ((wild a).comap (·.disjSum T) fun _ _ l => disjSum_mono l le_rfl) ≤
      B * ∑ R with ∀ k, picked pick k ∉ R, φ.rank (.id _)
        (((X.Y a).comap (·.map (picked pick) ∪ R) fun _ _ l => union_subset_union_left (map_subset_map.2 l)).map up.toHom) / X.μ ^ #R +
          ε * φ.size (X.μ ^ #·)
  rank_eq (a S) : (flat a).rank S = (wild a).rank S
  rank_le (a) (φ : Formula K (Finset (Fin h × Fin s ⊕ Fin h))) : φ.Off (sites ·.toLeft) →
    φ.rank base.toHom (flat a) ≤ φ.rank (up.comp e).toHom (wild a)
  rank_mul_le (a b) (g : Equiv.Perm Site) (φ : Formula K (Finset (Fin h × Fin s ⊕ Fin h) × Finset (Fin h × Fin s ⊕ Fin h))) :
    a ≠ b → Disjoint (sites univ) (g '' sites univ) → φ.Off (fun S => sites S.1.toLeft ∪ g '' sites S.2.toLeft) →
      φ.rank base.toHom ((flat a).mul ((flat b).map (perm g).toHom)) ≤ φ.rank (up.comp e).toHom ((wild a).mul ((wild b).map (perm g).toHom))
  defect (a) (i : Fin h → Fin s) (S : Finset (Fin h × Fin s)) : (∀ b, (b, i b) ∉ S) →
    (((flat a).toTwoTermComplex.koszul ⊤ (.ofFn .inr)).koszul (Sum.elim (fun k => base (x k)) ⊤) (.ofFn fun b => .inl (b, i b))).size (S.disjSum ∅) ≤
      η * (flat a).unit * X.μ ^ (#S + h)

attribute [instance] Output.tensor' Output.complete' Output.isRich_field₂ Output.tensor Output.complete Output.rich

variable (e) in
def Langton : Prop := ∀ d N : ℕ, ∃ h > 0, ∀ (s : ℕ) (α : Type) [Finite α], ∀ᶠ n : ℕ in atTop, ∃ B, ∀ ε > 0, ∃ δ > 0,
  ∀ X : Input e ((Fin h × Fin s) × Fin n) α d δ, Nonempty (Output X B ε (1 / n ^ N))

end SteinbergForms.Descent
