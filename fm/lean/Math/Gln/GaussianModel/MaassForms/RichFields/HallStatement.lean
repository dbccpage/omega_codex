import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Defs
import Gln.GaussianModel.Foundations.Nullstellensatz.Constants.BaseConstants
import Gln.GaussianModel.MaassForms.RichFields.Basic

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Lin.Sub Set
variable {L : Lin} [Tensor L] {ι : Type} [Finite ι] {S Q U : Set Site} {N G : L.Sub Unit} {X X' J J' K K' Z : L.Sub ι} {r c ε : ℝ}

namespace Hall

def crowd (S : Set Site) (c : ℝ) (K : L.Sub ι) : L.Sub ι := shadow Sᶜ (Flag.ind K) c
def surplus (S : Set Site) (c : ℝ) (K : L.Sub ι) : ℝ := rk (K ⊓ crowd S c K) - c * rk (crowd S c K)

end Hall
open Hall

def hallSub (S : Set Site) (N : L.Sub Unit) (r : ℝ) (X J : L.Sub ι) : L.Sub ι := crowd S (rk N - r) (X ⊓ N.pow ι ⊓ J) ⊓ X

def hallRank (S : Set Site) (N : L.Sub Unit) (r : ℝ) (X J : L.Sub ι) : ℝ :=
  r * (rk X - rk (hallSub S N r X J)) + exc (hallSub S N r X J ⊓ N.pow ι) J

structure IsHall (S Q : Set Site) (N G : L.Sub Unit) (ε : ℝ) (P : Class L) : Prop where
  countable : Q.Countable
  disjoint : Disjoint S Q
  on_base : On S N
  on_sites : On (S ∪ Q) G
  le : G ≤ N
  off {ι : Type} [Finite ι] {X : L.Sub ι} : On (S ∪ Q)ᶜ X → P X
  hall {ι : Type} [Finite ι] {X J : L.Sub ι} : On (S ∪ Q)ᶜ X → P J → hallRank S N (rk G) X J ≤ exc (X ⊓ G.pow ι) J + ε * rk X

class HallLemma : Prop where
  general {L : Lin} [Tensor L] [Complete L] {k : SubField L} {S R : Set Site} {N : L.Sub Unit} {r ε : ℝ} {α : Type} [Finite α]
    {ι : α → Type} [∀ a, Finite (ι a)] {J : ∀ a, L.Sub (ι a)} :
    k.Rich → S.Countable → R.Countable → k N → On S N → 0 ≤ r → r ≤ rk N → 0 < ε → (∀ a, Constants.old k (J a)) →
      ∃ Q G P, k G ∧ rk G = r ∧ Disjoint R Q ∧ IsHall S Q N G ε P ∧ ∀ a, On Qᶜ (J a) ∧ ∃ J', P J' ∧ dist (J a) J' < ε
  matrix {L : Lin} [Tensor L] [Complete L] {k : SubField L} {R : Set Site} {r ε : ℝ} (κ : Type) [Finite κ] :
    k.Rich → R.Countable → 0 ≤ r → r ≤ Nat.card κ → 0 < ε → ∃ G : L.Sub κ, k G ∧ On Rᶜ G ∧ rk G = r ∧
      ∀ {ι : Type} [Finite ι] {X : L.Sub ι} {J : L.Sub (ι × κ)}, Indep X G → Indep J G → ∃ X' ≤ X,
        (∀ U, On U X → On U J → On U X') ∧ (∀ F, k ≤ F → F X → F J → F X') ∧
          r * (rk X - rk X') + exc (X'.left κ) J ≤ exc (X.tens G) J + ε * rk X

theorem hallSub_le : hallSub S N r X J ≤ X := inf_le_right

theorem excess_inf_pow_le_of_le (l : X' ≤ X) (g : G ≤ N) (i : Indep X G) (i' : Indep X' G) (J : L.Sub ι) :
    exc (X ⊓ G.pow ι) J ≤ rk G * (rk X - rk X') + exc (X' ⊓ N.pow ι) J := by
  have : exc (X' ⊓ G.pow ι) J ≤ exc (X' ⊓ N.pow ι) J := excess_mono₃ (inf_le_inf_left _ fun x m => mem_pow.2 fun i => g (mem_pow.1 m i)) le_rfl
  linarith [excess_triangle₄ (X ⊓ G.pow ι) (X' ⊓ G.pow ι) J, excess_of_ge₂ l ▸ excess_inf_pow₃ i i']

theorem Hall.excess_eq_sub (n : On S N) (o : On Sᶜ X') (l : X' ≤ X) : exc (X' ⊓ N.pow ι) J = rk X' * rk N - rk (X ⊓ N.pow ι ⊓ J ⊓ X') := by
  rw [excess_eq_rank_sub_rank_inf₂, rk_inf_pow (On.indep_compl n o).symm, inf_comm _ X', ← inf_assoc, ← inf_assoc, inf_eq_left.2 l]

variable [Complete L]

namespace Hall

theorem crowd_off : On Sᶜ (crowd S c K) := shadow_on (Shadow.lawSupportedIn_ind K) _ _
theorem crowd_on (o : On U K) : On (U \ S) (crowd S c K) :=
  On.mono (shadow_on_inter (U := U) (Shadow.lawSupportedIn_ind K) (fun t => by rw [Flag.ind_apply]; split_ifs <;> in_class) _ _)
    fun _ => And.symm

theorem crowd_map {Ω : Lin} [Tensor Ω] [Complete Ω] (j : SitedFieldEmbedding L Ω) : crowd S c (j K) = j (crowd S c K) := by
  have := shadow_img (Shadow.lawSupportedIn_ind K) j Sᶜ
  rw [show img j.toEmb (Flag.ind K) = Flag.ind (j K) from Flag.map_ind ..] at this
  rw [crowd, this]; rfl

theorem crowd_mem {F : SubField L} (h : F K) : F (crowd S c K) := by
  obtain ⟨K, rfl⟩ := F.exists_incl h
  rw [crowd_map]; exact F.incl_mem _

theorem le_surplus (o : On Sᶜ Z) (c : ℝ) (K : L.Sub ι) : rk (K ⊓ Z) - c * rk Z ≤ surplus S c K := by
  simpa [surplus, crowd] using (isShadow_shadow (Shadow.lawSupportedIn_ind K) Sᶜ).max c (Z := Z) o

end Hall

theorem hallSub_off (x : On Sᶜ X) : On Sᶜ (hallSub S N r X J) := (On _).inf crowd_off x

theorem hallSub_on (n : On S N) (x : On U X) (j : On (S ∪ U) J) : On U (hallSub S N r X J) :=
  (On _).inf (On.mono (crowd_on ((On _).inf ((On _).inf (On.inr x) ((On _).pow (On.inl n))) j)) (by simp)) x

theorem hallSub_mem {F : SubField L} (n : F N) (x : F X) (j : F J) : F (hallSub S N r X J) :=
  F.inf (crowd_mem (F.inf (F.inf x (F.toClass.pow n)) j)) x

@[simp] theorem _root_.GaussianFoundations.Galois.SitedFieldEmbedding.map_hallSub {Ω : Lin} [Tensor Ω] [Complete Ω] (j : SitedFieldEmbedding L Ω) :
    j (hallSub S N r X J) = hallSub S (j N) r (j X) (j J) := by simp [hallSub, ← crowd_map]

@[simp] theorem _root_.GaussianFoundations.Galois.SitedFieldEmbedding.hallRank_eq {Ω : Lin} [Tensor Ω] [Complete Ω] (j : SitedFieldEmbedding L Ω) :
    hallRank S (j N) r (j X) (j J) = hallRank S N r X J := by
  simp only [hallRank, ← j.map_hallSub, ← Lax.map_pow, ← Hom.map_inf, Emb.excess_hom_eq, Emb.rk_eq]

theorem hallRank_eq (n : On S N) (x : On Sᶜ X) (l : r ≤ rk N) : hallRank S N r X J = r * rk X - surplus S (rk N - r) (X ⊓ N.pow ι ⊓ J) := by
  have a := le_surplus (hallSub_off (N := N) (r := r) (J := J) x) (rk N - r) (X ⊓ N.pow ι ⊓ J)
  have e : X ⊓ N.pow ι ⊓ J ⊓ hallSub S N r X J = X ⊓ N.pow ι ⊓ J ⊓ crowd S (rk N - r) (X ⊓ N.pow ι ⊓ J) := by
    rw [hallSub, ← inf_assoc, inf_eq_left]; exact fun _ m => m.1.1.1
  have b : rk (hallSub S N r X J) ≤ rk (crowd S (rk N - r) (X ⊓ N.pow ι ⊓ J)) := rk_mono inf_le_left
  rw [hallRank, excess_eq_sub n (hallSub_off x) hallSub_le]
  rw [e, surplus] at a ⊢; nlinarith

theorem hallRank_le (n : On S N) (x : On Sᶜ X) (l : r ≤ rk N) (x' : On Sᶜ X') (h : X' ≤ X) :
    hallRank S N r X J ≤ r * (rk X - rk X') + exc (X' ⊓ N.pow ι) J := by
  rw [hallRank_eq n x l, excess_eq_sub n x' h]; linarith [le_surplus x' (rk N - r) (X ⊓ N.pow ι ⊓ J)]

theorem hallRank_le_add (n : On S N) (x : On Sᶜ X) (l : r ≤ rk N) (J J' : L.Sub ι) : hallRank S N r X J ≤ hallRank S N r X J' + exc J' J :=
  (hallRank_le n x l (hallSub_off (N := N) (r := r) (J := J') x) hallSub_le).trans <| by
    rw [hallRank]; linarith [excess_triangle₄ (hallSub S N r X J' ⊓ N.pow ι) J' J]

theorem excess_le_hallRank (n : On S N) (g : On (S ∪ Q) G) (l : G ≤ N) (x : On (S ∪ Q)ᶜ X) (j : On Qᶜ J) :
    exc (X ⊓ G.pow ι) J ≤ hallRank S N (rk G) X J :=
  excess_inf_pow_le_of_le hallSub_le l (On.indep_compl g x).symm (On.indep_compl g (hallSub_on n x (On.mono j (by grind)))).symm J

theorem IsHall.near {P : Class L} (h : IsHall S Q N G ε P) (x : On (S ∪ Q)ᶜ X) (j : P J') (J : L.Sub ι) :
    hallRank S N (rk G) X J ≤ exc (X ⊓ G.pow ι) J + ε * rk X + dist J J' := by
  linarith [h.hall x j, hallRank_le_add h.on_base (On.mono x (by simp)) (rk_mono h.le) J J', excess_triangle₄ (X ⊓ G.pow ι) J J', dist_eq_excess_add_excess J J']

end Maass
