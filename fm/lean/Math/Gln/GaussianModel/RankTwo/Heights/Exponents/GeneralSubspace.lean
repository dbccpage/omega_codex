import Gln.GaussianModel.MaassForms.RichFields.Hall
import Gln.GaussianModel.MaassForms.RichFields.Hall.BidiagonalBlock
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.ExchangeableFamilies
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Product
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Fibre

namespace RankTwoForms.Heights.Exponents
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

theorem excess_mul_of_indep {L : Lin} [Tensor L] {N A M B : L.Sub Unit} (h : Indep (N.prod A) (M.prod B) := by sites) : exc (N ⊓ M) (A ⊔ B) = exc N A * exc M B := by
  obtain ⟨S, a, b⟩ := h
  simpa using excess_inf_sup_pow (Class.map (f := .fst) _ a) (Class.map (f := .snd) _ a) (Class.map (f := .fst) _ b) (Class.map (f := .snd) _ b)

variable {K : Lin} [Tensor K] [ValuedField K] {k : SubField K} {S T : Set Site} {Γ : K.Sub Unit} {Θ : K.Sub (Unit ⊕ Unit)} {r ε : ℝ}

theorem exists_general_red (h : k.Rich) (triv : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X Y : K.Sub ι⦄, k X → k Y → red (X ⊔ Y) = red X ⊔ red Y) (s : S.Countable)
    (t : T.Countable) (d : Disjoint S T) {p : Equiv.Perm Site} (into : p '' S ⊆ T) (θ : k Θ) (packs : IsPacking Θ) (oΘ : On (S ∪ T) Θ) (n : k Γ)
    (o : On S Γ) (near : dist Γ (turn Θ (perm p Γ)) < ε) (lo : 0 ≤ r) (hi : r ≤ rk Γ) :
    ∃ g, k g ∧ g ≤ Γ ∧ rk g = r ∧ ∀ B, On S B → exc Γ B ≤ r →
      exc (red Γ) (red g ⊔ red (Γ ⊓ B)) ≤ ε + dist (Γ ⊓ B) (turn Θ (perm p (Γ ⊓ B))) := by
  let ν : PartialFieldEmb k K.Res := ((red (K := K)).toPPoint k).toPartialFieldEmb fun _ _ X Y x y => ((red.rk_eq _).symm.trans (congrArg rk (triv x y))).le
  have ext : ((red (K := K)).toPPoint ⊤).Extends ν := ⟨le_top, fun _ => rfl⟩
  have close (X : K.Sub Unit) : dist (red X) (turn (ν Θ) (perm p (red X))) ≤ dist X (turn Θ (perm p X)) := by
    rw [← red.map_perm]; erw [turn_value ext θ packs trivial]; exact red.toSpec.dist_le ..
  have q : IsPacking (ν Θ) := by obtain ⟨Θ, rfl⟩ := k.exists_incl θ; exact (SubField.isPacking_of_emb k.incl packs).hom ν.toSitedFieldEmbedding.toHom
  have moved {X : K.Sub Unit} (x : On S X) : On T (perm p (red X)) := On.mono (on_image_perm.2 (red.on x)) into
  obtain ⟨Q, _, P, ⟨g, m, rfl⟩, rank, -, new, hall, mem⟩ := exists_isHall_of_turn (h.range ν) s t d s (Nullstellensatz.Constants.le_baseConstantPart ⟨_, θ, rfl⟩) q (red.on oΘ)
    (N := red Γ) ⟨_, n, rfl⟩ (red.on o) (moved o) ((close Γ).trans_lt near) lo (hi.trans_eq (red.rk_eq _).symm)
  have le : red g ≤ red Γ := hall.le
  refine ⟨g, m, (ν.le_iff m n).1 le, (red.rk_eq _).symm.trans rank, fun B b l => ?_⟩
  have := moved (Class.inf _ o b)
  have a := hall.near (X := ⊤) (by simp) (mem (Y := perm p (red (Γ ⊓ B))) (by sites)) (red (Γ ⊓ B))
  have x := hallSub_off (S := S) (N := red Γ) (r := r) (X := ⊤) (J := red (Γ ⊓ B)) (by simp)
  rw [hallRank, rank] at a; generalize hallSub S (red Γ) r ⊤ (red (Γ ⊓ B)) = X at a x
  have := red.on o; have := red.on (Class.inf _ o b)
  have mul := excess_mul_of_indep (N := X) (A := ⊥) (M := red Γ) (B := red (Γ ⊓ B))
  have e : exc (red Γ) (red (Γ ⊓ B)) ≤ r := (red.toSpec.excess_spec_le ..).trans (by simpa)
  have f (Y) : exc (red Γ) (red g ⊔ Y) = exc (red Γ) Y - exc (red g) Y := by simp [exc, ← sup_assoc, le]
  simp only [pow_unit, top_inf_eq, bot_sup_eq, excess_bot₂, rk_top, Nat.card_unique, Nat.cast_one, show ν g = red g from rfl] at a mul
  nlinarith [close (Γ ⊓ B), rk_le_one X, f (red (Γ ⊓ B))]

end RankTwoForms.Heights.Exponents
