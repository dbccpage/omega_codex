import Gln.GaussianModel.RankTwo.Lift.NearModule.Limit.IntermediateFields
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Reduction
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.ExchangeableFamilies
import Gln.GaussianModel.RankTwo.Descent.Modules.LatticeReduction

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField Points

variable {P P' ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {w : Weight P} {v : Weight P'}

section
variable {L : Lin} [Ranked L] {A : P → L.Sub ι} {B : P' → L.Sub ι}

variable (w v A B) in
structure SameMeanRanks : Prop where
  mass : w.mass = v.mass
  eq (X) : (w fun z => rk (A z ⊓ X)) = v fun z => rk (B z ⊓ X)

namespace SameMeanRanks

protected theorem rk (h : SameMeanRanks w v A B) : (w fun z => rk (A z)) = v fun z => rk (B z) := by simpa using h.eq ⊤

theorem mean_excess_right_eq_of_sameMeanRanks (h : SameMeanRanks w v A B) (X) : (w fun z => exc X (A z)) = v fun z => exc X (B z) := by simp [excess_eq_rank_sub_rank_inf₂, inf_comm X, h.eq, h.mass]

protected theorem relImage (h : SameMeanRanks w v A B) (R : L.Sub (ι ⊕ κ)) : SameMeanRanks w v (fun z => R.relImage (A z)) fun z => R.relImage (B z) := ⟨h.mass, fun X => by
  have e (Y) : R.relImage Y ⊓ X = (R ⊓ X.comap .snd).relImage Y := by simp only [relImage, ← inf_assoc, map_inf_comap]
  simp only [e, rk_relImage, Weight.map_add, Weight.map_sub, h.eq, Weight.const, h.mass]⟩

theorem test (h : SameMeanRanks w v A B) {μ : Type} [Finite μ] (m : Mat (ι ⊕ κ) μ) (C) :
    (w fun z => rk (((A z).prod C).map m)) = v fun z => rk (((B z).prod C).map m) := by
  have e (X : L.Sub ι) : ((C.comap .snd).comap .snd ⊓ (relOfMat .fst).relSymm).relImage X = X.prod C := by
    rw [relImage, inf_comm (Lin.Sub.comap .snd _), ← inf_assoc, map_inf_comap, ← relImage]; simp [Lin.Sub.prod]
  simpa [e] using ((h.relImage ((C.comap .snd).comap .snd ⊓ (relOfMat .fst).relSymm)).relImage (relOfMat m)).rk

theorem of_near (h : ∀ ε > 0, ∃ A' B', SameMeanRanks w v A' B' ∧ (w fun z => dist (A' z) (A z)) + (v fun z => dist (B' z) (B z)) ≤ ε) : SameMeanRanks w v A B := by
  refine ⟨let ⟨_, _, h, _⟩ := h 1 one_pos; h.mass, fun X => eq_of_forall_dist_le fun ε e => ?_⟩
  obtain ⟨A', B', h, d⟩ := h ε e
  have k {P : Type} (w : Weight P) (A B : P → L.Sub ι) : |(w fun z => rk (A z ⊓ X)) - w fun z => rk (B z ⊓ X)| ≤ w fun z => dist (A z) (B z) :=
    (w.abs_sub_le).trans (w.mono fun z => by grw [abs_rk_sub_le, dist_inf_inf]; simp)
  have := k w A' A; have := k v B' B; have := h.eq X
  simp only [Real.dist_eq, abs_le] at *; constructor <;> linarith

end SameMeanRanks
end

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {θ θ' : ℝ}

theorem SameMeanRanks.of_le {A : P → K.Sub ι} {B : P' → K.Sub ι} (h : SameMeanRanks w v (fun z => redMod θ' (A z)) fun z => redMod θ' (B z)) (p : 0 < θ) (l : θ ≤ θ') :
    SameMeanRanks w v (fun z => redMod θ (A z)) fun z => redMod θ (B z) := ⟨h.mass, fun X => by
  have q := p.trans_le l
  have b := ball_le_raiseMod X
  have e (Y : K.Sub ι) : exc (redMod θ Y) X = θ' / θ * exc (redMod θ' Y) (fibMod θ' (raiseMod X)) := by
    rw [excess_eq_len _ _ p, raiseMod_redMod _ p, len_sup_of_le b, ← fibMod_sub, excess_fibMod _ _ q, sup_of_le_left ((ball_le_ball l).trans b), lat]; field
  have a := congrArg w (funext fun z => e (A z)); have b := congrArg v (funext fun z => e (B z)); have r := h.rk
  simp only [excess_eq_rank_sub_rank_inf₂, Weight.map_sub, Weight.const_mul, h.eq, Spec.rk_eq] at a b r; rw [r] at a; linarith⟩

theorem turn_unit {L : Lin} (Θ) (X : L.Sub Unit) : turn Θ X = Θ.relImage X := by ext; simp [mem_turn, Lin.Sub.Rel, Unique.forall_iff]

theorem redMod_turn {Θ} (c : Data.const Θ) (p : IsPacking Θ) (o : 0 < θ) (X : K.Sub Unit) : redMod θ (turn Θ X) = (redMod θ Θ).relImage (redMod θ X) := by
  have k (m : Mat (Unit ⊕ Unit) Unit) (h : redMod θ (Lin.Sub.ker m : K.Sub _) = Lin.Sub.ker m) : rk ((redMod θ Θ).map m) = rk (Θ.map m) := by
    have a := rk_exact m (redMod θ Θ)
    rw [← h, ← (Descent.redMod_inf_sup o (by simp [exc, ← red_sup_const c (Class.comap _ (Class.bot _))])).1] at a
    simp only [Spec.rk_eq] at a; linarith [rk_exact m Θ]
  have a := k .fst (by simpa [Lin.Sub.prod] using (redMod θ).map_prod (⊥ : K.Sub Unit) (⊤ : K.Sub Unit))
  have b := k .snd (by simpa [Lin.Sub.prod] using (redMod θ).map_prod (⊤ : K.Sub Unit) (⊥ : K.Sub Unit))
  have s : Θ.map .fst = ⊤ := rk_eq_card.1 (by
    have a := rk_exact .fst Θ; have b := rk_exact .snd Θ; simp only [p.functional, p.injective, p.target, rk_top] at a b; linarith)
  have z := rk_exact .fst Θ
  have := rk_map_fst_add (R := redMod θ Θ); have := rk_map_snd_add (R := redMod θ Θ); have := (redMod θ).rk_eq Θ
  simp only [p.functional, p.target, s, rk_top, rk_bot] at a b z
  refine turn_unit Θ X ▸ (eq_of_le_of_rk_le ((redMod θ).relImage_le (by simp [s]) (by linarith [rk_nonneg (Θ.comap .inr)])) ?_).symm
  rw [← turn_unit, ← turnEmb_apply p, rk_relImage, rk_eq_card.1 a]
  grw [inf_top_eq, inf_le_right]; simp only [Spec.rk_eq, Emb.rk_eq]; linarith

variable {Q Q' : Sample S f} {w u : Weight Q.P} {v u' : Weight Q'.P} [w.IsMean] [v.IsMean]

theorem value_mem_overfield (h : Q.HasType w) (m) : w.IsMeanExchangeable (Q.value · m) := .of_turn fun g ε e => by
  obtain ⟨Θ, c, -, -, d⟩ := S.swaps g ∅ Set.countable_empty (by simp) (X := S.member m) trivial ε e
  refine ⟨f (S.const.toLin Θ), ?_⟩
  rw [← (fnEmb S f).dist_eq] at d
  simp only [turn_unit] at d ⊢
  rw [w.eq_of_tendsto (h.tendsto_dist ((Q.values_member w m).image (Q.values_of_const w c)) ((Q.values_member w m).copy g))]
  simpa [← fnEmb_apply] using d

theorem alike_blocks (h : Q.HasType w) (h' : Q'.HasType v) (l : u ≤ w) (l' : u' ≤ v)
    (b : ∀ k (m : Fin k → ℕ) (n : ℕ), SameMeanRanks u u' (fun z => redMod (n + 1) (blockOf (Q.value z) 1 (TopologicalSpace.denseSeq Member ∘ m)))
      fun z => redMod (n + 1) (blockOf (Q'.value z) 1 (TopologicalSpace.denseSeq Member ∘ m))) (p : α → Equiv.Perm Site) (m) (o : 0 < θ) :
    SameMeanRanks u u' (fun z => redMod θ (blockOf (Q.value z) p m)) fun z => redMod θ (blockOf (Q'.value z) p m) := .of_near fun ε e => by
  have := Fintype.ofFinite α
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (Fintype.card α * 3)
  have main (a) : ∃ n Θ, (Data.const Θ ∧ IsPacking Θ) ∧ letI m' := TopologicalSpace.denseSeq Member n
      (w fun z => dist (turn Θ (Q.value z m')) (perm (p a) (Q.value z (m a)))) +
        (v fun z => dist (turn Θ (Q'.value z m')) (perm (p a) (Q'.value z (m a)))) ≤ 3 * δ := by
    obtain ⟨n, x, y⟩ := (TopologicalSpace.denseRange_denseSeq Member).mem_nhds ((h.isContinuous (m a) δ d).and (h'.isContinuous (m a) δ d))
    refine ⟨n, ?_⟩
    generalize TopologicalSpace.denseSeq Member n = m' at *
    let A := Sum.elim (Q.value · m') (Q'.value · m')
    have : HasLim A := .of_on S.countable (Sum.rec (Q.on_value · _) (Q'.on_value · _))
    have : (w.map Sum.inl + v.map Sum.inr).IsMeanExchangeable A := ⟨fun g => by simpa [A] using ((value_mem_overfield h m').out g).add ((value_mem_overfield h' m').out g)⟩
    obtain ⟨Θ, c, k⟩ := Weight.IsMeanExchangeable.exists_turn_in const_isRich (fun _ _ X _ => const_compatibility X) (w.map Sum.inl + v.map Sum.inr) A (p a) d
    have t {X Y : K.Sub Unit} (l : dist X Y ≤ δ) : dist (turn Θ X) (perm (p a) Y) ≤ dist (turn Θ X) (perm (p a) X) + δ := by
      grw [dist_triangle _ (perm (p a) X)]; simpa
    refine ⟨Θ, c, ?_⟩
    grw [w.mono_ae (x.mono fun _ => t), v.mono_ae (y.mono fun _ => t)]
    simp [A] at k ⊢; linarith
  choose n Θ c k using main
  let i := Fintype.equivFin α
  let R : (K.Red θ).Sub ((Σ _ : Fin _, Unit) ⊕ Σ _ : α, Unit) := inter fun a => (redMod θ (Θ a)).comap (.pull (Sum.map (Sigma.mk (i a)) (Sigma.mk a)))
  have r (x : Member → K.Sub Unit) : dist (R.relImage (redMod θ (blockOf x 1 (TopologicalSpace.denseSeq Member ∘ n ∘ i.symm)))) (redMod θ (blockOf x p m)) ≤
      ∑ a, dist (turn (Θ a) (x (TopologicalSpace.denseSeq Member (n a)))) (perm (p a) (x (m a))) := by
    have r (X : Fin _ → (K.Red θ).Sub Unit) : R.relImage (sigma X) = sigma fun a => (redMod θ (Θ a)).relImage (X (i a)) := by
      have r x y : R.Rel x y ↔ ∀ a, (redMod θ (Θ a)).Rel (x ⟨i a, ·⟩) (y ⟨a, ·⟩) := by
        simp only [R, Lin.Sub.Rel, mem_inter, Lin.Sub.mem_comap]; congr! 2; ext (_ | _) <;> simp
      ext y; simp only [mem_relImage, mem_sigma, r, Classical.skolem]
      exact ⟨fun ⟨x, a, b⟩ => ⟨_, fun _ => ⟨a _, b _⟩⟩,
        fun ⟨x, h⟩ => ⟨fun b => x (i.symm b.1) b.2, fun b => by simpa using (h (i.symm b)).1, fun a => by simpa using (h a).2⟩⟩
    simp only [blockOf, Lax.map_sigma, r, ← redMod_turn (c _).1 (c _).2 o]
    grw [dist_sigma]; gcongr; grw [Spec.dist_le]; simp
  refine ⟨_, _, ((b _ (n ∘ i.symm) ⌊θ⌋₊).of_le o (Nat.lt_floor_add_one θ).le).relImage R, ?_⟩
  grw [Weight.apply_le l fun _ => dist_nonneg, Weight.apply_le l' fun _ => dist_nonneg, w.mono fun z => r (Q.value z), v.mono fun z => r (Q'.value z),
    Weight.map_sum, Weight.map_sum, ← Finset.sum_add_distrib, Finset.sum_le_sum fun a _ => k a]
  simpa [mul_assoc] using small.le

end RankTwoForms.Lift.Near
