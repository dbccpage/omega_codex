import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.Links

noncomputable section
namespace GaussianFoundations.Points.Construction.Recording
open Finset Lin.Sub GaussianFoundations.Flag Filter
variable {L : Lin} [World L] {C η : ℝ} {n : ℕ} {ι Λ : Type} [Finite ι] [Fintype Λ] [DecidableEq Λ] {h : HardFlag L C n} {S : Set Site}

theorem eventually_on_steps {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] (G : Flag α) {f : α → L.Sub ι} (c : Continuous f) :
    ∀ᶠ S in Site.large, ∀ t, On S (f (G t)) :=
  (eventually_countable_forall.2 fun q : ℚ => eventually_on (f (G q))).mono fun S o =>
    G.in_of_dense (P := fun X => On S (f X)) ((On.closed S ι).preimage c) (Rat.denseRange_cast.mono (Set.range_subset_iff.2 o))

structure Packed (P : SubspacePacking L ι Sᶜ) (D : Fibre h ι Λ) (E : Fibre h Unit Λ) : Prop where
  related : D.Related (fun X Y => On S X ∧ P.pack X = Y) E.toLayout
  sites : E.S = D.S ∩ S

theorem exists_packed (P : SubspacePacking L ι Sᶜ) (D : Fibre h ι Λ) (H : ∀ π, On S (h.H π)) (F : ∀ u, On S (h.F u)) (l : ∀ ℓ i j, On S (D.link ℓ i j)) :
    ∃ E, Packed P D E ∧ E.link = fun ℓ i j => P.pack (D.link ℓ i j) := by
  have r := P.related D.toLayout (fun π => D.H_eq π ▸ (On S).pow (H π)) l
  have e {X Y} (h : On S X ∧ P.pack X = Y) : rk X = Nat.card ι * rk Y := h.2 ▸ (P.rk_pack (by simpa using h.1)).symm
  refine ⟨⟨D.map P.pack, D.S ∩ S, fun π => by simp [D.H_eq, P.pack_pow, H], fun π => On.inter (D.on_H π) (H π), fun u => On.inter (D.on_F u) (F u),
    fun ℓ i j => P.on_pack (by simp) (On.mono (D.off ℓ i j) (by simp)), fun π => ?_⟩, ⟨r, rfl⟩, rfl⟩
  simpa only [e (r.word π _), e (r.rest π _), ← mul_sub, ← mul_sum, mul_eq_left₀ (one_pos.trans_le P.one_le).ne',
    Nat.card_unique, Nat.cast_one] using D.grid π

namespace Packed
variable {P : SubspacePacking L ι Sᶜ} {D : Fibre h ι Λ} {E : Fibre h Unit Λ} (p : Packed P D E) (ρ : Record Λ h.R)

def member : Flag.Map (D.Member ρ) (E.Member ρ) where
  toFun X := ⟨P.pack X.1, (p.related.inf (p.related.lower ρ) (p.related.upper ρ)).2 ▸ P.pack_mono X.ge, (p.related.upper ρ).2 ▸ P.pack_mono X.le⟩
  mono' _ _ := P.pack_mono
  bot' := Between.ext (p.related.inf (p.related.lower ρ) (p.related.upper ρ)).2
  top' := Between.ext (p.related.upper ρ).2
  bound' := ⟨1, fun X Y l => by
    have : exc (P.pack Y.1) (P.pack X.1) ≤ _ := P.map.excess_preimage_le₄ Y.1 X.1
    rw [excess_of_ge₂ (P.pack_mono l), excess_of_ge₂ (Between.le_def.1 l)] at this
    simp only [Between.rk_def]; linarith⟩

theorem rk_member {X : D.Member ρ} (o : On S X.1) : rk X = Nat.card ι * rk (p.member ρ X) := by
  rw [D.rk_eq, E.rk_eq, mul_sub]
  exact congrArg₂ _ (P.rk_pack (by simpa)).symm ((p.related.lower ρ).2 ▸ P.rk_pack (by simpa using (p.related.lower ρ).1)).symm

theorem pair_member {F G : Flag (D.Member ρ)} (f : ∀ t, On S (F t).1) (g : ∀ t, On S (G t).1) :
    pair F G = Nat.card ι * pair (F.map (p.member ρ)) (G.map (p.member ρ)) := by
  refine (pair_of_ranks (P := Unit) (y' := fun _ => F.map (p.member ρ)) (z' := fun _ => G.map (p.member ρ)) (w := fun _ => Nat.card ι)
    (by simp) fun s t => ?_).trans (by simp)
  rw [Fintype.sum_unique, p.rk_member ρ (X := F s ⊓ G t) ((On S).inf (f s) (g t))]
  congr 2; exact Between.ext P.pack_inf

include p

theorem pow {X : L.Sub Unit} (o : On E.S X) : On S (X.pow ι) ∧ P.pack (X.pow ι) = X :=
  have : On S X := On.mono o (by simp [p.sites])
  ⟨(On S).pow this, P.pack_pow (by simpa)⟩

theorem free {X} (f : D.Free X) : E.Free (P.pack X) := by
  obtain ⟨Y, o, rfl⟩ := f
  refine ⟨fun π => P.pack (Y π), fun π => P.on_pack (by simp [p.sites]) (On.mono (o π) (by simp [p.sites])), Lin.Sub.ext fun x => ?_⟩
  obtain ⟨y, m, rfl⟩ := h.partition.exists_sum x
  rw [h.partition.sum_mem_mix m]; simp only [SubspacePacking.pack, Lin.Map.mem_preimage, map_sum]
  exact h.partition.sum_mem_mix fun π => Lin.Map.mem_preimage.1 ((p.pow (E.on_H π)).2.ge (by simpa using m π))

theorem recorded (r : E.Recorded η) (G : ∀ ρ, Flag (D.Member ρ)) (o : ∀ ρ t, On S (G ρ t).1) (f) (free : ∀ ρ t, D.Free (G ρ t).1)
    (mean : ∀ π, ∑ ρ, (G ρ).meanOn (D.summands ρ π) = Nat.card ι * rk (h.H π) * f π) :
    ∑ ρ, pair (D.F₁ ρ) (G ρ) ≤ Nat.card ι * pair h.F ((parts Unit h.partition).label f) + η * √(Nat.card ι * ∑ ρ, ‖G ρ‖ ^ 2) := by
  have pos := one_pos.trans_le P.one_le
  have R := p.related
  have a (ρ) : pair (D.F₁ ρ) (G ρ) = Nat.card ι * pair (E.F₁ ρ) ((G ρ).map (p.member ρ)) := by
    have (u : ℝ) := R.grade ρ (p.pow (E.on_F u))
    rw [p.pair_member ρ (F := D.F₁ ρ) (fun u => (this u).1) (o ρ)]; congr 2; exact Flag.ext fun u => Between.ext ((this u).2.trans (by simp))
  have b (ρ) : ‖G ρ‖ ^ 2 = Nat.card ι * ‖(G ρ).map (p.member ρ)‖ ^ 2 := by simpa using p.pair_member ρ (o ρ) (o ρ)
  have c (ρ π) : (G ρ).meanOn (D.summands ρ π) = Nat.card ι * ((G ρ).map (p.member ρ)).meanOn (E.summands ρ π) := by
    have z := R.inf (R.lower ρ) (R.upper ρ)
    have := R.sup (R.inf (R.H π) (R.upper ρ)) z
    rw [← pair_ind, p.pair_member ρ (o ρ) fun t => by rw [ind_apply]; split_ifs; exacts [(R.upper ρ).1, this.1, z.1], map_ind, pair_ind]
    congr 2; exact Between.ext this.2
  have := r (fun ρ => (G ρ).map (p.member ρ)) f (fun ρ t => p.free (free ρ t)) fun π =>
    mul_left_cancel₀ pos.ne' (by simpa only [c, ← mul_sum, mul_assoc, Nat.card_unique, Nat.cast_one, one_mul] using mean π)
  simp only [a, b, ← mul_sum, Nat.card_unique, Nat.cast_one, one_mul] at this ⊢
  rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul_self pos.le]
  linarith [mul_le_mul_of_nonneg_left this pos.le]

end Packed
end GaussianFoundations.Points.Construction.Recording
