import Gln.GaussianModel.Ramanujan.Pigeonhole.MatrixUnits
import Gln.GaussianModel.MaassForms.RichFields.Hall

noncomputable section
namespace RamanujanBound.Pigeon
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Finset Maass

variable {L : Lin} [Tensor L] [Complete L] [Products L] {I T : Type} [Fintype I] [Finite T] {S₀ S : Set Site} (c0 : S₀.Countable)
  (cS : S.Countable) (d : Disjoint S₀ S) {z : I → Op L} (oz : ∀ i, Lies S (z i)) (Y : T → L.Sub Unit) (s : T → Finset I) {ε : ℝ} (ε0 : 0 < ε)

variable (S₀ S z ε) in
def Rado (r : I → ℝ) : Prop := ∃ B : I → L.Sub Unit, (∀ i, On S₀ᶜ (B i) ∧ B i ≤ (z i).range ∧ rk (B i) ≤ r i) ∧
  ∀ t, ∃ (X : I → L.Sub Unit) (Z : L.Sub Unit), (∀ i, On Sᶜ (X i)) ∧ (∀ i, X i ≤ pre (z i) Z) ∧
    ∑ i ∈ s t, r i * (1 - rk (X i)) + exc Z (Y t) ≤ exc ((s t).sup B) (Y t) + ε

include c0 cS d oz ε0

theorem rado_const {ρ : ℝ} (r0 : 0 ≤ ρ) (r1 : ρ ≤ 1) : Rado S₀ S z Y s ε fun _ => ρ := by
  classical
  obtain ⟨R, cR, oY⟩ := exists_on_family Y
  obtain ⟨M⟩ := MatrixUnits.nonempty (Op L) (Option I) ((c0.union cR).union cS)
  have dM := M.disjoint
  simp only [Set.disjoint_union_left] at dM
  have comm (i) := M.comm ((oz i).mono Set.subset_union_right)
  have law : Lawful _ fun x (_ : Unit) => ∑ i, (z i * M.E none i) (x i) :=
    .comp (g := fun x _ => ∑ i, x i) ⟨relOfMat (.of fun x _ => ∑ i, x i), trivial, by simp⟩ (lawful_ops (fun i => z i * M.E none i) id)
  have big (X t) := M.exc_pack_pow_eq_card_mul none (X := law.img X) (fun v m => by
    obtain ⟨x, -, rfl⟩ := law.mem_img.1 m
    exact Op.mem_range.2 ⟨∑ i, z i (M.E none i (x i)), by simp [comm, M.apply_apply]⟩) (On.compl (oY t) dM.1.2.symm)
  simp only [law.excess_img_eq_excess_pre] at big
  obtain ⟨N, eN⟩ : ∃ N : ℝ, Fintype.card (Option I) = N := ⟨_, rfl⟩
  have card : N = Fintype.card I + 1 := by simp [← eN]
  have N0 : 0 < N := by rw [card]; positivity
  obtain ⟨Q, G, P, -, rG, dQ, hall, near⟩ := exists_isHall (N := ⊤) (r := ρ / N) (ε := ε / N / N) (J := fun t => law.pre (Y t)) Products.out.rich
    (cS.union M.countable) c0 trivial (On _).top (by positivity) (by simpa [div_le_one N0] using r1.trans (by simp [card])) (by positivity)
    fun _ => auxiliaryOperator_top
  refine ⟨fun i => univ.sup fun k => img (z i) (img (M.E k i) G), fun i => ⟨(On _).finsetSup fun k _ => ?_, ?_, ?_⟩, fun t => ?_⟩
  · exact img_mem (On.compl (Op.lies_iff.1 (oz i)) d) (img_mem (On.compl (Op.lies_iff.1 (M.lies ..)) dM.1.1)
      (On.compl hall.on_sites ((d.union_right dM.1.1).union_right dQ)))
  · exact Finset.sup_le fun _ _ => img_le_iff.2 fun _ _ => by simp
  · have le (x) (X : L.Sub Unit) : rk (img x X) ≤ rk X := by rw [← excess_bot₂, excess_img_operator]; exact excess_le_rk₂ ..
    refine (apply_sup_le_sum rk_bot (rk_sup_le ..) _).trans ((sum_le_sum fun k _ => (le ..).trans (le ..)).trans_eq ?_)
    rw [sum_const, card_univ, nsmul_eq_mul, eN, rG]; field_simp
  obtain ⟨-, J, p, close⟩ := near t
  have h := hall.near (axes_mem _ (s t : Set I)) p (law.pre (Y t))
  have off := hallSub_off (N := ⊤) (r := rk G) (J := law.pre (Y t)) (axes_mem (On (S ∪ M.T)ᶜ) (s t : Set I))
  have sub := hallSub_le (S := S ∪ M.T) (N := ⊤) (r := rk G) (J := law.pre (Y t)) (X := axes (s t : Set I))
  rw [hallRank, show Lin.Sub.pow I (⊤ : L.Sub Unit) = ⊤ by ext; simp, inf_top_eq] at h
  generalize hallSub (L := L) (ι := I) .. = X at h off sub
  refine ⟨fun i => X.map (.pull fun _ => i), M.pack none ((law.img X).pow _), fun i => (On _).map (On.mono off (by simp)),
    fun i => map_le_iff.2 fun x m => ?_, ?_⟩
  · simp only [mem_comap, mem_pre, M.mem_pack, Lin.Sub.mem_pow, law.mem_img]
    exact fun k => ⟨_, M.apply_mem (On.mono off (by simp)) i k m, by simp [comm, M.apply_apply, apply_ite]⟩
  have a : rk X ≤ ∑ i ∈ s t, rk (X.map (.pull fun _ : Unit => i)) := by
    refine (rk_mono (b := RamanujanBound.diag fun i => if i ∈ s t then X.map (.pull fun _ => i) else ⊥) fun x m => mem_diag.2 fun i => ?_).trans_eq
      (by simp [apply_ite rk])
    split; exacts [⟨x, m, by simp⟩, by simp [mem_axes.1 (sub m) i ‹_›]]
  have b : M.pack none ((law.img (axes (s t) ⊓ G.pow I)).pow _) ≤ (s t).sup fun i => univ.sup fun k => img (z i) (img (M.E k i) G) := fun v m => by
    simp only [M.mem_pack, Lin.Sub.mem_pow, law.mem_img, unit_fun_eq] at m
    refine M.sum_apply none v ▸ sum_mem fun k _ => ?_
    obtain ⟨x, m, e⟩ := m k
    rw [show (fun _ => M.E k none (M.E none k (v ()))) = ∑ i, fun _ : Unit => z i (M.E k i (x i)) by rw [← e]; ext; simp [comm, M.apply_apply]]
    refine sum_mem fun i _ => ?_
    by_cases h : i ∈ s t
    · exact le_sup_of_le (f := fun i => univ.sup fun k => img (z i) (img (M.E k i) G)) h (le_sup_of_le (mem_univ k) le_rfl)
        (mem_img.2 ⟨_, mem_img.2 ⟨_, Lin.Sub.mem_pow.1 m.2 i, rfl⟩, rfl⟩)
    · simp [mem_axes.1 m.1 i h]
  have c : ε / N / N * #(s t) + ε / N / N ≤ ε / N := by
    grw [← mul_add_one, card_le_univ, ← card, div_mul_cancel₀ _ N0.ne']
  rw [rk_axes, Set.ncard_coe_finset, rG] at h
  grw [← b, big, big, eN, ← mul_sum, sum_sub_distrib, ← a, ← cast_card]
  have : ρ / N * (#(s t) - rk X) + exc X (law.pre (Y t)) ≤ exc (axes (s t) ⊓ G.pow I) (law.pre (Y t)) + ε / N := by linarith
  field_simp at this; exact this

theorem rado {r : I → ℝ} (r0 : ∀ i, 0 ≤ r i) : Rado S₀ S z Y s ε r := by
  obtain ⟨ρ, ρ0, ρ1, small⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ (Fintype.card I + 1) * ρ ≤ ε :=
    ⟨min 1 (ε / (Fintype.card I + 1)), by positivity, min_le_left .., (le_div_iff₀' (by positivity)).1 (min_le_right ..)⟩
  obtain ⟨B, b, h⟩ := rado_const c0 cS d (fun p : Σ i, Fin ⌊r i / ρ⌋₊ => oz p.1) Y (fun t => (s t).sigma fun _ => univ) ρ0 ρ0.le ρ1
  refine ⟨fun i => univ.sup (B ⟨i, ·⟩), fun i => ⟨(On _).finsetSup fun _ _ => (b _).1, Finset.sup_le fun _ _ => (b _).2.1, ?_⟩, fun t => ?_⟩
  · refine (apply_sup_le_sum rk_bot (rk_sup_le ..) _).trans ((sum_le_sum fun k _ => (b _).2.2).trans ?_)
    simpa [le_div_iff₀ ρ0] using Nat.floor_le (div_nonneg (r0 i) ρ0.le)
  obtain ⟨X, Z, off, le, h⟩ := h t
  refine ⟨fun i => univ.sup (X ⟨i, ·⟩), Z, fun i => (On _).finsetSup fun _ _ => off _, fun i => Finset.sup_le fun k _ => le ⟨i, k⟩, ?_⟩
  have one (i) : r i * (1 - rk (univ.sup (X ⟨i, ·⟩))) ≤ ∑ k, ρ * (1 - rk (X ⟨i, k⟩)) + ρ := by
    have : ∑ _ : Fin ⌊r i / ρ⌋₊, ρ * (1 - rk (univ.sup (X ⟨i, ·⟩))) ≤ ∑ k, ρ * (1 - rk (X ⟨i, k⟩)) := by
      gcongr with k; exact le_sup_of_le (mem_univ k) le_rfl
    rw [sum_const, card_fin, nsmul_eq_mul] at this
    nlinarith [(div_lt_iff₀ ρ0).1 (Nat.lt_floor_add_one (r i / ρ)), rk_le_one (univ.sup (X ⟨i, ·⟩)), rk_nonneg (univ.sup (X ⟨i, ·⟩))]
  rw [sum_sigma, sup_sigma] at h
  grw [sum_le_sum fun i _ => one i, sum_add_distrib, sum_const, nsmul_eq_mul, card_le_univ]; linarith

end RamanujanBound.Pigeon
