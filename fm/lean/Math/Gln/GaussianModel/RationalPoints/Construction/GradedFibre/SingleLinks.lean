import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.ProjectionCovarianceBound
import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.IndependentBits

noncomputable section
namespace GaussianFoundations.Points.Construction.Recording
open Finset Lin.Sub GaussianFoundations.Flag Maass Function
variable {L : Lin} [World L] {n K : ℕ} {C ε η δ : ℝ} {h : HardFlag L C n} {F G : Flag (L.Sub Unit)}

section
variable {P I : Type} [Fintype P] [Fintype I] [DecidableEq I] {Q : Partition L P} (E : Bits I Q)

def Bits.action : Action (L.Sub Unit) (I → ZMod 2) := (signs Unit E.joint).comp (dots Prod.snd)

theorem Bits.action_single (i X) : E.action (Pi.single i 1) X = (op Q fun a => sign (E.bit a i) id).image X := by
  simp [Bits.action, signs_apply, E.sign_snd]
end

theorem Lowers.mid {T : L.Map Unit Unit} (f : Lowers F δ T) (g : Lowers G δ T) : Lowers (mid F G) δ T := fun u => by
  simp only [Recording.mid, Flag.smul_apply _ (inv_pos.2 two_pos)]
  rw [Flag.add_apply _ _ ((u - δ) / _)]
  refine le_glb fun a => (T.image_mono (add_le_sup F G (a := a + δ) (b := (u - δ) / 2⁻¹ - a + δ) (by simp; linarith))).trans ?_
  rw [T.image_sup]; exact sup_le_sup ((f _).trans (by simp)) ((g _).trans (by simp))

namespace Ends
variable (e : Ends h)

theorem good : e.Good h.F := ⟨fun i u => On.compl (e.on_F u) ((e.apart i i).mono_left le_sup_left), fun i T o u => Lin.Map.image_le_iff.2 fun x m => by
  rw [Lin.Map.mem_preimage, hat, op, Lin.Map.sum_apply, ← sum_fiberwise _ fun π : Equiv.Perm _ => π i]
  refine sum_mem fun j _ => ?_
  have := image_pow_le (On.indep (o j) (e.on_F (u - C / √h.R)) (e.apart i j))
  rw [pow_unit] at this
  refine this (Lin.Map.mem_image.2 ⟨_, h.lowers i j u x m, ?_⟩)
  rw [← sum_fn _ fun π (_ : Unit) => h.proj π (x ()), map_sum]
  exact sum_congr rfl (by simp +contextual [h.proj_eq])⟩

theorem involutive {i} {E : Fin h.R → Partition L (ZMod 2)} (o : ∀ j, (E j).In (e.Pair i j)) : Involutive (hat h i fun j => sign (ι := Unit) (E j) id) := fun x => by
  rw [← Lin.Map.comp_apply, ← e.hat_comp fun j => hasMap_sign _ (o j) _]; simp [hat, op, sum_proj]

section
variable {E : Fin h.R → Partition L (ZMod 2)} (o : ∀ j, (E j).In (On (e.B j)))

def rightBits : Bits (Fin h.R) h.partition :=
  ⟨fun π i => E (π i), fun π _ _ n c d => On.indep (o _ c) (o _ d) (e.disjoint (π.injective.ne n)), fun _ i c => e.off (i := i) (On.inr (o _ c))⟩

theorem rightBits_single (i X) : (e.rightBits o).action (Pi.single i 1) X = (hat h i fun j => sign (E j) id).image X := Bits.action_single ..

theorem moves_rightBits [Halves L] (l : ∀ a b, (signs Unit h.partition).moves (bits a b) h.F ≤ η) (a) : (e.rightBits o).action.moves a h.F ≤ 2 * η := by
  convert moves_twist (e.rightBits o).joint (g := fun p j => p.2 (p.1.symm j)) (G := h.F) (fun u j => ?_)
    (.mk' (fun b p => bits a b p.1) (by simp [funext_iff])) (fun b => (Bits.moves_fst _ (bits a b) _).trans_le (l a b)) using 1
  · simp [bits_apply]; rfl
  rw [signs_eq (Q := (e.rightBits o).joint) (s := fun p => p.2 (p.1.symm j)) (Q' := E j) (s' := id)
    fun p => ⟨_, ((e.rightBits o).joint_le p (p.1.symm j)).trans (by simp [rightBits]), rfl⟩]
  refine eq_of_le_of_rk_le ?_ (by simp)
  simpa [pow_unit, signs_apply] using image_pow_le (On.indep (On.inr (hasMap_sign _ (o j) id)) (e.on_F u) (e.apart j j))

theorem hat_comm {i i'} (ne : i ≠ i') {T U : Fin h.R → L.Map Unit Unit} (t : ∀ j, (e.Pair i j).HasMap (T j)) (u : ∀ j, (On (e.B j)).HasMap (U j)) :
    (hat h i T).comp (hat h i' U) = (hat h i' U).comp (hat h i T) := by
  rw [hat, hat, ← op_comp fun _ => e.off (t _), ← op_comp fun _ => e.off (i := i) (On.inr (u _))]
  exact congrArg _ <| funext fun π => Lin.Map.commute_of_indep (On.indep (t _) (u _) ((e.across ..).union_left (e.disjoint (π.injective.ne ne))))

variable {e} in
theorem Good.halve (g : e.Good F) (i') : e.Good ((e.rightBits o).action.halve F (Pi.single i' 1)) := by
  have s (j) := hasMap_sign _ (o j) id
  refine ⟨fun i => In.smul (In.add (fun u => ?_) (g.off i) (isLat_class _) (On.closed _ _)) (isLat_class _) _, fun i T t => Lowers.mid (fun u => ?_) (g.lowers i T t)⟩
  · rw [map_apply, rightBits_single]
    exact (hasMap_op _ (fun π => On.compl (e.on_H π) ((e.apart i i).mono_left le_sup_left)) fun _ => On.compl (s _) (e.across ..)).image (g.off i u)
  obtain ⟨U, t, k⟩ : ∃ U : Fin h.R → L.Map Unit Unit, (∀ j, (e.Pair i j).HasMap (U j)) ∧
      (hat h i T).comp (hat h i' fun j => sign (E j) id) = (hat h i' fun j => sign (E j) id).comp (hat h i U) := by
    obtain rfl | ne := eq_or_ne i i'
    · have u (j) := Class.HasMap.comp (On.inr (s j)) ((t j).comp (On.inr (s j)))
      refine ⟨_, u, ?_⟩
      rw [← e.hat_comp u, ← e.hat_comp fun j => On.inr (s j)]; congr 1; ext; simp
    · exact ⟨T, t, e.hat_comm ne t s⟩
  simp only [map_apply, rightBits_single]
  rw [← Lin.Map.image_comp, k, Lin.Map.image_comp]; exact Lin.Map.image_mono _ (g.lowers i U t u)

end

variable [Halves L] (sw : (Neutral : Class L).HasSwaps) (l : ∀ a b, (signs Unit h.partition).moves (bits a b) h.F ≤ η)
include sw l

theorem exists_good {σ : Type} [Fintype σ] {T : σ → Fin h.R → L.Map Unit Unit} (o : ∀ s j, (On (e.B j)).HasMap (T s j)) (c : Fintype.card σ ≤ K) :
    ∃ F, e.Good F ∧ d2 F h.F ≤ 16 * K * η ∧ ∀ s, ∑ i, lag F (hat h i (T s)) ≤ √h.R * (8 * 8 ^ (K * 4) * η) := by
  have pos : 0 ≤ η := by simpa using l 0 0
  choose p hp eT using fun s j => exists_idempotents sw (e.roomB j) (o s j)
  choose op' pp using hp
  replace pp (s j t x) : p s j t (p s j t x) = p s j t x := congr($(pp s j t) x)
  have k (s : σ × Fin 4) (j) : IsCompl (p s.1 j s.2).range (p s.1 j s.2).ker :=
    .of_eq (bot_unique fun x ⟨a, b⟩ => by obtain ⟨y, -, rfl⟩ := Lin.Map.mem_image.1 a; simpa [pp] using b)
      (top_unique fun x _ => Lin.Sub.mem_sup.2 ⟨p s.1 j s.2 x, by simp, x - p s.1 j s.2 x, by simp [pp]⟩)
  have ek (s j) : projAlong (k s j) = p s.1 j s.2 := Lin.Map.ext (by simp [projAlong_eq_iff, pp])
  have ob (s j) : (bit (k s j)).In (On (e.B j)) := bit_in _ ((op' ..).image (On _).top) ((op' ..).preimage (On _).bot)
  obtain ⟨F, g, d, m⟩ := exists_shared (fun s => (e.rightBits (ob s)).action) (p := e.Good) (fun s s' i j ne X => by
      simp only [rightBits_single, ← Lin.Map.image_comp]
      rw [e.hat_comm ne (fun j => On.inr (hasMap_sign _ (ob s j) id)) fun j => hasMap_sign _ (ob s' j) id])
    (fun _ g s => g.halve (ob s)) e.good (η := 2 * η) (by positivity) (fun s => e.moves_rightBits (ob s) l) univ
  simp only [card_univ, Fintype.card_prod, Fintype.card_fin] at d m
  refine ⟨F, g, by grw [c] at d; push_cast at d; linarith, fun s => ?_⟩
  have a (t i) : lag F (hat h i (p s · t)) ≤ (e.rightBits (ob (s, t))).action.moves (Pi.single i 1) F := by
    refine le_trans ?_ (flagCovariance_le_d2 (e.involutive (i := i) fun j c => On.inr (ob (s, t) j c)) fun _ => e.rightBits_single ..)
    refine (integrates_flagCovarianceLag ..).le (integrates_flagCovarianceLag ..) fun u => ?_
    simp only [excess_image₃]; simp only [excess_eq_rank_sub_rank_inf₂]
    refine sub_le_sub_left (rk_mono fun x m => ⟨m.1, Lin.Map.mem_preimage.2 (Halves.mem ?_)⟩) _
    convert sub_mem (H := (F u).pow Unit) m.1 (Lin.Map.mem_preimage.1 m.2) using 1
    simp [sign_bit, ek (s, t), hat, op, sum_proj, sum_add_distrib]
  have b (t) : ∑ i, lag F (hat h i (p s · t)) ≤ √h.R * (8 ^ (K * 4) * (2 * η)) :=
    (sum_le_sum fun i _ => (a t i).trans (one_mul _).ge).trans <| (Real.sum_mul_le_sqrt_mul_sqrt ..).trans <| by
      grw [m _ (mem_univ _), Real.sqrt_sq (by positivity)]; gcongr <;> simp
  have q (i t t') := (congrArg (lag F) (show (hat h i fun j => p s j t - p s j t') = hat h i (p s · t) - hat h i (p s · t') by
    simp [eq_sub_iff_add_eq, hat, ← op_add])).trans_le (flagCovariance_sub_le ..)
  have := sum_le_sum fun i (_ : i ∈ univ) => (flagCovariance_comp_le ..).trans (add_le_add (q i 2 3) (q i 0 1))
  simp only [← e.hat_comp fun j => On.inr ((op' s j 2).sub (op' s j 3)), sum_add_distrib] at this
  rw [funext (eT s)]; exact this.trans (by linarith [b 0, b 1, b 2, b 3])

variable {e} in
theorem Small.moves_le {Z E : Fin h.R → Fin h.R → L.Sub Unit} {c : ∀ i j, IsCompl (Z i j) (E i j)} (o : ∀ i j, (bit (c i j)).In (e.Pair i j))
    (s : e.Small K ε fun F i => lag F (hat h i fun j => projAlong (c i j))) (pos : 0 ≤ ε) (τ : Action (L.Sub Unit) (Fin h.R → ZMod 2))
    (t : ∀ i X, τ (Pi.single i 1) X = (hat h i fun j => sign (bit (c i j)) id).image X) (a) :
    τ.moves a h.F ≤ √(4 * (C * (K * (8 * 8 ^ (K * 4) * η)) + C ^ 2 * ε)) + 32 * K * η := by
  obtain ⟨σ, _, T, card, oT, s⟩ := s
  obtain ⟨F, g, d, m⟩ := e.exists_good sw l oT card
  have := e.pos
  have : 0 ≤ η := by simpa using l 0 0
  refine (τ.moves_le a _ F).trans (add_le_add (Real.le_sqrt_of_sq_le ?_) (by linarith [d2_comm F h.F]))
  have one (i) : τ.moves (Pi.single i (a i)) F ^ 2 ≤ 4 * (C / √h.R) * lag F (hat h i fun j => projAlong (c i j)) := by
    obtain k | k := bit_cases (a i) <;> rw [k]
    · have := flagCovarianceLag_nonneg F (hat h i fun j => projAlong (c i j)); simp; positivity
    refine (Lowers.d2_sq_le (e.involutive (o i)) (fun _ => t ..) (g.lowers i _ fun j => hasMap_sign _ (o i j) _)).trans ?_
    rw [show (hat h i fun j => sign (bit (c i j)) id) = 1 - ((hat h i fun j => projAlong (c i j)) + hat h i fun j => projAlong (c i j)) by
      simp [eq_sub_iff_add_eq, hat, ← op_add, sign_bit]]
    grw [flagCovariance_sub_le, flagCovariance_add_le, flagCovariance_one]; linarith
  have r : C / √h.R * √h.R ≤ C := by rw [mul_comm_div]; exact mul_le_of_le_one_right e.pos.le (div_self_le_one _)
  rw [← univ_sum_single a]
  calc _ ≤ ∑ i, 4 * (C / √h.R) * (∑ s, lag F (hat h i (T s)) + C / √h.R * ε) :=
        (τ.moves_sum F bits_add_self ..).trans (sum_le_sum fun i _ => (one i).trans (mul_le_mul_of_nonneg_left (s F g i) (by positivity)))
    _ ≤ 4 * (C / √h.R) * (K * (√h.R * (8 * 8 ^ (K * 4) * η)) + √h.R ^ 2 * (C / √h.R * ε)) := by
        rw [← mul_sum, sum_add_distrib, sum_comm]; gcongr _ * (?_ + ?_)
        · exact (sum_le_sum fun s _ => m s).trans (by rw [sum_const, nsmul_eq_mul, card_univ]; gcongr)
        · simp
    _ = 4 * (C / √h.R * √h.R * (K * (8 * 8 ^ (K * 4) * η)) + (C / √h.R * √h.R) ^ 2 * ε) := by ring
    _ ≤ _ := by gcongr

end Ends
end GaussianFoundations.Points.Construction.Recording
