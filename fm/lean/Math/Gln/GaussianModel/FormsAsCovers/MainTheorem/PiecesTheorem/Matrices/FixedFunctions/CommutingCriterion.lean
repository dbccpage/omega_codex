import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.ClosedField
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.SymmetricPacking

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology MulOpposite Matrix

local notation "I" => ℕ × ℕ × ℕ

variable {K F : Type} [OpField K] [OpField F] [Consts K F] {v : ℝ × ℝ} {r : ℝ}

theorem vec_sum {α : I → Type} [∀ q, Fintype (α q)] {s x : ∀ q, α q → F} {ε : I → ℝ} (t : Tendsto ε tripleUltrafilter (𝓝 0)) (l : ∀ᶠ q in tripleUltrafilter, ∑ a, ‖s q a‖ ≤ ε q) :
    vec K (fun q => ∑ a, ev (s q a) * x q a) = 0 := by
  choose y dvd k using fun q => exists_dvd_all .univ (s q)
  exact vec_share (mk₃_eq_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) (l.mono fun q => (k q).trans) t)) fun q => Finset.dvd_sum fun a m => (map_dvd ev (dvd q a m)).mul_right _

theorem Pads.Rk_part (S : Pads K F) (e : I → K) (p : 0 ≤ r) (l : ∀ᶠ q in tripleUltrafilter, S.n q * ‖e q‖ / S.κ q ≤ r) {X : Submodule (Up K)ᵐᵒᵖ (AmbientSpace K F)}
    (h : ∀ x ∈ X, ∃ c : S.Coeffs, S.out (fun q l => ev (e q) * od (corner K (S.κ q)) * c q l) = x) : Rk X ⊥ ≤ .ofReal r := Rk_le_of_finite fun n x m => by
  choose c k using fun b => h _ (m b)
  rw [← funext k]
  refine Rk_vec_le _ p fun ε z => l.mono fun q l => le_trans (Rk.mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun b => ?_)) (Submodule.map_bot _).le)
    ((Rk.map_le (comb K (ev <| S.E q ·)) (Mx.img (diagonal fun _ => ev (e q) * od (corner K (S.κ q)))) ⊥).trans ?_)
  · exact ⟨_, ⟨c b q, rfl⟩, congrArg _ (funext fun _ => by rw [Mx.lin_apply, mulVec_diagonal])⟩
  rw [Mx.Rk_img, Mx.rk_diagonal]
  exact ENNReal.ofReal_le_ofReal (le_add_of_le_of_nonneg (by simpa [(evenEmbedding_apart_oddEmbedding ..).rank_mul, corner_spec.2, div_eq_mul_inv, mul_assoc] using l) z.le)

namespace Thin.Layout
variable {C : Thin K F} (L : C.Layout) {s : I → F} {a b : I → K} {ε : I → ℝ}

theorem Rk_agree (off : ∀ q, Lies (L.A ∪ L.B)ᶜ (s q)) (on : ∀ q, Lies (C.S ∪ (L.A ∪ L.B)ᶜ) (a q) ∧ Lies (C.S ∪ (L.A ∪ L.B)ᶜ) (b q))
    (deg : ∀ q, C.V (shrink q.1 v) * a q = a q ∧ C.V (shrink q.1 v) * b q = b q) (p : 0 ≤ r) (large : ∀ᶠ q in tripleUltrafilter, (q.1 + 1) ^ 2 * (‖C.V (shrink q.1 v)‖ - ‖a q‖) ≤ r)
    (t : Tendsto ε tripleUltrafilter (𝓝 0)) (z : ∀ q, 0 ≤ ε q) (h : ∀ᶠ q in tripleUltrafilter, ∀ j, j = C.seq q.2.1 ∨ j = C.seq q.2.2 →
      ‖s q * (C.pad q.1 j * emb K F (a q)) - C.pad q.1 j * emb K F (b q)‖ ≤ ε q * ‖C.p j‖) : Rk (L.pads.O v) (L.exchange.agree (mk₃ s) (mk₃ s) v) ≤ .ofReal r := by
  have comm (q) {x : K} (o : Lies (L.A ∪ L.B) x) := (Apart.commute ⟨_, (emb K F).lies_iff.2 o, off q⟩).map ev
  have first (c : L.pads.Coeffs) : mk₃ s • L.pads.out (fun q l => ev (a q) * c q l) = L.pads.out fun q l => ev (b q) * c q l := by
    refine (smul_vec ..).trans (vec_eq_vec (.trans (congrArg _ (funext fun q => ?_)) (vec_sum (x := fun q l => emb K F (c q l))
      (s := fun q l => emb K F ((L.u q).inj l) * (s q * (C.pad q.1 (C.seq q.2.2) * emb K F (a q)) - C.pad q.1 (C.seq q.2.2) * emb K F (b q))) t (h.mono fun q h => ?_))))
    · simp only [comb_eq, Finset.mul_sum, ← Finset.sum_sub_distrib, map_mul, map_sub, map_ev, mul_sub, sub_mul, mul_assoc, (comm q ((L.lies_u ..).mono Set.subset_union_left)).left_comm]
    refine (Finset.sum_le_card_nsmul _ _ _ fun _ _ => (Laurent.rank_mul_le_right ..).trans (h _ (.inr rfl))).trans ?_
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; linear_combination mul_le_mul_of_nonneg_left (C.n_mul q).2 (z q)
  have swap {a : I → K} (o : ∀ q, Lies (C.S ∪ (L.A ∪ L.B)ᶜ) (a q)) (e : ∀ q, C.V (shrink q.1 v) * a q = a q) {c : L.pads.Coeffs}
      (k : ∀ q l, od (corner K (C.κ q)) * c q l = c q l) :
      L.pads.Has v (fun q l => ev (a q) * c q l) ∧ L.exchange.Θ (L.pads.out fun q l => ev (a q) * c q l) =
        vec K fun q => ∑ x, ev (emb K F ((L.W q).inj x) * C.g • (C.pad q.1 (C.seq q.2.1) * emb K F (a q))) * comb K (ev <| L.pads.E q ·) (L.twin.swap (L.twin.lift 1 c) q x.1 x.2) := by
    have has : L.pads.Has v fun q l => ev (a q) * c q l := fun q l => by
      rw [Pads.cut, (evenEmbedding_apart_oddEmbedding ..).commute.symm.mul_mul_mul_comm, ← map_mul, k]; exact congrArg (ev · * _) (e q)
    refine ⟨has, (Exchange.Θ_eq (S := L.exchange) ⟨_, _, _, L.twin.hasPair_lift has 1, L.twin.both_lift one_pos _, rfl⟩).trans (congrArg (vec K) (funext fun q => ?_))⟩
    have x (j l) := (Apart.commute ⟨_, L.twin.lies_low q (1, 1) j l, (o q).mono (Set.union_subset (L.left.trans L.disjoint.subset_compl_right) (by simp))⟩).map ev
    have y (l) := (Apart.commute ⟨_, L.twin.lies_E q l, (emb K F).lies_iff.2 (((o q).image C.g).mono (Set.image_subset_iff.2 (Set.union_subset
      (fun t m => L.disjoint.notMem_of_mem_right (L.right ⟨t, m, rfl⟩)) fun t n m => n (.inl (C.fix t (n <| ·.imp (L.left ·) (L.right ·)) ▸ m)))))⟩).map ev
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [smul_mul', ← mul_assoc, map_mul ev _ (C.g • emb K F (a q)), mul_assoc, smul_emb, comb_eq, comb_eq, Finset.mul_sum _ _ (ev (emb K F (C.g • a q)))]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [Twin.swap_apply, Twin.lift, (x ..).left_comm, smul_mul', L.smul_ev ((o q).mono (Set.union_subset_union_left _ Set.subset_union_left)), map_mul (emb K F), map_ev, (y i).left_comm]; rfl
  have second {c : L.pads.Coeffs} (k : ∀ q l, od (corner K (C.κ q)) * c q l = c q l) :
      mk₃ s • L.exchange.Θ (L.pads.out fun q l => ev (a q) * c q l) = L.exchange.Θ (L.pads.out fun q l => ev (b q) * c q l) := by
    rw [(swap (on · |>.1) (deg · |>.1) k).2, (swap (on · |>.2) (deg · |>.2) k).2, smul_vec]
    refine vec_eq_vec (.trans (congrArg _ (funext fun q => ?_)) (vec_sum (x := fun q (x : _ × _) => comb K (ev <| L.pads.E q ·) (L.twin.swap (L.twin.lift 1 c) q x.1 x.2))
      (s := fun q x => emb K F ((L.W q).inj x) * C.g • (s q * (C.pad q.1 (C.seq q.2.1) * emb K F (a q)) - C.pad q.1 (C.seq q.2.1) * emb K F (b q))) t (h.mono fun q h => ?_)))
    · simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, smul_sub, smul_mul' _ (s q), (off q).fixed fun t n => C.fix t (n <| ·.imp (L.left ·) (L.right ·)), map_mul ev, map_sub, mul_sub,
        sub_mul, mul_assoc, (comm q ((L.lies_W ..).1.mono Set.subset_union_right)).left_comm]
    have each {a : K} (o : Lies (C.S ∪ (L.A ∪ L.B)ᶜ) a) := (lying F _).mul_mem ((C.lies_pad q.1 (C.seq q.2.1)).mono Set.subset_union_left) ((emb K F).lies_iff.2 o)
    have ap := L.apart ((Lies.image ((lying F _).sub_mem (mul_mem ((off q).mono Set.subset_union_right) (each (on q).1)) (each (on q).2)) C.g).mono <| Set.image_subset_iff.2 <|
      Set.union_subset (fun t m => .inl (.inr ⟨t, m, rfl⟩)) fun t n => .inr (Set.mem_of_eq_of_mem (C.fix t (n <| ·.imp (L.left ·) (L.right ·))) n)) (C.κ q)
    refine (Finset.sum_le_card_nsmul _ _ ((C.κ q : ℝ)⁻¹ * (ε q * ‖C.p (C.seq q.2.1)‖)) fun x _ => ?_).trans ?_
    · grw [← (L.W q).inj_mul, ← mul_assoc _ _ (L.c _), map_mul, mul_assoc, Laurent.rank_mul_le_right, ((emb K F).apart ap).rank_mul, OpHom.rank_map, (corner_of (L.smul_c _)).2, Laurent.rank_smul, h _ (.inl rfl)]
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]; linear_combination mul_le_mul_of_nonneg_left (C.m_mul q).2 (z q)
  let X (e : I → K) : Submodule (Up K)ᵐᵒᵖ (AmbientSpace K F) := ⟨(L.pads.out.comp (AddMonoidHom.mulLeft fun q _ => ev (e q) * od (corner K (C.κ q)))).range.toAddSubmonoid,
    MulOpposite.forall.2 <| mk₃_surjective.forall.2 <| by
      rintro t _ ⟨c, rfl⟩; exact ⟨fun q => op (t q) • c q, .trans (congrArg L.pads.out (funext₂ fun _ _ => (mul_assoc ..).symm)) (L.pads.op_out ..).symm⟩⟩
  choose w reg using fun q => OpField.regular (a q)
  have le : L.pads.upTo v ≤ X a ⊔ X fun q => (1 - a q * w q) * C.V (shrink q.1 v) := by
    rintro _ ⟨c, has, rfl⟩
    refine Submodule.mem_sup.2 ⟨_, ⟨fun q l => ev (w q * C.V (shrink q.1 v)) * c q l, rfl⟩, _, ⟨c, rfl⟩, (L.pads.out.map_add ..).symm.trans (congrArg _ (funext₂ fun q l => .trans ?_ (has q l)))⟩
    simp only [AddMonoidHom.coe_mulLeft, Pi.add_apply, Pi.mul_apply]
    rw [(evenEmbedding_apart_oddEmbedding ..).commute.symm.mul_mul_mul_comm, ← map_mul, ← mul_assoc _ (od _), ← add_mul, ← add_mul, ← map_add, ← mul_assoc, ← add_mul, add_sub_cancel, one_mul]; rfl
  have mem {x} : x ∈ X a → (x ∈ L.pads.upTo v ∧ mk₃ s • x ∈ L.pads.upTo v) ∧ L.exchange.Θ (mk₃ s • x) = mk₃ s • L.exchange.Θ x := by
    rintro ⟨c, e⟩
    obtain rfl : L.pads.out (fun q l => ev (a q) * (od (corner K (C.κ q)) * c q l)) = x := by simpa only [← mul_assoc] using! e
    have k (q l) : od (corner K (C.κ q)) * (od (corner K (C.κ q)) * c q l) = od (corner K (C.κ q)) * c q l := by rw [← mul_assoc, ← map_mul, corner_spec.1]
    rw [first]; exact ⟨⟨⟨_, (swap (on · |>.1) (deg · |>.1) k).1, rfl⟩, _, (swap (on · |>.2) (deg · |>.2) k).1, rfl⟩, (second k).symm⟩
  have dense : Rk (X a) (X a ⊓ (L.pads.O v ⊓ (L.pads.O v).comap (Yoneda.times K (mk₃ s)))) = 0 := (Rk.self_inf ..).trans <| Rk.inf_eq_zero.2
    ⟨bot_unique ((Rk.mono_left fun _ m => by exact (mem m).1.1).trans (L.pads.dense v).le), bot_unique (((Rk.mono_left fun _ m => by exact (mem m).1.2).trans (Rk.comap_le ..)).trans (L.pads.dense v).le)⟩
  refine (Rk.mono_left ((L.pads.O_le v).trans le)).trans ((Rk.sup_le_add ..).trans (add_le_of_nonpos_of_le (le_trans (Rk.anti_right fun _ m => by exact ⟨m.2.1, m.2.2, (mem m.1).2⟩) dense.le)
    ((Rk.anti_right bot_le).trans (L.pads.Rk_part _ p (large.mono fun q => le_trans ?_) fun _ => id))))
  have k := rk_add_rk_le (y := .of fun _ _ : Unit => 1 - a q * w q) (z := .of fun _ _ : Unit => C.V (shrink q.1 v)) (p := .of fun _ _ : Unit => a q)
    (by ext; simp [mul_apply, (deg q).1, sub_mul, reg])
  simp only [Mx.rk_unit, mul_apply, of_apply, Fintype.sum_unique, (deg q).1, rkOf_field] at k
  rw [mul_div_right_comm]; exact mul_le_mul (C.n_le q) (le_sub_iff_add_le.2 k) (norm_nonneg _) (by positivity)

end FormsAsCovers.Summit.Prime.Yoneda.Thin.Layout
