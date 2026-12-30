import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.DensityOfPlaces
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.Triangle.TriangleRule

noncomputable section
namespace QuaternionForms.Global.Export
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Integers MulOpposite Filter Triangle
variable {Λ : Lin} [World Λ] {Θ : Theta Λ} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {L : Type} [CField L] {φ : OpsIn L Λ}
  {α : Translations L Z} {A B C P Q : Profile Z} {k w w' : ℕ} {ε : ℝ} (M : Model N)

namespace Model
variable [Large Λ] (p : φ.PresentsCover N α) {d : Poly₂ (Const L)}

theorem rules_symmetric {d' : Poly₂ (Const L)} (h : Q ⋐ P) (m : d ∈ (M.kernels p).D P w) (r : ∀ n, d n ∈ width _ w')
    (e : ∀ m n, d' m n = M.swap • d n m) : Rk ((Const L)ᵐᵒᵖ ∙ d') ((M.kernels p).D Q.adj w') = 0 := by
  obtain ⟨P', a, h, l⟩ := M.exists_mild h
  obtain ⟨Q', b, l', h⟩ := M.exists_mild h
  replace m := D_anti _ l.le m
  obtain ⟨x, rfl⟩ := exists_pad₂ ((M.mem_D p a r).1 m).1 fun n => r n
  obtain rfl : d' = pad₂ w w' fun q => M.swap • x q.swap := by
    ext1 i; ext1 j; by_cases s : i < w' <;> by_cases t : j < w <;> simp [e, pad₂_apply, pad_apply, s, t]
  have le : (perm M.swap (M.D w' w P')).reindex (.prodComm ..) ≤ M.D w w' Q'.adj := by
    refine ((((mild_adj M b).good _).copy _).le_Γ (M.off_K ..) (Class.reindex _ ((neutral_perm _).2 (neutral_D a ..)))).2 fun ε q =>
      h.thin_left.mono fun β f => (excess_eq_zero₂.2 fun u n => ?_).trans_le (mul_nonneg q.le β.mass_nonneg)
    have := (perm M.swap).mono (D_le M a f.fits) (Lin.Sub.mem_reindex.1 n)
    rw [Hom.map_sup, Lax.map_left, Lax.map_right, ← perm_mul, M.swap_swap, perm_one] at this
    obtain ⟨y, s, z, t, e⟩ := Lin.Sub.mem_sup.1 this
    exact Lin.Sub.mem_sup.2 ⟨z ∘ .swap, by simpa using t, y ∘ .swap, by simpa using s, funext fun q => by simpa [add_comm] using congrFun e q.swap⟩
  refine Rk.eq_zero ((Submodule.span_singleton_le_iff_mem ..).2 (D_anti _ l'.adj.le ((pad₂_mem_D p (mild_adj M b)).2 fun u => le ?_)))
  simpa using (smul_mem_vecs (g := M.swap)).2 ((pad₂_mem_D p a).1 m) u

theorem rules_triangle {j} {u : Poly L} (h : B.FitsInside C P) (m : d ∈ (M.kernels p).D P w) (r : ∀ n, d n ∈ width _ w')
    (kills : Kills ((M.kernels p).K C.adj) w' j) (o : j ⫫ M.swap • M.frame) (e : ∀ n, u n = ∑ m ∈ .range w', j m * d n m) : u ∈ (M.kernels p).K' B := by
  obtain ⟨_, _, _, b, c, l, h⟩ := h.exists_room
  obtain ⟨P', a, l', l⟩ := M.exists_mild l
  obtain ⟨z, m⟩ := (M.mem_D p a r).1 (D_anti _ l.le m)
  refine (M.mem_K' p (k := w) (mem_width.2 fun n l => by simp [e, z n l])).2 fun t => ?_
  obtain ⟨x, s, y, s', sum⟩ := Lin.Sub.mem_sup.1 (D_le M a (h.mono b.le c.le l'.le).fits (m t))
  obtain ⟨π, col, fix⟩ := p.onto.exists_idem (M.field_K w' C.adj)
  have k i : ∑ m : Fin w', j m * π m i = 0 := by
    simpa [Finset.sum_range] using kills (pad w' (π · i)) ((M.mem_K p (pad_mem _)).2 (by simpa using col i)) (pad_mem _)
  have k n : ∑ m : Fin w', φ (j m) (x (m, n)) = 0 := by
    trans ∑ i, φ (∑ m : Fin w', j m * π m i) (x (i, n))
    · simp only [map_sum, map_mul, Op.sum_apply, Op.mul_apply]; rw [Finset.sum_comm]
      simp only [← map_sum, fix _ (Lin.Sub.mem_left.1 s n)]
    · simp [k]
  have ind m : Indep (perm M.swap (M.K w B)) (φ (j m)).graph := On.indep_compl (Frame.image_range ▸ On.image (M.on_K w B) M.swap) <| Op.lies_iff.1 <|
    (apart_frame_iff.1 (o.apart_apply_dependent m)).imp fun _ h => ⟨h.1, h.2.1, fun g k => by rw [← φ.map_smul, h.2.2 g k]⟩
  convert sum_mem (t := .univ) fun (m : Fin w') _ => Op.apply_mem (ind m) (Lin.Sub.mem_right.1 s' m) using 1
  ext n
  simp [e, Finset.sum_range, show ∀ m : Fin w', φ (d n m) t = x (m, n) + y (m, n) from fun m => (congrFun sum (m, n)).symm, Finset.sum_add_distrib, k]

theorem rules_binomial {u} (h : B.FitsInside C P) (m : u ∈ box ((M.kernels p).lat P w) (entPart ((M.kernels p).K A))) (e : 0 < ε) :
    Nearly ε (.span _ {u}) (entSpan ((M.kernels p).D B w) ⊔ box ⊤ (entPart ((M.kernels p).K (A + C)))) := by
  have z n : w ≤ n → u n = 0 := row_zero m fun _ h => ofEnt_mem.1 h.2
  obtain rfl | pos := w.eq_zero_or_pos
  · exact ⟨0, 0, by simp [e.le], by simp [show u = 0 from funext fun n => z n n.zero_le]⟩
  obtain ⟨δ, q, small⟩ : ∃ δ > 0, w * (3 * δ) + δ = min ε 1 := ⟨min ε 1 / (w * 3 + 1), by positivity, by field_simp⟩
  obtain ⟨_, _, _, b, c, l, h⟩ := h.exists_room
  obtain ⟨P', mP, l', l⟩ := M.exists_mild l
  obtain ⟨B', mB, b, b'⟩ := M.exists_mild b
  obtain ⟨A₁, m₁, l₁, r₁⟩ := exists_mild_le M A q
  obtain ⟨A₂, m₂, l₂, r₂⟩ := exists_mild_le M (A₁ + C) q
  obtain ⟨A₃, m₃, l₃, r₃⟩ := exists_mild_ge M (A + C) q
  have le : A₂ ≤ A₃ := by grw [l₂, l₁, l₃.le]
  obtain ⟨k, t, r⟩ := ((tower (far M) m₁ m₂ m₃.profile C.isOpenProfile.profile mP mB l₂ (fits M (h.mono b'.le c.le l'.le).fits) pos q).and
    (eventually_all.2 fun n : Fin w => eventually_width (u n))).exists
  obtain ⟨x, rfl⟩ := exists_pad₂ z r
  have tame {P} (m : M.Mild P) : M.tame ((M.K k P).left (Fin w)) := Class.left _ (m.good k).tame
  have n := (M.good_neutral (neutral_D mB k w)).tame
  have U := Rel.sup (Rel.inf (rel_outer M k w P') (rel_inner M k w A₁)) (Rel.sup (mB.rel_D k w) (rel_inner M k w A₂))
  refine nearly_map (M.nearly p (mB.rel_D k w) (rel_inner M k w A₃) n (tame m₃)
    (Tame.field (Class.sup _ (Class.inf _ (Class.right _ ((mP.good w).copy M.swap).tame) (tame m₁)) (Class.sup _ n (tame m₂))))
    (le_sup_of_le_right (by gcongr; exact M.K_anti k le)) (min_le_right ε 1) fun v => ?_) (min_le_left ..) (pad₂ k w) ?_ (sup_le ?_ ?_)
  · refine (Rel.rk_eq U).trans_le ((t v).trans (add_le_add le_rfl ?_))
    simp only [mass_coe, ← small, Profile.mass_add] at r₂ r₃ ⊢
    gcongr
    · exact sub_nonneg.2 (Profile.mass_mono le)
    · simp
    · linarith
  · rw [pad₂_mem_box] at m
    exact (Submodule.span_singleton_le_iff_mem ..).2 ⟨x, fun t => SetLike.le_def.1 (le_sup_left (α := Λ.Sub (Fin k × Fin w))) <| Lin.Sub.mem_inf.2 ⟨Lin.Sub.mem_right.2 fun i => (pad_mem_lat p).1 (lat_anti _ l.le (m.1 i)) t,
      Lin.Sub.mem_left.2 fun i => M.K_anti k l₁ ((pad_mem_K p).1 (m.2 i) t)⟩, rfl⟩
  · refine fun y m => Submodule.mem_sup_left (Submodule.span_mono ?_ (pad₂_mem_entSpan p mB m))
    exact fun _ ⟨d, a, e⟩ => ⟨d, D_anti _ b.le a, e⟩
  · exact fun y m => Submodule.mem_sup_right (pad₂_mem_box.2 ⟨by simp, fun i => (pad_mem_K p).2 fun t => M.K_anti k l₃.le (Lin.Sub.mem_left.1 (m t) i)⟩)

end Model
end QuaternionForms.Global.Export
