import Gln.GaussianModel.QuaternionForms.Disc.PowerSeries.SeveralVariables.SecondSubstitution

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology Series DiscSeries
open PowerSeries (X C coeff)
open scoped ENNReal PowerSeries Pointwise MvPowerSeries.WithPiTopology

variable {F E R κ : Type} [VField F] [VField E] [NRing R] [Fintype κ] {c : Const F →ᵣ R} {e : Const F →ᵣ 𝒪 E} {m n : ℕ}

namespace SeriesSpace

variable (T : SeriesSpace F) {a : 𝒪 F} {u : Pair F} {f f' : (𝒪 F)⟦X⟧} {K K' : RIdeal (𝒪 F)⟦X⟧} {i j l l' : Fin n} [VComplete F] [VComplete E]

theorem subst_dvd_iff (h : Colattice (img f)) (d : i ≠ j) : T.subst i (.var j : Arg n e) f ∣ T.subst i (.var j : Arg n e) f' ↔ f ∣ f' := by
  obtain ⟨_, _, _, B⟩ := h
  rw [← mem_img, ← mem_img, (isSubst T (y := .var j) d.symm).mem_iff B, ← B.rem_eq_zero]
  simp [IsSubst.rem_subst, subst_C, map_eq_zero_iff _ (injective_arg T), funext_iff, smul_eq_zero_iff_eq]

theorem subst_regular (h : Colattice (img f)) {y : Arg n e} (o : y.IsSubstitutable₂ i) {z} : T.subst i y f * z = 0 → z = 0 := let ⟨_, _, _, B⟩ := h; (isSubst T o).regular B

theorem levelClosed_subst (h : Colattice (img f)) {y : Arg n e} (o : y.IsSubstitutable₂ i) : LevelClosed (img (T.subst i y f)) :=
  let ⟨_, _, _, B⟩ := h; ((isSubst T o).firm_img_of_isSubst B).levelClosed

namespace IsKernel

variable {T}

set_option linter.unusedSectionVars false in
theorem ideal_eq (h : img f = K) (l : Lies (range (T.frames 0)) f) (y : Arg n c) : T.ideal K i y = img (T.subst i y f) := h ▸ ideal_img T l y

theorem _root_.QuaternionForms.DiscSeries.exists_data (h : T.IsKernel K) : ∃ (f : (𝒪 F)⟦X⟧) (m : ℕ) (p : Fin m → 𝒪 F) (b : Fin m → (𝒪 F)⟦X⟧),
    Lies (range (T.frames 0)) (f, p, b) ∧ img f = K ∧ IsBasisMod C K p b := by
  obtain ⟨f, m, p, b, l, e, B⟩ := h.exists_section
  refine ⟨f, m, _, _, ?_, e, B⟩
  simp only [lies_prod] at l ⊢
  exact ⟨l.1, lies_pi.2 fun m => NHom.lies _ (l.2.1.apply m), lies_pi.2 fun m => NHom.lies _ (l.2.2.apply m)⟩

theorem ideal_eq_push (h : T.IsKernel K) (y : Arg n c) : T.ideal K i y = RIdeal.push (T.subst i y) K := by
  obtain ⟨f, rfl, l⟩ := h.exists_img; rw [ideal_eq rfl l, RIdeal.push_img]

theorem subst_mem (h : T.IsKernel K) (k : f ∈ K) (y : Arg n c) : T.subst i y f ∈ T.ideal K i y := h.ideal_eq_push y ▸ RIdeal.mem_push _ k

theorem ideal_pt (h : T.IsKernel K) (x : Point c) :
    T.ideal K i (.pt x) = RIdeal.push (Series.inVar i) (T.perm i • RIdeal.push x.hom.series K) := by
  obtain ⟨f, rfl, l⟩ := h.exists_img; simp [ideal_eq rfl l, subst_pt]

theorem arg_mem_stab (h : T.IsKernel K) (y w : Arg n c) (o : y ≠ .var i) (k : a ⫫ T.frames i)
    (l : ∀ j, y = .var j ∨ w = .var j → a ⫫ T.frames j) : T.arg w a ∈ RIdeal.stab (T.ideal K i y) := by
  obtain ⟨f, rfl, p⟩ := h.exists_img
  have q : T.perm i • a ⫫ T.frames 0 := by rwa [← smul_apart_smul (g := T.perm i), perm_perm, perm_frames]
  rw [ideal_eq rfl p]
  obtain rfl | d := eq_or_ne w (.var i)
  · have : T.subst i y (T.actOver (𝒪.ofConst F) (T.perm i • a)) = T.arg (.var i : Arg n c) a := by
      rw [subst_apply, actOver_apply, ← map_smul (𝒪.ofConst F).series, T.arg_var]
      refine bind_const T _ fun j e => ?_
      rw [← Act.smul_apply_smul, perm_perm]
      exact Act.apply_apart ((lies_act T _).of_frame (T.frames_apart (by grind))).symm (l j (.inl e))
    rw [RIdeal.mem_stab_img, ← this, ← map_mul]
    exact map_dvd _ (RIdeal.mem_stab_img.1 (h.stable (T.apart_frame_of_zero q)))
  refine Commute.mem_stab ?_
  obtain rfl | e := eq_or_ne w y
  · simpa [subst_C] using (C_apart₁ (p.of_frame q)).comm.map (T.subst i w)
  have (j : Fin n) (e : w ≠ .var j) (k : a ⫫ T.frames j) : T.arg w a ⫫ T.frames j := Act.apply_apart (T.arg_apart fun _ _ => T.frames_apart (by grind)) k
  exact (T.subst_apart (fun j q => (this j (q ▸ e) (l j (.inl q))).symm) ((T.lies_perm p i).of_frame (this i d k)).symm).symm.comm

theorem arg₂_mem_stab (h : T.IsKernel K) (y w w' : Arg n c) (o : y ≠ .var i) (k : u ⫫ T.frames) : T.arg₂ w w' u ∈ RIdeal.stab (T.ideal K i y) :=
  arg₂_mem T (fun w _ p _ => h.arg_mem_stab y w o (T.apart_frames p _) fun _ _ => T.apart_frames p _) k k

theorem _root_.QuaternionForms.DiscSeries.stable [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [CompleteSpace R] [T2Space R] [DiscSeries.Bounded R]
    (k : T.IsKernel (img f)) (l : Lies (range (T.frames 0)) f) (d : i ≠ j) {y w : Arg n c} (s : IsSubst j (T.subst j w)) (o : y ≠ .var i) (o' : w ≠ .var j)
    (t : w ≠ .var i) : Stable i (T.subst i y) (range (T.frames 0)) (T.subst j w f) := by
  obtain ⟨_, _, _, B⟩ := k.lattice
  refine ⟨subst_mem_without T d t f, ?_, fun {a} p => ?_⟩
  · convert isClosed_iInter fun m => (isClosed_singleton (x := 0)).preimage (s.continuous_rem B m)
    ext; simp [s.mem_iff B]
  have {j : Fin n} (d : i ≠ j) := T.perm_apart (T.apart_others_of_lies p) (Fin.val_injective.ne d)
  rw [subst_C, ← ideal_eq rfl l]
  exact k.arg_mem_stab _ _ o' (this d) fun _ _ => this (by grind)

theorem ideal_inf_ideal (h : T.IsKernel K) (k : T.IsKernel K') (g : img f = K) (g' : img f' = K') (l : Lies (range (T.frames 0)) (f, f'))
    (d : i ≠ j) {y w : Arg n e} (o : y.IsSubstitutable₂ i) (o' : w.IsSubstitutable₂ j) (t : w ≠ .var i) :
    T.ideal K i y ⊓ T.ideal K' j w = img (T.subst i y f * T.subst j w f') := by
  subst g g'
  obtain ⟨_, _, _, _, p, -, B⟩ := exists_data h
  rw [lies_prod] at l p
  have s := DiscSeries.stable k l.2 d (isSubst T o') (arg_ne_var o) (arg_ne_var o') t
  rw [ideal_eq rfl l.1, ideal_eq rfl l.2]
  refine le_antisymm (fun z m => ?_) (img_le.2 ⟨mul_mem_img _ _, (isSubst T o).mem_stab s l.1 _ (self_mem_img _)⟩)
  obtain ⟨z, rfl⟩ := mem_img.1 m.1
  exact mem_img.2 (mul_dvd_mul_left _ (mem_img.1 ((isSubst T o).regular_mod B s (QuaternionForms.lies_pair l.1 p.2) m.2)))

theorem levelClosed_ideal (h : T.IsKernel K) {y : Arg n e} (o : y.IsSubstitutable₂ i) : LevelClosed (T.ideal K i y) := by
  obtain ⟨f, rfl, l⟩ := h.exists_img; exact ideal_eq rfl l y ▸ T.levelClosed_subst h.lattice o

theorem levelClosed_sup (h : T.IsKernel K) (k : T.IsKernel K') (d : i ≠ j) {y w : Arg n e} (o : y.IsSubstitutable₂ i) (o' : w.IsSubstitutable₂ j) (t : w ≠ .var i) :
    LevelClosed (T.ideal K i y ⊔ T.ideal K' j w) := by
  obtain ⟨f, _, _, _, p, rfl, B⟩ := exists_data h
  obtain ⟨f', rfl, l⟩ := k.exists_img
  obtain ⟨_, _, _, B'⟩ := k.lattice
  rw [ideal_eq rfl (lies_prod.1 p).1, ideal_eq rfl l]
  exact ((isSubst T o).isStronglyClosed_of_rem_mem B ((isSubst T o').firm_img_of_isSubst B') fun _ =>
    (isSubst T o).mem_sup_iff B (DiscSeries.stable k l d (isSubst T o') (arg_ne_var o) (arg_ne_var o') t) p).levelClosed

theorem ideal_inf (h : T.IsKernel K) (k : T.IsKernel K') {y : Arg n e} (o : y.IsSubstitutable₂ i) (t : ∀ x, y = .pt x → x.depth ≠ ∞) :
    T.ideal (K ⊓ K') i y = T.ideal K i y ⊓ T.ideal K' i y := by
  refine (le_inf (T.ideal_mono inf_le_left ..) (T.ideal_mono inf_le_right ..)).antisymm ?_
  obtain ⟨f, rfl, l⟩ := h.exists_img
  obtain ⟨f', rfl, l'⟩ := k.exists_img
  obtain ⟨_, _, _, B'⟩ := k.lattice
  obtain ⟨_, p, b, B⟩ := k.colattice.colon f
  obtain ⟨g, q, ⟨D, -⟩⟩ := DiscSeries.exists_generator B
  have s := isSubst T o
  rw [ideal_eq rfl l, ideal_eq rfl l']
  rintro z ⟨a, m⟩
  obtain ⟨z, rfl⟩ := mem_img.1 a
  have fg : f * g ∈ img f' := q.le (self_mem_img g)
  have dvd {z} (a : z ∈ img (T.subst i y g)) : T.subst i y (f * g) ∣ T.subst i y f * z := by rw [map_mul]; exact mul_dvd_mul_left _ (mem_img.1 a)
  refine RIdeal.mem_of_dvd ((h.inf k).subst_mem ⟨mul_mem_img _ _, fg⟩ y) (dvd ((s.mem_iff D).2 ?_))
  have : Submodule.comap (Mx.lin (.of fun m l => B'.rem (f * b l) m)) ⊥ ≤ Submodule.comap (Mx.lin (.diagonal p)) ⊥ := fun x e =>
    funext fun m => (Matrix.mulVec_diagonal ..).trans (B.free x (B'.rem_eq_zero.1 (by simpa [Finset.mul_sum, ← mul_assoc, -map_sum, map_sum_C B'.rem_mul] using e)) m)
  have := Mx.push_mono s.base this
  simp only [Mx.push_comap (flat T o t), Mx.push_bot] at this
  have := @this (s.rem D · z) (funext fun r => (s.rem_colon B' D (mem_img.1 fg) r z).symm.trans ((s.mem_iff B').1 m r))
  simpa [funext_iff, Matrix.mulVec_diagonal, s.idem_rem] using this

theorem le_of_ideal_le (h : T.IsKernel K) (k : T.IsKernel K') (d : i ≠ j) (l : T.ideal K i (.var j : Arg n e) ≤ T.ideal K' i (.var j : Arg n e)) :
    K ≤ K' := fun g m => by
  obtain ⟨f, rfl, p⟩ := k.exists_img
  have := l (h.subst_mem m _)
  rwa [ideal_eq rfl p, mem_img, T.subst_dvd_iff k.lattice d, ← mem_img] at this

end IsKernel
end SeriesSpace
end QuaternionForms
