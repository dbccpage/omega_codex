import Gln.GaussianModel.MaassForms.Curve.Values.Ample

noncomputable section

namespace Maass.Values

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function Curve

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ]
  {C : Curve Ω G P} {T T' : Frame Ω G P} {D E : Divisor G P} {α ψ : Profile G} {A B S X Y : Ω.Sub ι} {w w' ε : ℝ} {x y : P}

def conj (g : G) (α : Profile G) : Profile G := (g • α).about g⁻¹

theorem conj_conj (g : G) (α : Profile G) : conj g (conj g⁻¹ α) = α := by ext; simp [conj, mul_assoc]

theorem tendsto_conj (g : G) : Tendsto (conj g) (thin G) (thin G) := fun s h => by
  obtain ⟨V, n, δ, d, h⟩ := eventually_thin.1 h
  refine eventually_thin.2 ⟨_, (Continuous.tendsto' (f := fun u => g * u * g⁻¹) (by fun_prop) 1 1 (by simp)) n, δ, d, fun α z a b =>
    h _ (Divisor.mass_pos.1 (by simpa [conj] using Divisor.mass_pos.2 z)) (fun u m => ?_) (by simp [conj, b])⟩
  simpa using a (a := g⁻¹ * (u * g)) (by simpa [conj] using m)

variable [IsRich Ω] (v : C.Var)

theorem val_pt (a : v.field A) : val v v.pt A = A :=
  (IsVal.eq (p := (PartialFieldEmb.refl v.field).toPPoint) ⟨⟨v.const_le, fun _ => rfl⟩, fun _ _ _ => rfl⟩ a).symm

theorem val_mem (y) (a : v.field A) : v.adjoin y (val v y A) := Counts.mem (counts v y) (isVal v y) a

theorem val_block (y) {T : ι → Frame Ω G P} (m : ∀ i, T i ∈ v.frames) (ψ) : val v y (Frame.block T ψ v.pt) = Frame.block T ψ y := by
  simp only [Frame.block, (val v y).map_pi fun i => v.field_K (m i) (ψ i), (isVal v y).2 _ (m _)]

theorem generic_iff : v.Generic y ↔ ∀ (ι : Type) [Finite ι] (A B : Ω.Sub ι), v.field A → v.field B → exc (val v y A) (val v y B) = exc A B := by
  refine ⟨fun h ι _ A B a b => ?_, fun h ι _ T ψ X m c => ?_⟩
  · obtain ⟨σ, f, k⟩ := v.exists_emb h
    have s : IsVal v y σ.toPPoint := ⟨⟨v.const_le, f⟩, k⟩
    rw [← s.eq a, ← s.eq b]; exact σ.exc_apply_apply a b
  · rw [← val_block v y m, ← (isVal v y).1.eq c, h _ (Frame.block T ψ v.pt) _ (v.field.pi fun i => v.field_K (m i) _) (v.const_le c), (isVal v y).1.eq c]
    exact v.generic ι T ψ X m c

theorem val_val {u : C.Var} (l : v.Le u.toGround) (g : G) (y) (a : v.field A) : val u y (val v (g • u.pt) A) = val v (g • y) A := by
  have k : v.adjoin (g • u.pt) ≤ u.field := (v.adjoin_smul g _).trans_le <| v.adjoin_le.2 ⟨l.const.trans u.const_le, fun T m => u.field_K (l.frames m)⟩
  refine IsVal.eq (p := (val u y).comp (val v (g • u.pt)) fun _ _ _ a => k (val_mem v _ a)) ⟨⟨v.const_le, fun c => ?_⟩, fun T m ψ => ?_⟩ a
  · rw [PPoint.comp_apply, (isVal v _).1.eq c, (isVal u y).1.eq (l.const c)]
  · rw [PPoint.comp_apply, (isVal v _).2 T m, ← ψ.about_about, (isVal u y).2 T (l.frames m), ψ.about_about]

theorem generic_enlarge_iff {F : C.Ground} (l : v.Le F) :
    F.Generic y ↔ ∀ (ι : Type) [Finite ι] (A X : Ω.Sub ι), v.Subbundle₃ A → F.const X → exc (val v y A) X = supremumExcess v A X := by
  refine ⟨fun h ι _ A X a c => tendsto_nhds_unique ?_ (tendsto_farExc v a.1 X), fun h ι _ T ψ X m c => ?_⟩
  · let u : C.Var := ⟨F, y, h⟩
    have e (z) : val u z (val v y A) = val v z A := by simpa using val_val v (u := u) l 1 z a.1
    simpa only [e, (isVal u _).1.eq c] using tendsto_excess₂ u ((le_sup_right.trans (adjoin_enlarge l y).ge) (val_mem v y a.1)) (u.const_le c)
  obtain ⟨b⟩ := exists_big C
  let K (q) := b.σ v (kernels v.toGround v.pt q)
  let k := (b.e.ground F).const
  let p := (val b.u (b.e.pt y)).restrict (N := k.adjoin K) fun _ _ _ _ => b.field _
  have f : p.Fixes k := ⟨k.le_adjoin K, fun c => (isVal b.u _).1.eq ((b.le F).const c)⟩
  have g : BecomeGeneric (far G P) fun _ => p := by
    refine TendsToType.becomeGeneric (A := K) ?_ fun _ => f.extends
    rintro I _ s q _ ⟨X, c, rfl⟩
    have a : v.Subbundle₃ (blockOf (kernels v.toGround v.pt) s q) := v.Subbundle₃.sigma fun i => (v.subbundle_perm _).2 (v.subbundle_kernel (q i).1.2 _)
    have e : b.σ v _ = blockOf K s q := (b.σ v).toPPoint.map_blockOf (A := kernels v.toGround v.pt) (fun q => v.field_K q.1.2 _) s q
    have := h _ _ X a c
    rw [b.supremumExcess_eq a.1, ← b.e.emb.excess_hom_eq, ← b.val_eq a.1, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, PSpec.rk_eq _ (b.field _), sub_right_inj, e,
      PPoint.map_blockOf _ fun _ => b.field _] at this
    exact tendsto_const_nhds_iff.2 this
  have z : k.adjoin K (Frame.block (b.e.frame ∘ T) ψ b.u.pt) := by
    obtain ⟨U, u, e, -⟩ := v.exists_frame 1 Set.countable_empty
    exact Class.pi _ fun i => over_of_frame (b.e.frame_mem (l.frames u)) (by simp [b.e.width_eq u.1, e]) f.le
      (fun ψ => b.σ_K u ψ ▸ k.adjoin_self K (⟨U, u⟩, ψ)) (b.e.frame_mem (m i)) _
  have e (y) : exc (val b.u (b.e.pt y) (Frame.block (b.e.frame ∘ T) ψ b.u.pt)) (val b.u (b.e.pt y) (b.e.emb X)) = exc (Frame.block T ψ y) X := by
    rw [val_block b.u _ (T := b.e.frame ∘ T) fun i => b.mem (m i).1, (isVal b.u _).1.eq (b.const X), ← b.e.emb.excess_hom_eq]
    simp [Frame.block, b.e.K_about (m _).1]
  rw [← e y]
  erw [tendsto_const_nhds_iff.1 (g.tendsto_excess₂ (.self z) (.self (f.le ⟨X, c, rfl⟩)))]
  exact ((tendsto_excess₂ b.u (b.field _) (b.field _)).comp b.tendsto).congr e

theorem field_tr (g : G) (a : v.field A) : v.field (val v (g • v.pt) A) := (v.adjoin_smul g v.pt).le (val_mem v _ a)

theorem dist_val_smul (a : v.field A) (p : 0 < ε) : ∀ᶠ g : G in 𝓝 1, ∀ y, dist (val v (g • y) A) (val v y A) ≤ ε := by
  have k (F) (e : F = v.const.adjoin (kernels v.toGround v.pt)) (p : G → PPoint F Ω) (f : ∀ g, (p g).Fixes v.const)
      (k : ∀ g q, p g (kernels v.toGround v.pt q) = kernels v.toGround (g • v.pt) q) : F A → Tendsto (p · A) (𝓝 1) (𝓝 A) := by
    subst e
    exact PPoint.tendsto_adjoin p (.refl _) (fun g _ _ _ => (f g).eq) fun q => by simpa [k] using (q.1.1.continuous_K q.2 v.pt).tendsto 1
  filter_upwards [Metric.tendsto_nhds.1 (k v.field (adjoin_eq ..) (fun g => val v (g • v.pt)) (fun _ => (isVal v _).1)
    (fun _ q => (isVal v _).2 _ q.1.2 _) a) ε p] with g h y
  grw [← val_val v (.refl _) g y a, (val v y).dist_le (field_tr v g a) a, h]

theorem continuous_val (a : v.field A) (y : P) : Continuous fun g : G => val v (g • y) A :=
  continuous_iff_continuousAt.2 fun g => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ p =>
    (((continuous_mul_const g⁻¹).tendsto' g 1 (mul_inv_cancel g)).eventually (dist_val_smul v a p)).mono fun _ h => by simpa [mul_smul] using h (g • y)

theorem Γ_translate (g : G) (m : T ∈ v.frames) (a : v.dom T A) : v.Γ (T.translate g) (val v (g • v.pt) A) = v.Γ T A := by
  unfold Var.Γ; congr 1; ext S
  refine and_congr_right fun c => and_congr (by simp) ?_
  have e (α : Profile G) : (T.translate g).jets (α.about v.pt) S (val v (g • v.pt) A) / α.mass = T.jets ((conj g α).about v.pt) S A / (conj g α).mass := by
    rw [Frame.jets.eq_1 T, ← (generic_iff v).1 (v.generic.smul g) _ _ _ (v.const_le c) (field_mark v m a.1 _), (isVal v _).1.eq c, (isVal v _).mark m a]
    simp [Frame.jets, Frame.mark, conj, Divisor.about_about, Divisor.translate_about]
  simp only [e]
  exact ⟨fun h => by simpa only [comp_def, conj_conj] using h.comp (tendsto_conj g⁻¹), fun h => h.comp (tendsto_conj g)⟩

theorem h0_tr (g : G) (a : v.field A) : v.h0 (val v (g • v.pt) A) = v.h0 A := funext fun w => by
  obtain ⟨T, m, rfl, o, -⟩ := exists_off v.toGround w A A
  refine mul_left_cancel₀ T.unit_pos.ne' ((v.rk_Γ (Ground.translate_mem m g) ⟨field_tr v g a, PPoint.on _ a o⟩).symm.trans ?_)
  rw [Γ_translate v g m ⟨a, o⟩, v.rk_Γ m ⟨a, o⟩]

theorem smul_pt {g : G} (h : g • v.pt = v.pt) (y : P) : g • y = y := by
  have k {V : Set G} (n : V ∈ 𝓝 1) : ∃ u ∈ V, u • y = g • y := by
    obtain ⟨ψ, one, s, -⟩ := exists_profile_nhds n
    obtain ⟨T, m, w, -⟩ := v.exists_frame (ψ.about y ⊔ ψ.about (g • y)).mass Set.countable_empty
    have e := val_val v (.refl _) g y (v.field_K m ψ)
    simp only [h, (isVal v _).2 T m] at e
    have z := T.K_eq_bot.2 w.le
    rw [T.K_sup, ← e, inf_idem, T.K_eq_bot, w, ← sub_nonpos, ← Divisor.mass_sub le_sup_left, (Divisor.mass_nonneg _).ge_iff_eq',
      Divisor.mass_eq_zero, tsub_eq_zero_iff_le] at z
    obtain ⟨u, p, e⟩ := Divisor.about_pos.1 ((one_pos.trans_eq one.self_of_nhds.symm).trans_le ((ψ.le_about 1 _).trans (le_sup_right.trans z _)))
    exact ⟨u, s p.ne', by simpa using e⟩
  obtain ⟨V, n, i⟩ := exists_injOn_smul G P
  obtain ⟨u, m, e⟩ := k n
  by_contra z
  obtain ⟨u', m', e'⟩ := k (inter_mem n (compl_singleton_mem_nhds (x := u) (by rintro rfl; simp [← e] at z)))
  exact m'.2 (i y m'.1 m (e'.trans e.symm))

end Maass.Values
