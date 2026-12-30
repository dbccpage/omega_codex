import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.Triangle.TriangleRule

noncomputable section
namespace QuaternionForms.Global.Export.Jets
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Integers Lin.Sub Filter Topology Model
open Set (range)
open Triangle (coe_adj mild_adj)
variable {Λ : Lin} [World Λ] {Θ : Theta Λ} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {ι κ : Type} [Finite ι] [Finite κ] {X : Λ.Sub ι}
  {k w : ℕ} {P : Profile Z} {M : Model N} {S : Λ.Sub (Fin k × ι)}

theorem values_D [Large Λ] {Q} (m : M.Mild P) (h : Q ⋐ P) (k w) :
    M.Values ((perm M.swap (M.D k w P.adj)).reindex (.prodComm ..)) (perm M.swap (M.K k Q)) := fun ε e =>
  h.adj.thin_left.mono fun β f => (excess_eq_zero₂.2 (by
    grw [Triangle.D_le M (mild_adj M m) f.fits]
    rw [Hom.map_sup, Lax.map_left, Lax.map_right, ← perm_mul, M.swap_swap, perm_one, reindex_sup, sup_comm]
    exact sup_le_sup (fun _ => by simp) fun _ => by simp)).trans_le (mul_nonneg e.le β.mass_nonneg)

def exchange (α β γ : Type) : α × β × γ ≃ β × α × γ := ⟨fun x => (x.2.1, x.1, x.2.2), fun x => (x.2.1, x.1, x.2.2), fun _ => rfl, fun _ => rfl⟩

theorem values_inter {X : κ → Λ.Sub ι} (h : ∀ a, M.Values S (X a)) (o : ∀ a, M.Off (X a)) : M.Values S (inter X) :=
  (Finset.inf_induction (p := fun X => M.Values S X ∧ M.Off X) ⟨.of_le (by simp), by simp⟩
    (fun _ h _ k => ⟨h.1.inf k.1 h.2 k.2, Class.inf _ h.2 k.2⟩) fun a _ => ⟨h a, o a⟩).1

variable (κ) in
theorem values_left (h : M.Values S X) (o : M.Off X) : M.Values ((S.left κ).reindex (.prodAssoc ..)) (X.left κ) :=
  values_inter (fun a => (h.comap o _).mono (fun x m => by simp at m ⊢; exact m a) le_rfl) fun _ => Class.comap _ o

variable (κ) in
theorem values_right (h : M.Values S X) (o : M.Off X) : M.Values ((S.right κ).reindex (exchange ..)) (X.right κ) :=
  values_inter (fun a => (h.comap o _).mono (fun x m => by simp at m ⊢; exact m a) le_rfl) fun _ => Class.comap _ o

theorem h0_sup_le {K : Λ.Sub κ} (b : Bdl K) (x : Bdl X) (i : Indep K X) (k : ℕ) :
    h0 ⊥ (K.left ι ⊔ X.right κ) k ≤ Nat.card ι * h0 ⊥ K k + rk X * (ht K + k * (Nat.card κ - rk K)) := by
  have s : IsSubbundlePair (K.left ι) (K.left ι ⊔ X.right κ) := ⟨by in_class, by in_class, le_sup_left⟩
  have p := adds_tens_sub (isSubbundlePair_top b) x
  have q := (p.alike (alike_of_sup_inf p.isSubbundlePair_tensor s (by simp [sup_comm]) (by simp [tens, inf_comm]) (by
    have := (adds_tens_quot b x).ht_eq
    rw [p.ht_eq, ht_left b]; simp at this ⊢; linarith))).symm.h0_le (slopesLe_bot X) k
  have l := (alike_left ι (isSubbundlePair_bot b)).h0_eq k
  rw [zero_add, h0_top b k.cast_nonneg, rk_bot, sub_zero] at q; rw [left_bot] at l
  linarith [h0_subadd (isSubbundlePair_bot s.1) s k]

theorem ht_adj (m : M.Mild P) : ∃ C, ∀ᶠ w in atTop, ht (M.K w P.adj) ≤ w * P.mass + C := by
  refine ⟨M.curve.square.E P.adj, (tendsto_natCast_atTop_atTop.eventually_gt_atTop P.adj.mass).mono fun w l => ?_⟩
  obtain ⟨U, i, j⟩ := M.rel_K w P.adj
  have b := M.span.j.bdl_iff.1 (j ▸ ((mild_adj M m).good w).bdl)
  have e := M.curve.ht_K_eq_energy (mild_adj M m) (P.adj.mass_eq ▸ l) le_rfl
  have c : GaussianFoundations.Rules.comass P.adj = P.mass := by rw [coe_adj, GaussianFoundations.Rules.comass_adj, P.mass_eq]; rfl
  rw [Sections.T_self, inf_top_eq, ← i, M.span.i.ht_eq b, ← M.span.j.ht_eq b, j, c, GaussianFoundations.Rules.mass, ← P.adj.mass_eq] at e
  nlinarith [P.mass_nonneg, P.adj.mass_nonneg]

theorem mul_exc_le_rk_mul_ht_add [Large Λ] (h : M.Values S X) (n : Neutral S) (b : Bdl X) (o : M.Off X) (o' : M.Off (perm M.swap X)) (s : M.Off (perm M.swap S))
    {Q} (m : M.Mild P) (i : Q ⋐ P) (q : M.Mild Q) (w : ℕ) : w * exc S ((M.K k Q).left ι) ≤ rk X * (ht (M.K w P.adj) + k * P.adj.mass) := by
  have g := ((mild_adj M m).good w).copy M.swap
  have d : M.IsSections (M.D k w P.adj) _ := g.sections (M.off_K ..) k
  have := d.neutral; have := g.bdl; have := M.off_K w P.adj; have := M.off_K k Q; have := ((q.good k).copy M.swap).bdl
  have := ((neutral_perm M.swap).2 n).1
  have u := (((values_left ι d.values (M.off_K ..)).mono le_rfl le_sup_left).sup ((values_right (Fin w) h o).mono le_rfl le_sup_right)).rk_le
    (by in_class) (by in_class) (by in_class)
  have u' := h0_sup_le g.bdl b (by simpa [← perm_mul, M.swap_swap] using (On.indep_compl (M.on_K w P.adj) o').perm M.swap) k
  set G := ((M.D k w P.adj).left ι).reindex (.prodAssoc ..)
  set H := (S.right (Fin w)).reindex (exchange ..)
  have v : M.Values (perm M.swap ((G ⊓ H).reindex (exchange ..))) (perm M.swap S ⊓ (perm M.swap (M.K k Q)).left ι) :=
    .inf (.of_le fun x m => by simp [H, exchange] at m ⊢; exact m.2)
      ((values_left ι (values_D m i k w) (M.off_K ..)).mono (fun x h => by simp [G, exchange] at h ⊢; exact h.1) le_rfl) s (by in_class)
  have l := (v.rk_le ((neutral_perm _).2 (by unfold G H; in_class)) (by in_class) (by in_class)).trans (h0_bot_le (by in_class) w.cast_nonneg)
  have r := rk_sup_add_inf G H
  have rG : Nat.card ι * h0 ⊥ (perm M.swap (M.K w P.adj)) k ≤ rk G := by grw [d.rank]; simp [G]
  have rH : rk H = w * rk S := by simp [H]
  have c : (w : ℝ) - rk (M.K w P.adj) ≤ P.adj.mass := by rw [M.rk_K]; linarith [le_max_left (w - P.adj.mass) 0]
  rw [← Lax.map_left, ← Hom.map_inf, Emb.rk_eq, Emb.rk_eq, rk_reindex] at l
  rw [ht_perm _ ((mild_adj M m).good w).bdl, Emb.rk_eq, Nat.card_fin] at u'
  rw [excess_eq_rank_sub_rank_inf₂]; linarith [mul_le_mul_of_nonneg_left c (mul_nonneg (rk_nonneg X) k.cast_nonneg)]

variable (M) in
theorem exists_off {T : Set Site} (c : T.Countable) : ∃ g : 𝔖, g • M.frame = M.frame ∧ (∀ s ∈ range M.frame, g s = s) ∧
    M.swap '' (g '' T) ⊆ (range M.frame)ᶜ := by
  obtain ⟨g, f, d⟩ := GaussianFoundations.exists_copy (Set.countable_range M.frame) (c.mono (Set.sdiff_subset (t := range M.frame)))
    (Set.countable_range (M.swap • M.frame)) Set.disjoint_sdiff_right
  refine ⟨g, by ext i; exact f _ ⟨i, rfl⟩, f, ?_⟩
  rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩ ⟨i, e⟩
  have : g s ∈ range (M.swap • M.frame) := ⟨i, (congrArg M.swap e).trans (DFunLike.congr_fun M.swap_swap _)⟩
  by_cases h : s ∈ range M.frame
  · exact Frame.lies_iff.1 (Frame.apart_iff.1 M.apart) (f s h ▸ this) h
  · exact d.notMem_of_mem_left this ⟨s, ⟨m, h⟩, rfl⟩

theorem excess_le_rank_mul_mass [Large Λ] (h : M.Values S X) (n : Neutral S) (b : Bdl X) (o : M.Off X) (P) : exc S ((M.K k P).left ι) ≤ rk X * P.mass := by
  obtain ⟨T, c, s, x⟩ := Site.exists_large ((eventually_on S).and (eventually_on X))
  obtain ⟨g, e, f, t⟩ := exists_off M c
  have := rk_nonneg X
  have mild {P Q} (m : M.Mild P) (i : Q ⋐ P) (q : M.Mild Q) : exc S ((M.K k Q).left ι) ≤ rk X * P.mass := by
    obtain ⟨C, u⟩ := ht_adj m
    refine sub_nonpos.1 (ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (rk X * (C + k * P.adj.mass))) ?_)
    filter_upwards [u, eventually_gt_atTop 0] with w u p
    have := mul_exc_le_rk_mul_ht_add (h.copy e) (by simpa) (by simpa)
      (by simpa [Set.image_compl_eq g.bijective, Site.image_of_fix f] using On.image o g)
      (On.mono (On.image (On.image x _) _) t) (On.mono (On.image (On.image s _) _) t) m i q w
    rw [← On.fixed (M.on_K k Q) f, ← Lax.map_left, Emb.excess_hom_eq, Emb.rk_eq] at this
    grw [u] at this
    rw [le_div_iff₀ (by simpa)]; linarith
  refine ge_of_tendsto (x := 𝓝[>] P.mass) ((continuous_const_mul _).continuousWithinAt) (eventually_nhdsWithin_of_forall fun r l => ?_)
  obtain ⟨Q, i, l⟩ := P.exists_mass_outside l
  obtain ⟨A, m, i, j⟩ := M.exists_mild i
  obtain ⟨B, m', j, j'⟩ := M.exists_mild j
  grw [← l, ← j'.le, ← mild m' j m, ← M.K_anti k i.le]

variable (M) in
theorem rank_mul_mass_le_excess (n : Neutral S) (P : Profile Z) : rk S * P.mass ≤ (k + P.mass) * exc S ((M.K k P).left ι) := by
  have key (m : ℕ) : ∃ Q : Profile Z, Q.mass = m * P.mass ∧ exc S ((M.K k Q).left ι) ≤ m * exc S ((M.K k P).left ι) := by
    induction m with
    | zero => exact ⟨0, by simp [exc, show M.K k 0 = ⊤ from eq_of_le_of_rk_le le_top (by simp [M.rk_K])]⟩
    | succ m i =>
      obtain ⟨Q, e, l⟩ := i
      obtain ⟨u, d⟩ := Cross.exists_shift_disjoint P.isOpenProfile.profile Q.isOpenProfile.profile
      have d : Q ⊓ P.shift u = 0 := DFunLike.coe_injective d
      have t := (N.act u).exc_apply_apply (N.act.constants_le n) (Class.left _ (M.field_K k P))
      rw [N.act.const u n, PHom.map_left _ (M.field_K k P), M.act_K] at t
      refine ⟨Q ⊔ P.shift u, by simpa [d, e, add_mul] using Q.mass_sup_add_inf (P.shift u), ?_⟩
      grw [M.K_sup, left_inf, excess_inf_le₂, l, t]; simp [add_mul]
  obtain z | p := P.mass_nonneg.eq_or_lt'
  · simpa [z] using mul_nonneg k.cast_nonneg (exc_nonneg ..)
  obtain ⟨Q, e, l⟩ := key ⌈k / P.mass⌉₊
  have b : M.K k Q = ⊥ := rk_eq_zero.1 (by simpa [M.rk_K, e, ← div_le_iff₀ p] using Nat.le_ceil _)
  rw [b, left_bot, excess_bot₂] at l
  have := exc_nonneg S ((M.K k P).left ι)
  grw [l, Nat.ceil_lt_add_one (by positivity)]
  apply le_of_eq; field_simp

end QuaternionForms.Global.Export.Jets
