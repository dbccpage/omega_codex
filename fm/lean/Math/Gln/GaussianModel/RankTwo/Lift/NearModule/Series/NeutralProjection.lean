import Gln.GaussianModel.RankTwo.Lift.NearModule.Series.NeutralSubspaces
import Gln.GaussianModel.MaassForms.RichFields.Cancellation

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Heights

variable {Ω E : Lin} [Tensor E] {κ α : Type} [Finite κ] [Fintype α] {A T : Set Site} {G V : E.Sub Unit} {θ : ℝ} {n : ℕ}

theorem excess_sup_of_disjoint {L : Lin} [Ranked L] (x : Spec E L) {P G X Y : E.Sub κ} (d : Disjoint (x P) (x G)) (a : X ≤ P) (b : Y ≤ P) :
    exc (x (X ⊔ G)) (x (Y ⊔ G)) = exc (x X) (x Y) := by
  have e {X} (a : X ≤ P) : x (X ⊔ G) = x X ⊔ x G :=
    x.map_inf_iff.1 ((Lax.inf_le ..).antisymm ((d.mono_left (x.mono a)).le_bot.trans bot_le))
  have r {Z} (a : Z ≤ x P) : rk (Z ⊔ x G) = rk Z + rk (x G) := by simpa [(d.mono_left a).eq_bot] using rk_sup_add_inf Z (x G)
  rw [e a, e b, exc, exc, ← sup_sup_distrib_right, r (x.mono b), r (sup_le (x.mono a) (x.mono b))]; ring

theorem down_kernels (c : Cancel T G ⊤) (X : α → E.Sub Unit) : c.down (kernels X) = kernels fun k => c.down (X k) := by
  have e : kernels X ⊔ G.pow _ = kernels fun k => X k ⊔ G := by
    simp only [kernels, pi_sup, reindex_sup]; congr; ext; simp [Unique.forall_iff]
  ext; rw [c.mem_down, e]; simpa [kernels, c.mem_down] using forall_comm

variable [Complete E]

theorem exists_cancel_eq {k : SubField E} (h : k.Rich) (g : k G) (big : 1 ≤ n * (1 - rk G)) (cT : T.Countable) (o : On T G) (cA : A.Countable) :
    ∃ c : Cancel T G ⊤, c.n = n ∧ c.In k.toClass ∧ Disjoint c.new A := by
  obtain ⟨U, u, -, z, s, r⟩ := h.exists_compl_in (Nullstellensatz.Constants.le_baseConstantPart g) k.top
  rw [inf_top_eq] at s
  replace big : 1 ≤ n * rk U := by simpa [r, exc] using big
  obtain ⟨R, cR, oU⟩ := exists_on U
  obtain ⟨Q, q, f, rQ⟩ := h.ample.exists_rk (cT.union cR) (t := (n * rk U)⁻¹) (by positivity) (inv_le_one_of_one_le₀ big)
  have i : Indep U Q := On.indep_compl (On.inr oU) f
  obtain ⟨ψ, m, ker, ran⟩ := h.exists_map (E := (⊥ : E.Sub Unit)) (F := (U ⊓ Q).pow (Fin n)) k.bot (by in_class)
    (by rw [rk_pow, i.rk_inf, rQ, Nat.card_fin, ← mul_assoc, mul_inv_cancel₀ (by linarith)]; simp)
  obtain ⟨S, cS, d, oψ⟩ := exists_on_union T ψ.graph
  obtain ⟨S', sub, cS', oQ⟩ := On.exists_countable f
  let c : Cancel T G ⊤ := ⟨n, ψ, Q, S ∪ S', cS.union cS', d.union_right (Set.disjoint_right.2 fun _ t s => sub t (.inl s)), le_top, o, Class.top _, On.inr oQ,
    On.mono oψ (by gcongr; simp), bot_unique (ker ▸ ψ.image_le_iff.1 (by rw [ψ.image_preimage, ran, ← pow_inf, inf_comm, ← inf_assoc, z]; simp)), by
      rw [ran, ← pow_sup, ← s, (On.indep_compl (On.inl o) f).sup_inf i]; congr 1; order⟩
  obtain ⟨g, fix, off⟩ := exists_copy cT c.countable cA c.disjoint
  exact ⟨c.copy g (Site.image_of_fix fix) (On.fixed o fix) (by simp), rfl, Cancel.In.copy (c := c) ⟨m, q⟩ .., off.symm⟩

variable [Tensor Ω] [Complete Ω] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} (𝓛 : Legs S j)

theorem excMod_down (c : Cancel T G ⊤) (h : c.In 𝓛.neutral.toClass) (g : 𝓛.neutral G) (d : Disjoint (red (𝓛.emb 0 V)) (red (𝓛.emb 0 G))) (p : 0 < θ)
    {X Y : E.Sub κ} (a : X ≤ V.pow κ) (b : Y ≤ V.pow κ) (o : On c.newᶜ X) (o' : On c.newᶜ Y) :
    excMod θ (𝓛.emb 0 (c.down X)) (𝓛.emb 0 (c.down Y)) = excMod θ (𝓛.emb 0 X) (𝓛.emb 0 Y) / (1 - rk G) := by
  let x := (redMod θ).comp (𝓛.emb 0).toPoint
  have le {ι : Type} [Finite ι] (X Y : E.Sub ι) : exc (red (𝓛.emb 0 X)) (red (𝓛.emb 0 Y)) ≤ exc (x X) (x Y) :=
    (red_le_excMod _ _ p).trans_eq (excMod_eq_excess _ _ p)
  let σ := (x.toPPoint 𝓛.neutral).toPartialFieldEmb fun _ _ X Y a b => by simpa [exc, ← 𝓛.red_sup a b, -Hom.map_sup] using le X Y
  have m : 𝓛.neutral.toClass.HasMap (c.along κ) := h.along
  have r := m.image (Class.top _)
  have z : (c.along κ).preimage (G.pow _) = ⊥ := by simpa [Cancel.down, -Cancel.down_bot] using c.down_bot (κ := κ)
  have z' : (σ.toPHom.onMap (c.along κ)).preimage (x (G.pow _)) = ⊥ :=
    (σ.toPHom.map_preimage m (Class.pow _ g)).symm.trans (by rw [z, σ.toPHom.map_bot])
  have e : x (c.along κ).graph = _ := (σ.toPHom.graph_onMap m).symm
  generalize σ.toPHom.onMap (c.along κ) = f at z' e
  have zero (y) (k : f y ∈ x (G.pow _)) : y = 0 := by simpa using z'.le (f.mem_preimage.2 k)
  have i : Function.Injective f := (injective_iff_map_eq_zero f).2 fun y k => zero y (by simp [k])
  have im (X : E.Sub κ) := (x.toPSpec ⊤).map_image (f := c.along κ) (X := X) trivial e trivial i
  simp only [Spec.toPSpec_apply] at im
  have eq {X : E.Sub κ} (o : On c.newᶜ X) : (c.along κ).image (c.down X) ⊔ G.pow _ = (X ⊓ c.Q.pow κ ⊔ G.pow κ).left _ := by
    have := c.on_Q; have := c.on_bot; have := c.disjoint
    have l (Z : E.Sub Unit) : Z.pow (κ × Fin c.n) = (Z.pow κ).left _ := by ext; simpa using forall_comm
    rw [Cancel.down, Lin.Map.image_preimage, inf_comm, inf_sup_assoc_of_le _ (by rw [l]; gcongr; simp), c.range_along, l, ← left_inf, top_inf_eq,
      pow_sup, sup_comm (G.pow κ), ← inf_sup_assoc_of_le _ le_sup_right, sup_inf_pow (by sites) (by sites), sup_assoc, sup_of_le_right (inf_le_left (a := G.pow κ))]
  have u := excess_sup_of_disjoint x.toSpec (P := (c.along κ).image ⊤) (G := G.pow _) (by
    rw [im, disjoint_iff, Lax.map_top]; exact (f.image_preimage _).symm.trans (by rw [z']; simp)) ((c.along κ).image_mono (le_top (a := c.down X))) ((c.along κ).image_mono (le_top (a := c.down Y)))
  have v : Disjoint (x V) (x G) := disjoint_iff.2 <| rk_eq_zero.1 <| le_antisymm (by simpa [excess_eq_rank_sub_rank_inf₂, d.eq_bot] using le V G) (rk_nonneg _)
  have ex (X Y) : exc (f.image X) (f.image Y) = exc X Y := by simp only [exc, ← f.image_sup, f.rk_image_eq _ i]
  have q {X : E.Sub κ} (o : On c.newᶜ X) : Indep X c.Q := (On.indep_compl c.on_Q o).symm
  have prod {X : E.Sub κ} (o : On c.newᶜ X) : x (X ⊓ c.Q.pow κ) = x X ⊓ (x c.Q).pow κ :=
    (congrArg (redMod θ ·) (by simp)).trans (redMod_inf_pow p ((𝓛.emb 0).toPoint.indep (q o)))
  rw [eq o, eq o', im, im, ex, Lax.map_left, Lax.map_left, excess_left₂, excess_sup_of_disjoint x.toSpec (P := V.pow κ)
    (by simp [disjoint_iff, ← pow_inf, v.eq_bot]) (inf_le_of_left_le a) (inf_le_of_left_le b), prod o, prod o',
    show ∀ X Y Q : (𝓛.K.Red θ).Sub κ, exc (X ⊓ Q) (Y ⊓ Q) = exc (X ⊓ Q) Y from fun _ _ _ => by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; congr 2; order,
    Descent.Flat.excess_inf_pow (Q := x c.Q) (Descent.flat_redMod θ _) (x.indep (q o)) (x.indep (q o')), x.rk_eq] at u
  rw [excMod_eq_excess _ _ p, excMod_eq_excess _ _ p, eq_div_iff (by simpa using c.pos.ne')]
  have s := c.scale; simp only [rk_top, Nat.card_unique, Nat.cast_one, Nat.card_fin] at s u
  change exc (x _) (x _) * _ = exc (x X) (x Y)
  linear_combination exc (x X) (x Y) * s - (1 - rk G) * u

structure IsNormal (V : E.Sub Unit) (A : Set Site) (φ : E.Sub Unit → E.Sub Unit) : Prop where
  off {Z} : On reservedᶜ Z → On reservedᶜ (φ Z)
  excessProjectionEq {N Z} : On reserved N → On A Z → exc N (φ Z) = exc (V ⊓ N) Z / rk V
  share {θ Z K a} : 0 < θ → On A Z → On A K → On reservedᶜ K → On reserved a → excMod θ (𝓛.emb 0 (φ Z)) (𝓛.emb 0 (φ K ⊔ a)) ≤
    (excMod θ (𝓛.emb 0 (V ⊓ Z)) (𝓛.emb 0 (K ⊔ a)) + (1 - rk K - excMod θ (𝓛.emb 0 V) (𝓛.emb 0 K))) / rk V
  fills {α : Type} [Fintype α] {θ C} {K b : α → E.Sub Unit} : 0 < θ → On reserved C → (∀ k, On A (K k)) → (∀ k, On reserved (b k)) →
    excMod θ (𝓛.emb 0 (V.pow _ ⊓ C)) (𝓛.emb 0 (kernels fun k => K k ⊔ b k)) / rk V ≤ excMod θ (𝓛.emb 0 C) (𝓛.emb 0 (kernels fun k => φ (K k) ⊔ b k))

variable {𝓛} in
theorem IsNormal.perm {φ} (h : IsNormal 𝓛 V A φ) {g : Equiv.Perm Site} (f : ∀ s ∈ reserved, g s = s) : IsNormal 𝓛 V A fun Z => perm g (φ Z) where
  off o := by simpa only [Set.image_compl_eq g.bijective, Site.image_of_fix f] using On.image (h.off o) g
  excessProjectionEq n z := by rw [← h.excessProjectionEq n z, ← (GaussianFoundations.perm g).excess_hom_eq _ (φ _), On.fixed n f]
  share p z k o a := (h.share p z k o a).trans_eq' <| by
    rw [← excMod_perm _ _ _ g, ← SitedFieldEmbedding.map_perm, ← SitedFieldEmbedding.map_perm, (GaussianFoundations.perm g).map_sup, On.fixed a f]
  fills p c k b := (h.fills p c k b).trans_eq <| by
    rw [← excMod_perm _ _ _ g]; simp only [← SitedFieldEmbedding.map_perm, map_kernels (GaussianFoundations.perm g : Emb E E).toLax, (GaussianFoundations.perm g).map_sup, On.fixed (b _) f, On.fixed c f]

theorem exists_normal (o : On reservedᶜ V) (big : 1 ≤ n * rk V) (cA : A.Countable) : ∃ (g : Equiv.Perm Site) (Ψ : E.Sub _) (G : _), 𝓛.neutral Ψ ∧ 𝓛.neutral G ∧
    letI φ Z : E.Sub Unit := perm g (Ψ.relPreimage ((V ⊓ Z ⊔ G).left (Fin n)))
    IsNormal 𝓛 V A φ ∧ ∀ Z, On A Z → On (reserved ∪ zone 0) (φ Z) := by
  obtain ⟨G, g, o', h⟩ := exists_compl 𝓛 countable_reserved o
  have r : 1 - rk G = rk V := by
    have := rk_sup_add_inf (red (𝓛.emb 0 V)) (red (𝓛.emb 0 G)); simp [h.sup_eq_top, h.inf_eq_bot] at this; linarith
  have top : V ⊔ G = ⊤ := (𝓛.emb 0).eq_iff.1 <| by simpa using red_eq_top.1 (top_unique (h.sup_eq_top.ge.trans (Lax.sup_le ..)))
  obtain ⟨⟨T, _, cT, v⟩, T', _, cT', oG⟩ := And.intro (On.exists_countable o) (On.exists_countable o')
  obtain ⟨c, rfl, m, d⟩ := exists_cancel_eq 𝓛.neutral_isRich g (r ▸ big) (cT.union cT') (On.inr oG) (cA.union countable_reserved)
  obtain ⟨p, fix, sub⟩ := exists_perm_zone 0 countable_reserved (((cT.union cT').union c.countable).union cA) (by simp [disjoint_zone])
  have e (Z) : (c.along Unit).graph.relPreimage ((Z ⊔ G).left (Fin c.n)) = c.down Z := by rw [Cancel.down, pow_unit]; rfl
  refine ⟨p, (c.along Unit).graph, G, m.along, g, ?_⟩
  simp only [e]; have := c.disjoint
  refine ⟨.perm (φ := fun Z => c.down (V ⊓ Z)) ?_ fix, fun Z z => On.mono (On.image (c.on_down_of_subset (by sites) (by sites) (by sites)) p) sub⟩
  clear e sub fix; have := rk_nonneg V
  generalize R : reserved = U at *
  have const {κ : Type} [Finite κ] {C : E.Sub κ} (a : On U C) : c.down (V.pow κ ⊓ C) = C := by
    rw [inf_comm, ← c.down_sup_kernel, show C ⊓ V.pow κ ⊔ G.pow κ = C ⊔ G.pow κ from le_antisymm (by gcongr; simp) (sup_le ?_ le_sup_right),
      c.down_sup_kernel, c.down_off (by sites)]
    have := (isProduct_inf_pow (ι := κ)).flip.sup (show Indep C V by sites) (show Indep C G by sites)
    simp only [top, pow_top, inf_top_eq] at this
    exact this.le.trans (by gcongr; simp)
  have unit {C : E.Sub Unit} (a : On U C) : c.down (V ⊓ C) = C := by simpa using const a
  have test {κ : Type} [Finite κ] {θ} (p : 0 < θ) (X Y : E.Sub κ) := r ▸ excMod_down 𝓛 c m g h.disjoint p (X := V.pow κ ⊓ X) (Y := V.pow κ ⊓ Y) inf_le_left inf_le_left
  refine ⟨fun z => ?_, fun {N Z} a z => ?_, fun {θ Z K a} p z k o b => ?_, fun {α _ θ C K b} p a k b' => ?_⟩ <;> rw [R] at *
  · exact c.on_down_of_subset (by sites) (by sites) (by sites)
  · conv_lhs => rw [← unit a]
    have t := tendsto_excMod_atTop (𝓛.emb 0 (c.down (V ⊓ N))) (𝓛.emb 0 (c.down (V ⊓ Z)))
    have u := (tendsto_excMod_atTop (𝓛.emb 0 (V ⊓ N)) (𝓛.emb 0 (V ⊓ Z))).div_const (rk V)
    rw [Emb.excess_hom_eq] at t u
    rw [tendsto_nhds_unique_of_eventuallyEq t u <| (Filter.eventually_gt_atTop 0).mono fun θ p => by simpa only [pow_unit] using test p N Z (by sites) (by sites),
      excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_inf_distrib_left, inf_assoc]
  · have l : c.down (V ⊓ (K ⊔ a)) ≤ c.down (V ⊓ K) ⊔ a := by
      have e := inf_sup_pow (show Indep V a by sites) (show Indep K a by sites); rw [pow_unit] at e
      rw [← c.down_sup_off (by sites) (by sites) (by simp), e]; gcongr; simp
    have t := test p Z (K ⊔ a) (by sites) (by sites); rw [pow_unit] at t
    grw [← l, t, Hom.map_inf _ V (K ⊔ a), excMod_inf_le _ _ _ p, excMod_of_le (by simp), zero_add]
    gcongr (_ + ?_) / _
    have := rk_le_card (𝓛.emb 0 V ⊔ 𝓛.emb 0 (K ⊔ a))
    have : rk (redMod θ (𝓛.emb 0 V) ⊔ redMod θ (𝓛.emb 0 K)) ≤ rk (redMod θ (𝓛.emb 0 V) ⊔ redMod θ (𝓛.emb 0 (K ⊔ a))) := by gcongr; simp
    simp only [excMod_eq_excess _ _ p, exc, Spec.rk_eq, Emb.rk_eq, Nat.card_unique, Nat.cast_one] at *; linarith
  have o : On c.newᶜ (kernels fun k => K k ⊔ b k) := Class.reindex _ (Class.pi _ fun i => by sites [k i, b' i])
  conv_rhs => rw [← const a]
  have l : (kernels fun k => c.down (V ⊓ K k) ⊔ b k) ≤ c.down (V.pow _ ⊓ kernels fun k => K k ⊔ b k) := by
    rw [show V.pow _ ⊓ kernels _ = kernels fun k => V ⊓ (K k ⊔ b k) by ext; simp [kernels, Unique.forall_iff, forall_and], down_kernels]
    unfold kernels; gcongr with k
    exact sup_le (by gcongr; simp) ((unit (b' k)).ge.trans (by gcongr; simp))
  grw [l, test p _ _ (by sites) (by sites)]; gcongr; exact inf_le_right

end RankTwoForms.Lift.Near
