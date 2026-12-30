import Gln.GaussianModel.RankTwo.Descent.Frames.RoofEmbedding

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Hulls RankTwoForms.Descent.Frames
open GaussianFoundations.Laurent (Op)
open SysEmbedding (packing_perm excess_inf_eq_mul_rk)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k F F' : SubField Ω} {X Y : Sys Ω} {N A N' A' P Q : Ω.Sub Unit} {R : Set Site} {ε : ℝ}

omit [Complete Ω] in
theorem Sys.Turns.exists_sub {K : Sys Ω} (h : Turns k X Y) (s : K.IsSub k Y) : ∃ C : Sys Ω, C.IsSub k X ∧ Turns k C K ∧ C.rank = K.rank ∧ X.rank = Y.rank := by
  obtain ⟨Θ, N, A, t, p, rfl, rfl⟩ := h
  obtain ⟨C, c, l, rfl⟩ := isSub_sys_iff.1 s
  obtain ⟨D, d, rfl⟩ : ∃ D, k D ∧ turn Θ D = C := ⟨Θ.relPreimage C, Class.relPreimage _ t c, by
    obtain ⟨θ, u, rfl⟩ := Op.exists_unit p
    refine (Op.turn_eq_iff u).2 fun v => ⟨fun h => mem_relPreimage.2 ⟨_, h, by simp⟩, fun h => ?_⟩
    obtain ⟨w, m, e⟩ := mem_relPreimage.1 h
    rwa [show (fun i => θ (v i)) = w from funext fun _ => Op.rel_graph.1 e]⟩
  exact ⟨_, isSub_sys d (by simpa [← turnEmb_apply p] using l) A, ⟨Θ, _, _, t, p, rfl, rfl⟩, by simp [← turnEmb_apply p]⟩

theorem Sys.Embeds.sub {K : Sys Ω} {σ : ℝ} (h : Embeds k ε X Y) (r : k.Rich) (x : X.Over k F) (y : Y.Over k F') (s : K.IsSub k X) (l : σ * X.rank ≤ K.rank) (e : 4 * ε < σ) :
    ∃ (Q : Ω.Sub Unit) (K' : Sys Ω), k Q ∧ Q ≠ ⊥ ∧ K'.IsSub k (Y * sys Q ⊥) ∧ 0 < K'.rank ∧ |K'.rank / (Y * sys Q ⊥).rank - K.rank / X.rank| ≤ 3 * ε ∧ Covers k (8 * ε / σ) K' K := by
  obtain ⟨Q, _, q, z, t, P, N, A, N', A', p, n, f, rfl, le, near, gen⟩ := h
  have o := over_const (F := k) p n
  obtain ⟨C, c, lc, g⟩ := isSub_sys_iff.1 (f ▸ s.mul_right o.source)
  obtain ⟨K', sub, turns, rank, whole⟩ := t.exists_sub (isSub_sys c (lc.trans le) A')
  have pos := (y.mul (over_const q z)).pos
  have share : exc C A = K.rank / X.rank * exc N A := by have := x.pos; rw [← rank_sys, ← rank_sys, f, g, rank_mul, rank_mul]; field_simp
  have k0 (p : 0 < σ) := (mul_pos p x.pos).trans_le l
  have s1 := (div_le_one x.pos).2 s.rank_le
  rw [← le_div_iff₀ x.pos] at l
  refine ⟨Q, K', q, z, sub, ?_⟩
  generalize K.rank / X.rank = w at *
  simp only [whole, rank, rank_sys] at pos near gen ⊢
  rw [sup_comm, exc_sup_eq_sub_of_le le] at gen
  have e0 := nonneg_of_mul_nonneg_left (dist_nonneg.trans near) pos
  have s0 : 0 < σ := by linarith
  have close : dist (C ⊓ A) (C ⊓ A') ≤ ε * exc N' A' := le_trans (by simp only [dist_inf_eq]; gcongr) near
  have move (N : Ω.Sub Unit) : |exc N A' - exc N A| ≤ dist (N ⊓ A) (N ⊓ A') := by simpa [excess_eq_rank_sub_rank_inf₂] using abs_rk_sub_le (N ⊓ A) (N ⊓ A')
  have ⟨a, b⟩ := abs_le.1 ((move N).trans near)
  have ⟨a', b'⟩ := abs_le.1 ((move C).trans close)
  have key : |exc C A' - w * exc N' A'| ≤ 3 * ε * exc N' A' := by
    have := excess_mono₃ le (le_refl A')
    have := mul_nonneg e0 pos.le
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have big : σ / 4 * exc N' A' ≤ exc C A' := by nlinarith [(abs_le.1 key).1]
  have c0 : 0 < exc C A' := lt_of_lt_of_le (by positivity) big
  have i : Incl k (4 * ε / σ) (sys C A) (sys C A') := incl_sys le_rfl (by grw [close, ← big]; exact le_of_eq (by field_simp)) (by rw [sub_self]; positivity)
  refine ⟨c0, by rwa [div_sub' pos.ne', abs_div, abs_of_pos pos, div_le_iff₀ pos, mul_comm], fun M m Λ n' => ?_⟩
  have covers := (Incl.of_mul_const (g ▸ i) p n).covers r (s.over x (k0 s0)) ((over_sys (F := ⊤)).2 ⟨c, trivial, c0⟩) M m Λ n'
  grw [covers, (turns.mul_right M).hull_le n']
  exact le_of_eq (by ring)

private theorem exists_unit_ge {Γ : Ω.Sub (Unit ⊕ Unit)} (r : k.Rich) (c : k Γ) (i : Γ.comap .inl = ⊥) (j : Γ.comap .inr = ⊥) : ∃ Θ, k Θ ∧ IsPacking Θ ∧ Γ ≤ Θ := by
  obtain ⟨E, e, p⟩ := r.exists_isCompl (le_baseConstantPart (k.map (f := .fst) c))
  obtain ⟨F, f, q⟩ := r.exists_isCompl (le_baseConstantPart (k.map (f := .snd) c))
  have a := rk_add_of_isCompl p
  obtain ⟨Δ, d, h⟩ := r.exists_graphIso (Class.bot _) e (Class.bot _) f bot_le bot_le (by linarith [rk_add_of_isCompl q, (GraphIso.mk rfl i rfl j).rk_sub])
  have s : rk ((Γ ⊔ Δ).map .fst) = 1 := by simp [Lin.Sub.map_sup, h.source, p.sup_eq_top]
  refine ⟨Γ ⊔ Δ, Class.sup _ c d, isPacking_iff_rk.2 ⟨le_antisymm ?_ (s ▸ rk_map_le ..), s, by simp [Lin.Sub.map_sup, h.target, q.sup_eq_top]⟩, le_sup_left⟩
  grw [rk_sup_le, ← rk_map_fst_add Γ, ← rk_map_fst_add Δ]
  simpa [j, h.source, h.slack] using a.le

private theorem exists_rename (r : k.Rich) (q : k Q) (p : k P) (e : rk Q = rk P) (i : Indep (N.prod A) (Q.prod P)) :
    ∃ θ : Op Ω, IsUnit θ ∧ k θ.graph ∧ turn θ.graph (N ⊓ Q) = N ⊓ P ∧ turn θ.graph A = A := by
  obtain ⟨Γ, c, h⟩ := r.exists_graphIso (Class.bot _) q (Class.bot _) p bot_le bot_le (by rw [e])
  obtain ⟨Θ, t, u, l⟩ := exists_unit_ge r c h.kernel h.slack
  have f : P = turn Θ Q := eq_of_le_of_rk_le (fun y m => have ⟨x, g⟩ := h.mem_target.1 m; mem_turn.2 ⟨x, h.mem_source.2 ⟨y, g⟩, fun _ => l g⟩) (by simp [← turnEmb_apply u, e])
  obtain ⟨S, T, s, -, d, o, o'⟩ := i.exists_countable
  obtain ⟨g, fix, off⟩ := exists_perm_off s (On.compl o' d) Θ
  have v := packing_perm u g
  have keep := turnEmb_of_indep v (On.indep_compl o off)
  have both {N A M B : Ω.Sub Unit} (h : N.prod A = M.prod B) : N = M ∧ A = B := ⟨by simpa using congr(Lin.Sub.map .fst $h), by simpa using congr(Lin.Sub.map .snd $h)⟩
  simp only [Lin.Sub.prod, Hom.map_inf, Hom.map_comap] at fix keep
  obtain ⟨θ, w, e⟩ := Op.exists_unit v
  refine ⟨θ, w, e ▸ k.perm_mem g t, ?_, by rw [e, ← turnEmb_apply v, (both keep).2]⟩
  rw [e, ← turnEmb_apply v, Hom.map_inf, (both keep).1, turnEmb_apply, ← (both fix).1, ← Galois.map_turn, ← f, (both fix).2]

omit [Complete Ω] in
private theorem pow_unit (P : Ω.Sub Unit) : P.pow Unit = P := by ext; simp

private theorem down_inf {S} (c : Cancel S ⊥ P) (n : On (S ∪ c.new)ᶜ N) : c.down (N ⊓ P) = N := by simpa only [pow_unit, c.down_off n] using c.down_inf_source N

private theorem exists_down {S} {θ : Op Ω} (r : k.Rich) (c : Cancel S ⊥ P) (m : c.In k.toClass) (u : IsUnit θ) (t : k θ.graph) (o : On c.newᶜ θ.graph)
    (n : On (S ∪ c.new)ᶜ N) (l : N ⊓ P ≤ turn θ.graph P) : ∃ Θ, k Θ ∧ IsPacking Θ ∧ ∀ Z, On (S ∪ c.new)ᶜ Z → N ⊓ turn Θ Z = c.down (N ⊓ P ⊓ turn θ.graph Z) := by
  obtain ⟨_, t', p, le⟩ := exists_unit_ge r (m.down (Class.bot _) t) (by rw [← c.down_comap (by simp), ((Op.isPacking_iff).1 (Op.isPacking_graph.2 u)).2.2.2, c.down_bot])
    (by rw [← c.down_comap (by simp)]; simp)
  obtain ⟨φ, v, rfl⟩ := Op.exists_unit p
  refine ⟨_, t', p, fun Z z => ?_⟩
  rw [c.down_inf (by simp), down_inf c n]
  ext y
  refine and_congr_right fun h => ?_
  have all : N ≤ (c.down θ.graph).map .snd := by
    rw [← c.down_inf_source θ.graph, ← c.down_map (by sites [c.on_top, c.disjoint]) inf_le_right, ← c.down_off n, ← c.down_inf_source N]
    refine c.down_mono fun y ⟨a, b⟩ => ?_
    have b : y ∈ P := by simpa using b
    obtain ⟨x, m, rfl⟩ := Op.mem_turn_graph.1 (l ⟨a, b⟩)
    exact mem_map_snd.2 ⟨x, Op.rel_graph.2 rfl, by simpa using ⟨fun _ => m, fun _ => b⟩⟩
  obtain ⟨x, g⟩ := mem_map_snd.1 (all h)
  have e (a) : θ (c.ψ x a) = c.ψ y a := Op.rel_graph (v := fun _ => c.ψ x a) (w := fun _ => c.ψ y a) |>.1 (by
    have := c.mem_down.1 g a
    rw [pow_bot, sup_bot_eq] at this
    convert this using 1
    exact iff_of_eq (congrArg (· ∈ θ.graph) (by ext (_ | _) <;> rfl)))
  have first : y ∈ turn φ.graph Z ↔ x ∈ Z := by rw [← show (fun i => φ (x i)) = y from funext fun _ => Op.rel_graph.1 (le g), Op.apply_mem_turn v]
  refine first.trans ((SetLike.ext_iff.1 (c.down_off z) x).symm.trans ?_)
  change _ ↔ y ∈ c.down _
  simp only [c.mem_down, pow_bot, sup_bot_eq]
  exact forall_congr' fun a => by rw [← Op.apply_mem_turn u]; exact iff_of_eq (congrArg (· ∈ turn θ.graph Z) (funext fun _ => e a))

theorem SysEmbedding.exists_top (h : SysEmbedding k ε R N A N' A') (r : k.Rich) (c : R.Countable) (e : ε ≤ 1 / 2) (p : 0 < exc N A) (thin : 2 * exc N' A' ≤ exc N A) :
    ∃ h : SysEmbedding k ε R N A N' A', h.Q' = ⊤ := by
  have rank := (abs_le.1 h.abs_rank_sub).2
  obtain ⟨Q, Q', _, pack, ⟨q, q', t⟩, ⟨z, z'⟩, ⟨i₁, i₂, i₃, i₄⟩, ⟨o₁, o₂, _, o₃, o₄, _⟩, le, near, gen⟩ := h
  dsimp only at rank
  obtain ⟨θ, u, rfl⟩ := Op.exists_unit pack
  obtain ⟨S, s, n, a, n', a'⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and ((eventually_on N').and (eventually_on A'))))
  obtain ⟨U, ku, -, ou, ru, -⟩ := exists_section r k.top (Class.bot _) (c.union s) (Class.top _) (Class.bot _) (div_pos z z').le
    (by simpa [div_le_one z'] using le_of_mul_le_mul_left (by nlinarith [mul_nonneg (exc_nonneg N' A') z'.le]) p)
  obtain ⟨W, w, ou'⟩ := exists_on U
  obtain ⟨P, kp, -, op, rp, -⟩ := exists_section r k.top (Class.bot _) (s.union w) (Class.top _) (Class.bot _) z'.le (by simpa using rk_le_one Q')
  obtain ⟨α, ua, ka, a₁, a₂⟩ := exists_rename (N := N) (A := A) r q (k.inf ku kp) (by rw [Indep.rk_inf (by sites), ru, rp, div_mul_cancel₀ _ z'.ne']) (by sites)
  obtain ⟨β, ub, kb, b₁, b₂⟩ := exists_rename (N := N') (A := A') r kp q' rp (by sites)
  have mul (Z : Ω.Sub Unit) : turn (α * θ * β).graph Z = Op.turnEmb ua (turn θ.graph (turn β.graph Z)) := by ext; simp [Op.mem_turn_graph]
  rw [sup_comm, exc_sup_eq_sub_of_le le, ← Op.turnEmb_apply u, ← Op.turnEmb_apply u, Emb.excess_hom_eq, excess_inf_eq_mul_rk i₃ i₄] at gen
  obtain ⟨φ, v, t, le, near, gen⟩ : ∃ φ : Op Ω, IsUnit φ ∧ k φ.graph ∧ N ⊓ U ⊓ P ≤ turn φ.graph (N' ⊓ P) ∧
      dist (N ⊓ U ⊓ P ⊓ A) (N ⊓ U ⊓ P ⊓ turn φ.graph A') ≤ ε * (exc N' A' * rk Q') ∧ exc N' A' * rk Q' - exc (N ⊓ U ⊓ P) (turn φ.graph A') ≤ ε * (exc N' A' * rk Q') := by
    refine ⟨α * θ * β, (ua.mul u).mul ub, by simpa only [Op.graph_mul] using Class.relComp _ (Class.relComp _ ka t) kb, ?_⟩
    rw [mul, mul, b₁, b₂, inf_assoc, ← a₁, ← a₂]
    simp only [← Op.turnEmb_apply ua, ← Hom.map_inf, Emb.excess_hom_eq, Emb.dist_eq]
    exact ⟨(Op.turnEmb ua).toHom.mono le, near, gen⟩
  obtain ⟨T, ct, op', ot⟩ := Site.exists_large ((eventually_on P).and (eventually_on φ.graph))
  obtain ⟨d, kd, dis⟩ := r.exists_cancel (S := T \ (S ∪ W)) (Class.bot _) kp (bot_lt_iff_ne_bot.2 (by rintro rfl; simp [← rp] at z')) (ct.mono Set.sdiff_subset)
    (Class.bot _) (by sites) ((s.union w).union ct)
  rw [← Op.turnEmb_apply v, Hom.map_inf, le_inf_iff] at le
  obtain ⟨Θ, t', pack, key⟩ := exists_down (N := N ⊓ U) r d kd v t (by sites) (by sites) le.2
  have down {Z} (o : On (S ∪ W) Z) : d.down (Z ⊓ P) = Z := down_inf d (by sites)
  have on : On (T ∪ S) (turn φ.graph A') := Class.pack _ (Class.packAlong _ (On.inl ot)) (Class.left _ (On.inr a'))
  obtain ⟨g, fix, off⟩ := exists_perm_off_family c (X := ![N, A, U, N', A']) (fun i => by fin_cases i; exacts [o₁, o₂, show On Rᶜ U by sites, o₃, o₄]) fun _ : Unit => Θ
  have fix : perm g N = N ∧ perm g A = A ∧ perm g U = U ∧ perm g N' = N' ∧ perm g A' = A' := ⟨fix 0, fix 1, fix 2, fix 3, fix 4⟩
  have into : N ⊓ U ≤ turn Θ N' := inf_eq_left.1 (by rw [key _ (by sites), inf_eq_left.2 (show _ ≤ turn φ.graph N' from le.1), down (by sites)])
  have close : dist (N ⊓ U ⊓ A) (N ⊓ U ⊓ turn Θ A') ≤ ε * exc N' A' := by
    have := d.pos
    grw [key _ (by sites), ← down (Z := N ⊓ U ⊓ A) (by sites), d.dist_down_le (by sites) (by sites), inf_right_comm _ A, near]
    simp [rp, mul_div_assoc, z'.ne']
  have spans : exc (turn Θ N') (N ⊓ U ⊔ turn Θ A') ≤ ε * exc N' A' := by
    have := d.excess_down (X := N ⊓ U) (Y := N ⊓ U ⊓ P ⊓ turn φ.graph A') (by sites) (by sites)
    rw [← key _ (by sites), d.down_off (by sites), pow_unit P, pow_bot, sup_bot_eq, excess_self_inf₃, excess_self_inf₃, rk_bot, sub_zero, rp] at this
    rw [sup_comm, exc_sup_eq_sub_of_le into, this, ← turnEmb_apply pack, ← turnEmb_apply pack, Emb.excess_hom_eq, sub_le_comm, le_div_iff₀ z']
    linarith
  rw [← (perm g).dist_eq] at close
  rw [← (perm g).excess_hom_eq] at spans
  replace into := (perm g).toHom.mono into
  simp only [Hom.map_inf, Hom.map_sup, Galois.map_turn, fix] at into close spans
  exact ⟨⟨U, ⊤, perm g Θ, packing_perm pack g, ⟨ku, k.top, k.perm_mem g t'⟩, ⟨ru ▸ div_pos z z', by simp⟩, ⟨by sites, by sites, by simp, by simp⟩,
    ⟨o₁, o₂, by sites, o₃, o₄, Class.top _, off ()⟩, by simpa using into, by simpa using close, by simpa using spans⟩, rfl⟩

end Maass
