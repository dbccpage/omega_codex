import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.UnitSection

noncomputable section
namespace SteinbergForms.Twigs.Stage.Root
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
open GaussianFoundations.Laurent (Op)

variable {G : DimGroup} {ι α a b : Type} [Fintype ι] [DecidableEq ι] [Fintype a] [Fintype b] [Countable α] {X : Stage G ι} (M T : X.Root) {U W : Set Site}

theorem exists_units {A : α → X.Seq b} (m : ∀ k i, (X.vars i).field (A k i)) (o : ∀ k i, On U (A k i)) (u : U.Countable) (d : Disjoint T.sites M.sites)
    (du : Disjoint U (M.sites ∪ T.sites)) : ∀ᶠ β in X.thin, ∃ C : X.Seq Unit, (∀ i, (X.vars i).const (C i) ∧ On (M.sites ∪ U)ᶜ (C i) ∧ C i ≤ (T.tuple i).space) ∧
      (∀ᶠ i in X.𝒰, rk (C i) = (T.tuple i).unit * areas (β i)) ∧ ∀ k, Slides M T β C (A k) := by
  obtain ⟨Z, z, dz⟩ := exists_spares (W := fun _ : ι => ∅) (by simp) (by simp [Pairwise]) (u.union (M.countable.union T.countable)) (by simp)
  have st (i j) := ((T.tuple i).subset_sites j).trans (T.subset i)
  have sm (i j) := ((M.tuple i).subset_sites j).trans (M.subset i)
  choose E h e using fun k => ((X.frequently_thin fun i => ((X.vars i).share_slide (U := fun j => ((T.tuple i).frame j).sites ∪ ((M.tuple i).frame j).sites ∪ Z j)
    (T.mem i) (M.mem i) (d.mono (T.subset i) (M.subset i))
    (fun j => ⟨Set.subset_union_left, ((Frame.countable _).union (Frame.countable _)).union (z j).2.2.1, by sites [o k i, st i j, sm i j, (z j).2.2.2]⟩)
    (fun j l n => by
      dsimp only; sites [st i j, sm i j, st i l, sm i l, (z j).2.2.2, (z l).2.2.2, dz n, (T.tuple i).disjoint n, (M.tuple i).disjoint n])
    (m k i) (Nat.one_div_pos_of_nat (n := i))).and_eventually thins_pos).and_eventually
    (M.eventually_Γ' (on_ultralimit (.of_forall fun i => by sites [o k i])) (SubField.uprod_ultralimit (.of_forall (m k))))).exists
  filter_upwards [eventually_countable_forall.2 fun k => X.eventually_thin.1 (.of_forall fun i => (h k i).1), X.eventually_thin.1 (.of_forall fun i =>
    eventually_pi fun j => Cell.tendsto_star_thin.eventually ((X.V i).thin_fits ((X.vars i).subset (T.mem i j))))] with β s f
  have (i : ℕ) (j : ι) : ∃ C, (X.vars i).const C ∧ On (((T.tuple i).frame j).sites ∪ Z j) C ∧ C ≤ ((T.tuple i).frame j).space ∧
      C ⊓ ((T.tuple i).frame j).K ((X.vars i).var j).pt (β i j).star = ⊥ ∧
        rk C = exc ((T.tuple i).frame j).space (((T.tuple i).frame j).K ((X.vars i).var j).pt (β i j).star) := by
    obtain ⟨C, c, l, n, -, r⟩ := (X.vars i).rich.exists_compl_in ((X.vars i).le_old ((X.vars i).field_K j (T.mem i j) (β i j).star)) ((X.vars i).const_space (T.mem i j))
    obtain ⟨V, v, o⟩ := exists_on C
    obtain ⟨g, e, s⟩ := exists_perm_into (R := Z j) ((T.tuple i).frame j).countable v ((z j).2.1.mono (by sites [st i j, (z j).2.2.2]))
    exact ⟨perm g C, by simpa, On.mono (On.image o g) s, ((perm g).mono l).trans (On.fixed (Frame.on_space _) e).le,
      by simpa [On.fixed (Frame.on_K ..) e, inf_comm] using congr(perm g $n), by simpa⟩
  choose C c q l n r using this
  refine ⟨fun i => univ.inf (C i), fun i => ⟨Class.finsetInf _ fun j _ => c i j, Class.finsetInf _ fun j _ => by sites [q i j, st i j, (z j).2.2.2],
    inf_mono_fun fun j _ => l i j⟩, f.mono fun i f => ?_, fun k => ⟨E k, e k, (s k).mono fun i s => ⟨(h k i).2, s.mono fun γ s =>
      s _ fun j => ⟨c i j, by sites [q i j, st i j, sm i j, (z j).2.2.2], l i j, n i j⟩⟩⟩⟩
  simpa [r, (X.V i).exc_K (f _), prod_mul_distrib, Tuple.unit, areas] using excess_prod₂ (fun j l n => by
    sites [st i j, st i l, (z j).2.2.2, (z l).2.2.2, dz n, (T.tuple i).disjoint n]) (q i) (K := fun _ => ⊥) (by simp) univ

theorem transfer {f : α → Matrix a b (Op X.Big)} {c c' : X.Big.Sub Unit} (m : ∀ k p q, X.field (f k p q).graph) (hf : ∀ k p q, On U (f k p q).graph)
    (u : U.Countable) (w : W.Countable) (d : Disjoint T.sites M.sites) (du : Disjoint U (M.sites ∪ T.sites ∪ W)) (dw : Disjoint W (M.sites ∪ T.sites))
    (hc : X.const c ∧ On W c) (hc' : X.const c' ∧ On W c') (le : rk c * M.unit ≤ rk c' * T.unit) :
    ∃ t : X.Star ι, t.width = M.width ∧ Disjoint (U ∪ T.sites ∪ W) t.pad.sites ∧ ∃ (κ : Type) (_ : Fintype κ) (x : κ → Op X.Big), (∀ q, x q ∈ t.gen.ops) ∧
      widthVolume G (T.width + M.width) ≤ T.len (row x) ∧ ∃ Θ : X.Big.Sub (κ ⊕ Unit), X.const Θ ∧ On Uᶜ Θ ∧ Θ.map .fst ≤ (T.space ⊓ c').pow κ ∧ Θ.map .snd = M.space ⊓ c ∧
        ∀ k, packAlong b Θ ⊓ (T.Γ (mat (twist (f k) x)).ker).comap .fst = packAlong b Θ ⊓ (M.Γ (mat (f k)).ker).comap .snd := by
  obtain ⟨V, v, dv, f, rfl, o⟩ := exists_reps m (fun k p q => On.compl (hf k p q) du.symm) ((M.countable.union T.countable).union w)
  obtain ⟨c, _, cc, oc, rfl⟩ := exists_ultralimit_mem_on hc.1 hc.2
  obtain ⟨c', _, cc', oc', rfl⟩ := exists_ultralimit_mem_on hc'.1 hc'.2
  have on (k i p q) : On (U ∪ V) (f k i p q).graph := On.inr (o k i p q).2
  have ok (k i) := (hasMap_mat (on k i)).preimage (Class.bot _)
  obtain ⟨β, ⟨⟨C, hC, rC, slide⟩, jets⟩, t, of, dt⟩ := Star.exists_of M ((M.exists_units T (fun k i => (hasMap_mat fun p q => (o k i p q).1).preimage (Class.bot _))
    (fun k i => On.inl (ok k i)) ((u.union v).union w) d (by sites)).and (eventually_countable_forall.2 fun k => M.eventually_off (u.union v) (by sites) (ok k)))
    (((u.union v).union w).union T.countable) (by sites)
  obtain ⟨κ, _, x, hx, gen⟩ := t.exists_widthVolume_le_len_row T
  obtain ⟨ξ, g, -⟩ := Pad.exists_gives (x := row x) (fun _ q => t.mem_forms (hx q)) (((u.union v).union w).union T.countable) dt
    (fun _ q => On.compl (t.sites_gen ▸ t.gen.on (hx q)) dt) t.pad.on_space fun _ => le_rfl
  have (i : ℕ) : ∃ (e : (X.E i).Sub Unit) (η : Matrix (Unit × Fin (t.pad.n i)) Unit (Op (X.E i))), (X.vars i).const e ∧ e ≤ c i ∧
      rk e = min (rk (c i)) (t.pad.n i * (rk (C i) * rk (c' i))) ∧ (On (M.sites ∪ (U ∪ V))ᶜ e ∧ (mat η).ker ⊓ e = ⊥) ∧ (mat η).range ≤ (C i ⊓ c' i).pow _ ∧
        ∀ p q, (X.vars i).const (η p q).graph ∧ On (M.sites ∪ (U ∪ V))ᶜ (η p q).graph := by
    have k := M.countable.union (u.union v)
    have z : 0 ≤ min (rk (c i)) (t.pad.n i * (rk (C i) * rk (c' i))) := by simp [mul_nonneg, -Pad.prod_n]
    obtain ⟨e, ce, oe, l, r, -⟩ := exists_general_off (X.vars i).rich k (Class.bot _) (cc i) (Class.bot _) (by sites [oc i]) z (min_le_left ..)
    obtain ⟨Y, cy, oy, l', r', -⟩ := exists_general_off (N := (C i ⊓ c' i).pow (Unit × Fin (t.pad.n i))) (X.vars i).rich k (Class.bot _)
      (Class.pow _ (Class.inf _ (hC i).1 (cc' i))) (Class.bot _) (by sites [oc' i, (hC i).2.1]) z
      (by rw [rk_pow, Indep.rk_inf (by sites [oc' i, (hC i).2.1])]; simp)
    obtain ⟨N, cn, on, n⟩ := (X.vars i).rich.exists_isCompl_off (le_baseConstantPart ce) k oe
    obtain ⟨η, rfl, rfl, h⟩ := exists_mat_eq (X.vars i).rich k cn cy on oy (by rw [r', ← r, rk_add_of_isCompl n.symm])
    exact ⟨e, η, ce, l, r, ⟨oe, n.symm.inf_eq_bot⟩, l', h⟩
  choose e η ce le' re inj rη hη using this
  have s := t.sees (R := T) (by sites)
  have g' := g.mono Set.subset_union_right
  obtain ⟨Θ, cΘ, lΘ, eΘ⟩ := X.exists_const (D := fun i => link (ξ i) (η i) ((M.tuple i).space ⊓ e i) ((T.tuple i).space ⊓ c' i) (t.starSequenceRelations T i ⊓ (T.tuple i).space))
    (s.const.mono fun i k => Class.inf _ (Class.prod _ (Class.pow _ (Class.inf _ (T.const_tuple i) (cc' i))) (Class.inf _ (M.const_tuple i) (ce i)))
      (((hasMap_mat (g.const i)).copair (hasMap_mat fun p q => (hη i p q).1).neg).preimage (Class.pow _ (Class.inf _ k (T.const_tuple i)))))
  let L : Link (U ∪ V) M T β t x C Θ := ⟨ξ, η, e, of, d, ⟨by sites, by sites, by sites, by sites⟩, g', fun i p q => (hη i p q).1, fun i p q => (hη i p q).2,
    fun i => ⟨by grw [rη, inf_le_left], (hC i).2.2⟩, inj, cΘ, fun i => (lΘ i).trans (inf_le_inf_right _ (by grw [inf_le_left (b := c' i)]))⟩
  have ot (i) := On.mono (Tuple.on_space _) (T.subset i)
  have om (i) := On.mono (Tuple.on_space _) (M.subset i)
  have od (i) := t.on_starSequence_relations (R := T) i
  have ec : ulim X.𝒰 e = ulim X.𝒰 c := eq_of_le_of_rk_le (ultralimit_mono₄ (.of_forall le')) <| by
    rw [rk_ultralimit_eq (X := e) (((tendsto_rk_ultralimit _ c).min ((of.tendsto.mul T.tendsto_unit).mul (tendsto_rk_ultralimit _ c'))).congr' (rC.mono fun i r => by
      simp only [re, r]; ring_nf))]
    exact le_min le_rfl (((le_div_iff₀ M.unit_pos).2 le).trans_eq (by ring))
  refine ⟨t, of.width, by sites, κ, _, x, hx, of.width ▸ gen, ulim X.𝒰 Θ, SubField.uprod_ultralimit (.of_forall cΘ), on_ultralimit (eΘ.mono fun i h => ?_), ?_, ?_, fun k =>
    ker_limMat (f k) ▸ le_antisymm (le_inf inf_le_left (L.backward (on k) (slide k))) (le_inf inf_le_left (L.forward (on k) (jets k)))⟩
  · rw [h]
    exact Class.inf _ (by sites [ot i, om i, oc' i, (inj i).1]) (((hasMap_mat fun p q => by sites [g.off i p q]).copair
      (hasMap_mat fun p q => by sites [(hη i p q).2]).neg).preimage (by sites [ot i, od i]))
  · rw [space, ← ultralimit_inf, ← ultralimit_pow, ← ultralimit_map₂]
    exact ultralimit_mono₄ (.of_forall fun i => map_le_iff.2 ((lΘ i).trans (inf_le_of_left_le inf_le_left)))
  rw [space, ← ec, ← ultralimit_inf, ← ultralimit_map₂]
  obtain ⟨r, lim⟩ := (t.exists_rank s.disjoint).exists
  refine (ultralimit_mono₄ (.of_forall fun i => map_le_iff.2 ((lΘ i).trans (inf_le_of_left_le inf_le_right)))).antisymm (excess_eq_zero₂.1 (le_antisymm
    ((le_of_tendsto_of_tendsto (tendsto_exc_ultralimit ..) ((lim t.pad.space (fun _ => inf_mono_fun fun _ _ => Leaf.gen_le ..) fun _ => le_rfl).sub (s.tendsto_len g')) ?_).trans
      (sub_nonpos.2 (mul_le_mul_of_nonneg_right gen T.unit_pos.le))) (exc_nonneg ..)))
  filter_upwards [eΘ] with i h
  have oξ : On _ (mat (ξ i)).graph := hasMap_mat (g.off i)
  have oη : On _ (mat (η i)).graph := hasMap_mat fun p q => (hη i p q).2
  have or := (hasMap_mat (g.off i)).image (Class.top _)
  have im : (mat (η i)).image ((M.tuple i).space ⊓ e i) ≤ (t.pad.space i ⊓ (T.tuple i).space).pow _ ⊓ (c' i).pow _ := by
    grw [inf_le_left, ← top_inf_eq (M.tuple i).space, ← pow_unit (M.tuple i).space, image_inf_pow (by sites [om i]) .top_left, ← Lin.Map.range.eq_1, rη,
      (hC i).2.2, of.space]
    simp only [ShareLe.pow_inf]; order
  have sub : (mat (ξ i)).range ⊓ (T.tuple i).space.pow _ ≤ (t.pad.space i ⊓ (T.tuple i).space).pow _ := by grw [g.le, ShareLe.pow_inf]
  grw [h, quotRank_link_map_snd_le, im, ShareLe.pow_inf _ (c' i), image_inf_pow (by sites [oc' i]) (by sites [oc' i, ot i]), g'.image,
    ← inf_le_left (a := (t.starSequenceRelations T i ⊓ _).pow _) (b := (c' i).pow _), ← sup_inf_pow (by sites [oc' i, ot i]) (by sites [oc' i, ot i, od i]), excess_inf_inf, excess_self₃,
    Jets.excess_sup_eq_sub₄, sup_eq_left.2 sub, ShareLe.pow_inf (t.starSequenceRelations T i), excess_inf_eq_of_le₂ (by grw [inf_le_right]), excess_inf_eq_of_le₂ inf_le_right, excess_pow₄]
  simp

theorem len_le_twist {f : Matrix a b (Op X.Big)} (m : ∀ p q, X.field (f p q).graph) : ∃ t : X.Star ι, t.width = M.width ∧ (∀ p q, On t.pad.sitesᶜ (f p q).graph) ∧
    ∃ (κ : Type) (_ : Fintype κ) (x : κ → Op X.Big), (∀ q, x q ∈ t.gen.ops) ∧ M.len f ≤ T.len (twist f x) := by
  obtain ⟨U, u, o⟩ := exists_on_family fun p : a × b => (f p.1 p.2).graph
  wlog dm : Disjoint M.sites U generalizing M
  · obtain ⟨g, d⟩ := M.exists_move u
    simpa only [len_move] using! this _ d
  wlog dt : Disjoint T.sites (M.sites ∪ U) generalizing T
  · obtain ⟨g, d⟩ := T.exists_move (M.countable.union u)
    simpa only [len_move] using this _ d
  have := M.unit_pos; have := T.unit_pos
  obtain ⟨W, w, dw, c, hc⟩ := X.exists_ranks (T.countable.union (M.countable.union u)) (r := ![T.unit / (M.unit + T.unit), M.unit / (M.unit + T.unit)])
    (by simp [div_le_one, le_div_iff₀, add_pos, le_of_lt, *])
  obtain ⟨t, e, d, κ, _, x, hx, -, Θ, -, -, l, s, h⟩ := M.transfer T (f := fun _ : Unit => f) (fun _ => m) (fun _ p q => o (p, q)) u w (by sites) (by sites) (by sites)
    (hc 0).1 (hc 1).1 (by rw [(hc 0).2, (hc 1).2]; exact le_of_eq (by simp; ring))
  refine ⟨t, e, fun p q => by sites [o (p, q)], κ, ‹_›, x, hx, ?_⟩
  have ox (p q) : On (U ∪ t.pad.sites) (twist f x p q).graph := op_mul (On.inl (o (p, q.1))) (On.inr (t.sites_gen ▸ t.gen.on (hx q.2)))
  have k := congr(exc (packAlong b Θ) $(h ()))
  rw [inf_comm, excess_inf_eq_of_le₂ le_rfl, inf_comm, excess_inf_eq_of_le₂ le_rfl, Jets.excess_comap_eq, Jets.excess_comap_eq, map_snd_packAlong, map_fst_packAlong, s] at k
  replace k := k.ge.trans (excess_mono₃ (show (Θ.map .fst).right b ≤ (T.space ⊓ c 1).pow _ by grw [l]; intro; simp +contextual) le_rfl)
  have := M.on_Γ (on_ker fun p q => o (p, q)); have := T.on_Γ (on_ker ox); have := M.on_space; have := T.on_space; have := (hc 0).1.2; have := (hc 1).1.2
  rw [ShareLe.pow_inf, ShareLe.pow_inf, excess_inf_pow_left (by sites) (by sites), excess_inf_pow_left (by sites) (by sites), (hc 0).2, (hc 1).2] at k
  rw [M.len_eq fun p q => by sites [o (p, q)], T.len_eq fun p q => by sites [ox p q]]
  simp at k; field_simp at k ⊢; linarith

end SteinbergForms.Twigs.Stage.Root
