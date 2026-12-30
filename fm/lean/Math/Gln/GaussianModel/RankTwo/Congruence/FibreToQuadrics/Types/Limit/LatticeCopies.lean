import Gln.GaussianModel.RankTwo.Congruence.FibreToQuadrics.Types.Limit.DirectSumProportions
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HullAtDepth

noncomputable section
namespace RankTwoForms.Congruence.Limit
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] {ι κ P : Type} [Finite ι] [Finite κ] {T : Set Site} {θ θ₀ x Λ : ℝ}

theorem preimage_sup_pow {g : K.Map ι κ} {X Q} (o : On T g.graph) (x : On T X) (q : On Tᶜ Q) : g.preimage (X ⊔ pow κ Q) = g.preimage X ⊔ Q.pow ι := by
  have i := On.indep o q disjoint_compl_right
  refine le_antisymm ?_ (sup_le (by gcongr; exact le_sup_left) fun u m => ?_)
  · simpa only [sup_comm, relImage_relSymm, Lin.Map.preimage] using (Descent.flat_of_tensor Q).relImage_sup_le (R := g.graph.relSymm)
      (On.indep x q disjoint_compl_right) (On.indep (Class.relSymm _ o) q disjoint_compl_right)
  obtain ⟨v, a, b⟩ := mem_map_fst.1 ((SetLike.ext_iff.1 (map_inf_pow i .fst) u).2 ⟨mem_map_fst.2 ⟨g u, by simp⟩, m⟩)
  obtain rfl : v = g u := (Lin.Map.mem_graph.1 a).symm
  exact Lin.Map.mem_preimage.2 (le_sup_right (a := X) (mem_pow.2 fun k => mem_pow.1 b (.inr k)))

theorem excess_map_eq_excess_comap₂ {L : Lin} [Ranked L] (f : Mat ι κ) (X : L.Sub ι) (Y) : exc (X.map f) Y = exc X (Y.comap f) := by
  have := rk_exact f (X ⊓ Y.comap f)
  rw [map_inf_comap, inf_assoc, inf_eq_right.2 (Lin.Sub.comap_mono f bot_le)] at this
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [rk_exact f X]

theorem excess_preimage_eq_image (g : K.Map ι κ) (X Y) : exc X (g.preimage Y) = exc (g.image X) Y := by
  have h {μ : Type} [Finite μ] (f : Mat _ μ) Z : exc ((g.graph ⊓ X.comap .fst).map f) Z = exc (g.graph ⊓ X.comap .fst) (Z.comap f) := excess_map_eq_excess_comap₂ ..
  have a : (g.graph ⊓ X.comap .fst).map .fst = X := by ext; rw [mem_map_fst]; simp
  have b : (g.graph ⊓ X.comap .fst).map .snd = g.image X := by ext; rw [mem_map_snd]; simp [and_comm, eq_comm]
  nth_rw 1 [← a]
  rw [← b, h, h, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
  congr 2; ext; simp +contextual [Lin.Map.mem_graph, Function.comp_def]

variable [ValuedField K] (w : Weight P)

theorem len_preact (g : K.Map ι κ) (X N) (v : g.act X ≲ N) : len X (g.submodulePreimage N) = len (g.act X) N := by
  have k : sub g.ker ≤ g.submodulePreimage N := by simpa only [preact_act, bot_sup_eq] using preact_mono g (show g.act ⊥ ≤ N by simp)
  have : X ≲ g.submodulePreimage N := v.imp fun _ h => act_le_iff.1 (by simpa using h)
  rw [← sup_of_le_left k, ← len_act_act g _ _ (by rwa [sup_of_le_left k]), ← top_inf_eq (g.submodulePreimage N), act_inf_preact, inf_comm, len_inf_of_le (act_mono _ le_top)]

theorem excMod_preimage_le (g : K.Map ι κ) {Z J} {B : P → K.Sub κ} (c : g.act (ball 0) ≋ lat Z) (p : 0 < θ) (p₀ : 0 < θ₀)
    (h : ∀ H > 0, (w fun z => excMod H (g.image J) (B z)) ≤ x) :
    (w fun z => excMod θ J (g.preimage (B z))) ≤ x + w fun z => exc Z (B z) - excMod θ₀ Z (B z) := by
  obtain ⟨s, up⟩ := within_ball_iff.1 (c.1.trans (lat_within_ball Z 0))
  obtain ⟨t, lo⟩ := c.2
  have range : g.image ⊤ = Z := by simpa using c.1.span_le.antisymm c.2.span_le
  refine ge_of_tendsto (by simpa only [add_zero] using (tendsto_id.const_div_atTop ((t - s) * w fun z => excMod θ₀ Z (B z))).const_add _) ?_
  filter_upwards [eventually_ge_atTop θ, eventually_ge_atTop (θ₀ + t - s)] with H l l₀
  have q := p.trans_le l
  grw [← h H q, ← div_mul_eq_mul_div, ← w.const_mul, ← w.map_add, ← w.map_add]
  refine w.mono' (by fun_prop) (by fun_prop) fun z => ?_
  generalize B z = B
  set M := g.act (ball 0)
  have le J : g.act (lat J) ≤ M := act_mono _ (lat_le_ball _)
  have eq J : H * excMod H J (g.preimage B) = len (g.act (lat J)) (sub B ⊔ twist H M) := by
    have := le J
    rw [mul_excMod _ _ q, ← len_preact _ _ _ (by within)]
    congr 1
    refine le_antisymm (act_le_iff.1 ?_) fun u m => ?_
    · rw [act_sup, act_ball g H, ← preact_sub]; exact sup_le_sup_right (act_le_iff.2 le_rfl) _
    obtain ⟨a, ha, _, hb, e⟩ := mem_sup.1 ((mem_preact _).1 m)
    obtain ⟨b, hb', rfl⟩ := (mem_act _).1 ((act_ball g H).ge hb)
    exact Lin.Sub.mem_sup.2 ⟨u - b, (preact_sub g B).le ((mem_preact _).2 (by rwa [map_sub, ← e, add_sub_cancel_right])), b, hb', by simp⟩
  have tw : sub B ⊔ twist H M ≤ sub B ⊔ ball (H + s) := by grw [up]; simp
  have lj := le J
  have a := (eq J).trans (len_eq_of_le_right _ tw)
  have b := (eq ⊤).trans (len_eq_of_le_right _ tw (by simp only [lat_top]; within))
  have d : len (g.act (lat J) ⊓ (sub B ⊔ ball (H + s))) (sub B ⊔ twist H M) ≤ len (M ⊓ (sub B ⊔ ball (H + s))) (sub B ⊔ twist H M) :=
    len_mono_left (inf_le_inf_right _ lj) _
  have shift X u v : len (twist u (lat X)) (sub B ⊔ ball v) = len (lat X) (sub B ⊔ ball (v - u)) := by rw [len_twist_left ..]; simp [neg_add_eq_sub]
  have e : len (g.act (lat J)) (sub B ⊔ ball (H + s)) ≤ H * excMod H (g.image J) B := by
    rw [mul_excMod _ _ q]
    refine (len_mono_left (Y := twist s (lat (g.image J))) ?_ _).trans (by rw [shift, add_sub_cancel_right])
    rw [twist_lat, ← act_sub]; exact le_inf (act_mono _ inf_le_left) (lj.trans up)
  have f : (H + s - t) * excMod θ₀ Z B ≤ len M (sub B ⊔ ball (H + s)) := by
    refine le_trans ?_ (len_mono_left lo _)
    rw [shift, ← mul_excMod _ _ (by linarith)]; gcongr <;> linarith
  have top : excMod H ⊤ (g.preimage B) ≤ exc Z B := (reducedExcess_le_excess _ _ q).trans (by rw [excess_preimage_eq_image, range])
  rw [lat_top] at b
  grw [excMod_mono _ _ l p]
  refine le_of_mul_le_mul_left ?_ q
  rw [id, mul_add, ← mul_assoc, mul_div_cancel₀ _ q.ne']
  nlinarith

theorem exists_generators (g : K.Map ι κ) {M} (c : M ≋ lat g.range) :
    ∃ (G : K.Map ι κ) (β : K.Map ι ι), Function.Bijective β ∧ G.comp β = g ∧ G.act (ball 0) = M := by
  obtain ⟨C, -, i⟩ := (rich_top (Ω := K)).exists_isCompl (X := g.ker) (le_baseConstants_of_swaps rich_top.swaps trivial)
  have s : span M = g.range := by simpa using c.1.span_le.antisymm c.2.span_le
  have k : core M = ⊥ := core_eq_bot (c.1.trans (lat_within_ball _ 0))
  obtain ⟨a, b, e⟩ := exists_act_lat (M := g.submodulePreimage M ⊓ sub C ⊔ lat g.ker) (A := ⊤) (by simpa [k, Lin.Map.ker] using i.inf_eq_bot)
    (by simp [s, show g.preimage g.range = ⊤ by ext; simp, i.symm.sup_eq_top])
  obtain ⟨a, rfl⟩ := Lin.Map.isUnit_iff.2 b
  refine ⟨g.comp a, ↑a⁻¹, Lin.Map.isUnit_iff.1 a⁻¹.isUnit, by ext u : 1; exact congrArg g congr($a.mul_inv u), ?_⟩
  have z : g.act (lat g.ker) = ⊥ := le_bot_iff.1 ((act_mono _ inf_le_left).trans (by rw [act_sub, Lin.Map.image_preimage]; simp))
  rw [act_comp, ← lat_top, e, act_sup, z, sup_bot_eq, inf_comm, act_inf_preact, act_sub, inf_eq_right]
  refine (le_sub_span M).trans (Lax.mono _ (s.le.trans fun _ m => ?_))
  obtain ⟨u, m', rfl⟩ := Lin.Map.mem_image.1 m
  obtain ⟨u, hu, v, hv, rfl⟩ := Lin.Sub.mem_sup.1 (i.sup_eq_top.ge m')
  exact Lin.Map.mem_image.2 ⟨v, hv, by simp_all⟩

theorem hullAt_act_le (g : K.Map ι κ) {M} {A : P → K.Sub ι} {B} (b : M ≲ ball 0) (le : ∀ᶠ z in w.ae, A z ≤ g.preimage (B z)) (p : 0 < θ) (l : 0 ≤ Λ) :
    w.hullAt θ Λ (g.act M) B ≤ w.hullAt θ Λ M A := by
  refine div_le_div_of_nonneg_right (w.le_lenHull fun J j v => ?_) p.le
  have k := act_mono g j
  refine (w.lenHull_le Λ _ k (v.act g)).trans (add_le_add (len_act_le ..) (mul_le_mul_of_nonneg_left
    (w.mono_ae (le.mono fun z le => ?_) (bdd_len ..) (bdd_len ..)) l))
  have : J ≲ vanish M A (fun _ => θ) z := by unfold vanish; within
  refine (len_mono_right _ ?_ (this.act g)).trans (len_act_le g _ _ this)
  simp only [vanish, act_sup, act_twist, act_sub]
  gcongr; exact Lin.Map.image_le_iff.2 le

theorem mul_hullAt_le {M : K.Mod Unit} {A : P → K.Sub Unit} (p : 0 < θ) (l : 0 ≤ Λ) (n : ℕ) :
    n * w.hullAt θ Λ M A ≤ w.hullAt θ Λ (M.pow (Fin n)) fun z => (A z).pow _ := by
  induction n with
  | zero => simpa using w.hullAt_nonneg ..
  | succ n ih =>
  grw [Nat.cast_succ, add_one_mul, ih, Weight.hullAt, Weight.hullAt, ← add_div]
  refine div_le_div_of_nonneg_right (w.le_lenHull fun J j v => ?_) p.le
  let f : Mat (Fin (n + 1)) (Fin n) := .pull Fin.succ
  let e : Mat (Fin (n + 1)) Unit := .pull fun _ => 0
  have hf (X : K.Mod Unit) : (X.pow _).map f = X.pow _ :=
    le_antisymm (map_le_iff.2 (pow_le_comap ..)) fun u m => mem_map.2 ⟨Fin.cons 0 u, by simpa [Fin.forall_fin_succ] using m, by ext; simp [f]⟩
  have he (X : K.Mod Unit) : (X.pow _ ⊓ ker f).map e = X := le_antisymm (map_le_iff.2 (inf_le_left.trans (by simpa using pow_le_comap X e)))
    fun u m => mem_map.2 ⟨Fin.cons (u ()) 0, by simpa [Fin.forall_fin_succ, f, funext_iff] using m, by ext; simp [e]⟩
  have split {Y Z : K.Mod _} (v : Y ≲ Z) : len (Y.map f) (Z.map f) + len ((Y ⊓ ker f).map e) ((Z ⊓ ker f).map e) ≤ len Y Z := by
    grw [len_map_le e _ _, len_map_map f _ _, ← len_inf Y Z, ← len_split (ker f) (inf_le_left : Y ⊓ Z ≤ Y), add_comm]
    exact add_le_add (len_congr_right (by order)).le (len_mono_right _ (by order))
  have van m z : vanish (M.pow (Fin m)) (fun z => (A z).pow _) (fun _ => θ) z = (vanish M A (fun _ => θ) z).pow _ := by simp [vanish, Lin.Sub.pow_sup]
  have j₁ : J.map f ≤ M.pow _ := by grw [j, hf]
  have j₂ : (J ⊓ ker f).map e ≤ M := by grw [j, he]
  grw [w.lenHull_le Λ _ j₁ (hf M ▸ by within), w.lenHull_le Λ _ j₂ (by nth_rw 1 [← he M]; within), ← split v, hf, he, add_add_add_comm, ← mul_add]
  gcongr
  rw [Weight.lenShare, Weight.lenShare, ← w.map_add]
  refine w.mono' ((bdd_len ..).add (bdd_len ..)) (bdd_len ..) fun z => ?_
  simpa only [van, hf, he] using split (Y := J) (Z := vanish (M.pow _) (fun z => (A z).pow _) (fun _ => θ) z) (by unfold vanish; within)

end RankTwoForms.Congruence.Limit
