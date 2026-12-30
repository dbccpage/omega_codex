import Gln.GaussianModel.RankTwo.Descent.Frames.Embeddings
import Gln.GaussianModel.RankTwo.Descent.Frames.Hall
import Gln.GaussianModel.MaassForms.RichFields.GenericMaps
import Gln.GaussianModel.MaassForms.Variety.StableHull.Petridis

namespace RankTwoForms.Descent.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {E E' F K N A M B C G : Ω.Sub Unit} {R : Set Site} {ε μ L t : ℝ}

theorem exists_shear (r : k.Rich) (e : k E) (e' : k E') (c : k K) (rank : rk E' = rk E) (sum : K ⊔ E' = K ⊔ E) :
    ∃ Θ, k Θ ∧ IsPacking Θ ∧ E ≤ turn Θ E' ∧ ∀ A : Ω.Sub Unit, turn Θ A ≤ K ⊔ A := by
  have o : ∀ a, old k (![E, E'] a) := Fin.forall_fin_two.2 ⟨le_baseConstantPart e, le_baseConstantPart e'⟩
  have same : ∀ a, exc K (![E, E'] a) = exc K E := by simp [exc, sum, rank]
  obtain ⟨D, d, l, size, gen⟩ := r.exists_general o c (exc_nonneg K E) (excess_le_rk₂ ..)
  simp only [same, min_self] at gen
  obtain ⟨Z, z, le, i⟩ := r.exists_common_compl_ge o (by simp [rank]) d fun a => rk_eq_zero.1 (by rw [inf_comm]; linarith [gen a, excess_eq_rank_sub_rank_inf₂ D (![E, E'] a)])
  have span : E' ≤ E ⊔ D := (le_sup_right.trans sum.le).trans (sup_le (excess_eq_zero₂.1 ((exc_sup_eq_sub_of_le l E).trans (sub_eq_zero.2 (gen 0).symm))) le_sup_left)
  let θ : Ω.Map Unit Unit := 1 - (projAlong (i 1) - projAlong (i 0))
  have near (x) : projAlong (i 1) x - projAlong (i 0) x ∈ D := by
    obtain ⟨a, m, b, n, s⟩ := Lin.Sub.mem_sup.1 (span (projAlong_mem (i 1) x))
    rwa [(projAlong_eq_iff (i 0)).2 ⟨m, by convert add_mem (sub_projAlong_mem (i 1) x) (le n) using 1; rw [← s]; abel⟩, ← s, add_sub_cancel_left]
  have inj : Function.Injective θ := (injective_iff_map_eq_zero θ).2 fun x h => by
    have h : x = projAlong (i 1) x - projAlong (i 0) x := sub_eq_zero.1 h
    have m : x ∈ Z := h ▸ le (near x)
    rwa [(projAlong_eq_zero _).2 m, (projAlong_eq_zero _).2 m, sub_self] at h
  have mem {A : Ω.Sub Unit} {y} : y ∈ turn θ.graph A ↔ ∃ x ∈ A, θ x = y := mem_turn.trans (by simp [Lin.Map.mem_graph, Unique.forall_iff])
  refine ⟨θ.graph, Class.HasMap.sub .one (.sub (hasMap_projAlong _ e' z) (hasMap_projAlong _ e z)), isPacking_iff_rk.2 ⟨by simp, by simp, ?_⟩,
    fun y m => mem.2 ⟨_, projAlong_mem (i 1) y, ?_⟩, fun A _ h => ?_⟩
  · simpa [Lin.Map.image, relImage_top] using θ.rk_image_eq ⊤ inj
  · change _ - (projAlong _ _ - projAlong _ _) = _
    rw [(projAlong_eq_self (i 1)).2 (projAlong_mem ..), Lin.Map.one_apply, sub_sub_cancel]
    exact (projAlong_eq_iff _).2 ⟨m, neg_sub y _ ▸ neg_mem (sub_projAlong_mem ..)⟩
  · obtain ⟨x, m, rfl⟩ := mem.1 h
    exact sub_mem (le_sup_right (a := K) m) (le_sup_left (b := A) (l (near x)))

theorem embeds_of_le (r : k.Rich) (e : k E) (f : k F) (c : k K) (l : E ≤ K ⊔ F) (room : rk E ≤ rk (F ⊓ K)) (small : 2 * exc K A ≤ ε * exc F A)
    (large : exc F A - exc E A + exc K A ≤ ε * exc F A) : Sys.Embeds k ε (sys E A) (sys F A) := by
  obtain ⟨E', e', le, rank, gen⟩ := r.exists_general (fun _ : Unit => le_baseConstantPart c) (k.inf f (Class.sup _ c e)) (rk_nonneg E)
    (room.trans (rk_mono (inf_le_inf_left _ le_sup_left)))
  have s : F ⊓ (K ⊔ E) ⊔ K = E ⊔ K := by rw [sup_comm, ← sup_inf_assoc_of_le _ le_sup_left, inf_eq_right.2 (sup_le le_sup_left l), sup_comm]
  have g := gen ()
  rw [show exc (F ⊓ _) K = exc E K by simp only [exc, s], min_eq_right (excess_le_rk₂ ..)] at g
  obtain ⟨Θ, t, p, into, near⟩ := exists_shear r e e' c rank (eq_of_le_of_rk_le (sup_le le_sup_left (le.trans inf_le_right)) (by simpa [exc, sup_comm] using g.ge))
  have d : exc (turn Θ A) A ≤ exc K A := (excess_mono₃ (near A) le_rfl).trans (by simp [exc])
  have d' : exc A (turn Θ A) ≤ exc K A := by rwa [excess_swap₂, ← turnEmb_apply p, Emb.rk_eq, add_sub_cancel_right, turnEmb_apply]
  refine ⟨⊤, _, k.top, fun e => by simpa [rk_bot] using congrArg rk e, ⟨Θ, F, A, t, p, (mul_one _).symm, rfl⟩,
    Sys.incl_sys (into.trans (by simpa [← turnEmb_apply p] using le.trans inf_le_left)) ?_ ?_⟩
  all_goals rw [show exc (turn Θ F) (turn Θ A) = exc F A by simp only [← turnEmb_apply p, Emb.excess_hom_eq]]
  · linarith [dist_inf_inf E A E (turn Θ A), dist_self E, dist_eq_excess_add_excess A (turn Θ A)]
  · linarith [excess_triangle₄ E (turn Θ A) A]

theorem exists_section (r : k.Rich) (g : k G) (b : old k B) (c : R.Countable) (o : On Rᶜ G) (o' : On Rᶜ B) (lo : 0 ≤ t) (hi : t ≤ exc G B) :
    ∃ C, k C ∧ C ≤ G ∧ On Rᶜ C ∧ rk C = t ∧ exc C B = t := by
  obtain ⟨C, m, l, size, gen⟩ := r.exists_general (fun _ : Unit => b) g lo (hi.trans (excess_le_rk₂ ..))
  obtain ⟨p, f, off⟩ := exists_perm_off_family c (X := ![G, B]) (Fin.forall_fin_two.2 ⟨o, o'⟩) fun _ : Unit => C
  obtain ⟨f, f'⟩ : perm p G = G ∧ perm p B = B := ⟨f 0, f 1⟩
  exact ⟨perm p C, by simpa, by rw [← f]; simpa, off (), by simpa, by rw [← f']; simp [gen (), hi]⟩

private theorem exists_inside {S T : Set Site} {u v : ℝ} (r : k.Rich) (s : S.Countable) (t : T.Countable) (d : Disjoint S T) (kc : k C) (ka : old k A) (km : k M) (kk : k K)
    (oc : On S C) (oa : On S A) (om : On T M) (e1 : ε < 1 / 2) (m0 : 0 < μ) (u0 : 0 < u) (v0 : 0 < v) (flat : (1 - ε) * μ * v ≤ rawHull k μ C A)
    (cost : exc (C ⊓ M) K ≤ u * (ε * μ * v)) : ∃ c U Z, k c ∧ k U ∧ k Z ∧ On Tᶜ c ∧ On Sᶜ U ∧ rk c = (1 - 2 * ε) * v ∧ exc c A = (1 - 2 * ε) * v ∧ rk U ≤ u ∧
      rk Z ≤ v * u ∧ c ⊓ M ≤ C ⊓ U ⊔ K ⊔ Z := by
  obtain ⟨W, w, ow⟩ := exists_on K
  obtain ⟨P, U, kp, ku, lp, -, ru, ou, op, min, span⟩ := exists_spanning (R := (S ∪ W) \ T) r t ((s.union w).mono Set.sdiff_subset) Set.disjoint_sdiff_left kc km kk
    (by sites) om (by sites) u0.le (mul_pos v0 u0)
  have codim : exc C P ≤ ε * μ * v := le_of_mul_le_mul_left (by linarith [exc_nonneg (P ⊓ M) K]) u0
  obtain ⟨c, kc', l, oc', rc, ec⟩ := exists_section (t := (1 - 2 * ε) * v) r kp ka t (op _ (On.compl oc d.symm) (by simp)) (On.compl oa d.symm) (by nlinarith)
    (le_of_mul_le_mul_left (by linarith [rawHull_le_add_excess (k := k) m0.le C P A, unnormalisedHull_le_mul (A := A) kp m0.le]) m0)
  obtain ⟨Z, kz, -, -, all, rz⟩ := r.exists_compl_in (X := P ⊓ U ⊔ K) (le_baseConstantPart (by in_class)) (k.inf kp km)
  exact ⟨c, U, Z, kc', ku, kz, oc', by clear op; sites, rc, ec, ru.trans_le (min_le_left ..), rz.trans_le span, by grw [l, ← all, inf_le_left (b := P ⊓ M), lp]⟩

private theorem embeds_of_sections {X Y : Sys Ω} (h : Sys.Embeds k ε (X * sys C A) (Y * sys G B)) (e : 0 ≤ ε) (c : k C) (g : k G) (a : exc C A = rk C) (b : exc G B = rk G)
    (p : 0 < rk C) (q : 0 < rk G) : Sys.Embeds k (2 * ε) X Y := by
  have free {U A : Ω.Sub Unit} (h : exc U A = rk U) : U ⊓ A = ⊥ := rk_eq_zero.1 (by linarith [excess_eq_rank_sub_rank_inf₂ U A])
  have first : Sys.Incl k 0 (sys C ⊥) (sys C A) := Sys.incl_sys le_rfl (by simp [free a]) (by simp)
  have last : Sys.Incl k 0 (sys G B) (sys G ⊥) := Sys.incl_sys le_rfl (by simp [free b]) (by simp)
  exact ((((first.mul_left X).of_mul_const c (by rintro rfl; simp at p)).embeds.trans h le_rfl).trans
    ⟨G, _, g, by rintro rfl; simp at q, .refl _, last.mul_left _⟩ (by positivity)).mono (by linarith)

theorem embeds_of_generating_subsystems (r : k.Rich) (v : (sys N A).Over k (old k)) (x : (sys M B).Over k (old k)) (kc : k C) (kg : k G) (lc : C ≤ N) (lg : G ≤ M)
    (i : Indep (C.prod (N.prod A)) (M.prod B)) (j : Indep G (N.prod A)) (e0 : 0 < ε) (e1 : ε < 1 / 2) (m0 : 0 < μ) (l0 : 0 < L)
    (flat : (1 - ε) * μ * exc N A ≤ rawHull k μ C A) (share : (1 - ε) * exc M B ≤ exc G B)
    (fills : rawHull k L (C ⊓ M ⊔ N ⊓ G) (A ⊔ B) ≤ rawHull k L N A * exc G B + ε ^ 2 * μ * exc N A * exc M B)
    (few : rawHull k L (C ⊓ M ⊔ N ⊓ G) (A ⊔ B) ≤ ε * L * exc N A * exc M B) (room : exc N A * rk M ≤ rk N * (ε * exc M B)) :
    Sys.Embeds k (32 * ε) (sys M B) (sys N A) := by
  obtain ⟨kn, ka, v⟩ := Sys.over_sys.1 v
  obtain ⟨km, kb, x⟩ := Sys.over_sys.1 x
  have both {S} {ι κ : Type} [Finite ι] [Finite κ] {X : Ω.Sub ι} {Y : Ω.Sub κ} : On S (X.prod Y) ↔ On S X ∧ On S Y :=
    ⟨fun u => ⟨by simpa using (On S).map (f := .fst) u, by simpa using (On S).map (f := .snd) u⟩, fun h => Class.prod _ h.1 h.2⟩
  obtain ⟨S, T, s, t, d, o, o'⟩ := i.exists_countable
  obtain ⟨S', og, o''⟩ := j
  simp only [both] at o o' o''
  obtain ⟨⟨oc, on, oa⟩, ⟨om, ob⟩, on', oa'⟩ := And.intro o (And.intro o' o'')
  clear o o' o'' i
  have s' : (S ∩ S'ᶜ).Countable := s.mono Set.inter_subset_left
  have ob' : On (S ∩ S'ᶜ)ᶜ B := by sites
  obtain ⟨g, kg', lg', og', rg, eg⟩ := exists_section r kg kb s' (by sites) ob' (exc_nonneg G B) le_rfl
  obtain ⟨h, kh, lh, oh, rh, -⟩ := exists_section r kg' kb s' og' ob' (mul_pos e0 x).le (by linear_combination share - eg + 2 * exc M B * e1.le)
  have prod {U} (u : On (S ∩ S'ᶜ)ᶜ U) : exc (N ⊓ U) (A ⊔ B) = exc N A * exc U B := excess_inf_sup_of_on_compl₂ (On.inter on on') (On.inter oa oa') u ob'
  obtain ⟨K, m⟩ : ∃ K, IsMinimiser k L (C ⊓ M ⊔ N ⊓ G) (A ⊔ B) K := ⟨_, isMinimiser (by in_class) l0.le _⟩
  have kk := m.mem
  have cost : exc (C ⊓ M) (K ⊔ N ⊓ g) ≤ ε ^ 2 * μ * exc N A * exc M B := by
    have := (le_unnormalisedHull_inf_sup (B := B) r l0.le kn kg' (On.inter on on') (On.inter oa oa') og' ob').trans (rawHull_le l0.le kk)
    refine (excess_mono₃ (le_sup_left (b := N ⊓ G)) le_rfl).trans ?_
    rw [exc_sup_eq_sub_of_le (le_sup_of_le_right (inf_le_inf_left _ lg'))]
    rw [eg] at this; linarith [m.eq]
  obtain ⟨c, U, Z, kc', ku, kz, oc', ou, rc, ec, ru, rz, inside⟩ := exists_inside (K := K ⊔ N ⊓ g) r s t d kc ka km (by in_class) oc oa om e1 m0 (mul_pos e0 x) v flat (by linarith only [cost])
  have small : exc (K ⊔ Z ⊔ N ⊓ U ⊔ N ⊓ h) (A ⊔ B) ≤ 4 * ε * (exc N A * exc M B) := by
    have : exc K (A ⊔ B) ≤ ε * (exc N A * exc M B) := le_of_mul_le_mul_left (by linarith only [m.mul_share_le, few]) l0
    grw [excess_sup_le₂, excess_sup_le₂, excess_sup_le₂, prod oh, prod (On.mono ou (by simp)), excess_le_rk₂ h, excess_le_rk₂ U, excess_le_rk₂ Z, rz, ru, rh]
    linarith only [this]
  have hi := mul_le_mul_of_nonneg_left (excess_mono₃ lg (le_refl B)) v.le
  have half : exc M B ≤ 2 * exc G B := by linear_combination 2 * share + 2 * exc M B * e1.le
  have half' := mul_le_mul_of_nonneg_left half (mul_pos e0 v).le
  refine (embeds_of_sections (ε := 16 * ε) ?_ (by positivity) kc' kg' (ec.trans rc.symm) (eg.trans rg.symm) (rc ▸ mul_pos (by linarith only [e1]) v)
    (by linarith only [half, rg, x])).mono (by linarith only [])
  rw [sys_mul om ob oc' (On.compl oa d.symm), sys_mul (On.inter on on') (On.inter oa oa') og' ob', sup_comm B]
  refine embeds_of_le (K := K ⊔ Z ⊔ N ⊓ U ⊔ N ⊓ h) r (by in_class) (by in_class) (by in_class) ?_ ?_ (by rw [prod og', eg]; linarith only [small, half']) ?_
  · grw [inf_comm, inside, lc]; clear * -; order
  · refine le_trans ?_ (rk_mono (le_inf (inf_le_inf_left N lh) le_sup_right))
    rw [(On.indep_compl om oc').rk_inf, (On.indep_compl (On.inter on on') oh).rk_inf, rc, rh]
    linarith only [room, mul_nonneg (mul_pos e0 v).le (rk_nonneg M)]
  · have := excess_inf_sup_of_on_compl₂ om ob oc' (On.compl oa d.symm)
    rw [ec, sup_comm] at this
    rw [prod og', eg, this]; linarith only [mul_pos e0 (mul_pos v x), small, half', hi]

variable (k) in
def IsRoof (V X C G D : Sys Ω) : Prop := ∃ N A M B C' G', sys N A = V ∧ sys M B = X ∧ sys C' A = C ∧ sys G' B = G ∧ sys (C' ⊓ M ⊔ N ⊓ G') (A ⊔ B) = D ∧
  k C' ∧ k G' ∧ C' ≤ N ∧ G' ≤ M ∧ Indep (C'.prod (N.prod A)) (M.prod B) ∧ Indep G' (N.prod A)

theorem IsRoof.embeds {V X C G D K : Sys Ω} {d : ℝ} (h : IsRoof k V X C G D) (r : k.Rich) (v : V.Over k (old k)) (x : X.Over k (old k)) (s : K.IsSub k V)
    (codim : V.size - K.size ≤ d) (e0 : 0 < ε) (e1 : ε < 1 / 2) (m0 : 0 < μ) (l0 : 0 < L) (flat : (1 - ε) * μ * V.rank + d ≤ C.raw k μ)
    (share : (1 - ε) * X.rank ≤ G.rank) (fills : D.raw k L + d * X.rank ≤ V.raw k L * G.rank + ε ^ 2 * μ * (V.rank / 2) * X.rank)
    (few : D.raw k L ≤ ε * L * (V.rank / 2) * X.rank) (room : 2 * X.size ≤ μ * (ε * X.rank)) : Sys.Embeds k (32 * ε) X K := by
  obtain ⟨N, A, M, B, C, G, rfl, rfl, rfl, rfl, rfl, kc, kg, lc, lg, i, j⟩ := h
  have both {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {X : Ω.Sub ι} {Y : Ω.Sub κ} {Z : Ω.Sub μ} (u : Indep (X.prod Y) Z) : Indep X Z ∧ Indep Y Z :=
    ⟨.of_apart (by simpa using (Apart Z).map (f := .fst) u), .of_apart (by simpa using (Apart Z).map (f := .snd) u)⟩
  obtain ⟨S, T, -, t, dis, o, o'⟩ := (Indep.symm ((Apart _).prod j (both i).2.symm)).exists_countable
  obtain ⟨K, kk, lk, ok, rfl⟩ := Petridis.exists_sub_off s t (On.compl (by simpa using (On S).map (f := .fst) o) dis.symm) (On.compl (by simpa using (On S).map (f := .snd) o) dis.symm)
  have ik := both (On.indep_compl o' ok)
  obtain ⟨kn, ka, p⟩ := Sys.over_sys.1 v
  have q := x.pos
  have := exc_nonneg G B
  have := rk_nonneg M
  simp only [Sys.rank_sys, Sys.size_sys, Sys.raw_sys_eq_unnormalisedHull, ← excess_of_ge₂ lk] at *
  have full : (1 - ε) * μ * exc N A ≤ rawHull k μ (C ⊓ K) A := by
    linarith [rawHull_le_add_excess (k := k) m0.le C (C ⊓ K) A, excess_self_inf₃ C K, excess_mono₃ lc (le_refl K)]
  have half : μ * (exc N A / 2) ≤ rawHull k μ K A := le_trans (by nlinarith [mul_pos m0 p]) (full.trans (unnormalisedHull_mono m0.le le_rfl inf_le_right le_rfl))
  have rank := le_of_mul_le_mul_left (half.trans (unnormalisedHull_le_mul kk m0.le)) m0
  have less : rawHull k L (C ⊓ K ⊓ M ⊔ K ⊓ G) (A ⊔ B) ≤ rawHull k L (C ⊓ M ⊔ N ⊓ G) (A ⊔ B) := by gcongr; exact inf_le_left
  refine embeds_of_generating_subsystems r (Sys.over_sys.2 ⟨kk, ka, by linarith⟩) x (k.inf kc kk) kg inf_le_right lg
    ((Apart _).prod ((both i).1.inf_left ik.2.symm) ((Apart _).prod ik.2.symm (both (both i).2).2)) (Indep.symm ((Apart _).prod ik.1.symm (both j.symm).2))
    e0 e1 m0 l0 (le_trans (mul_le_mul_of_nonneg_left (excess_mono₃ lk le_rfl) (by nlinarith)) full) share ?_ (by grw [less, few, rank]) ?_
  · grw [less, ← rank]
    linear_combination fills + exc G B * rawHull_le_add_excess (k := k) l0.le N K A + mul_le_mul codim (excess_mono₃ lg (le_refl B)) (exc_nonneg ..) ((exc_nonneg ..).trans codim)
  · grw [← half.trans (unnormalisedHull_le_rk m0.le), excess_mono₃ lk (le_refl A)]
    linear_combination exc N A / 2 * room

end RankTwoForms.Descent.Frames
