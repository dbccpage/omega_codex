import Gln.GaussianModel.Foundations.Integers.FinitenessCriterion.Defs
import Gln.GaussianModel.Foundations.CurveSquare.Smoothing.SupermodularMaxima
import Gln.GaussianModel.Foundations.Sites.Main

noncomputable section
namespace GaussianFoundations.Integers.Criterion
open Galois Lin.Sub Filter Topology
variable {L : Lin} [Tensor L] {ι κ : Type} [Finite ι] [Finite κ] {c ε : ℝ} {T : Set Site}

def HasComplements (L : Lin) [Ranked L] : Prop :=
  ∀ {ι : Type} [Finite ι] (U : L.Sub ι), ∀ ε > 0, ∃ V, rk (U ⊓ V) ≤ ε ∧ exc ⊤ (U ⊔ V) ≤ ε

theorem HasComplements.lift (h : HasComplements L) (X U : L.Sub Unit) (hε : 0 < ε) :
    ∃ X', rk X' ≤ exc X U + ε ∧ exc X (U ⊔ X') ≤ ε := by
  obtain ⟨V, a, b⟩ := h U ε hε
  refine ⟨V ⊓ (X ⊔ U), ?_, ?_⟩
  · unfold exc
    linarith [rk_sup_add_inf U (V ⊓ (X ⊔ U)), rk_mono (show U ⊔ V ⊓ (X ⊔ U) ≤ X ⊔ U by order),
      rk_mono (show U ⊓ (V ⊓ (X ⊔ U)) ≤ U ⊓ V by order)]
  · have := excess_mono₃ (le_top (a := X)) (le_refl (U ⊔ V))
    rw [← sup_inf_assoc_of_le _ le_sup_right]
    linarith [excess_inf_le₂ X (U ⊔ V) (X ⊔ U), excess_eq_zero₂.2 (le_sup_left : X ≤ X ⊔ U)]

variable [Complete L] (K : SubField L) {X U : L.Sub ι}

theorem exists_best (p : L.Sub ι → Prop) (f : L.Sub ι → ℝ) (C : ℝ) (top : p ⊤) (cl : IsClosed {X | p X})
    (lat : ∀ {X Y}, p X → p Y → p (X ⊔ Y) ∧ p (X ⊓ Y)) (cont : Continuous f) (bd : ∀ X, f X ≤ C)
    (super : ∀ X Y, f X + f Y ≤ f (X ⊔ Y) + f (X ⊓ Y)) : ∃ X, p X ∧ (∀ Y, p Y → f Y ≤ f X) ∧ ∀ Y, p Y → f X ≤ f Y → Y ≤ X := by
  let S : Super (L.Sub ι) := ⟨p, f, ⟨_, top⟩, fun h k => (lat h k).1, fun h k => (lat h k).2, fun _ _ => super .., ⟨C, fun X _ => bd X⟩,
    fun _ => cl.inter (isClosed_le continuous_const cont)⟩
  have e : S.H 0 = f (S.best 0) := by simpa using S.H_eq 0
  exact ⟨S.best 0, S.best_mem 0, fun Y h => by simpa [e] using S.le_H h 0, fun Y h l => S.le_best h (by simpa [Super.gap, e] using l)⟩

theorem exists_hull (X : L.Sub ι) : ∃ U, K U ∧ X ≤ U ∧ ∀ V, K V → X ≤ V → U ≤ V := by
  obtain ⟨U, h, m, -⟩ := exists_best (fun U => K U ∧ X ≤ U) (fun U => -rk U) 0 ⟨K.top, le_top⟩ ((K.closed ι).inter isClosed_Ici)
    (fun h k => ⟨⟨K.sup h.1 k.1, le_sup_of_le_left h.2⟩, K.inf h.1 k.1, le_inf h.2 k.2⟩) (by fun_prop) (by simp)
    fun U V => by linarith [rk_sup_add_inf U V]
  exact ⟨U, h.1, h.2, fun V k l => inf_eq_left.1 <| eq_of_le_of_rk_le inf_le_left <| neg_le_neg_iff.1 <| m _ ⟨K.inf h.1 k, le_inf h.2 l⟩⟩

def hull : Lax L L where
  toFun X := (exists_hull K X).choose
  map_top := top_le_iff.1 (exists_hull K ⊤).choose_spec.2.1
  map_bot := le_bot_iff.1 ((exists_hull K ⊥).choose_spec.2.2 _ K.bot le_rfl)
  le_comap {_ _ _ _ f X Y} l := have h := (exists_hull K Y).choose_spec
    (exists_hull K X).choose_spec.2.2 _ (K.comap h.1) (l.trans (comap_mono f h.2.1))

@[simp] theorem hull_mem (X : L.Sub ι) : K (hull K X) := (exists_hull K X).choose_spec.1
theorem le_hull (X : L.Sub ι) : X ≤ hull K X := (exists_hull K X).choose_spec.2.1
theorem hull_le {K : SubField L} (h : K U) (l : X ≤ U) : hull K X ≤ U := (exists_hull K X).choose_spec.2.2 U h l

theorem hull_map (f : Mat ι κ) (X : L.Sub ι) : hull K (X.map f) = (hull K X).map f :=
  (hull_le (K.map (hull_mem K X)) (map_mono f (le_hull K X))).antisymm ((hull K).map_le X f)

theorem hull_sup (X Y : L.Sub ι) : hull K (X ⊔ Y) = hull K X ⊔ hull K Y := by simp [Lin.Sub.sup_eq_map, hull_map]

@[simp] theorem perm_hull (g) (X : L.Sub ι) : perm g (hull K X) = hull K (perm g X) := by
  have l g (X : L.Sub ι) : hull K (perm g X) ≤ perm g (hull K X) := hull_le (by simp) ((perm g).mono (le_hull K X))
  exact le_antisymm (by simpa using (perm g).mono (l g⁻¹ (perm g X))) (l g X)

theorem on_hull : On T X → On T (hull K X) := fun ⟨S, l, c, h⟩ => ⟨S, l, c, fun g f => by rw [perm_hull, h g f]⟩

structure Degree (c : ℝ) : Prop where
  pos : 0 < c
  exc_le {ι : Type} [Finite ι] (X : L.Sub ι) {U} : K U → c * exc (hull K X) U ≤ exc X U

variable {K}

theorem Degree.rk_le (h : Degree K c) (X : L.Sub ι) : c * rk (hull K X) ≤ rk X := by simpa using h.exc_le X K.bot

theorem Degree.rk_inf_le (h : Degree K c) (X : L.Sub ι) (k : K U) : rk (U ⊓ X) ≤ c * rk U + (rk X - c * rk (hull K X)) := by
  have := h.exc_le X k
  rw [excess_eq_rank_sub_rank_inf₂ X, inf_comm] at this
  nlinarith [rk_le_rk_add_excess (hull K X) U, h.pos]

theorem Degree.of_unit (a : K.Ample) (pos : 0 < c) (h : ∀ X U : L.Sub Unit, K U → c * exc (hull K X) U ≤ exc X U) : Degree K c := by
  refine ⟨pos, fun {ι} _ X U k => ?_⟩
  obtain _ | _ := isEmpty_or_nonempty ι
  · rw [(excess_eq_zero₂ (a := hull K X)).2 fun x _ => Subsingleton.elim 0 x ▸ zero_mem U]; simp
  obtain ⟨S, cS, x, u⟩ := Site.exists_large ((eventually_on X).and (eventually_on U))
  obtain ⟨Φ, p, m, o⟩ := a.exists_packing ι cS
  replace x := On.indep_compl x o; replace u := On.indep_compl u o
  let ψ (V : L.Sub Unit) : L.Sub ι := pack (packAlong ι Φ) ((unpack Φ V).left ι)
  have e {X : L.Sub ι} (i : Indep X Φ) : ψ (pack Φ X) = X := by
    refine Eq.trans ?_ (((p.along ι).pack_inf_base _).trans (p.pack_left i))
    simp only [ψ, p.packs.unpack_pack]; congr 1; ext; simpa [forall_and] using fun _ => forall_comm
  have lip V V' : exc (ψ V) (ψ V') ≤ Nat.card ι * exc V V' := by
    rw [← p.packs.exc_unpack_unpack, ← excess_left₂]
    exact (excess_map_le₃ ..).trans <| (excess_inf_inf ..).trans (by rw [excess_self₃, zero_add]; exact excess_comap_le₄ ..)
  have l : hull K X ≤ ψ (hull K (pack Φ X)) := hull_le (K.pack (K.packAlong m) (K.left (K.unpack m (hull_mem ..)))) <|
    excess_eq_zero₂.1 <| le_antisymm (by simpa [e x, excess_eq_zero₂.2 (le_hull K (pack Φ X))] using lip (pack Φ X) (hull K (pack Φ X))) (exc_nonneg ..)
  have h1 := (excess_mono₃ l le_rfl).trans (lip _ (pack Φ U))
  have h2 := h (pack Φ X) _ (K.pack m k)
  rw [e u] at h1; rw [p.excess_pack_eq_div_card x u, le_div_iff₀ (by simpa using Nat.card_pos)] at h2
  nlinarith

theorem Degree.of_near (co : HasComplements L) (a : K.Ample) (pos : 0 < c)
    (h : ∀ X : L.Sub Unit, ∀ η > 0, ∃ U, K U ∧ c * rk U ≤ rk X + η ∧ exc X U ≤ η) : Degree K c := by
  refine .of_unit a pos fun X U k => ?_
  suffices ∀ s > 1, c * exc (hull K X) U ≤ s * exc X U from
    ge_of_tendsto (x := 𝓝[>] 1) (((continuous_mul_const _).tendsto' 1 _ (one_mul _)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall this)
  intro s hs
  obtain ⟨V, v, m, -⟩ := exists_best (fun V => K V ∧ U ≤ V) (fun V => -(c * rk V + s * exc X V)) 0 ⟨K.top, le_top⟩
    ((K.closed _).inter isClosed_Ici) (fun h k => ⟨⟨K.sup h.1 k.1, le_sup_of_le_left h.2⟩, K.inf h.1 k.1, le_inf h.2 k.2⟩) (by fun_prop)
    (fun V => by nlinarith [rk_nonneg V, exc_nonneg X V]) fun A B => by
      have : exc X (A ⊔ B) + exc X (A ⊓ B) ≤ exc X A + exc X B := by
        simp only [excess_swap₂ _ X]; linarith [Super.excess_submodular₃ A B X, rk_sup_add_inf A B]
      nlinarith [rk_sup_add_inf A B]
  have z : exc X V = 0 := by
    refine le_antisymm (le_of_not_gt fun p => ?_) (exc_nonneg ..)
    obtain ⟨η, hη, small⟩ := exists_pos_mul_lt (mul_pos (sub_pos.2 hs) p) (2 + 2 * s)
    obtain ⟨X', r, x⟩ := co.lift X V hη
    obtain ⟨W, w, r', x'⟩ := h X' η hη
    have : exc X (V ⊔ W) ≤ 2 * η := by linarith [excess_triangle₄ X (V ⊔ X') (V ⊔ W), excess_sup_sup V X' V W, excess_self₃ V]
    nlinarith [m (V ⊔ W) ⟨K.sup v.1 w, le_sup_of_le_left v.2⟩, rk_sup_le V W]
  have := excess_mono₃ (hull_le v.1 (excess_eq_zero₂.1 z)) (le_refl U)
  rw [excess_of_ge₂ v.2] at this
  nlinarith [m U ⟨k, le_rfl⟩]

theorem Degree.fill (h : Degree K c) (co : HasComplements L) {b : ℝ} {X : L.Sub Unit} (x : rk X < b * rk (hull K X)) (hε : 0 < ε) :
    ∃ E : L.Sub Unit, rk E ≤ b ∧ 1 - ε ≤ rk (hull K E) := by
  have hb : 0 < b := pos_of_mul_pos_left ((rk_nonneg X).trans_lt x) (rk_nonneg _)
  have hx : 0 < rk (hull K X) := pos_of_mul_pos_right ((rk_nonneg X).trans_lt x) hb.le
  by_contra! no
  have step (n : ℕ) : ∃ E : L.Sub Unit, rk E < b * rk (hull K E) ∧ n * (ε * rk (hull K X)) < rk (hull K E) := by
    induction n with
    | zero => exact ⟨X, x, by simpa using hx⟩
    | succ n i =>
      obtain ⟨E, e, l⟩ := i
      have s := no E (by nlinarith [rk_le_one (hull K E)])
      obtain ⟨S, cS, o, o'⟩ := Site.exists_large ((eventually_on X).and (eventually_on (hull K E)))
      obtain ⟨g, d⟩ := Site.exists_disjoint cS cS
      have ex {X : L.Sub Unit} (o : On S X) : exc (perm g X) (hull K E) = rk X * (1 - rk (hull K E)) := by
        rw [excess_eq_rank_sub_rank_inf₂, (On.indep (On.image o g) o' d.symm).rk_inf, Emb.rk_eq]; ring
      obtain ⟨η, hη, small⟩ := exists_pos_mul_lt (lt_min (sub_pos.2 e) (sub_pos.2 l)) (1 + b + c)
      rw [lt_min_iff] at small
      obtain ⟨X', r, x'⟩ := co.lift (perm g X) (hull K E) (mul_pos h.pos hη)
      have h1 : exc (perm g (hull K X)) (hull K (E ⊔ X')) ≤ η := le_of_mul_le_mul_left
        (perm_hull K g X ▸ (h.exc_le _ (hull_mem ..)).trans (le_trans (by rw [hull_sup]; gcongr; exact le_hull ..) x')) h.pos
      have h2 := excess_triangle₄ (perm g (hull K X)) (hull K (E ⊔ X')) (hull K E)
      rw [ex (on_hull K o), excess_of_ge₂ ((hull K).mono (le_sup_left : E ≤ E ⊔ X'))] at h2; rw [ex o] at r
      refine ⟨E ⊔ X', ?_, ?_⟩
      · nlinarith [rk_sup_le E X', mul_le_mul_of_nonneg_right x.le (sub_nonneg.2 (rk_le_one (hull K E)))]
      · push_cast; nlinarith [mul_pos hb hη, mul_pos h.pos hη]
  obtain ⟨n, hn⟩ := exists_lt_nsmul (mul_pos hε hx) 1
  obtain ⟨E, -, l⟩ := step n
  rw [nsmul_eq_mul] at hn; linarith [rk_le_one (hull K E)]

theorem exists_degree (co : HasComplements L) (a : K.Ample) (h : FiniteDegreeCondition K ⊤) : ∃ (c : ℝ) (E : ℕ → L.Sub Unit), Degree K c ∧
    Tendsto (fun m => rk (E m)) atTop (𝓝 c) ∧ Tendsto (fun m => rk (hull K (E m))) atTop (𝓝 1) := by
  obtain ⟨d, h⟩ := h
  have h0 : Degree K (max d 1)⁻¹ := .of_near co a (by positivity) fun X η hη => (h X trivial η hη).imp fun U u =>
    ⟨u.1, (inv_mul_le_iff₀ (by positivity)).2 (by nlinarith [le_max_left d 1, le_max_right d 1, rk_nonneg X, u.2.1]), u.2.2⟩
  obtain ⟨c, m, top⟩ : ∃ c, IsGreatest {c | ∀ X : L.Sub Unit, c * rk (hull K X) ≤ rk X} c :=
    ⟨_, IsClosed.isGreatest_csSup (by rw [Set.ofPred_forall]; exact isClosed_iInter fun X => isClosed_le (by fun_prop) (by fun_prop))
      ⟨_, h0.rk_le⟩ ⟨1, fun c h => by simpa using h ⊤⟩⟩
  have deg : Degree K c := .of_near co a (h0.pos.trans_le (top h0.rk_le)) fun X η hη =>
    ⟨_, hull_mem K X, by linarith [m X], (excess_eq_zero₂.2 (le_hull K X)).trans_le hη.le⟩
  have (n : ℕ) : ∃ E : L.Sub Unit, rk E ≤ c + 1 / (n + 1) ∧ 1 - 1 / (n + 1 : ℝ) ≤ rk (hull K E) := by
    have p : (0 : ℝ) < 1 / (n + 1) := by positivity
    obtain ⟨X, x⟩ := not_forall.1 (mt (@top _) (lt_add_of_pos_right c p).not_ge)
    exact deg.fill co (not_le.1 x) p
  choose E e e' using this
  have z := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have t : Tendsto (fun m => rk (hull K (E m))) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [sub_zero] using z.const_sub 1) tendsto_const_nhds e' fun _ => rk_le_one _
  exact ⟨c, E, deg, tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using t.const_mul c)
    (by simpa only [add_zero] using z.const_add c) (fun n => m (E n)) e, t⟩

end GaussianFoundations.Integers.Criterion
