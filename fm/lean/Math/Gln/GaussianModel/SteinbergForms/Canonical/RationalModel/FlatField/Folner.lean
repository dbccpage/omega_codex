import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.FlatField.RationalSubspaces
import Gln.GaussianModel.SteinbergForms.Variety.FunctionField.ConstantApproximation

noncomputable section

namespace SteinbergForms.Canonical.Model

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Integers Lin.Sub Filter Topology Finset

theorem exists_near_max {α : Sort*} {P : α → Prop} (f : α → ℝ) {x c ε} (a : P x) (b : ∀ y, P y → f y ≤ c) (e : 0 < ε) : ∃ x, P x ∧ ∀ y, P y → f y ≤ f x + ε := by
  have : Nonempty {x // P x} := ⟨x, a⟩
  obtain ⟨x, l⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ x : {x // P x}, f x) e)
  exact ⟨x, x.2, fun y m => by linarith [le_ciSup (f := fun x : {x // P x} => f x) ⟨c, Set.forall_mem_range.2 fun x => b x x.2⟩ ⟨y, m⟩]⟩

variable {K : Lin} [Tensor K] [ValuedField K] {C : SubField K} {H S : Set Site} {s : ℝ} {A B T : K.Sub Unit}

def Saturated (C : SubField K) : Prop := ∀ (B : K.Sub Unit) c, (∀ t > 0, ∃ X, C X ∧ lat X ≤ sub B ⊔ ball t ∧ c ≤ rk X) → c ≤ rk (inside C B)

theorem exists_faithful (v : IsValued C) (sat : Saturated C) (z : inside C B = ⊥) (pos : 0 < s) :
    ∃ a p : K.Map Unit Unit, C a.graph ∧ Function.Bijective a ∧ Faithful C s p ∧ a.preimage B ≤ p.ker := by
  have few := mt (sat B (s / 2)) (by simpa [z])
  push Not at few
  obtain ⟨t, pt, few⟩ := few
  obtain ⟨Λ, ⟨m, lo, hi, int⟩, max⟩ := exists_near_max (P := fun Λ : K.Mod Unit => ModOver C Λ ∧ ball 0 ≤ Λ ∧ Λ ≤ ball (-s + -t) ∧ Λ ≤ sub B ⊔ ball 0) (len · (ball 0))
    ⟨ModOver.ball_zero, le_rfl, ball_le_ball (by linarith), le_sup_right⟩ (fun _ h => len_mono_left h.2.2.1 _) (half_pos (mul_pos pos pos))
  obtain ⟨a, c, bij, eq⟩ := v.exists_act m
  obtain ⟨e, -, fix, act⟩ := exists_proj_act (ball 0) (a.preimage B)
  refine ⟨a, 1 - e, c, bij, ⟨pos, by grw [act_sub_le, act]; simp, fun {S} r l k => ?_⟩, fun x h => by simp [fix x h]⟩
  have le : a.act S ≤ Λ := by grw [l, eq]
  have deep : a.act S ≤ sub B ⊔ ball s := by
    rw [← act_one S, ← sub_add_cancel 1 e]
    grw [act_add_le, k, l, act, inf_le_right, act_sup, act_ball, eq, int, act_sub, Lin.Map.image_preimage, inf_le_right]; simp
  have new := max (twist (-s) (a.act S ⊓ ball (-t)) ⊔ Λ) ⟨Class.sup _ (v.twist _ (Class.inf _ (ModOver.act c r) (v.modOver_ball _))) m, le_sup_of_le_right lo,
    sup_le (by grw [inf_le_right, twist_ball]) hi, sup_le (by grw [inf_le_left, deep]; simp) int⟩
  obtain ⟨X, x, in', red⟩ := v.exists_lat_le (v.twist t m)
  have top := few X x (by grw [in', int]; simp)
  rw [← ValuedField.red.rk_eq, red, fib_twist] at top
  have edge := le_mul_rk_lead Λ (by linarith : -s + -t ≤ -t)
  rw [inf_of_le_left hi] at edge
  rw [len_sup_eq _ Λ (ball 0), sup_of_le_left lo, ← len_twist_right s (a.act S ⊓ ball (-t)) Λ] at new
  grw [← len_act bij.1 S (ball s), act_ball, eq, len_triangle (a.act S) (a.act S ⊓ ball (-t)) (twist s Λ), len_inf, len_mono_left le (ball (-t))]
  nlinarith

def Folner (C : SubField K) (A : K.Sub Unit) : Prop := ∀ ε > 0, ∃ (g : _) (S : Set Site) (E B R : K.Sub Unit), S.Countable ∧ On S E ∧ On S B ∧ On Sᶜ (perm g A) ∧
  C E ∧ C R ∧ B < E ∧ R ≤ E ⊓ (B ⊔ perm g A) ∧ (rk A - ε) * exc E (inside C B) ≤ exc R (inside C B)

theorem Folner.exists_window (h : Folner C A) (v : IsValued C) (sat : Saturated C) (pos : 0 < s) :
    ∃ g p X, Faithful C s p ∧ Indep (perm g A) p.graph ∧ C X ∧ p.image X ≤ perm g A ∧ rk A - s ≤ rk X := by
  obtain ⟨g, S, E, B, R, cS, oE, oB, oA, e, r, lt, le, big⟩ := h s pos
  obtain ⟨T, l, cT, oA⟩ := On.exists_countable oA
  obtain ⟨U, cU, oR⟩ := exists_on R
  obtain ⟨c, rat, new⟩ := v.rich_valuedSubfield.exists_cancel (le_baseConstantPart (inside_mem B)) e ((inside_le B).trans_lt lt) cS (on_inside oB) oE (cT.union cU)
  obtain ⟨a, p, m, bij, f, ker⟩ := exists_faithful (B := c.down B) v sat (le_bot_iff.1 <| c.down_kernel (κ := Unit) ▸ fun y h => c.mem_down.2 fun i => by
    have := le_inside (A := B) (C.map (f := .pull fun _ : Unit => i) (C.relImage rat.1 (inside_mem (c.down B)))) <| map_le_iff.2 <|
      Lin.Map.image_le_iff.2 fun x h => by simpa [sup_of_le_left (inside_le B), Function.comp_def] using c.mem_down.1 (inside_le _ h) i
    simpa [Function.comp_def] using this (mem_map.2 ⟨_, Lin.Map.mem_image.2 ⟨y, h, rfl⟩, rfl⟩)) pos
  obtain ⟨V, cV, oa⟩ := exists_on a.graph
  obtain ⟨V', cV', op⟩ := exists_on p.graph
  obtain ⟨σ, fix, d⟩ := exists_perm_disjoint (cS.union c.countable) cT ((cV.union cV').mono Set.sdiff_subset) Set.disjoint_sdiff_left
  have d' : Disjoint (S ∪ c.new) (σ '' T) := Set.disjoint_right.2 <| by
    rintro _ ⟨x, m, rfl⟩ k; exact (show Disjoint (S ∪ c.new) T by sites).notMem_of_mem_right m (σ.injective (fix _ k) ▸ k)
  have keep {q : K.Map Unit Unit} (o : On (V ∪ V') q.graph) : q.image (perm σ (perm g A)) ≤ perm σ (perm g A) := by
    simpa using image_diag_le (p := q) (A := perm σ (perm g A)) (On.indep (On.image oA σ) o (by sites))
  have k : perm σ (c.down R) ≤ a.image (a.preimage (c.down B) ⊔ perm σ (perm g A)) := by
    grw [Lin.Map.image_sup, eq_of_le_of_rk_le (keep (On.inl oa)) (Lin.Map.rk_image_eq _ _ bij.1).ge, le, inf_le_right,
      c.down_sup_off (c.off_new oB) (by sites) (by simpa using lt.le), Hom.map_sup, On.fixed (c.on_down_of_subset (On.inl oB) le_sup_left le_sup_right) fix]
    simp [Lin.Map.image_preimage, (Lin.Map.surjective_iff _).1 bij.2]
  refine ⟨σ * g, p, a.preimage (perm σ (c.down R)), f, ?_, C.relPreimage m (C.perm_mem _ (rat.down (inside_mem _) r)), ?_, ?_⟩
  · rw [perm_mul]; exact On.indep (On.image oA σ) op (by sites)
  · grw [k, Lin.Map.preimage_image, (Lin.Map.injective_iff _).1 bij.1, ker, perm_mul]; simpa [Lin.Map.image_sup, Lin.Map.image_preimage] using keep (On.inr op)
  rw [Lin.Map.rk_preimage, (Lin.Map.surjective_iff _).1 bij.2, excess_of_ge₂ le_top, Emb.rk_eq, c.rk_down (by sites)]
  rw [excess_of_ge₂ ((inside_le B).trans lt.le), ← le_div_iff₀ c.pos] at big
  simpa [inf_of_le_left (le.trans inf_le_left)] using big

theorem excess_inside_step_lt {X Z : K.Sub Unit} {c : ℝ} (x : On S X) (z : On S Z) (t : On Sᶜ T) (a : On Sᶜ A)
    (h : ∀ R, C R → R ≤ X ⊓ (X ⊓ Z ⊔ A) → exc R (inside C (X ⊓ Z)) < c) : rk T * exc X (inside C (X ⊓ Z)) < exc (X ⊓ T) (inside C (X ⊓ T ⊓ (Z ⊔ A))) + c := by
  have on : On S (inside C (X ⊓ Z)) := on_inside (by sites)
  have step := h (inside C (X ⊓ T ⊓ (Z ⊔ A))) (inside_mem _) <| by
    grw [inside_le, inf_le_left (a := X) (b := T), le_inf_iff]
    exact ⟨inf_le_left, by
      have := inf_sup_pow (On.indep_compl x a) (On.indep_compl z a)
      rw [pow_unit] at this; exact this ▸ inf_le_inf_right _ le_sup_left⟩
  have tri := excess_triangle₄ (X ⊓ T) (inside C (X ⊓ T ⊓ (Z ⊔ A))) (inside C (X ⊓ Z))
  rw [excess_eq_rank_sub_rank_inf₂ _ (inside C (X ⊓ Z)), inf_right_comm X _ (inside ..), Indep.rk_inf (Q := T) (by sites), Indep.rk_inf (Q := T) (by sites), ← sub_mul, ← excess_eq_rank_sub_rank_inf₂] at tri
  linarith

theorem folner_of (t : C T) (le : A ≤ T) (c : S.Countable) (oT : On S T) (oA : On S A) {g : ℕ → Equiv.Perm Site} (d : Pairwise fun i j => Disjoint (g i '' S) (g j '' S))
    (h : ∀ ρ > exc T A, ∃ (n : ℕ) (V : Set Site) (E B R : _), V.Countable ∧ (∀ i, Disjoint V (g i '' S)) ∧ On V E ∧ On V B ∧ C E ∧ C R ∧
      R ≤ B ⊔ (range n).sup (fun j => perm (g j) A) ∧ exc (E ⊓ (range n).inf (fun j => perm (g j) T)) R < ρ ^ n * exc E B) : Folner C A := fun ε e => by
  obtain ⟨n, V, E, B, R, cV, off, oE, oB, mE, mR, l, lt⟩ := h _ (lt_add_of_pos_right _ e)
  have ρ := add_pos_of_nonneg_of_pos (exc_nonneg T A) e
  have pos : 0 < exc E B := pos_of_mul_pos_right ((exc_nonneg ..).trans_lt lt) (by positivity)
  by_contra! no
  let X i := E ⊓ (range i).inf (fun j => perm (g j) T)
  let Z i := B ⊔ (range i).sup (fun j => perm (g j) A)
  have key (i) : (C (X i) ∧ (exc T A + ε) ^ i * exc E B ≤ exc (X i) (inside C (X i ⊓ Z i))) ∧
      ∃ V : Set Site, V.Countable ∧ (∀ j ≥ i, Disjoint V (g j '' S)) ∧ On V (X i) ∧ On V (Z i) := by
    induction i with
    | zero => exact ⟨⟨by simpa [X], by simpa [X, Z] using excess_mono₃ le_rfl ((inside_le _).trans inf_le_right)⟩, V, cV, fun j _ => off j, by simpa [X], by simpa [Z]⟩
    | succ i ih =>
    obtain ⟨⟨m, big⟩, V, cV, off, x, z⟩ := ih
    have eX : X (i + 1) = X i ⊓ perm (g i) T := by simp only [X, range_add_one, inf_insert]; ac_rfl
    have eZ : Z (i + 1) = Z i ⊔ perm (g i) A := by simp only [Z, range_add_one, sup_insert]; ac_rfl
    have apart := off i le_rfl
    rw [eX, eZ]; generalize X i = X, Z i = Z at m big x z ⊢
    refine ⟨⟨C.inf m (C.perm_mem _ t), ?_⟩, _, cV.union (c.image (g i)), fun j l => (off j (by omega)).union_left (d (by omega)), by sites, by sites⟩
    have step := excess_inside_step_lt (C := C) (T := perm (g i) T) x z (On.compl (On.image oT _) apart) (On.compl (On.image oA _) apart) fun R r =>
      no (g i) V X (X ⊓ Z) R cV x (Class.inf _ x z) (On.compl (On.image oA _) apart) m r
        (inf_le_left.lt_of_ne fun k => (big.trans_lt' (by positivity)).not_ge (excess_eq_zero₂.2 (le_inside m k.ge)).le)
    rw [Emb.rk_eq] at step
    grw [pow_succ', mul_assoc, big, excess_of_ge₂ le]; linarith
  obtain ⟨⟨m, big⟩, -⟩ := key n
  grw [← le_inside (C.inf m mR) (inf_le_inf_left _ l)] at big
  exact lt.not_ge (by simpa [excess_eq_rank_sub_rank_inf₂] using big)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {V : Variety Ω G P} (F : V.Ground) {M : Frame Ω G P} {ψ φ : Cell G}

theorem folner_kernel (σ : SitedFieldEmbedding Ω K) (l : F.const ≤ C.preimage σ) (m : M ∈ F.frames) (f : V.Fits M ψ)
    (room : ∀ ε > 0, ∃ φ, ψ.Inside φ ∧ V.Fits M φ ∧ φ.area ≤ ψ.area + ε) (x : P) : Folner C (σ (M.K x ψ)) := by
  obtain ⟨g, k, -⟩ := exists_copies ℕ Set.countable_empty M.countable Set.countable_empty (by simp)
  refine folner_of (l (F.const_space m)) (σ.mono (M.K_le ..)) M.countable (σ.on M.on_space) (σ.on (M.on_K ..)) k.pairwise fun ρ lt => ?_
  have u := M.unit_pos
  rw [Emb.excess_hom_eq, V.exc_K f] at lt
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) M.unit
  obtain ⟨φ, i, fit, area⟩ := room ε e
  obtain ⟨β, box, ne, thin⟩ := (i.inGraphs.and (Cell.thin_ne_zero.and (V.thin_fits f.mem))).exists
  have a := φ.area_nonneg
  have pρ : 0 < ρ := by nlinarith
  let w := M.width + (M.width + V.bound • φ.peak)
  obtain ⟨n, one, few⟩ := ((eventually_ge_atTop 1).and (((tendsto_pow_const_mul_const_pow_of_lt_one (G.m * 2) (r := M.unit * φ.area / ρ) (by positivity)
    ((div_lt_one pρ).2 (by nlinarith))).mul_const (G.vol w)).eventually_lt_const (u := β.area) (by simpa using Cell.area_pos.2 ne))).exists
  have wide : M.width ≤ n • M.width := le_self_nsmul (fun k => (M.width_pos k).le) (by omega)
  obtain ⟨W, mem, width, off⟩ := F.exists_frame_off (Set.countable_iUnion fun i => M.countable.image (g i)) fun k => (M.width_pos k).trans_le (wide k)
  have fits {α} (f : V.Fits M α) : V.Fits W α := f.of_width_le (F.subset mem) (width ▸ wide)
  have d := Set.disjoint_iUnion_right.1 off
  have star := V.star_le (ι := range n) (T := W) (L := (M.move <| g ·)) (α := fun _ => φ) ⟨F.subset mem,
    by simpa only [width, sum_const, card_univ, Fintype.card_coe, card_range, smul_comm _ n] using nsmul_le_nsmul_right fit.wide n,
    fun _ => fit.move _, (d ·), fun _ _ h => k.pairwise (Subtype.val_injective.ne h)⟩
  refine ⟨n, _, σ W.space, σ (W.K x β), σ (univ.sup fun i : range n => W.D (M.move (g i)) φ), W.countable, d, σ.on W.on_space, σ.on (W.on_K ..), l (F.const_space mem),
    l (F.const.finsetSup fun i _ => F.const_D mem (F.move_mem m _) (d i) (fits fit) (fit.move _)), ?_, ?_⟩
  · rw [Hom.map_finsetSup]
    refine Finset.sup_le fun i _ => ?_
    grw [Frame.D_le_box _ _ x box, Frame.box, inf_le_left, inf_le_right, Hom.map_sup, ← le_sup i.2]; simp
  have top : σ W.space ⊓ (range n).inf (fun j => perm (g j) (σ M.space)) = σ (W.space ⊓ univ.inf fun i : range n => (M.move (g i)).space) := by simp [← inf_attach (range n)]
  have u := W.unit_pos
  have vol : G.vol (W.width + ∑ i : range n, ((M.move (g i)).width + V.bound • φ.peak)) = n ^ (G.m * 2) * G.vol w := by
    simp only [width, Frame.move_width, sum_const, card_univ, Fintype.card_coe, card_range, ← nsmul_add]
    simp only [DimGroup.vol, w, Fin.prod_univ_two, Pi.smul_apply, nsmul_eq_mul, mul_pow]; ring
  grw [top, Emb.excess_hom_eq, Emb.excess_hom_eq, star, V.exc_K (fits thin), vol]
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left few u) (pow_pos pρ n))
  simp [div_pow]; field_simp

end SteinbergForms.Canonical.Model
