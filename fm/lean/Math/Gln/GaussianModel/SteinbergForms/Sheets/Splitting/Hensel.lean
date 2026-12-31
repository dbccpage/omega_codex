import Gln.GaussianModel.SteinbergForms.Sheets.Defs
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.OperatorMatrices
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Extension
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Length.BoundedLattices

noncomputable section

namespace SteinbergForms.Sheets.Split
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree SteinbergRankThree.Bop Lin.Sub
open Maass.Reduction.ValuationRanks.Valuations (HasValue diag diag_apply)

variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

def block {L : Lin} (f : α × β → L.Map Unit Unit) : L.Map β α :=
  (Lin.Map.ofMat (.of fun x u => ∑ v, x ((u, v), ()))).comp ((Lin.Map.pi f).comp (.ofMat (.pull (·.1.2))))

theorem block_mem {L : Lin} {C : Class L} {f : α × β → L.Map Unit Unit} (m : ∀ p, C (f p).graph) :
    C (block f).range ∧ ∀ {L' : Lin} (τ : PHom C L') {g : α × β → _}, (∀ p, τ (f p).graph = Lin.Map.graph (g p)) → τ (block f).range = (block g).range := by
  simp only [Lin.Map.range, Lin.Map.image, block, Lin.Map.pi, Lin.Map.graph_comp, Lin.Map.graph_tuple, Lin.Map.graph_ofMat, relImage, relComp, relOfMat, relSymm, Lin.Sub.ker]
  exact ⟨by in_class, fun τ _ t => by
    simp (disch := (intros; in_class)) only [PHom.map_map, PHom.map_comap, PHom.map_inf, PHom.map_inter, PHom.map_top, PHom.map_bot, t]⟩

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K]

theorem toMap_eq_block (A : Matrix α β (Bop K)) : toMap A = block fun p => Bop.val (A p.1 p.2) := by ext; simp [toMap_apply, block]

theorem exists_act_eq (M : K.Mod α) (w : M ≲ ball 0 := by within) : ∃ f : K.Map α α, f.act (ball 0) = M :=
  let ⟨_, h⟩ := SteinbergRankThree.Bundles.exists_matMap_act w; ⟨_, h⟩

theorem diag_eq {L : Lin} (f : L.Map Unit Unit) (x u) : diag α f x u = f (fun _ => x u) () := by rw [diag_apply]

theorem onMap_diag {L L' : Lin} (φ : Hom L L') (f : L.Map Unit Unit) : φ.onMap (diag α f) = diag α (φ.onMap f) := by
  simp [Maass.Reduction.ValuationRanks.Valuations.diag]

theorem act_diag_pow (f : K.Map Unit Unit) (M : K.Mod Unit) : (diag α f).act (M.pow α) = (f.act M).pow α := by
  ext y
  simp only [mem_act, mem_pow, onMap_diag]
  refine ⟨fun ⟨x, m, e⟩ u => ⟨_, m u, by ext; rw [← e, diag_eq]⟩, fun h => ?_⟩
  choose x m e using h
  exact ⟨(x · ()), m, funext fun u => (diag_eq ..).trans (congrFun (e u) ())⟩

theorem lat_graph {f : K.Map β α} (h : f.act (ball 0) ≤ ball 0) : (lat f.graph).map .snd = f.act (ball 0) := by
  rw [IsScalingEmbedding.lat_map_snd, ← act_eq_relImage, inf_eq_left.2 h]

theorem mod_act {K' : Lin} [Tensor K'] [ValuedField K'] {j : SitedFieldEmbedding K K'} (h : IsScalingEmbedding j 1) (f : K.Map β α) (M) : h.mod (f.act M) = (j.onMap f).act (h.mod M) := by
  rw [act_eq_relImage, act_eq_relImage, Hom.map_relImage, h.mod_sub, Hom.map_graph j.toHom]

variable [AdicField σ K] {𝒦 : Ultrafilter ℕ} {P P' : Power K 𝒦} (F : Fibre P) {r s : ℝ}

theorem norm_sample (a : Form K) (i) : ‖(F.sample a).1 i‖ ≤ 1 := (norm_le_one_iff (a := (F.sample a).1 i)).2 ((F.sample a).2.1 i)

theorem norm_value (a : Form K) : ‖F.value a‖ ≤ 1 := (norm_le_one_iff (a := F.value a)).2 (divisible_limOp ..)

theorem value_const (c : Bop K) (h) : Bop.val (F.value (.const c h)) = P.diag.onMap (Bop.val c) :=
  Lin.Map.graph_injective ((graph_limOp ..).trans ((P.V.diag_apply one_pos (Bop.val c).graph).symm.trans (Hom.map_graph P.diag.toHom)))

def eval (A : Matrix α β (Form K)) : P.V.K.Map β α := toMap (A.map F.value)

theorem eval_mul (A : Matrix α β (Form K)) (B : Matrix β γ (Form K)) : eval F (A * B) = (eval F A).comp (eval F B) := by
  rw [eval, Matrix.map_mul, toMap_mul]; rfl

theorem eval_add (A B : Matrix α β (Form K)) : eval F (A + B) = eval F A + eval F B := by rw [eval, Matrix.map_add _ (map_add _), toMap_add]; rfl

theorem eval_sub (A B : Matrix α β (Form K)) : eval F (A - B) = eval F A - eval F B := by rw [eq_sub_iff_add_eq, ← eval_add, sub_add_cancel]

theorem eval_diagonal [DecidableEq α] (a : Form K) : eval F (.diagonal fun _ : α => a) = diag α (Bop.val (F.value a)) := by
  ext x u
  rw [eval, toMap_apply, Finset.sum_eq_single u (fun v _ n => by simp [n.symm])] <;> simp [diag_eq]

theorem eval_one [DecidableEq α] : eval F (1 : Matrix α α (Form K)) = 1 := (eval_diagonal F 1).trans (by ext; simp)

theorem eval_le (A : Matrix α β (Form K)) : (eval F A).act (ball 0) ≤ ball 0 := act_toMap_le fun _ _ => by simpa using norm_value ..

theorem exists_terms (A : Matrix α β (Form K)) : ∃ _ : HasLim fun i => (toMap (A.map fun a => (F.sample a).1 i)).graph,
    P.V.lim (fun i => (toMap (A.map fun a => (F.sample a).1 i)).graph) = (eval F A).graph := by
  have h (p : α × β) := Limit.hasValue_iff.2 (graph_limOp P.V (F.sample (A p.1 p.2))).symm
  simp only [eval, toMap_eq_block, Matrix.map_apply]
  refine ⟨?_, .trans (congrArg (P.V.point ·) ?_) ((HasValue.ofMat _).comp ((HasValue.pi h).comp (.ofMat _)))⟩ <;>
    simp only [block, Lin.Map.pi, Lin.Map.graph_comp, Lin.Map.graph_tuple]
  exacts [inferInstance, by simp]

theorem value_mem (a : Form K) : F.field (Bop.val (F.value a)).graph := SubField.sup_right (SubField.mem_iSup a (SubField.single_self _))

theorem diag_mem {ι : Type} [Finite ι] (X : K.Sub ι) : F.field (P.diag X) := SubField.sup_left (P.diag.range_self X)

theorem eval_mem (A : Matrix α β (Form K)) : F.field (eval F A).range ∧ ∀ {F' : Fibre P'} {τ}, F.IsTransport F' τ → τ (eval F A).range = (eval F' A).range := by
  have m (p : α × β) := value_mem F (A p.1 p.2)
  simp only [eval, toMap_eq_block]
  exact ⟨(block_mem m).1, fun t => (block_mem m).2 _ fun _ => t.value _⟩

theorem exists_const {f : K.Map β α} (h : f.act (ball 0) ≤ ball 0) : ∃ A, ∀ (P : Power K 𝒦) (F : Fibre P), eval F A = P.diag.onMap f := by
  obtain ⟨A, rfl, l⟩ := exists_toMap h
  exact ⟨.of fun u v => .const _ (l u v), fun P F => by ext; simp [eval, toMap_apply, onMap_toMap_apply, value_const]⟩

def Small (r : ℝ) (A : Matrix α β (Form K)) : Prop := ∀ u v k, ∀ z ∈ disc k, ‖(A u v k).1 z‖ ≤ r

theorem small_one (A : Matrix α β (Form K)) : Small 1 A := fun u v k z m => (norm_le_one_iff (a := (A u v k).1 z)).2 ((holo_le_terms (A u v k).2).1 ⟨z, m⟩)

theorem Small.mul {A : Matrix α β (Form K)} {B : Matrix β γ (Form K)} (a : Small r A) (b : Small s B) (p : 0 ≤ r) (q : 0 ≤ s) : Small (r * s) (A * B) := fun u v k z m => by
  simp only [Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun w _ => norm_mul_le_of_le (a _ _ _ _ m) (b _ _ _ _ m)

theorem Small.pow [DecidableEq α] {A : Matrix α α (Form K)} (a : Small r A) (p : 0 ≤ r) : ∀ n, Small (r ^ n) (A ^ n)
  | 0 => by simpa using small_one _
  | n + 1 => by simpa only [pow_succ] using (a.pow p n).mul a (by positivity) p

theorem eval_le_ball {A : Matrix α β (Form K)} {t : ℝ} (p : 0 < t) (h : ∀ᶠ k in atTop, ∀ u v, ∀ z ∈ disc k, ‖(A u v k).1 z‖ ≤ (ℓ : ℝ) ^ (-t)) :
    (eval F A).act (ball 0) ≤ ball t := by
  obtain ⟨_, e⟩ := exists_terms F A
  have := P.V.test_lim_le (θ := t) (c := 0) (f := .snd) (X := fun i => (toMap (A.map fun a => (F.sample a).1 i)).graph)
    (((tendsto_fst_uiter.mono_right P.free).eventually h).mono fun i h => by
      rw [Tests.of, test, len_of_le, zero_div]
      rw [IsScalingEmbedding.lat_map_snd, ← act_eq_relImage, mul_one]
      exact inf_le_of_left_le (act_toMap_le fun u v => h u v _ (F.level_mem ..)))
  rw [e, test, lat_graph (eval_le F A), div_le_iff₀ p, zero_mul] at this
  exact le_of_len (by within [eval_le F A]) this

theorem Small.exists_inverse [DecidableEq α] {A : Matrix α α (Form K)} (a : Small r A) (p : 0 ≤ r) (l : r < 1) :
    ∃ B, ∀ (P : Power K 𝒦) (F : Fibre P), eval F ((1 - A) * B) = 1 := by
  refine ⟨.of fun u v k => (∑ i ∈ .range k, A ^ i) u v k, fun P F => ?_⟩
  have e : (1 - A) * .of (fun u v k => (∑ i ∈ .range k, A ^ i) u v k) = 1 - .of fun u v k => (A ^ k) u v k := Matrix.ext fun u v => funext fun k => by
    simpa only [Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply, Matrix.of_apply, Matrix.sub_apply, Pi.sub_apply] using congr($(mul_neg_geom_sum A k) u v k)
  rw [e, eval_sub, eval_one, sub_eq_self]
  have z : (eval F (.of fun u v k => (A ^ k) u v k)).act (ball 0) ≤ ⊥ := le_of_forall_le_sup_ball (w := act_toMap_within _) fun t =>
    (eval_le_ball F (lt_max_of_lt_right (b := t) one_pos) (((tendsto_pow_atTop_nhds_zero_of_lt_one p l).eventually_le_const
      (Real.rpow_pos_of_pos (one_pos.trans Bop.one_lt) _)).mono fun k l u v z m => (a.pow p k u v k z m).trans l)).trans (le_sup_of_le_right (by gcongr; simp))
  replace z : (eval F (.of fun u v k => (A ^ k) u v k)).range = ⊥ := by simpa using congrArg (span ·) (le_bot_iff.1 z)
  exact Lin.Map.ext fun x => mem_bot.1 (z.le (Lin.Map.mem_image.2 ⟨x, mem_top, rfl⟩))

theorem exists_lift {T : K.Map β α} {S : K.Map γ β} {E : Matrix α β (Form K)} {t : ℝ} (onto : T.act (ball 0) = ball 0) (int : S.act (ball 0) ≤ ball 0)
    (z : T.comp S = 0) (p : 0 < t) (e : Small ((ℓ : ℝ) ^ (-t)) E) : ∃ A : Matrix β γ (Form K), ∀ (P : Power K 𝒦) (F : Fibre P),
      (P.diag.onMap T - eval F E).comp (eval F A) = 0 ∧ (eval F A - P.diag.onMap S).act (ball 0) ≤ ball t := by
  classical
  obtain ⟨R, r, inv⟩ := exists_comp_of_act_le (a := (1 : K.Map α α)) (b := T) (by simp [onto])
  obtain ⟨⟨R', eR⟩, S', eS⟩ := And.intro (exists_const (𝒦 := 𝒦) r) (exists_const (𝒦 := 𝒦) int)
  obtain ⟨B, b⟩ := (e.mul (small_one R') (by positivity) zero_le_one).exists_inverse (𝒦 := 𝒦) (by positivity)
    (by simpa using Real.rpow_lt_one_of_one_lt_of_neg Bop.one_lt (neg_neg_of_pos p))
  refine ⟨S' + R' * B * (E * S'), fun P F => ⟨Lin.Map.ext fun x => ?_, ?_⟩⟩
  · have h₁ (y) : P.diag.onMap T (P.diag.onMap R y) = y := by simpa using congr(P.diag.onMap $inv y)
    have h₂ : P.diag.onMap T (P.diag.onMap S x) = 0 := by simpa using congr(P.diag.onMap $z x)
    have h₃ := congr($(b P F) (eval F E (P.diag.onMap S x)))
    simp only [eval_mul, eval_add, eval_sub, eval_one, eR, eS, Lin.Map.comp_apply, Lin.Map.sub_apply, Lin.Map.add_apply, Lin.Map.one_apply, map_add, h₁, h₂] at h₃ ⊢
    simp [h₃]
  · rw [eval_add, eS, add_sub_cancel_left, eval_mul, act_comp]
    grw [eval_le_ball F (A := E * S') p (.of_forall fun k u v z m => by simpa using e.mul (small_one S') (by positivity) zero_le_one u v k z m), act_ball, eval_le]
    simp

theorem exists_remainder {G : K.Sub α} {f : GaussianFoundations.Mat γ α} {c d : Bop K} (hc) (hd : ‖d‖ < 1) (b : Form K)
    (top : red G ⊔ (fib c.lattice).pow α ⊔ Lin.Sub.map f ⊤ = ⊤) : ∃ A : Matrix γ γ (Form K), ∀ (P : Power K 𝒦) (F : Fibre P),
      (eval F A).range ≤ (P.diag G ⊔ (Bop.val (F.value (.const c hc + .const d hd.le * b))).range.pow α).comap f ∧
      (P.V.isScalingEmbedding₂ one_pos).res ((red G ⊔ (fib c.lattice).pow α).comap f) ≤ fib ((eval F A).act (ball 0)) := by
  classical
  obtain ⟨t, small, p⟩ : ∃ t, ‖d‖ ≤ (ℓ : ℝ) ^ (-t) ∧ 0 < t :=
    ((((Real.continuous_const_rpow (one_pos.trans Bop.one_lt).ne').comp continuous_neg).tendsto' 0 1 (by simp)).eventually_const_le hd
      |>.filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  obtain ⟨g, lg⟩ : ∃ g : K.Map α α, g.act (ball 0) = lat G := exists_act_eq (lat G)
  let T : K.Map (γ ⊕ α ⊕ α) α := (Lin.Map.ofMat f).copair (g.copair (diag α (Bop.val c)))
  have copair {β γ : Type} [Finite β] [Finite γ] (a : K.Map β α) (b : K.Map γ α) : (a.copair b).act (ball 0) = a.act (ball 0) ⊔ b.act (ball 0) := by
    rw [Lin.Map.copair, act_comp, ← ball_prod, act_prod, act_ofMat, ← Lin.Sub.sup_eq_map]
  have two : (g.copair (diag α (Bop.val c))).act (ball 0) = lat G ⊔ c.lattice.pow α := by rw [copair, lg, ← ball_pow, act_diag_pow]; rfl
  have int : lat G ⊔ c.lattice.pow α ≤ ball 0 := sup_le (lat_le_ball _) (by grw [(norm_le_one_iff (a := c)).1 hc, ball_pow])
  have fibre : fib (lat G ⊔ c.lattice.pow α) = red G ⊔ (fib c.lattice).pow α := by rw [fib_sup (lat_le_ball _), fib_lat, Lax.map_pow]
  have onto : T.act (ball 0) = ball 0 := by
    rw [copair, two, act_ofMat]
    refine (eq_lat_of_fib (A := ⊤) ((sup_le (map_le_ball f le_rfl) int).trans (by simp)) ?_).trans (by simp)
    rw [fib_sup (map_le_ball f le_rfl), fibre, fib_map _ le_rfl, sup_comm]; simpa using top
  obtain ⟨u, hu⟩ := exists_hasValue (two.trans_le int)
  have hT : HasValue red.toSpec T ((Lin.Map.ofMat f).copair u) := (HasValue.ofMat _).comp ((HasValue.ofMat f).prod hu)
  obtain ⟨e, le⟩ : ∃ e : K.Map (γ ⊕ α ⊕ α) (γ ⊕ α ⊕ α), e.act (ball 0) = lat T.ker := exists_act_eq (lat T.ker)
  obtain ⟨a, la⟩ : ∃ a : K.Map γ γ, a.act (ball 0) = (lat T.ker).map .fst := exists_act_eq _
  obtain ⟨S, lS, hS⟩ := exists_comp_of_act_le (a := a) (b := (Lin.Map.ofMat .fst).comp e) (by simp [la, le])
  have range {β γ : Type} [Finite β] [Finite γ] {e : K.Map β γ} {X} (h : e.act (ball 0) = lat X) : e.range = X := by simpa using congrArg (span ·) h
  obtain ⟨A, h⟩ := exists_lift (𝒦 := 𝒦) (S := e.comp S) (E := .of fun u v => if v = .inr (.inr u) then -(.const d hd.le * b) else 0) onto
    (by grw [act_comp, lS, le]; exact lat_le_ball _)
    (Lin.Map.ext fun x => by simpa using (range le).le (Lin.Map.mem_image.2 ⟨S x, mem_top, rfl⟩)) p fun u v k z m => by
      rw [Matrix.of_apply]; split_ifs
      · exact (norm_neg _).trans_le ((norm_mul_le_of_le small (small_one (.of fun _ _ : Unit => b) () () k z m)).trans (by simp))
      · exact norm_zero.trans_le (by positivity)
  refine ⟨A.submatrix .inl id, fun P F => ?_⟩
  obtain ⟨z, near⟩ := h P F
  rw [show eval F (A.submatrix .inl id) = (Lin.Map.ofMat .fst).comp (eval F A) by ext; simp [eval, toMap_apply]]
  constructor
  · intro _ m
    obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 m
    replace z := congr($z x)
    simp only [Lin.Map.comp_apply] at z ⊢
    generalize eval F A x = y at z
    refine mem_sup.2 ⟨P.diag.onMap g (-fun u => y (.inr (.inl u))), ?_,
      fun u => Bop.val (F.value (.const c hc + .const d hd.le * b)) (-fun _ => y (.inr (.inr u))) (), mem_pow.2 fun u => Lin.Map.mem_image.2 ⟨_, mem_top, rfl⟩, ?_⟩
    · rw [← range lg, Lin.Map.range, Hom.map_image]; exact Lin.Map.mem_image.2 ⟨_, by simp, rfl⟩
    · ext u
      replace z := congrFun z u
      rw [Lin.Map.sub_apply, Pi.sub_apply, eval, toMap_apply, Finset.sum_eq_single (.inr (.inr u)) (by simp +contextual) (by simp)] at z
      simp [T, Maass.Reduction.ValuationRanks.Valuations.diag, value_const] at z ⊢
      rw [← sub_eq_zero, ← neg_eq_zero, ← z]; abel
  have low : (red G ⊔ (fib c.lattice).pow α).comap f ≤ fib (a.act (ball 0)) := by
    rw [la, fib_map _ (lat_le_ball _), fib_lat, Lin.Map.ker, red.toSpec.map_preimage hT _ ((act_ball_eq_iff hT).1 onto), ← fibre, ← two, fib_act hu le_rfl]
    intro x m
    obtain ⟨y, -, e⟩ := Lin.Map.mem_image.1 (mem_comap.1 m)
    exact ⟨Sum.elim x (-y), by simp [show (fun k => -y k) = -y from rfl, e], by simp⟩
  grw [low, ← IsScalingEmbedding.fib_mod, mod_act, IsScalingEmbedding.mod_ball_zero, ← hS, Lin.Map.comp_assoc, Hom.onMap_comp, Hom.onMap_ofMat, ← sub_sub_cancel (eval F A) (P.diag.onMap _),
    act_comp, act_sub_le, near, act_sup, act_comp]
  simp only [act_ofMat]
  rw [fib_sup_of_le _ (map_le_ball _ le_rfl) p]

end SteinbergForms.Sheets.Split
