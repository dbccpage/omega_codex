import Gln.GaussianModel.SteinbergForms.Cycles.SmallGap.FreeResolution
import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.Main

noncomputable section
namespace SteinbergForms.Cycle.Small
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter
open GaussianFoundations.Laurent (Op)
open SteinbergForms.Twigs (mat mat_mul mat_apply op_mul op_sum op_one op_zero op_sub op_add op_neg)
open Lin.Map (mem_image mem_preimage image_le_iff)
variable {K Ω : Lin} [Tensor K] [Complete K] [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι α β : Type} [MulAction G P] [Fintype ι] [Fintype α] [Fintype β]
  {S : Variety Ω G P} {F : S.Ground} {𝒜 : FormsOn K ι F} {A U V : Set Site} {E E' : 𝒜.Line}
set_option linter.unusedSectionVars false
variable {γ : Type} [Fintype γ] [DecidableEq α] [DecidableEq β] {a : ℕ} {x : ι × Fin 2 → ℝ} {η δ : ℝ} {Y : Pre 𝒜 α} {X : Pre 𝒜 β} {f : ℕ → Matrix α β (Op K)}
  (g : Equiv.Perm Site)
open Matrix (diagonal)

abbrev moved : Op K →+* Op K := MulSemiringAction.toRingHom _ _ g

theorem ker_moved {f : Matrix β α (Op K)} {h : Matrix γ α (Op K)} (l : (mat f).ker ≤ (mat h).ker) : (mat (f.map (moved g))).ker ≤ (mat (h.map (moved g))).ker := by
  have := (perm g : Emb K K).mono l; simp only [Lin.Map.ker, Hom.map_preimage, Twigs.onMap_mat, show perm g (⊥ : K.Sub β) = ⊥ by simp, show perm g (⊥ : K.Sub γ) = ⊥ by simp] at this; exact this

theorem Maps.move {L : α → 𝒜.Line} {L' : β → 𝒜.Line} {f} (h : Maps U L L' f) : Maps (g '' U) (g • L ·) (g • L' ·) (f.map (moved g)) :=
  fun i j => ⟨𝒜.smul_mem g (h i j).1, (Op.graph_smul (x := f i j) g).symm.subst (On.image (h i j).2 g)⟩

abbrev moveComplex (C : Round.Cx 𝒜.bundles) : Round.Cx 𝒜.bundles :=
  ⟨C.ι, (g • (view C).line ·), C.deg, (((view C).d 0).map (moved g) : Matrix _ _ (Op K)), fun i => 𝒜.one_mem_iff.2 (𝒜.isLine_smul g (𝒜.one_mem_iff.1 (C.one_mem i))),
    fun i j => ⟨𝒜.smul_mem g (C.d_mem i j).1, fun n => (C.d_mem i j).2 fun e => n ((congrArg (moved (K := K) g) e).trans (map_zero _))⟩,
    (Matrix.map_mul (f := moved (K := K) g)).symm.trans ((congrArg (Matrix.map · _) C.square).trans (Matrix.map_zero _ (map_zero (moved (K := K) g))))⟩

namespace Pre

def move (Y : Pre 𝒜 α) : Pre 𝒜 α := ⟨(g • Y.line ·), (g • Y.line' ·), (moved g <| Y.q · ·), (Y.d · |>.map (moved g))⟩

theorem move_q : diagonal ((Y.move g).q a) = (diagonal (Y.q a)).map (moved g) := (Matrix.diagonal_map (map_zero _)).symm
theorem move_d : (Y.move g).d a = (Y.d a).map (moved g) := rfl

theorem Valid.move (y : Y.Valid U) : (Y.move g).Valid (g '' U) :=
  have l {L} (h : 𝒜.IsLine L ∧ 𝒜.sites L ⊆ U) := h.imp (𝒜.isLine_smul g) fun h => (𝒜.sites_smul g _).trans_subset (Set.image_mono h)
  ⟨y.countable.image g, (l <| y.line ·), (l <| y.line' ·), by simpa only [Pre.move, 𝒜.width_smul] using y.width,
    fun a i => by have := Maps.move g (y.diag a) i i; rwa [← move_q, Matrix.diagonal_apply_eq] at this, (Maps.move g <| y.d ·), by ext1; simp [Pre.move, y.zero],
    fun a => by simpa only [move_q, move_d, ← Matrix.map_mul] using ker_moved g (y.ker a), fun a => by simp only [move_q, move_d, ← Matrix.map_mul, y.square]; simp⟩

theorem Valid.move_eq (y : Y.Valid U) (f : ∀ s ∈ U, g s = s) : Y.move g = Y := by
  unfold Pre.move; congr 1
  exacts [funext fun i => 𝒜.smul_eq (f · <| (y.line i).2 ·), funext fun i => 𝒜.smul_eq (f · <| (y.line' i).2 ·), funext₂ fun a i => smul_eq (y.q a i).2 f,
    funext₃ fun a i j => smul_eq (y.d a i j).2 f]

theorem IsMap.move (h : Y.IsMap X f U) : (Y.move g).IsMap (X.move g) (f · |>.map (moved g)) (g '' U) :=
  ⟨h.target.move g, h.source.move g, (h.maps · |>.move g), fun a => by simpa only [move_q, ← Matrix.map_mul] using ker_moved g (h.ker a),
    fun a => by simp only [move_q, move_d, ← Matrix.map_mul, h.comm]⟩

theorem move_cone : (Y.cone X f).move g = (Y.move g).cone (X.move g) (f · |>.map (moved g)) := by
  unfold move cone; congr 1
  exacts [funext (by simp), funext (by simp), funext₂ (by simp), funext₃ (by simp)]

theorem HomologyLe.move (h : Y.HomologyLe a x η) (y : Y.Valid U) : (Y.move g).HomologyLe a x η := by
  obtain ⟨E, l, rfl, d⟩ := 𝒜.exists_apart x y.countable
  refine 𝒜.width_smul g E ▸ ((y.move g).le (𝒜.isLine_smul g l) (𝒜.sites_smul .. ▸ Set.disjoint_image_of_injective g.injective d)).mono (le_of_eq_of_le ?_ (h y l d rfl))
  have t {f} (m : Maps U Y.line Y.line' f) : 𝒜.len ((Y.move g).line · * g • E) (f.map (moved g)) = _ :=
    .trans (congrArg (𝒜.len · _) (funext fun _ => (smul_mul' ..).symm)) (𝒜.len_smul g (m.twist (y.line · |>.2) (y.line' · |>.2) l d).isMap)
  simp only [Pre.h, move_q, move_d, ← Matrix.map_mul, t (y.diag _), t (Maps.mul (y.diag _) (y.d _))]

theorem IsMap.le_source [Fact 𝒜.Tied] (h : Y.IsMap X f U) (py : ∀ i s, 0 < 𝒜.width (Y.line i) s + x s) (px : ∀ i s, 0 < 𝒜.width (X.line i) s + x s)
    (b : (Y.cone X f).HomologyLe (a + 2) x η) (c : Y.HomologyLe (a + 1) x δ) : X.HomologyLe (a + 1) x (η + δ) := by
  obtain ⟨E, l, rfl, d⟩ := 𝒜.exists_apart x h.target.countable
  obtain ⟨R, y, x⟩ := ((h.target.within (A := ∅) l d (by simp) py).and (h.source.within l d (by simp) px)).exists
  refine (h.source.le l d).mono (le_trans (le_of_mul_le_mul_left ?_ R.sec.scale_pos) (add_le_add (b h.cone l d rfl) (c h.target l d rfl)))
  rw [mul_add, ← (y.cone x h).hom_eq, ← x.hom_eq, ← y.hom_eq]
  have neg (a v) : R.map (X.line · * E) (X.line · * E) (-X.d a) v = -X.diff R E a v := by simpa using (x.mat x .zero).map_sub (x.d a) v
  refine quotRank_le_add_of_exact (.copair 0 1) (R.map (X.line · * E) (Y.line · * E) (f (a + 1))) (fun v m => ?_) (fun v m => ⟨(y.mat x (h.maps _)).mem _,
    mem_preimage.2 (by simpa only [sub_add_cancel, Nat.add_sub_cancel] using add_mem (y.comm x h a v) (y.null x h (mem_preimage.1 m.2)))⟩) fun v m e => ?_
  · obtain ⟨u, v, rfl⟩ := exists_elim v; obtain ⟨p, i, j⟩ := mem_sup_image.1 m; obtain ⟨p, q, rfl⟩ := exists_elim p
    rw [cone_diff, ← Sum.elim_sub_sub, cone_null, neg, ← map_neg] at j
    exact mem_sup_image.2 ⟨-q, neg_mem ((cone_space ..).1 i).2, by convert j.2 using 2; simp⟩
  obtain ⟨p, i, j⟩ := mem_sup_image.1 e
  refine ⟨Sum.elim (-p) v, ⟨(cone_space ..).2 ⟨neg_mem i, m.1⟩, mem_preimage.2 ?_⟩, by simp⟩
  rw [cone_diff, neg, map_neg, neg_add_eq_sub]; exact (cone_null (a := a) ..).2 ⟨j, neg_mem (mem_preimage.1 m.2)⟩

end Pre

theorem view_le {C : Round.Cx 𝒜.bundles} (n : ∀ i, C.deg i < 0) : (view C).HomologyLe (a + 1) x η ↔ 𝒜.cohomology C (-(a + 1 : ℕ)) x ≤ η := by
  obtain ⟨U, y⟩ := exists_valid n; obtain ⟨E, l, rfl, d⟩ := 𝒜.exists_apart x y.countable
  have : 𝒜.cohomology C (-(a + 1 : ℕ)) (𝒜.width E) = (view C).h E (a + 1) := by
    rw [𝒜.cohomology_eq C _ l (fun i => d.mono_left (y.line i).2) fun i j => On.mono (y.d 0 i j).2 d.subset_compl_right, Pre.h, Nat.add_sub_cancel, view_mul, view_mul,
      show -((a + 1 : ℕ) : ℤ) - 1 = -(a + 1 + 1 : ℕ) by omega, sub_right_comm]; rfl
  rw [this]; exact ⟨(· y l d rfl), (y.le l d).mono⟩

theorem view_cone {C E : Round.Cx 𝒜.bundles} (g : C ⟶ E) (n : ∀ i, C.deg i < 0) : view (Round.Cx.cone g) = (view E).cone (view C) fun _ => Round.Cx.mat g :=
  congrArg (Pre.mk _ _ · _) (funext₂ fun a => Sum.forall.2 ⟨fun _ => rfl, fun j => if_congr (show C.deg j - 1 = _ ↔ _ by have := n j; omega) rfl rfl⟩)

set_option maxHeartbeats 400000 in
variable (G ι) in
theorem exists_round (k : ℕ) : ∃ c T : ℕ, ∀ w ≥ 0, ∃ t : ℝ, ∀ R : ℝ, ∃ B ≥ 0, ∀ {K Ω : Lin} [Tensor K] [Complete K] [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P]
    {S : Variety Ω G P} {F : S.Ground} {𝒜 : FormsOn K ι F} [Fact 𝒜.Tied] {Y : Pre 𝒜 Unit} {U A η ε}, Y.Valid U → Y.Split U w → (∀ s, t < 𝒜.width (Y.line ()) s) →
    (∀ a ≤ 2 * c, ∀ j ≤ dim G ι, Y.HomologyLe (a + 3) j η) → 0 < ε → Set.Countable A → Disjoint U A → ∃ C f, ∃ V ⊇ U, Disjoint V A ∧ Y.IsMap (view C) f V ∧
      (∀ i, C.deg i ≤ -3 ∧ ∀ s, -T ≤ 𝒜.width (C.line i) s) ∧ ∀ a ≤ c + k + 2, ∀ x, (∀ s, x s ∈ Set.Ioc (T : ℝ) R) →
        (view C).HomologyLe (a + 1) x (B * η + ε) ∧ (c + 2 ≤ a → (Y.cone (view C) f).HomologyLe (a + 1) x ε) := by
  have : NeZero G.m := ⟨G.m_pos.ne'⟩
  obtain ⟨c, T, round⟩ := Forms.exists_round (ι × Fin 2) G.m k
  refine ⟨c, T, fun w pw => ⟨(2 * c + k + 4 : ℕ) * ((dim G ι + 1) * (w + 1)), fun R => (round R).imp fun B ⟨pB, round⟩ => ⟨pB, ?_⟩⟩⟩
  intro K Ω _ _ _ _ _ P _ S F 𝒜 _ Y U A η ε y split wide gap pε cA d
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt pε (B + 2)
  obtain ⟨E, low, f, V, sub, h, cells, res⟩ := y.exists_free split pw (fun _ s => sub_pos.2 (wide s)) (max R (dim G ι)) (2 * c + k + 4) pδ
  simp only [neg_add_cancel, add_zero] at cells res; replace cells (i) := And.intro (low i) (cells i)
  have pos (i s) : 0 < 𝒜.width (Y.line i) s := (wide s).trans_le' (by positivity)
  obtain ⟨C, g, b, le⟩ := round (𝒜 := 𝒜.toForms) (E := E) (b := -(c + 3)) (η := δ + η) ⟨fun i s => ((cells i).2 s).le, fun j m n l => by
    rw [abs_le] at m; obtain ⟨a, rfl⟩ : ∃ a : ℕ, j = -(a + 2 + 1 : ℕ) := ⟨(-j - 3).toNat, by omega⟩
    exact (view_le (cells · |>.1)).1 (h.le_source (fun i s => add_pos_of_pos_of_nonneg (pos i s) n.cast_nonneg) (fun i s => add_pos_of_pos_of_nonneg ((cells i).2 s) n.cast_nonneg)
      (res _ (by omega) _ fun _ => ⟨n.cast_nonneg, le_max_of_le_right (Nat.cast_le.2 l)⟩) (gap a (by omega) n l))⟩ R δ pδ
  have neg (i) : C.deg i < 0 := by have := (b i).1; omega
  let m : Matrix E.ι C.ι (Op K) := Round.Cx.mat g
  obtain ⟨W, z⟩ := exists_valid neg; obtain ⟨W', c', on⟩ := exists_on_family fun i : E.ι × C.ι => (m i.1 i.2).graph
  have cV := h.target.countable.union (z.countable.union c'); replace h := h.mono cV Set.subset_union_left
  have h' : (view E).IsMap (view C) (fun _ => m) (V ∪ (W ∪ W')) := by
    refine ⟨h.source, z.mono cV (by sites), fun _ i j => ⟨(Round.Cx.mat_maps g i j).1, On.inr (On.inr (on (i, j)))⟩, fun a => ?_, fun a => congrArg _ (Round.Cx.d_mat g)⟩
    rw [show diagonal ((view E).q a) * m = m * diagonal ((view C).q a) from ?_]; exact Twigs.ker_le_mul ..
    ext1 i j; rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases z : m i j = 0; simp only [z, mul_zero, zero_mul]
    simp [(Round.Cx.mat_maps g i j).2 z]
  obtain ⟨p, fix, off⟩ := exists_perm_disjoint y.countable cV cA d.symm
  have e : view (moveComplex p C) = (view C).move p := congrArg (Pre.mk _ _ · _) (funext₂ fun _ _ => by simp)
  refine ⟨moveComplex p C, ?_⟩; rw [e]
  refine ⟨_, p '' (V ∪ (W ∪ W')), fun s m => ⟨s, .inl (sub m), fix s m⟩, off.symm, y.move_eq p fix ▸ (h.comp h').move p,
    fun i => ⟨by have := (b i).1; change C.deg i ≤ _; omega, fun s => ((b i).2 s).trans_eq (congrFun (𝒜.width_smul p _) s).symm⟩, fun a l x i => ?_⟩
  replace le := le (-(a + 1 : ℕ)) (by omega) x (i · |>.1.le)
  refine ⟨((view_le neg).2 ((le.1 (i · |>.2)).trans (by linarith))).move p z, fun lo => ?_⟩
  obtain _ | a := a; omega
  have px (s) := T.cast_nonneg.trans_lt (i s).1
  have := ((h.le_comp (a := a) (η := δ) h' (fun j s => add_pos (pos j s) (px s)) (fun j s => add_pos ((cells j).2 s) (px s))
    (fun j s => by rw [view_line]; linarith [(b j).2 s, (i s).1]) ?_ (res _ (by omega) x fun s => ⟨(px s).le, le_max_of_le_left (i s).2⟩)).mono
    (δ := ε) (by linarith [mul_nonneg pB pδ.le])).move p (h.comp h').cone
  · rwa [Pre.move_cone, y.move_eq p fix] at this
  exact view_cone g neg ▸ (view_le (C := Round.Cx.cone g) (Sum.forall.2 ⟨low, fun j => (sub_one_lt _).trans (neg j)⟩)).2 (le.2 (by omega) (i · |>.2))

end SteinbergForms.Cycle.Small
