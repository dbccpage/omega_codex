import Gln.GaussianModel.Foundations.Motives.GaloisCurves.Colength

noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Lin.Sub Sheaf Places MeasureTheory Filter Topology Vanishing
variable {L : Lin} [World L] [Sheaves L] {ι κ : Type} [Finite ι] [Finite κ] {X' X : L.Sub ι} {Y' Y : L.Sub κ} {S T R : Set Site}

theorem box_product {I : ι → L.Sheaf Unit} {I' : κ → L.Sheaf Unit} (h : ∀ i, Lies S (I i)) (h' : ∀ k, Lies Sᶜ (I' k)) :
    box I ⊠ box I' = box fun p => I p.1 * I' p.2 := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have a : Sheaf.Apart (box I) (box I') := ⟨S, Class.inter _ fun i => Class.comap _ (h i), Class.inter _ fun i => Class.comap _ (h' i)⟩
  have b i k : Sheaf.Apart (I i) (I' k) := ⟨S, h i, h' k⟩
  refine eq_of_le (fun x m => mem_box.2 fun p => ?_) (fun x => ?_) ?_
  · have := product_mono (F := (box I).map (coord p.1)) (G := (box I').map (coord p.2))
      ⟨S, h _, Class.map _ (Class.inter _ fun i => Class.comap _ (h' i))⟩ (b p.1 p.2) (le_box.1 le_rfl _) (le_box.1 le_rfl _)
    rw [map_product_map _ _ a] at this
    exact mem_reindex.2 (this ⟨x, m, by ext; simp⟩)
  · simp only [sat_product a, Hom.map_box, sat_mul (b ..), mem_box, mem_tens]
    exact fun h => ⟨fun k i => (h (i, k)).1, fun i k => (h (i, k)).2⟩
  · rw [height_product a]
    simp only [height_box, height_mul (b ..)]
    simp only [box_eq_pi, Lax.map_reindex, Lax.map_pi, rk_reindex, rk_pi, Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_mul_sum]
    rw [Finset.sum_comm]

omit [Sheaves L] in
theorem ht_graph (f : Mat ι κ) (b : Bdl X) : ht (X.map (.pair (1 : Mat ι ι) f)) = ht X := ht_map_eq .fst b (by simp)

theorem height_graph (f : Mat ι κ) (G : L.Sheaf ι) : height (G.map (.pair (1 : Mat ι ι) f)) = height G := height_map_eq (by simp +contextual [funext_iff])

theorem sheaf_graph (f : Mat ι κ) (b : Bdl X) : sheaf (X.map (.pair (1 : Mat ι ι) f)) = (sheaf X).map (.pair 1 f) := by
  simpa [b] using (sheaf_sat_eq_iff (F := (sheaf X).map (.pair (1 : Mat ι ι) f))).2 (by simp [height_graph, b, ht_graph])

variable [Places L] {J : ι → L.Place → ℝ} {J' : κ → L.Place → ℝ} {E E' : L.Place → ℝ}

namespace Approx
variable (A : Approx J S) (B : Approx J' T) (d : Disjoint S T)

def mul : Approx (fun p : ι × κ => J p.1 + J' p.2) (S ∪ T) where
  Q n := A.Q n * B.Q n
  I p n := A.I p.1 n * B.I p.2 n
  base := by simpa using A.base.mul B.base fun n => Lies.apart (A.lies_Q n) (B.lies_Q n) d
  tends _ := (A.tends _).mul (B.tends _) fun n => Lies.apart (A.lies _ n) (B.lies _ n) d
  sat_eq p n := by rw [sat_mul (Lies.apart (A.lies _ n) (B.lies _ n) d), sat_mul (Lies.apart (A.lies_Q n) (B.lies_Q n) d), A.sat_eq, B.sat_eq]
  countable := A.countable.union B.countable
  lies_Q n := Lies.mul (Lies.inl (A.lies_Q n)) (Lies.inr (B.lies_Q n))
  lies _ n := Lies.mul (Lies.inl (A.lies _ n)) (Lies.inr (B.lies _ n))

theorem lies_cut (l : S ⊆ R) (o : On R X) (n) : Lies R (A.cut X n) := Class.inf _ (lies_sheaf o) (Lies.mono (A.lies_box n) l)

theorem cut_mul (s : S ⊆ R) (t : T ⊆ Rᶜ) (x : On R X) (y : On Rᶜ Y) (b : Bdl X) (b' : Bdl Y) (n) :
    (A.mul B d).cut (X.tens Y) n = A.cut X n ⊠ B.cut Y n := by
  have p := Lies.mono (A.lies_box n) s
  have q := Lies.mono (B.lies_box n) t
  rw [cut.eq_1 A, inf_comm, inf_sheaf_product ⟨R, p, B.lies_cut t y n⟩ ⟨R, lies_sheaf x, B.lies_cut t y n⟩, cut.eq_1 B, inf_comm (sheaf Y),
    product_inf_sheaf ⟨R, p, q⟩ ⟨R, p, lies_sheaf y⟩, box_product (fun i => Lies.mono (A.lies i n) s) fun k => Lies.mono (B.lies k n) t,
    cut, sheaf_tens b b', tens]
  simp only [mul]; ac_rfl

theorem cut_mono (b : Bdl X) (l : X' ≤ X) (n) : A.cut X' n ≤ A.cut X n := inf_le_inf_right _ (sheaf_mono b l)

theorem cut_saturated (b' : Bdl X') (b : Bdl X) (l : X' ≤ X) (n) : A.cut X n ⊓ sheaf (sat (A.cut X' n)) = A.cut X' n :=
  le_antisymm (le_inf (inf_le_of_right_le (sheaf_mono b' (by simp [A.sat_cut b']))) (inf_le_of_left_le inf_le_right))
    (le_inf (A.cut_mono b l n) (le_sheaf_sat _))

theorem tendsto_H0 {a : ℝ} (b' : Bdl X') (b : Bdl X) (l : X' ≤ X) (o : On Sᶜ X')
    (h : ∀ Z, Bdl Z → X' ≤ Z → Z ≤ X → ht X' + colength J X' - (ht Z + colength J Z) ≤ a * (rk Z - rk X')) :
    Tendsto (fun n => H0 (A.cut X' n) (A.cut X n) (-a)) atTop (𝓝 0) := by
  have := ((((A.tendsto_height b' o).sub_const (colength J X')).sub (A.base.rk.mul_const (ht X'))).add (tendsto_lenMod_sum A.tends)).add
    (((A.tendsto_rk b').const_sub (rk X')).const_mul (total J))
  refine squeeze_zero (fun n => H0_nonneg (A.cut_mono b l n) _) (fun n => H0_le (A.cut_mono b l n) fun G p q => ?_) (by simpa using this)
  have u := sat.mono p
  have w := sat.mono q
  rw [A.sat_cut b, le_inf_iff] at w
  rw [A.sat_cut b'] at u ⊢
  have e : X' ⊓ sat G = X' ⊓ (sat (A.Q n)).pow ι := le_antisymm (inf_le_inf_left _ w.2) (le_inf inf_le_left u)
  have h₁ := ht_sup_add_inf b' (isBundle_sat G)
  have h₂ := h _ (Bdl.sup b' (isBundle_sat G)) le_sup_left (sup_le l w.1)
  have h₃ := colength_le J (X' ⊔ sat G) G
  have ap : Sheaf.Apart (sheaf (sat (A.Q n))) (sheaf X') := ⟨S, lies_sheaf (Lies.on_sat (A.lies_Q n)), lies_sheaf o⟩
  have h₄ := height_smul ap
  rw [sheaf_smul ap, ← sheaf_pow (isBundle_sat _), ← sheaf_inf b' (Bdl.pow (isBundle_sat _)), height_sheaf (Bdl.inf b' (Bdl.pow (isBundle_sat _))),
    sat_sheaf (isBundle_sat _), height_sheaf b'] at h₄
  rw [excess_of_ge₂ le_sup_right] at h₃
  rw [eq_sub_of_add_eq (rk_sup_add_inf X' (sat G))] at h₂ h₃
  rw [e] at h₁ h₂ h₃
  linarith [twistColengthLeak_le_finsum (fun i => (A.tends i).integrable) (q.trans inf_le_right),
    mul_nonneg (rk_nonneg (sat (sheaf X'))) (height_nonneg (sheaf (sat (A.Q n))))]

end Approx

theorem exists_approx_off (r : ∀ i, Regular (J i)) (Y : L.Sub κ) : ∃ S, On Sᶜ Y ∧ Nonempty (Approx J S) :=
  let ⟨_, c, o⟩ := exists_on Y
  (exists_approx r c).imp fun _ h => ⟨On.compl o h.1, h.2⟩

theorem colength_order {V : ι → L.Div} (h : ∀ i, 0 ≤ V i) : ∀ X, colength (fun i => order (V i)) X = -vol (fun i => -V i) X := eq_of_eq_on_bundle₂ fun X b => by
  have : height (sheaf X ⊓ ideals V) = _ := tendsto_const_nhds_iff.1 <| Approx.tendsto_height (S := ∅)
    ⟨_, _, tendsTo_top, fun i => tendsTo_ideal (h i), by simp, by simp, by simp, by simp⟩ b (by simp)
  rw [height_inf_ideals h b, deg] at this; linarith

variable (r : ∀ i, Regular (J i))
include r

theorem colength_bot : colength J ⊥ = 0 := by
  obtain ⟨S, o, ⟨A⟩⟩ := exists_approx_off r (⊥ : L.Sub ι)
  simpa [Approx.cut, eq_comm] using A.tendsto_height Bdl.bot o

theorem colength_add (e : Regular E) : ∀ X, colength (fun i => E + J i) X = colength J X + rk X * ∫ v, E v := eq_of_eq_on_bundle₂ fun X b => by
  obtain ⟨R, c, o⟩ := exists_on X
  obtain ⟨S, d, ⟨A⟩⟩ := exists_approx r c
  obtain ⟨T, d', ⟨B⟩⟩ := exists_approx (fun _ : Unit => e) (A.countable.union c)
  rw [Set.disjoint_union_right] at d'
  have p n := Lies.apart (B.lies () n) (A.lies_box n) d'.1
  have q n := Lies.apart (B.lies () n) (lies_sheaf o) d'.2
  have : ht X + colength (fun i => E + J i) X = _ := tendsto_nhds_unique (((B.mul A d'.1).comp (Prod.mk ())).tendsto_height b (On.compl o (d'.2.union_left d))) <|
    (((A.tendsto_rk b).mul (B.tends ()).height).add ((B.tends ()).rk.mul (A.tendsto_height b (On.compl o d)))).congr fun n => by
      rw [Approx.cut, ← height_smul ((q n).inf_right (p n)), inf_comm, smul_inf_sheaf (p n) (q n), inf_comm, smul_box fun i => Lies.apart (B.lies () n) (A.lies i n) d'.1]
      rfl
  linarith

theorem colength_prod (r' : ∀ k, Regular (J' k)) (X Y) : colength (Sum.elim J J') (prod X Y) = colength J X + colength J' Y := by
  revert X; refine eq_of_eq_on_bundle₂ (fun X x => ?_) (by unfold prod; fun_prop)
  revert Y; refine eq_of_eq_on_bundle₂ (fun Y y => ?_) (by unfold prod; fun_prop)
  obtain ⟨R, c, o, o'⟩ := Site.exists_large ((eventually_on X).and (eventually_on Y))
  obtain ⟨S, d, ⟨A⟩⟩ := exists_approx (J := Sum.elim J J') (Sum.forall.2 ⟨r, r'⟩) c
  have := tendsto_nhds_unique (A.tendsto_height (Bdl.prod x y) (On.compl (Class.prod _ o o') d)) <|
    (((A.comp .inl).tendsto_height x (On.compl o d)).add ((A.comp .inr).tendsto_height y (On.compl o' d))).congr fun n => by
      rw [← height_prod]; congr 1; ext; simp [Approx.cut, Approx.comp, sheaf_prod x y]; tauto
  rw [Degrees.ht_prod x y, Sum.elim_comp_inl, Sum.elim_comp_inr] at this; linarith

theorem colength_exact (r' : ∀ k, Integrable (J' k)) (f : Mat ι κ) (l : ∀ k i, f.row k i ≠ 0 → J' k ≤ᵐ[volume] J i) (b : Bdl X) :
    ht (X ⊓ ker f) + colength J (X ⊓ ker f) + (ht (X.map f) + colength J' (X.map f)) ≤ ht X + colength J X := by
  have := Fintype.ofFinite κ
  obtain ⟨S, o, ⟨A⟩⟩ := exists_approx_off r X
  have t k : Tendsto (fun n => lenMod (J' k) (((A.cut X n).map f).map (coord k))) atTop (𝓝 0) := by
    refine squeeze_zero (by simp) (fun n => ?_) (by simpa using tendsto_finsetSum (f.row k).support fun i _ => (A.tends i).lenMod)
    refine (lenMod_mono (r' k) (G := (f.row k).support.sup (A.I · n)) ?_).trans <| (Finset.apply_sup_le_sum (lenMod_bot _) (lenMod_sup_le (r' k) _ _) _).trans <|
      Finset.sum_le_sum fun i m => lenMod_mono_left (r i).integrable (l k i (by simpa using m)) _
    rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩
    convert sum_mem fun i h => zsmul_mem (Finset.le_sup (s := (f.row k).support) (f := (A.I · n)) h (mem_box.1 m.2 i)) (f.row k i) using 1
    ext; simp only [Mat.pull_app, Finset.sum_apply]; rfl
  refine le_of_forall_pos_le_add fun ε e => ge_of_tendsto ((A.tendsto_height b o).add_const ε) ?_
  filter_upwards [eventually_le_height (G := fun n => A.cut X n ⊓ ker f) (X := X ⊓ ker f) (by simpa using (A.tendsto_sat b).inf_nhds tendsto_const_nhds)
      (A.tendsto_twistColengthLeak_zero fun _ => inf_le_of_left_le inf_le_right) (half_pos e),
    eventually_le_height (G := fun n => (A.cut X n).map f) (X := X.map f) (J := J') (by simpa [Function.comp_def] using ((continuous_map f).tendsto X).comp (A.tendsto_sat b))
      (by simpa [twistColengthLeak, finsum_eq_sum_of_fintype] using tendsto_finsetSum .univ fun k _ => t k) (half_pos e)] with n p q
  linarith [height_exact f (A.cut X n)]

theorem colength_tens (r' : ∀ k, Regular (J' k)) (x' : On R X') (x : On R X) (y' : On Rᶜ Y') (y : On Rᶜ Y) (a' : Bdl X') (a : Bdl X) (b' : Bdl Y') (b : Bdl Y)
    (l : X' ≤ X) (l' : Y' ≤ Y) : let h (Z) := ht Z + colength (fun p : ι × κ => J p.1 + J' p.2) Z
    h (X.tens Y) = rk Y * (ht X + colength J X) + rk X * (ht Y + colength J' Y) ∧
    h (X'.tens Y ⊔ X.tens Y') - h (X.tens Y) = (rk Y - rk Y') * (ht X' + colength J X' - (ht X + colength J X)) +
      (rk X - rk X') * (ht Y' + colength J' Y' - (ht Y + colength J' Y)) ∧
    ∀ s t, (∀ Z, Bdl Z → X' ≤ Z → Z ≤ X → ht X' + colength J X' - (ht Z + colength J Z) ≤ s * (rk Z - rk X')) →
      (∀ Z, Bdl Z → Y' ≤ Z → Z ≤ Y → ht Y' + colength J' Y' - (ht Z + colength J' Z) ≤ t * (rk Z - rk Y')) →
      ∀ Z, Bdl Z → X'.tens Y ⊔ X.tens Y' ≤ Z → Z ≤ X.tens Y → h (X'.tens Y ⊔ X.tens Y') - h Z ≤ (s + t) * (rk Z - rk (X'.tens Y ⊔ X.tens Y')) := by
  intro h
  suffices H : ∀ Z : L.Sub (ι × κ), _ ∧ _ ∧ ∀ s t : ℝ, (∀ Z, Bdl Z → X' ≤ Z → Z ≤ X → ht X' + colength J X' - (ht Z + colength J Z) ≤ s * (rk Z - rk X')) →
      (∀ Z, Bdl Z → Y' ≤ Z → Z ≤ Y → ht Y' + colength J' Y' - (ht Z + colength J' Z) ≤ t * (rk Z - rk Y')) →
      Bdl Z → X'.tens Y ⊔ X.tens Y' ≤ Z → Z ≤ X.tens Y → h (X'.tens Y ⊔ X.tens Y') - h Z ≤ (s + t) * (rk Z - rk (X'.tens Y ⊔ X.tens Y')) from
    ⟨(H ⊥).1, (H ⊥).2.1, fun s t p q Z => (H Z).2.2 s t p q⟩
  intro Z
  obtain ⟨U, c, ox', ox, oy', oy, oz⟩ := Site.exists_large <|
    (eventually_on X').and <| (eventually_on X).and <| (eventually_on Y').and <| (eventually_on Y).and (eventually_on Z)
  obtain ⟨S, ds, ⟨A⟩⟩ := exists_approx r c
  obtain ⟨T, dt, ⟨B⟩⟩ := exists_approx r' (A.countable.union c)
  obtain ⟨d, dt⟩ := Set.disjoint_union_right.1 dt
  have s : S ⊆ S ∪ R ∩ U := Set.subset_union_left
  have t : T ⊆ (S ∪ R ∩ U)ᶜ := (d.union_right (dt.mono_right Set.inter_subset_right)).subset_compl_right
  have u : Rᶜ ∩ U ⊆ (S ∪ R ∩ U)ᶜ := fun _ m k => k.elim (ds.notMem_of_mem_right m.2) (m.1 ·.1)
  replace x' : On (S ∪ R ∩ U) X' := On.inr (On.inter x' ox')
  replace x : On (S ∪ R ∩ U) X := On.inr (On.inter x ox)
  replace y' := On.mono (On.inter y' oy') u
  replace y := On.mono (On.inter y oy) u
  let C := A.mul B d.symm
  have top n : C.cut (X.tens Y) n = _ := A.cut_mul B _ s t x y a b n
  have lim {Z} (b : Bdl Z) (o : On U Z) := C.tendsto_height b (On.compl o (ds.union_left dt))
  have bd : Bdl (X'.tens Y ⊔ X.tens Y') := by in_class
  have le : X'.tens Y ⊔ X.tens Y' ≤ X.tens Y := sup_le (by gcongr) (by gcongr)
  have low n : C.cut (X'.tens Y ⊔ X.tens Y') n = A.cut X' n ⊠ B.cut Y n ⊔ A.cut X n ⊠ B.cut Y' n := by
    have e : X'.tens Y ⊔ X.tens Y' ≤ X'.left κ ⊔ Y'.right ι := sup_le_sup inf_le_left inf_le_right
    refine le_antisymm ((le_inf ((C.cut_mono (Bdl.tens a b) le n).trans (top n).le) (inf_le_of_left_le (sheaf_mono (by in_class) e))).trans ?_) ?_
    · rw [product_inf_sheaf_sup ⟨_, A.lies_cut s x n, B.lies_cut t y n⟩ ⟨_, A.lies_cut s x n, lies_sheaf y'⟩ ⟨_, lies_sheaf x', B.lies_cut t y n⟩ ⟨_, x', y'⟩ a' b']
      simp only [Approx.cut, inf_right_comm _ (box _), inf_eq_right.2 (sheaf_mono a l), inf_eq_right.2 (sheaf_mono b l'), le_rfl]
    · rw [← A.cut_mul B d.symm s t x' y a' b, ← A.cut_mul B d.symm s t x y' a b']
      exact sup_le (C.cut_mono bd le_sup_left n) (C.cut_mono bd le_sup_right n)
  have hx := A.tendsto_height a (On.compl ox ds)
  have hy := B.tendsto_height b (On.compl oy dt)
  have rx := (A.tendsto_rk a).sub (A.tendsto_rk a')
  have ry := (B.tendsto_rk b).sub (B.tendsto_rk b')
  have up := lim (Bdl.tens a b) (by in_class)
  refine ⟨tendsto_nhds_unique up ((((B.tendsto_rk b).mul hx).add ((A.tendsto_rk a).mul hy)).congr fun n => ?_),
    tendsto_nhds_unique ((lim bd (by in_class)).sub up) (((ry.mul ((A.tendsto_height a' (On.compl ox' ds)).sub hx)).add
      (rx.mul ((B.tendsto_height b' (On.compl oy' dt)).sub hy))).congr fun n => ?_), fun σ τ p q z k k' => ?_⟩
  · rw [top, height_product ⟨_, A.lies_cut s x n, B.lies_cut t y n⟩]
  · rw [top, low, height_quotProduct (A.lies_cut s x' n) (A.lies_cut s x n) (B.lies_cut t y' n) (B.lies_cut t y n) (A.cut_saturated a' a l n) (B.cut_saturated b' b l' n)]
  have := le_of_tendsto_of_tendsto' (((lim bd (by in_class)).sub (lim z oz)).add (((C.tendsto_rk z).sub (C.tendsto_rk bd)).const_mul (-σ + -τ)))
    ((ry.mul (A.tendsto_H0 a' a l (On.compl ox' ds) p)).add (rx.mul (B.tendsto_H0 b' b l' (On.compl oy' dt) q))) fun n =>
      (le_H0 (C.cut_mono z k n) (C.cut_mono (Bdl.tens a b) k' n) _).trans <| by
        rw [top, low]
        exact H0_quotProduct_le (A.lies_cut s x' n) (A.lies_cut s x n) (B.lies_cut t y' n) (B.lies_cut t y n) (A.cut_saturated a' a l n) (B.cut_saturated b' b l' n) _ _
  simp only [h]; linarith

omit r

theorem colength_diagonal (e : Regular E) (e' : Regular E') :
    colength (Sum.elim (fun _ => E) fun _ => E') (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit)) = ∫ v, (E ⊔ E') v := by
  obtain ⟨S, o, ⟨A⟩⟩ := exists_approx_off (J := Sum.elim (fun _ : Unit => E) fun _ : Unit => E') (by simp [e, e']) (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit))
  have n : Neutral (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit)) := by in_class
  refine tendsto_nhds_unique (by simpa only [n.2, zero_add] using A.tendsto_height n.1 o) (((A.tends (.inl ())).inf (A.tends (.inr ()))).height.congr fun n => ?_)
  rw [← height_map_eq (f := .pair (1 : Mat Unit Unit) (1 : Mat Unit Unit)) (by simp +contextual [funext_iff])]
  congr 1; ext x
  simp only [Approx.cut, sheaf_ker, Lin.Sub.mem_map]
  refine ⟨by rintro ⟨y, m, rfl⟩; simpa [Unique.forall_iff] using m, fun m => ?_⟩
  have : x (.inl ()) = x (.inr ()) := by simpa [funext_iff, sub_eq_zero, Unique.forall_iff] using (Lin.Sub.mem_inf.1 m).1
  exact ⟨fun _ => x (.inl ()), ⟨mem_box.1 m.2 _, this ▸ mem_box.1 m.2 _⟩, by simp [funext_iff, this]⟩

theorem colength_graph (e : Regular E) (f : Mat ι κ) (b : Bdl X) :
    colength (Sum.elim (fun _ => 0) fun _ => E) (X.map (.pair (1 : Mat ι ι) f)) = lenMod E ((sheaf X).map f) := by
  obtain ⟨S, o, ⟨A⟩⟩ := exists_approx_off (fun _ : Unit => e) X
  have q := tendsTo_sheaf_sat (A.tends ())
  have l n := lies_sheaf (Lies.on_sat (A.lies () n))
  let B : Approx (Sum.elim (fun _ : ι => 0) fun _ : κ => E) S := { A with
    I := Sum.elim (fun _ n => sheaf (sat (A.I () n))) fun _ => A.I ()
    tends := Sum.forall.2 ⟨fun _ => q, fun _ => A.tends ()⟩, sat_eq := by simp [A.sat_eq], lies := Sum.forall.2 ⟨fun _ => l, fun _ => A.lies ()⟩ }
  have o' := Class.map (f := f) _ (lies_sheaf o)
  have := tendsto_nhds_unique (B.tendsto_height (Bdl.map (f := .pair 1 f) b) (Class.map _ o)) <|
    (((tendsto_height_inf q fun n => ⟨S, l n, lies_sheaf o⟩).add (tendsto_height_inf (A.tends ()) fun n => ⟨S, A.lies () n, o'⟩)).sub
      (tendsto_height_inf q fun n => ⟨S, l n, o'⟩)).congr fun n => by
      have a : Sheaf.Apart _ (sheaf X) := ⟨S, l n, lies_sheaf o⟩
      have h := len_map f (sheaf (sat (A.I () n)) • sheaf X) ((A.I () n).pow κ)
      rw [← smul_map f a, sheaf_smul a, sheaf_smul ⟨S, l n, o'⟩, len_eq, len_eq, inf_assoc,
        (inf_eq_right (a := pow κ (sheaf (sat (A.I () n)))) (b := (A.I () n).pow κ)).2 (box_mono fun _ => le_sheaf_sat _)] at h
      suffices B.cut (X.map (.pair 1 f)) n = (sheaf X ⊓ (sheaf (sat (A.I () n))).pow ι ⊓ ((A.I () n).pow κ).comap f).map (.pair (1 : Mat ι ι) f) by
        rw [this, height_graph]; linarith
      rw [Approx.cut, sheaf_graph f b, ← map_inf_comap]; congr 1; ext; simp [B, and_assoc]
  simp only [ht_graph f b, lenMod_zero, height_sheaf b] at this; linarith

theorem colength_pres (e : Integrable E) (p : Pres L Unit) :
    colength (Sum.elim (fun i => order (p.V i)) fun _ => E) (p.X.map (.pair (1 : Mat p.κ p.κ) p.f)) ≤ lenMod E p.val - vol (fun i => -p.V i) p.X := by
  have := Fintype.ofFinite p.κ
  let G := (sheaf p.X ⊓ ideals p.V).map (.pair (1 : Mat p.κ p.κ) p.f)
  grw [colength_le _ _ G, twistColengthLeak_le_finsum (I := Sum.elim (fun i => ideal (p.V i)) fun _ => p.val) (by simp [e, integrable_order])]
  · simp [G, height_graph, ht_graph, p.bdl, height_inf_ideals p.nonneg, deg, finsum_eq_sum_of_fintype, lenMod_order (p.nonneg _), neg_add_eq_sub]
  · rintro _ ⟨x, m, rfl⟩
    exact mem_box.2 (Sum.forall.2 ⟨by simpa using m.2, fun _ => ⟨x, m, by simp [funext_iff]⟩⟩)

theorem lenMod_pres {V : L.Div} (h : 0 ≤ V) (p : Pres L Unit) :
    lenMod (order V) p.val = vol (fun i => -p.V i) p.X - vol (fun i => -Sum.elim p.V (fun _ => V) i) (p.X.map (.pair (1 : Mat p.κ p.κ) p.f)) := by
  have := height_inf_ideals (V := Sum.elim p.V fun _ => V) (Sum.forall.2 ⟨p.nonneg, fun _ => h⟩) (Bdl.map (f := .pair 1 p.f) p.bdl)
  have e : (ideals (Sum.elim p.V fun _ => V)).comap (.pair 1 p.f) = ideals p.V ⊓ ((ideal V).pow Unit).comap p.f := by ext; simp [-pow_unit]
  rw [sheaf_graph _ p.bdl, ← map_inf_comap, height_graph, e, deg, ht_graph _ p.bdl] at this
  rw [lenMod_order h, Pres.val, len_map, len_eq, inf_assoc, this, height_inf_ideals p.nonneg p.bdl, deg]; ring

end GaussianFoundations.Motives.GaloisCurveConstruction
