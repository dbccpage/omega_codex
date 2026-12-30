import Gln.GaussianModel.SteinbergForms.Descent.Samples.AdditionalCoordinates
import Gln.GaussianModel.SteinbergForms.Descent.Samples.Defs

noncomputable section

namespace SteinbergForms.Descent.Sample
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass SteinbergRankThree.Picard.Slices Angles Angle Angle.Form Real Finset

variable {Ω Ω' : Lin} {h n s : ℕ} {γ η : ℝ} {Z : Set Site}

section
variable {β J J' : Type} [Fintype β] [DecidableEq β] [Preorder J] [Preorder J'] {B : β → FreeIntComplex}

variable (B) in
abbrev sumAmbient : FreeIntComplex where
  κ := Σ p, (B p).κ
  deg a := (B a.1).deg a.2
  d := .sigma fun p => (B p).d
  dd x := by ext p; simp; exact congrFun ((B p.1).dd _) p.2
  support {_ b} r := of_row_ne_zero r (fun a => (B b.1).deg b.2 = (B a.1).deg a.2 + 1) fun x h => by
    rw [Mat.sigma_app]; exact app_eq_zero fun a r => h _ ((B b.1).support r)

variable (T : ∀ p, Oper Ω (B p) J J') (c : β → J' →o J)

@[simps] def glue : Oper Ω (sumAmbient B) J (Σ _ : β, J') where
  sub j := Lin.Sub.sigma fun p => if p = j.1 then (T p).sub j.2 else ⊥
  corner a j := if a.1 = j.1 then (T a.1).corner a.2 j.2 else c j.1 j.2
  sub_mono := by
    rintro _ _ ⟨p, i, j, l⟩ x m; rw [Lin.Sub.mem_sigma] at m ⊢; intro q
    have := m q; dsimp only at this ⊢; split_ifs at this ⊢; exacts [(T q).sub_mono l this, this]
  corner_mono a := by rintro _ _ ⟨p, i, j, l⟩; dsimp only; split; exacts [(T _).corner_mono _ l, (c p).mono l]
  support {_ b} r j := of_row_ne_zero r (fun a => (if a.1 = j.1 then (T a.1).corner a.2 j.2 else c j.1 j.2) ≤
    if b.1 = j.1 then (T b.1).corner b.2 j.2 else c j.1 j.2) fun x h => by
      rw [Mat.sigma_app]; exact app_eq_zero fun a r => h _ (by dsimp only; split; exacts [(T _).support r _, le_rfl])
  d_mem m := by
    simp only [Lin.Sub.mem_sigma, Mat.sigma_app] at m ⊢; intro q
    have := m q; split_ifs at this ⊢; exacts [(T q).d_mem this, by simp [Lin.Sub.mem_bot.1 this]]
  graded c m := by
    simp only [Lin.Sub.mem_sigma] at m ⊢; intro q
    have := m q; split_ifs at this ⊢; exacts [(T q).graded c this, by simp [funext_iff.1 (Lin.Sub.mem_bot.1 this)]]

theorem slice_glue (j q) : slice (glue T c) j q = Lin.Sub.sigma fun p => if p = j.1 then slice (T p) j.2 q else ⊥ := by
  ext x; rw [mem_slice]; simp only [glue, Lin.Sub.mem_sigma, Sigma.forall, ← forall_and]
  refine forall_congr' fun p => ?_; split; exacts [mem_slice.symm, by simp +contextual [funext_iff]]

theorem exists_glue_quasi (G : Cx Ω J) (p) (m) : ∃ f : (((glue T c).act G).comap (⟨p, ·⟩) m).Hom ((T p).act G), f.IsQuasi := by
  refine ⟨⟨.pull fun a => (a.1, ⟨p, a.2⟩), fun x => by simp [FreeIntComplex.sign], fun k => ?_⟩, isQuasi_of_bijective _ (fun y k => ?_) fun x k z => ?_⟩
  · obtain ⟨a, b⟩ := (mem_act (glue T c) G).1 k
    exact (mem_act _ _).2 ⟨fun i => by simpa using Lin.Sub.mem_sigma.1 (a i) p, fun e => by simpa using b ⟨p, e⟩⟩
  · obtain ⟨a, b⟩ := (mem_act _ _).1 k
    refine ⟨fun e => Pi.single (M := fun p => (B p).κ → Ω.M) p (fun a => y (e.1, a)) e.2.1 e.2.2,
      (mem_act (glue T c) G).2 ⟨fun i => Lin.Sub.mem_sigma.2 fun q => ?_, fun ⟨q, e⟩ => ?_⟩, by simp⟩ <;> obtain rfl | n := eq_or_ne q p
    exacts [by simpa using a i, by simp [n], by simpa using b e, by simp [n]]
  ext ⟨i, q, e⟩; obtain rfl | n := eq_or_ne q p
  · simpa using congrFun z (i, e)
  · have := Lin.Sub.mem_sigma.1 (((mem_act (glue T c) G).1 k).1 i) q; rw [ite_eq_right n] at this; exact congrFun (Lin.Sub.mem_bot.1 this) e

omit [Fintype β] [DecidableEq β]
variable {J'' J₀ : Type} [Preorder J''] [Preorder J₀] {A A' : FreeIntComplex} (S : Oper Ω A J J') (U : Oper Ω A' J' J'')

def viaIso (f : J → J₀) (m) (G : Cx Ω J₀) : ((via f m (S.comp U)).act G).Iso (U.act (S.act (G.comap f m))) := (S.compIso U (G.comap f m)).symm

theorem onto_act (f : J₀ → J') (m G) : (onto S f m).act G = (S.act G).comap f m := rfl

theorem comp_sub_congr {i j} (a : U.sub i = U.sub j) (b : ∀ a, S.sub (U.corner a i) = S.sub (U.corner a j)) : (S.comp U).sub i = (S.comp U).sub j := by
  ext; simp [a, b]
end

section
variable {I : Type} [DecidableEq I] [Fintype I] {T : Test Ω I}

theorem slice_test {P : Class Ω} {S p} (t : ∀ R, p (S \ T.coins ∪ R) → P (T.part R)) : P (slice T.oper S p) := by
  classical
  convert P.finsetSup (s := {R | p (S \ T.coins ∪ R)}) (X := T.part) (by simpa)
  refine le_antisymm (fun x m => ?_) (Finset.sup_le fun R r => map_le_iff.2 fun x m => mem_slice.2 ⟨?_, by simp at r ⊢; grind⟩)
  · rw [mem_slice] at m
    convert sum_mem (t := {R | p (S \ T.coins ∪ R)}) fun R r => le_sup (f := T.part) r ⟨x, m.1, rfl⟩ using 1
    ext a; simpa using m.2 a
  · simpa using! T.oper.graded (j := ∅) (fun _ U => if U = R then 1 else 0) m

variable [Tensor Ω] [Complete Ω] [IsRich Ω] {C : CoinSiteAssignment Ω I} {G : Cx Ω (Finset I)}

omit [Complete Ω] [IsRich Ω] in
theorem sum_le_error {X : Type*} [Triangles X] {J : Type} [Preorder J] (σ : Angles X) (E) (G : Cx Ω J) (j) (u : ℝ) (s : Finset ℤ) :
    ∑ m ∈ s, |G.h m j / u - deg σ E m| ≤ ∑ᶠ m, |G.h m j / u - deg σ E m| := by
  have f : Function.HasFiniteSupport fun m => |G.h m j / u - deg σ E m| := Filter.eventually_cofinite.1 <| by
    have : ∀ᶠ m in Filter.cofinite, deg σ E m = 0 := Int.cofinite_eq ▸ Filter.eventually_sup.2
      ⟨(((tendsto_intCast_atBot_iff.2 Filter.tendsto_id).atBot_mul_const pi_pos).atBot_add tendsto_const_nhds).eventually (σ.h_atBot E),
        ((tendsto_intCast_atTop_atTop.atTop_mul_const pi_pos).atTop_add tendsto_const_nhds).eventually (σ.h_atTop E)⟩
    filter_upwards [this, G.eventually_h] with m a b; simp [a, b]
  rw [← tsum_eq_finsum (L := .unconditional _) f]; exact (summable_of_hasFiniteSupport f).sum_le_tsum _ (by simp)

theorem test_near {F : Angle.Form I} (c : T.Correct C F.weight Z η) (e : T.coins = F.coins) (g : G.In (C.within (On Zᶜ))) {S} (d : Disjoint S F.coins) :
    ∑ᶠ m, |(T.act G).h m S / C.unit S - deg ((cond C).at F S) (obj C G) m| ≤ η * C.size G := by
  simpa only [deg, h_at (in_cls g) c.stable, on_eq, e, d.sdiff_eq_left] using c.h_act g (e ▸ d)
end

abbrev low (v : Vertex h n s) : Finset (Coin h n s) := v.2.toLeft.map (picked v.1)

variable (γ) in
abbrev form (v : Vertex h n s) : Angle.Form (Coin h n s) := vertex (.refl _) γ (unselectedIndices v.1) v.2.toRight

def piece (T : Test Ω (Big h n s)) (pick : Fin h → Fin n) : Oper Ω ((threeProd (.finRange h)).mul T.amb) (Finset (Coin h n s)) (Finset (Fin h × Fin s ⊕ Fin h)) :=
  via toLeft toLeft_monotone ((steps Ω .inr _).comp (onto T.oper (place pick) (place pick).mono))

def sample (T : (Fin h → Fin n) → Test Ω (Big h n s)) : Oper Ω (sumAmbient fun p => (threeProd (.finRange h)).mul (T p).amb) (Finset (Coin h n s)) (Vertex h n s) :=
  glue (fun p => piece (T p) p) fun p => ⟨fun v => low ⟨p, v⟩, fun _ _ l => map_subset_map.2 (toLeft_monotone l)⟩

theorem sample_map (T : (Fin h → Fin n) → Test Ω (Big h n s)) (φ : GaussianFoundations.Hom Ω Ω') : (sample T).map φ = sample fun p => (T p).map φ := by
  have e (S) : φ ((steps Ω (.inr : _ ↪ Big h n s) (.finRange h)).sub S) = (steps Ω' .inr (.finRange h)).sub S := by rw [← steps_map φ]; rfl
  refine oper_ext (fun v => ?_) fun a v => by simp [sample, piece]
  simp [sample, piece, apply_ite φ.toFun, Oper.apply, e]

theorem exists_sample_quasi (T : (Fin h → Fin n) → Test Ω (Big h n s)) (G q) :
    ∃ f : (((sample T).act G).comap (Vertex.of q) (Vertex.of q).monotone).Hom ((onto (T q).oper _ (place q).mono).act (raise G)), f.IsQuasi :=
  let ⟨_, i⟩ := exists_glue_quasi (fun p => piece (T p) p) _ G q (Vertex.of q).monotone
  ⟨_, isQuasi_comp i (viaIso ..).isQuasi⟩

theorem disjoint_place (q : Fin h → Fin n) (v) : Disjoint (place (s := s) q v) (wide .inl (spot true) γ (unselectedIndices q)).coins := by
  simp +contextual [disjoint_left, -Prod.exists, -Prod.forall]; grind

variable [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor Ω'] [Complete Ω'] [IsRich Ω'] {C C' : CoinSiteAssignment Ω (Coin h n s)} {B : FreeIntComplex}
  {ω : Oper Ω B (Finset (Coin h n s)) (Vertex h n s)} {G : Cx Ω (Finset (Coin h n s))}

variable (C γ Z η) in
inductive CubeSample : ∀ {B : FreeIntComplex}, Oper Ω B (Finset (Coin h n s)) (Vertex h n s) → Prop
  | mk (T : (Fin h → Fin n) → Test Ω (Big h n s)) (p : 0 < γ) (e : 0 < η) (z : Z.Countable) (d : Disjoint Z C.all)
    (coins : ∀ p, (T p).coins = (wide .inl (spot true) γ (unselectedIndices p)).coins)
    (correct : ∀ p, (T p).Correct (widen _ C) (wide .inl (spot true) γ (unselectedIndices p)).weight Z (η / Fintype.card (Finset (Big h n s)))) : CubeSample (sample T)

variable (C) in
theorem exists_disjoint_cubeSample (p : 0 < γ) (e : 0 < η) {R : Set Site} (r : R.Countable) : ∃ (B : FreeIntComplex) (ω : Oper Ω B _ _) (Z : _), Disjoint Z R ∧ CubeSample γ η Z C ω := by
  choose T Z c d t using fun q : Fin h → Fin n => Test.exists_correct (widen _ C) (stable_wide .inl (spot true) (unselectedIndices q) p (by simp))
    (wide .inl (spot true) γ (unselectedIndices q)).coins r (div_pos e (Nat.cast_pos.2 (Fintype.card_pos (α := Finset (Big h n s)))))
  have z := Set.countable_iUnion fun q => (t q).countable
  have a := Set.disjoint_iUnion_left.2 fun q => (t q).disjoint
  exact ⟨_, _, _, Set.disjoint_iUnion_left.2 d, T, p, e, z, by rwa [all_widen] at a, c, fun q => ⟨(t q).stable, z, a,
    fun S => On.mono ((t q).on_part S) (Set.union_subset_union_left _ (Set.subset_iUnion Z q)),
    fun e _ _ g => (t q).near e fun n S => ⟨(g n S).1, On.mono (g n S).2 (Set.compl_subset_compl.2 (Set.subset_iUnion Z q))⟩⟩⟩

omit [Complete Ω] [IsRich Ω] in
theorem agree_widen {Q} (a : C.Agree C' Q) : (widen _ C).Agree (widen _ C') (wide .inl (spot true) γ Q).coins :=
  ⟨by simp [funext_iff, a.1], by rintro (k | k) m; exacts [a.2 k (by simpa [-Prod.exists] using m), by simp]⟩

namespace CubeSample
variable (H : CubeSample γ η Z C ω)
include H

theorem pos : 0 < γ := by cases H; assumption
theorem err_pos : 0 < η := by cases H; assumption
theorem countable : Z.Countable := by cases H; assumption
theorem disjoint : Disjoint Z C.all := by cases H; assumption

theorem map (j : SitedFieldEmbedding Ω Ω') : CubeSample γ η Z (C.map j) (ω.map j.toHom) := by
  obtain ⟨T, p, e, z, d, c, t⟩ := H
  rw [sample_map]; exact .mk (fun p => (T p).map j.toHom) p e z d c fun q => by rw [← widen_map]; exact (t q).map j

theorem copy (g : Equiv.Perm Site) : CubeSample γ η (g '' Z) (C.copy g) (ω.map (perm g).toHom) := by
  obtain ⟨T, p, e, z, d, c, t⟩ := H
  rw [sample_map]
  exact .mk (fun p => (T p).map (perm g).toHom) p e (z.image g) (by rwa [all_copy, Set.disjoint_image_iff g.injective]) c fun q => by
    rw [← widen_copy]; exact (t q).copy g

theorem corner : ∃ c : (Fin h → Fin n) → B.κ → Finset (Coin h n s), (∀ p a, c p a ⊆ unselectedIndices p) ∧ ∀ a v, ω.corner a v = low v ∪ c v.1 a := by
  obtain ⟨T, -, -, -, -, c, -⟩ := H
  refine ⟨fun p a => if a.1 = p then ((T a.1).corner a.2.2).toLeft else ∅, fun p a => ?_, fun a ⟨p, v⟩ => ?_⟩ <;> obtain rfl | e := eq_or_ne a.1 p
  · intro k m; simpa [c, -Prod.exists] using (T a.1).corner_subset a.2.2 (by simpa using m : .inl k ∈ _)
  · simp [e]
  · ext k; simp [sample, piece, c, -Prod.exists]
  · simp [sample, e]; rfl

theorem sub_eq (p S T) : ω.sub ⟨p, disjSum S T⟩ = ω.sub ⟨p, disjSum ∅ T⟩ := by
  obtain ⟨U, -, -, -, -, -, -⟩ := H
  have key (l) {R R' : Finset (Big h n s)} (e : ∀ k, .inr k ∈ R ↔ .inr k ∈ R') : (steps Ω .inr l).sub R = (steps Ω .inr l).sub R' := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      have : (step Ω fun a => (.inr : _ ↪ Big h n s) (b, a)).sub R = (step Ω fun a => (.inr : _ ↪ Big h n s) (b, a)).sub R' := by ext; simp [e]
      exact comp_sub_congr _ (steps Ω .inr l) ih fun _ => by rwa [steps_corner, steps_corner]
  have e (q) : (piece (U q) q).sub (disjSum S T) = (piece (U q) q).sub (disjSum ∅ T) := by
    rw [piece, via_sub, via_sub]; exact comp_sub_congr _ _ rfl fun _ => key _ (by simp)
  simp only [sample, glue_sub, e]

theorem on_slice (v S) : On (Z ∪ ⋃ k ∈ unselectedIndices v.1 \ S, C.sites k) (slice ω v (S ⊆ ·)) := by
  obtain ⟨T, -, -, -, -, c, t⟩ := H
  rw [sample, slice_glue]; refine Class.sigma _ fun p => ?_; split; swap; simp
  subst p
  refine slice_comp_mem (p := (S ⊆ toLeft ·)) (q := (S ⊆ toLeft ·)) (U := onto (T v.1).oper _ (place v.1).mono) (by simp) (fun _ => steps_mem ..) <|
    slice_test (p := (S ⊆ toLeft ·)) fun R r => On.mono ((t _).on_part R) (Set.union_subset_union_right _ (Set.iUnion₂_subset ?_))
  rintro (k | k) m; swap; simp
  refine Set.subset_iUnion₂_of_subset k ?_ le_rfl
  have := @r k; simp [c, -Prod.exists] at m this ⊢; tauto

theorem on_sub (v) : On (Z ∪ ⋃ k ∈ unselectedIndices v.1, C.sites k) (ω.sub v) := by
  simpa [show slice ω v (fun _ => True) = ω.sub v by ext; simp [mem_slice]] using H.on_slice v ∅

variable (d : Disjoint Z C'.all) (g : G.In (C'.within (On Zᶜ)))
include d g

theorem near (v) (a : C.Agree C' (unselectedIndices v.1)) :
    ∑ᶠ m, |(ω.act G).h m v / C'.unit (low v) - deg ((cond C').at (form γ v) (low v)) (obj C' G) m| ≤ η * C'.size G := by
  obtain ⟨T, p, e, -, -, c, t⟩ := H
  obtain ⟨q, v⟩ := v
  have := test_near ((t q).congr (c q ▸ agree_widen a) (by simpa)) (c q) (isIn_raise g) (disjoint_place q v)
  obtain ⟨_, i⟩ := exists_sample_quasi T G q
  have k (m) := (congrFun₂ i.h_eq m v).symm
  simp only [onto_act, Test.oper_act] at k; simp only [Cx.h_comap] at k
  simp only [deg, h_raise p (in_cls g), k, unit_widen, toLeft_place] at this
  refine this.trans ?_
  grw [CoinSiteAssignment.size, sum_le_card_nsmul _ _ (C'.size G) fun S _ => by have := C'.unit_pos S.toLeft; grw [unit_widen, size_raise_le, le_size]]
  rw [nsmul_eq_mul, ← mul_assoc, card_univ, div_mul_cancel₀ _ (by simp)]

theorem total (q S) (a : C.Agree C' (unselectedIndices q)) :
    (((ω.act G).comap (Vertex.of q) (Vertex.of q).monotone).koszul ⊤ (.ofFn .inr)).size (disjSum S ∅) / C'.unit (S.map (picked q)) ≤
      γ ^ h * ((cond C').at (Form.plain (unselectedIndices q) fun _ => bias γ) (S.map (picked q))).mass (obj C' G) + η * C'.size G := by
  obtain ⟨T, p, e, -, -, c, t⟩ := H
  obtain ⟨_, i⟩ := exists_sample_quasi T G q
  obtain ⟨_, i₁⟩ := exists_koszul_quasi i (.ofFn .inr)
  obtain ⟨i₂⟩ := koszul_act (T := onto (T q).oper _ (place q).mono) (f := spot false) (f' := .inr) (x := ⊤) (x' := ⊤) (fun b => ⟨fun _ => rfl,
    fun a S => by ext (k | k) <;> simp [c]; grind, fun a S => by
      have := @(T q).corner_subset a (spot false b); ext (k | k) <;> simp [c] at this ⊢; grind⟩) (fun _ => rfl) (raise G) (.finRange h)
  rw [← List.ofFn_eq_map] at i₂
  rw [size_eq i₁, size_eq i₂.isQuasi]; clear i i₁ i₂
  have i : ∃ f : (G.comap toLeft toLeft_monotone).Hom ((raise G).koszul ⊤ ((List.finRange h).map (spot false))), f.IsQuasi :=
    exists_steps_quasi (k := .inr) (List.nodup_finRange h) fun b _ m S => congrArg (G.sub m) (by ext; simp)
  have x : ((raise G).koszul ⊤ ((List.finRange h).map (spot false))).In ((widen _ C').within (On Zᶜ)) := fun m S => by
    have g := isIn_raise g; generalize raise G = X at g
    refine koszul_mem (P := (widen _ C').within _ S) (fun _ _ => Class.top _) (fun m R r => ?_) m
    exact ⟨cls_widen.2 (C'.cls_mono (fun k i => by simpa using r (mem_toLeft.1 i)) (cls_widen.1 (g m R).1)), (g m R).2⟩
  generalize (raise G).koszul _ _ = X at i x
  obtain ⟨_, i⟩ := i
  have := test_near ((t q).congr (c q ▸ agree_widen a) (by simpa)) (c q) x (disjoint_place q (S.disjSum ∅))
  have k : (widen _ C').size X ≤ Fintype.card (Finset (Big h n s)) * C'.size G :=
    (sum_le_card_nsmul _ _ _ fun S _ => by rw [← size_eq i, unit_widen]; exact le_size (G := G) _).trans_eq (nsmul_eq_mul ..)
  grw [k, ← mul_assoc, div_mul_cancel₀ η (Nat.cast_ne_zero.2 Fintype.card_ne_zero), obj, ← i.cl_eq (isIn_wide (in_top (in_cls g))) (in_top (in_cls x)),
    unit_widen] at this
  have w := mass_wide p (in_cls g) (unselectedIndices q) (place q (S.disjSum ∅))
  simp only [toLeft_place, toLeft_disjSum] at this w
  refine hasSum_le_of_sum_le ((hasSum_size ..).div_const _) fun F => ?_
  grw [← this, ← w, ← sum_le_error (s := F), ← sum_deg_le_mass _ _ F, ← sum_add_distrib]
  exact sum_le_sum fun m _ => sub_le_iff_le_add'.1 (le_abs_self _)

end CubeSample
end SteinbergForms.Descent.Sample
