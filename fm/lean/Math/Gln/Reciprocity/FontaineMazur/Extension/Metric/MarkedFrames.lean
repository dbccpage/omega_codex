import Gln.Reciprocity.FontaineMazur.Extension.Metric.FramePairs
import Gln.Reciprocity.FontaineMazur.Extension.NearlySlopePreserving
import Gln.Reciprocity.FontaineMazur.Extension.IndependentSummand
import Gln.Reciprocity.FontaineMazur.Extension.CommonSubstructure

noncomputable section

open MeasureTheory Set MetricLattice Topology
open Filter hiding map_sup map_inf map_top map_bot

namespace FontaineMazurTheory.Naming

open IndexRelabelling Scales Bundle

variable {Λ Λ' : DepthSpace} {G : Ground Λ} {μ : Measure ℝ} {ι : Type} {M N P Q : Bundle Λ'}

structure Side (η : ℝ) (act : G.Symmetry → Embedding P P) (f : ℕ ↪ ℕ) (t : Tensor M N P) (r : Grading P.Sub μ) :
    Prop where
  degGE : ∀ {A}, MeasurableSet A → (r A).DegGE (-η)
  mem : ∀ {A}, MeasurableSet A → ∀ σ, ∃ V : M.Sub, V.FinDeg ∧ t.left V = (act (.rename f)).sub ((act σ).sub (r A))

structure Marked (D : Grading G.Sub μ) (close : Set (ι × ℝ)) (nets : Set (Finset ι × ℝ)) (φ : DepthHom Λ Λ')
    (η p : ℝ) extends G.Frame φ η where
  s : Splitting P
  act_fst : ∀ σ, (act σ).sub s.fst = s.fst
  act_snd : ∀ σ, (act σ).sub s.snd = s.snd
  splits_left : ∀ V, s.Splits (t.left V)
  splits_right : ∀ W, s.Splits (t.right W)
  splits_lat : ∀ Y Z, s.SplitsLat (t.lat Y Z)
  indep : ∀ V W, |val (t.left V ⊓ t.right W ⊓ s.fst) - p * (val V * val W)| ≤ η
  r : ι → Grading P.Sub μ
  r' : ι → Grading P.Sub μ
  side : ∀ k, Side η act even t (r k)
  side' : ∀ k, Side η act odd t.swap (r' k)
  commute : ∀ k l, (r k).Commute (r l)
  triangle : ∀ k {A B C}, Triangle D A B C →
    (act (.rename even)).sub (r k A) ⊓ (act (.rename odd)).sub (r k B) ≤ old.sub (D C)
  near : ∀ x ∈ close, ∀ {A B}, Triangle D (Iic x.2) A B → s.fst ⊓ r x.1 A ≤ r' x.1 B
  net : ∀ x ∈ nets, s.fst ≤ x.1.sup fun k => r k (Iic x.2)

variable {D : Grading G.Sub μ} {close : Set (ι × ℝ)} {nets : Set (Finset ι × ℝ)} {p : ℝ} {f : ℕ ↪ ℕ}

section Limit

variable {Λs : ℕ → DepthSpace} {η : ℕ → ℝ} (hη : Tendsto η ultrapower.filter (𝓝 0))

include hη

theorem exists_subLim {d : ultrapower.DepthLimit Λs Λ'} {Ps : ∀ n, Bundle (Λs n)} (C : ultrapower.BundleLimit d Ps P)
    {S : ∀ n, (Ps n).Sub} (h : ∀ n, (S n).DegGE (-η n)) : ∃ S', C.SubLim S S' ∧ S'.DegGE 0 := by
  obtain ⟨S', l, -⟩ := C.exists_of_degGE (a := -1) ((hη.eventually_le_const one_pos).mono fun n le => (h n).mono (by simpa))
  exact ⟨S', l, l.degGE_of_tendsto (.of_forall h) (by simpa using hη.neg)⟩

theorem Side.exists_limit {d : ultrapower.DepthLimit Λs Λ'} {Ms Ns Ps : ∀ n, Bundle (Λs n)}
    {A : ultrapower.BundleLimit d Ms M} {B : ultrapower.BundleLimit d Ns N} {C : ultrapower.BundleLimit d Ps P} {t t'}
    (T : ultrapower.TensorLimit A B C t t') {act : ∀ n, G.Symmetry → Embedding (Ps n) (Ps n)}
    {act' : G.Symmetry → Embedding P P} (E : ∀ σ, ultrapower.EmbeddingLimit C C (act · σ) (act' σ))
    (hN : ∀ n, (Ns n).NearNeutral (η n)) {r : ∀ n, Grading (Ps n).Sub μ} (h : ∀ n, Side (η n) (act n) f (t n) (r n)) :
    ∃ r' : Grading P.Sub μ, (∀ {A}, MeasurableSet A → C.SubLim (r · A) (r' A)) ∧ Side 0 act' f t' r' := by
  choose! ρ lim deg using fun A (hA : MeasurableSet A) => exists_subLim hη C fun n => (h n).degGE hA
  refine ⟨⟨ρ, fun {A} hA => ?_, (lim _ .univ).eq .top (by simp), fun hA hB => (lim _ (hA.inter hB)).eq
    ((lim _ hA).inf (lim _ hB)) (.of_forall fun n => (r n).map_inter hA hB)⟩, lim _, fun hA => by simpa using deg _ hA,
    fun hA σ => ?_⟩
  · rw [(lim A hA).val_eq (.of_forall fun n => (r n).val_eq hA), (r 0).measure_eq hA, (r 0).val_eq hA]
  · choose V fin hV using fun n => (h n).mem hA σ
    obtain ⟨V', l, fin', -⟩ := exists_subLim hη A (S := V) fun n => ⟨fin n, by
      rw [← (hN n).deg_left (t n) (fin n), hV]
      exact (Embedding.degGE_sub _ (Embedding.degGE_sub _ ((h n).degGE hA))).2⟩
    exact ⟨V', fin', (T.left l).eq ((E _).sub ((E σ).sub (lim _ hA))) (.of_forall hV)⟩

theorem Marked.exists_limit {cs : ℕ → Set (ι × ℝ)} {ns : ℕ → Set (Finset ι × ℝ)} {φ : ∀ n, DepthHom Λ (Λs n)}
    (F : ∀ n, Marked D (cs n) (ns n) (φ n) (η n) p) (hc : ∀ x ∈ close, ∀ᶠ n in atTop, x ∈ cs n)
    (hn : ∀ x ∈ nets, ∀ᶠ n in atTop, x ∈ ns n) : ∃ (Λ' : DepthSpace) (ψ : DepthHom Λ Λ'), Nonempty (Marked D close nets ψ 0 p) := by
  obtain ⟨Λ', ⟨d⟩⟩ := ultrapower.exists_depthLimit Λs
  have := NearNeutral.isTame (fun n => (F n).old.nearNeutral) hη
  have := NearNeutral.isTame (fun n => (F n).embedLeft.nearNeutral) hη
  have := NearNeutral.isTame (fun n => (F n).embedRight₂.nearNeutral) hη
  obtain ⟨M, ⟨A⟩⟩ := ultrapower.exists_bundleLimit d fun n => (F n).M
  obtain ⟨N, ⟨B⟩⟩ := ultrapower.exists_bundleLimit d fun n => (F n).N
  obtain ⟨P, ⟨C⟩⟩ := ultrapower.exists_bundleLimit d fun n => (F n).P
  obtain ⟨t, T⟩ := ultrapower.exists_tensorLimit A B C fun n => (F n).t
  choose act E using fun σ => ultrapower.exists_embeddingLimit C C fun n => (F n).act σ
  obtain ⟨old, os, ol⟩ := NearMap.exists_limit (fun n => (F n).old) hη C
  obtain ⟨embedLeft, ls, ll⟩ := NearMap.exists_limit (fun n => (F n).embedLeft) hη A
  obtain ⟨embedRight₂, rs, rl⟩ := NearMap.exists_limit (fun n => (F n).embedRight₂) hη B
  obtain ⟨s, s₁, s₂, ss, sl⟩ := C.exists_splitting fun n => (F n).s
  choose r lim side using fun k => Side.exists_limit hη T (act := fun n => (F n).act) E
    (fun n => (F n).embedRight₂.nearNeutral) fun n => (F n).side k
  choose r' lim' side' using fun k => Side.exists_limit hη T.swap (act := fun n => (F n).act) E
    (fun n => (F n).embedLeft.nearNeutral) fun n => (F n).side' k
  choose a ha using A.exists_family
  choose b hb using B.exists_family
  exact ⟨Λ', d.homOf φ, ⟨{
    P, M, N, t, act, old, embedLeft, embedRight₂, s, r, r', side, side'
    act_one := (E 1).eq .refl (.of_forall fun n => (F n).act_one)
    act_mul σ τ := (E _).eq ((E τ).trans (E σ)) (.of_forall fun n => (F n).act_mul σ τ)
    act_original σ := ⟨fun S => (os _).eq ((E σ).sub (os S)) (.of_forall fun n => ((F n).act_original σ).sub S),
      fun Y => (ol _).eq ((E σ).lat (ol Y)) (.of_forall fun n => ((F n).act_original σ).lat Y)⟩
    left_embed₂ S := (T.left (ls S)).eq (os _) (.of_forall fun n => (F n).left_embed₂ S)
    right_embed₂ S := (T.right (rs S)).eq (os _) (.of_forall fun n => (F n).right_embed₂ S)
    lat_embed Y Z := (T.lat (ll Y) (rl Z)).eq (ol _) (.of_forall fun n => (F n).lat_embed Y Z)
    act_fst σ := ((E σ).sub s₁).eq s₁ (.of_forall fun n => (F n).act_fst σ)
    act_snd σ := ((E σ).sub s₂).eq s₂ (.of_forall fun n => (F n).act_snd σ)
    splits_left V := ss (T.left (ha V)) fun n => (F n).splits_left _
    splits_right W := ss (T.right (hb W)) fun n => (F n).splits_right _
    splits_lat Y Z := sl (T.lat (A.lat_exists_family Y).choose_spec (B.lat_exists_family Z).choose_spec)
      fun n => (F n).splits_lat _ _
    indep V W := le_of_tendsto_of_tendsto' ((((T.left (ha V)).inf (T.right (hb W))).inf s₁).tendsto_val.sub
      (((ha V).tendsto_val.mul (hb W).tendsto_val).const_mul p)).abs hη fun n => (F n).indep _ _
    commute k l _ hB _ hA := (lim l hB).le (((lim l hB).inf (lim k hA)).sup ((lim l hB).inf (lim k hA.compl)))
      (.of_forall fun n => (F n).commute k l hB hA)
    triangle k _ _ _ h := (((E _).sub (lim k h.hA)).inf ((E _).sub (lim k h.hB))).le (os _)
      (.of_forall fun n => (F n).triangle k h)
    near x hx _ _ h := (s₁.inf (lim _ h.hB)).le (lim' _ h.hC)
      (((hc x hx).filter_mono ultrapower_le).mono fun n m => (F n).near x m h)
    net x hx := s₁.le (.finset_sup x.1 fun k _ => lim k measurableSet_Iic)
      (((hn x hx).filter_mono ultrapower_le).mono fun n => (F n).net x) }⟩⟩

end Limit

theorem exists_act (act : G.Symmetry → Embedding P P) (one : act 1 = .refl _)
    (mul : ∀ σ τ, act (σ * τ) = (act τ).trans (act σ)) (e : Subquotient Q P)
    (bot : ∀ σ, (act σ).sub (e.sub ⊥) = e.sub ⊥) (top : ∀ σ, (act σ).sub (e.sub ⊤) = e.sub ⊤) :
    ∃ act' : G.Symmetry → Embedding Q Q, act' 1 = .refl _ ∧ (∀ σ τ, act' (σ * τ) = (act' τ).trans (act' σ)) ∧
      (∀ σ X, (act' σ).sub (e.res X) = e.res ((act σ).sub X)) ∧ ∀ σ Y, (act' σ).lat (e.lat Y) = e.lat ((act σ).lat Y) := by
  choose act' hs hl using fun σ => Subquotient.exists_embedding (act σ) e e (bot σ).symm (top σ).symm rfl rfl
  have ext {m m' : Embedding Q Q} (h : ∀ X, e.sub (m.sub X) = e.sub (m'.sub X))
      (k : ∀ Y, m.lat (e.lat Y) = m'.lat (e.lat Y)) : m = m' :=
    Embedding.ext (DFunLike.ext _ _ fun X => e.sub_injective (h X)) (DFunLike.ext _ _ (e.lat_surjective.forall.2 k))
  exact ⟨act', ext (by simp [hs, one]) (by simp [hl, one]), fun σ τ => ext (by simp [hs, mul]) (by simp [hl, mul]),
    fun σ X => e.sub_injective (by simp only [hs, e.sub_res, map_sup, map_inf, bot, top]), hl⟩

variable {φ : DepthHom Λ Λ'}

theorem Marked.val_fst (F : Marked D close nets φ 0 p) : val F.s.fst = p := by
  simpa [F.embedLeft.dim_eq, F.embedRight₂.dim_eq, sub_eq_zero] using F.indep ⊤ ⊤

theorem Marked.nonempty_restrict (F : Marked D close nets φ 0 p) (pos : 0 < p) : Nonempty (Marked D close nets φ 0 1) := by
  have := F.old.nearNeutral.isNeutral
  obtain ⟨Q, e, bot, top, ratio, shift⟩ := exists_subquotient (bot_le (a := F.s.fst)) .bot F.s.finDeg_fst pos 0
  obtain ⟨t, tl, tr, tt⟩ := Splitting.Independent.exists_tensor (e := e)
    ⟨F.splits_left, F.splits_right, F.splits_lat, fun V W => by
      rw [ratio]; exact sub_eq_zero.1 (abs_nonpos_iff.1 (F.indep V W))⟩ bot top shift
  obtain ⟨act, act_one, act_mul, as, al⟩ := exists_act F.act F.act_one F.act_mul e (by simp [bot]) (top ▸ F.act_fst)
  have sub (X) : e.sub (e.res X) = X ⊓ F.s.fst := by rw [e.sub_res, bot, top, sup_bot_eq]
  have inf (X Y) := e.res_inf (S := X) (bot ▸ bot_le) Y
  have sup {X Y} (h : F.s.Splits X) (k : F.s.Splits Y) : e.res (X ⊔ Y) = e.res X ⊔ e.res Y :=
    e.sub_injective (by simp only [map_sup, sub, h.sup_inf_fst k])
  have fst : e.res F.s.fst = ⊤ := top ▸ e.res_sub ⊤
  obtain ⟨b, bs, bl⟩ := F.embedLeft.exists_tensor F.embedRight₂.nearNeutral t
  have hs (S) : (act (.rename even)).sub (e.res (F.old.sub S)) = b.sub S := by
    rw [bs, tl, F.left_embed₂, as, ← (F.act_original _).sub, G.left_eq]; rfl
  have hl (Y) : (act (.rename even)).lat (e.lat (F.old.lat Y)) = b.lat Y := by
    rw [bl, tt, ← F.embedRight₂.lat_o, F.lat_embed, al, ← (F.act_original _).lat, G.lat_unit]; rfl
  obtain ⟨old, os, ol⟩ := b.exists_factor _ (fun S => ⟨_, hs S⟩) fun Y => ⟨_, hl Y⟩
  replace os (S) := (act _).isometry_sub.injective ((os S).trans (hs S).symm)
  replace ol (Y) := (act _).isometry_lat.injective ((ol Y).trans (hl Y).symm)
  have key {M N : Bundle Λ'} {u : Tensor M N F.P} (u' : Tensor M N Q) {f} {r : Grading F.P.Sub μ} (h : Side 0 F.act f u r)
      (splits : ∀ V, F.s.Splits (u.left V)) (eq : ∀ V, u'.left V = e.res (u.left V)) :
      (∀ {A}, MeasurableSet A → F.s.Splits (r A)) ∧ ∃ r' : Grading Q.Sub μ, (∀ A, r' A = e.res (r A)) ∧ Side 0 act f u' r' := by
    have one {A} (hA : MeasurableSet A) := h.mem hA 1
    simp only [F.act_one, Embedding.refl_sub] at one
    refine ⟨fun hA => ?_, ⟨fun A => e.res (r A), fun hA => ?_, by simp, fun hA hB => by rw [r.map_inter hA hB, inf]⟩,
      fun _ => rfl, fun hA => e.degGE_iff.2 ?_, fun hA σ => (h.mem hA σ).imp fun V k => ⟨k.1, by simp only [as, eq, k.2]⟩⟩
    · obtain ⟨V, -, hV⟩ := one hA
      exact (F.act (.rename f)).sub_le_sub.1 (by simpa only [map_sup, map_inf, F.act_fst, F.act_snd, ← hV] using! splits V)
    · obtain ⟨V, -, hV⟩ := one hA
      rw [← (act (.rename f)).val_sub, as, ← hV, ← eq, u'.val_left, ← u.val_left, hV, Embedding.val_sub, r.measure_eq hA]
    · simpa [sub, bot, shift] using (h.degGE hA).inf F.s.degGE_fst
  choose splits r hr side using fun k => key t (F.side k) F.splits_left tl
  choose r' hr' side' using fun k => (key t.swap (F.side' k) F.splits_right tr).2
  refine ⟨{
    P := Q, M := F.M, N := F.N, t, act, act_one, act_mul, old, embedLeft := F.embedLeft, embedRight₂ := F.embedRight₂, r, r', side, side'
    act_original σ := ⟨fun S => by rw [os, os, as, (F.act_original σ).sub], fun Y => by rw [ol, ol, al, (F.act_original σ).lat]⟩
    left_embed₂ S := by rw [tl, os, F.left_embed₂]
    right_embed₂ S := by rw [tr, os, F.right_embed₂]
    lat_embed Y Z := by rw [tt, ol, F.lat_embed]
    s := ⟨⊤, ⊥, isCompl_top_bot, .top, .bot, by simp⟩
    act_fst _ := map_top _
    act_snd _ := map_bot _
    splits_left _ := by simp [Splitting.Splits]
    splits_right _ := by simp [Splitting.Splits]
    splits_lat _ _ := by simp [Splitting.SplitsLat]
    indep := by simp
    commute k l B hB A hA := by
      simpa only [hr, sup ((splits l hB).inf (splits k hA)) ((splits l hB).inf (splits k hA.compl)), inf] using
        e.res_mono (F.commute k l hB hA)
    triangle k _ _ _ h := by simpa only [hr, as, os, inf] using e.res_mono (F.triangle k h)
    near x hx _ _ h := by simpa only [hr, hr', inf, fst] using e.res_mono (F.near x hx h)
    net x hx := fst.ge.trans ((e.res_mono (F.net x hx)).trans ?_) }⟩
  exact (Finset.sup_induction (p := fun X => F.s.Splits X ∧ e.res X ≤ x.1.sup fun k => r k (Iic x.2))
    ⟨F.s.splits_bot, by simp⟩ (fun _ h _ k => ⟨h.1.sup k.1, sup h.1 k.1 ▸ sup_le h.2 k.2⟩)
    fun k m => ⟨splits k measurableSet_Iic, Finset.le_sup_of_le m (hr k _).ge⟩).2

theorem Marked.exists_denseFamilyDistances (F : Marked D {x | 0 < x.2} nets φ 0 1) (hD : G.IsDistance D)
    (dense : ∀ ε > 0, ∃ N, (N, ε) ∈ nets) :
    ∃ (G' : Ground Λ') (e : G.Extension G' φ), Nonempty (DenseFamilyDistances (D.read e.sub) ι) := by
  have top : F.s.fst = ⊤ := eq_of_le_of_val_le le_top (by simp [F.val_fst, F.old.dim_eq])
  have eq (k) := eq_of_near (F.r k) (F.r' k) fun a b lt =>
    ⟨by simpa [top] using F.near (k, b - a) (sub_pos.2 lt) (triangle_upper hD _ a),
      by simpa [top] using F.near (k, b - a) (sub_pos.2 lt) (triangle_lower hD _ a)⟩
  obtain ⟨G', e, j, ren, old, mem⟩ := F.exists_ground
  choose! r hr using fun k A (hA : MeasurableSet A) => mem (F.r k A) (fun σ => ((F.side k).mem hA σ).imp fun _ h => h.2)
    (eq k hA ▸ fun σ => ((F.side' k).mem hA σ).imp fun _ h => h.2)
  have inj := j.isometry_sub.injective
  have tri (k) {A B C} (h : Triangle D A B C) : G'.tensor.left (r k A) ⊓ G'.tensor.right (r k B) ≤ e.sub (D C) :=
    j.sub_le_sub.1 (by simpa only [map_inf, G'.left_eq, G'.right_eq, ren, old, hr k _ h.hA, hr k _ h.hB] using F.triangle k h)
  exact ⟨G', e, ⟨{
    r k := ⟨r k, fun hA => by rw [← j.val_sub, hr k _ hA, (F.r k).measure_eq hA], inj (by simp [hr]),
      fun hA hB => inj (by simp only [map_inf, hr, hA, hB, hA.inter hB, Grading.map_inter])⟩
    degGE k _ hA := j.degGE_sub_iff.1 (by simpa only [hr k _ hA, neg_zero] using (F.side k).degGE hA)
    commute k l B hB A hA := j.sub_le_sub.1 (by simpa only [map_sup, map_inf, hr, hA, hB, hA.compl] using F.commute k l hB hA)
    upper k a b := tri k (triangle_upper hD a b)
    lower k a b := tri k (triangle_lower hD a b)
    net ε pos := (dense ε pos).imp fun N h => inj (by simpa [top, Function.comp_def, hr] using F.net _ h) }⟩⟩

end FontaineMazurTheory.Naming
