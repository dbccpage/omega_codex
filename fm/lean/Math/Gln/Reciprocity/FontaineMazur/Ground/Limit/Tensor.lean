import Gln.Reciprocity.FontaineMazur.Ground.Limit.ProductRepresentatives
import Gln.Reciprocity.FontaineMazur.Ground.Product.LatticesInProducts

open Filter Topology MetricLattice

namespace FontaineMazurTheory.Scales

open Bundle BundleLimit

variable {ι : Type} (c : Scales ι) {Λ : ι → DepthSpace} {Λ' : DepthSpace} {D : c.DepthLimit Λ Λ'}
  {E F P : ∀ i, Bundle (Λ i)} {E' F' P' : Bundle Λ'}

variable {c} in
theorem BundleLimit.exists_subHom (A : c.BundleLimit D E E') (B : c.BundleLimit D F F')
    (φ : ∀ i, BoundedLatticeHom (E i).Sub (F i).Sub) {r : ι → ℝ} {r' : ℝ} (hr : Tendsto r c.filter (𝓝 r'))
    (lip : ∀ i S T, dist (φ i S) (φ i T) ≤ r i * dist S T)
    (best : ∀ S S', A.Best S S' → B.HasLim fun i => φ i (S i)) :
    ∃ φ' : BoundedLatticeHom E'.Sub F'.Sub, ∀ {S S'}, A.SubLim S S' → B.SubLim (fun i => φ i (S i)) (φ' S') := by
  have key (S') : ∃ X', ∀ {S}, A.SubLim S S' → B.SubLim (fun i => φ i (S i)) X' := by
    obtain ⟨S, l⟩ := A.exists_family S'
    obtain ⟨X', k⟩ : B.HasLim fun i => φ i (S i) := .of_approx fun ε pos => by
      obtain ⟨T', fin, near⟩ := E'.dense_finDeg.exists_mem_open (U := {T' | r' * dist S' T' < ε})
        (isOpen_lt (by fun_prop) continuous_const) ⟨S', by simpa⟩
      obtain ⟨T, b, -⟩ := A.exists_best_family fin
      exact ⟨_, best T T' b,
        ((hr.mul (l.tendsto_dist b.subLim)).eventually_le_const near).mono fun i => (lip ..).trans⟩
    exact ⟨X', fun m => k.of_near <| squeeze_zero (fun _ => dist_nonneg) (fun i => lip ..)
      (by simpa using hr.mul (l.tendsto_dist m))⟩
  choose φ' h using key
  choose _ l using A.exists_family
  exact ⟨{ toFun := φ'
           map_sup' S T := (h _ ((l S).sup (l T))).eq ((h _ (l S)).sup (h _ (l T))) (by simp)
           map_inf' S T := (h _ ((l S).inf (l T))).eq ((h _ (l S)).inf (h _ (l T))) (by simp)
           map_top' := (h _ .top).eq .top (by simp)
           map_bot' := (h _ .bot).eq .bot (by simp) }, h _⟩

variable {c} in
theorem BundleLimit.exists_bounded_family (A : c.BundleLimit D E E') (Y' : E'.Lat) :
    ∃ Y δ δ', A.LatLim Y Y' ∧ D.Lim δ δ' ∧ ∀ i, (Y i).BoundedBy (δ i) := by
  obtain ⟨δ', h⟩ := Y'.exists_boundedBy
  obtain ⟨δ, l, nonneg⟩ := D.exists_family_nonneg h.nonneg
  obtain ⟨Y, m, b⟩ := A.exists_latLim_boundedBy h l nonneg
  exact ⟨Y, δ, δ', m, l, b⟩

theorem exists_embeddingLimit [c.IsTame E] (A : c.BundleLimit D E E') (B : c.BundleLimit D F F')
    (e : ∀ i, Embedding (E i) (F i)) : ∃ e', c.EmbeddingLimit A B e e' := by
  obtain ⟨sub, hs⟩ := A.exists_subHom B (fun i => (e i).sub) (tendsto_const_nhds (x := 1))
    (fun i S T => by simp [dist_eq_relVal_add_relVal]) fun _ _ b => .of_tameSub (b.tameSub.embedding e)
  have key (Y') : ∃ X', ∀ {Y}, A.LatLim Y Y' → B.LatLim (fun i => (e i).lat (Y i)) X' := by
    obtain ⟨Y, δ, δ', l, d, b⟩ := A.exists_bounded_family Y'
    obtain ⟨X', k⟩ := B.lat_exists_lim (Y := fun i => (e i).lat (Y i)) d <| .of_forall fun i =>
      ⟨(b i).nonneg, by simpa only [Embedding.lat_vadd, Embedding.lat_o] using OrderHomClass.mono (e i).lat (b i).ge,
        by simpa only [Embedding.lat_vadd, Embedding.lat_o] using OrderHomClass.mono (e i).lat (b i).le⟩
    exact ⟨X', fun m => k.of_near (by simpa [Embedding.dist_lat] using l.tendsto_dist m)⟩
  choose lat hl using key
  choose _ s using A.exists_family
  choose _ l using A.lat_exists_family
  choose _ d using D.exists_family
  have deg {S' : E'.Sub} (fin : S'.FinDeg) : (sub S').FinDeg ∧ (sub S').deg = S'.deg := by
    obtain ⟨S, b, fin⟩ := A.exists_best_family fin
    have k := b.embedding (hs b.subLim)
    exact ⟨k.finDeg, tendsto_nhds_unique k.tendsto_deg (b.tendsto_deg.congr fun i => by rw [(e i).deg_sub (fin i)])⟩
  refine ⟨{
    sub
    lat := { toFun := lat
             map_sup' Y Z := (hl _ ((l Y).sup (l Z))).eq ((hl _ (l Y)).sup (hl _ (l Z))) (by simp)
             map_inf' Y Z := (hl _ ((l Y).inf (l Z))).eq ((hl _ (l Y)).inf (hl _ (l Z))) (by simp) }
    val_sub S := (hs (s S)).val_eq_of_tendsto (by simpa using (s S).tendsto_val)
    val_lat Y := tendsto_nhds_unique (hl _ (l Y)).tendsto_val (by simpa using (l Y).tendsto_val)
    lat_o := (hl _ .o).eq .o (by simp)
    lat_vadd δ Y := (hl _ ((l Y).vadd (d δ))).eq ((hl _ (l Y)).vadd (d δ)) (by simp)
    lat_cut S Y Z := (hl _ ((s S).cut (l Y) (l Z))).eq ((hs (s S)).cut (hl _ (l Y)) (hl _ (l Z)))
      (.of_forall fun i => (e i).lat_cut ..)
    finDeg_sub h := (deg h).1
    deg_sub h := (deg h).2
    lat_slopesLE {Y T' S' a} h := ?_ }, hs, hl _⟩
  obtain ⟨T, S, bT, bS, fin⟩ := A.exists_best_pair h.finDeg_left h.finDeg_right h.le
  have zero := (l Y).degLim.tendsto_slopeExcess bT bS (.of_forall fun i => (fin i).1) a
  rw [h.slopeExcess_eq] at zero
  refine ((hl _ (l Y)).degLim.slopeExcess_le (bS.embedding (hs bS.subLim)) (hs bT.subLim) tendsto_const_nhds
    zero (.of_forall fun i => ?_)).elim slopesLE_of_slopeExcess_nonpos
  obtain ⟨le, t, s⟩ := fin i
  rw [div_mul_cancel₀ _ (c.factor_ne i)]
  exact ⟨⟨OrderHomClass.mono _ le, by fin_deg, by fin_deg⟩, ((e i).slopeExcess_sub _ ⟨le, t, s⟩ _).le⟩

private theorem exists_left [c.IsTame E] [c.IsTame F] (A : c.BundleLimit D E E') (B : c.BundleLimit D F F')
    (C : c.BundleLimit D P P') (t : ∀ i, Tensor (E i) (F i) (P i)) :
    ∃ φ : BoundedLatticeHom E'.Sub P'.Sub, ∀ {S S'}, A.SubLim S S' → C.SubLim (fun i => (t i).left (S i)) (φ S') :=
  A.exists_subHom C (fun i => (t i).left) B.tendsto_dim (fun i S T => (IsDimensionScalingReading.dist_map (t i).left S T).le)
    fun _ _ b => .of_tameSub (b.tameSub.left t)

theorem exists_tensorLimit [c.IsTame E] [c.IsTame F] (A : c.BundleLimit D E E') (B : c.BundleLimit D F F')
    (C : c.BundleLimit D P P') (t : ∀ i, Tensor (E i) (F i) (P i)) : ∃ t', c.TensorLimit A B C t t' := by
  obtain ⟨left, hl⟩ := exists_left c A B C t
  obtain ⟨right, hr⟩ := exists_left c B A C fun i => (t i).swap
  simp only [Tensor.swap_left] at hr
  have key (Y' Z') : ∃ X', ∀ {Y Z}, A.LatLim Y Y' → B.LatLim Z Z' → C.LatLim (fun i => (t i).lat (Y i) (Z i)) X' := by
    obtain ⟨Y, _, _, y, d, b⟩ := A.exists_bounded_family Y'
    obtain ⟨Z, _, _, z, d', b'⟩ := B.exists_bounded_family Z'
    obtain ⟨X', k⟩ := C.lat_exists_lim (d.add d') (.of_forall fun i => (t i).boundedBy_lat (b i) (b' i))
    refine ⟨X', fun y' z' => k.of_near <| squeeze_zero (fun i => div_nonneg dist_nonneg (c.factor_pos i).le)
      (fun i => div_le_div_of_nonneg_right ((t i).dist_lat_le ..) (c.factor_pos i).le) ?_⟩
    simpa [add_div, mul_div_assoc] using
      (B.tendsto_dim.mul (y.tendsto_dist y')).add (A.tendsto_dim.mul (z.tendsto_dist z'))
  choose lat key using key
  have h {Y Y' Z Z'} := @key Y' Z' Y Z
  choose _ s using A.exists_family
  choose _ u using B.exists_family
  choose Yi y using A.lat_exists_family
  choose Zi z using B.lat_exists_family
  choose _ d using D.exists_family
  have p (Y Z) := h (y Y) (z Z)
  refine ⟨{
    left, right, lat
    val_inf S T := ((hl (s S)).inf (hr (u T))).val_eq_of_tendsto
      (by simpa using (s S).tendsto_val.mul (u T).tendsto_val)
    lat_o := (h .o .o).eq .o (by simp)
    inf_lat Y Y' Z := (h ((y Y).inf (y Y')) (z Z)).eq ((p Y Z).inf (p Y' Z)) (.of_forall fun i => (t i).inf_lat ..)
    lat_inf Y Z Z' := (h (y Y) ((z Z).inf (z Z'))).eq ((p Y Z).inf (p Y Z')) (.of_forall fun i => (t i).lat_inf ..)
    vadd_lat δ Y Z := (h ((y Y).vadd (d δ)) (z Z)).eq ((p Y Z).vadd (d δ)) (by simp)
    lat_vadd δ Y Z := (h (y Y) ((z Z).vadd (d δ))).eq ((p Y Z).vadd (d δ)) (by simp)
    val_lat Y Z := tendsto_nhds_unique (p Y Z).tendsto_val <| by
      simpa [add_div, mul_div_assoc] using
        (B.tendsto_dim.mul (y Y).tendsto_val).add (A.tendsto_dim.mul (z Z).tendsto_val)
    cut_left S Y Y' Z := ((hl (s S)).cut (p Y Z) (p Y' Z)).eq (h ((s S).cut (y Y) (y Y')) (z Z))
      (.of_forall fun i => (t i).cut_left ..)
    cut_right T Y Z Z' := ((hr (u T)).cut (p Y Z) (p Y Z')).eq (h (y Y) ((u T).cut (z Z) (z Z')))
      (.of_forall fun i => (t i).cut_right ..)
    finDeg_left fin := (A.exists_best_family fin).elim fun _ b => (b.1.left (hl b.1.subLim)).finDeg
    finDeg_right fin := (B.exists_best_family fin).elim fun _ b => (b.1.right (hr b.1.subLim)).finDeg
    lat_deg_inf Y Z S' T' hS hT := ?_
    lat_deg_sup Y Z S' T' hS hT := ?_
    lat_slopesLE {Y Z S₀' S' T₀' T' a b} hS hT := ?_ }, hl, hr, h⟩
  · obtain ⟨S, bS, fS⟩ := A.exists_best_family hS
    obtain ⟨T, bT, fT⟩ := B.exists_best_family hT
    refine tendsto_nhds_unique
      ((bS.left_inf_right bT ((hl bS.subLim).inf (hr bT.subLim))).tendsto_lat_deg (p Y Z)) <|
      ((bT.subLim.tendsto_val.mul (bS.tendsto_lat_deg (y Y))).add
        (bS.subLim.tendsto_val.mul (bT.tendsto_lat_deg (z Z)))).congr fun i => ?_
    rw [(t i).lat_deg_inf _ _ (fS i) (fT i)]; ring
  · obtain ⟨S, bS, fS⟩ := A.exists_best_family hS
    obtain ⟨T, bT, fT⟩ := B.exists_best_family hT
    have l := hl bS.subLim
    have r := hr bT.subLim
    have k {X X'} (b : C.Best X X') := b.tendsto_lat_deg (p Y Z)
    refine tendsto_nhds_unique ((k (bS.left_sup_right bT (l.sup r))).add (k (bS.left_inf_right bT (l.inf r))))
      (((k (bS.left l)).add (k (bT.right r))).congr fun i => ?_)
    rw [← add_div, ← add_div, (t i).lat_deg_sup _ _ (fS i) (fT i)]
  · obtain ⟨S₀, S, bS₀, bS, fS⟩ := A.exists_best_pair hS.finDeg_left hS.finDeg_right hS.le
    obtain ⟨T₀, T, bT₀, bT, fT⟩ := B.exists_best_pair hT.finDeg_left hT.finDeg_right hT.le
    have zero := ((bT.subLim.tendsto_val.sub bT₀.subLim.tendsto_val).mul
        ((y Y).degLim.tendsto_slopeExcess bS₀ bS (.of_forall fun i => (fS i).1) a)).add
      ((bS.subLim.tendsto_val.sub bS₀.subLim.tendsto_val).mul
        ((z Z).degLim.tendsto_slopeExcess bT₀ bT (.of_forall fun i => (fT i).1) b))
    simp only [hS.slopeExcess_eq, hT.slopeExcess_eq, mul_zero, add_zero] at zero
    refine ((p Y Z).degLim.slopeExcess_le (bS.left_inf_right bT ((hl bS.subLim).inf (hr bT.subLim)))
      (((hl bS₀.subLim).inf (hr bT.subLim)).sup ((hl bS.subLim).inf (hr bT₀.subLim))) tendsto_const_nhds
      zero (.of_forall fun i => ?_)).elim slopesLE_of_slopeExcess_nonpos
    obtain ⟨s₁, s₂, s₃⟩ := fS i
    obtain ⟨t₁, t₂, t₃⟩ := fT i
    refine ⟨⟨sup_le (inf_le_inf_right _ (OrderHomClass.mono _ s₁)) (inf_le_inf_left _ (OrderHomClass.mono _ t₁)),
      by fin_deg, by fin_deg⟩, ?_⟩
    rw [add_mul a b]
    refine ((t i).slopeExcess_le (Yi Y i).deg (Zi Z i).deg ⟨s₁, s₂, s₃⟩ ⟨t₁, t₂, t₃⟩ _ _).trans_eq ?_
    field_simp [c.factor_ne i]

end FontaineMazurTheory.Scales
