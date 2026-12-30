import Gln.GaussianModel.SteinbergForms.Cycles.NearlyFlatTerms.BundleApproximation
import Gln.GaussianModel.SteinbergForms.Cycles.NearlyFlatTerms.Compression
import Gln.GaussianModel.SteinbergForms.Cycles.NearlyFlatTerms.ProductPolynomial
import Gln.GaussianModel.SteinbergForms.Cycles.NearlyFlatTerms.DiagonalApproximation

noncomputable section
namespace SteinbergForms.Cycle
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter SteinbergForms.Cycle.Joint
variable {G : DimGroup}

theorem Joint.sites_ne_empty {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type} [MulAction G P] {S : Variety Ω G P} {T} (m : T ∈ S.frames) : T.sites ≠ ∅ := fun e => by
  obtain ⟨ψ, f, p, l⟩ := ((S.thin_fits m).and ((Cell.thin_ne_zero.mono fun _ => Cell.area_pos.2).and (Cell.tendsto_area_thin.eventually_lt_const (G.vol_pos T.width_pos)))).exists
  obtain ⟨x⟩ := S.nonempty
  have h := (On.indep (T.on_K x ψ) (T.on_K x ψ) (by simp [e])).rk_inf
  rw [inf_idem, S.rk_K f] at h
  linarith [(left_eq_mul₀ (mul_pos T.unit_pos (sub_pos.2 l)).ne').1 h, mul_pos T.unit_pos p, T.rk_space, rk_le_one T.space]

theorem Joint.rk_spaces_le {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type} [MulAction G P] {S : Variety Ω G P} {F : S.Ground} {v U} {l : List (Stop Ω G P Unit)}
    (p : IsPath F v U l) : rk (spaces l) ≤ G.vol (fun _ => v) ^ l.length * units l := by
  induction l generalizing U with
  | nil => simp
  | cons T l i =>
    have h : rk (spaces [T]) ≤ T.unit * G.vol fun _ => v := by
      simpa [T.rk_space, T.unit_pos] using G.vol_mono (T.frame ()).width_pos.le fun a => (p.1.width () a).2
    exact (p.rk_spaces (p := [T])).trans_le ((mul_le_mul h (i p.2.2) (rk_nonneg _) ((rk_nonneg _).trans h)).trans_eq (by rw [units_cons, List.length_cons]; ring))

set_option maxHeartbeats 800000 in
variable (G) in
theorem Joint.exists_approx (β : ℝ) : ∃ (l : List ℝ) (k : ℕ) (w u C : ℝ), k ≤ l.length ∧ 1 ≤ w ∧ 1 ≤ u ∧ 0 < C ∧ (∀ x ∈ l, 1 ≤ x ∧ x ≤ w) ∧
    ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth] {F : S.Ground} (X : F.Power (hyperfilter ℕ))
      (X' : X.ground.Power (hyperfilter ℕ)) {Y : Term Ω G P Unit Unit} {U v p η}, S.bound = β → U.Countable → Y.Valid F U → Y.IsSlim F 1 → IsPath F v U p →
      HasShape p l → Turns S p → 0 < η → C * η * rk Y.space ≤ 1 →
      (∀ q, IsPath F w U q → q.length ≤ l.length → Almost (Y.along q).top (Y.rel :: edges Y.toStop q) (η * units (Y.toStop :: q))) → ∀ b ≤ k,
        ∃ Z B c V, Raises (X'.ext.comp X.ext) (Y.part p k b) Z ∧ Z.Valid X'.ground (U ∪ sitesOf p) ∧ B.IsBundle X'.ground u ∧ V.Countable ∧
          Approx Z B X'.ground V c (C * η * rk (spaces (Y.toStop :: p))) := by
  obtain ⟨k, L, near⟩ := exists_near G Unit β; obtain ⟨w, W, wide, near⟩ := near 1 (2 * k + 3); obtain ⟨C, pos, size, near⟩ := near (max 1 w) (le_max_left ..)
  obtain ⟨w', lw, big⟩ := ((eventually_ge_atTop (max 1 w)).and (W.eventually_all.2 fun u _ => eventually_all.2 fun a => eventually_ge_atTop (u () a))).exists
  have one := le_of_max_le_left lw
  refine ⟨.replicate (2 * k + 2) 1 ++ max 1 w :: .replicate (L + 1) 1, k, w', max 1 (reach G Unit (max (max size (pathSize G Unit (max 1 w) (2 * k + L + 5))) β)),
    2 * C * 2 ^ (2 * k), by simp; omega, one, le_max_left .., by positivity, by simp [or_imp, forall_and, one, lw], ?_⟩
  rintro Ω _ _ _ P _ S _ F X X' Y U v p η rfl u y s path shape turns pη small flat b lb
  obtain ⟨p, l, rfl, hp, hl⟩ : ∃ q l, q ++ l = p ∧ HasShape q _ ∧ HasShape l _ :=
    ⟨_, _, List.take_append_drop .., List.forall₂_take_append _ _ _ shape, List.forall₂_drop_append _ _ _ shape⟩
  have thin {l : List (Stop Ω G P Unit)} {ws w} (h : HasShape l ws) (b : ∀ x ∈ ws, x ≤ w) (T) (m : T ∈ l) (i a) : (T.frame i).width a ≤ w :=
    have ⟨x, k, e⟩ := forall_of_forall₂ h T m; (e i a).trans_le (b x k)
  have pp := isPath_of_widths (w := 1) (isPath_append.1 path).1 (thin hp (by simp))
  have pl := isPath_of_widths (w := max 1 w) (isPath_append.1 path).2 (thin hl (by simp [le_total]))
  have lp : p.length = 2 * k + 2 := by simpa using hp.length_eq
  have ll : l.length = L + 2 := by simpa using hl.length_eq
  obtain ⟨Y₁, p₁, l₁, a₁, b₁, c₁, y₁, s₁, pp₁, pl₁, e₁, f₁, r₁⟩ := exists_raises X y s pp pl (le_max_left ..)
  obtain ⟨Y₂, p₂, l₂, a₂, b₂, c₂, y₂, s₂, pp₂, pl₂, e₂, f₂, r₂⟩ := exists_raises X' y₁ s₁ pp₁ pl₁ (le_max_left ..)
  have q₂ := isPath_append.2 ⟨pp₂.mono (le_max_left 1 w), pl₂⟩; replace s₂ := s₂.mono (le_max_left 1 w)
  have z : (Y₂.part (p₂ ++ l₂) k b).Valid X'.ground (U ∪ sitesOf (p ++ l)) := by
    rw [sitesOf_append, ← e₁, ← f₁, ← e₂, ← f₂, ← sitesOf_append]; unfold Term.part; split; exacts [y₂.piece s₂ q₂, y₂.syzygy s₂ q₂]
  rw [← X.ext.bound_eq, ← X'.ext.bound_eq]
  obtain lb | rfl := lb.lt_or_eq
  · obtain ⟨B, V, i, c, -, r⟩ := Term.IsGood.exists_bundle (by
      rw [Term.part, ite_eq_left lb]; exact ((y₂.piece_onPath s₂ q₂).isGood (k := 2 * k + L + 5) (V := ∅) ⟨s₂, by simp, q₂.anti (by simpa using y₂.sites)⟩
        (by simp [← b₂.length 0, ← b₁.length 0, ← c₂.length 0, ← c₁.length 0]; omega)).mono (le_max_right size _)) z (u.union (countable_sitesOf _))
        Set.countable_empty (by simp)
    exact ⟨_, B, 1, V, (r₁ k b).comp (r₂ k b), z, i.mono (.refl _) (le_max_right ..), c, approx_of_represents r (mul_nonneg (by positivity) (rk_nonneg _))⟩
  obtain ⟨K, _, _, _, 𝒜, tied⟩ := Small.exists_serves (ι := Unit) X Nat.hyperfilter_le_atTop
  have whole : IsPath F (max 1 w) ∅ ((Y.toStop :: p) ++ l) := ⟨s.mono (by simp), by simp, (isPath_append.2 ⟨pp.mono (by simp), pl⟩).anti (by simpa using y.sites)⟩
  have un := (isPath_append.1 whole).1.units_le; have pρ := (units_pos _).trans_le un
  have head := (c₁.head (v := w) 0).1 (by obtain _ | ⟨h, _⟩ := hl; simp [h])
  have tail := (c₁.tail.narrow (v := 1) 0).1 (by obtain _ | ⟨_, h⟩ := hl; exact thin h (by simp))
  replace turns := (c₁.turns X.isLim 0).1 (List.forall_mem_append.1 turns).2
  rw [show l.length = _ from c₁.length 0] at ll
  obtain _ | ⟨M, _ | ⟨T, l₁⟩⟩ := l₁; simp at ll; simp at ll
  obtain ⟨Z, V, cV, valid, good, -, lim, same, d₁, d₂⟩ := near 𝒜 X' (p := Y₁.toStop :: p₁) (η := 2 ^ (2 * b) * η * rk (spaces (Y.toStop :: p))) tied
    Nat.hyperfilter_le_atTop (u.union (countable_sitesOf _)) (y₁.koszul s₁ pp₁) ⟨s₁, by simp, pp₁.anti (by simpa using y₁.sites)⟩ (by simp [← b₁.length 0, lp])
    (Set.union_subset_union_left _ y₁.sites) (fun a => by simpa using y₁.piece_onPath s₁ pp₁) pl₁ (by simpa using ll) (head M rfl) tail turns (by positivity)
    (by grw [spaces_cons, inf_le_left]; linarith) fun x m => by
      obtain ⟨N, n⟩ := F.exists_isFresh (u.union (countable_sitesOf p)) (w := x) fun i a => one_pos.trans_le (le_of_max_le_left (wide x m i a))
      obtain ⟨N', t, n'⟩ := X.exists_isFresh n; rw [← e₁] at n'
      refine ⟨N', n'.off, fun i => ⟨n'.mem i, n'.width i⟩, fun a i => ?_⟩
      have j := y₁.along s₁ pp₁
      rw [← tendsto_const_nhds_iff.1 ((a₁.koszul X.isLim b₁ s₁ (pp₁.anti y₁.sites)).gap X.isLim t (n'.joins (fun i a => le_of_max_le_left (wide x m i a)) j.2 j.1.sites _) _)]
      have := flat (p ++ [⟨N, 0⟩]) (isPath_append.2 ⟨pp.mono one, ⟨n.mem, fun i a => n.width i ▸ ⟨le_of_max_le_left (wide x m i a), big x m a⟩, by simp, by simp⟩, n.off,
        trivial⟩) (by simp [lp])
      rw [Term.along_append, Term.along_cons, Term.along_nil, Term.hang_top, pow_unit, edges_append, ← Term.along_toStop, ← List.cons_append (as := p), units_append] at this
      refine (gap_le y s pp n.off this (by omega)).trans ((div_le_iff₀ N.unit_pos).2 ?_)
      have := N.unit_pos; have := units_pos (Y.toStop :: p)
      rw [units_cons (l := []), units_nil, mul_one, ← mul_assoc, ← mul_assoc]; gcongr; simp
  generalize M :: T :: l₁ = l₁ at *
  have eq : ((Y₁.koszul p₁).along l₁).coker b = Y₁.part (p₁ ++ l₁) b b := by
    rw [show p.length = _ from b₁.length 0] at lp
    rw [(y₁.koszul s₁ pp₁).coker_along ((y₁.along s₁ pp₁).2.mono (by simp)) pl₁, y₁.koszul_coker s₁ pp₁ (by omega), Term.part, ite_eq_right (lt_irrefl b)]
    exact (Term.after_append (by omega)).symm
  obtain ⟨B, A, i, c, -, r⟩ := (good.mono (le_max_left _ (pathSize G Unit (max 1 w) (2 * b + L + 5)))).exists_bundle valid cV Set.countable_empty (by simp)
  have q := r₂ b b; rw [← eq] at q
  refine ⟨_, B, 2, _, (r₁ b b).comp (r₂ b b), z, i.mono (.refl _) (le_max_right ..), (u.union (countable_sitesOf _)).union c, approx_of_near r z
    (Stop.ext (funext fun _ => (frame_eq X' lim.tuple same).trans q.frame.symm) ((lim.cell 0).symm.trans q.cell.symm)) ?_⟩
  have e (A : (FieldUltrapower (hyperfilter ℕ) Ω).Sub Unit) : (X'.ext.emb A).prod (⊥ : Lin.Sub _ Unit) = udiag _ _ (A.prod ⊥) := by simp [X'.emb_eq]
  rw [q.top, q.rel, e, e, ← List.cons_append, whole.rk_spaces]
  have : Lim (fun _ => spaces l) (spaces l₁) := c₁.rec (motive := fun l l' _ => Lim (fun i => spaces (l i)) (spaces l')) .top fun t _ h => t.tuple.space.inf h
  exact (add_le_add d₁ d₂).trans_eq (by rw [show rk (spaces l₁) = rk (spaces l) by simp [← this.eq]]; ring)

set_option maxHeartbeats 800000 in
variable (G) in
theorem exists_rounding' (β : ℝ) : ∃ (l : List ℝ) (w : ℝ), l ≠ [] ∧ (∀ x ∈ l, 1 ≤ x ∧ x ≤ w) ∧ ∀ v ≥ w,
    ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] (S : Variety Ω G P) [S.Smooth], S.bound = β → ∃ C, ∀ {α : Type} [Finite α] {F : S.Ground}
      {Y : α → Term Ω G P Unit Unit} {p : α → List (Stop Ω G P Unit)} {U : α → Set Site} {s : α → ℝ} {η : ℝ} {R : Set Site}, R.Countable → 0 < η → C * η ≤ 1 →
      (∀ a, 0 < s a ∧ s a ≤ 1 ∧ (U a).Countable ∧ (Y a).NearlyFlat F (U a) v (l.length + 1) (s a) η ∧ IsPath F v (U a) (p a) ∧ HasShape (p a) l ∧
        Turns S (p a)) →
      ∃ (𝒰 : _) (X : F.Power 𝒰) (u : ℝ) (n : ℕ) (c : α → Fin n → ℝ) (B : α → Fin n → Sheaf _ G _ Unit), (∀ a i, (B a i).IsBundle X.ground u) ∧
        ∀ a b (N : Tuple Ω G P Unit) g, N.sites ⊆ R → Disjoint (U a ∪ sitesOf (p a)) (U b ∪ sitesOf (p b)) →
          Disjoint (U a ∪ sitesOf (p a) ∪ (U b ∪ sitesOf (p b))) N.sites → (∀ i, N.frame i ∈ F.frames ∧ ∀ j, (N.frame i).width j ∈ Set.Icc w v) →
          letI E := spaces ((Y a).toStop :: p a) ⊓ N.space ⊓ spaces ((Y b).toStop :: p b)
          letI δ := η * (s a * units (p a)) * (s b * units (p b))
          Modular E (links (Y a).toStop (p a) N 1 ++ links (Y b).toStop (p b) N g) (δ * N.unit)
            (fun ξ => exc ((Y a).top ⊓ E ⊓ (Y b).top) ((Y a).rel ⊔ ξ ⊔ (Y b).rel)) →
          |∑ i, ∑ j, c a i * c b j * (((B a i).box (B b j)).poly X.variety (Sum.elim id id) (Sum.elim 1 fun _ => g)).eval (fun k => (N.frame k.1).width k.2) -
            ((Y a).along (p a)).pairing ((Y b).along (p b)) N id 1 id fun _ => g| ≤ C * δ := by
  obtain ⟨l, k, w, u, C, len, one, ou, pC, bound, approx⟩ := exists_approx G β; obtain ⟨w', poly⟩ := Sheaf.exists_reach G (Unit ⊕ Unit) Unit (u * u)
  refine ⟨1 :: l, max w w', by simp, List.forall_mem_cons.2 ⟨by simp [one], fun x m => (bound x m).imp_right le_max_of_le_left⟩, fun v hv Ω _ _ _ P _ S _ hβ => ?_⟩
  have lv := le_of_max_le_left hv
  have pV : 0 < G.vol fun _ => v := G.vol_pos fun _ => by linarith
  refine ⟨max C ((k + 2) * (2 ^ k * 2 ^ k) + (k + 1) ^ 2 * 3 * C * (G.vol (fun _ => v) ^ (l.length + 1)) ^ 2 * G.vol fun _ => v), ?_⟩
  intro α _ F Y p U s η R r pη small h
  replace small : C * η ≤ 1 := le_trans (by gcongr; apply le_max_left) small
  choose ps ls cU flat path hs turns using h
  choose T q wT shape e using fun a => List.forall₂_cons_right_iff.1 (hs a)
  obtain rfl := funext e
  obtain ⟨X⟩ : Nonempty (F.Power (hyperfilter ℕ)) := inferInstance
  obtain ⟨X'⟩ : Nonempty (X.ground.Power (hyperfilter ℕ)) := inferInstance
  obtain ⟨A, hA, apart⟩ := Small.exists_disjoint (p := fun a A => ∃ f, Squeezes f (Y a) F (U a ∪ A)) (fun a R r =>
    have ⟨f, A, l, c, h⟩ := exists_squeezes (flat a).valid (Split.not_countable_compl r); ⟨A, c, Set.subset_compl_iff_disjoint_right.1 l, f, h⟩)
    (r.union (Set.countable_iUnion fun a => (cU a).union (countable_sitesOf (T a :: q a))))
  choose cA off f sq using hA
  replace off (a) := (Set.disjoint_union_right.1 (off a)).imp_right Set.disjoint_iUnion_right.1
  have path' (a) : IsPath F v (U a ∪ A a) (T a :: q a) := (path a).off ((path a).disjoint.union_left (((off a).2 a).mono_right Set.subset_union_right))
  have y (a) := (sq a).squeeze_valid (flat a).slim (path a).1 (path' a).2.1
  have cnt (a) := ((cU a).union (cA a)).union (T a).countable
  choose Z B c V raises z bundle cV near using fun a (b : Fin (k + 1)) => approx X X' (η := η * s a) hβ (cnt a) (y a)
    { (path a).1 with width i j := ⟨(wT a i j).ge, (wT a i j).le⟩ } (path' a).2.2 (shape a) (List.forall_mem_cons.1 (turns a)).2 (mul_pos pη (ps a))
    (by have := ps a; grw [rk_le_one, ls a]; simpa) (fun r p i =>
      have p : IsPath F v (U a ∪ A a) (T a :: r) := ⟨(path a).1, (path' a).2.1, p.mono lv⟩
      (sq a).almost (flat a).slim p ((flat a).modular (p.anti Set.subset_union_left) (by simp; omega))) b b.is_le
  obtain ⟨𝒰, W, ⟨φ⟩⟩ := X.exists_flatten X'
  have eb : W.variety.bound = X'.variety.bound := by rw [W.ext.bound_eq, X'.ext.bound_eq, X.ext.bound_eq]
  have en : W.variety.nhd = X'.variety.nhd := by rw [W.ext.nhd_eq, X'.ext.nhd_eq, X.ext.nhd_eq]
  refine ⟨𝒰, W, u, k + 1, fun a i => (-1) ^ i.1 * c a i * (B a i).unit, _, fun a i => isBundle_map φ eb en (bundle a i), fun a b N g sub d n mem mod => ?_⟩
  have ne : a ≠ b := by
    rintro rfl; have h := disjoint_self.1 d; simp only [Set.bot_eq_empty, sitesOf_cons, Set.union_empty_iff, sites_eq] at h
    exact sites_ne_empty (F.subset ((path a).1.mem ())) h.2.1
  have d' : Disjoint (U a ∪ A a ∪ sitesOf (T a :: q a)) (U b ∪ A b ∪ sitesOf (T b :: q b)) := by sites [apart ne, (off a).2 b, (off b).2 a]
  have n' : Disjoint (U a ∪ A a ∪ sitesOf (T a :: q a) ∪ (U b ∪ A b ∪ sitesOf (T b :: q b))) N.sites := by sites [(off a).1, (off b).1]
  have m := F.subset (mem ()).1
  have almost := (sq a).almost₂ (flat a).slim (path' a) (sq b) (flat b).slim (path' b) d' n' m (fun j => one.trans (le_of_max_le_left ((mem ()).2 j).1)) mod
  simp only [sitesOf_cons, ← Set.union_assoc (U _ ∪ A _)] at d' n'
  have part (a i) (j : i ≤ k) := (lists (y a)).part (path a).1 (path' a).2.2 j ((shape a).length_eq ▸ len)
  have ex (a) : Expands _ ((squeeze (f a) (Y a) (T a)).part (q a) k) F _ k ((squeeze (f a) (Y a) (T a)).rel :: edges (T a) (q a)) [] :=
    ⟨by simp [length_edges, (shape a).length_eq]; omega, by rw [List.append_nil]; exact (lists (y a)).along (path a).1 (path' a).2.2, fun _ _ => Term.part_toStop,
      fun i j => (part a i j).1, fun i j => by rw [List.append_nil]; exact (part a i j).2⟩
  have first := (ex a).dot (ex b) d' n' (g := (1, g)) (by simp only [List.append_nil, Term.along_toStop]; exact almost)
  have same : dot ((Y a).along (T a :: q a)) ((Y b).along (T b :: q b)) N (1, g) = dot _ _ N (1, g) :=
    ((sq a).dot_eq (flat a).slim (path' a) (Set.union_assoc .. ▸ ((sq b).valid.along (flat b).slim (path' b)).1) d' n' _).trans <| Term.pairing_comm.trans <|
      ((sq b).dot_eq (flat b).slim (path' b) (ex a).whole.valid d'.symm (Set.union_comm .. ▸ n') (g, 1)).trans Term.pairing_comm
  let σ (a) := s a * (G.vol (fun _ => v) ^ (l.length + 1) * units (T a :: q a))
  have pu (a) := units_pos (T a :: q a)
  have pσ (a) : 0 < σ a := by have := ps a; have := pu a; positivity
  have vol (a) : s a * rk (spaces (T a :: q a)) ≤ σ a := mul_le_mul_of_nonneg_left (by simpa only [List.length_cons, (shape a).length_eq] using rk_spaces_le (path a)) (ps a).le
  have size (a i) : exc (Z a i).top (Z a i).rel ≤ σ a := by
    rw [(raises a i).top, (raises a i).rel, Emb.excess_hom_eq, (part a i i.is_le).1, Term.along_top, squeeze_top, pow_unit, inf_assoc _ (T a).space, ← spaces_cons]
    grw [excess_le_rk₂, inf_le_left, (On.indep (Class.HasMap.image (sq a).on (sq a).valid.on_top) (on_spaces _) (path' a).disjoint).rk_inf, (sq a).rk_eq, (flat a).size, vol a]
    exact rk_nonneg _
  have second (i j : Fin (k + 1)) : |dot ((squeeze (f a) (Y a) (T a)).part (q a) k i) ((squeeze (f b) (Y b) (T b)).part (q b) k j) N (1, g) -
      c a i * c b j * ((B a i).unit * (B b j).unit * (((B a i).box (B b j)).poly X'.variety (Sum.elim id id) (Sum.elim 1 fun _ => g)).eval fun k => (N.frame k.1).width k.2)| ≤
        3 * C * η * σ a * σ b * G.vol fun _ => v := by
    let N' := (N.map X.hom (mem · |>.1)).map X'.hom fun i => X.hom.mem (mem i).1
    have sN : N'.sites = N.sites := (Tuple.map_sites ..).trans (Tuple.map_sites ..)
    have fN : N'.frame () = (X'.ext.comp X.ext).frame (N.frame ()) := rfl
    obtain ⟨n₁, n₂⟩ := Set.disjoint_union_left.1 n'
    obtain ⟨x, V₁, c₁, o₁, h₁⟩ := (near a i).exists_off (z a i) ((cnt a).union (countable_sitesOf _)) (cV a i)
      (((cnt b).union (countable_sitesOf (q b))).union N.countable) (d'.union_right n₁)
    rw [Set.disjoint_union_right] at o₁
    obtain ⟨x', V₂, -, o₂, h₂⟩ := (near b j).exists_off (z b j) ((cnt b).union (countable_sitesOf _)) (cV b j) (c₁.union N.countable) (o₁.1.symm.union_right n₂)
    rw [Set.disjoint_union_right] at o₂
    have o : Disjoint (V₁ ∪ V₂) N'.sites := sN ▸ o₁.2.union_left o₂.2
    have := h₁.both h₂ o₂.1.symm o (1, g)
    rw [(raises a i).dot (raises b j) m fN (n₁.symm.mono_right (part a i i.is_le).2.valid.sites) (n₂.symm.mono_right (part b j j.is_le).2.valid.sites),
      show dot (Sheaf.term _) _ N' (1, g) = _ from (h₁.isOver.represents h₁.liesOn).pairing (g := 1) (h₂.isOver.represents h₂.liesOn) o₂.1.symm o
        (poly (((bundle a i).move x).box ((bundle b j).move x') ou ou) _ _).1 (fun _ => (X'.ext.comp X.ext).mem m)
        fun _ j => by rw [fN, Variety.Ext.width_eq _ m]; exact le_of_max_le_right ((mem ()).2 j).1, poly_box_move] at this
    simp only [fN, Variety.Ext.width_eq _ m] at this
    refine this.trans (mul_le_mul ?_ ?_ (div_nonneg (rk_nonneg _) N'.unit_pos.le) (by have := pσ a; have := pσ b; positivity))
    · have δ (a) : C * (η * s a) * rk (spaces ((squeeze (f a) (Y a) (T a)).toStop :: q a)) ≤ C * η * σ a := by rw [← mul_assoc, mul_assoc]; gcongr; exact vol a
      have := pσ a; have := pσ b
      refine (add_le_add (mul_le_mul (δ a) (size b j) (exc_nonneg ..) (by positivity)) (mul_le_mul (δ b) (add_le_add (size a i)
        ((δ a).trans (mul_le_of_le_one_left (pσ a).le small))) (add_nonneg (exc_nonneg ..) h₁.size.2) (by positivity))).trans_eq (by ring)
    · rw [N'.rk_space, mul_div_cancel_left₀ _ N'.unit_pos.ne', Fintype.prod_unique, fN, Variety.Ext.width_eq _ m]
      exact G.vol_mono (N.frame ()).width_pos.le fun j => ((mem ()).2 j).2
  rw [abs_sub_comm]; change |dot _ _ N (1, g) - _| ≤ _; rw [same]
  refine (abs_sub_le ..).trans ((add_le_add first (b := _) (d := (k + 1) • (k + 1) • (3 * C * η * σ a * σ b * G.vol fun _ => v)) ?_).trans ?_)
  · simp only [Finset.sum_range, Finset.mul_sum, ← Finset.sum_sub_distrib, poly_box_map φ eb en (bundle a _) (bundle b _) ou]
    have sum {f : Fin (k + 1) → ℝ} {x} (h : ∀ i, |f i| ≤ x) : |∑ i, f i| ≤ (k + 1) • x :=
      (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ x fun i _ => h i).trans (by simp))
    refine sum fun i => sum fun j => le_trans (le_of_eq ?_) (second i j)
    have e (x : ℝ) : |(-1) ^ i.1 * (-1) ^ j.1 * x| = |x| := by simp
    exact Eq.trans (congrArg _ (by ring)) (e _)
  · have := ps a; have := ps b; have := pu a; have := pu b; have := N.unit_pos
    rw [abs_of_pos (by positivity)]; grw [← le_max_right C]; refine le_of_eq ?_
    simp only [σ, nsmul_eq_mul]; push_cast; field_simp

end SteinbergForms.Cycle
