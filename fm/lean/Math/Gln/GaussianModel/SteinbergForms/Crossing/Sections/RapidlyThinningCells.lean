import Gln.GaussianModel.SteinbergForms.Crossing.Sections.ThinPathLimit
noncomputable section
namespace SteinbergForms.Sections
open GaussianFoundations Maass RankTwoForms Filter Topology Filling Cover Lifting
open Filling.Divisor (hodge poles std)
variable {α : Type} {l : Filter α}

def nested (l : Filter α) : Filter (ℕ → α) where
  sets := {s | ∃ f : ∀ r, (Fin r → α) → Set α, (∀ r x, f r x ∈ l) ∧ ∀ x : ℕ → α, (∀ r, x r ∈ f r (x ·)) → x ∈ s}
  univ_sets := ⟨fun _ _ => .univ, by simp⟩
  sets_of_superset := fun ⟨f, m, h⟩ le => ⟨f, m, fun x k => le (h x k)⟩
  inter_sets := fun ⟨_, m, h⟩ ⟨_, m', h'⟩ => ⟨_, fun r x => inter_mem (m r x) (m' r x), fun x k => ⟨h x (k · |>.1), h' x (k · |>.2)⟩⟩

instance [l.NeBot] : (nested l).NeBot := forall_mem_nonempty_iff_neBot.1 fun s ⟨f, m, h⟩ => by
  choose g k using fun r x => nonempty_of_mem (m r x)
  exact ⟨Nat.strongRec fun r x => g r fun t => x t t.2, h _ fun r => by rw [Nat.strongRec_eq]; exact k ..⟩

theorem nested_forall {p : ℕ → α → Prop} (h : ∀ r, ∀ᶠ a in l, p r a) : ∀ᶠ x in nested l, ∀ r, p r (x r) := ⟨_, fun r _ => h r, fun _ => id⟩

theorem eventually_nested [Nonempty α] {p : (ℕ → α) → α → Prop} (r) (h : ∀ x, ∀ᶠ a in l, p x a) (e : ∀ x y, (∀ t < r, x t = y t) → p x = p y) : ∀ᶠ x in nested l, p x (x r) :=
  ⟨_, fun r x => h fun t => if k : t < r then x ⟨t, k⟩ else Classical.ofNonempty, fun x k => (congrFun (e _ x (by simp +contextual)) _).mp (k r)⟩

theorem tendsto_of_nested {f : α → ℝ} {x} (h : ∀ᶠ a in nested l, Tendsto (f <| a ·) atTop (𝓝 x)) : Tendsto f l (𝓝 x) := fun s n => by
  obtain ⟨t, m, h⟩ := h
  by_contra bad
  choose g out k using fun r x => (((not_eventually (f := l) (p := (f · ∈ s))).1 bad).and_eventually (m r x)).exists
  obtain ⟨r, e⟩ := ((h (Nat.strongRec fun r x => g r fun t => x t t.2) fun r => by rw [Nat.strongRec_eq]; exact k ..).eventually_mem n).exists
  beta_reduce at e
  rw [Nat.strongRec_eq] at e
  exact out _ _ e

variable [SteinbergRankThree.Datum] {G : DimGroup} {K : Lin} [Tensor K] [ValuedField K] [HasRationals K] {n q : ℕ} [n.AtLeastTwo] [NeZero q] {Y : Fibre n K} {Z : Y.Pt → Bool} {S : Set Site}
  {𝒢 : Gauge Y Z S} {F : Far 𝒢.parts q} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {D E : Filling.Divisor n} {μ : Mapping G Y} {ψ : Cell G} {rel : ℕ → K.Sub Unit} {w : ℝ}

omit [HasRationals K] [Unbounded (𝒰 : Filter ℕ)] in
theorem Mapping.Row.loses_congr (ρ : μ.Row S) (on : ∀ i, On (ρ.U 0) (rel i)) (count : Sᶜ.Countable) (long : F.IsLong) (eq : Divisor.deg D = Divisor.deg E) {α x} :
    Loses 𝒢 F 𝒰 D (top Y D (ρ.space 0)) (fun i => ρ.pathRelations α (on i) D 0) x → Loses 𝒢 F 𝒰 E (top Y E (ρ.space 0)) (fun i => ρ.pathRelations α (on i) E 0) x := by
  rintro ⟨s, t, reg, lim⟩
  obtain ⟨u, v, inv, ou, ov⟩ := Y.exists_unit (D := D - E) (by simp [eq]) (Y.countable.union (count.union (ρ.countable 0)))
  have p (a) : Y.Acts (E + hodge n a) (D + hodge n a) u := .of_mem inv.left.mem ou.left
  have k (a) : Y.Acts (D + hodge n a) (E + hodge n a) v := .of_mem inv.right.mem ov.left
  have like {V V' : ℕ → _} (s : ∀ i, (𝒢.rep E).Stable (V i)) (t : ∀ i, (𝒢.rep D).Stable (V' i)) (f : ∀ i a, (Y.act _ _ u).image (V i a) ≤ V' i a)
      (g : ∀ i a, (Y.act _ _ v).image (V' i a) ≤ V i a) : Piece.Like (S := fun _ => 𝒢.sides) 𝒰 (fun _ => 1) (fun i => ⟨𝒢.adic E, s i⟩) fun i => ⟨𝒢.adic D, t i⟩ := by
    have same {D E a u v V} (s : (𝒢.rep D).Stable V) (p : Y.Acts (D + hodge n a) E u) (k : Y.Acts E (D + hodge n a) v) (e : v * u =ᶠ[Y.large] 1) :
        rk ((Y.act _ E u).image (V a)) = rk (V a) := (Lin.Map.rk_image_le ..).antisymm <| le_trans (rk_mono fun z m => by
      rw [← Lin.Map.image_comp, ← k.act_mul p, Y.gauss.act_congr (k.mul p) (.one le_rfl) e, ← 𝒢.rep_one]
      exact Lin.Map.mem_image.2 ⟨z, m, s.one m⟩) ((Y.act E _ v).rk_image_le _)
    refine Piece.like_of_hom (fun i => ⟨fun _ => Y.act _ _ u, (𝒢.hom ⟨E, D, u, inv.left.mem, ou.left, fun y => compl_compl S ▸ ou.right.left y⟩).comm.mono fun a z m =>
      Lin.Map.mem_image.2 ⟨z, by simp, 𝒢.rep_one E a ▸ (s i).one m⟩, f i⟩) fun a => (Asymptotics.isLittleO_zero ..).congr_left fun i => ?_
    simp only [Piece.Hom.error]
    linarith [same (s i) (p a) (k a) inv.symm.mul, same (t i) (k a) (p a) inv.mul, rk_mono (f i a), rk_mono (g i a)]
  have const {D E u V V'} {X : K.Sub Unit} (p : Y.Acts D E u) (o : Off (ρ.U 0) u) (x : On (ρ.U 0) X) (h : (Y.act D E u).image V ≤ V') : (Y.act D E u).image (V ⊓ X.pow _) ≤ V' ⊓ X.pow _ :=
    le_inf ((Lin.Map.image_mono _ inf_le_left).trans h) ((Lin.Map.image_mono _ inf_le_right).trans
      (Twigs.image_pow_le (On.indep_compl x (On.mono (p.on o) (Set.union_subset (ρ.apart 0).subset_compl_right le_rfl))).symm))
  have ties {D E u a} (p : Y.Acts (D + hodge n a) (E + hodge n a) u) (o : Off (ρ.U 0) u) (i) : (Y.act _ _ u).image (ρ.pathRelations α (on i) D 0 a) ≤ ρ.pathRelations α (on i) E 0 a :=
    (Lin.Map.image_sup ..).trans_le (sup_le_sup (const p o (ρ.links α (on i)).valid.2 (p.image_le _)) (const p o (ρ.chain.on_top 0)
      ((ρ.reads ..).1.act_sections p fun y => (On.indep_compl (On.mono (Frame.on_K ..) (ρ.sub 0).1) (o y)).symm)))
  have o := On.mono (ρ.chain.on_top 0) (ρ.sub 0).2.2
  have t' (i) : (𝒢.rep E).Stable (ρ.pathRelations α (on i) E 0) := stable_ends 𝒢 (ρ.reads ..).1
    (fun _ => On.mono (Frame.on_K ..) ((ρ.sub 0).1.trans ((ρ.sub 0).2.2.trans Set.sdiff_subset))) (On.mono (ρ.links α (on i)).valid.2 (ρ.sub 0).2.2) o
  have a := like (fun _ => stable_top 𝒢 E o) (fun _ => s) (fun _ a => const (p a) ou.right.right (ρ.chain.on_top 0) ((p a).image_le _))
    fun _ a => const (k a) ov.right.right (ρ.chain.on_top 0) ((k a).image_le _)
  have b := like t' t (fun i a => ties (p a) ou.right.right i) fun i a => ties (k a) ov.right.right i
  have c := a.number (F := fun _ => F) (fun W => by simp [(reg W).1]) fun _ => long
  have d := b.number (F := fun _ => F) (fun W => (Asymptotics.isLittleO_one_iff ℝ).2 (reg W).2) fun _ => long
  refine ⟨stable_top 𝒢 E o, t', fun W => ⟨by simpa [(reg W).1] using a.defect W, by simpa using ((Asymptotics.isLittleO_one_iff ℝ).1 (b.defect W)).add (reg W).2⟩, ?_⟩
  exact (zero_add x ▸ ((Asymptotics.isLittleO_one_iff ℝ).1 (c.sub d)).add lim).congr fun _ => by ring

theorem Mapping.Row.fast_limit (ρ : μ.Row S) (late : Late μ.var.toGround w 𝒰 (ρ.T 0) ψ rel) (on : ∀ i, On (ρ.U 0) (rel i)) (three : 2 < n) (count : Sᶜ.Countable)
    (long : F.IsLong) (L : ℕ) (eq : E = D + poles n (μ.Φ (∑ t ∈ Finset.range (L + 1), (ρ.T (t + 1)).width))) (fits : ρ.Fits E 0 ψ) (wide : ∀ k, n ≤ Divisor.deg D k)
    (big : n ^ 3 • μ.orders w ≤ Divisor.deg E) : ∃ b, ∀ᶠ β in nested (nested G.thin), ∀ g (y : ℕ → ℝ),
      (∀ m, Loses 𝒢 F 𝒰 D (top Y D (ρ.space (L + 1))) (fun i => ρ.pathRelations (cells (ψ.about g) (β m)) (on i) D (L + 1)) (y m)) →
      (∀ m ≥ Scheme.Cut.bound n q, |y m / ρ.area (β m) (L + 1)| ≤ b) ∧ ∀ x, Loses 𝒢 F 𝒰 E (top Y E (ρ.space 0)) (fun i => ρ.pathRelations (fun _ => ψ.about g) (on i) E 0) x →
        Tendsto (fun m => y m / ρ.area (β m) (L + 1)) atTop (𝓝 x) := by
  classical
  obtain ⟨D, rfl, rfl, step, wide⟩ : ∃ X : ℕ → _, X (L + 1) = D ∧ X 0 = E ∧ (∀ r ≤ L, X r = X (r + 1) + poles n (μ.Φ (ρ.T (r + 1)).width)) ∧ ∀ r k, n ≤ Divisor.deg (X r) k :=
    ⟨fun r => D + poles n (μ.Φ (∑ t ∈ Finset.Ico r (L + 1), (ρ.T (t + 1)).width)), by simp, by rw [eq, Finset.range_eq_Ico],
      fun r h => by dsimp only; rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le h), map_add, map_add]; abel,
      fun r k => (wide k).trans (by simpa [-map_sum] using μ.nonneg (Finset.sum_nonneg fun t _ => (ρ.T (t + 1)).width_pos.le) k)⟩
  have ample (r) : (D r).Ample := fun k => (Nat.cast_pos.2 (NeZero.pos n)).trans_le (wide r k)
  let s (m) := Finset.image₂ (· + hodge n ·) (insert (D 0 + std n (μ.orders w + 1)) ((Finset.Iic L).image D)) (Nets.window (Fin 2) m)
  have edge (m : ℕ) (r) (le : r ≤ L) : ∀ᶠ β in nested G.thin, ρ.Edge (D (r + 1)) (D r) (s m) m (compactCovering G m) (1 / (m + 1)) (ρ.area β r) r (cells ψ β r) (β r) := by
    have a : ∀ᶠ β in nested G.thin, ρ.Fits (D r) r (cells ψ β r) := r.casesOn (.of_forall fun _ => fits) fun r => (nested_forall fun _ => (μ.framed.thin_fits (ample (r + 1))).and
      ((μ.V.thin_fits (μ.var.subset (ρ.mem (r + 1)))).and (μ.V.thin_fits (μ.var.subset (ρ.mem (r + 2)))))).mono fun _ h => ⟨(h r).1, (h r).2.1, (h r).2.2⟩
    filter_upwards [a, nested_forall fun _ => Cell.thin_ne_zero, eventually_nested (p := fun β γ => ρ.Fits (D r) r (cells ψ β r) → 0 < ρ.area β r →
      ρ.Edge (D (r + 1)) (D r) (s m) m (compactCovering G m) (1 / (m + 1)) (ρ.area β r) r (cells ψ β r) γ) r
      (fun β => eventually_imp_distrib_left.2 fun f => eventually_imp_distrib_left.2 (ρ.thin_edge count 𝒢.le (ample _) (step r le) f
        (fun a => Finset.mem_image₂_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem D (Finset.mem_Iic.2 le)))) (isCompact_compactCovering G m) Nat.one_div_pos_of_nat))
      fun x y h => by
        have (t) (le : t ≤ r) : ρ.area x t = ρ.area y t := by
          induction t with
          | zero => rfl
          | succ t ih => rw [area, area, ih (by omega), h t le]
        rw [this r le_rfl, show cells ψ x r = cells ψ y r by cases r; exacts [rfl, h _ (by omega)]]] with β a z h
    exact h a (ρ.area_pos z r)
  obtain ⟨b, bound⟩ := ρ.exists_bound (𝒰 := 𝒰) on long D L
  refine ⟨b, (nested_forall fun m => (nested_forall fun _ => Cell.thin_ne_zero).and ((Set.finite_Iic L).eventually_all.2 (edge m))).mp ?_⟩
  obtain ⟨B, basis⟩ := G.thin.exists_antitone_basis
  filter_upwards [nested_forall fun m => nested_forall fun _ => basis.mem m] with β thin h g y k
  exact ⟨fun m le => bound m le (h m).1 (h m).2 (k m), fun x has => ρ.tendsto_thin late on three long big (fun r _ => wide r) (h · |>.1)
    (fun g => (exists_mem_compactCovering g).elim fun m i => (eventually_ge_atTop m).mono fun _ le => compactCovering_subset G le i)
    (fun a => (eventually_all.2 fun k => eventually_ge_atTop (a k)).mono fun m le => Finset.mem_image₂.2 ⟨_, Finset.mem_insert_self .., a, Finset.mem_Iic.2 le, add_right_comm ..⟩)
    (h · |>.2) (fun a e p => (basis.tendsto (thin · 0)).eventually (ρ.thin_shrinks (fun k => (ample 1 k).trans_le (by simp [hodge]))
      ⟨μ.fits_hodge fits.framed a, fits.left, fits.right⟩ (step 0 L.zero_le ▸ μ.width_add _ a) g p)) has k⟩

end SteinbergForms.Sections
