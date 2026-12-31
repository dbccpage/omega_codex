import Gln.GaussianModel.RationalPoints.SquareVolumes.CurveTransfer
import Gln.GaussianModel.RationalPoints.SquareVolumes.CupProductNumbers

noncomputable section
namespace GaussianFoundations.Points.Square.Transfer
open Lin.Sub Filter Herm Rules Sum
open Point hiding push
variable {k : Type} [Field k] [Ground k] {ι κ σ τ : Type} [Finite ι] [Finite κ] [Fintype σ] [Fintype τ] {L₁ L₂ K₁ K₂ : Lin} [World L₁] [World L₂] [World K₁] [World K₂]
  [Sheaves L₁] [Places L₁] [Sheaves L₂] [Places L₂] [Module k L₁.M] [Scalars k L₁] [Module k L₂.M] [Scalars k L₂] [Module k K₁.M] [Scalars k K₁]
  [Module k K₂.M] [Scalars k K₂] {Z : Flow} {c₁ : Curve L₁ Z} {c₂ : Curve L₂ Z} [c₁.C.toClass.HasScalars k] [c₂.C.toClass.HasScalars k] {Λ₁ : Flat c₁ K₁}
  {Λ₂ : Flat c₂ K₂} [Λ₁.emb.KeepsScalars k] [Λ₂.emb.KeepsScalars k] (T : Transfer Λ₁ Λ₂)

structure Twin (P₁ : Point k K₁) (P₂ : Point k K₂) : Prop where
  sharp₁ : SharpOver Λ₁ P₁
  sharp₂ : SharpOver Λ₂ P₂
  takes : T.Takes (P₂ line) (P₁ line)
  pairing : P₁.pairing P₁ = P₂.pairing P₂

abbrev large : Filter (ℝ × T.J) := atTop.curry T.filter

instance : T.large.NeBot := ⟨fun h => eventually_const.1 (eventually_const.1 (eventually_curry_iff.1 (eventually_false_iff_eq_bot.2 h)))⟩

theorem tendsto_fst : Tendsto Prod.fst T.large atTop := Filter.tendsto_fst.mono_left curry_le_prod

def secs (P : σ → Point k K₂) (F : ℝ → Axis c₂) (j : σ) (i : ℝ × T.J) : K₁.Sub (Fin 4) := (T.part i.2).emb (Λ₂.Γ (F i.1) (P j line))

variable {T} {P : σ → Point k K₂} {Q₁ : τ → Point k K₁} {Q₂ : τ → Point k K₂} {F G₂ : ℝ → Axis c₂} {G : ℝ → Axis c₁}

theorem Twin.copy {P₁ : Point k K₁} {P₂} (h : T.Twin P₁ P₂) (g) : T.Twin (P₁.copy g) (P₂.copy g) :=
  ⟨h.sharp₁.copy g, h.sharp₂.copy g, ((T.ht_le (h.sharp₂.copy g).isBundleLine).and h.takes).mono fun y e => ⟨e.1.1, by simp [Part.map_perm, e.2.2]⟩,
    by rw [pairing_copy h.sharp₁.isBundleLine h.sharp₁.isBundleLine, pairing_copy h.sharp₂.isBundleLine h.sharp₂.isBundleLine, h.pairing]⟩

theorem Takes.on {Y : K₂.Sub ι} {Y' S} (h : T.Takes Y Y') (o : On S Y) : On S Y' := let ⟨y, _, e⟩ := h.exists; e ▸ (T.part y).on o

theorem sharps_of_twin (t : ∀ j, T.Twin (Q₁ j) (Q₂ j)) (h : Sharps Λ₂ Q₂) : Sharps Λ₁ Q₁ :=
  ⟨fun j => (t j).sharp₁, fun a b n => (h.on_distinct_sites n).imp fun _ o => ⟨(t a).takes.on o.1, (t b).takes.on o.2⟩⟩

theorem far (h : Sharps Λ₂ (Sum.elim P Q₂)) (a : WidthsTendstoAtTop P Q₂ atTop F G₂) (t : ∀ j, T.Twin (Q₁ j) (Q₂ j)) (o : ∀ w j, On (G w).sitesᶜ (P j line))
    (d : ∀ w, Disjoint (F w).sites (G w).sites) : Far (T.secs P F) (Square.secs Λ₁ Q₁ (G ∘ Prod.fst)) := fun j m i =>
  .symm <| indep_Γ ((T.part _).on (Λ₂.on_Γ _ (d _).subset_compl_right (o _ j))) <| .symm <|
    (indep_Γ ((a.axes i.1).on (inr m)) (@h.on_distinct_sites (inl j) (inr m) inl_ne_inr)).imp fun _ o => ⟨(T.part _).on o.1, (t m).takes.on o.2⟩

variable (s : ∀ a : k, T.Takes (scalar K₂ a) (scalar K₁ a))
include s

theorem lined {A : σ → ℝ → K₂.Sub (Fin 4)} (c : ∀ j w, Λ₂.C (A j w)) (h : Lined k T.large fun j i => A j i.1) :
    Lined k T.large (fun j i => (T.part i.2).emb (A j i.1)) ∧ poly k T.large (fun j i => (T.part i.2).emb (A j i.1)) = poly k T.large fun j i => A j i.1 :=
  h.copy (fun i => (T.part i.2).emb) (fun a => eventually_curry_iff.2 (.of_forall fun _ => s a))
    (eventually_curry_iff.2 (.of_forall fun w => eventually_all.2 fun j => (T.ht_le (Λ₂.C_le_neutral (c j w)).1).mono fun _ h => h.1))

theorem lined_sections_and_poly_eq (h : Sharps Λ₂ P) (a : Wide P atTop F) :
    Lined k T.large (T.secs P F) ∧ poly k T.large (T.secs P F) = poly k T.large (Square.secs Λ₂ P (F ∘ Prod.fst)) :=
  have p := h.lined (a.comp T.tendsto_fst)
  lined s (A := Square.secs Λ₂ P F) (fun _ _ => Λ₂.const_Γ ..) p

theorem meets (h : Sharps Λ₂ (Sum.elim P Q₂)) (a : WidthsTendstoAtTop P Q₂ atTop F G₂) :
    Meets k (T.secs P F) (T.secs Q₂ G₂) (widths T.large (F ∘ Prod.fst) * widths T.large (G₂ ∘ Prod.fst)) (corner Λ₂ P Q₂) := by
  have a := a.comp T.tendsto_fst
  have e := (lined s (A := Sum.elim (Square.secs Λ₂ P F) (Square.secs Λ₂ Q₂ G₂)) (by simp [Square.secs, Λ₂.const_Γ])
    (by convert a.lined h with (_ | _) <;> rfl)).2
  have m := h.meets a
  unfold Meets scaled at m ⊢
  rwa [show poly k T.large (Sum.elim (T.secs P F) (T.secs Q₂ G₂)) = poly k T.large (Sum.elim (Square.secs Λ₂ P (F ∘ Prod.fst)) (Square.secs Λ₂ Q₂ (G₂ ∘ Prod.fst))) by
    convert e using 2 <;> ext (_ | _) : 1 <;> rfl]

theorem meets_mixed (h : Sharps Λ₂ (Sum.elim P Q₂)) (a : WidthsTendstoAtTop P Q₂ atTop F G₂) (t : ∀ j, T.Twin (Q₁ j) (Q₂ j)) (o : ∀ w j, On (G w).sitesᶜ (P j line))
    (d : ∀ w, Disjoint (F w).sites (G w).sites) (g : Wide Q₁ atTop G) :
    Meets k (T.secs P F) (Square.secs Λ₁ Q₁ (G ∘ Prod.fst)) (widths T.large (F ∘ Prod.fst) * widths T.large (G ∘ Prod.fst)) (corner Λ₂ P Q₂) ∧
    Meets k (Square.secs Λ₁ Q₁ (G ∘ Prod.fst)) (T.secs P F) (widths T.large (G ∘ Prod.fst) * widths T.large (F ∘ Prod.fst)) (corner Λ₂ Q₂ P) := by
  rw [h.swap.corner_swap, mul_comm (widths _ (G ∘ _))]
  have q := sharps_of_twin t h.right
  have g' := g.comp T.tendsto_fst
  have a' := a.left.comp T.tendsto_fst
  have f := far h a t o d
  obtain ⟨A, e⟩ := lined_sections_and_poly_eq s h.left a.left
  have B := A.sum (q.lined g') f
  have D := ((determinantal_poly k T.large (Sum.elim (T.secs P F) (Square.secs Λ₁ Q₁ (G ∘ Prod.fst)))).map
    (.mulLeft (widths T.large (F ∘ Prod.fst) * widths T.large (G ∘ Prod.fst)))).sub
    (determinantal_coe fun i : ℝ × T.J => (determinantal_bulk (P := P) (Q := Q₂) (F i.1).width (G i.1).width).add h.isCorner.1)
  refine meets_both B (fun N N' => ↑fun i : ℝ × T.J => (F i.1).width * (G i.1).width - (F i.1).width * degree Q₂ N' - (G i.1).width * degree P N)
    fun N => sub_eq_zero.1 (D.eq_zero (fun N n => sub_nonneg.2 ?_) (fun n => sub_nonpos.2 ?_) N)
  swap
  · have r : degree Q₁ 1 = degree Q₂ 1 := by classical exact Complex.ofReal_injective (by simp [q.degree_eq, h.right.degree_eq, (t _).pairing])
    rw [AddMonoidHom.coe_mulLeft, smul_one_eq, B.poly_add (e := inl) (e' := inr) f, mul_mul_mul_comm, elim_comp_inl, elim_comp_inr, e,
      h.left.poly_eq a', q.poly_eq g', h.quadric.diag]
    exact Eventually.of_forall fun i => le_of_eq (by simp [bulk, r]; ring)
  obtain ⟨m⟩ := nonempty_model k n
  have x : point k T.large (T.secs P F) m.E₁ = germ _ fun i => (T.part i.2).emb (Λ₂.Γ (F i.1) (Point.pi P m.E₁)) := by
    rw [A.apply, germ_eq]
    refine (germ_eq.1 (((h.left.lined a').apply _).symm.trans (h.left.point_eq a' m.bundle₁))).mp (eventually_curry_iff.2 (.of_forall fun w => ?_))
    exact (eventually_eval s (eventually_all.2 fun j => (T.ht_le (Λ₂.C_le_neutral (Λ₂.const_Γ (F w) (P j line))).1).mono fun _ h => h.1) (formula m.E₁)).mono
      fun y v e => v.2.symm.trans (congrArg (fun X => (T.part y).emb X) e)
  rw [AddMonoidHom.coe_mulLeft, m.poly_eq B x (q.point_eq g' m.bundle₂)]
  obtain ⟨w₀, v⟩ := h.exists_ht_V m
  refine eventually_curry_iff.2 ((a.tendsto.eventually_ge_atTop w₀).mono fun w l => ?_)
  obtain ⟨r, v⟩ := v _ l (a.axes w).on
  have c := Λ₂.const_Γ (F w) (Point.pi P m.E₁)
  filter_upwards [T.const c, T.ht_le (Λ₂.C_le_neutral c).1, T.ht_le (mix_mem (f := m.f) _ (Λ₂.C_le_neutral c).1 (h.right.bundle_pi m.E₂)),
    eventually_all.2 fun j => (t j).takes, eventually_eval s (eventually_all.2 fun j => (t j).takes.mono fun _ h => h.1) (formula m.E₂),
    eventually_all.2 fun a => eventually_all.2 fun b => s (m.f a b)] with y c ⟨d₁, _⟩ ⟨dV, b, le⟩ u u' z
  obtain ⟨d₂, u⟩ : (T.part y).dom (Point.pi Q₂ m.E₂) ∧ (T.part y).emb (Point.pi Q₂ m.E₂) = Point.pi Q₁ m.E₂ := by
    simp only [h.right.on_distinct_sites.joint.pi_eq_eval, q.on_distinct_sites.joint.pi_eq_eval, ← (u _).2]; exact u'
  have on := (T.part y).on (Λ₂.on_Γ (F w) (d w).subset_compl_right (h.left.on (o w) m.E₁))
  have i := u ▸ (T.part y).indep ((a.axes w).crossed h m.E₁ m.E₂).indep_Γ
  have V : (T.part y).emb (m.V Λ₂ P Q₂ (F w)) = mix m.f ((T.part y).emb (Λ₂.Γ (F w) (Point.pi P m.E₁))) (Point.pi Q₁ m.E₂) := by
    rw [Model.V, mix, PHom.map_kcomap_of_entries _ z (by in_class)]; simp (disch := in_class) [u, mix]
  have k := Λ₁.rk_Γ (G w) (mix_mem (f := m.f) _ (off_of_const c on) (q.off (g.on w) m.E₂))
  nth_rw 1 [← mix_swap, mix, Λ₁.Sections_scalarComap, Γ_left_sup (q.off (g.on w) m.E₂) c on i.symm, ← mix, mix_swap, ← V] at k
  have := le_h0_bot b le_rfl (G w).width
  rw [(T.part y).emb.rk_eq dV, ← k] at this
  have p := (F w).width_pos
  simp only [bulk, Pi.mul_apply, Function.comp_apply]
  linear_combination (F w).width * this + (F w).width * le + v - (G w).width * r

theorem Ω_mul {R₁ : Fin 4 → Fin 2 → Point k K₁} {R₂ : Fin 4 → Fin 2 → Point k K₂} (h : ∀ a j, T.Twin (R₁ a j) (R₂ a j)) :
    let ω a b := Ω Λ₂ (R₂ a 0) (R₂ a 1) (R₂ b 0) (R₂ b 1)
    Ω Λ₁ (R₁ 0 0) (R₁ 0 1) (R₁ 1 0) (R₁ 1 1) * ω 2 3 = ω 0 3 * ω 2 1 := by
  obtain ⟨P, F, e, p⟩ := exists_axes fun a j => (h a j).sharp₂
  choose g q using id e
  let Q a j := (R₁ a j).copy (g a j)
  have t (a j) : T.Twin (Q a j) (P a j) := q a j ▸ (h a j).copy _
  choose G x o d using fun w => exists_axis c₁ (fun a : _ × _ => P a.1 a.2) (Set.countable_iUnion fun a => (F a w).countable) w
  choose G' x' o' d' using fun w => exists_axis c₁ (fun a : _ × _ => P a.1 a.2) ((G w).countable.union (Set.countable_iUnion fun a => (F a w).countable)) w
  simp only [Set.disjoint_union_left, Set.disjoint_iUnion_left, Prod.forall] at d d' o o'
  have a : WidthsTendstoAtTop (Q 0) (Q 1) atTop G G' := ⟨fun w => ⟨by rintro (_ | _) <;> exact (t ..).takes.on (o ..), by rintro (_ | _) <;> exact (t ..).takes.on (o' ..), (d' w).1⟩,
    tendsto_atTop_mono x tendsto_id, tendsto_atTop_mono x' tendsto_id⟩
  have a' := a.comp T.tendsto_fst
  have u : Sharps Λ₁ (Sum.elim (Q 0) (Q 1)) := sharps_of_twin (Sum.forall.2 ⟨t 0, t 1⟩) (@p 0 1 (by decide)).1
  obtain ⟨v, b⟩ := @p 2 3 (by decide)
  have f (i) (n : i ≠ 0) := far (p n).1 (p n).2 (t 0) (o · i) (d · i)
  have f' (i) (n : i ≠ 1) := far (p n).1 (p n).2 (t 1) (o' · i) fun w => (d' w).2 i
  have f'' : Far (T.secs (P 2) (F 2)) (T.secs (P 3) (F 3)) := fun j m i => (T.part _).indep (b.far v j m i.1)
  have r := (four (A := ![Square.secs Λ₁ (Q 0) (G ∘ Prod.fst), Square.secs Λ₁ (Q 1) (G' ∘ Prod.fst), T.secs (P 2) (F 2), T.secs (P 3) (F 3)])
    (fun i => by fin_cases i; exacts [u.left.lined a'.left, u.right.lined a'.right, (lined_sections_and_poly_eq s v.left b.left).1, (lined_sections_and_poly_eq s v.right b.right).1])
    (by simp [Pairwise, Fin.forall_fin_succ, f, f', f'', a'.far u, (f _ _).symm, (f' _ _).symm, f''.symm, (a'.far u).symm])
    (u.meets a') (meets s v b) (meets_mixed s (@p 3 0 (by decide)).1 (@p 3 0 (by decide)).2 (t 0) (o · 3) (d · 3) a.left).2
    (meets_mixed s (@p 2 1 (by decide)).1 (@p 2 1 (by decide)).2 (t 1) (o' · 2) (fun w => (d' w).2 2) a.right).1 0 1).2
  have e (a b) (n : a ≠ b) := (p n).1.Ω_eq (e a 0) (e a 1) (e b 0) (e b 1)
  simpa [e, u.Ω_eq (i := 0) (j := 1) (m := 0) (n := 1) ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩] using r

theorem Ω_eq (T' : Transfer Λ₂ Λ₁) (s' : ∀ a : k, T'.Takes (scalar K₁ a) (scalar K₂ a)) {α : Type} {R₁ : α → Point k K₁} {R₂ : α → Point k K₂}
    (h₁ : ∀ j, SharpOver Λ₁ (R₁ j)) (h₂ : ∀ j, SharpOver Λ₂ (R₂ j)) (t : ∀ j, T.Takes (R₂ j line) (R₁ j line)) (t' : ∀ j, T'.Takes (R₁ j line) (R₂ j line))
    (e : ∀ j, (R₁ j).pairing (R₁ j) = (R₂ j).pairing (R₂ j)) (i j m n) : Ω Λ₁ (R₁ i) (R₁ j) (R₁ m) (R₁ n) = Ω Λ₂ (R₂ i) (R₂ j) (R₂ m) (R₂ n) := by
  let x := ![![i, j], ![m, n], ![i, j], ![m, n]]
  have a := Ω_mul s (R₁ := fun a j => R₁ (x a j)) (R₂ := fun a j => R₂ (x a j)) fun _ _ => ⟨h₁ _, h₂ _, t _, e _⟩
  have b := Ω_mul s' (R₁ := fun a j => R₂ (x a j)) (R₂ := fun a j => R₁ (x a j)) fun _ _ => ⟨h₂ _, h₁ _, t' _, (e _).symm⟩
  simp [x] at a b; grind

end GaussianFoundations.Points.Square.Transfer
