import Gln.GaussianModel.MaassForms.Curve.Values.GeneralPointSets

noncomputable section

namespace Maass.Values

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function Curve

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ]
  {C : Curve Ω G P} {T T' : Frame Ω G P} {D E : Divisor G P} {α ψ : Profile G} {A B S X Y : Ω.Sub ι} {w w' ε : ℝ} {x y : P}

theorem D_follows (d : Disjoint T.sites T'.sites) (ψ : Profile G) (p : 0 < ε) :
    ∀ᶠ β in thin G, ∀ y : P, exc (T.D T' ψ) (T'.mark (β.about y) (T.K (ψ.about y))) ≤ T'.unit * β.mass * ε :=
  (thin_follows T ψ p).mono fun _ h y => h T' d y _ fun _ => T.D_le_box T'

theorem isBox_push {Q : Type} [MulAction G Q] [Points G Q] (i : P →[G] Q) (h : Injective i) (b : IsBox ψ D E) : IsBox ψ (D.push i h) (E.push i h) := by
  intro y x p q
  obtain ⟨y, rfl⟩ := not_not.1 (mt (D.push_apply_of_notMem i h) p.ne')
  obtain ⟨x, rfl⟩ := not_not.1 (mt (E.push_apply_of_notMem i h) q.ne')
  simp only [← Divisor.push_about i h, Divisor.push_apply] at p q ⊢
  exact b y x p q

def Follows (T T' : Frame Ω G P) (ψ : Profile G) (Y : Ω.Sub Unit) : Prop :=
  ∀ η > 0, ∃ᶠ β in thin G, ∃ᶠ y in far G P, exc Y (T'.mark (β.about y) (T.K (ψ.about y))) ≤ T'.unit * β.mass * η

theorem follows_D (d : Disjoint T.sites T'.sites) (ψ) : Follows T T' ψ (T.D T' ψ) := fun _ p => ((D_follows d ψ p).mono fun _ => .of_forall).frequently

variable [IsRich Ω]

section

variable (m : T ∈ C.frames) (m' : T' ∈ C.frames) (d : Disjoint T.sites T'.sites)
include m m' d

theorem Big.le_Γ (b : Big C) {Y} (l : Y ≤ T.K 0 ⊓ T'.K 0) (h : Follows T T' ψ Y) :
    b.e.emb Y ≤ b.u.Γ (b.e.frame T') ((b.e.frame T).K (ψ.about b.u.pt)) := by
  refine le_Γ_of_const b.u (b.mem m') (dom_K b.u (b.mem m) (by rwa [b.e.sites_eq m, b.e.sites_eq m']) ψ) (b.const Y)
    ((b.le_pow m').2 (by simpa using l.trans inf_le_right)) fun η q => (h η q).mono fun α h => b.tendsto.frequently ?_
  simpa only [(isVal b.u _).2 _ (b.mem m), b.e.K_about m, b.mark m', b.e.emb.excess_hom_eq, b.e.unit_eq m'] using h

theorem Big.D_eq (b : Big C) (ψ) : b.e.emb (T.D T' ψ) = b.u.Γ (b.e.frame T') ((b.e.frame T).K (ψ.about b.u.pt)) := by
  refine (b.le_Γ m m' d (T.D_le T' ψ) (follows_D d ψ)).antisymm ?_
  obtain ⟨S, e⟩ := b.e.emb.range_apply.1 (b.const_eq ▸ b.u.const_Γ (b.e.frame T') ((b.e.frame T).K (ψ.about b.u.pt)))
  rw [← e, b.e.emb.le_iff, T.le_D]
  intro D E h
  rw [← b.e.emb.le_iff, e]
  simpa [Frame.box, b.e.K_push m, b.e.K_push m', b.e.K_zero m, b.e.K_zero m'] using
    Γ_le_box b.u (b.mem m) (b.mem m') (by rwa [b.e.sites_eq m, b.e.sites_eq m']) (isBox_push _ _ h) (b.div D) (b.div E)

theorem le_D {Y} (l : Y ≤ T.K 0 ⊓ T'.K 0) (h : Follows T T' ψ Y) : Y ≤ T.D T' ψ :=
  (exists_big C).elim fun b => b.e.emb.le_iff.1 ((b.le_Γ m m' d l h).trans (b.D_eq m m' d ψ).ge)

theorem le_D_of_far {Y} (l : Y ≤ T.K 0 ⊓ T'.K 0)
    (h : ∀ η > 0, ∃ᶠ β in thin G, ∃ᶠ y in far G P, exc Y (T.box T' (ψ.about y) (β.about y)) ≤ η * β.mass) : Y ≤ T.D T' ψ :=
  le_D m m' d l fun η p => by simpa only [excess_box_eq_mark d l, mul_right_comm _ η] using h _ (mul_pos T'.unit_pos p)

theorem D_sub (E E' ψ) : (T.sub E).D (T'.sub E') ψ = T.D T' ψ ⊓ (T.K E ⊓ T'.K E') := by
  refine (T.D_sub_le T' E E' ψ).antisymm (le_D (C.sub_mem m E) (C.sub_mem m' E') d (by simp only [Frame.sub_K, add_zero, inf_le_right])
    fun η p => ((D_follows d ψ p).mono fun β h => Eventually.frequently ?_).frequently)
  filter_upwards [ψ.eventually_disjoint E, β.eventually_disjoint E'] with y a b
  have o (E) := On.compl (T.on_K E) d.symm
  rw [Frame.sub_K, mark_sub (o _) b.symm, add_comm, T.K_add a, T'.mark_inf (o _) (o _), excess_inf_eq_of_le (by simp [inf_le_of_right_le]), excess_inf_eq_of_le]
  · exact (excess_mono₃ inf_le_left le_rfl).trans (h y)
  · exact inf_le_of_right_le (le_sup_of_le_right (inf_le_inf_left _ (by simpa using T'.K_le E')))

theorem D_sup [FaithfulSMul G P] (ψ φ) : T.D T' (ψ ⊔ φ) = T.D T' ψ ⊓ T.D T' φ := by
  refine (le_inf (T.D_anti T' le_sup_left) (T.D_anti T' le_sup_right)).antisymm (le_D m m' d (inf_le_of_left_le (T.D_le T' ψ))
    fun η p => Eventually.frequently ?_)
  filter_upwards [D_follows d ψ (half_pos p), D_follows d φ (half_pos p)] with β a b
  have c := (ψ ⊔ φ).hasCompactSupport.isCompact
  refine ((C.eventually_free (c.inv.mul c)).mono fun y f => ?_).frequently
  have e : (ψ ⊔ φ).about y = ψ.about y ⊔ φ.about y := by
    refine le_antisymm (fun z => ?_) (sup_le (Divisor.about_mono le_sup_left y) (Divisor.about_mono le_sup_right y))
    obtain e | e := (((ψ ⊔ φ).about y).nonneg z).eq_or_lt
    · exact e.ge.trans (Divisor.nonneg ..)
    obtain ⟨g, q, rfl⟩ := Divisor.about_pos.1 e
    refine (Divisor.about_eq_single fun k r e => ?_).trans_le (max_le_max (ψ.le_about g y) (φ.le_about g y))
    have := f (k⁻¹ * g) (Set.mul_mem_mul (Set.inv_mem_inv.2 (subset_tsupport _ r.ne')) (subset_tsupport _ q.ne')) (by simp [mul_smul, ← e])
    exact inv_mul_eq_one.1 (eq_of_smul_eq_smul (α := P) (by simpa))
  grw [e, T.K_sup, T'.mark_inf (On.compl (T.on_K _) d.symm) (On.compl (T.on_K _) d.symm), excess_inf_inf, a y, b y]; linarith

theorem rk_D_right {U : Frame Ω G P} (u : U ∈ C.frames) (d' : Disjoint T.sites U.sites) (e : U.width = T'.width) (ψ) :
    rk (T.D U ψ) / (T.unit * U.unit) = rk (T.D T' ψ) / (T.unit * T'.unit) := by
  obtain ⟨b⟩ := exists_big C
  have k {U} (u : U ∈ C.frames) (d : Disjoint T.sites U.sites) : rk (T.D U ψ) / U.unit = b.u.h0 ((b.e.frame T).K (ψ.about b.u.pt)) U.width := by
    rw [← b.e.emb.rk_eq, b.D_eq m u d, b.u.rk_Γ (b.mem u) (dom_K b.u (b.mem m) (by rwa [b.e.sites_eq m, b.e.sites_eq u]) ψ), b.e.unit_eq u,
      b.e.width_eq u, mul_div_cancel_left₀ _ U.unit_pos.ne']
  simp only [div_mul_eq_div_div_swap, k u d', k m' d, e]

theorem rk_D_eq {U U' : Frame Ω G P} (u : U ∈ C.frames) (u' : U' ∈ C.frames) (d' : Disjoint U.sites U'.sites) (e : U.width = T.width)
    (e' : U'.width = T'.width) (ψ) : rk (U.D U' ψ) / (U.unit * U'.unit) = rk (T.D T' ψ) / (T.unit * T'.unit) := by
  obtain ⟨V, n, f, k⟩ := C.exists_frame T'.width (T.countable.union U.countable)
  rw [Set.disjoint_union_right] at k
  rw [← rk_D_right m m' d n k.1.symm f, ← rk_D_right u u' d' n k.2.symm (f.trans e'.symm), ← U.D_symm, ← T.D_symm, mul_comm,
    rk_D_right n m k.1 u k.2 e, mul_comm]

end

theorem Γ_K (v : C.Var) (m : T ∈ v.frames) (m' : T' ∈ v.frames) (d : Disjoint T.sites T'.sites) (ψ : Profile G) :
    v.Γ T' (T.K (ψ.about v.pt)) = T.D T' ψ :=
  (le_D m.1 m'.1 d (Γ_K_le v m m' d _) fun _ p => ((Γ_K_follows v m m' d ψ p).mono fun _ h => h.frequently).frequently).antisymm <|
    le_Γ_of_val v m' (dom_K v m d ψ) (by simpa using (T.D_le T' ψ).trans inf_le_right) fun η p => by
      simpa only [jets_le, (isVal v _).2 T m] using follows_D d ψ η p

theorem const_D {F : C.Ground} (m : T ∈ F.frames) (m' : T' ∈ F.frames) (d : Disjoint T.sites T'.sites) (ψ) : F.const (T.D T' ψ) := by
  let I := {p : Divisor G P × Divisor G P // IsBox ψ p.1 p.2 ∧ F.Div p.1 ∧ F.Div p.2}
  have e : T.D T' ψ = T.K 0 ⊓ T'.K 0 ⊓ ⨅ p : I, T.box T' p.1.1 p.1.2 := (le_inf (T.D_le T' ψ) (le_iInf fun p => T.D_le_box T' p.2.1)).antisymm <|
    le_D m.1 m'.1 d inf_le_left fun η p => ((thin_follows T ψ p).mono fun β h => (frequently_rational F).mono fun y r =>
      h T' d y _ fun φ b => inf_le_of_right_le (iInf_le_of_le (⟨(_, _), b, r.div φ, r.div β⟩ : I) le_rfl)).frequently
  have a := Ground.const_K_zero m; have b := Ground.const_K_zero m'
  exact e ▸ F.const.inf (F.const.inf a b) (F.const.iInf_mem fun p =>
    F.const.sup (F.const.inf (Ground.const_K m p.2.2.1) b) (F.const.inf a (Ground.const_K m' p.2.2.2)))

theorem K_eq_of_orbit (m : T ∈ C.frames) (m' : T' ∈ C.frames) (h : ∀ ψ : Profile G, T.K (ψ.about x) = T'.K (ψ.about x)) : T.K = T'.K := by
  obtain ⟨b⟩ := exists_big C
  have k (ψ : Profile G) (y : P) : T.K (ψ.about y) = T'.K (ψ.about y) := by
    have e {T} (m : T ∈ C.frames) (y) := ((isVal b.u (b.e.pt y)).2 _ (b.mem m) ψ).trans (b.e.K_about m ψ y)
    rw [← b.e.emb.eq_iff, ← e m, ← e m']
    refine congrArg _ (dist_eq_zero.1 (tendsto_nhds_unique_of_frequently_eq ((tendsto_dist b.u (b.field _) (b.field _)).comp b.tendsto)
      tendsto_const_nhds ((Points.unbounded x).mono ?_)))
    rintro _ ⟨g, rfl⟩
    simp only [comp_apply, e m, e m', ← Divisor.about_about, h, dist_self]
  funext E
  obtain ⟨K, F, -, f, l⟩ := E.eventually_zero
  choose φ e using GenericPoints.exists_part E
  obtain ⟨s, rfl⟩ := f.exists_finset_coe
  rw [show E = s.sup fun y => (φ y).about y from le_antisymm (fun z => by
    by_cases n : E z = 0
    · exact n.trans_le (Divisor.nonneg ..)
    obtain ⟨g, -, y, m, rfl⟩ := l n
    exact le_trans (by simp [e]) (Finset.le_sup (f := fun y => (φ y).about y) m (g • y))) (Finset.sup_le fun y _ => Divisor.le_def.2 fun z => by
      rw [e]; split <;> simp)]
  exact Finset.sup_induction (p := fun E => T.K E = T'.K E) (by simpa using h 0) (fun _ a _ b => by rw [T.K_sup, T'.K_sup, a, b]) fun y _ => k _ y

end Maass.Values
