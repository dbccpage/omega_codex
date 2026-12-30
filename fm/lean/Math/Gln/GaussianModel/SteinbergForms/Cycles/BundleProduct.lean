import Gln.GaussianModel.SteinbergForms.Cycles.ExternalProduct

noncomputable section
namespace SteinbergForms.Sheaf
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergForms.Cycle
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι ι' κ κ' : Type} [MulAction G P] [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  {S : Variety Ω G P} {F : S.Ground} {U : Set Site} {v v' ε B : ℝ} {Y : Sheaf Ω G P ι} {Y' : Sheaf Ω G P ι'} {cells : Finset (Cell G)}

namespace Splitting
variable (s : Y.Splitting F v ε cells) (t : Y'.Splitting F v' ε cells)

theorem excess_both₂ (w : Y.Within F v) (e : 0 ≤ ε) (l : G.vol (fun _ => v) ^ Fintype.card ι + 1 ≤ B) (i x) {ψ} (m : ψ ∈ cells) (a : S.Fits (s.M.frame i) ψ)
    (b : S.Fits (s.M'.frame i) ψ) : exc (s.φ.image (s.C ⊓ s.M.space ⊓ Y.space ⊓ (s.M.frame i).K x ψ) ⊔
      s.p.image (s.C ⊓ s.M.space ⊓ Y.space ⊓ (s.M.frame i).K x ψ)) ((s.M'.frame i).K x ψ) ≤ ε * B * (Y.unit * (rk s.C' * s.M'.unit)) := by
  obtain ⟨_, _, -, o⟩ := s.lies
  have := s.apart.space; have := Y.unit_pos; have := s.M'.unit_pos; have := s.pos
  have k : On s.sites (s.C ⊓ s.M.space ⊓ (s.M.frame i).K x ψ) := by sites [s.M.on_space, (s.M.frame i).on_K x ψ, s.M.subset_sites i]
  grw [excess_sup_le₂, s.local_p i x ψ m a b]
  rw [inf_right_comm _ Y.space, image_inf (by sites) (by sites),
    excess_inf_eq_mul_rank (Class.HasMap.image o k) (by sites [(s.M'.frame i).on_K x ψ, s.M'.subset_sites i]) s.apart.space]
  grw [s.local_φ i x ψ m a b, w.rk_le, ← l]
  exacts [le_of_eq (by ring), rk_nonneg _]

theorem fixes_mul (h : Y.LiesOn U) (h' : Y'.LiesOn Uᶜ) (a : s.LiesOn U) (a' : t.LiesOn Uᶜ) : rk (((s.φ - s.p) * (t.φ - t.p)).image
    (s.C ⊓ t.C ⊓ (Y.null s.M id 1 ⊓ (Y'.space ⊓ t.M.space) ⊔ Y.space ⊓ s.M.space ⊓ Y'.null t.M id 1))) ≤
      rk ((s.φ - s.p).image (s.C ⊓ Y.null s.M id 1)) * rk (t.C' ⊓ t.M'.space ⊓ Y'.space) +
        rk ((t.φ - t.p).image (t.C ⊓ Y'.null t.M id 1)) * rk (s.C' ⊓ s.M'.space ⊓ Y.space) := by
  have z {ι} [Fintype ι] {Y : Sheaf Ω G P ι} {v} (s : Y.Splitting F v ε cells) : (s.φ - s.p).image (s.C ⊓ (Y.space ⊓ s.M.space)) ≤ s.C' ⊓ s.M'.space ⊓ Y.space := by
    rw [inf_comm Y.space, ← inf_assoc]; exact (s.image_q _).trans (sup_le s.image_φ.le s.image_p)
  have e {X X'} (x : On U X) (x' : On Uᶜ X') := (On.indep_compl ((Class.HasMap.sub a.φ a.p).image (Class.inf _ a.C x))
    ((Class.HasMap.sub a'.φ a'.p).image (Class.inf _ a'.C x'))).rk_inf
  have u := On.mono (h.null s.M id 1) (Set.union_subset le_rfl a.M)
  have u' := On.mono (h'.null t.M id 1) (Set.union_subset le_rfl a'.M)
  have y := Class.inf _ h.space (On.mono s.M.on_space a.M); have y' := Class.inf _ h'.space (On.mono t.M.on_space a'.M)
  have i {ι} [Fintype ι] {Y : Sheaf Ω G P ι} {v} (s : Y.Splitting F v ε cells) : Indep s.C (Y.null s.M id 1) ∧ Indep s.C (Y.space ⊓ s.M.space) :=
    have d : Disjoint (s.sites \ s.M.sites) (s.sitesᶜ ∪ s.M.sites) := Set.disjoint_left.2 fun _ m k => k.elim (· m.1) m.2
    ⟨On.indep s.lies.2.1 (s.apart.null ..) d, On.indep s.lies.2.1 (Class.inf _ (On.inl s.apart.space) (On.inr s.M.on_space)) d⟩
  rw [Indep.inf_sup, Lin.Map.image_sup, inf_inf_inf_comm s.C, inf_inf_inf_comm s.C t.C,
    image_mul (Class.HasMap.sub a.φ a.p) (Class.inf _ a.C u) (Class.HasMap.sub a'.φ a'.p) (Class.inf _ a'.C y'),
    image_mul (Class.HasMap.sub a.φ a.p) (Class.inf _ a.C y) (Class.HasMap.sub a'.φ a'.p) (Class.inf _ a'.C u')]
  · grw [rk_sup_le, e u y', e y u', mul_comm _ (rk ((t.φ - t.p).image (t.C ⊓ Y'.null ..)))]; gcongr <;> first | exact rk_nonneg _ | exact z _
  · exact ((i s).1.inf_right (On.indep_compl a.C y')).inf_left ((On.indep_compl u a'.C).symm.inf_right (i t).2)
  · exact ((i s).2.inf_right (On.indep_compl a.C u')).inf_left ((On.indep_compl y a'.C).symm.inf_right (i t).1)

set_option maxHeartbeats 600000 in
theorem mul (h : Y.LiesOn U) (h' : Y'.LiesOn Uᶜ) (a : s.LiesOn U) (a' : t.LiesOn Uᶜ) (w : Y.Within F v) (w' : Y'.Within F v') (l : 1 ≤ v) (l' : 1 ≤ v')
    (e : 0 ≤ ε) (b : G.vol (fun _ => v) ^ Fintype.card ι + 1 ≤ B) (b' : G.vol (fun _ => v') ^ Fintype.card ι' + 1 ≤ B) :
    Nonempty ((Y.mul Y' h h').Splitting F (v * v') (ε * B ^ 3) cells) := by
  have := Y.unit_pos; have := s.M'.unit_pos; have := s.pos; have := Y'.unit_pos; have := t.M'.unit_pos; have := t.pos
  have one : 1 ≤ B := le_trans (by rw [G.vol_const]; simp only [le_add_iff_nonneg_left]; positivity) b
  have c : G.vol (fun _ => v) ^ Fintype.card ι ≤ B := by linarith
  have c' : G.vol (fun _ => v') ^ Fintype.card ι' ≤ B := by linarith
  have k := le_mul_of_one_le_right (zero_le_one.trans l) l'; have k' := le_mul_of_one_le_left (zero_le_one.trans l') l
  have o := Class.inf _ a.C (On.mono s.M.on_space a.M); have o' := Class.inf _ a'.C (On.mono t.M.on_space a'.M)
  have y := Class.inf _ o h.space; have y' := Class.inf _ o' h'.space
  have q : On U (s.φ - s.p).graph := Class.HasMap.sub a.φ a.p
  have q' : On Uᶜ (t.φ - t.p).graph := Class.HasMap.sub a'.φ a'.p
  have im {X X'} (x : On U X) (x' : On Uᶜ X') : (s.p * (t.φ - t.p) + s.φ * t.p).image (X ⊓ X') ≤
      s.p.image X ⊓ (t.φ.image X' ⊔ t.p.image X') ⊔ s.φ.image X ⊓ t.p.image X' := by
    grw [Lin.Map.image_add_le, image_mul a.p x q' x', image_mul a.φ x a'.p x', t.image_q]
  have im' {X X'} (x : On U X) (x' : On Uᶜ X') := (im x x').trans (sup_le (inf_le_inf_right _ le_sup_right) (inf_le_inf le_sup_left le_sup_right))
  have src : s.C ⊓ t.C ⊓ (s.M.space ⊓ t.M.space) ⊓ (Y.space ⊓ Y'.space) = s.C ⊓ s.M.space ⊓ Y.space ⊓ (t.C ⊓ t.M.space ⊓ Y'.space) := by ac_rfl
  have n := null_mul h h' a.M a'.M s.off t.off id id 1 1
  have n' := null_mul h h' a.M' a'.M' s.off' t.off' id id 1 1
  rw [Sum.map_id_id, Sum.elim_one_one] at n n'
  have K {ι} [Fintype ι] {M : Tuple Ω G P ι} {U} (m : M.sites ⊆ U) (i x ψ) : On U ((M.frame i).K x ψ) :=
    On.mono (Frame.on_K ..) ((M.subset_sites i).trans m)
  obtain ⟨c₁, c₂, c₃, c₄⟩ := s.const; obtain ⟨d₁, d₂, d₃, d₄⟩ := t.const
  refine ⟨s.M.sum t.M (disjoint_compl_right.mono a.M a'.M), s.M'.sum t.M' (disjoint_compl_right.mono a.M' a'.M'), s.C ⊓ t.C, s.C' ⊓ t.C', s.φ * t.φ,
    s.p * (t.φ - t.p) + s.φ * t.p, s.sites ∩ U ∪ t.sites ∩ Uᶜ, .mul h h' ((s.apart.inter h).mono fun _ m k => k.elim (m.1 ·.1) (·.2 m.2))
      ((t.apart.inter h').mono fun _ m k => k.elim (m.2 ·.2) (m.1 ·.1)), ?_,
    ⟨(s.within.1.mono le_rfl k).sum _ (t.within.1.mono le_rfl k'), (s.within.2.mono le_rfl k).sum _ (t.within.2.mono le_rfl k')⟩,
    Sum.forall.2 ⟨s.fits, t.fits⟩, ⟨F.const.inf c₁ d₁, F.const.inf c₂ d₂, Class.HasMap.comp c₃ d₃,
      Class.HasMap.add (.comp c₄ (.sub d₃ d₄)) (.comp c₃ d₄)⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp only [Tuple.sum_sites, Tuple.sum_space, Tuple.sum_unit, mul_toTuple, (On.indep_compl a.C a'.C).rk_inf,
    (On.indep_compl a.C' a'.C').rk_inf, src]
  · have z {A A' N N' : Set Site} {C C' : Ω.Sub Unit} (c : On (A \ N) C) (c' : On (A' \ N') C') (u : On U C) (u' : On Uᶜ C') (n : N ⊆ U) (n' : N' ⊆ Uᶜ) :
        On ((A ∩ U ∪ A' ∩ Uᶜ) \ (N ∪ N')) (C ⊓ C') := Class.inf _ (On.mono (On.inter c u) fun _ m => ⟨.inl ⟨m.1.1, m.2⟩, (·.elim m.1.2 (n' · m.2))⟩)
      (On.mono (On.inter c' u') fun _ m => ⟨.inr ⟨m.1.1, m.2⟩, (·.elim (m.2 <| n ·) m.1.2)⟩)
    have i := Set.union_subset_iff.1 (Set.subset_inter s.lies.1 (Set.union_subset a.M a.M'))
    have j := Set.union_subset_iff.1 (Set.subset_inter t.lies.1 (Set.union_subset a'.M a'.M'))
    exact ⟨Set.union_subset (Set.union_subset_union i.1 j.1) (Set.union_subset_union i.2 j.2), z s.lies.2.1 t.lies.2.1 a.C a'.C a.M a'.M,
      z s.lies.2.2.1 t.lies.2.2.1 a.C' a'.C' a.M' a'.M', Class.HasMap.comp (On.inl (On.inter s.lies.2.2.2 a.φ)) (On.inr (On.inter t.lies.2.2.2 a'.φ))⟩
  · positivity
  · linarith [mul_le_mul s.rk_le t.rk_le (mul_nonneg (rk_nonneg _) t.M.unit_pos.le) (by positivity)]
  · rw [inf_inf_inf_comm, image_mul a.φ o a'.φ o', s.onto, t.onto, inf_inf_inf_comm]
  · grw [im y y', n', sup_le t.image_φ.le t.image_p, s.image_φ, s.into, t.into]
    exact sup_le (le_trans (le_of_eq (by ac_rfl)) (inf_le_inf_left _ le_sup_left)) (le_trans (le_of_eq (by ac_rfl)) (inf_le_inf_left _ le_sup_right))
  · rw [n, ← show (s.φ - s.p) * (t.φ - t.p) = s.φ * t.φ - (s.p * (t.φ - t.p) + s.φ * t.p) by noncomm_ring]
    refine (s.fixes_mul t h h' a a').trans ((add_le_add (mul_le_mul s.fixes (t.rk_target' w' c') (rk_nonneg _) (by positivity))
      (mul_le_mul t.fixes (s.rk_target' w c) (rk_nonneg _) (by positivity))).trans ?_)
    have : 2 * B ^ 2 ≤ B ^ 3 := by rw [pow_succ' B 2]; gcongr; rw [G.vol_const, ← pow_mul] at b; linarith [one_le_pow₀ (n := 2 * G.m * Fintype.card ι) l]
    grw [← this]; exact le_of_eq (by ring)
  · have r : B ≤ B ^ 3 := le_self_pow₀ one (by simp)
    rintro (i | i) x ψ m f f' <;> simp only [Tuple.sum_frame, Sum.elim_inl, Sum.elim_inr] <;> rw [inf_inf_inf_comm]
    · rw [inf_right_comm _ (t.C ⊓ _), image_mul a.φ (Class.inf _ o (K a.M ..)) a'.φ o',
        excess_inf_eq_mul_rank (Class.HasMap.image a.φ (Class.inf _ o (K a.M ..))) (K a.M' ..) (Class.HasMap.image a'.φ o'), t.onto]
      grw [s.local_φ i x ψ m f f', t.rk_target, c', ← r]; exacts [le_of_eq (by ring), rk_nonneg _]
    · rw [inf_assoc, image_mul a.φ o a'.φ (Class.inf _ o' (K a'.M ..)), inf_comm,
        excess_inf_eq_mul_rank (Class.HasMap.image a'.φ (Class.inf _ o' (K a'.M ..))) (K a'.M' ..) (by simpa using Class.HasMap.image a.φ o), s.onto]
      grw [t.local_φ i x ψ m f f', s.rk_target, c, ← r]; exacts [le_of_eq (by ring), rk_nonneg _]
  · have j {X} (x : On U X) := Class.sup _ (Class.HasMap.image a.φ x) (Class.HasMap.image a.p x)
    have j' {X} (x : On Uᶜ X) := Class.sup _ (Class.HasMap.image a'.φ x) (Class.HasMap.image a'.p x)
    rintro (i | i) x ψ m f f' <;> simp only [Tuple.sum_frame, Sum.elim_inl, Sum.elim_inr]
    · have z := Class.inf _ y (K a.M i x ψ)
      rw [inf_right_comm _ (t.C ⊓ _ ⊓ _)]
      grw [im' z y', excess_inf_eq_mul_rank (j z) (K a.M' ..) (j' y'), s.excess_both₂ w e b i x m f f', sup_le t.image_φ.le t.image_p, t.rk_target' w' c']
      exacts [le_of_eq (by ring), rk_nonneg _]
    · have z := Class.inf _ y' (K a'.M i x ψ)
      rw [inf_assoc]; grw [im' y z]; rw [inf_comm]
      grw [excess_inf_eq_mul_rank (j' z) (K a'.M' ..) (by simpa using j y), t.excess_both₂ w' e b' i x m f f', sup_le s.image_φ.le s.image_p, s.rk_target' w c]
      exacts [le_of_eq (by ring), rk_nonneg _]

end Splitting

theorem IsBundle.mul (b : Y.IsBundle F v) (b' : Y'.IsBundle F v') (l : 1 ≤ v) (l' : 1 ≤ v') (h : Y.LiesOn U) (h' : Y'.LiesOn Uᶜ) :
    (Y.mul Y' h h').IsBundle F (v * v') := by
  refine ⟨(b.within.mono le_rfl (by nlinarith)).sum (disjoint_compl_right.mono h.sites h'.sites) (b'.within.mono le_rfl (by nlinarith)),
    Sum.forall.2 ⟨b.fits, b'.fits⟩, ?_, fun ε e cells => ?_, Sum.forall.2 ⟨b.spare, b'.spare⟩⟩
  · have := b.const; have := b'.const; have := Y.const_space b.within.mem; have := Y'.const_space b'.within.mem
    rw [mul_rel]; in_class
  obtain ⟨B, p, c, c'⟩ := ((eventually_gt_atTop (0 : ℝ)).and ((eventually_ge_atTop (G.vol (fun _ => v) ^ Fintype.card ι + 1)).and
    (eventually_ge_atTop (G.vol (fun _ => v') ^ Fintype.card ι' + 1)))).exists
  have d : 0 < ε / B ^ 3 := by positivity
  obtain ⟨A, a, o⟩ := Y.exists_liesOn; obtain ⟨A', a', o'⟩ := Y'.exists_liesOn
  have a' := a'.mono (Set.inter_subset_left (t := Uᶜ))
  obtain ⟨s, R, r, k, n, x⟩ := (b.split _ d cells).some.exists_off (o.inter h) (a.mono Set.inter_subset_left) a' (by sites)
  obtain ⟨t, R', -, -, n', x'⟩ := (b'.split _ d cells).some.exists_off (o'.inter h') a' r n.symm
  have := s.mul t ((o.inter h).mono k) ((o'.inter h').mono n.subset_compl_right) x (x'.mono n'.subset_compl_left) b.within b'.within l l' d.le c c'
  rwa [div_mul_cancel₀ _ (by positivity)] at this

theorem IsBundle.box (b : Y.IsBundle F v) (b' : Y'.IsBundle F v') (l : 1 ≤ v) (l' : 1 ≤ v') : (Y.box Y').IsBundle F (v * v') :=
  b.mul (b'.move _) l l' _ _

end SteinbergForms.Sheaf
