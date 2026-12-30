import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.FactorDoubleComplex
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.ThinSections
import Gln.GaussianModel.SteinbergForms.Variety.Stars.ThinCellJets

noncomputable section
namespace SteinbergForms.Cycle.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Finset
seal Finset.inf Finset.sup

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P I J C : Type} [MulAction G P] [Fintype I] [DecidableEq I] [Fintype J] [LinearOrder J]
  [Fintype C] {S : Variety Ω G P} {F : S.Ground} {ε η K ρ : ℝ} {U : Set Site} {Q R R' X Y : Ω.Sub Unit}
set_option linter.unusedSectionVars false

theorem excess_inf_sup_le_mul (a : On U Q) (b : On U R) (c : On U R') (x : On Uᶜ X) (y : On Uᶜ Y) : exc (Q ⊓ X) (R ⊔ Y ⊔ R' ⊓ X) ≤ exc Q (R ⊔ R') * exc X Y := by
  refine (excess_le_of_inf le_rfl ((inf_sup_le' a (Class.sup _ b c) x y).trans ?_)).trans_eq (excess_inf_sup_eq_mul₅ a (Class.sup _ b c) x y)
  rw [inf_assoc, Indep.sup_inf (by sites) (by sites)]; order

def Spans (T Q B : Ω.Sub Unit) (U : Set Site) (ρ ε : ℝ) : Prop :=
  ∀ R : Set Site, R.Countable → Disjoint R U → ∃ X ≤ Q, On Rᶜ X ∧ rk X ≤ ρ ∧ exc (T ⊓ Q) (B ⊔ T ⊓ X) ≤ ε

theorem Spans.mul {T B T' Q' B' : Ω.Sub Unit} {U' V V' w w'} (h : Spans T Q B U (ρ * w) (ε * w)) (k : Spans T' Q' B' U' (ρ * w') (ε * w'))
    (c : V.Countable) (c' : V'.Countable) (d : Disjoint V V') (l : U ⊆ V) (l' : U' ⊆ V') (o : On V T ∧ On V Q ∧ On V B) (o' : On V' T' ∧ On V' Q' ∧ On V' B') :
    Spans (T ⊓ T') (Q ⊓ Q') (B ⊔ B') (U ∪ U') (ρ * ρ * (w * w')) ((2 * ρ + ε) * ε * (w * w')) := fun R r off => by
  obtain ⟨t, q, b⟩ := o; obtain ⟨t', q', b'⟩ := o'
  obtain ⟨X, x, ox, rx, ex⟩ := h _ (r.union c') (by sites)
  obtain ⟨Z, z, cz, ox⟩ := On.exists_countable ox
  obtain ⟨Y, y, oy, ry, ey⟩ := k _ (r.union (c.union cz)) (by sites)
  have sub {A B C : Ω.Sub Unit} (l : C ≤ A) : exc A (B ⊔ C) = exc A B - exc C B := by simp [exc, sup_comm B, ← sup_assoc, l]
  refine ⟨_, inf_le_inf x y, by sites, (Indep.rk_inf (by sites)).trans_le ((mul_le_mul rx ry (by simp) ((rk_nonneg _).trans rx)).trans_eq (by ring)), ?_⟩
  rw [sub (inf_le_inf_left _ (by gcongr))] at ex ey ⊢
  rw [inf_inf_inf_comm, inf_inf_inf_comm T T', excess_inf_sup_eq_mul₅ (U := V ∪ Z) (by sites) (by sites) (by sites) (by sites),
    excess_inf_sup_eq_mul₅ (U := V ∪ Z) (Q := T ⊓ X) (by sites) (by sites) (by sites) (by sites)]
  have a := ((excess_le_rk₂ _ B).trans (rk_mono (inf_le_right (a := T)))).trans rx; have a' := ((excess_le_rk₂ _ B').trans (rk_mono (inf_le_right (a := T')))).trans ry
  have p := (sub_nonneg.2 (excess_mono₃ (inf_le_inf_left T x) le_rfl)).trans ex; have p' := (sub_nonneg.2 (excess_mono₃ (inf_le_inf_left T' y) le_rfl)).trans ey
  nlinarith [mul_le_mul (sub_le_iff_le_add.1 ex) (sub_le_iff_le_add.1 ey) (exc_nonneg ..) (add_nonneg p (exc_nonneg ..))]

variable (F I) in
theorem exists_spans [S.Smooth] (v : ℕ) : ∃ ρ : ℝ, ∀ {T} {L : I → Frame Ω G P}, T ∈ F.frames → (∀ i, L i ∈ F.frames ∧ Disjoint T.sites (L i).sites) →
    Pairwise (fun i j => Disjoint (L i).sites (L j).sites) → (∀ a, (v : ℝ)⁻¹ ≤ T.width a ∧ T.width a + ∑ i, (L i).width a ≤ v) → ∀ ε > 0,
      ∀ᶠ α in Filter.pi fun _ : I => G.thin, Spans T.space (Stars.spaces L) (Stars.starRelations T L α) (⋃ i, (L i).sites) (ρ * Stars.jets L α) (ε * Stars.jets L α) := by
  obtain ⟨r, δ, -, good⟩ := FrameWithGenericSections.exists_areGood G
  refine ⟨r v ^ Fintype.card I, fun {T L} t l d w ε pos => ?_⟩
  obtain ⟨n, big, small⟩ := ((eventually_gt_atTop (v + r v + Fintype.card I)).and ((tendsto_const_div_atTop_nhds_zero_nat T.unit).eventually_le_const pos)).exists
  obtain ⟨good, h⟩ := good S F n (by omega)
  filter_upwards [eventually_pi fun i => h.thin (L i).width (L i).width_pos] with α thin R c off
  obtain ⟨Q, apart, H⟩ := Scalar.exists_pairwise_disjoint (p := fun i Q => Disjoint (R ∪ T.sites ∪ ⋃ i, (L i).sites) Q ∧
      ∃ t ∈ good, t.frame = L i ∧ t.cell = α i ∧ t.sites ⊆ (L i).sites ∪ Q) fun i V cv => by
    obtain ⟨t, m, a, b⟩ := thin i _ (l i).1 ⟨le_rfl, le_rfl⟩
    obtain ⟨g, fix, e⟩ := exists_perm_into (U := (L i).sites ∪ _) (fun k => not_countable_compl (cv.union ((c.union T.countable).union
      (Set.countable_iUnion (L · |>.countable)))) (k.mono le_sup_right)) (L i).countable t.countable le_sup_left
    have k := Set.disjoint_union_left.1 (Set.subset_compl_iff_disjoint_left.1 (Set.sdiff_subset_iff.2 e))
    exact ⟨_, (t.countable.image g).mono Set.sdiff_subset, k.1, k.2, _, h.move m g, by simp [a, Frame.move_eq_self _ fix], b, le_sup_sdiff⟩
  choose fresh u mem frame cell sub using H
  have dis : Pairwise fun i j => Disjoint (u i).sites (u j).sites := fun i j n => by
    have := d n; have := apart n; clear d apart; sites [fresh i, fresh j, sub i, sub j, Set.subset_iUnion (L · |>.sites) i, Set.subset_iUnion (L · |>.sites) j]
  have onto := (h.obey (v := v) t mem (fun i => by sites [(l i).2, fresh i, sub i]) dis (by omega) (by omega) (by simpa only [FrameWithGenericSections.width, frame, Finset.sum_apply])).onto univ
  refine ⟨univ.inf (u · |>.gen (r v)), inf_mono_fun fun i _ => frame i ▸ (u i).gen_le _,
    Class.finsetInf _ fun i _ => by sites [(u i).on_gen (r v), fresh i, sub i, Set.subset_iUnion (L · |>.sites) i], ?_, ?_⟩
  · simp [rk_finset dis (u · |>.on_gen _), h.rk_gen (mem _) (r v) (by omega), FrameWithGenericSections.size, frame, cell, Stars.jets, prod_mul_distrib]
  simp only [FrameWithGenericSections.span, FrameWithGenericSections.frameDiagonalSum, FrameWithGenericSections.unit, FrameWithGenericSections.size, frame, cell, ← mul_assoc, inv_mul_eq_div] at onto
  exact (excess_mono₃ le_rfl (sup_le_sup_left (inf_le_inf_right _ inf_le_left) _)).trans (onto.trans (mul_le_mul_of_nonneg_right small (Stars.jets_nonneg L α)))

namespace Scene
variable (s : Scene I J F) {δ β : Cell G}

local notation "𝔽" => Finset.map Function.Embedding.some (univ : Finset I)

theorem top_univ : s.top univ = s.M.space ⊓ Finset.inf 𝔽 s.eqs.space ⊓ s.eqs.one none := by
  rw [top, Flags.corner, show 𝔽ᶜ = {none} by ext (_ | _) <;> simp, inf_singleton, inf_comm, inf_assoc]

def mergingKernel (δ : Cell G) : Ω.Sub Unit := s.D δ ⊔ s.B 𝔽 ⊔ univ.sup s.fan.one ⊔ univ.sup fun i => (s.M.frame 1).space ⊓ s.eqs.one (some i)

theorem cut_all : cut s.A s.B (insert none 𝔽) 𝔽 ⊔ s.A 𝔽 = cut s.A s.B univ univ := by
  rw [show univ = insert none 𝔽 by ext (_ | _) <;> simp, cut, cut, sup_insert, erase_insert (by simp)]; ac_rfl

variable {s} (g : s.Good ε K)
include g

theorem Good.fitting (last : s.M.space ⊓ s.eqs.one none ≤ s.D (s.γ univ) ⊔ s.factorRelation (.inl none)) (plain : s.eqs.corner s.eqs.one univ ⊓ s.M.space ⊓ (s.D (s.γ univ) ⊔ s.B univ) ≤ s.A univ ⊔ s.B univ)
    (drift : exc (s.A univ) (cut s.A s.B univ univ) ≤ η * ∏ i, s.eqs.w i) (l : s.γ 𝔽 ≤ β) (a : Finset J) :
    exc (s.M.space ⊓ univ.inf s.fan.two ⊓ a.inf (s.D β ⊔ s.fan.tie ·) ⊓ s.eqs.corner s.eqs.one 𝔽) (s.A 𝔽 ⊔ univ.sup s.fan.one ⊔ s.cocycles a) ≤
      (η + (Fintype.card J + 1) * 2 ^ Fintype.card J * ε) * s.L.weight s.p.cell := by
  have all : insert none 𝔽 = univ := by ext (_ | _) <;> simp
  have c (t) := class_cut (s := t) (t := 𝔽) _ s.base_A s.base_B
  have pe := s.eqs.prod_pos univ; have pos := g.pos
  have main := s.fan.fitting s.relation_le_space (s.base_top univ) (s.base_A 𝔽) (s.base_A univ) (c 𝔽) (c (insert none 𝔽)) (inf_le_inf_left _ (s.D_le _))
    (fun x h => mem_of (plain ⟨⟨s.eqs.corner_mono (s.eqs.one_le.trans s.eqs.two_le) (subset_univ _) h.1, h.2⟩,
      mem_of (last ⟨h.2, (s.top_univ.le h).2⟩) (sup_le_sup_left (le_sup (f := (s.factorRelation <| .inl ·)) (mem_univ none)) _)⟩) (sup_le_sup_left (all.symm ▸ le_sup_left) _))
    (cut_mono g.mono s.mono_B (subset_insert ..)) (mul_nonneg pos pe.le) (fun j => ?_) (fun j => ?_) a
  · have k (j) (m : j ∈ a) := s.fan.on_away_relation_of_notMem (notMem_compl.2 m)
    have two := Class.finsetInf (s := a) _ fun j m => s.fan.on_far (notMem_compl.2 m) (s.fan.on_two j)
    have b {X} (h : s.fan.base X) := Fan.base_away h aᶜ
    refine le_trans (excess_mono₃ (fun x h => ?_) (sup_le_sup_right (sup_le_sup_left (sup_mono (subset_univ aᶜ)) _) _)) ((excess_inf_sup_le_mul
      (Class.inf _ (Class.inf _ (b (s.base_top univ)) two) (Class.finsetInf _ fun j m => Class.sup _ (b (Class.sup _ (s.base_A 𝔽) (c 𝔽))) (k j m))) (b (s.base_A _))
      (Class.inf _ (Class.inf _ (b (Class.inf _ (s.base_top _) (c _))) two) (Class.finsetInf _ fun j m => Class.sup _ (b (c _)) (k j m)))
      (s.fan.on_inf s.fan.on_two) (s.fan.on_sup le_rfl)).trans ?_)
    · refine ⟨⟨⟨⟨h.2, h.1.1.1⟩, inf_mono (f := s.fan.two) (subset_univ _) h.1.1.2⟩, mem_finsetInf.2 fun j m => ?_⟩, inf_mono (f := s.fan.two) (subset_univ _) h.1.1.2⟩
      have ind {X} (o : ∀ i, On (s.eqs.sites i)ᶜ (X : Ω.Sub Unit)) : Indep X (s.eqs.corner s.eqs.one 𝔽) := On.indep_compl (s.eqs.on_away (s := univ) fun i _ => o i) <|
        Class.inf _ (Class.finsetInf _ fun i _ => s.eqs.on_near (mem_univ i) (s.eqs.on_space i)) (Class.finsetInf _ fun i _ => s.eqs.on_near (mem_univ i) (s.eqs.on_one i))
      exact mem_of ((Indep.sup_inf (ind fun _ => s.valid.off_of s.off (s.on_D β) _) (ind fun _ => s.valid.on_compl_flag_sites_relation_of_ne s.off s.sub_M (i := .inr j) Sum.inr_ne_inl)).le
        ⟨mem_finsetInf.1 h.1.2 j m, h.2⟩) (sup_le_sup (le_sup_of_le_left (le_inf inf_le_right (inf_le_left.trans (Frame.D_anti _ _ l)))) inf_le_left)
    have := s.fan.prod_pos a; have := s.fan.prod_pos aᶜ
    grw [s.fan.quotRank_inf_two_sup_one_eq_prod, main, cut_all, drift, pow_le_pow_right₀ one_le_two a.card_le_univ, a.card_le_univ, weight_eq, ← prod_mul_prod_compl a]
    exact le_of_eq (by ring)
  · have h := (s.fan.regular_face s.base_A s.base_B g.mono s.mono_B g.bare {j}).1 𝔽 𝔽 none subset_rfl (by simp)
    simp only [inf_singleton, sup_singleton, prod_singleton] at h
    refine le_trans ?_ h
    exact excess_le_of_inf (fun x h => ⟨h.1, ((s.fan.space_inf_cut s.relation_le_space s.base_A s.base_B j).ge ⟨h.1.2, h.2⟩).2⟩)
      fun x h => ((s.fan.space_inf_cut s.relation_le_space s.base_A s.base_B j).le ⟨h.1.1.2, h.2⟩).2
  rw [cut_all]; exact s.fan.quotRank_inf_one_cut_le s.relation_le_space s.base_A s.base_B g.mono s.mono_B g.bare subset_rfl j

omit g in
theorem excess_top_inf_le {Z : C → Ω.Sub Unit} {B Y} (o : ∀ i, On (s.eqs.sites i)ᶜ B ∧ ∀ a, On (s.eqs.sites i)ᶜ (Z a)) (l : s.B 𝔽 ⊔ B ≤ Y)
    (span : Spans s.M.space (Finset.inf 𝔽 s.eqs.space) (s.B 𝔽) U (ρ * ∏ i ∈ 𝔽, s.eqs.w i) (ε * ∏ i ∈ 𝔽, s.eqs.w i)) (sub : U ⊆ (s.eqs.away 𝔽)ᶜ)
    (bare : exc (s.M.space ⊓ univ.inf s.fan.two) (B ⊔ univ.sup Z) ≤ η * ∏ j, s.fan.w j) (each : ∀ a, exc (Z a ⊓ s.eqs.corner s.eqs.one 𝔽) Y ≤ K * s.L.weight s.p.cell) :
    exc (s.top univ ⊓ univ.inf s.fan.two) Y ≤ (2 ^ Fintype.card J * ε + ρ * η + Fintype.card C * K) * s.L.weight s.p.cell := by
  have two (u) : On (s.eqs.away u) (univ.inf s.fan.two) := s.eqs.on_away fun _ _ => Class.finsetInf _ fun j _ => On.compl (s.fan.on_two j) (s.flags.apart Sum.inl_ne_inr)
  have m (u) := s.eqs.on_away (s := u) fun _ _ => s.valid.off_of s.off (On.inr s.M.on_space) _
  have b (u) := s.eqs.on_away (s := u) fun i _ => (o i).1
  have z (u a) := s.eqs.on_away (s := u) fun i _ => (o i).2 a
  have y := s.eqs.on_far (s := 𝔽) (by simp) (s.eqs.on_one none)
  obtain ⟨V, v, om, ot, oy, ob, oz⟩ := Site.exists_large ((eventually_on s.M.space).and ((eventually_on (univ.inf s.fan.two)).and ((eventually_on (s.eqs.one none)).and
    ((eventually_on B).and (eventually_all.2 fun a => eventually_on (Z a))))))
  obtain ⟨X, le, x, rx, ex⟩ := span (V ∩ s.eqs.away 𝔽) (v.mono inf_le_left) (disjoint_compl_right.mono inf_le_right sub)
  have small := excess_inf_sup_le_mul (Class.inf _ (m univ) (two _)) (b _) (Class.finsetSup (s := univ) _ fun a _ => z _ a) (s.eqs.on_near (mem_univ none) (s.eqs.on_one none)) (Class.bot _)
  replace om := On.inter om (m 𝔽); replace ot := On.inter ot (two 𝔽); replace oy := On.inter oy y; replace ob := On.inter ob (b 𝔽)
  replace oz (a) := On.inter (oz a) (z 𝔽 a)
  have second := excess_inf_sup_le_mul (Class.inf _ (Class.inf _ om ot) oy) ob (Class.inf _ (Class.finsetSup (s := univ) _ fun a _ => oz a) oy) x (Class.bot _)
  let u : Finset (Option I ⊕ J) := ({none} : Finset _).disjSum univ
  have m' := s.flags.on_away (s := u) fun c _ => s.valid.off_of s.off (On.inr s.M.on_space) c
  have first := excess_inf_sup_le_mul (U := s.flags.away u ∪ _) (Q := s.M.space ⊓ Finset.inf 𝔽 s.eqs.space) (R := s.B 𝔽) (X := s.eqs.one none ⊓ univ.inf s.fan.two)
    (On.inl (Class.inf _ m' (Class.finsetInf _ (forall_mem_map.2 fun i _ => s.flags.on_far (by simp [u]) (s.flags.on_space (.inl (some i)))))))
    (On.inl (s.flags.on_away fun c m => Class.finsetSup _ (forall_mem_map.2 fun i _ => s.valid.on_compl_flag_sites_relation_of_ne s.off s.sub_M (by rintro rfl; simp [u] at m))))
    (Class.inf _ (On.inl m') (On.inr x)) (by
      rw [Set.compl_union, compl_compl]
      exact On.inter (Class.inf _ (s.flags.on_near (by simp [u]) (s.flags.on_one (.inl none)))
        (Class.finsetInf _ fun j _ => s.flags.on_near (by simp [u]) (s.flags.on_two (.inr j)))) (Class.inf _ oy ot)) (Class.bot _)
  simp only [sup_bot_eq, excess_bot₂] at first second small
  have ind {X} (h : On (s.eqs.away univ) (X : Ω.Sub Unit)) := On.indep_compl h (s.eqs.on_near (mem_univ none) (s.eqs.on_one none))
  have third : exc (B ⊔ univ.sup Z ⊓ s.eqs.one none ⊓ X) Y ≤ Fintype.card C * (K * s.L.weight s.p.cell) := by
    grw [excess_sup_le₂, excess_eq_zero₂.2 (le_sup_right.trans l), zero_add, finsetSup_inf fun a => ind (z _ a),
      finsetSup_inf fun a => On.indep_compl (Class.inf _ (oz a) oy) x, excess_finsetSup_le₃, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun a _ => le_trans (excess_mono₃ (fun v h => ?_) le_rfl) (each a)
    exact ⟨h.1.1, le h.2, by rw [show 𝔽ᶜ = {none} by ext (_ | _) <;> simp, inf_singleton]; exact h.1.2⟩
  rw [← inf_assoc, ← top_univ, (ind (two _)).symm.rk_inf] at first
  rw [s.eqs.rk_one] at first small
  have p := s.eqs.pos none
  grw [excess_triangle₄ _ (s.B 𝔽 ⊔ s.M.space ⊓ X ⊓ (s.eqs.one none ⊓ univ.inf s.fan.two)), first, excess_sup_le₂, excess_eq_zero₂.2 (le_sup_left.trans l),
    show s.M.space ⊓ X ⊓ (s.eqs.one none ⊓ univ.inf s.fan.two) = s.M.space ⊓ univ.inf s.fan.two ⊓ s.eqs.one none ⊓ X by ac_rfl,
    excess_triangle₄ (_ ⊓ X) (B ⊔ univ.sup Z ⊓ s.eqs.one none ⊓ X) Y, second, third,
    mul_le_mul (small.trans (mul_le_mul_of_nonneg_right bare p.le)) rx (rk_nonneg _) (mul_nonneg ((exc_nonneg ..).trans bare) p.le),
    mul_le_mul ex (mul_le_mul_of_nonneg_left (s.fan.rk_inf_two univ) p.le) (mul_nonneg p.le (rk_nonneg _)) ((exc_nonneg ..).trans ex)]
  exact le_of_eq (by simp [weight_eq]; ring)

omit g in
theorem sends {W W' : Ω.Sub Unit} {H : Fin 2 → Ω.Sub Unit} (u : (s.U ∪ s.V).Countable) (eqs : ∀ i, s.M.space ⊓ s.eqs.one (some i) ≤ s.D δ ⊔ s.B 𝔽)
    (cover : exc (s.top univ ⊓ univ.inf s.fan.two) (s.mergingKernel δ ⊔ W) ≤ ε)
    {R : Set Site} (r : R.Countable) (far : Disjoint R (s.eqs.sites none) ∧ ∀ j, Disjoint R (s.fan.sites j))
    (merge : ∀ a, zone F.const Rᶜ a → rk a = s.eqs.w none * ∏ j, s.fan.w j → ∃ f : Ω.Map Unit Unit,
      (zone F.const (s.U ∪ s.V)ᶜ).HasMap f ∧ f.range ≤ W' ∧ W' ≤ f.image (s.M.space ⊓ Finset.inf 𝔽 s.eqs.space ⊓ a) ∧ rk (f.image (s.D δ ⊔ s.B 𝔽)) ≤ η ∧
        ∀ k, exc (f.image (s.factorRelations k)) (H k) ≤ η) :
    Sends F.const (s.U ∪ s.V) W' W (s.factorRelations 0 ⊔ s.mergingKernel δ) (s.factorRelations 1 ⊔ s.mergingKernel δ) W' (H 0) (H 1) (ε + 2 * η) := by
  let V := (R ∪ (s.U ∪ s.V) ∪ s.sites) ∩ s.fan.away univ
  have near {j X} (h : zone F.const (s.fan.sites j) (X : Ω.Sub Unit)) : zone F.const Vᶜ X :=
    ⟨h.1, On.mono (s.fan.on_near (mem_univ j) h.2) (Set.compl_subset_compl.2 inf_le_right)⟩
  have two : zone F.const Vᶜ (univ.inf s.fan.two) := Class.finsetInf _ fun j _ => near (s.valid.two (.inr j)).1
  obtain ⟨q, zq, into, kill, same⟩ := (roomy_zone F.rich (not_countable_compl (((r.union u).union s.countable).mono inf_le_left))).exists_section (B := univ.sup s.fan.one)
    .one two (Class.finsetSup _ fun j _ => near (s.valid.one (.inr j)).1)
  obtain ⟨e, ze, range, fix⟩ := (roomy_zone F.rich (not_countable_compl ((u.union s.countable).mono (Set.sdiff_subset (t := (s.M.frame 0).sites))))).exists_proj
    ⟨F.const_space (s.mem 0).1, On.compl (s.M.frame 0).on_space Set.disjoint_sdiff_left⟩
  have base {X} (a : On s.sites X) (b : s.fan.base (X : Ω.Sub Unit)) : On V X := On.inter (On.inr a) b
  have one (i) := base (On.inr (On.mono (s.eqs.on_one i) (s.flags_sites_subset_factorSites _))) (s.fan.on_away fun _ _ => On.compl (s.eqs.on_one i) (s.flags.apart Sum.inr_ne_inl))
  obtain ⟨f, zf, rf, onto, ties, diag⟩ := merge (s.eqs.one none ⊓ q.image (univ.inf s.fan.two))
    (Class.inf _ (zone_mono far.1.subset_compl_left (s.valid.one _).1) (zone_mono (Set.compl_subset_compl.2 (le_inf (le_sup_of_le_left le_sup_left)
      (by simpa [Flags.away, Set.subset_compl_iff_disjoint_right] using far.2))) (zq.image two))) (by
    rw [(On.indep_compl (one _) (zq.image two).2).rk_inf, s.eqs.rk_one, q.rk_image, ← s.fan.quotRank_inf_two_sup_one_eq_prod]
    exact congrArg _ (excess_congr_inf (SetLike.ext fun x => and_congr_right fun m =>
      ⟨fun h => by simpa [show q x = 0 by simpa using h] using same x (inr (by simpa only [Lin.Map.image_one])), fun h => by simpa using kill x h⟩)))
  have keep {X x} (a : On s.sites X) (b : s.fan.base X) (c : X ≤ (s.M.frame 0).space ∨ On (s.M.frame 0).sitesᶜ X) (m : x ∈ X) : e (q x) ∈ X :=
    have k := apply_mem (On.indep_compl (base a b) zq.2).symm m
    c.elim (fun l => (fix _ (l k)).symm ▸ k) fun o => apply_mem (On.indep_compl (On.inter (On.inr a) o) ze.2).symm k
  have m (k) : (s.M.frame k).sites ⊆ s.sites := le_sup_of_le_right (le_sup_of_le_left (s.M.subset_sites k))
  have d := s.M.disjoint zero_ne_one
  have plain {A : Frame Ω G P} {ψ} (h : Disjoint (s.M.frame 0).sites A.sites) :
      ∀ k, (s.M.frame k).D A ψ ≤ (s.M.frame 0).space ∨ On (s.M.frame 0).sitesᶜ ((s.M.frame k).D A ψ) :=
    Fin.forall_fin_two.2 ⟨.inl (by simp), .inr (On.compl (Frame.on_D ..) (d.union_right h))⟩
  have junk : (e * q).image (s.mergingKernel δ) ≤ s.D δ ⊔ s.B 𝔽 := by
    refine Lin.Map.image_le_iff.2 (sup_le (sup_le (sup_le ?_ (Finset.sup_le fun i l => Finset.sup_le fun k n => ?_)) ?_) (Finset.sup_le fun i _ => ?_)) <;>
      intro x h <;> rw [Lin.Map.mem_preimage, Lin.Map.mul_apply]
    · exact inl (keep (On.mono (Frame.on_D ..) (sup_le (m 0) (m 1))) (s.base_of (s.on_D δ)) (plain d 0) h)
    · have sub : (s.L.frame (.inl i) k).sites ⊆ s.flags.sites _ := le_sup_of_le_left (Leaves.subset_sites n)
      exact inr (mem_of (keep (On.mono (Frame.on_D ..) (sup_le (m k) (le_sup_of_le_right (sub.trans (s.flags_sites_subset_factorSites _))))) (s.fan.on_away fun _ _ => On.compl (Frame.on_D ..)
        (((s.far _).symm.mono_right (s.sub_M k)).union_right ((s.flags.apart Sum.inr_ne_inl).mono_right sub))) (plain ((s.far _).mono (s.sub_M 0) sub) k) h)
          (le_sup_of_le l (le_sup_of_le n le_rfl)))
    · simp [kill x h]
    refine eqs i ⟨mem_space.2 (Fin.forall_fin_two.2 ⟨range _, keep (On.mono (Frame.on_space _) (m 1)) (s.base_of (On.mono (Frame.on_space _) (s.sub_M 1)))
      (.inr (On.compl (Frame.on_space _) d)) h.1⟩), keep (On.inr (On.mono (s.eqs.on_one _) (s.flags_sites_subset_factorSites _))) (On.mono (one _) inf_le_right)
        (.inr (On.compl (s.eqs.on_one _) ((s.far _).mono_left (s.sub_M 0)))) h.2⟩
  have small {Y} : exc ((f.comp (e * q)).image (s.mergingKernel δ)) Y ≤ η := by grw [excess_le_rk₂, Lin.Map.image_comp, junk, ties]
  have hung (k) : exc ((f.comp (e * q)).image (s.factorRelations k ⊔ s.mergingKernel δ)) (H k) ≤ ε + 2 * η := by
    have : (e * q).image (s.factorRelations k) ≤ s.factorRelations k := Lin.Map.image_le_iff.2 fun x h => Lin.Map.mem_preimage.2 <| keep (s.on_sites_attachedRelation k) (s.base_of (s.on_factorRelations k))
      (plain (s.apart.2.2.2.symm.mono (s.M.subset_sites 0) ((s.T.subset_sites k).trans s.sub_T)) k) h
    grw [Lin.Map.image_sup, excess_sup_le₂, small, Lin.Map.image_comp, this, diag]; linarith [(exc_nonneg ..).trans cover]
  refine ⟨f.comp (e * q), zf.comp (.comp (ze.mono (zone_mono (Set.compl_subset_compl.2 (Set.subset_sdiff.2 ⟨le_sup_left, s.apart.2.2.2.mono_right (s.M.subset_sites 0)⟩))))
    (zq.mono (zone_mono (Set.compl_subset_compl.2 (le_inf (le_sup_of_le_left le_sup_right)
      (Set.disjoint_iUnion₂_right.2 fun j _ => (s.far (.inr j)).mono_left le_sup_left).subset_compl_right))))), by simpa using (f.image_mono le_top).trans rf, ?_, hung 0, hung 1⟩
  have top := base (On.inr (s.zone_top univ).2) (s.base_top univ)
  have : W' ≤ (f.comp (e * q)).image (s.top univ ⊓ univ.inf s.fan.two) := by
    rw [← inf_assoc, ← top_univ] at onto
    rw [Lin.Map.image_comp, Lin.Map.mul_eq_comp, Lin.Map.image_comp, inf_comm, image_inf (On.indep_compl top zq.2).symm (On.indep_compl top two.2).symm]
    exact onto.trans (f.image_mono fun x h => Lin.Map.mem_image.2 ⟨x, ⟨h.2, h.1⟩, fix x (s.M.space_le 0 h.1.2)⟩)
  grw [this, excess_triangle₄ _ ((f.comp (e * q)).image (s.mergingKernel δ ⊔ W)), Lin.Map.excess_image_le₄, cover, Lin.Map.image_sup, excess_sup_left₄, small]
  linarith [(rk_nonneg _).trans ties]

end Scene
end SteinbergForms.Cycle.Split
