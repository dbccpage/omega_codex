import Gln.GaussianModel.SteinbergForms.Descent.Samples.Koszul
import Gln.GaussianModel.SteinbergForms.Descent.Samples.ConditionFamily

noncomputable section

namespace SteinbergForms.Descent.Sample
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass SteinbergRankThree.Picard.Slices Angles Angle Angle.Form Filter Topology Finset

variable {Ω : Lin} {J I ι : Type} [Preorder J] [DecidableEq I] [Finite ι] {y : I → Ω.Sub Unit} {l : List I} {G : Cx Ω (Finset I)} {S : Finset I}

structure Presents (X : Cx Ω J) (top bot : J → Ω.Sub ι) : Prop where
  zero (j) : ∀ n > 0, X.sub n j = ⊥
  out : ∃ (m : Mat ι X.ι) (r : Mat X.ι ι), (∀ x : ι → Ω.M, r.app (m.app x) = x) ∧ ∀ j, X.sub 0 j = (top j).map m ∧ X.bounds 0 j = (bot j).map m

theorem Presents.h_eq [Ranked Ω] {X : Cx Ω J} {top bot : J → Ω.Sub ι} (p : Presents X top bot) (j) : X.h 0 j = exc (top j) (bot j) := by
  obtain ⟨m, r, i, e⟩ := p.out
  rw [Cx.h, Cx.cycles, inf_eq_left.2 fun x k => by simpa [p.zero] using X.d_mem k, (e j).1, (e j).2, quotRank_map_eq_comap]
  congr 1; ext; simp [(Function.LeftInverse.injective i).eq_iff]

theorem Presents.cone {A X : Cx Ω J} {top bot im : J → Ω.Sub ι} (f : A.Hom X) (a : ∀ j, ∀ n > 0, A.sub n j = ⊥) (z : ∀ j, ∀ n > 0, X.sub n j = ⊥)
    {m : Mat ι X.ι} {r : Mat X.ι ι} (i : ∀ x : ι → Ω.M, r.app (m.app x) = x) (e : ∀ j, X.sub 0 j = (top j).map m ∧ X.bounds 0 j = (bot j).map m)
    (k : ∀ j, (A.sub 0 j).map f.mat = (im j).map m) : Presents f.cone top fun j => bot j ⊔ im j := by
  refine ⟨fun j n p => by ext; simp [a j (n + 1) (by omega), z j n p, funext_iff], Mat.inr.comp m, r.comp .snd, by simp [i], fun j => ⟨?_, ?_⟩⟩
  · rw [← Lin.Sub.map_map, ← (e j).1]; ext x; simp [a, funext_iff, eq_comm (a := (0 : Ω.M)), and_comm]
    exact ⟨fun h => ⟨_, h.2, h.1, fun _ => rfl⟩, fun ⟨u, p, q, e⟩ => ⟨q, funext e ▸ p⟩⟩
  have d {x} (h : x ∈ A.sub 0 j) : A.d.app x = 0 := by simpa [a] using A.d_mem h
  rw [← Lin.Sub.map_map, Lin.Sub.map_sup m, ← (e j).2, ← k]
  refine le_antisymm (map_le_iff.2 fun x h => ?_) (map_le_iff.2 (sup_le (map_le_iff.1 (f.inr.map_bounds 0 j)) (map_le_iff.2 fun x h => ?_)))
  · obtain ⟨p, q⟩ := mem_prod.1 h
    exact ⟨_, mem_sup.2 ⟨_, ⟨_, q, rfl⟩, _, ⟨_, p, rfl⟩, rfl⟩, by simp [d p, add_comm]⟩
  · exact Cx.mem_bounds.2 ⟨Sum.elim x 0, by simpa, by simp [d h]⟩

theorem Presents.koszul {top bot : Finset I → Ω.Sub ι} (p : Presents G top bot) (y) (nd : l.Nodup) : Presents (G.koszul y l) (fun S => top (S ∪ l.toFinset))
    fun S => bot (S ∪ l.toFinset) ⊔ l.toFinset.sup fun k => top ((S ∪ l.toFinset).erase k) ⊓ (y k).pow ι := by
  induction l with
  | nil => simpa
  | cons k l ih =>
    rw [List.nodup_cons] at nd
    obtain ⟨z, m, r, i, e⟩ := ih nd.2
    rw [koszul_cons]
    convert Presents.cone (im := fun S => top (S.erase k ∪ l.toFinset) ⊓ (y k).pow ι) ((G.koszul y l).arrow k (y k)) (fun S n p => by simp [z _ n p]) (fun _ => z _) i
      (fun _ => e _) fun S => ?_ using 2 with S S
    · simp
    · simp [erase_union_distrib (a := k), nd.1, sup_assoc, sup_comm (_ ⊓ _)]
    dsimp only; rw [(e _).1, ← map_inf_comap, show ((y k).pow _).comap m = (y k).pow ι from le_antisymm (fun x h => i x ▸ app_mem_pow r h) fun _ => app_mem_pow m]
    exact Lin.Sub.map_one _

variable [Tensor Ω]

theorem exists_toCx_eq_cone (Y : Diagram Ω J) : ∃ f : (Cx.single Y.bot Y.bot_mono).Hom (.single Y.top Y.top_mono), f.mat = 1 ∧ Y.toTwoTermComplex = f.cone := ⟨_, rfl, rfl⟩

theorem presents_toComplex (Y : Diagram Ω J) : Presents Y.toTwoTermComplex Y.top Y.bot := by
  obtain ⟨f, o, e⟩ := exists_toCx_eq_cone Y
  simpa only [e, bot_sup_eq] using Presents.cone (top := Y.top) (bot := fun _ => ⊥) (im := Y.bot) (m := 1) (r := 1) f (by simp; omega) (by simp; omega) (by simp)
    (by simp [Cx.bounds]) (by simp [o])

theorem isIn_toComplex {Y : Diagram Ω J} {P : J → Class Ω} (p : ∀ j, P j (Y.top j) ∧ P j (Y.bot j)) : Y.toTwoTermComplex.In P :=
  Cx.In.cone (fun n j => by dsimp only; split <;> simp [p]) (fun n j => by dsimp only; split <;> simp [p]) _

theorem off_toComplex_eq_zero (Y : Diagram Ω J) (j) : off Y.toTwoTermComplex j = 0 := by
  obtain ⟨f, o, e⟩ := exists_toCx_eq_cone Y
  refine (off_le fun s z => (sum_eq_zero fun n m => ?_).le).antisymm (off_nonneg ..)
  rw [e, h_cone_incl f (by simp [o])]
  have k (X X' : Ω.Sub Unit) : exc (X.map 0) X' = 0 := excess_eq_zero₂.2 (map_le_iff.2 fun _ _ => by simp)
  simp only [k]; simp [show n ≠ 0 by grind]

theorem size_toComplex (Y : Diagram Ω J) (j) : Y.toTwoTermComplex.size j = Y.rank j * Y.unit := by
  rw [sub_eq_zero.1 (off_toComplex_eq_zero Y j), (presents_toComplex Y).h_eq, Diagram.rank, div_mul_cancel₀ _ Y.unit_pos.ne']

theorem euler_toComplex (Y : Diagram Ω J) (j) : Y.toTwoTermComplex.euler j = Y.rank j * Y.unit := by
  simpa [off_toComplex_eq_zero, ← size_toComplex, sub_eq_zero.1 (off_toComplex_eq_zero Y j), sub_eq_zero] using abs_euler_sub_le Y.toTwoTermComplex j

variable {μ δ : ℝ} {Y : Diagram Ω (Finset I)} {V : I → Set Site} {d : ℕ}

theorem h_koszul (p : 0 < μ) (nd : l.Nodup) (m : Disjoint S l.toFinset) :
    (Y.toTwoTermComplex.koszul y l).h 0 S = (Y.restrict y p l.toFinset).rank S * (Y.unit * μ ^ #l.toFinset) := by
  rw [((presents_toComplex Y).koszul y nd).h_eq, Diagram.rank]; refine Eq.trans ?_ (div_mul_cancel₀ _ (Y.restrict y p _).unit_pos.ne').symm
  simp only [Diagram.restrict]; congr 2; refine sup_congr rfl fun k i => ?_
  rw [erase_union_distrib, erase_eq_of_notMem (disjoint_right.1 m i), inf_comm]; congr 1; ext; simp [Unique.forall_iff]

theorem euler_koszul (s : Sections G y V) (p : 0 < μ) (r : ∀ k, rk (y k) = μ) (nd : l.Nodup) (m : Disjoint S l.toFinset) :
    (G.koszul y l).euler S = (∑ R ∈ l.toFinset.powerset, (-1) ^ (#l.toFinset - #R) * G.euler (S ∪ R) / μ ^ #R) * μ ^ #l.toFinset := by
  induction l generalizing S with
  | nil => simp
  | cons k l ih =>
    rw [List.nodup_cons] at nd; rw [List.toFinset_cons, disjoint_insert_right] at m
    have n : k ∉ l.toFinset := by simpa using nd.1
    rw [koszul_cons, Cx.Hom.euler_cone, euler_cut (by exact s.indep nd.1 S), List.toFinset_cons, sum_powerset_insert n, card_insert_of_notMem n]
    change (G.koszul y l).euler (insert k S) - (G.koszul y l).euler (S.erase k) * _ = _
    rw [erase_eq_of_notMem m.1, ih nd.2 m.2, ih nd.2 (by simp [m.2, nd.1]), r]
    simp only [sum_mul, ← sum_add_distrib, ← sum_sub_distrib]; congr! 1 with R i
    rw [mem_powerset] at i
    rw [card_insert_of_notMem (notMem_mono i n), Nat.add_sub_add_right, Nat.sub_add_comm (card_le_card i), insert_union, union_insert]; field

theorem regular_iff (s : Sections Y.toTwoTermComplex y V) (p : 0 < μ) (r : ∀ k, rk (y k) = μ) (nd : l.Nodup) (m : Disjoint S l.toFinset) :
    (Y.restrict y p l.toFinset).rank S ≤ ∑ R ∈ l.toFinset.powerset, (-1) ^ (#l.toFinset - #R) * Y.rank (S ∪ R) / μ ^ #R + δ ↔
      (Y.toTwoTermComplex.koszul y l).h 0 S ≤ (Y.toTwoTermComplex.koszul y l).euler S + δ * (Y.unit * μ ^ #l.toFinset) := by
  rw [h_koszul p nd m, euler_koszul s p r nd m, ← mul_le_mul_iff_left₀ (mul_pos Y.unit_pos (pow_pos p #l.toFinset)), add_mul, sum_mul, sum_mul]
  congr! 3; rw [euler_toComplex]; ring

theorem off_koszul {p : 0 < μ} (H : Y.Regular y p d δ) (e : 0 ≤ δ) (s : Sections Y.toTwoTermComplex y V) (r : ∀ k, rk (y k) = μ) (nd : l.Nodup) (m : Disjoint S l.toFinset) :
    off (Y.toTwoTermComplex.koszul y l) S ≤ 5 ^ #l.toFinset * (δ * μ ^ #S * (Y.unit * μ ^ #l.toFinset)) := by
  have := Y.unit_pos
  induction l generalizing S with
  | nil => rw [koszul_nil, off_toComplex_eq_zero]; positivity
  | cons k l ih =>
    have x := (regular_iff s p r nd m).1 (H.rank_le m)
    rw [List.nodup_cons] at nd; rw [List.toFinset_cons, disjoint_insert_right] at m
    rw [List.toFinset_cons, card_insert_of_notMem (by simpa using nd.1), koszul_cons] at x ⊢
    have a := mul_le_mul_of_nonneg_right (ih nd.2 m.2) p.le
    have b := ih (S := insert k S) nd.2 (by simp [m.2, nd.1])
    have key {A E : Cx Ω (Finset I)} (f : A.Hom E) : off f.cone S ≤ f.cone.h 0 S - f.cone.euler S + 2 * (off A S + off E S) := by
      linarith [off_cone_le f S, f.h_cone 0 S, f.rank_le_source (0 + 1) S, f.euler_cone S, abs_le.1 (abs_euler_sub_le A S), abs_le.1 (abs_euler_sub_le E S)]
    grw [key, x, off_cut (by exact s.indep nd.1 S), r]
    change _ + 2 * (off (Y.toTwoTermComplex.koszul y l) (S.erase k) * _ + off (Y.toTwoTermComplex.koszul y l) (insert k S)) ≤ _
    rw [erase_eq_of_notMem m.1]; rw [card_insert_of_notMem m.1] at b
    linear_combination 2 * a + 2 * b + δ * μ ^ #S * (Y.unit * μ ^ (#l.toFinset + 1)) * one_le_pow₀ (n := #l.toFinset) (by norm_num : (1 : ℝ) ≤ 5)

variable {C : CoinSiteAssignment Ω I} {x : I → Ω.Sub Unit} {Q : I → Set Site} {P : Class Ω} {ε : ℝ}

theorem sites_subset (k) : C.sites k ⊆ C.all := Set.subset_union_left.trans (C.subset_all k)

theorem isIn_koszul (o : ∀ k ∈ l, On (C.sites k ∪ C.allᶜ) (x k) ∧ P (x k)) (g : G.In (C.within P)) : (G.koszul x l).In ((C.drop l.toFinset).within P) := by
  refine fun n S => koszul_mem (P := (C.drop _).within P S) (fun k m => ⟨(CoinSiteAssignment.cls_drop _).2 fun j i => ?_, (o k m).2⟩)
    (fun n T t => ⟨(CoinSiteAssignment.cls_drop _).2 fun j i => ((CoinSiteAssignment.cls_iff _).1 (g n T).1 j).imp_right (by grind), (g n T).2⟩) n
  have := (o k m).1; have := C.subset_all j; have : Disjoint _ _ := C.pairwise (by grind : j ≠ k)
  exact ⟨C.fits_of_off (by sites), by sites⟩

theorem sections_of (o : ∀ k, On (C.sites k) (y k)) (g : G.In C.cls) : Sections G y C.sites :=
  ⟨fun _ _ n => (C.pairwise n).mono le_sup_left le_sup_left, o, fun n => ((CoinSiteAssignment.cls_iff _).1 (g n _) _).2⟩

variable [Fintype I] [Complete Ω] [IsRich Ω]

variable (C x Q ε) in
structure General : Prop where
  out (k) : C.IsGeneral k (x k) (Q k) ε
  pairwise : Pairwise fun k l => Disjoint (Q k) (Q l)

theorem General.sections (H : General C x Q ε) (g : G.In (C.within (On (⋃ k, Q k)ᶜ))) : Sections G x fun k => C.sites k ∪ Q k := by
  refine ⟨fun k l n => ?_, fun k => (H.out k).on_sites, fun {k S} n m => ?_⟩
  · sites [(C.pairwise n : Disjoint _ _), (H.pairwise n : Disjoint _ _), C.subset_all k, C.subset_all l, (H.out k).disjoint, (H.out l).disjoint]
  · sites [CoinSiteAssignment.off_of_cls (g n S).1 m, ((g n S).2 : On _ _), Set.subset_iUnion Q k]

theorem General.on (H : General C x Q ε) (k) : On (C.sites k ∪ C.allᶜ) (x k) := by sites [(H.out k).on_sites, (H.out k).disjoint]

variable (Ω) in
theorem eventually_general (nd : l.Nodup) {F : Angle.Form I} (w : Weak F) (d : Disjoint l.toFinset F.coins) (m : Disjoint S l.toFinset) {η : ℝ} (p : 0 < η) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ {C : CoinSiteAssignment Ω I} {x : I → _} {Q : I → _} {G}, (∀ k ∈ l, C.IsGeneral k (x k) (Q k) ε) → (Pairwise fun k l => Disjoint (Q k) (Q l)) →
      Cx.In G (C.within (On (⋃ k, Q k)ᶜ)) →
      ((cond (C.drop l.toFinset)).at F S).mass (obj _ (G.koszul x l)) ≤ C.unit l.toFinset * ((cond C).at (delta l.toFinset + F) S).mass (obj C G) + η * C.size G := by
  induction l generalizing F η with
  | nil =>
    refine .of_forall fun _ C _ _ G _ _ _ => ?_
    rw [List.toFinset_nil, drop_empty, show (delta ∅ : Angle.Form I) = 0 from rfl]; simpa using mul_nonneg p.le (C.size_nonneg G)
  | cons k l ih =>
    rw [List.nodup_cons] at nd; rw [List.toFinset_cons] at d m ⊢; rw [disjoint_insert_left] at d; rw [disjoint_insert_right] at m
    have n : k ∉ l.toFinset := by simpa using nd.1
    have w' := (weak_delta {k}).add w (by simpa using d.1)
    have st := stable_on ((weak_delta l.toFinset).add w d.2).stable S
    obtain ⟨δ, q, small⟩ := exists_pos_mul_lt (half_pos p) (2 * (∑ T, ((delta l.toFinset + F).on S T).1 + 1))
    filter_upwards [ih nd.2 w' (by simp [nd.1, d.2]) m.2 (half_pos p), ih nd.2 w d.2 m.2 one_pos, Ioc_mem_nhdsGT q] with ε a b ⟨e, u⟩ C x Q G H pw g
    rw [List.forall_mem_cons] at H
    replace a := a H.2 pw g; replace b := b H.2 pw g
    have i : (G.koszul x l).In ((C.drop l.toFinset).within (On (Q k)ᶜ)) := isIn_koszul (fun j i => ⟨by sites [(H.2 j i).on_sites, (H.2 j i).disjoint],
      by sites [(H.2 j i).on_sites, H.1.disjoint, sites_subset (C := C) j, (pw (by grind : k ≠ j) : Disjoint _ _)]⟩)
        fun n S => ⟨(g n S).1, On.mono (g n S).2 (by gcongr; exact Set.subset_iUnion Q k)⟩
    have h := H.1.congr (C' := C.drop l.toFinset) (k' := k) (H.1.disjoint.mono_right all_drop) (by simp [nd.1])
    rw [koszul_cons]; generalize G.koszul x l = X at a b i
    have r := h.rank_cone (stable_on w.stable S) (fun T t => ite_eq_right (by rw [Angle.sdiff_eq_iff]; grind)) i
    rw [one_eq, ← erase_eq_of_notMem m.1, ← sdiff_singleton_eq_erase] at r
    erw [← on_add (F := delta {k}) S (by simpa using d.1)] at r; rw [sdiff_singleton_eq_erase, erase_eq_of_notMem m.1] at r
    simp only [← h_at (h.isIn (in_cls i)) w.stable, ← h_at (in_cls i) w.stable, ← h_at (in_cls i) w'.stable] at r
    rw [drop_drop, ← insert_eq] at r
    have I₁ := (((cond (C.drop l.toFinset)).at (delta {k} + F) S).integrable_h (obj _ X)).const_mul (C.μ k)
    have I₂ := ((cond (C.drop l.toFinset)).at F S).integrable_h (obj _ X)
    have I₃ := (I₂.add (I₂.comp_add_right Real.pi)).const_mul ε
    have r := (MeasureTheory.integral_mono (integrable_h ..) (I₁.add I₃) r).trans_eq (MeasureTheory.integral_add I₁ I₃)
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_add' I₂ (I₂.comp_add_right _),
      MeasureTheory.integral_add_right_eq_self (Angles.h _ · _)] at r
    grw [mul_le_of_le_one_left (mass_nonneg ..) unit_le_one] at b
    have c := mass_le_size (in_cls g) st
    rw [delta_insert n, add_comm (delta _), add_assoc, CoinSiteAssignment.unit, prod_insert n, ← CoinSiteAssignment.unit]
    have := weight_nonneg st; have := C.μ_pos k; have := C.size_nonneg G
    grw [← u] at small; rw [← Conditions.at] at c
    simp only [mass] at a b c ⊢
    linear_combination r / 2 + C.μ k * a + 2 * ε * b + 2 * ε * c + C.size G * small.le + η / 2 * C.size G * C.μ_le k

theorem exists_general (C : CoinSiteAssignment Ω I) {R : Set Site} (r : R.Countable) (e : 0 < ε) : ∃ (π : I → GaussianFoundations.Laurent.Op Ω) (Q V : I → Set Site),
    General C (fun k => (π k).range) Q ε ∧ (Pairwise fun k l => Disjoint (V k) (V l)) ∧
      ∀ k, Q k ⊆ V k ∧ (V k).Countable ∧ Disjoint (V k) (R ∪ C.all) ∧ π k * π k = π k ∧ On (C.sites k ∪ V k) (π k).graph := by
  have key (p : I → Set Site → Prop) (H : ∀ k {A : Set Site}, A.Countable → ∃ V, V.Countable ∧ Disjoint V A ∧ p k V) (s : Finset I) :
      ∃ V : I → Set Site, (∀ k, (V k).Countable) ∧ (Pairwise fun k l => Disjoint (V k) (V l)) ∧ ∀ k ∈ s, p k (V k) := by
    induction s using Finset.induction with
    | empty => exact ⟨fun _ => ∅, by simp [Pairwise]⟩
    | insert k s _ ih =>
      obtain ⟨V, c, d, ih⟩ := ih
      obtain ⟨W, w, a, b⟩ := H k (Set.countable_iUnion c)
      rw [Set.disjoint_iUnion_right] at a
      exact ⟨Function.update V k W, by grind, fun i j n => by have := d n; have := (a i).symm; have := a j; grind, by grind⟩
  obtain ⟨V, c, d, H⟩ := key (fun k V => ∃ (π : GaussianFoundations.Laurent.Op Ω) (Q : _), C.IsGeneral k π.range Q ε ∧ Q ⊆ V ∧ Disjoint V (R ∪ C.all) ∧ π * π = π ∧
    On (C.sites k ∪ V) π.graph) (fun k A a => by
      obtain ⟨x, Q, d, g⟩ := C.exists_isGeneral k (r.union a) e
      have := g.disjoint; have := g.on_sites
      obtain ⟨π, i, o, rfl⟩ := exists_proj (X := x) (Z := (R ∪ A ∪ C.all) \ C.sites k) (((r.union a).union C.countable_all).mono Set.sdiff_subset) (by sites)
      obtain ⟨W, w, _⟩ := exists_on π.graph
      exact ⟨Q ∪ W \ (R ∪ A ∪ C.all), g.countable.union (w.mono Set.sdiff_subset), by sites, π, Q, g, by sites, by sites, i, by sites⟩) univ
  choose π Q g s H using fun k => H k (mem_univ k)
  exact ⟨π, Q, V, ⟨g, fun _ _ n => (d n).mono (s _) (s _)⟩, d, fun k => ⟨s k, c k, H k⟩⟩

end SteinbergForms.Descent.Sample
